import Mathlib
import Conjectures.Goldbach.F2tChar2StrongGoldbach.Series11

section

/-!
Odd finite fields for the adjacent degree problem.
The order of the coefficient field and its characteristic play
different roles in the estimates and in the derivative identities.
-/

namespace OddCarrier

class Data (char : outParam ℕ) where
  K : Type
  field : Field K
  ft : Fintype K
  odd : Odd (@Fintype.card K ft)
  characteristic : letI := field; ringChar K = char

variable {baseChar : ℕ} [ctx : Data baseChar]

abbrev 𝓚 := ctx.K
instance coeffField : Field 𝓚 := ctx.field
instance coeffFinite : Fintype 𝓚 := ctx.ft
noncomputable instance coeffDec : DecidableEq 𝓚 := Classical.decEq _

abbrev 𝓺 := Fintype.card 𝓚
noncomputable abbrev 𝓹 := ringChar 𝓚

theorem order_card : Fintype.card 𝓚 = 𝓺 := rfl
theorem order_odd : Odd 𝓺 := ctx.odd
theorem order_ge : 3 ≤ 𝓺 := by
  have h : 1 < 𝓺 := Fintype.one_lt_card
  obtain ⟨m,hm⟩ := order_odd
  omega

theorem order_gt_one : 1 < 𝓺 := by have := order_ge; omega
theorem order_pos : 0 < 𝓺 := by have := order_ge; omega
theorem order_ge_real : (3:ℝ) ≤ 𝓺 := by exact_mod_cast order_ge
theorem order_gt_one_real : (1:ℝ) < 𝓺 := by exact_mod_cast order_gt_one
theorem order_pos_real : (0:ℝ) < 𝓺 := by exact_mod_cast order_pos
theorem char_prime : Nat.Prime 𝓹 := CharP.char_is_prime 𝓚 𝓹
theorem char_ne_two : 𝓹 ≠ 2 := by
  intro h
  have he := FiniteField.even_card_of_char_two (F := 𝓚) h
  have ho := Nat.odd_iff.mp order_odd
  change 𝓺 % 2 = 0 at he
  omega
theorem char_ge : 3 ≤ 𝓹 := by
  have := char_prime.two_le
  have := char_ne_two
  omega
theorem char_pos : 0 < 𝓹 := char_prime.pos
theorem char_odd : Odd 𝓹 := char_prime.odd_of_ne_two char_ne_two
theorem char_eq : 𝓹 = baseChar := ctx.characteristic
theorem char_le_order : 𝓹 ≤ 𝓺 := by
  obtain ⟨d,hp,h⟩ := FiniteField.card 𝓚 𝓹
  rw [show 𝓺 = 𝓹 ^ (d:ℕ) from h]
  simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ (d:ℕ) from d.2)
end OddCarrier

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumCrt in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]



namespace OddGoldbach.Crt
open Polynomial
abbrev R := Polynomial (𝓚)
abbrev M (d : ℕ) := {p : R // p.Monic ∧ p.natDegree = d}
abbrev V (d : ℕ) := Fin d → 𝓚

lemma vc (d : ℕ) : Nat.card (V d) = 𝓺^d := by
  rw [Nat.card_fun]
  simp [Nat.card_eq_fintype_card, order_card]

lemma deg {d : ℕ} (p : M d) : p.val.degree = d := by
  rw [degree_eq_natDegree p.property.1.ne_zero, p.property.2]

lemma mc (d : ℕ) : Nat.card (M d) = 𝓺^d := by
  let e : M d ≃ degreeLT (𝓚) d := {
    toFun := fun p => ⟨p.val - X^d, mem_degreeLT.mpr (by
      have h := degree_sub_lt_left (p := p.val) (q := X^d)
        (by rw [deg, degree_X_pow]) p.property.1.ne_zero
        (p.property.1.trans (monic_X_pow (R := 𝓚) d).symm)
      rwa [deg] at h)⟩
    invFun := fun p => by
      have h : p.val.degree < (X^d : R).degree := by
        rw [degree_X_pow]
        exact mem_degreeLT.mp p.property
      exact ⟨X^d + p.val, (monic_X_pow d).add_of_left h, by
        rw [natDegree, degree_add_eq_left_of_degree_lt h, degree_X_pow]
        rfl⟩
    left_inv := fun p => Subtype.ext (by change X^d + (p.val - X^d) = p.val; abel)
    right_inv := fun p => Subtype.ext (by change X^d + p.val - X^d = p.val; abel)
  }
  exact (Nat.card_congr (e.trans (degreeLTEquiv _ d).toEquiv)).trans (vc d)

lemma rc {P : R} (h : P.Monic) : Nat.card (AdjoinRoot P) = 𝓺^P.natDegree :=
  (Nat.card_congr (AdjoinRoot.powerBasisAux' h).equivFun.toEquiv).trans (vc _)

abbrev B (S : Finset R) (d : ℕ) :=
  V (d - ∑ P ∈ S, P.natDegree) × ((P : S) → AdjoinRoot P.val)

noncomputable def encode {d : ℕ} (S : Finset R) (p : M d) : B S d :=
  (fun i => p.val.coeff ((∑ P ∈ S, P.natDegree) + i.val),
   fun P => AdjoinRoot.mk P.val p.val)

lemma bij {d : ℕ} (S : Finset R) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ S, P.natDegree) ≤ d) : Function.Bijective (encode (d := d) S) := by
  classical
  have hc : Nat.card (B S d) = 𝓺^d := by
    rw [Nat.card_prod, vc, Nat.card_pi]
    simp only [rc (hs _ (Subtype.property _)).1]
    rw [Finset.prod_coe_sort S (fun P => 𝓺^P.natDegree),
      Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hd]
  have : Finite (B S d) := (Nat.card_pos_iff.mp (by rw [hc]; positivity)).2
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨?_, (mc d).trans hc.symm⟩
  intro p q he
  have dv : (∏ P ∈ S, P) ∣ p.val - q.val := by
    refine Finset.prod_dvd_of_coprime (fun a ha b hb h => ?_) (fun a ha => ?_)
    · exact (hs a ha).2.coprime_iff_not_dvd.mpr fun hab =>
        h (eq_of_monic_of_associated (hs a ha).1 (hs b hb).1
          ((hs a ha).2.associated_of_dvd (hs b hb).2 hab))
    · rw [← AdjoinRoot.mk_eq_zero, map_sub, sub_eq_zero]
      exact congrFun (congrArg Prod.snd he) ⟨a, ha⟩
  apply Subtype.ext
  by_contra h
  have hn := sub_ne_zero.mpr h
  have hl := natDegree_le_of_dvd dv hn
  rw [natDegree_prod_of_monic _ _ (fun a ha => (hs a ha).1)] at hl
  apply (not_lt_of_ge hl)
  rw [natDegree_lt_iff_degree_lt hn, degree_lt_iff_coeff_zero]
  intro i hi
  by_cases u : d ≤ i
  · have t := degree_sub_lt_left ((deg p).trans (deg q).symm) p.property.1.ne_zero
      (p.property.1.trans q.property.1.symm)
    rw [deg, degree_lt_iff_coeff_zero] at t
    exact t i u
  · rw [coeff_sub, sub_eq_zero]
    have t := congrFun (congrArg Prod.fst he) ⟨i - ∑ P ∈ S, P.natDegree, by omega⟩
    simpa only [encode, Nat.add_sub_of_le hi] using t

lemma splitCard {α β : Type} (p : β → Prop) :
    Nat.card {x : α × β // p x.2} = Nat.card α * Nat.card {b // p b} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun := fun x => (x.val.1, ⟨x.val.2, x.property⟩)
    invFun := fun x => ⟨(x.1, x.2.val), x.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

end OddGoldbach.Crt

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumFloor in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


open Polynomial Finset Real
namespace OddGoldbach.Floor
abbrev F := Polynomial (𝓚)

lemma growth (d : ℕ) : 2*d+1 ≤ 𝓺^d := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ]; have := Nat.mul_le_mul_left (𝓺^d) order_ge; omega

lemma count (s : Finset F) (d : ℕ) (hd : 0 < d)
    (hs : ∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.natDegree = d) :
    s.card * d ≤ 𝓺^d := by
  have h : (∏ p ∈ s, p) ∣ (X^(𝓺^d) - X : F) := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hn
      obtain ⟨pm, pi, pd⟩ := hs p hp
      obtain ⟨qm, _, qd⟩ := hs q hq
      exact pi.coprime_iff_not_dvd.mpr fun h => hn
        (eq_of_monic_of_dvd_of_natDegree_le pm qm h (by omega)).symm
    · intro p hp
      obtain ⟨_, pi, pd⟩ := hs p hp
      simpa [Nat.card_eq_fintype_card, order_card] using
        (pi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)).mp (pd ▸ dvd_rfl)
  have g := growth d
  have e : (X^(𝓺^d) - X : F).natDegree = 𝓺^d := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X]; omega
  have u := natDegree_le_of_dvd h (by intro z; rw [z, natDegree_zero] at e; omega)
  rw [e, natDegree_prod s (fun p => p) (fun p hp => (hs p hp).1.ne_zero)] at u
  rw [sum_congr rfl (g := fun _ => d) (fun p hp => (hs p hp).2.2), sum_const,
    smul_eq_mul] at u
  exact u

end OddGoldbach.Floor

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFScreenError in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFSieve

/-!
An inclusion-exclusion estimate for an arbitrary finite weighted population.
The estimate only asks for joint event masses up to a separate order in
each block. It uses the general Bernoulli polynomial lemmas from the verified
F2tChar2StrongGoldbach project of Changlong Du and collaborators. No field
or characteristic assumptions occur in the statement.
-/

namespace OddGoldbach.Sieve

open Finset
open SuperPolyChar2.Part52ProductEnvelope SuperPolyChar2.Part52BinMoments
open SuperPolyChar2.Part52JointEventPolynomial SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial
open scoped Classical
noncomputable section

variable {ι Ω : Type*}

def clean (S A : Finset ι) : ℝ := if Disjoint A S then 1 else 0

def admissible (J : Finset ℕ) (B : ℕ → Finset ι) (k : ℕ) (D : Finset ι) : Prop :=
  ∀ j ∈ J, (D ∩ B j).card ≤ 2*(k+j)+2

def joint (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset ι) (D : Finset ι) : ℝ :=
  ∑ z ∈ T.filter (fun z => D ⊆ A z), w z

def total (S : Finset ι) (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset ι) : ℝ :=
  ∑ z ∈ T, w z * clean S (A z)

def model (S : Finset ι) (p : ι → ℝ) : ℝ := ∏ i ∈ S, (1-p i)

theorem sum_polynomial (S : Finset ι) (u : Finset ι → ℝ) (T : Finset Ω)
    (w : Ω → ℝ) (A : Ω → Finset ι) :
    (∑ z ∈ T, w z * evalPoly S u (A z)) = ∑ D ∈ S.powerset, u D * joint T w A D := by
  simp only [evalPoly, joint, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun D _ => sum_congr rfl fun z _ => by
    by_cases h : D ⊆ A z <;> simp [h, mul_comm]

theorem transport (S : Finset ι) (u : Finset ι → ℝ) (T : Finset Ω)
    (w : Ω → ℝ) (A : Ω → Finset ι) (p : ι → ℝ) (Z : ℝ)
    (h : ∀ D ⊆ S, u D ≠ 0 → joint T w A D = Z * ∏ d ∈ D, p d) :
    (∑ z ∈ T, w z * evalPoly S u (A z)) = Z * modelPoly S u p := by
  rw [sum_polynomial,modelPoly,mul_sum]
  refine sum_congr rfl fun D hD => ?_
  by_cases h0 : u D = 0
  · simp [h0]
  rw [h D (mem_powerset.mp hD) h0]
  ring

theorem independent (S : Finset ι) (u : Finset ι → ℝ) (p : ι → ℝ) :
    (∑ A ∈ S.powerset,bernoulliMass S A p * evalPoly S u A) = modelPoly S u p := by
  have h (D : Finset ι) (hD : D ⊆ S) (_ : u D ≠ 0) :
      joint S.powerset (fun A => bernoulliMass S A p) id D = 1 * ∏ i ∈ D, p i := by
    rw [one_mul]
    exact containment_moment hD p
  simpa only [id_eq,one_mul] using transport S u S.powerset (fun A => bernoulliMass S A p) id p 1 h

theorem clean_product (J : Finset ℕ) (B : ℕ → Finset ι) (A : Finset ι) :
    (∏ j ∈ J, if (A ∩ B j).card = 0 then (1:ℝ) else 0) = clean (J.biUnion B) A := by
  by_cases h : Disjoint A (J.biUnion B)
  · rw [clean,ite_eq_left h]
    refine prod_eq_one fun j hj => ite_eq_left ?_
    rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]
    exact h.mono_right (subset_biUnion_of_mem B hj)
  · rw [clean,ite_eq_right h]
    obtain ⟨i,hi,hI⟩ := not_disjoint_iff.mp h
    obtain ⟨j,hj,hi'⟩ := mem_biUnion.mp hI
    have hp : 0 < (A ∩ B j).card := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩
    exact prod_eq_zero hj (ite_eq_right hp.ne')

theorem clean_bracket (J : Finset ℕ) (B : ℕ → Finset ι)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (k : ℕ) (A : Finset ι) :
    let S := J.biUnion B
    let U := evalPoly S (binCoeff J B (depth k)) A
    U - evalPoly S (gapCoeff J B k) A ≤ clean S A ∧ clean S A ≤ U := by
  intro S U
  let L (j : ℕ) := binLower (A ∩ B j).card (k+j)
  let H (j : ℕ) := binUpper (A ∩ B j).card (k+j)
  let I (j : ℕ) := if (A ∩ B j).card = 0 then (1:ℝ) else 0
  have hL (j : ℕ) (_ : j ∈ J) : L j ≤ I j := (bonferroni_bin _ _).1
  have hH (j : ℕ) (_ : j ∈ J) : I j ≤ H j := (bonferroni_bin _ _).2.1
  have hI (j : ℕ) (_ : j ∈ J) : 0 ≤ I j := by unfold I; split <;> simp
  have he : U = upper J H := evalCoeff J B hd (depth k) A
  have hg : evalPoly S (gapCoeff J B k) A = gap J L H := evalGap J B hd k A
  have hb := bracket J L I H hI hH hL
  rw [he,hg,← show (∏ j ∈ J, I j) = clean S A from clean_product J B A]
  exact hb

theorem model_bracket (J : Finset ℕ) (B : ℕ → Finset ι)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (k : ℕ) (p : ι → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ j ∈ J, ∀ i ∈ B j, p i ≤ 1/2)
    {C : ℝ} (hc : 0 ≤ C) (hm : ∀ j ∈ J, ∑ i ∈ B j, p i ≤ C) :
    let S := J.biUnion B
    let V := model S p
    V ≤ modelPoly S (binCoeff J B (depth k)) p ∧
      modelPoly S (binCoeff J B (depth k)) p ≤ V * (1 + rate C k) ∧
      modelPoly S (gapCoeff J B k) p ≤ V * rate C k := by
  dsimp only [model]
  refine ⟨?_,?_,?_⟩
  · rw [modelCoeff J B hd,prod_biUnion hd]
    exact (dyadic_model_gap J B p k hc h0 h1 hm).1
  · rw [modelCoeff J B hd,prod_biUnion hd]
    exact upper_le J B p k hc h0 h1 hm
  · rw [← independent]
    simp_rw [evalGap J B hd k]
    exact expected_rawGap_le J B hd p k hc h0 h1 hm

theorem exact_sieve (J : Finset ℕ) (B : ℕ → Finset ι)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (k : ℕ) (p : ι → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ j ∈ J, ∀ i ∈ B j, p i ≤ 1/2)
    {C : ℝ} (hc : 0 ≤ C) (hm : ∀ j ∈ J, ∑ i ∈ B j, p i ≤ C)
    (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset ι) {Z : ℝ} (hZ : 0 ≤ Z)
    (hw : ∀ z ∈ T, 0 ≤ w z)
    (hex : ∀ D ⊆ J.biUnion B, admissible J B k D →
      joint T w A D = Z * ∏ d ∈ D, p d) :
    |total (J.biUnion B) T w A - Z * model (J.biUnion B) p| ≤
      Z * model (J.biUnion B) p * rate C k := by
  let S := J.biUnion B
  let U := binCoeff J B (depth k)
  let G := gapCoeff J B k
  have tu := transport S U T w A p Z (fun D hD hu => hex D hD fun _ => binCoeff_cap hu)
  have tg := transport S G T w A p Z (fun D hD hg => hex D hD fun _ => gapCoeff_cap hg)
  have hlow : Z * modelPoly S U p - Z * modelPoly S G p ≤ total S T w A := by
    rw [← tu, ← tg, ← sum_sub_distrib]
    apply sum_le_sum
    intro z hz
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (clean_bracket J B hd k (A z)).1 (hw z hz)
  have hhi : total S T w A ≤ Z * modelPoly S U p := by
    rw [← tu]
    exact sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (clean_bracket J B hd k (A z)).2 (hw z hz)
  obtain ⟨hl,hh,hg⟩ := model_bracket J B hd k p h0 h1 hc hm
  have hla := mul_le_mul_of_nonneg_left hl hZ
  have hha := mul_le_mul_of_nonneg_left hh hZ
  have hga := mul_le_mul_of_nonneg_left hg hZ
  rw [abs_le]
  constructor <;> linarith only [hlow,hhi,hla,hha,hga]


end
end OddGoldbach.Sieve

end FFSieve

section FFApprox

/-!
A block sieve for populations having only approximate joint moments.
Only the subsets in the degree budget enter the additive remainder.
-/

namespace OddGoldbach.Sieve

open Finset
open SuperPolyChar2.Part52ProductEnvelope SuperPolyChar2.Part52BinMoments
open SuperPolyChar2.Part52JointEventPolynomial SuperPolyChar2.Part52JointBinBound
open SuperPolyChar2.Part52BinnedEventPolynomial
open scoped Classical
noncomputable section

variable {ι Ω : Type*}

open SuperPolyChar2.Part63.S86CaseTwo

def tests (J : Finset ℕ) (B : ℕ → Finset ι) (k : ℕ) :=
  (J.biUnion B).powerset.filter (admissible J B k)

theorem gapCoeff_bound (J : Finset ℕ) (B : ℕ → Finset ι) (k : ℕ) (D : Finset ι) :
    |gapCoeff J B k D| ≤ J.card * (2:ℝ) := by
  unfold gapCoeff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => (abs_sub _ _).trans ?_
  exact (add_le_add (abs_binCoeff_le_one J B (depth k) D)
    (abs_binCoeff_le_one J B (replaceDepth k j) D)).trans_eq (by norm_num)

theorem approximate_transport (J : Finset ℕ) (B : ℕ → Finset ι) (k : ℕ)
    (u : Finset ι → ℝ) (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset ι)
    (p : ι → ℝ) (Z : ℝ) {M : ℝ} (hm : ∀ D, |u D| ≤ M)
    (hs : ∀ D, u D ≠ 0 → admissible J B k D)
    {E : ℝ} (he : 0 ≤ E)
    (h : ∀ D ⊆ J.biUnion B, admissible J B k D → |joint T w A D - Z * ∏ d ∈ D, p d| ≤ E) :
    let S := J.biUnion B
    |(∑ z ∈ T, w z * evalPoly S u (A z)) - Z * modelPoly S u p| ≤
      (tests J B k).card * (M * E) := by
  intro S
  rw [sum_polynomial,modelPoly,mul_sum,← sum_sub_distrib,tests,← nsmul_eq_mul,← sum_const,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hD => ?_)
  have hn : 0 ≤ M := (abs_nonneg _).trans (hm D)
  by_cases hu : u D = 0
  · rw [hu,zero_mul,zero_mul,mul_zero,sub_zero,abs_zero]
    split <;> positivity
  rw [ite_eq_left (hs _ hu),mul_left_comm Z,← mul_sub,abs_mul]
  exact mul_le_mul (hm D) (h D (mem_powerset.mp hD) (hs _ hu)) (abs_nonneg _) hn

theorem approx_sieve (J : Finset ℕ) (B : ℕ → Finset ι)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (k : ℕ) (p : ι → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ j ∈ J, ∀ i ∈ B j, p i ≤ 1/2)
    {C : ℝ} (hc : 0 ≤ C) (hm : ∀ j ∈ J, ∑ i ∈ B j, p i ≤ C)
    (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset ι) {Z : ℝ} (hZ : 0 ≤ Z)
    (hw : ∀ z ∈ T, 0 ≤ w z)
    {E : ℝ} (he : 0 ≤ E)
    (hex : ∀ D ⊆ J.biUnion B, admissible J B k D →
      |joint T w A D - Z * ∏ d ∈ D, p d| ≤ E) :
    |total (J.biUnion B) T w A - Z * model (J.biUnion B) p| ≤
      Z * model (J.biUnion B) p * rate C k +
        (1 + J.card * 2) * (tests J B k).card * E := by
  let S := J.biUnion B
  let U := binCoeff J B (depth k)
  let G := gapCoeff J B k
  have tu := approximate_transport J B k U T w A p Z
    (abs_binCoeff_le_one J B (depth k)) (fun _ hu _ => binCoeff_cap hu) he hex
  have tg := approximate_transport J B k G T w A p Z
    (gapCoeff_bound J B k) (fun _ hg _ => gapCoeff_cap hg) he hex
  have hlow : (∑ z ∈ T, w z * evalPoly S U (A z)) -
      (∑ z ∈ T, w z * evalPoly S G (A z)) ≤ total S T w A := by
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro z hz
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (clean_bracket J B hd k (A z)).1 (hw z hz)
  have hhi : total S T w A ≤ ∑ z ∈ T, w z * evalPoly S U (A z) :=
    sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (clean_bracket J B hd k (A z)).2 (hw z hz)
  obtain ⟨hl,hh,hg⟩ := model_bracket J B hd k p h0 h1 hc hm
  have hla := mul_le_mul_of_nonneg_left hl hZ
  have hha := mul_le_mul_of_nonneg_left hh hZ
  have hga := mul_le_mul_of_nonneg_left hg hZ
  have hg0 : 0 ≤ (tests J B k).card * ((J.card:ℝ)*2 * E) := by positivity
  rw [abs_le] at tu tg ⊢
  constructor <;> linarith only [tu,tg,hlow,hhi,hla,hha,hga,hg0]

end
end OddGoldbach.Sieve

end FFApprox

section FFDefinitions

/-!
Finite sets and weights for the adjacent-degree problem over the three element field.
The normalization follows Sihan Chen, Critical polynomials and factorization patterns,
Hexagon 2612.01695v1, section 1. Only finite products are used here.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

abbrev Poly := Polynomial (𝓚)

def monicAt (d : ℕ) (G : Poly) : Prop := G.Monic ∧ G.natDegree = d

def polyBox (d : ℕ) : Finset Poly :=
  (univ : Finset (Fin (d+1) → 𝓚)).image
    (fun a => ∑ i : Fin (d+1), Polynomial.monomial i.val (a i))

def monics (d : ℕ) : Finset Poly := (polyBox d).filter (monicAt d)

def primeSet (d : ℕ) : Finset Poly :=
  (polyBox d).filter (fun P => P.Monic ∧ Irreducible P)

def solutions (n : ℕ) (F : Poly) : Finset Poly :=
  (monics (n-1)).filter fun A => Irreducible A ∧ Irreducible (F-A)

def primePairCount (n : ℕ) (F : Poly) : ℕ := (solutions n F).card

def localWeight (F P : Poly) : ℝ :=
  1 - (if P ∣ F then 1 else 2 : ℝ) / (𝓺:ℝ)^P.natDegree

def adjustedWeight (F P : Poly) : ℝ :=
  localWeight F P / (1 - 1 / (𝓺:ℝ)^P.natDegree)^2

def singular (d : ℕ) (F : Poly) : ℝ :=
  ∏ P ∈ primeSet d, adjustedWeight F P

def avoid (d : ℕ) (F : Poly) : ℝ :=
  ∏ P ∈ primeSet d, localWeight F P

def rough (d : ℕ) (A : Poly) : Prop := ∀ P ∈ primeSet d, ¬P ∣ A

theorem mem_polyBox {d : ℕ} {f : Poly} :
    f ∈ polyBox d ↔ f.natDegree ≤ d := by
  constructor
  · intro hf
    obtain ⟨a, _, rfl⟩ := mem_image.mp hf
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)
  · intro h
    refine mem_image.mpr ⟨fun i => f.coeff i.val, mem_univ _, ?_⟩
    change (∑ i : Fin (d+1), monomial i.val (f.coeff i.val)) = f
    rw [Fin.sum_univ_eq_sum_range (fun i => monomial i (f.coeff i)) (d+1)]
    ext i
    rw [finsetSum_coeff]
    by_cases hi : i ∈ range (d+1)
    · rw [sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hji
        simp [coeff_monomial, hji]
    · have he : f.natDegree < i := by have := not_lt.mp (mt mem_range.mpr hi); omega
      rw [coeff_eq_zero_of_natDegree_lt he]
      refine sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := by rintro rfl; contradiction
      simp [coeff_monomial, hji]

theorem mem_monics {d : ℕ} {f : Poly} :
    f ∈ monics d ↔ f.Monic ∧ f.natDegree = d := by
  rw [monics, mem_filter, mem_polyBox]
  exact ⟨fun h => h.2,fun h => ⟨h.2.le,h⟩⟩

theorem mem_primeSet {d : ℕ} {P : Poly} :
    P ∈ primeSet d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ d := by
  simp only [primeSet, mem_filter, mem_polyBox]
  tauto

theorem primeSet_mono {j k : ℕ} (h : j ≤ k) : primeSet j ⊆ primeSet k := by
  intro P hp
  obtain ⟨hm,hi,hd⟩ := mem_primeSet.mp hp
  exact mem_primeSet.mpr ⟨hm,hi,hd.trans h⟩

theorem prime_deg_pos {P : Poly} (hm : P.Monic) (hi : Irreducible P) : 0 < P.natDegree :=
  hm.natDegree_pos.mpr fun h => hi.not_isUnit (h.symm ▸ isUnit_one)

theorem mem_solutions {n : ℕ} {F A : Poly} :
    A ∈ solutions n F ↔ monicAt (n-1) A ∧ Irreducible A ∧ Irreducible (F-A) := by
  rw [solutions, mem_filter, mem_monics]
  rfl

theorem count_eq_ncard (n : ℕ) (F : Poly) :
    primePairCount n F = Set.ncard {A | monicAt (n-1) A ∧ Irreducible A ∧ Irreducible (F-A)} := by
  have he : (↑(solutions n F) : Set Poly) = {A | monicAt (n-1) A ∧ Irreducible A ∧ Irreducible (F-A)} :=
    Set.ext fun _ => mem_solutions
  rw [← he, Set.ncard_coe_finset]
  rfl

theorem other_degree {n : ℕ} (hn : 0 < n) {F A : Poly} (hF : monicAt n F)
    (hA : monicAt (n-1) A) : monicAt n (F-A) := by
  have hlt : A.natDegree < F.natDegree := by rw [hA.2, hF.2]; omega
  exact ⟨hF.1.sub_of_left (degree_lt_degree hlt), (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hF.2⟩

end
end OddGoldbach

end FFDefinitions

section FFSingular

/-! A uniform, explicit lower bound for every finite singular product. -/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

theorem card_monics (d : ℕ) : (monics d).card = 𝓺^d := by
  have he : (↑(monics d) : Set Poly) = {P | P.Monic ∧ P.natDegree = d} :=
    Set.ext fun _ => mem_monics
  rw [← Set.ncard_coe_finset, he, ← Nat.card_coe_set_eq]
  exact OddGoldbach.Crt.mc d

theorem layer_card {s : Finset Poly} {d : ℕ} (h : ∀ P ∈ s, P.Monic ∧ P.natDegree = d) :
    (s.card : ℝ) ≤ (𝓺:ℝ)^d := by
  have ht : s ⊆ monics d := fun P hp => mem_monics.mpr (h P hp)
  have h' := (card_le_card ht).trans_eq (card_monics d)
  exact_mod_cast h'

theorem prime_norm {P : Poly} (hp : 0 < P.natDegree) : (3 : ℝ) ≤ (𝓺:ℝ)^P.natDegree := by
  refine order_ge_real.trans ?_
  simpa only [pow_one] using
    (pow_le_pow_right₀ order_gt_one_real.le (show 1 ≤ P.natDegree from hp))

def loss (P : Poly) : ℝ := (9/4) / ((𝓺:ℝ)^P.natDegree)^2

theorem localWeight_pos (F P : Poly) (hp : 0 < P.natDegree) : 0 < localWeight F P := by
  unfold localWeight
  have h := prime_norm hp
  rw [sub_pos, div_lt_iff₀ (by positivity), one_mul]
  split <;> linarith

theorem adjustedWeight_eq (F P : Poly) (hp : 0 < P.natDegree) :
    adjustedWeight F P =
      if P ∣ F then 1 + 1 / ((𝓺:ℝ)^P.natDegree-1)
      else 1 - 1 / ((𝓺:ℝ)^P.natDegree-1)^2 := by
  have h := prime_norm hp
  unfold adjustedWeight localWeight
  generalize (𝓺:ℝ)^P.natDegree = q at *
  have hq : 0 < q-1 := by linarith
  have hq' : 0 < q := by linarith
  have hq'' : 0 < 1-1/q := sub_pos.mpr ((div_lt_iff₀ hq').mpr (by linarith))
  split <;> field_simp <;> ring

theorem adjustedWeight_ge (F P : Poly) (hp : 0 < P.natDegree) :
    1 - loss P ≤ adjustedWeight F P := by
  rw [adjustedWeight_eq F P hp, loss]
  have h := prime_norm hp
  generalize (𝓺:ℝ)^P.natDegree = q at *
  have hq : 0 < q-1 := by linarith
  have hq' : 0 < q := by linarith
  split
  · exact (sub_le_self 1 (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  · apply sub_le_sub_left
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (q-3)]

theorem loss_nonneg (P : Poly) : 0 ≤ loss P := by unfold loss; positivity

theorem loss_le {P : Poly} (hp : 0 < P.natDegree) : loss P ≤ 1/4 := by
  unfold loss
  rw [div_le_iff₀ (by positivity)]
  nlinarith [prime_norm hp]

theorem geometric_tail (d : ℕ) :
    ∑ i ∈ range d, (9/4:ℝ) / 3^(i+2) ≤ 3/8 := by
  have h (l : ℕ) :
      ∑ i ∈ range l, (9/4:ℝ) / 3^(i+2) = 3/8 - (3/8) / 3^l := by
    induction l with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ, pow_succ]
      ring
  rw [h d]
  exact sub_le_self _ (by positivity)

theorem loss_tail (s : Finset Poly) (d : ℕ)
    (hs : ∀ P ∈ s, P.Monic ∧ 2 ≤ P.natDegree ∧ P.natDegree ≤ d) :
    ∑ P ∈ s, loss P ≤ 3/8 := by
  have hm : ∀ P ∈ s, P.natDegree-2 ∈ range d := by
    intro P hP
    obtain ⟨_,ht,hu⟩ := hs P hP
    rw [mem_range]
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun P : Poly => P.natDegree - 2) hm]
  refine le_trans ?_ (geometric_tail d)
  refine sum_le_sum fun i _ => ?_
  let t := s.filter fun P => P.natDegree-2 = i
  have ht (P : Poly) (hP : P ∈ t) : P.Monic ∧ P.natDegree = i+2 := by
    obtain ⟨hPs, he⟩ := mem_filter.mp hP
    obtain ⟨hM,ha,_⟩ := hs P hPs
    exact ⟨hM,by omega⟩
  let q : ℝ := (𝓺:ℝ)^(i+2)
  have hq : 0 < q := by unfold q; positivity
  calc
    ∑ P ∈ t, loss P = (t.card:ℝ)*((9/4)/q^2) := by
      rw [sum_congr rfl (g := fun _ => (9/4:ℝ)/q^2) (fun P hp => by
        rw [loss,(ht P hp).2]), sum_const, nsmul_eq_mul]
    _ ≤ q*((9/4)/q^2) := mul_le_mul_of_nonneg_right (layer_card ht) (by positivity)
    _ = (9/4)/q := by field_simp
    _ ≤ (9/4:ℝ)/3^(i+2) := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (pow_le_pow_left₀ (by norm_num) order_ge_real _)


theorem loss_product (s : Finset Poly) (hs : ∀ P ∈ s, 0 < P.natDegree) :
    1 - ∑ P ∈ s, loss P ≤ ∏ P ∈ s, (1 - loss P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert P t hPt ih =>
    have hp := loss_le (hs P (mem_insert_self _ _))
    have ht := ih (fun R hR => hs R (mem_insert_of_mem hR))
    rw [prod_insert hPt, sum_insert hPt]
    have hw := mul_le_mul_of_nonneg_left ht (show 0 ≤ 1 - loss P by linarith)
    have h₀ := mul_nonneg (loss_nonneg P) (sum_nonneg (s := t) (fun A _ => loss_nonneg A))
    nlinarith only [hw, h₀]

theorem degree_one_part (s : Finset Poly) (F : Poly)
    (hs : ∀ P ∈ s, P.Monic ∧ P.natDegree = 1) :
    (3/4:ℝ)^3 ≤ ∏ P ∈ s, adjustedWeight F P := by
  have hs' : s.card ≤ 𝓺 := by
    have h := layer_card hs
    rw [pow_one] at h
    exact_mod_cast h
  by_cases ht : s.card ≤ 3
  case neg =>
    have hq : (4:ℝ) ≤ 𝓺 := by exact_mod_cast (show 4 ≤ 𝓺 from by omega)
    have hsc : (s.card:ℝ) ≤ 𝓺 := by exact_mod_cast hs'
    have h (P : Poly) (hp : P ∈ s) : 0 < P.natDegree := by
      rw [(hs P hp).2]; exact Nat.zero_lt_one
    have hL : ∑ P ∈ s, loss P ≤ 9/16 := by
      rw [sum_congr rfl (g := fun _ => (9/4:ℝ)/(𝓺:ℝ)^2) (fun P hp => by
        rw [loss,(hs P hp).2,pow_one]),sum_const,nsmul_eq_mul,← mul_div_assoc,
        div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 𝓺 by positivity) (sub_nonneg.mpr hq)]
    refine le_trans ?_ ((loss_product s h).trans ?_)
    · linarith only [hL]
    · exact prod_le_prod₀ (fun P hp => by linarith only [loss_le (h P hp)])
        fun P hp => adjustedWeight_ge _ _ (h P hp)
  calc
    _ ≤ (3/4:ℝ)^s.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) ht
    _ = ∏ _P ∈ s, (3/4:ℝ) := (prod_const _).symm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => by norm_num) fun P hP => ?_
      have hp : 0 < P.natDegree := by rw [(hs P hP).2]; exact Nat.zero_lt_one
      exact le_trans (by linarith only [loss_le hp]) (adjustedWeight_ge F P hp)

theorem degree_two_up (s : Finset Poly) (F : Poly) (d : ℕ)
    (hs : ∀ P ∈ s, P.Monic ∧ 2 ≤ P.natDegree ∧ P.natDegree ≤ d) :
    (5/8:ℝ) ≤ ∏ P ∈ s, adjustedWeight F P := by
  have h (P : Poly) (hp : P ∈ s) : 0 < P.natDegree := by
    have := (hs P hp).2.1
    omega
  refine le_trans ?_ ((loss_product s h).trans ?_)
  · linarith only [loss_tail s d hs]
  · exact prod_le_prod₀ (fun P hp => by linarith only [loss_le (h P hp)])
      fun P hp => adjustedWeight_ge _ _ (h P hp)

theorem singular_lower (d : ℕ) (F : Poly) : 1/4 ≤ singular d F := by
  let s := primeSet d
  have hl := degree_one_part (s.filter fun P => P.natDegree = 1) F fun P hP =>
    ⟨(mem_primeSet.mp (mem_filter.mp hP).1).1, (mem_filter.mp hP).2⟩
  have ht := degree_two_up (s.filter fun P => ¬P.natDegree = 1) F d (by
    intro P hP
    obtain ⟨hp, he⟩ := mem_filter.mp hP
    obtain ⟨hm, hi, hd⟩ := mem_primeSet.mp hp
    have hpos := prime_deg_pos hm hi
    exact ⟨hm,by omega,hd⟩)
  unfold singular
  rw [← prod_filter_mul_prod_filter_not (primeSet d) (fun P => P.natDegree = 1)]
  exact (show (1/4:ℝ) ≤ (3/4:ℝ)^3*(5/8) by norm_num).trans
    (mul_le_mul hl ht (by norm_num) ((by norm_num : (0:ℝ) ≤ (3/4:ℝ)^3).trans hl))

theorem singular_pos (d : ℕ) (F : Poly) : 0 < singular d F :=
  (by norm_num : (0:ℝ) < 1/4).trans_le (singular_lower d F)


end
end OddGoldbach

end FFSingular

section FFRows

/-!
The free vector in the exterior divisor parametrization.
Here N is the shorter degree, with E on the short summand.
Swapping the two divisors gives the other orientation.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

def vectors (m : ℕ) : Finset Poly := (polyBox m).filter fun G => G.degree < m

theorem mem_vectors {m : ℕ} {G : Poly} : G ∈ vectors m ↔ G.degree < m := by
  rw [vectors, mem_filter, mem_polyBox]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  by_cases hz : G = 0
  · simp [hz]
  rw [degree_eq_natDegree hz] at h
  exact (show G.natDegree < m by exact_mod_cast h).le

theorem card_vectors (m : ℕ) : (vectors m).card = 𝓺^m := by
  have he : (↑(vectors m) : Set Poly) = (degreeLT (𝓚) m : Set Poly) := by
    ext G
    exact mem_vectors.trans mem_degreeLT.symm
  rw [← Set.ncard_coe_finset,he,← Nat.card_coe_set_eq]
  exact (Nat.card_congr (degreeLTEquiv (𝓚) m).toEquiv).trans
    (OddGoldbach.Crt.vc m)

def rowPts (N : ℕ) (F E J : Poly) : Finset Poly :=
  (monics N).filter fun X₀ => E ∣ X₀ ∧ J ∣ F-X₀

theorem mem_rowPts {N : ℕ} {F E J G : Poly} :
    G ∈ rowPts N F E J ↔ monicAt N G ∧ E ∣ G ∧ J ∣ F-G := by
  rw [rowPts, mem_filter, mem_monics]
  rfl

theorem monicAt_degree {N : ℕ} {G : Poly} (h : monicAt N G) : G.degree = N :=
  (degree_eq_natDegree h.1.ne_zero).trans (by rw [h.2])

theorem monicAt_add {N : ℕ} {G R : Poly} (h : monicAt N G) (hr : R.degree < N) :
    monicAt N (G+R) := by
  rw [← monicAt_degree h] at hr
  exact ⟨h.1.add_of_left hr,(natDegree_add_eq_left_of_degree_lt hr).trans h.2⟩

theorem diff_degree {N : ℕ} {G R : Poly} (h : monicAt N G) (h' : monicAt N R) :
    (G-R).degree < N := by
  rw [← monicAt_degree h]
  exact degree_sub_lt_left ((monicAt_degree h).trans (monicAt_degree h').symm)
    h.1.ne_zero (h.1.trans h'.1.symm)

theorem small_mul_iff {N : ℕ} {D G : Poly} (hD : D ≠ 0) (hd : D.natDegree ≤ N) :
    (D*G).degree < N ↔ G.degree < ↑(N-D.natDegree) := by
  by_cases hG : G = 0
  · simp [hG]
  rw [degree_eq_natDegree (mul_ne_zero hD hG), natDegree_mul hD hG, degree_eq_natDegree hG]
  norm_cast
  omega

theorem affine_origin {N : ℕ} (F : Poly) {E J : Poly}
    (hE : E.Monic) (hJ : J.Monic) (hc : IsCoprime E J)
    (hd : (E*J).natDegree ≤ N) :
    ∃ A C : Poly, E*A+J*C=F ∧ monicAt N (E*A) := by
  obtain ⟨u,v,huv⟩ := hc
  let D := E*J
  let R := E*(u*F)
  let m := N-D.natDegree
  let w := X^m - R /ₘ D
  refine ⟨u*F+J*w,v*F-E*w,?_,?_⟩
  · calc
      _ = (u*E+v*J)*F := by ring
      _ = F := by rw [huv,one_mul]
  have hD : D.Monic := hE.mul hJ
  have hq : monicAt N (D*X^m) := by
    refine ⟨hD.mul (monic_X_pow _),?_⟩
    rw [natDegree_mul hD.ne_zero (monic_X_pow _).ne_zero,natDegree_X_pow]
    exact Nat.add_sub_of_le hd
  have hr : (R %ₘ D).degree < N :=
    (degree_modByMonic_lt R hD).trans_le ((degree_eq_natDegree hD.ne_zero).le.trans
      (by exact_mod_cast hd))
  have he : E*(u*F+J*w) = D*X^m + R %ₘ D := by
    rw [modByMonic_eq_sub_mul_div]
    dsimp only [w,R,D]
    ring
  rw [he]
  exact monicAt_add hq hr

theorem affine_mem {N : ℕ} {F E J A C : Poly} (hE : E.Monic) (hJ : J.Monic)
    (hd : (E*J).natDegree ≤ N) (he : E*A+J*C=F) (hm : monicAt N (E*A))
    {x : Poly} (hx : x ∈ vectors (N-(E*J).natDegree)) :
    E*(A+J*x) ∈ rowPts N F E J := by
  have hdeg := (small_mul_iff (hE.mul hJ).ne_zero hd).mpr (mem_vectors.mp hx)
  rw [mem_rowPts]
  refine ⟨?_,dvd_mul_right _ _,C-E*x,?_⟩
  · rw [mul_add, ← mul_assoc]
    exact monicAt_add hm hdeg
  · rw [← he]
    ring

theorem affine_exists {N : ℕ} {F E J A C : Poly} (hE : E.Monic) (hJ : J.Monic)
    (hc : IsCoprime E J) (hd : (E*J).natDegree ≤ N) (he : E*A+J*C=F)
    (hm : monicAt N (E*A)) {G : Poly} (hG : G ∈ rowPts N F E J) :
    ∃ x ∈ vectors (N-(E*J).natDegree), E*(A+J*x) = G ∧ J*(C-E*x) = F-G := by
  obtain ⟨hg,hgE,hgJ⟩ := mem_rowPts.mp hG
  have hdv : E*J ∣ G-E*A := by
    refine hc.mul_dvd (dvd_sub hgE (dvd_mul_right _ _)) ?_
    rw [show G-E*A = J*C-(F-G) by rw [← he]; ring]
    exact dvd_sub (dvd_mul_right _ _) hgJ
  obtain ⟨x,hx⟩ := hdv
  have hl := diff_degree hg hm
  rw [hx] at hl
  refine ⟨x,mem_vectors.mpr ((small_mul_iff (hE.mul hJ).ne_zero hd).mp hl),?_,?_⟩
  · rw [mul_add,← mul_assoc,← hx]
    ring
  · rw [← he]
    linear_combination hx

theorem row_image {N : ℕ} {F E J A C : Poly} (hE : E.Monic) (hJ : J.Monic)
    (hc : IsCoprime E J) (hd : (E*J).natDegree ≤ N) (he : E*A+J*C=F)
    (hm : monicAt N (E*A)) :
    rowPts N F E J =
      (vectors (N-(E*J).natDegree)).image fun x => E*(A+J*x) := by
  ext G
  rw [mem_image]
  constructor
  · intro hG
    obtain ⟨x,hx,hgx,_⟩ := affine_exists hE hJ hc hd he hm hG
    exact ⟨x,hx,hgx⟩
  · rintro ⟨x,hx,rfl⟩
    exact affine_mem hE hJ hd he hm hx

theorem affine_injective {E J : Poly} (hE : E.Monic) (hJ : J.Monic) (A : Poly) :
    Function.Injective (fun x => E*(A+J*x)) :=
  fun _ _ h => mul_left_cancel₀ hJ.ne_zero (add_left_cancel (mul_left_cancel₀ hE.ne_zero h))

theorem row_card {N : ℕ} (F : Poly) {E J : Poly}
    (hE : E.Monic) (hJ : J.Monic) (hc : IsCoprime E J)
    (hd : (E*J).natDegree ≤ N) :
    (rowPts N F E J).card = 𝓺^(N-E.natDegree-J.natDegree) := by
  obtain ⟨A,C,he,hm⟩ := affine_origin F hE hJ hc hd
  rw [row_image hE hJ hc hd he hm,card_image_of_injective _ (affine_injective hE hJ A),
    card_vectors,natDegree_mul hE.ne_zero hJ.ne_zero,Nat.sub_sub]


end
end OddGoldbach

end FFRows

section FFVectorCrt

/-!
A degree-limited Chinese remainder formula for arbitrary local sets.
We transfer the monic CRT bijection in FfsumCrt to the free vector x
by translation, including the resulting shift of each residue.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open OddGoldbach.Crt

def toMonic (d : ℕ) : {x : Poly // x ∈ vectors d} ≃ M d where
  toFun x := ⟨X^d + x.val, monicAt_add ⟨monic_X_pow d,natDegree_X_pow d⟩ (mem_vectors.mp x.property)⟩
  invFun p := ⟨p.val - X^d, mem_vectors.mpr
    (diff_degree (N := d) p.property ⟨monic_X_pow d,natDegree_X_pow d⟩)⟩
  left_inv x := Subtype.ext (by change X^d + x.val - X^d = x.val; abel)
  right_inv p := Subtype.ext (by change X^d + (p.val-X^d) = p.val; abel)

def vectorCrt (d : ℕ) (S : Finset Poly) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ S, P.natDegree) ≤ d) : {x : Poly // x ∈ vectors d} ≃ B S d :=
  ((toMonic d).trans (Equiv.ofBijective _ (bij S hs hd))).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight
      (fun P : S => Equiv.addRight (-AdjoinRoot.mk P.val (X^d)))))

theorem vectorCrt_apply (d : ℕ) (S : Finset Poly) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ S, P.natDegree) ≤ d) (x : {x : Poly // x ∈ vectors d}) (P : S) :
    (vectorCrt d S hs hd x).2 P = AdjoinRoot.mk P.val x.val := by
  change AdjoinRoot.mk P.val (X^d+x.val) + -AdjoinRoot.mk P.val (X^d) = _
  rw [map_add]
  abel

def selected (d : ℕ) (S : Finset Poly) (U : ∀ P : Poly, Set (AdjoinRoot P)) : Finset Poly :=
  (vectors d).filter (fun x => ∀ P ∈ S, AdjoinRoot.mk P x ∈ U P)

theorem crt_count (d : ℕ) (S : Finset Poly) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ S, P.natDegree) ≤ d) (U : ∀ P : Poly, Set (AdjoinRoot P)) :
    (selected d S U).card =
      𝓺^(d - ∑ P ∈ S, P.natDegree) * ∏ P ∈ S, (U P).ncard := by
  let a := fun x : Poly => ∀ P ∈ S, AdjoinRoot.mk P x ∈ U P
  let b := fun y : ((P : S) → AdjoinRoot P.val) => ∀ P : S, y P ∈ U P.val
  have he : (↑(selected d S U) : Set Poly) = {x : Poly | x ∈ vectors d ∧ a x} :=
    Set.ext fun _ => mem_filter
  have h (x : {x : Poly // x ∈ vectors d}) : a x.val ↔ b (vectorCrt d S hs hd x).2 := by
    simp only [a,b,vectorCrt_apply,Subtype.forall]
  rw [← Set.ncard_coe_finset,he,← Nat.card_coe_set_eq]
  change Nat.card {x : Poly // x ∈ vectors d ∧ a x} = _
  rw [← Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ vectors d) a)]
  rw [Nat.card_congr (Equiv.subtypeEquiv (p := fun x => a x.val)
    (q := fun y => b y.2) (vectorCrt d S hs hd) h),splitCard b,vc]
  congr 1
  unfold b
  rw [Nat.card_congr (Equiv.subtypePiEquivPi
    (p := fun P : S => fun y : AdjoinRoot P.val => y ∈ U P.val)),Nat.card_pi]
  rw [← prod_coe_sort S (fun P => (U P).ncard)]
  exact prod_congr rfl fun P _ => Nat.card_coe_set_eq (U P.val)

def freq (P : Poly) (U : Set (AdjoinRoot P)) : ℝ := U.ncard / (𝓺:ℝ)^P.natDegree

theorem crt_freq (d : ℕ) (S : Finset Poly) (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∑ P ∈ S, P.natDegree) ≤ d) (U : ∀ P : Poly, Set (AdjoinRoot P)) :
    ((selected d S U).card:ℝ) = (𝓺:ℝ)^d * ∏ P ∈ S, freq P (U P) := by
  rw [crt_count d S hs hd U]
  push_cast
  simp only [freq,prod_div_distrib,prod_pow_eq_pow_sum]
  rw [← mul_div_assoc,eq_div_iff (by positivity),mul_right_comm,← pow_add,
    Nat.sub_add_cancel hd]

end
end OddGoldbach

end FFVectorCrt

section FFMassTransfer

/-!
Transfer to the exact monic, adjacent-degree and ncard conventions of the desk.
The lower bound in this module is a hypothesis of a reduction.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section


def Mass : Prop := (by
  classical
  exact
    let M := fun (j : ℕ) (P : Polynomial (𝓚)) => P.Monic ∧ P.natDegree = j
    let R := fun (n : ℕ) (H : Polynomial (𝓚)) =>
      {Q | M (n-1) Q ∧ Irreducible Q ∧ Irreducible (H-Q)}
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ H, M n H →
    c * (𝓺:ℝ)^(n-1) ≤ (n:ℝ)^2 * (R n H).ncard)

def Witnesses : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ F, monicAt n F →
    ∃ P Q, monicAt n P ∧ monicAt (n-1) Q ∧ Irreducible P ∧ Irreducible Q ∧ F = P + Q

def normalized (n : ℕ) (F : Poly) : ℝ :=
  (n:ℝ) * (n-1 : ℕ) * primePairCount n F /
    ((𝓺:ℝ)^(n-1) * singular n F)

def UniformLower (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ F, monicAt n F → c ≤ normalized n F

theorem normalized_le_iff (c : ℝ) (n : ℕ) (F : Poly) :
    c ≤ normalized n F ↔
      c * ((𝓺:ℝ)^(n-1) * singular n F) ≤ (n:ℝ) * (n-1 : ℕ) * primePairCount n F :=
  le_div_iff₀ (mul_pos (by positivity) (singular_pos n F))

theorem count_bound {c : ℝ} (hc : 0 ≤ c) {n : ℕ} {F : Poly} (h : c ≤ normalized n F) :
    c/4 * (𝓺:ℝ)^(n-1) ≤ (n:ℝ)^2 * primePairCount n F := by
  have hq : ((n-1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  calc
    _ = c * ((𝓺:ℝ)^(n-1) * (1/4)) := by ring
    _ ≤ c * ((𝓺:ℝ)^(n-1) * singular n F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (singular_lower n F) (by positivity)) hc
    _ ≤ _ := (normalized_le_iff c n F).mp h
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity)

theorem mass_of_normalized {c : ℝ} (hc : 0 < c) (h : UniformLower c) : Mass := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨c/4,by positivity,N,fun n hn F hF => ?_⟩
  have hB := count_bound hc.le (hN n hn F hF)
  rw [count_eq_ncard] at hB
  exact hB

theorem pairs_of_mass (h : Mass) : Witnesses := by
  obtain ⟨c,hc,N,hN⟩ := h
  refine ⟨max N 1,fun n hn F hF => ?_⟩
  have hpos : 0 < n := (le_max_right N _).trans hn
  have hbound : c * (𝓺:ℝ)^(n-1) ≤ (n:ℝ)^2 * primePairCount n F := by
    rw [count_eq_ncard]
    exact hN n ((le_max_left ..).trans hn) F hF
  have hnz : primePairCount n F ≠ 0 := by
    intro he
    rw [he,Nat.cast_zero,mul_zero] at hbound
    exact (not_le_of_gt (by positivity)) hbound
  obtain ⟨Q,hQ⟩ := card_pos.mp (Nat.pos_of_ne_zero hnz : 0 < (solutions n F).card)
  obtain ⟨hm,hi,hj⟩ := mem_solutions.mp hQ
  exact ⟨F-Q,Q,other_degree hpos hF hm,hm,hj,hi,(sub_add_cancel _ _).symm⟩

theorem uniform_of_liminf
    (h : ∀ c : ℝ, c < 1/6 → UniformLower c) : Mass ∧ Witnesses := by
  have hh := mass_of_normalized (by norm_num : (0:ℝ)<1/12) (h (1/12) (by norm_num))
  exact ⟨hh,pairs_of_mass hh⟩


end
end OddGoldbach

end FFMassTransfer

section FFInfinite

/-!
The infinite product is taken in order of increasing degree.
For a nonzero target its tail begins to decrease as soon as all its prime
divisors have been included. The elementary estimates below are uniform in F.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Filter
open scoped Topology

theorem adjustedWeight_pos {P : Poly} (F : Poly) (hp : 0 < P.natDegree) :
    0 < adjustedWeight F P :=
  lt_of_lt_of_le (by linarith only [loss_le hp]) (adjustedWeight_ge F P hp)

theorem extra_primes {a b : ℕ} {P : Poly} (hp : P ∈ primeSet b \ primeSet a) :
    P.Monic ∧ Irreducible P ∧ a < P.natDegree ∧ P.natDegree ≤ b := by
  obtain ⟨hb,ha⟩ := mem_sdiff.mp hp
  obtain ⟨hm,hi,hb⟩ := mem_primeSet.mp hb
  exact ⟨hm,hi,lt_of_not_ge fun h => ha (mem_primeSet.mpr ⟨hm,hi,h⟩),hb⟩

theorem singular_tail_lower {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (F : Poly) :
    5/8 * singular a F ≤ singular b F := by
  have h : (5/8:ℝ) ≤ ∏ P ∈ primeSet b \ primeSet a, adjustedWeight F P := by
    apply degree_two_up _ _ b
    intro P hp
    obtain ⟨hm,_,hl,hu⟩ := extra_primes hp
    exact ⟨hm,by omega,hu⟩
  exact (mul_le_mul_of_nonneg_right h (singular_pos a F).le).trans_eq
    (prod_sdiff (primeSet_mono hab))

theorem singular_tail_upper {a b : ℕ} (hab : a ≤ b) {F : Poly} (hF : F ≠ 0)
    (hdeg : F.natDegree ≤ a) : singular b F ≤ singular a F := by
  have hp (P : Poly) (hP : P ∈ primeSet b \ primeSet a) :
      0 < adjustedWeight F P ∧ adjustedWeight F P ≤ 1 := by
    obtain ⟨hm,hi,hl,_⟩ := extra_primes hP
    have h0 := prime_deg_pos hm hi
    have hnd : ¬P ∣ F := fun h => hl.not_ge ((natDegree_le_of_dvd h hF).trans hdeg)
    refine ⟨adjustedWeight_pos _ h0,?_⟩
    rw [adjustedWeight_eq F P h0, ite_eq_right hnd]
    exact sub_le_self _ (by positivity)
  have h := prod_le_one₀ (fun P hP => (hp P hP).1.le) (fun P hP => (hp P hP).2)
  exact (prod_sdiff (f := adjustedWeight F) (primeSet_mono hab)).symm.le.trans
    (mul_le_of_le_one_left (singular_pos a F).le h)

def singularLimit (F : Poly) : ℝ := ⨅ k : ℕ, singular (k+F.natDegree) F

theorem singular_tendsto {F : Poly} (hF : F ≠ 0) :
    Tendsto (fun d : ℕ => singular d F) atTop (𝓝 (singularLimit F)) := by
  rw [← tendsto_add_atTop_iff_nat F.natDegree]
  apply tendsto_atTop_ciInf
  · intro a b hab
    exact singular_tail_upper (Nat.add_le_add_right hab _) hF (Nat.le_add_left _ _)
  · refine ⟨1/4, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact singular_lower _ _

theorem singularLimit_lower (F : Poly) : 1/4 ≤ singularLimit F :=
  le_ciInf (fun _ => singular_lower _ F)

theorem singularLimit_pos (F : Poly) : 0 < singularLimit F :=
  (by norm_num : (0:ℝ) < 1/4).trans_le (singularLimit_lower F)

theorem above_cutoff {F : Poly} (hF : F ≠ 0) {a : ℕ} (ha : 1 ≤ a) :
    5/8 * singular a F ≤ singularLimit F := by
  apply ge_of_tendsto (singular_tendsto hF)
  exact (eventually_ge_atTop a).mono fun b hab => singular_tail_lower ha hab F

def ratio (n : ℕ) (F : Poly) : ℝ :=
  (n:ℝ) * (n-1 : ℕ) * primePairCount n F /
    ((𝓺:ℝ)^(n-1) * singularLimit F)

def minRatio (n : ℕ) : ℝ := sInf {r : ℝ | ∃ F, monicAt n F ∧ r = ratio n F}

theorem ratio_nonneg (n : ℕ) (F : Poly) : 0 ≤ ratio n F :=
  div_nonneg (by positivity) (mul_nonneg (by positivity) (singularLimit_pos F).le)

theorem minRatio_nonneg (n : ℕ) : 0 ≤ minRatio n := by
  apply le_csInf
  · exact ⟨_, (X:Poly)^n, ⟨monic_X_pow _, natDegree_X_pow _⟩, rfl⟩
  · rintro _ ⟨F,_,rfl⟩
    exact ratio_nonneg n F

theorem minRatio_le {n : ℕ} {F : Poly} (hm : monicAt n F) :
    minRatio n ≤ ratio n F := by
  apply csInf_le _ (show ratio n F ∈ {r : ℝ | ∃ F, monicAt n F ∧ r = ratio n F} from ⟨F,hm,rfl⟩)
  refine ⟨0,?_⟩
  rintro _ ⟨G,_,rfl⟩
  exact ratio_nonneg n G

theorem limit_to_normalized {c : ℝ} (hc : 0 ≤ c) (h : c < liminf minRatio atTop) :
    UniformLower (c * (5/8)) := by
  have hb : atTop.IsBoundedUnder (· ≥ ·) minRatio :=
    ⟨0,eventually_map.mpr (Eventually.of_forall minRatio_nonneg)⟩
  filter_upwards [eventually_lt_of_lt_liminf h hb, eventually_ge_atTop (1:ℕ)] with n hr hn
  intro F hm
  have hF := hm.1.ne_zero
  have hmain := (le_div_iff₀ (mul_pos (pow_pos order_pos_real (n-1))
    (singularLimit_pos F))).mp (hr.le.trans (minRatio_le hm))
  apply (normalized_le_iff _ _ _).mpr
  refine le_trans ?_ hmain
  rw [mul_assoc, mul_left_comm (5/8:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (above_cutoff hF hn) (by positivity)) hc

theorem mass_of_positive_liminf (h : 0 < liminf minRatio atTop) : Mass := by
  obtain ⟨c,hc,hh⟩ := exists_between h
  exact mass_of_normalized (by positivity) (limit_to_normalized hc.le hh)

theorem transfer_from_one_sixth (h : 1/6 ≤ liminf minRatio atTop) : Mass ∧ Witnesses := by
  have hm := mass_of_positive_liminf (lt_of_lt_of_le (by norm_num) h)
  exact ⟨hm,pairs_of_mass hm⟩


end
end OddGoldbach

end FFInfinite

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFScreenError in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFBands

/-!
The dyadic sieve in odd characteristic. The three possible degree one
places are handled exactly. At all other places the event probability
is at most two ninths. This calculation uses only the elementary upper
bound on the number of primes in one degree.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open GoldbachF2tExp2CorrAux.Part27a1 GoldbachF2tExp2CorrAux.Part27b2A
open SuperPolyChar2.Part52LocalDensity SuperPolyChar2.Part52DyadicModel

def badProb (F P : Poly) : ℝ := (if P ∣ F then 1 else 2 : ℝ) / (𝓺:ℝ)^P.natDegree

theorem badProb_nonneg (F P : Poly) : 0 ≤ badProb F P := by
  unfold badProb
  split <;> positivity

theorem badProb_le (F P : Poly) : badProb F P ≤ 2 / (𝓺:ℝ)^P.natDegree := by
  unfold badProb
  exact div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity)

theorem in_primeBand {K : Type*} [Field K] [Fintype K] {a z : ℕ} {P : K[X]} :
    P ∈ primeBand K a z ↔ ∃ d ∈ Icc a z, P ∈ monicIrredFinsetK K d :=
  mem_biUnion

theorem in_bin {K : Type*} [Field K] [Fintype K] {z j : ℕ} {P H : K[X]} :
    P ∈ bin H z j ↔ P ∈ densityPrimes H z ∧ P ∈ primeBand K (lo z j) (hi z j) :=
  mem_inter

/-- Only small norms need to be treated exactly instead of by truncation. -/
def tinyCut := if 𝓺 ≤ 7 then 1 else 0

def tinyProduct : Poly := ∏ P ∈ primeSet tinyCut, P

theorem tiny_le : tinyCut ≤ 1 := by unfold tinyCut; split <;> omega

theorem tiny_subset {z : ℕ} (hz : 1 ≤ z) : primeSet tinyCut ⊆ primeSet z :=
  primeSet_mono (tiny_le.trans hz)

theorem primeSet_zero : primeSet 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro P hp
  obtain ⟨hm,hi,hd⟩ := mem_primeSet.mp hp
  exact (prime_deg_pos hm hi).not_ge hd

theorem norm_of_extra {n : ℕ} (h : tinyCut < n) : 9 ≤ 𝓺 ^ n := by
  have hq := order_ge
  have ho := Nat.odd_iff.mp order_odd
  unfold tinyCut at h
  split at h
  · exact le_trans (by decide : 9 ≤ (3:ℕ)^2)
      ((Nat.pow_le_pow_left hq 2).trans (Nat.pow_le_pow_right order_pos h))
  · have he : 9 ≤ 𝓺 := by omega
    exact he.trans (by simpa using Nat.pow_le_pow_right order_pos (show 1 ≤ n by omega))

theorem norm_of_extra_real {n : ℕ} (h : tinyCut < n) : (3:ℝ)^2 ≤ (𝓺:ℝ)^n := by
  norm_num
  exact_mod_cast norm_of_extra h

theorem density_eq (z : ℕ) : densityPrimes tinyProduct z = primeSet z \ primeSet tinyCut := by
  ext P
  constructor
  · intro hp
    obtain ⟨hm,hnd,_⟩ := mem_filter.mp hp
    obtain ⟨d,hd,hh⟩ := in_primeBand.mp hm
    obtain ⟨hu,hv,rfl⟩ := mem_monicIrredFinsetK_iff.mp hh
    exact mem_sdiff.mpr ⟨mem_primeSet.mpr ⟨hu,hv,(mem_Icc.mp hd).2⟩,
      fun h => hnd (Finset.dvd_prod_of_mem (fun R : Poly => R) h)⟩
  · intro hp
    obtain ⟨hu,hv,hl,hr⟩ := extra_primes hp
    refine mem_filter.mpr ⟨in_primeBand.mpr ⟨P.natDegree,mem_Icc.mpr ⟨by omega,hr⟩,
      mem_monicIrredFinsetK_iff.mpr ⟨hu,hv,rfl⟩⟩,?_,?_⟩
    · intro h
      obtain ⟨R,hR,hpr⟩ := (hv.prime.dvd_finsetProd_iff (fun R : Poly => R)).mp h
      obtain ⟨hm,_,hd⟩ := mem_primeSet.mp hR
      exact hl.not_ge ((natDegree_le_of_dvd hpr hm.ne_zero).trans hd)
    · rw [qK,order_card]
      exact (show 4 ≤ 9 by decide).trans (norm_of_extra hl)

theorem band_info {z j : ℕ} {P : Poly} (hp : P ∈ bin tinyProduct z j) :
    P.Monic ∧ Irreducible P ∧ tinyCut < P.natDegree ∧ P.natDegree ∈ Icc (lo z j) (hi z j) := by
  obtain ⟨hm,hb⟩ := in_bin.mp hp
  rw [density_eq] at hm
  obtain ⟨hu,hv,hl,_⟩ := extra_primes hm
  obtain ⟨d,hd,hh⟩ := in_primeBand.mp hb
  exact ⟨hu,hv,hl,(mem_monicIrredFinsetK_iff.mp hh).2.2.symm ▸ hd⟩

theorem badProb_half (F : Poly) {z j : ℕ} {P : Poly} (hp : P ∈ bin tinyProduct z j) :
    badProb F P ≤ 1/2 := by
  have h : (3:ℝ)^2 ≤ (𝓺:ℝ)^P.natDegree :=
    norm_of_extra_real (band_info hp).2.2.1
  exact (badProb_le F P).trans ((div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) h).trans (by norm_num))

theorem layer_prob (F : Poly) (s : Finset Poly) (d a : ℕ) (ha : 0 < a) (had : a ≤ d)
    (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P ∧ P.natDegree = d) :
    ∑ P ∈ s, badProb F P ≤ 2/a := by
  have he := (Nat.mul_le_mul_left s.card had).trans
    (OddGoldbach.Floor.count s d (ha.trans_le had) hs)
  have h : (s.card:ℝ) * a ≤ (𝓺:ℝ)^d := by exact_mod_cast he
  calc
    _ ≤ ∑ _P ∈ s, (2:ℝ)/(𝓺:ℝ)^d := sum_le_sum fun P hP => by
      simpa only [(hs P hP).2.2] using badProb_le F P
    _ = s.card * ((2:ℝ)/(𝓺:ℝ)^d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [h]

theorem band_prob (F : Poly) (z j : ℕ) :
    ∑ P ∈ bin tinyProduct z j, badProb F P ≤ 2 := by
  let a := lo z j
  let b := hi z j
  have ha : 0 < a := Nat.zero_lt_succ _
  have hab : b < 2*a := by
    unfold b a hi lo
    rw [pow_succ,←Nat.div_div_eq_div_mul]
    omega
  have hc : ((Icc a b).card:ℝ) ≤ a := by
    exact_mod_cast (show (Icc a b).card ≤ a by rw [Nat.card_Icc]; omega)
  have hm (P : Poly) (hp : P ∈ bin tinyProduct z j) : P.natDegree ∈ Icc a b :=
    (band_info hp).2.2.2
  rw [← sum_fiberwise_of_maps_to (g := fun P : Poly => P.natDegree) hm]
  refine le_trans (b := ∑ _i ∈ Icc a b, (2:ℝ)/a) ?_ ?_
  · refine sum_le_sum fun d hd => layer_prob F _ d a ha (mem_Icc.mp hd).1 fun P hp => ?_
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    exact ⟨(band_info hs).1,(band_info hs).2.1,he⟩
  · rw [sum_const,nsmul_eq_mul,← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hc]

theorem small_deg : (∑ P ∈ primeSet tinyCut, P.natDegree) ≤ 7 := by
  unfold tinyCut
  split
  next hq =>
    have h (P : Poly) (hp : P ∈ primeSet 1) : P.Monic ∧ Irreducible P ∧ P.natDegree = 1 := by
      obtain ⟨hm,hi,hd⟩ := mem_primeSet.mp hp
      exact ⟨hm,hi,le_antisymm hd (prime_deg_pos hm hi)⟩
    rw [sum_congr rfl (g := fun _ => 1) (fun P hp => (h P hp).2.2), sum_const,smul_eq_mul]
    refine le_trans ?_ hq
    simpa using OddGoldbach.Floor.count (primeSet 1) 1 (by decide) h
  · simp [primeSet_zero]

end
end OddGoldbach

end FFBands

section FFJoint

/-!
Exact joint moments in an interval with locally specified forbidden sets.
The base set L is tested for survival. At the places of D we instead
require failure, as needed by the Bonferroni polynomial.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve

abbrev Tests := ∀ P : Poly, Set (AdjoinRoot P)

def failures (U : Tests) (S : Finset Poly) (x : Poly) : Finset Poly :=
  S.filter fun P => AdjoinRoot.mk P x ∈ U P

def survives (U : Tests) (L : Finset Poly) (x : Poly) : Prop :=
  ∀ P ∈ L, AdjoinRoot.mk P x ∉ U P

def initialWeight (U : Tests) (L : Finset Poly) (x : Poly) : ℝ :=
  if survives U L x then 1 else 0

def mixed (U : Tests) (L : Finset Poly) (P : Poly) : Set (AdjoinRoot P) :=
  if P ∈ L then (U P)ᶜ else U P

theorem survives_iff (U : Tests) (S : Finset Poly) (x : Poly) :
    survives U S x ↔ Disjoint (failures U S x) S := by
  rw [disjoint_left]
  simp only [survives,failures,mem_filter]
  grind

theorem total_count (U : Tests) (L S : Finset Poly) (d : ℕ) :
    total S (vectors d) (initialWeight U L) (failures U S) =
      ((selected d (L ∪ S) (fun P => (U P)ᶜ)).card : ℝ) := by
  let H (x : Poly) := survives U L x ∧ survives U S x
  have he : selected d (L ∪ S) (fun P => (U P)ᶜ) = (vectors d).filter H := by
    ext x
    simp only [selected,mem_filter,mem_union,Set.mem_compl_iff,H,survives]
    grind
  rw [he,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  simp only [initialWeight,clean,← survives_iff]
  split_ifs <;> simp_all only [not_and,not_true_eq_false,not_false_eq_true,
    false_implies,true_implies,one_mul,zero_mul]

theorem joint_count (U : Tests) (L S D : Finset Poly) (hd : Disjoint L S) (hs : D ⊆ S)
    (d : ℕ) :
    joint (vectors d) (initialWeight U L) (failures U S) D =
      ((selected d (L ∪ D) (mixed U L)).card : ℝ) := by
  have he : selected d (L ∪ D) (mixed U L) =
      ((vectors d).filter fun x => D ⊆ failures U S x).filter (survives U L) := by
    have h : ∀ P ∈ D, P ∉ L := fun P hp => disjoint_left.mp hd.symm (hs hp)
    ext x
    simp only [selected,mem_filter,mem_union,failures,survives,Finset.subset_iff,
      mixed]
    constructor
    · rintro ⟨hx,ha⟩
      refine ⟨⟨hx,fun P hP => ⟨hs hP,?_⟩⟩,fun P hP => ?_⟩
      · simpa only [ite_eq_right (h P hP)] using ha P (Or.inr hP)
      · simpa only [ite_eq_left hP,Set.mem_compl_iff] using ha P (Or.inl hP)
    · rintro ⟨⟨hx,ha⟩,hb⟩
      refine ⟨hx,fun P hp => ?_⟩
      rcases hp with hp|hp
      · rw [ite_eq_left hp]
        exact hb P hp
      · rw [ite_eq_right (h P hp)]
        exact (ha hp).2
  rw [he,← sum_boole]
  simp only [joint,initialWeight,sum_filter]
  exact sum_congr rfl fun x _ => by split_ifs <;> rfl

theorem joint_product (U : Tests) (L S D : Finset Poly) (hd : Disjoint L S) (hs : D ⊆ S)
    (d : ℕ) (hp : ∀ P ∈ L ∪ D, P.Monic ∧ Irreducible P)
    (hm : (∑ P ∈ L ∪ D, P.natDegree) ≤ d) :
    joint (vectors d) (initialWeight U L) (failures U S) D =
      ((𝓺:ℝ)^d * ∏ P ∈ L, freq P (U P)ᶜ) * ∏ P ∈ D, freq P (U P) := by
  rw [joint_count U L S D hd hs d,crt_freq d _ hp hm,prod_union (hd.mono_right hs),mul_assoc]
  congr 1
  refine congrArg₂ (· * ·) (prod_congr rfl fun P hP => ?_) (prod_congr rfl fun P hP => ?_)
  · rw [mixed, ite_eq_left hP]
  · rw [mixed, ite_eq_right (disjoint_left.mp hd.symm (hs hP))]

end
end OddGoldbach

end FFJoint

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFScreenError in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFVectorSieve

/-!
Sifting a free polynomial vector. The hypotheses only prescribe
the number of forbidden residues, so arbitrary translations or
invertible linear changes at the individual places are allowed.
-/

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52LocalDensity SuperPolyChar2.Part52DyadicModel
open SuperPolyChar2.Part52JointBinBound

def larger (z : ℕ) := primeSet z \ primeSet tinyCut

theorem part_all (z : ℕ) (inst : DecidableEq Poly) :
    @Finset.biUnion ℕ Poly inst (range (z+1)) (bin tinyProduct z) = larger z := by
  refine Eq.trans ?_ ((bins_partition tinyProduct z).trans (density_eq z))
  congr!

/-- The last nonempty integral layer saves at least four degrees.
This allows the fields of orders five and seven to use the same budget. -/
theorem floor_reserve (r z k : ℕ) (hz : 1 ≤ z) :
    (∑ j ∈ range r, (2*(k+j)+2)*hi z j) + 4 ≤ 4*(k+2)*z := by
  induction r generalizing z k with
  | zero =>
    simp only [range_zero,sum_empty,zero_add]
    nlinarith
  | succ r ih =>
    rw [sum_range_succ']
    have step (j : ℕ) : (2*(k+(j+1))+2)*hi z (j+1) = (2*(k+1+j)+2)*hi (z/2) j := by
      rw [hi,hi,pow_succ',← Nat.div_div_eq_div_mul,show k+(j+1)=k+1+j by omega]
    simp_rw [step]
    rw [hi,pow_zero,Nat.div_one]
    by_cases he : z = 1
    · subst z
      simp [hi]
      omega
    have ht := ih (z/2) (k+1) (by omega)
    have hle := Nat.mul_le_mul_left (2*(k+1+2)) (show 2*(z/2) ≤ z by omega)
    nlinarith only [ht,hle]

theorem degree_cost (z k : ℕ) (D : Finset Poly) (hD : D ⊆ primeSet z \ primeSet tinyCut)
    (hc : admissible (range (z+1)) (bin tinyProduct z) k D) (hz : 1 ≤ z) :
    ∑ P ∈ primeSet tinyCut ∪ D, P.natDegree ≤ 3 + 4*(k+2)*z := by
  have hd : Disjoint (primeSet tinyCut) D := sdiff_disjoint.symm.mono_right hD
  let S j := D ∩ bin tinyProduct z j
  have part : (range (z+1)).biUnion S = D := by
    ext P
    constructor
    · intro hp
      obtain ⟨j,_,hh⟩ := mem_biUnion.mp hp
      exact (mem_inter.mp hh).1
    · intro hp
      have hh : P ∈ (range (z+1)).biUnion (bin tinyProduct z) := by
        rw [part_all]
        exact hD hp
      obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hh
      exact mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hp,hh⟩⟩
  have bound : (∑ P ∈ D, P.natDegree) ≤ ∑ j ∈ range (z+1), (2*(k+j)+2)*hi z j := by
    rw [← part,Finset.sum_biUnion]
    · apply sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ _P ∈ S j, hi z j := sum_le_sum (fun P hP =>
          (mem_Icc.mp (band_info (mem_inter.mp hP).2).2.2.2).2)
        _ = (S j).card * hi z j := by simp
        _ ≤ _ := by
          apply Nat.mul_le_mul_right
          unfold S
          convert hc j hj using 2
          congr!
    · intro i _ j _ hne
      exact (bins_disjoint tinyProduct z hne).mono inter_subset_right inter_subset_right
  rw [sum_union hd]
  have h := floor_reserve (z+1) z k hz
  have := small_deg
  omega

theorem cost_large (z k : ℕ) (D : Finset Poly) (hD : D ⊆ primeSet z \ primeSet tinyCut)
    (hc : admissible (range (z+1)) (bin tinyProduct z) k D) :
    ∑ P ∈ D, P.natDegree ≤ 3 + 4*(k+2)*z := by
  by_cases hz : 1 ≤ z
  · exact (sum_le_sum_of_subset subset_union_right).trans (degree_cost z k D hD hc hz)
  · rw [show z = 0 by omega, primeSet_zero, empty_sdiff] at hD
    rw [subset_empty.mp hD, sum_empty]
    omega

theorem avoid_positive (z : ℕ) (F : Poly) : 0 < avoid z F := by
  apply prod_pos
  intro P hP
  obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hP
  exact localWeight_pos F P (prime_deg_pos hm hi)

set_option maxHeartbeats 500000 in
theorem sieve_vectors (d z k : ℕ) (F : Poly) (U : Tests) (hz : 1 ≤ z)
    (hd : 3 + 4*(k+2)*z ≤ d)
    (hsmall : ∀ P ∈ primeSet tinyCut, freq P (U P)ᶜ = localWeight F P)
    (hlarge : ∀ P ∈ primeSet z \ primeSet tinyCut, freq P (U P) = badProb F P) :
    |((selected d (primeSet z) (fun P => (U P)ᶜ)).card:ℝ) - (𝓺:ℝ)^d * avoid z F| ≤
      (𝓺:ℝ)^d * avoid z F * rate 2 k := by
  let L := primeSet tinyCut
  let S := primeSet z \ primeSet tinyCut
  let Z := (𝓺:ℝ)^d * avoid tinyCut F
  have hZ := mul_nonneg (show (0:ℝ) ≤ (𝓺:ℝ)^d by positivity) (le_of_lt (avoid_positive tinyCut F))
  have hw (x : Poly) (_ : x ∈ vectors d) : 0 ≤ initialWeight U L x := by
    unfold initialWeight
    split <;> norm_num
  have h := exact_sieve (range (z+1)) (bin tinyProduct z)
    (fun _ _ _ _ h => bins_disjoint _ _ h) k (badProb F) (badProb_nonneg F)
    (fun _ _ _ h => badProb_half F h) (by norm_num : (0:ℝ) ≤ 2)
    (fun j _ => band_prob F z j) (vectors d) (initialWeight U L) (failures U S) hZ hw
  rw [part_all,larger] at h
  have hL : L ⊆ primeSet z := tiny_subset hz
  have hu : L ∪ S = primeSet z := union_sdiff_of_subset hL
  have hprod : Z * model S (badProb F) = (𝓺:ℝ)^d * avoid z F := by
    change (𝓺:ℝ)^d * (∏ P ∈ L, localWeight F P) * (∏ P ∈ S, localWeight F P) = _
    have hid : Disjoint L S := sdiff_disjoint.symm
    rw [mul_assoc,← prod_union hid,hu]
    rfl
  have hh : ∀ D ⊆ S, admissible (range (z+1)) (bin tinyProduct z) k D →
      joint (vectors d) (initialWeight U L) (failures U S) D = Z * ∏ P ∈ D, badProb F P := by
    intro D hD hc
    have hp (P : Poly) (hP : P ∈ L ∪ D) : P.Monic ∧ Irreducible P := by
      have hP' : P ∈ primeSet z := (union_subset hL (hD.trans sdiff_subset)) hP
      obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hP'
      exact ⟨hm,hi⟩
    rw [joint_product U L S D sdiff_disjoint.symm hD d hp ((degree_cost z k D hD hc hz).trans hd)]
    rw [prod_congr rfl hsmall,prod_congr rfl (fun P hP => hlarge P (hD hP))]
    rfl
  have hh' := h hh
  rw [total_count,hu,hprod] at hh'
  exact hh'

end
end OddGoldbach

end FFVectorSieve

section FFBinaryBin

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo

namespace Trunc

theorem eval_clean (L A : Finset Poly) :
    evalPoly L (fun D => (-1:ℝ)^D.card) A = clean L A := by
  let f (P : Poly) : ℝ := if P ∈ A then -1 else 0
  have he : evalPoly L (fun D => (-1:ℝ)^D.card) A = ∏ P ∈ L, (1+f P) := by
    rw [prod_one_add]
    refine sum_congr rfl fun D _ => ?_
    by_cases h : D ⊆ A
    · simp only [ite_eq_left h]
      rw [← prod_const]
      exact prod_congr rfl fun P hp => (ite_eq_left (h hp)).symm
    · obtain ⟨P,hp,hn⟩ := not_subset.mp h
      rw [ite_eq_right h]
      exact (prod_eq_zero hp (ite_eq_right hn)).symm
  rw [he,clean]
  by_cases h : Disjoint A L
  · rw [ite_eq_left h]
    exact prod_eq_one fun P hp => by simp [f,disjoint_left.mp h.symm hp]
  · obtain ⟨P,hp,hL⟩ := not_disjoint_iff.mp h
    rw [ite_eq_right h]
    exact prod_eq_zero hL (by simp [f,hp])

theorem eval_sub (S A : Finset Poly) (w : Finset Poly → ℝ) :
    evalPoly S w A = evalPoly S w (A ∩ S) := by
  unfold evalPoly
  refine sum_congr rfl fun D hd => ?_
  have ht : D ⊆ A ∩ S ↔ D ⊆ A :=
    ⟨fun h => h.trans inter_subset_left,fun h => subset_inter h (mem_powerset.mp hd)⟩
  by_cases ha : D ⊆ A <;> simp [ht,ha]

theorem eval_union (L S A : Finset Poly) (hs : Disjoint L S)
    (u v : Finset Poly → ℝ) :
    evalPoly (L ∪ S) (fun D => u (D ∩ L)*v (D ∩ S)) A = evalPoly L u A * evalPoly S v A := by
  unfold evalPoly
  rw [sum_mul_sum,← sum_product']
  have he (z : Finset Poly × Finset Poly) (hz : z ∈ L.powerset ×ˢ S.powerset) :
      (z.1 ∪ z.2) ∩ L = z.1 ∧ (z.1 ∪ z.2) ∩ S = z.2 := by
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    have h₁ := mem_powerset.mp hl
    have h₂ := mem_powerset.mp hr
    rw [union_inter_distrib_right,union_inter_distrib_right,inter_eq_left.mpr h₁,inter_eq_left.mpr h₂,
      disjoint_iff_inter_eq_empty.mp (hs.mono_left h₁),
      disjoint_iff_inter_eq_empty.mp (hs.symm.mono_left h₂),union_empty,empty_union]
    exact ⟨rfl,rfl⟩
  symm
  apply sum_bij (fun z _ => z.1 ∪ z.2)
  · intro z hz
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hl) (mem_powerset.mp hr))
  · intro z hz w hw heq
    exact Prod.ext (by rw [← (he z hz).1,heq,(he w hw).1])
      (by rw [← (he z hz).2,heq,(he w hw).2])
  · intro D hd
    refine ⟨(D ∩ L,D ∩ S),mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,?_⟩
    exact (inter_union_distrib_left D L S).symm.trans (inter_eq_left.mpr (mem_powerset.mp hd))
  · intro z hz
    simp only [(he z hz).1,(he z hz).2,union_subset_iff]
    by_cases hl : z.1 ⊆ A <;> by_cases hr : z.2 ⊆ A <;> simp [hl,hr]
end Trunc

end
end OddGoldbach

end FFBinaryBin

section CriticalTest

/-!
# 二侧截断整除权

只保留总次数不超过 L 的互异素因子组。左右两项的准入条件分别由
A、B 决定，因此容许两边使用不同的素因子次数上限。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

/-- 二侧整除条件的截断线性组合。 -/
def testWeight (y L : ℕ) (w : Finset Poly → ℝ) (A B : Poly → Prop) (F X : Poly) : ℝ :=
  ∑ T ∈ (primeSet y).powerset.filter (fun T => (∑ Q ∈ T, Q.natDegree) ≤ L),
    if (∀ Q ∈ T, (A Q ∧ Q ∣ X) ∨ (B Q ∧ Q ∣ F-X)) then w T else 0

end
end OddGoldbach.Critical

end CriticalTest

section FFWeightCoeffs

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo

open Critical

namespace Trunc

def coeff (y k : ℕ) (T : Finset Poly) : ℝ :=
  (-1:ℝ)^(T ∩ primeSet tinyCut).card *
    binCoeff (range (y+1)) (bin tinyProduct y) (depth k) (T ∩ larger y)

theorem abs_coeff (y k : ℕ) (T : Finset Poly) : |coeff y k T| ≤ 1 := by
  rw [coeff,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact abs_binCoeff_le_one _ _ _ _

theorem coeff_support (y k : ℕ) {T : Finset Poly} (ht : T ⊆ primeSet y)
    (hn : coeff y k T ≠ 0) :
    (∑ P ∈ T, P.natDegree) ≤ 3+4*(k+2)*y := by
  by_cases hy : 1 ≤ y
  case neg =>
    rw [show y = 0 by omega,primeSet_zero] at ht
    rw [subset_empty.mp ht,sum_empty]
    omega
  unfold coeff at hn
  have hu := right_ne_zero_of_mul hn
  have h : admissible (range (y+1)) (bin tinyProduct y) k (T ∩ larger y) :=
    fun _ => binCoeff_cap hu
  have hi : T ⊆ primeSet tinyCut ∪ T ∩ larger y := by
    intro P hp
    by_cases he : P ∈ primeSet tinyCut
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_inter.mpr ⟨hp,mem_sdiff.mpr ⟨ht hp,he⟩⟩)
  exact (sum_le_sum_of_subset hi).trans (degree_cost y k _ inter_subset_right h hy)

theorem weight_eval {A B : Poly → Prop} {y k : ℕ} {F X : Poly} (W : Finset Poly)
    (hw : ∀ P ∈ primeSet y, P ∈ W ↔ (A P ∧ P ∣ X) ∨ (B P ∧ P ∣ F-X)) :
    testWeight y (3+4*(k+2)*y) (coeff y k) A B F X = evalPoly (primeSet y) (coeff y k) W := by
  rw [testWeight,sum_filter,evalPoly]
  refine sum_congr rfl fun T ht => ?_
  have hs := mem_powerset.mp ht
  have he : (∀ P ∈ T, (A P ∧ P ∣ X) ∨ (B P ∧ P ∣ F-X)) ↔ T ⊆ W :=
    ⟨fun h P hp => (hw P (hs hp)).mpr (h P hp),fun h P hp => (hw P (hs hp)).mp (h hp)⟩
  by_cases hn : coeff y k T = 0
  · simp [hn]
  · by_cases hW : T ⊆ W <;> simp [coeff_support _ _ hs hn,he,hW]

theorem weight_split (y k : ℕ) (hy : 1 ≤ y) (W : Finset Poly) :
    evalPoly (primeSet y) (coeff y k) W = clean (primeSet tinyCut) W *
      evalPoly (larger y) (binCoeff (range (y+1)) (bin tinyProduct y) (depth k)) W := by
  have he := eval_union (primeSet tinyCut) (larger y) W sdiff_disjoint.symm
    (fun D => (-1:ℝ)^D.card) (binCoeff (range (y+1)) (bin tinyProduct y) (depth k))
  rw [eval_clean,show primeSet tinyCut ∪ larger y = primeSet y from union_sdiff_of_subset
    (tiny_subset hy)] at he
  exact he

end Trunc

end
end OddGoldbach

end FFWeightCoeffs

section FFBracket

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo

namespace Trunc

variable {ι Ω : Type*}

theorem total_error (J : Finset ℕ) (B : ℕ → Finset ι)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (B i) (B j))
    (k : ℕ) (p : ι → ℝ) (h0 : ∀ i, 0 ≤ p i)
    (h1 : ∀ j ∈ J, ∀ i ∈ B j, p i ≤ 1/2)
    {C : ℝ} (hc : 0 ≤ C) (hm : ∀ j ∈ J, ∑ i ∈ B j, p i ≤ C)
    (T : Finset Ω) (w : Ω → ℝ) (A : Ω → Finset ι) {Z : ℝ} (hZ : 0 ≤ Z)
    (hw : ∀ z ∈ T, 0 ≤ w z)
    (hex : ∀ D ⊆ J.biUnion B, admissible J B k D →
      joint T w A D = Z * ∏ d ∈ D, p d) :
    let S := J.biUnion B
    (∑ x ∈ T, |w x * evalPoly S (binCoeff J B (depth k)) (A x) -
      w x * clean S (A x)|) ≤ Z * model S p * rate C k := by
  intro S
  let G := gapCoeff J B k
  have tg := transport S G T w A p Z (fun D hD hg => hex D hD fun _ => gapCoeff_cap hg)
  have hb := (model_bracket J B hd k p h0 h1 hc hm).2.2
  rw [mul_assoc Z (model S p)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hZ)
  rw [← tg]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨hl,hu⟩ := clean_bracket J B hd k (A x)
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hu (hw x hx))),← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw x hx)
  exact sub_le_comm.mp hl

end Trunc

end
end OddGoldbach

end FFBracket

section FFRowError

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo


namespace Trunc

def middle (z k : ℕ) (U : Tests) (x : Poly) : ℝ :=
  initialWeight U (primeSet tinyCut) x * evalPoly (larger z)
    (binCoeff (range (z+1)) (bin tinyProduct z) (depth k)) (failures U (larger z) x)

def direct (z : ℕ) (U : Tests) (x : Poly) : ℝ :=
  if survives U (primeSet z) x then 1 else 0

def prob (z : ℕ) (U : Tests) (p : Poly → ℝ) : ℝ :=
  (∏ P ∈ primeSet tinyCut, freq P (U P)ᶜ) * model (larger z) p

theorem direct_eq (z : ℕ) (hz : 1 ≤ z) (U : Tests) (x : Poly) :
    direct z U x = initialWeight U (primeSet tinyCut) x *
      clean (larger z) (failures U (larger z) x) := by
  have he : survives U (primeSet z) x ↔ survives U (primeSet tinyCut) x ∧ survives U (larger z) x := by
    have hs := union_sdiff_of_subset (tiny_subset hz)
    change primeSet tinyCut ∪ larger z = primeSet z at hs
    conv_lhs => rw [← hs]
    simp [survives]
    grind
  simp only [direct,initialWeight,clean,← survives_iff]
  by_cases ha : survives U (primeSet tinyCut) x <;> by_cases hb : survives U (larger z) x <;>
    simp [he,ha,hb]

theorem row_error (d z k : ℕ) (F : Poly) (U : Tests) (p : Poly → ℝ)
    (hz : 1 ≤ z) (hd : 3+4*(k+2)*z ≤ d) (h0 : ∀ P, 0 ≤ p P)
    (hp : ∀ P, p P ≤ badProb F P) (hlarge : ∀ P ∈ primeSet z \ primeSet tinyCut, freq P (U P) = p P) :
    (∑ x ∈ vectors d, |middle z k U x - direct z U x|) ≤
      (𝓺:ℝ)^d * prob z U p * rate 2 k := by
  let L := primeSet tinyCut
  let S := primeSet z \ primeSet tinyCut
  let Z := (𝓺:ℝ)^d * ∏ P ∈ L, freq P (U P)ᶜ
  have hZ : 0 ≤ Z := by
    unfold Z
    exact mul_nonneg (by positivity) (prod_nonneg fun P _ => by unfold freq; positivity)
  have hw (x : Poly) (_ : x ∈ vectors d) : 0 ≤ initialWeight U L x := by
    unfold initialWeight
    split <;> norm_num
  have h := total_error (range (z+1)) (bin tinyProduct z)
    (fun _ _ _ _ h => bins_disjoint _ _ h) k p h0
    (fun _ _ _ h => (hp _).trans (badProb_half F h)) (by norm_num : (0:ℝ) ≤ 2)
    (fun j _ => (sum_le_sum (fun P _ => hp P)).trans (band_prob F z j)) (vectors d) (initialWeight U L) (failures U S) hZ hw
  rw [part_all,larger] at h

  have hL : L ⊆ primeSet z := tiny_subset hz
  have hh : ∀ D ⊆ S, admissible (range (z+1)) (bin tinyProduct z) k D →
      joint (vectors d) (initialWeight U L) (failures U S) D = Z * ∏ P ∈ D, p P := by
    intro D hD hc
    have hp (P : Poly) (hP : P ∈ L ∪ D) : P.Monic ∧ Irreducible P := by
      have hP' : P ∈ primeSet z := (union_subset hL (hD.trans sdiff_subset)) hP
      obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hP'
      exact ⟨hm,hi⟩
    rw [joint_product U L S D sdiff_disjoint.symm hD d hp ((degree_cost z k D hD hc hz).trans hd)]
    rw [prod_congr rfl (fun P hP => hlarge P (hD hP))]
  simp_rw [direct_eq z hz]
  rw [prob,← mul_assoc]
  exact h hh

end Trunc

end
end OddGoldbach

end FFRowError

section FFScreenError

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo

open Critical

namespace Trunc

variable {A B : Poly → Prop} {F X V : Poly} {d z k y : ℕ} {U : Tests} {p : Poly → ℝ}

def valid (U : Tests) (A B : Poly → Prop) (F X V : Poly) (z : ℕ) : Prop :=
  ∀ P ∈ primeSet z, ∀ x : Poly, AdjoinRoot.mk P x ∈ U P ↔
    (A P ∧ P ∣ X+V*x) ∨ (B P ∧ P ∣ F-(X+V*x))

theorem middle_weight (hz : 1 ≤ z) (hv : valid U A B F X V z) (x : Poly) (k : ℕ) :
    middle z k U x = testWeight z (3+4*(k+2)*z) (coeff z k) A B F (X+V*x) := by
  let W := failures U (primeSet z) x
  have hw : ∀ P ∈ primeSet z, P ∈ W ↔ (A P ∧ P ∣ X+V*x) ∨ (B P ∧ P ∣ F-(X+V*x)) := by
    intro P hp
    exact (mem_filter.trans (and_iff_right hp)).trans (hv P hp x)
  rw [weight_eval W hw,weight_split _ _ hz,eval_sub]
  have he (S : Finset Poly) (hs : S ⊆ primeSet z) : W ∩ S = failures U S x := by
    ext P
    simp only [W,failures,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
  have ht : clean (primeSet tinyCut) W = initialWeight U (primeSet tinyCut) x := by
    have hh : Disjoint W (primeSet tinyCut) ↔ survives U (primeSet tinyCut) x := by
      rw [disjoint_iff_inter_eq_empty,he (primeSet tinyCut) (tiny_subset hz),survives_iff,
        disjoint_iff_inter_eq_empty]
      have ht : failures U (primeSet tinyCut) x ⊆ primeSet tinyCut := filter_subset _ _
      rw [inter_eq_left.mpr ht]
    unfold initialWeight clean
    by_cases h : survives U (primeSet tinyCut) x <;> simp [hh,h]
  rw [he (larger z) sdiff_subset,ht]
  rfl

theorem screen_error (hz : 1 ≤ z) (hv : valid U A B F X V z)
    (hd : 3+4*(k+2)*z ≤ d) (h0 : ∀ P, 0 ≤ p P)
    (hp : ∀ P, p P ≤ badProb F P) (hl : ∀ P ∈ larger z, freq P (U P) = p P) :
    (∑ x ∈ vectors d, |testWeight z (3+4*(k+2)*z) (coeff z k) A B F (X+V*x) -
      direct z U x|) ≤ (𝓺:ℝ)^d * prob z U p * rate 2 k := by
  simp_rw [← middle_weight hz hv]
  exact row_error _ _ _ F U p hz hd h0 hp hl

end Trunc

end
end OddGoldbach

end FFScreenError

end
