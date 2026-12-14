import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Heights
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Arcs
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Packets
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Columns
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Determinant
import Conjectures.Goldbach.PrimeReciprocalFloorSixthEnergy.Grid

/-! # Constructing the differential certificate and excluding large packets -/

noncomputable section
namespace ReciprocalFloor.Jet
open Finset

variable {F H J : Type} [Field F] [Field H] [Algebra F H] [Fintype J]
  {v : AbsoluteValue H ℝ} {δ : J → Derivation F H H}
  {x : Fin 6 → H} {c : H} {m : ℕ} {s η : ℝ}

/-- Coefficient bounds after changing arc coordinates, including the cancellation
that makes a low-degree adjusted column inexpensive. -/
structure GaussBounds (m : ℕ) (v : AbsoluteValue H ℝ) (δ : J → Derivation F H H)
    (x : Fin 6 → H) (c : H) (y : J → H) (η s : ℝ) : Prop where
  vars (n : ℕ) (j : J) :
    Gauss v (tc m δ n (y j)) ((η^2)^n * Real.exp s)
  prod (n : ℕ) :
    Gauss v (prodA m δ x n) ((η^2)^n * (Real.exp s)^6)
  form (n : ℕ) (S : Finset (Fin 6)) :
    Gauss v (formL m δ x n S) ((η^2)^n * (Real.exp s)^12)
  correct {n : ℕ} (hn : n ≤ m) (S : Finset (Fin 6)) (hS : S ≠ univ) :
    Gauss v (prodA m δ x n + MvPolynomial.C (if s = 0 then 0 else adjust x c S) *
      formL m δ x n S) ((η^2)^n)

private lemma gauss_trunc_prod (hv : IsNonarchimedean v)
    {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t)
    (hx : ∀ n i, Gauss v (tc m δ n (x i)) (e^n * t)) (S : Finset (Fin 6)) (n : ℕ) :
    Gauss v ((∏ i ∈ S, truncP m δ (x i)).coeff n) (e^n * t^S.card) := by
  induction S using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty,Polynomial.coeff_one,card_empty,pow_zero,mul_one]
    split
    · subst n
      rw [pow_zero]
      exact Gauss.one v
    · exact Gauss.zero (pow_nonneg he _)
  | @insert i S hi ih =>
    rw [prod_insert hi,Polynomial.coeff_mul,card_insert_of_notMem hi]
    refine Gauss.sum hv (mul_nonneg (pow_nonneg he _) (pow_nonneg ht _)) ?_
    intro ab hab
    have h : Gauss v ((truncP m δ (x i)).coeff ab.1) (e^ab.1 * t) := by
      rw [truncP_coeff]
      split
      · exact hx _ _
      · exact Gauss.zero (mul_nonneg (pow_nonneg he _) ht)
    refine (Gauss.mul hv h (ih ab.2)).mono (le_of_eq ?_)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab, pow_add, pow_succ]
    ring

private lemma gauss_trunc_six (hv : IsNonarchimedean v)
    {e t : ℝ} (he : 0 ≤ e) (ht : 1 ≤ t)
    (hx : ∀ n i, Gauss v (tc m δ n (x i)) (e^n * t)) (S : Finset (Fin 6)) (n : ℕ) :
    Gauss v ((∏ i ∈ S, truncP m δ (x i)).coeff n) (e^n * t^6) := by
  have hcard : S.card ≤ 6 := by simpa using card_le_univ S
  exact (gauss_trunc_prod hv he (zero_le_one.trans ht) hx S n).mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hcard) (pow_nonneg he _))

private lemma gauss_partA {t : ℝ} (ht : 1 ≤ t)
    (hx : ∀ i, v (x i) ≤ t) (S : Finset (Fin 6)) : v (partA x S) ≤ t^6 := by
  have hcard : S.card ≤ 6 := by simpa using card_le_univ S
  rw [partA,map_prod]
  apply le_trans _ (pow_le_pow_right₀ ht hcard)
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => v.nonneg _) (fun i _ => hx i)

private lemma gauss_form (hv : IsNonarchimedean v)
    {e t : ℝ} (he : 0 ≤ e) (ht : 1 ≤ t) (hx : ∀ i, v (x i) ≤ t)
    (htc : ∀ n i, Gauss v (tc m δ n (x i)) (e^n * t)) (n : ℕ) (S : Finset (Fin 6)) :
    Gauss v (formL m δ x n S) (e^n * t^12) := by
  have ht' : 0 ≤ t := zero_le_one.trans ht
  have ha : Gauss v (prodA m δ x n) (e^n * t^6) := gauss_trunc_six hv he ht htc univ n
  have hb : Gauss v (prodB m δ x n) (e^n * t^6) := by
    rw [prodB,jetB,← Polynomial.lcoeff_apply,map_sum]
    exact Gauss.sum hv (by positivity) fun i _ => gauss_trunc_six hv he ht htc (univ.erase i) n
  have hc : v (partB x S) ≤ t^6 :=
    Gauss.scalar_sum hv (by positivity) (fun i _ => gauss_partA ht hx (S.erase i))
  rw [formL,show e^n * t^12 = t^6 * (e^n * t^6) by ring]
  exact Gauss.sub hv (Gauss.mul hv (Gauss.C (gauss_partA ht hx S)) hb)
    (Gauss.mul hv (Gauss.C hc) ha)

private lemma partB_reciprocal (hx : ∀ i, x i ≠ 0) (S : Finset (Fin 6)) :
    partB x S = (∑ i ∈ S, (x i)⁻¹) * partA x S := by
  rw [partB, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [partA, ← mul_prod_erase S x hi, inv_mul_cancel_left₀ (hx i)]

private lemma tc_const_mul (hc : ∀ i, δ i c = 0) (n : ℕ) (z : H) :
    tc m δ n (c*z) = MvPolynomial.C c * tc m δ n z := by
  induction n using Nat.strong_induction_on generalizing z with
  | ind n ih =>
    cases n with
    | zero => rw [tc_zero,tc_zero,map_mul]
    | succ n =>
      rw [tc_succ,tc_succ,mul_left_comm (MvPolynomial.C c)]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [Derivation.leibniz,hc,smul_zero,add_zero,smul_eq_mul,ih (n-a) (by omega),
        mul_left_comm]

private lemma tc_subtract (n : ℕ) (a b : H) :
    tc m δ n (a-b) = tc m δ n a - tc m δ n b := by
  rw [eq_sub_iff_add_eq, ← tc_add, sub_add_cancel]

omit [Fintype J] in
private lemma cancel_form
    (a b t : H) (ha : a ≠ 0) (ht : t ≠ 0) (he : c*a - b = t*a)
    (p q : V m J H) :
    p + MvPolynomial.C (-((c*a-b)⁻¹)) * (MvPolynomial.C a * q - MvPolynomial.C b * p)
      = MvPolynomial.C (t⁻¹) * (MvPolynomial.C c * p - q) := by
  have h1 : 1 - (-((c*a-b)⁻¹)) * b = t⁻¹ * c := by
    have hb : b = (c-t)*a := by linear_combination -he
    rw [he,hb]
    field_simp
    ring
  have h2 : (-((c*a-b)⁻¹)) * a = -t⁻¹ := by
    rw [he]
    field_simp
  have h₁ := congrArg (MvPolynomial.C (σ:=Index m J)) h1
  have h₂ := congrArg (MvPolynomial.C (σ:=Index m J)) h2
  simp only [map_one,map_sub,map_mul,map_neg] at h₁ h₂
  rw [map_neg]
  linear_combination p * h₁ + q * h₂

variable [CharZero H]

private lemma correct_eq
    (hx : ∀ i, x i ≠ 0) (hc : ∀ i, δ i c = 0) {n : ℕ} (hn : n ≤ m)
    (S : Finset (Fin 6)) (hS : c - ∑ i ∈ S, (x i)⁻¹ ≠ 0) :
    prodA m δ x n + MvPolynomial.C (adjust x c S) * formL m δ x n S =
      MvPolynomial.C ((c - ∑ i ∈ S, (x i)⁻¹)⁻¹) *
        tc m δ n ((c - recip x) * partA x univ) := by
  have ha : partA x S ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hx i)
  have he : c * partA x S - partB x S = (c - ∑ i ∈ S, (x i)⁻¹) * partA x S := by
    rw [partB_reciprocal hx, sub_mul]
  rw [formL,adjust,cancel_form _ _ _ ha hS he,prodA_low _ _ hn,prodB_low _ _ hn,
    sub_mul,tc_subtract,tc_const_mul hc,partB_reciprocal hx]
  rfl

variable [Algebra ℚ H]

private lemma gauss_correct
    (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    {e : ℝ} (he : 1 ≤ e) (hd : ∀ i z, v (δ i z) ≤ e * v z)
    (hdc : ∀ j, δ j c = 0) (hs : 0 < s) (hx : ∀ i, v (x i) = Real.exp s)
    (hsmall : v (c - recip x) ≤ Real.exp (-10 * s))
    {n : ℕ} (hn : n ≤ m) (S : Finset (Fin 6))
    (hS : v (c - ∑ i ∈ S, (x i)⁻¹) = Real.exp (-s)) :
    Gauss v (prodA m δ x n + MvPolynomial.C (adjust x c S) * formL m δ x n S) (e^n) := by
  have hne (i) : x i ≠ 0 := v.pos_iff.mp ((Real.exp_pos s).trans_eq (hx i).symm)
  have hS' := v.pos_iff.mp ((Real.exp_pos (-s)).trans_eq hS.symm)
  rw [correct_eq hne hdc hn S hS']
  have h₁ : v ((c - ∑ i ∈ S, (x i)⁻¹)⁻¹) ≤ Real.exp s := by
    rw [map_inv₀,hS,Real.exp_neg,inv_inv]
  have ha := gauss_partA (Real.one_le_exp hs.le) (fun i => (hx i).le) univ
  have h₂ : v ((c - recip x) * partA x univ) ≤ Real.exp (-4*s) := by
    rw [map_mul]
    refine (mul_le_mul hsmall ha (v.nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_nat_mul,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by norm_num; linarith))
  refine (Gauss.mul hv (Gauss.C h₁) (gauss_tc_relative m hv hQ he hd n _)).mono ?_
  have he' : 0 ≤ e^n := pow_nonneg (zero_le_one.trans he) _
  rw [mul_left_comm]
  refine mul_le_of_le_one_right he' ?_
  apply (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos s).le).trans
  rw [←Real.exp_add]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- The only use of a proper-subsum condition is in the cancellation of a low
order coefficient. At integral places no adjustment is needed. -/
theorem gaussBounds (m : ℕ)
    (hv : IsNonarchimedean v)
    (hQ : ∀ a : ℚ, a ≠ 0 → v (algebraMap ℚ H a) = 1)
    {u : Prop} (hp : Place v x c u s) (hη : 1 < η)
    (hδ : (∀ i z, v (δ i z) ≤ η^2 * v z) ∨
      (u ∧ ∀ i z, v z ≤ 1 → v (δ i z) ≤ 1))
    (hdc : ∀ j, δ j c = 0) {y : J → H} (hy : ∀ j, ∃ i, y j = x i) :
    GaussBounds m v δ x c y η s := by
  have he : 1 ≤ η^2 := one_le_pow₀ hη.le
  have hs : 0 ≤ s := hp.elim (fun h => h.1.ge) (fun h => h.1.le)
  have ht : 1 ≤ Real.exp s := Real.one_le_exp hs
  have hx (i) : v (x i) ≤ Real.exp s :=
    hp.elim (fun h => (h.2 i).trans ht) (fun h => (h.2.2.1 i).le)
  have htc (n) (i) : Gauss v (tc m δ n (x i)) ((η^2)^n * Real.exp s) := by
    rcases hδ with hd | ⟨hu,hd⟩
    · exact (gauss_tc_relative m hv hQ he hd n _).mono
        (mul_le_mul_of_nonneg_left (hx i) (pow_nonneg (sq_nonneg _) _))
    · have hx' : v (x i) ≤ 1 := hp.elim (fun h => h.2 i) (fun h => (h.2.1 hu).elim)
      exact (gauss_tc_integral m hv hQ hd n hx').mono (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ he) ht)
  have ha (n) : Gauss v (prodA m δ x n) ((η^2)^n * (Real.exp s)^6) :=
    gauss_trunc_six hv (sq_nonneg η) ht htc univ n
  refine ⟨?_,ha,gauss_form hv (sq_nonneg η) ht hx htc,?_⟩
  · intro n j
    obtain ⟨i,hi⟩ := hy j
    rw [hi]
    exact htc n i
  · intro n hn S hS
    rcases hp with ⟨rfl,_⟩ | ⟨hs,hu,heq,hb,hcomp⟩
    · simpa using ha n
    · rw [ite_eq_right hs.ne']
      exact gauss_correct hv hQ he (hδ.resolve_right (fun h => hu h.1)) hdc hs
        heq hb hn S (hcomp S hS)

end ReciprocalFloor.Jet
end

/-!
Applying a local change of coordinates to the chosen columns. At archimedean
places we perturb the low factors using the next unused linear form.
This changes the individual columns but preserves the global determinant.
-/

noncomputable section
namespace ReciprocalFloor.Jet

open Finset
variable {F H J : Type} [Field F] [Field H] [Algebra F H] [Fintype J] {m : ℕ}
open MvPolynomial

abbrev Subsets := ℕ → ℕ → Finset (Fin 6)

def correction (m : ℕ) (x : Fin 6 → H) (c : H) (S : Subsets) (s : ℝ) (i t : ℕ) : H :=
  if i ≤ m then (if s = 0 then 0 else adjust x c (S i t)) else 0

def adjusted (m : ℕ) (d : J → Derivation F H H) (x : Fin 6 → H) (S : Subsets)
    (h : ℕ → ℕ → H) (β : Index m J →₀ ℕ) (k r : ℕ → ℕ) : V m J H :=
  layered (6*m) (shift (prodA m d x) (forms m d x S) h r) (forms m d x S) β k r

lemma hom_adjusted (d : J → Derivation F H H) (x : Fin 6 → H) (S : Subsets)
    (h : ℕ → ℕ → H) (β : Index m J →₀ ℕ) (k r : ℕ → ℕ) :
    (adjusted m d x S h β k r).IsWeightedHomogeneous wt
      (Finsupp.weight wt β + bulk (6*m) k r) := by
  have hA (i : ℕ) :
      (shift (prodA m d x) (forms m d x S) h r i).IsWeightedHomogeneous wt i := by
    apply (hom_prodA d x i).add
    simpa only [zero_add,forms] using
      (isWeightedHomogeneous_C wt (h i (r i))).mul (hom_formL (m:=m) d x i (S i (r i)))
  apply (isWeightedHomogeneous_monomial wt β (1:H) rfl).mul
  apply IsWeightedHomogeneous.prod _ _ (fun i => (k i + r i) * i)
  intro i _
  rw [add_mul]
  apply ((hA i).pow (k i)).mul
  have hL := IsWeightedHomogeneous.prod (range (r i)) (forms m d x S i) (fun _ => i)
    (fun t _ => hom_formL d x i (S i t))
  simpa only [sum_const, card_range, smul_eq_mul, initial] using hL

section
variable [DecidableEq J] [CharZero H] {d δ : J → Derivation F H H}
  {x : Fin 6 → H} {c : H} {y : J → H} {v : AbsoluteValue H ℝ} {η s : ℝ}
  (hy : IsTranscendenceBasis F y)
  (hd : ∀ i j, d i (y j) = if i = j then 1 else 0)
  (S : Subsets) (hS : ∀ i t, S i t ≠ univ) (hg : GaussBounds m v δ x c y η s)

include hy hd hS hg in
lemma cost_shift (r : ℕ → ℕ) (i : ℕ) :
    Cost v η s (substArc m δ y (shift (prodA m d x) (forms m d x S)
      (correction m x c S s) r i)) i (tall m i) := by
  rw [Cost, shift, forms, map_add, map_mul, substArc_C, substArc_prodA d x δ hy hd,
    substArc_formL d x δ hy hd, correction, tall]
  by_cases h : i ≤ m
  · rw [ite_eq_left h, ite_eq_left h, pow_zero, mul_one]
    exact hg.correct h _ (hS i (r i))
  · rw [ite_eq_right h, ite_eq_right h, map_zero, zero_mul, add_zero]
    exact hg.prod i

include hy hd hg in
lemma cost_initial (hv : IsNonarchimedean v) (i l : ℕ) :
    Cost v η s (substArc m δ y (initial (forms m d x S) i l)) (l*i) (l*12) := by
  rw [initial, map_prod]
  have h := Cost.prod (η:=η) (s:=s) hv (range l)
    (fun t => substArc m δ y (forms m d x S i t)) (fun _ => i) (fun _ => 12)
    (fun t _ => by rw [forms, substArc_formL d x δ hy hd]; exact hg.form i _)
  simpa only [sum_const, card_range, smul_eq_mul] using h

include hy hd hS hg in
theorem cost_adjusted (hv : IsNonarchimedean v) (hη : 1 < η) (hs : 0 ≤ s)
    (β : Index m J →₀ ℕ) (k r : ℕ → ℕ) {B D : ℕ}
    (hr : ∀ i, m < i → r i = 0)
    (hB : Finsupp.weight wt β + (∑ i ∈ Icc 1 m, r i) ≤ B)
    (hD : Finsupp.weight wt β + bulk (6*m) k r ≤ D) :
    Cost v η s
      (substArc m δ y (adjusted m d x S (correction m x c S s) β k r))
      D (12*B + 6*(D/(m+1))) := by
  have hX (p : Index m J) : Cost v η s (substArc m δ y (X p)) (wt p) (wt p) := by
    have h : Cost v η s (substArc m δ y (X p)) (wt p) 1 := by
      rw [Cost, substArc_X, pow_one]
      exact hg.vars _ _
    exact Cost.mono hη hs h le_rfl (Nat.succ_pos _)
  rw [adjusted, layered, map_mul]
  refine Cost.mono hη hs (Cost.mul hv (Cost.monoSubst hv _ _ hX β) ?_) hD
    (cost_total hr hB hD)
  rw [factors, map_prod]
  refine Cost.prod hv _ _ (fun i => (k i + r i) * i)
    (fun i => k i * tall m i + r i * 12) ?_
  intro i _
  rw [map_mul, map_pow, add_mul]
  exact Cost.mul hv (Cost.pow hv (cost_shift hy hd S hS hg r i) (k i))
    (cost_initial hy hd S hg hv i _)

end

lemma coeffMatrix_subst {σ : Type} (φ : EndP σ H) (w : σ → ℕ) {D : ℕ}
    {I : Finset (σ →₀ ℕ)} (hI : ∀ a, a ∈ I ↔ Finsupp.weight w a ≤ D)
    (p : ↥I → MvPolynomial σ H)
    (hp : ∀ j, (p j).IsWeightedHomogeneous w (Finsupp.weight w j.val)) :
    coeffMatrix Subtype.val (fun j => φ (p j)) = subMat I φ * coeffMatrix Subtype.val p := by
  ext i j
  rw [Matrix.mul_apply]
  refine subMat_coeff I φ (p j) ?_ i
  intro a ha
  rw [hI, hp j (mem_support_iff.mp ha)]
  exact (hI _).mp j.property

end ReciprocalFloor.Jet
end

/-!
The auxiliary determinant. The order m is chosen first. The Nullstellensatz
and the column selection then give a bound B depending on m, after which
the weight cutoff D can be taken arbitrarily large. The same element of H
controls every place, even though the perturbations and the differential
basis used to estimate its determinant depend on the place.
-/

noncomputable section
namespace ReciprocalFloor
namespace Jet
open Finset

variable {F H J : Type} [Field F] [Field H] [CharZero H] [Algebra F H] [Algebra ℚ H]
  [Fintype J] [DecidableEq J]

theorem certificate (j₀ : J) (d : J → Derivation F H H)
    (x : Fin 6 → H) (hx : ∀ i, x i ≠ 0) (c₀ : F)
    (y : J → H) (hy : IsTranscendenceBasis F y) (hyx : ∀ j, ∃ i, y j = x i)
    (hd : ∀ i j, d i (y j) = if i = j then 1 else 0) :
    Available d x (algebraMap F H c₀) := by
  let c := algebraMap F H c₀
  intro ε he
  obtain ⟨m,_,cut⟩ := choose_cutoff J j₀ he
  have hxy (j : J) : ∃ i, x i = y j := by
    obtain ⟨i,hi⟩ := hyx j
    exact ⟨i,hi.symm⟩
  obtain ⟨S,B,hS,build⟩ := exists_family m d x hx y hxy hd
  obtain ⟨D,q,I,hq,heps,hI,hcount⟩ := cut B
  let a : ↥I → Index m J →₀ ℕ := Subtype.val
  have ha (j : ↥I) : Finsupp.weight wt (a j) ≤ D := (hI _).mp j.property
  obtain ⟨β,k,r,hspec,hdet,hshift⟩ := build D a Subtype.val_injective ha
  let f := (coeffMatrix a (fun j =>
    layered (6*m) (prodA m d x) (forms m d x S) (β j) (k j) (r j))).det
  refine ⟨q,I.card * (12*B + 6*(D/(m+1))),hq,heps,f,hdet,?_⟩
  intro v hv hQ u s hp R hR ht
  have hs : 0 ≤ s := hp.elim (fun h => h.1.ge) (fun h => h.1.le)
  have hu : u → ∀ j, v (y j) ≤ 1 := by
    intro hu j
    obtain ⟨i,hi⟩ := hyx j
    rw [hi]
    exact hp.elim (fun h => h.2 i) (fun h => (h.2.1 hu).elim)
  rw [← Fintype.card_coe I]
  apply det_limit (ι:=↥I) hv hR q D (12*B + 6*(D/(m+1))) f
  intro η hη
  obtain ⟨δ,hT,hR',hδ⟩ := localBasis v hv d y hd hu ht hη
  have hg : GaussBounds m v δ x c y η s :=
    gaussBounds m hv hQ hp hη hδ (fun j => (δ j).map_algebraMap c₀) hyx
  let h := correction m x c S s
  let p (j : ↥I) := adjusted m d x S h (β j) (k j) (r j)
  let φ := substArc m δ y
  refine ⟨(changeMat δ y).det,coeffMatrix a (fun j => φ (p j)),hT,hR',?_,?_⟩
  · have hh (j : ↥I) : (p j).IsWeightedHomogeneous wt (Finsupp.weight wt j.val) := by
      change (p j).IsWeightedHomogeneous wt (Finsupp.weight wt (a j))
      rw [← (hspec j).2.2]
      exact hom_adjusted d x S h _ _ _
    have eq : (coeffMatrix a p).det = f :=
      hshift h (fun i t hi => by simp [h, correction, hi.not_ge])
    rw [coeffMatrix_subst φ wt hI p hh, Matrix.det_mul, det_substArc δ hI hcount y hT, eq]
  · intro i j
    obtain ⟨hr,hB,hwt⟩ := hspec j
    have hc := cost_adjusted hy hd S hS hg hv hη hs (β j) (k j) (r j) hr hB
      (hwt.le.trans (ha j))
    exact hc i.val

end Jet

open BLRowField BLLarge BLRowDeriv
open scoped Classical
theorem family_impossible (l : Ultrafilter ℕ) (M : ℕ → ℕ) (w : ℕ → Pt) (T : ℕ → Finset Pt) :
    ¬ Family l M w T := by
  intro s
  obtain ⟨P⟩ := s.setup
  obtain ⟨x,hx,hl,hz⟩ := P.generic
  obtain ⟨j,hj⟩ := Finset.card_pos.mp P.card
  apply P.no_jet_cert hx hl (hz:=hz)
  exact Jet.certificate (⟨j,hj⟩ : ↥P.s) (partialD hz) (coord P.F x)
    (fun i => (P.trans_coord hl i).ne_zero) P.jetCenter _
    hz (fun i => ⟨i.val,rfl⟩) (partial_apply hz)

end ReciprocalFloor
end
