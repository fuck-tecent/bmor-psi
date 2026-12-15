import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportGrouped
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportWitness

/- WitnessDegree -/
namespace Chowla02
open Polynomial Finset

/-- The large prime factors consume degree in addition to the small-factor
witness Z. The factors defining Z need not be monic or irreducible. -/
theorem witnessLargeDegree {r : ℕ} {A Z : R3} {S T : Finset R3}
    (ha : A ≠ 0) (hZ : Z = ∏ P ∈ T, P) (ht : ∀ P ∈ T, 2*P.natDegree ≤ r)
    (hd : Z ∣ A)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P ∣ A ∧ r < 2*P.natDegree) :
    (∑ P ∈ S,P.natDegree) + Z.natDegree ≤ A.natDegree := by
  have hz := ne_zero_of_dvd_ne_zero ha hd
  have hc : IsCoprime (∏ P ∈ S,P) Z := by
    rw [hZ]
    refine IsCoprime.prod_left fun P hp => IsCoprime.prod_right fun Q hq => ?_
    have hqz : Q ∣ Z := by rw [hZ]; exact dvd_prod_of_mem (fun Q => Q) hq
    obtain ⟨_,hi,_,hgt⟩ := hs P hp
    exact resSmall_irreducible (ne_zero_of_dvd_ne_zero hz hqz) hi
      (by have := ht Q hq; omega)
  have hprod : (∏ P ∈ S,P) ∣ A :=
    varShared_prod_dvd (fun P hp => ⟨(hs P hp).1,(hs P hp).2.1⟩)
      (fun P hp => (hs P hp).2.2.1)
  have he := natDegree_le_of_dvd (hc.mul_dvd hprod hd) ha
  rw [natDegree_mul (ne_zero_of_dvd_ne_zero ha hprod) hz,
    natDegree_prod S _ (fun P hp => (hs P hp).1.ne_zero)] at he
  exact he

/-- Distinct monic primes from either polynomial all divide the product. -/
theorem witnessUnionDegree {A B : R3} {S : Finset R3} (ha : A ≠ 0) (hb : B ≠ 0)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ (P ∣ A ∨ P ∣ B)) :
    (∑ P ∈ S,P.natDegree) ≤ A.natDegree + B.natDegree := by
  have hprod : (∏ P ∈ S,P) ∣ A*B := by
    refine varShared_prod_dvd (fun P hp => ⟨(hs P hp).1,(hs P hp).2.1⟩) ?_
    intro P hp
    exact (hs P hp).2.2.elim (fun h => dvd_mul_of_dvd_left h _)
      (fun h => dvd_mul_of_dvd_right h _)
  have he := natDegree_le_of_dvd hprod (mul_ne_zero ha hb)
  rw [natDegree_prod S _ (fun P hp => (hs P hp).1.ne_zero), natDegree_mul ha hb] at he
  exact he

end Chowla02

/- WitnessGrouped -/
namespace Chowla02
open Finset Polynomial
open scoped Classical

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
  {m W U k r : ℕ} [Fintype (V3 m)]

/-- A prime extracted from the witness may have degree much smaller
than the degree limit used to group the periodic factors. -/
theorem witnessGrouped (hU : 0 < U) (hWU : W ≤ U) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ U) (ht : (∑ P ∈ T,P.natDegree) ≤ k*U)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (V3 m) ℂ) (c : R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+6*U+W ≤ 4*m) :
    ‖∑ w : V3 m, weightedRow S T F χ c w‖ * 3^(m/(4*r*r)/2^(k+1)) ≤
      diffConstant r (k+1) * 3^m := by
  obtain ⟨C,hn,hcard,hdeg,hcop',hb',hp',hprod⟩ := diffGroup hU S T hd ht hcop F hb hp
  let _ : Nonempty C := hn.to_subtype
  have hj : Fintype.card C ≤ k+1 := by simpa only [Fintype.card_coe] using hcard
  have hl : W ≤ (∏ P ∈ S,P).natDegree := by
    obtain ⟨P,hP⟩ := hne
    rw [natDegree_prod _ _ (fun Q hQ => (hS Q hQ).1.ne_zero)]
    exact (hWP P hP).trans (single_le_sum (f := fun Q : R3 => Q.natDegree)
      (fun _ _ => Nat.zero_le _) hP)
  have hh : ∀ X : C, (∏ P ∈ X.val,P).natDegree + W ≤ 3*U :=
    fun X => (Nat.add_le_add_left hWU _).trans (hdeg X)
  have h := diffFixedBound S hj (fun U : C => ∏ P ∈ U.val, P) hh
    (fun U : C => fun x => ∏ P ∈ U.val, F P x) hb' hp' χ c hS hne hcop' (by omega)
    hWP hr hm (by omega) hl (by omega)
  simpa only [diffWeighted, weightedRow, hprod] using h

/-- The periodic factors and the shifts are ordinary polynomial data.
No residue-field instances are required of the caller. -/
theorem witnessShift {S : Finset R3} (hU : 0 < U) (hWU : W ≤ U) (T : Finset R3)
    (hd : ∀ P ∈ T, P.natDegree ≤ U) (ht : (∑ P ∈ T,P.natDegree) ≤ k*U)
    (hcop : ∀ P ∈ S, ∀ Q ∈ T, IsCoprime P Q) (F : R3 → R3 → ℂ)
    (hb : ∀ P ∈ T, ∀ x, ‖F P x‖ ≤ 1)
    (hp : ∀ P ∈ T, ∀ x y, P ∣ x-y → F P x = F P y)
    (χ : AddChar (V3 m) ℂ) (a : R3 → R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hne : S.Nonempty)
    (hWP : ∀ P ∈ S, W ≤ P.natDegree)
    (hr : 0 < r) (hm : 2*m ≤ r*W) (hw : 4*U ≤ m)
    (hu : (∏ P ∈ S,P).natDegree+6*U+W ≤ 4*m) :
    ‖∑ w : V3 m, χ w * ((∏ P ∈ T, F P w.val) *
      (∏ P ∈ S, (FqtPellet.eta P (w.val+a P) : ℂ)))‖ * 3^(m/(4*r*r)/2^(k+1)) ≤
      diffConstant r (k+1) * 3^m := by
  let _ : ∀ P : S, Fact (Irreducible P.val) := fun P => ⟨(hS P.val P.property).2⟩
  let _ : ∀ P : S, Fintype (AdjoinRoot P.val) := fun P => by
    have : Module.Finite (ZMod 3) (AdjoinRoot P.val) :=
      (hS P.val P.property).1.finite_adjoinRoot
    have : Finite (AdjoinRoot P.val) := Module.finite_of_finite (ZMod 3)
    exact Fintype.ofFinite _
  let _ : ∀ P : S, DecidableEq (AdjoinRoot P.val) := fun P => Classical.decEq _
  obtain ⟨c,hc⟩ := pelletCRT S hS a
  simp_rw [hc]
  exact witnessGrouped S hU hWU T hd ht hcop F hb hp χ c hS hne hWP hr hm hw hu

end Chowla02

/- PelletAvoid -/
namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

/-- Extend the local factor by one outside the support of the fiber. -/
noncomputable def pelletTerm (D A : R3) (a : R3 → R3) (P x : R3) : ℂ :=
  if P ∈ FqtPellet.avoid D A then
    (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D
  else 1

variable {D A P x y : R3} {S : Finset R3}

theorem pelletAvoid_iff (hd : D ≠ 0) :
    P ∈ FqtPellet.avoid D A ↔ P.Monic ∧ Irreducible P ∧ P ∣ D ∧ ¬ P ∣ A := by
  rw [FqtPellet.avoid, mem_sel, mem_primes_iff hd, and_assoc, and_assoc]

private theorem pelletOddCard : Odd (Fintype.card (ZMod 3)) := by
  rw [ZMod.card]
  exact ⟨1, rfl⟩

theorem pelletTerm_unit (A : R3) (a : R3 → R3) (P x : R3) (hd : D ≠ 0) :
    ‖pelletTerm D A a P x‖ ≤ 1 := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res pelletOddCard hm hi, norm_pow,
      Complex.norm_intCast]
    exact pow_le_one₀ (abs_nonneg _) (quad_abs_le_one _)
  · rw [pelletTerm, ite_eq_right hp, norm_one]

theorem pelletTerm_periodic (A : R3) (a : R3 → R3) (hd : D ≠ 0) (hxy : P ∣ x-y) :
    pelletTerm D A a P x = pelletTerm D A a P y := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    have h : P ∣ (x+a P)-(y+a P) := by rw [add_sub_add_right_eq_sub]; exact hxy
    simp only [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res pelletOddCard hm hi,
      FqtPellet.res_congr hm h]
  · simp only [pelletTerm, ite_eq_right hp]

theorem pelletTerm_prod (a : R3 → R3) (x : R3) (hs : FqtPellet.avoid D A ⊆ S) :
    (∏ P ∈ S, pelletTerm D A a P x) =
      ∏ P ∈ FqtPellet.avoid D A, (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D := by
  have hf : (S.filter fun P => P ∈ FqtPellet.avoid D A) = FqtPellet.avoid D A := by
    ext P
    rw [mem_filter]
    exact ⟨And.right, fun hp => ⟨hs hp,hp⟩⟩
  unfold pelletTerm
  rw [← prod_filter, hf]

/-- An odd valuation retains the character, including its zero value. -/
theorem pelletTerm_odd (a : R3 → R3) (x : R3) (hd : D ≠ 0)
    (hp : P ∈ FqtPellet.avoid D A) (ho : Odd (FqtPellet.ord P D)) :
    pelletTerm D A a P x = (FqtPellet.eta P (x+a P) : ℂ) := by
  obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
  rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res pelletOddCard hm hi]
  by_cases hz : P.resultant (x+a P) = 0
  · have hn : FqtPellet.ord P D ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
    rw [quadraticChar_eq_zero_iff.mpr hz, Int.cast_zero, zero_pow hn]
  rcases quadraticChar_dichotomy hz with h | h
  · rw [h, Int.cast_one, one_pow]
  · rw [h, Int.cast_neg, Int.cast_one, ho.neg_one_pow]

/-- At even valuation the only potential exception is the translated zero. -/
theorem pelletTerm_even (A : R3) (a : R3 → R3) (hd : D ≠ 0)
    (he : Even (FqtPellet.ord P D)) (hx : ¬ P ∣ x+a P) :
    pelletTerm D A a P x = 1 := by
  by_cases hp : P ∈ FqtPellet.avoid D A
  · obtain ⟨hm,hi,_⟩ := (pelletAvoid_iff hd).mp hp
    rw [pelletTerm, ite_eq_left hp, ← FqtPellet.eta_res pelletOddCard hm hi]
    have hz := resultant_ne_zero P (x+a P) (hi.coprime_iff_not_dvd.mpr hx)
    rcases quadraticChar_dichotomy hz with h | h
    · rw [h, Int.cast_one, one_pow]
    · rw [h, Int.cast_neg, Int.cast_one, he.neg_one_pow]
  · rw [pelletTerm, ite_eq_right hp]

end Chowla02

/- PelletDrop -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- Changing a unit-bounded function on a union of exceptional residue classes
costs at most twice the sum of the cardinalities of the classes. -/
theorem pelletDrop {m W : ℕ} [Fintype (V3 m)] (E : Finset R3)
    (hE : ∀ P ∈ E, Irreducible P ∧ W ≤ P.natDegree) (hw : W ≤ m)
    (a : R3 → R3) (f g : V3 m → ℂ) (hf : ∀ w, ‖f w‖ ≤ 1) (hg : ∀ w, ‖g w‖ ≤ 1)
    (he : ∀ w : V3 m, (∀ P ∈ E, ¬P ∣ w.val + a P) → f w = g w) :
    ‖∑ w, f w‖ ≤ ‖∑ w, g w‖ + 2*E.card*(3:ℝ)^(m-W) := by
  let D (P : R3) := univ.filter fun w : V3 m =>
    AdjoinRoot.mk P w.val = -AdjoinRoot.mk P (a P)
  let B := E.biUnion D
  have hB : B.card ≤ E.card * 3^(m-W) := by
    refine card_biUnion_le_card_mul E D _ fun P hp => ?_
    obtain ⟨hi,hd⟩ := hE P hp
    refine (moment_box_fiber_card m hi (-AdjoinRoot.mk P (a P))).trans ?_
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.sub_le_iff_le_add.mpr
      ((Nat.sub_add_cancel hw).symm.le.trans (Nat.add_le_add_left hd _))
  have hdiff : (∑ w, (f w - g w)) = ∑ w ∈ B, (f w - g w) := by
    symm
    apply sum_subset (subset_univ B)
    intro w _ hw'
    refine sub_eq_zero.mpr (he w fun P hp hd => hw' ?_)
    refine mem_biUnion.mpr ⟨P,hp,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [eq_neg_iff_add_eq_zero, ← map_add]
    exact AdjoinRoot.mk_eq_zero.mpr hd
  refine (norm_le_norm_add_norm_sub' _ (∑ w, g w)).trans (add_le_add le_rfl ?_)
  rw [← sum_sub_distrib, hdiff]
  refine (norm_sum_le _ _).trans ?_
  have htwo (w : V3 m) (_ : w ∈ B) : ‖f w - g w‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hf w) (hg w)).trans_eq (by norm_num))
  refine (sum_le_card_nsmul _ _ _ htwo).trans ?_
  rw [nsmul_eq_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (by norm_num)

theorem pelletDrop_bound {m W u : ℕ} (hw : u ≤ W) (hm : W ≤ m)
    {X Y C : ℝ} (E : ℕ) (hb : X ≤ Y + 2*E*(3:ℝ)^(m-W))
    (hs : Y*3^u ≤ C*3^m) : X*3^u ≤ (C+2*E)*3^m := by
  refine (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 3^u)).trans ?_
  rw [add_mul, add_mul, mul_assoc (2*(E:ℝ)), ← pow_add]
  exact add_le_add hs (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))

end Chowla02

/- PelletSplit -/
namespace Chowla02
open Finset
open scoped Classical

/-- The prime occurs in exactly one support and its valuation there satisfies p. -/
def pelletOne (D A B C P : R3) (p : ℕ → Prop) : Prop :=
  (P ∈ FqtPellet.avoid D A ∧ P ∉ FqtPellet.avoid B C ∧ p (FqtPellet.ord P D)) ∨
  (P ∈ FqtPellet.avoid B C ∧ P ∉ FqtPellet.avoid D A ∧ p (FqtPellet.ord P B))

/-- Keep the factors on T intact. A single choice of translations works on
the odd part S and on the even part E away from its translated zeros. -/
theorem pelletSplit {D A B C : R3} {S T E : Finset R3}
    (hd : D ≠ 0) (hb : B ≠ 0) (hst : Disjoint S T) (he : Disjoint (S ∪ T) E)
    (hu : (S ∪ T) ∪ E = FqtPellet.avoid D A ∪ FqtPellet.avoid B C)
    (hs : ∀ P ∈ S, pelletOne D A B C P Odd)
    (hev : ∀ P ∈ E, pelletOne D A B C P Even)
    (a b : R3 → R3) :
    ∃ c : R3 → R3, ∀ x : R3, (∀ P ∈ E, ¬ P ∣ x+c P) →
      (∏ P ∈ FqtPellet.avoid D A, (FqtPellet.eta P (x+a P) : ℂ)^FqtPellet.ord P D) *
      (∏ P ∈ FqtPellet.avoid B C, (FqtPellet.eta P (x+b P) : ℂ)^FqtPellet.ord P B) =
      (∏ P ∈ T, pelletTerm D A a P x * pelletTerm B C b P x) *
      (∏ P ∈ S, (FqtPellet.eta P (x+c P) : ℂ)) := by
  let c (P : R3) := if P ∈ FqtPellet.avoid D A then a P else b P
  refine ⟨c, ?_⟩
  intro x hx
  have hD : FqtPellet.avoid D A ⊆ (S ∪ T) ∪ E := by
    rw [hu]
    exact subset_union_left
  have hB : FqtPellet.avoid B C ⊆ (S ∪ T) ∪ E := by
    rw [hu]
    exact subset_union_right
  have hS : (∏ P ∈ S, pelletTerm D A a P x * pelletTerm B C b P x) =
      ∏ P ∈ S, (FqtPellet.eta P (x+c P) : ℂ) := by
    refine prod_congr rfl fun P hp => ?_
    rcases hs P hp with ⟨h,hn,ho⟩ | ⟨h,hn,ho⟩
    · rw [pelletTerm_odd a x hd h ho]
      simp only [pelletTerm, ite_eq_right hn, mul_one, c, ite_eq_left h]
    · rw [pelletTerm_odd b x hb h ho]
      simp only [pelletTerm, ite_eq_right hn, one_mul, c]
  have hE : (∏ P ∈ E, pelletTerm D A a P x * pelletTerm B C b P x) = 1 := by
    refine prod_eq_one fun P hp => ?_
    have hz := hx P hp
    rcases hev P hp with ⟨h,hn,ho⟩ | ⟨_,hn,ho⟩
    · simp only [c, ite_eq_left h] at hz
      rw [pelletTerm_even A a hd ho hz, one_mul, pelletTerm, ite_eq_right hn]
    · simp only [c, ite_eq_right hn] at hz
      rw [pelletTerm_even C b hb ho hz, mul_one, pelletTerm, ite_eq_right hn]
  rw [← pelletTerm_prod a x hD, ← pelletTerm_prod b x hB, ← prod_mul_distrib,
    prod_union he, prod_union hst, hE, mul_one, hS, mul_comm]

end Chowla02

/- Local source credit: Chowla02, Task02Pellet.lean. The proof text is included here. -/
