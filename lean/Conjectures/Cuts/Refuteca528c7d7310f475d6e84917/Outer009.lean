import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer006
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer008
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src087

open scoped BigOperators
namespace Singmaster
open MvPolynomial

variable {K : Type*} [Field K]

noncomputable def pointIdeal (x y : K) : Ideal (MvPolynomial (Fin 2) K) :=
  RingHom.ker (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y))

noncomputable def gridFactor (K : Type*) [Field K] (i : Fin 2) (m : ℕ) :
    MvPolynomial (Fin 2) K :=
  ∏ r ∈ Finset.range m, (X i - C (r:K))

theorem mem_pointIdeal {x y : K} {P : MvPolynomial (Fin 2) K} :
    P ∈ pointIdeal x y ↔ MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) P = 0 :=
  Iff.rfl

theorem eval_shift₂ (x y u v : K) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y) (shift₂ u v P) =
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x+u else y+v) P := by
  let L := (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y)).comp
    (shift₂ u v).toRingEquiv.toRingHom
  have he : L = MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x+u else y+v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [L]
    · intro i
      fin_cases i <;> simp [L]
  exact DFunLike.congr_fun he P

theorem shift₂_mem_pointIdeal (x y u v : K) (P : MvPolynomial (Fin 2) K) :
    shift₂ u v P ∈ pointIdeal x y ↔ P ∈ pointIdeal (x+u) (y+v) := by
  rw [mem_pointIdeal, mem_pointIdeal, eval_shift₂]

theorem comap_shift₂_pointIdeal (x y u v : K) :
    (pointIdeal x y).comap (shift₂ u v).toRingEquiv.toRingHom =
      pointIdeal (x+u) (y+v) := by
  ext P
  exact shift₂_mem_pointIdeal x y u v P

theorem pointIdeal_eq_span (x y : K) :
    pointIdeal x y = Ideal.span ({X 0 - C x, X 1 - C y} : Set (MvPolynomial (Fin 2) K)) := by
  have hz : pointIdeal (0 : K) 0 = idealOfVars (Fin 2) K := by
    ext P
    rw [mem_pointIdeal]
    simp only [ite_self, eval_zero']
    rw [← pow_one (idealOfVars (Fin 2) K), mem_pow_idealOfVars_iff']
    constructor
    · intro h s hs
      have hs0 : s = 0 := (Finsupp.degree_eq_zero_iff s).mp (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hs))
      simpa [hs0, constantCoeff_eq] using h
    · intro h
      simpa [constantCoeff_eq] using h 0 (by simp)
  have hp : pointIdeal (0 : K) 0 =
      Ideal.span ({X 0, X 1} : Set (MvPolynomial (Fin 2) K)) := by
    rw [hz]
    have hs : Set.range (X : Fin 2 → MvPolynomial (Fin 2) K) = {X 0, X 1} := by
      ext P
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    exact congrArg Ideal.span hs
  have hm : (pointIdeal (0 : K) 0).map (shift₂ (-x) (-y)).toRingEquiv.toRingHom =
      pointIdeal x y := by
    ext P
    rw [Ideal.mem_map_iff_of_surjective (shift₂ (-x) (-y)).toRingEquiv.toRingHom (shift₂ (-x) (-y)).surjective]
    constructor
    · rintro ⟨Q,hQ,rfl⟩
      simpa using (shift₂_mem_pointIdeal x y (-x) (-y) Q).mpr (by simpa using hQ)
    · intro hP
      refine ⟨shift₂ x y P, ?_, ?_⟩
      · exact (shift₂_mem_pointIdeal 0 0 x y P).mpr (by simpa using hP)
      · simp [shift₂_add]
  rw [← hm, hp, Ideal.map_span]
  simp [Set.image_insert_eq, Set.image_singleton, sub_eq_add_neg]

private noncomputable def axisIdeal (i : Fin 2) (x : K) :=
  Ideal.span ({X i - C x} : Set (MvPolynomial (Fin 2) K))

private theorem axisIdeal_sup_eq_top (i : Fin 2) {x y : K} (h : x ≠ y) :
    axisIdeal i x ⊔ axisIdeal i y = ⊤ := by
  let J := axisIdeal i x ⊔ axisIdeal i y
  have hx : X i - C x ∈ J := (show axisIdeal i x ≤ J from le_sup_left) (Ideal.subset_span (by simp))
  have hy : X i - C y ∈ J := (show axisIdeal i y ≤ J from le_sup_right) (Ideal.subset_span (by simp))
  have hz := J.sub_mem hy hx
  have he : (X i - C y) - (X i - C x) = C (x-y) := by rw [map_sub]; abel
  rw [he] at hz
  exact Ideal.eq_top_of_isUnit_mem J hz ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr h)).map C)

private theorem pointIdeal_eq_sup (x y : K) :
    pointIdeal x y = axisIdeal 0 x ⊔ axisIdeal 1 y := by
  rw [pointIdeal_eq_span, axisIdeal, axisIdeal, ← Ideal.span_union]
  simpa using (Ideal.span_pair_comm (x := X 0 - C x) (y := X 1 - C y))

private theorem fin_val_cast_injective (p m : ℕ) [CharP K p] (hm : m ≤ p) :
    Function.Injective (fun i : Fin m => (i.val : K)) := by
  intro i j hij
  apply Fin.ext
  exact CharP.natCast_injOn_Iio K p (i.isLt.trans_le hm) (j.isLt.trans_le hm) hij

theorem grid_pointIdeals_pairwise (p m n : ℕ) [CharP K p] (hm : m ≤ p) (hn : n ≤ p) :
    Pairwise (fun a b : Fin m × Fin n =>
      pointIdeal (a.1.val : K) (a.2.val : K) ⊔ pointIdeal (b.1.val : K) (b.2.val : K) = ⊤) := by
  intro a b hab
  rw [pointIdeal_eq_sup, pointIdeal_eq_sup]
  apply top_unique
  by_cases he : a.1 = b.1
  · have hne : a.2 ≠ b.2 := fun h => hab (Prod.ext he h)
    have ht := axisIdeal_sup_eq_top (K := K) 1
      (fun h => hne (fin_val_cast_injective (K := K) p n hn h))
    rw [← ht]
    exact sup_le_sup le_sup_right le_sup_right
  · have ht := axisIdeal_sup_eq_top (K := K) 0
      (fun h => he (fin_val_cast_injective (K := K) p m hm h))
    rw [← ht]
    exact sup_le_sup le_sup_left le_sup_left

private theorem axisIdeal_iInf {p m : ℕ} [CharP K p] (hm : m ≤ p) (i : Fin 2) :
    (⨅ a : Fin m, axisIdeal i (a.val : K)) = Ideal.span ({gridFactor K i m} : Set _) := by
  rw [gridFactor, ← Ideal.prod_span_singleton]
  have hp : (∏ a : Fin m, axisIdeal i (a.val : K)) = ⨅ a : Fin m, axisIdeal i (a.val : K) := by
    simpa using (Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := Finset.univ) (J := fun a : Fin m => axisIdeal i (a.val : K))
      (fun a _ b _ hab => Ideal.isCoprime_iff_sup_eq.mpr
        (axisIdeal_sup_eq_top i (fun h => hab (fin_val_cast_injective p m hm h)))))
  rw [← hp, Fin.prod_univ_eq_prod_range (fun a : ℕ => axisIdeal i (a : K))]
  rfl

private theorem sup_iInf_of_pairwise {A ι : Type*} [CommRing A] [Fintype ι]
    (J : Ideal A) (V : ι → Ideal A) (hV : Pairwise (fun i j => V i ⊔ V j = ⊤)) :
    (⨅ i, J ⊔ V i) = J ⊔ ⨅ i, V i := by
  apply le_antisymm
  · intro f hf
    simpa using crt_truncated_membership V hV J 1
      (fun i => by simpa using Ideal.mem_iInf.mp hf i)
  · refine le_iInf ?_
    intro i
    exact sup_le_sup_left (iInf_le V i) J

theorem grid_pointIdeal_iInf (p m n : ℕ) [CharP K p] (hm : m ≤ p) (hn : n ≤ p) :
    (⨅ a : Fin m × Fin n, pointIdeal (a.1.val : K) (a.2.val : K)) =
      Ideal.span ({gridFactor K 0 m, gridFactor K 1 n} : Set _) := by
  rw [iInf_prod]
  simp only [pointIdeal_eq_sup]
  simp_rw [sup_iInf_of_pairwise _ (fun b : Fin n => axisIdeal 1 (b.val : K))
    (fun a b hab => axisIdeal_sup_eq_top 1 (fun he => hab (fin_val_cast_injective p n hn he)))]
  rw [axisIdeal_iInf hn]
  simp_rw [sup_comm (axisIdeal 0 _)]
  rw [sup_iInf_of_pairwise _ (fun a : Fin m => axisIdeal 0 (a.val : K))
    (fun a b hab => axisIdeal_sup_eq_top 0 (fun he => hab (fin_val_cast_injective p m hm he))),
    axisIdeal_iInf hm, sup_comm, ← Ideal.span_union]
  simpa using (Ideal.span_pair_comm (x := gridFactor K 1 n) (y := gridFactor K 0 m))

end Singmaster

end Src087

section Src088

open MvPolynomial
open scoped Classical
namespace Singmaster

variable {K : Type*} [Field K]

noncomputable def line₂ (b d t : K) : MvPolynomial (Fin 2) K :=
  C b * X 0 + C d * X 1 - C t

theorem line₂_degree_left (b d t : K) :
    (line₂ b d t).degreeOf 0 = if b = 0 then 0 else 1 := by
  have h₀ : (C d * X (1 : Fin 2) - C t).degreeOf 0 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_sub_le ..).trans
    rw [degreeOf_mul_X_of_ne _ (by decide),degreeOf_C,degreeOf_C]
    exact le_rfl
  rw [line₂, add_sub_assoc]
  by_cases h : b = 0
  · simpa [h] using h₀
  have h₁ : (C b * X (0 : Fin 2)).degreeOf 0 = 1 := by
    rw [degreeOf_mul_eq (C_ne_zero.mpr h) (X_ne_zero _), degreeOf_C, degreeOf_X_self]
  rw [degreeOf_add_eq_of_degreeOf_lt (by rw [h₀,h₁];decide), h₁, ite_eq_right h]

theorem line₂_degree_right (b d t : K) :
    (line₂ b d t).degreeOf 1 = if d = 0 then 0 else 1 := by
  have h₀ : (C b * X (0 : Fin 2) - C t).degreeOf 1 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_sub_le ..).trans
    rw [degreeOf_mul_X_of_ne _ (by decide),degreeOf_C,degreeOf_C]
    exact le_rfl
  rw [line₂,add_comm,add_sub_assoc]
  by_cases h : d = 0
  · simpa [h] using h₀
  have h₁ : (C d * X (1 : Fin 2)).degreeOf 1 = 1 := by
    rw [degreeOf_mul_eq (C_ne_zero.mpr h) (X_ne_zero _), degreeOf_C, degreeOf_X_self]
  rw [degreeOf_add_eq_of_degreeOf_lt (by rw [h₀,h₁];decide), h₁, ite_eq_right h]

theorem shift₂_line₂ (u v b d t : K) :
    shift₂ u v (line₂ b d t) = line₂ b d (t - (b*u+d*v)) := by
  simp only [line₂, map_add, map_sub, map_mul, shift₂_C, shift₂_X_zero, shift₂_X_one]
  ring

theorem line₂_associated_iff {b d t s : K} (h : b ≠ 0 ∨ d ≠ 0) :
    Associated (line₂ b d t) (line₂ b d s) ↔ t = s := by
  constructor
  · intro hA
    obtain ⟨x,y,hxy⟩ : ∃ x y : K, b*x+d*y=t := by
      rcases h with h | h
      · exact ⟨t/b,0,by simp [mul_div_cancel₀ _ h]⟩
      · exact ⟨0,t/d,by simp [mul_div_cancel₀ _ h]⟩
    let f := MvPolynomial.eval (fun i : Fin 2 => if i = 0 then x else y)
    have hz : f (line₂ b d t) = 0 := by simp [f,line₂,hxy]
    have hh := map_dvd f hA.dvd
    rw [hz,zero_dvd_iff] at hh
    simpa [f,line₂,hxy, sub_eq_zero] using hh
  · intro he; rw [he]

theorem line₂_scaled_associated (b d x y g : K) (hg : g ≠ 0) :
    Associated (line₂ (b*g) (d*g) (b*g*x+d*g*y)) (line₂ b d (b*x+d*y)) := by
  have he : line₂ (b*g) (d*g) (b*g*x+d*g*y) = line₂ b d (b*x+d*y) * C g := by
    simp only [line₂,map_add,map_mul]
    ring
  rw [he]
  exact associated_mul_unit_left _ _ ((isUnit_iff_ne_zero.mpr hg).map C)

theorem small_int_cast_ne_zero (p : ℕ) [CharP K p] {i : ℤ}
    (hi : i.natAbs < p) (hn : i ≠ 0) : (i:K) ≠ 0 := by
  intro he
  have hd := (CharP.intCast_eq_zero_iff K p i).mp he
  exact hn (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hi))

theorem primitive_line (p : ℕ) [CharP K p] {i j : ℤ} {n : ℕ}
    (hn : n < p) (hi : i.natAbs ≤ n) (hj : j.natAbs ≤ n) (h : i ≠ 0 ∨ j ≠ 0)
    (x y : K) :
    ∃ b d : ℤ, Nat.Coprime b.natAbs d.natAbs ∧ (b ≠ 0 ∨ d ≠ 0) ∧
      b.natAbs ≤ n ∧ d.natAbs ≤ n ∧
      Associated (line₂ (i:K) (j:K) ((i:K)*x+(j:K)*y)) (line₂ (b:K) (d:K) ((b:K)*x+(d:K)*y)) := by
  have hh : 0 < i.gcd j ∧ i.gcd j ≤ n := by
    rcases h with h | h
    · exact ⟨Int.gcd_pos_of_ne_zero_left j h,(Int.gcd_le_natAbs_left j h).trans hi⟩
    · exact ⟨Int.gcd_pos_of_ne_zero_right i h,(Int.gcd_le_natAbs_right i h).trans hj⟩
  obtain ⟨b,d,hbd,hb,hd⟩ := Int.exists_gcd_one hh.1
  have hgb : i.natAbs = b.natAbs * i.gcd j := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hb
  have hgd : j.natAbs = d.natAbs * i.gcd j := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hd
  have hcop : Nat.Coprime b.natAbs d.natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one, ←Int.gcd_eq_natAbs,hbd]
  have hne : b ≠ 0 ∨ d ≠ 0 := Int.ne_zero_of_gcd (by omega)
  refine ⟨b,d,hcop,hne,(Nat.le_mul_of_pos_right _ hh.1).trans (hgb.symm.trans_le hi),
    (Nat.le_mul_of_pos_right _ hh.1).trans (hgd.symm.trans_le hj),?_⟩
  have hg : (i.gcd j : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun hd => (hh.2.trans_lt hn).not_ge (Nat.le_of_dvd hh.1 hd)
  have hbi : (i:K) = (b:K) * (i.gcd j : K) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z:K)) hb
  have hdj : (j:K) = (d:K) * (i.gcd j : K) := by
    simpa only [Int.cast_mul,Int.cast_natCast] using congrArg (fun z : ℤ => (z:K)) hd
  rw [hbi,hdj]
  exact line₂_scaled_associated _ _ _ _ _ hg

end Singmaster

end Src088

section Src089

namespace Singmaster
open MvPolynomial
variable {K : Type*} [Field K]

theorem sum_degreeOf_le_of_pow_dvd {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial (Fin 2) K) (B : MvPolynomial (Fin 2) K)
    (hB : B ≠ 0) (e : ℕ) (k : Fin 2)
    (hirr : ∀ j, Irreducible (f j))
    (hpair : Pairwise (fun i j => ¬ Associated (f i) (f j)))
    (hdvd : ∀ j, (f j)^e ∣ B) :
    e * (∑ j, (f j).degreeOf k) ≤ B.degreeOf k := by
  classical
  have hprod : (∏ j, (f j)^e) ∣ B := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro i _ j _ hij
      exact ((hirr i).isRelPrime_iff_not_dvd.mpr (fun h =>
        hpair hij ((hirr i).associated_of_dvd (hirr j) h))).pow
    · intro j _
      exact hdvd j
  obtain ⟨Q,hQ⟩ := hprod
  have hni (i : ι) : f i ≠ 0 := (hirr i).ne_zero
  have hprod_ne : (∏ j, (f j)^e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero e (hni j))
  have hQ_ne : Q ≠ 0 := by
    intro heq
    exact hB (by simp [hQ, heq])
  rw [hQ, degreeOf_mul_eq hprod_ne hQ_ne, degreeOf_prod_eq _ _
    (fun j _ => pow_ne_zero e (hni j))]
  simp only [degreeOf_pow_eq k _ e (hni _), ← Finset.mul_sum]
  omega

private theorem irreducible_degree_positive {R : MvPolynomial (Fin 2) K}
    (hR : Irreducible R) : 0 < R.degreeOf 0 + R.degreeOf 1 := by
  classical
  by_contra! h
  have h0 : R.degreeOf 0 ≤ 0 := by omega
  have h1 : R.degreeOf 1 ≤ 0 := by omega
  have he : R = C (R.coeff 0) := by
    apply MvPolynomial.ext
    intro s
    rw [coeff_C]
    split
    · rename_i hs
      simp [hs]
    · rename_i hs
      by_contra hn
      have hm : s ∈ R.support := mem_support_iff.mpr hn
      apply hs
      ext i
      fin_cases i
      · exact (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h0 s hm)).symm
      · exact (Nat.eq_zero_of_le_zero (degreeOf_le_iff.mp h1 s hm)).symm
  have hc : R.coeff 0 ≠ 0 := by
    intro hz
    exact hR.ne_zero (he.trans (by simp [hz]))
  exact hR.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc).map (C (σ := Fin 2)))

theorem shift_collision_period_nondegenerate (p m n : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (hm : m ≤ p) (hn : n ≤ p) (R B : MvPolynomial (Fin 2) K)
    (hirr : Irreducible R) (hB : B ≠ 0)
    (hdeg : B.degreeOf 0 + B.degreeOf 1 < m*n)
    (hR : ∀ z : Fin m × Fin n, R ∣ shift₂ (z.1.val : K) (z.2.val : K) B) :
    ∃ i j : ℤ, i.natAbs < m ∧ j.natAbs < n ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      ((i : K) ≠ 0 ∨ (j : K) ≠ 0) ∧ shift₂ (i : K) (j : K) R = R := by
  classical
  let f (z : Fin m × Fin n) := shift₂ (-(z.1.val : K)) (-(z.2.val : K)) R
  have hfdvd (z : Fin m × Fin n) : f z ∣ B := by
    have hd := map_dvd (shift₂ (-(z.1.val : K)) (-(z.2.val : K))) (hR z)
    simpa [f, shift₂_add] using hd
  have hfirr (z : Fin m × Fin n) : Irreducible (f z) := hirr.map (shift₂ _ _)
  have hnot : ¬ Pairwise (fun i j => ¬ Associated (f i) (f j)) := by
    intro hpair
    have h0 := sum_degreeOf_le_of_pow_dvd f B hB 1 0 hfirr hpair
      (fun z => by simpa using hfdvd z)
    have h1 := sum_degreeOf_le_of_pow_dvd f B hB 1 1 hfirr hpair
      (fun z => by simpa using hfdvd z)
    have hh : m*n ≤ (∑ z, (f z).degreeOf 0) + (∑ z, (f z).degreeOf 1) := by
      rw [← Finset.sum_add_distrib]
      have hs : ∑ _z : Fin m × Fin n, (1 : ℕ) ≤
          ∑ z : Fin m × Fin n, ((f z).degreeOf 0 + (f z).degreeOf 1) := by
        exact Finset.sum_le_sum (fun z _ => irreducible_degree_positive (hfirr z))
      simpa using hs
    omega
  simp only [Pairwise, not_forall, not_not] at hnot
  obtain ⟨z,w,hnw,hassoc⟩ := hnot
  let i : ℤ := (z.1.val : ℤ) - w.1.val
  let j : ℤ := (z.2.val : ℤ) - w.2.val
  have hi : i.natAbs < m := by
    have hz := z.1.isLt
    have hw := w.1.isLt
    dsimp [i]
    omega
  have hj : j.natAbs < n := by
    have hz := z.2.isLt
    have hw := w.2.isLt
    dsimp [j]
    omega
  have hnK : (i : K) ≠ 0 ∨ (j : K) ≠ 0 := by
    by_contra! hh
    have hi' : (z.1.val : K) = (w.1.val : K) := by
      simpa [i, sub_eq_zero] using hh.1
    have hj' : (z.2.val : K) = (w.2.val : K) := by
      simpa [j, sub_eq_zero] using hh.2
    have hmodi := (CharP.cast_eq_iff_mod_eq K p).mp hi'
    have hmodj := (CharP.cast_eq_iff_mod_eq K p).mp hj'
    have hizw : z.1 = w.1 := Fin.ext (by
      simpa only [Nat.mod_eq_of_lt (z.1.isLt.trans_le hm),
        Nat.mod_eq_of_lt (w.1.isLt.trans_le hm)] using hmodi)
    have hjzw : z.2 = w.2 := Fin.ext (by
      simpa only [Nat.mod_eq_of_lt (z.2.isLt.trans_le hn),
        Nat.mod_eq_of_lt (w.2.isLt.trans_le hn)] using hmodj)
    exact hnw (Prod.ext hizw hjzw)
  have hnZ : i ≠ 0 ∨ j ≠ 0 := by
    rcases hnK with hi | hj
    · exact Or.inl fun h => hi (by simp [h])
    · exact Or.inr fun h => hj (by simp [h])
  have hA : Associated R (shift₂ (i : K) (j : K) R) := by
    have h := hassoc.map (shift₂ (z.1.val : K) (z.2.val : K))
    simpa [f, i, j, shift₂_add, sub_eq_add_neg] using h
  exact ⟨i,j,hi,hj,hnZ,hnK,shift₂_eq_of_associated p _ _ R hirr.ne_zero hA.symm⟩

theorem shift_collision_period (p m n : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (hm : m ≤ p) (hn : n ≤ p) (R B : MvPolynomial (Fin 2) K)
    (hirr : Irreducible R) (hB : B ≠ 0)
    (hdeg : B.degreeOf 0 + B.degreeOf 1 < m*n)
    (hR : ∀ z : Fin m × Fin n, R ∣ shift₂ (z.1.val : K) (z.2.val : K) B) :
    ∃ i j : ℤ, i.natAbs < m ∧ j.natAbs < n ∧ (i ≠ 0 ∨ j ≠ 0) ∧
      shift₂ (i : K) (j : K) R = R := by
  obtain ⟨i,j,hi,hj,hij,_,hp⟩ :=
    shift_collision_period_nondegenerate p m n hm hn R B hirr hB hdeg hR
  exact ⟨i,j,hi,hj,hij,hp⟩

end Singmaster

end Src089

section Src090

open MvPolynomial
open scoped Classical
namespace Singmaster
variable {K : Type*} [Field K]

def Admissible (m n A : ℕ) (b d : ℤ) : Prop :=
  b.natAbs ≤ A ∧ d.natAbs ≤ A ∧ (b ≠ 0 ∨ d ≠ 0) ∧
    (b ≠ 0 → (normalValues m n b d).card ≤ A*m) ∧
    (d ≠ 0 → (normalValues m n b d).card ≤ A*n)

theorem affine_total_degree (B : MvPolynomial (Fin 2) K) :
    B.totalDegree ≤ B.degreeOf 0 + B.degreeOf 1 := by
  rw [totalDegree]
  apply Finset.sup_le
  intro s hs
  rw [Finsupp.sum_fintype s _ (by simp), Fin.sum_univ_two]
  exact Nat.add_le_add (degreeOf_le_iff.mp le_rfl s hs) (degreeOf_le_iff.mp le_rfl s hs)

theorem normal_cast_inj (K : Type*) [Field K] (p : ℕ) [CharP K p]
    {m n : ℕ} {b d : ℤ} (hmn : m ≤ n) (hp : 10*n^2 < p)
    (hb : b.natAbs ≤ n) (hd : d.natAbs ≤ n) :
    Set.InjOn (fun t : ℤ => (t:K)) ↑(normalValues m n b d) := by
  intro t ht s hs hh
  obtain ⟨⟨x,y⟩,hz,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨⟨x',y'⟩,hz',rfl⟩ := Finset.mem_image.mp hs
  simp only [Finset.mem_product,Finset.mem_range] at hz hz'
  apply (normal_mod_eq_iff (x := x) (x' := x') (y := y) (y' := y') hp hb hd
    (by omega) (by omega) (by omega) (by omega)).mp
  exact (CharP.intCast_eq_intCast K p).mp hh

theorem translated_line {m n e : ℕ} {b d : ℤ} {w : K}
    {B : MvPolynomial (Fin 2) K}
    (hIr : Irreducible (line₂ (b:K) (d:K) w))
    (hline : ∀ z : Fin m × Fin n,
      (line₂ (b:K) (d:K) w)^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B)
    {t : ℤ} (ht : t ∈ normalValues m n b d) :
    Irreducible (line₂ (b:K) (d:K) (w+(t:K))) ∧
      (line₂ (b:K) (d:K) (w+(t:K)))^e ∣ B := by
  obtain ⟨⟨x,y⟩,hz,rfl⟩ := Finset.mem_image.mp ht
  simp only [Finset.mem_product,Finset.mem_range] at hz
  let z : Fin m × Fin n := (⟨x,hz.1⟩,⟨y,hz.2⟩)
  have he : shift₂ (-(x:K)) (-(y:K)) (line₂ (b:K) (d:K) w) =
      line₂ (b:K) (d:K) (w+((b*(x:ℤ)+d*(y:ℤ):ℤ):K)) := by
    rw [shift₂_line₂]
    congr 1
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    ring
  change Irreducible (line₂ (b:K) (d:K) (w+((b*(x:ℤ)+d*(y:ℤ):ℤ):K))) ∧
    line₂ (b:K) (d:K) (w+((b*(x:ℤ)+d*(y:ℤ):ℤ):K)) ^ e ∣ B
  rw [←he]
  refine ⟨hIr.map _, ?_⟩
  have h := map_dvd (shift₂ (-(x:K)) (-(y:K))) (hline z)
  simpa [z,shift₂_add] using h

theorem line_degree_count {m n e : ℕ} {b d : ℤ} {w : K}
    {B : MvPolynomial (Fin 2) K} (p : ℕ) [CharP K p]
    (hmn : m ≤ n) (hp : 10*n^2 < p) (hnp : n < p)
    (hb : b.natAbs ≤ n) (hd : d.natAbs ≤ n) (hne : b ≠ 0 ∨ d ≠ 0)
    (hB : B ≠ 0) (hIr : Irreducible (line₂ (b:K) (d:K) w))
    (hline : ∀ z : Fin m × Fin n,
      (line₂ (b:K) (d:K) w)^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B) :
    (b ≠ 0 → e * (normalValues m n b d).card ≤ B.degreeOf 0) ∧
    (d ≠ 0 → e * (normalValues m n b d).card ≤ B.degreeOf 1) := by
  let S := normalValues m n b d
  let f : S → MvPolynomial (Fin 2) K := fun t => line₂ (b:K) (d:K) (w+(t.val:K))
  have hirr : ∀ t, Irreducible (f t) :=
    fun t => (translated_line hIr hline t.property).1
  have hdvd : ∀ t, (f t)^e ∣ B :=
    fun t => (translated_line hIr hline t.property).2
  have hb' : b ≠ 0 → (b:K) ≠ 0 := small_int_cast_ne_zero p (hb.trans_lt hnp)
  have hd' : d ≠ 0 → (d:K) ≠ 0 := small_int_cast_ne_zero p (hd.trans_lt hnp)
  have hpair : Pairwise fun s t => ¬Associated (f s) (f t) := by
    intro s t hst ha
    have he := (line₂_associated_iff (hne.imp hb' hd')).mp ha
    have hcast := add_left_cancel he
    exact hst (Subtype.ext ((normal_cast_inj K p hmn hp hb hd) s.property t.property hcast))
  constructor
  · intro h
    have hsum := sum_degreeOf_le_of_pow_dvd f B hB e 0 hirr hpair hdvd
    simpa [f,line₂_degree_left,hb' h,S] using hsum
  · intro h
    have hsum := sum_degreeOf_le_of_pow_dvd f B hB e 1 hirr hpair hdvd
    simpa [f,line₂_degree_right,hd' h,S] using hsum

theorem admissible_of_degree_count {m n A e : ℕ} {b d : ℤ}
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (he : 0 < e)
    (hne : b ≠ 0 ∨ d ≠ 0) (hcop : Nat.Coprime b.natAbs d.natAbs)
    (hleft : b ≠ 0 → e * (normalValues m n b d).card ≤ A*m)
    (hright : d ≠ 0 → e * (normalValues m n b d).card ≤ A*n) :
    e ≤ A ∧ Admissible m n A b d := by
  have hl := Nat.le_mul_of_pos_left (normalValues m n b d).card he
  have hbd : e ≤ A := by
    rcases hne with hb | hd
    · have hcard : m ≤ (normalValues m n b d).card :=
        le_normalValues_card_left (by omega) hb
      exact Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ hcard).trans (hleft hb)) (by omega)
    · have hcard : n ≤ (normalValues m n b d).card :=
        le_normalValues_card_right (by omega) hd
      exact Nat.le_of_mul_le_mul_right
        ((Nat.mul_le_mul_left _ hcard).trans (hright hd)) (by omega)
  have hh : b.natAbs ≤ A ∧ d.natAbs ≤ A := by
    by_cases hb : b = 0
    · rw [hb, Int.natAbs_zero,Nat.coprime_zero_left] at hcop
      rw [hb,Int.natAbs_zero,hcop]
      omega
    by_cases hd : d = 0
    · rw [hd, Int.natAbs_zero,Nat.coprime_zero_right] at hcop
      rw [hd,Int.natAbs_zero,hcop]
      omega
    exact (normal_coeff_bounds hm.le hmn ha he hb hd hcop (hleft hb)).2.2
  exact ⟨hbd,hh.1,hh.2,hne,fun hb => hl.trans (hleft hb),fun hd => hl.trans (hright hd)⟩

theorem common_power_line {m n A e : ℕ} {R B : MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p) (he : 0 < e)
    (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n)) (hirr : Irreducible R)
    (hR : ∀ z : Fin m × Fin n, R^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B)
    (x y : K) (hz : R ∈ pointIdeal x y) :
    e ≤ A ∧ ∃ b d : ℤ, Admissible m n A b d ∧
      Associated R (line₂ (b:K) (d:K) ((b:K)*x+(d:K)*y)) := by
  have hnp : n < p := by
    have hh := Nat.le_mul_of_pos_right n (show 0 < n by omega)
    rw [Nat.pow_two] at hp
    omega
  have hmn' : m*n < p := by
    have hh := Nat.mul_le_mul_right n hmn
    rw [Nat.pow_two] at hp
    omega
  obtain ⟨h₁,h₂⟩ := mem_box_iff.mp hbox
  have hdeg : B.degreeOf 0 + B.degreeOf 1 < m*n := by
    have h₃ := Nat.mul_le_mul_left A hmn
    have h₄ := Nat.mul_lt_mul_of_pos_right hm (show 0 < n by omega)
    rw [Nat.mul_assoc] at h₄
    omega
  have hR' (z : Fin m × Fin n) : R ∣ shift₂ (z.1.val:K) (z.2.val:K) B :=
    (dvd_pow_self _ he.ne').trans (hR z)
  obtain ⟨i,j,hi,hj,hij,hij',hs⟩ := shift_collision_period_nondegenerate p m n
    (hmn.trans hnp.le) hnp.le R B hirr hB hdeg hR'
  let z : Fin m × Fin n := (⟨0,by omega⟩,⟨0,by omega⟩)
  have hdvd : R ∣ B := by simpa [z] using hR' z
  have hboxR := box_of_dvd hB hdvd (show B ∈ box K (B.degreeOf 0) (B.degreeOf 1)
    from mem_box_iff.mpr ⟨le_rfl,le_rfl⟩)
  have hD : R.totalDegree < p :=
    (affine_total_degree R).trans_lt ((Nat.add_le_add (mem_box_iff.mp hboxR).1
      (mem_box_iff.mp hboxR).2).trans_lt (hdeg.trans hmn'))
  have hline := period_line_associated p (i:K) (j:K) x y hij' R hD hs
    (mem_pointIdeal.mp hz) hirr
  have hi' : (-i).natAbs ≤ n := by rw [Int.natAbs_neg]; omega
  obtain ⟨b,d,hcop,hne,hb,hd,heq⟩ := primitive_line p hnp hj.le hi'
    (by omega) x y
  rw [Int.cast_neg] at heq
  have hA := hline.trans heq
  have hdiv : ∀ z : Fin m × Fin n,
      (line₂ (b:K) (d:K) ((b:K)*x+(d:K)*y))^e ∣ shift₂ (z.1.val:K) (z.2.val:K) B :=
    fun z => hA.pow_pow.dvd_iff_dvd_left.mp (hR z)
  obtain ⟨hleft,hright⟩ := line_degree_count p hmn hp hnp hb hd hne hB (hA.irreducible hirr) hdiv
  obtain ⟨he',hg⟩ := admissible_of_degree_count ha hm hmn he hne hcop
    (fun hb => (hleft hb).trans h₁) (fun hd => (hright hd).trans h₂)
  exact ⟨he',b,d,hg,hA⟩

end Singmaster

end Src090

section Src091

namespace Singmaster
open MvPolynomial

private theorem grid_linear_degree (K : Type*) [Field K] (i : Fin 2) (a : K) :
    (X i - C a).degreeOf i = 1 := by
  rw [sub_eq_add_neg, ← map_neg]
  exact (degreeOf_add_eq_of_degreeOf_lt (q := C (-a))
    (p := (X i : MvPolynomial (Fin 2) K)) (i := i) (by simp)).trans (by simp)

theorem gridFactor_ne_zero (K : Type*) [Field K] (i : Fin 2) (m : ℕ) :
    gridFactor K i m ≠ 0 := by
  rw [gridFactor]
  apply Finset.prod_ne_zero_iff.mpr
  intro r _ h
  have hh := grid_linear_degree K i (r : K)
  rw [h, degreeOf_zero] at hh
  omega

theorem gridFactor_degree_self (K : Type*) [Field K] (i : Fin 2) (m : ℕ) :
    (gridFactor K i m).degreeOf i = m := by
  rw [gridFactor, degreeOf_prod_eq _ _]
  · simp only [grid_linear_degree, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_id]
  · intro r _ h
    have hh := grid_linear_degree K i (r : K)
    rw [h, degreeOf_zero] at hh
    omega

theorem gridFactor_degree_other (K : Type*) [Field K] (i j : Fin 2) (m : ℕ)
    (hij : i ≠ j) : (gridFactor K i m).degreeOf j = 0 := by
  rw [gridFactor]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_prod_le _ _ _).trans ?_
  have h (r : ℕ) : (X i - C (r : K)).degreeOf j = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_sub_le _ _ _).trans (by simp only [degreeOf_X_of_ne hij.symm, degreeOf_C, max_self, le_refl])
  simp only [h, Finset.sum_const_zero, le_refl]

private theorem finOne_constant {K : Type*} [Field K] (A : MvPolynomial (Fin 1) K)
    (h : A.degreeOf 0 = 0) : A = C (A.coeff 0) := by
  classical
  apply totalDegree_eq_zero_iff_eq_C.mp
  apply Nat.eq_zero_of_le_zero
  rw [totalDegree]
  apply Finset.sup_le
  intro s hs
  have h0 := degreeOf_le_iff.mp h.le s hs
  have he : s = 0 := by
    apply Finsupp.ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
    exact Nat.eq_zero_of_le_zero h0
  simp [he]

private theorem finSucc_rename (K : Type*) [Field K] (A : MvPolynomial (Fin 1) K) :
    finSuccEquiv K 1 (rename Fin.succ A) = Polynomial.C A := by
  have h : (finSuccEquiv K 1).toAlgHom.comp (rename Fin.succ) =
      (IsScalarTower.toAlgHom K (MvPolynomial (Fin 1) K)
        (Polynomial (MvPolynomial (Fin 1) K))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [finSuccEquiv_X_succ, Polynomial.algebraMap_eq]
  exact DFunLike.congr_fun h A

private theorem axis_division_zero {K : Type*} [Field K]
    (F P : MvPolynomial (Fin 2) K) (hF0 : F ≠ 0) (hF : F.degreeOf 1 = 0) :
    ∃ Q R, P = F * Q + R ∧ (R = 0 ∨ R.degreeOf 0 < F.degreeOf 0) ∧
      R.degreeOf 1 ≤ P.degreeOf 1 := by
  classical
  let E := finSuccEquiv K 1
  let A := E F
  have hA : A ≠ 0 := by
    exact fun h => hF0 (E.injective (h.trans E.map_zero.symm))
  let a := A.leadingCoeff.coeff 0
  have hAc : A.leadingCoeff = C a := by
    apply finOne_constant
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_coeff_finSuccEquiv F 0 A.natDegree).trans (show F.degreeOf (Fin.succ (0 : Fin 1)) ≤ 0 from hF.le)
  have ha : a ≠ 0 := by
    intro hz
    exact Polynomial.leadingCoeff_ne_zero.mpr hA (hAc.trans (by simp [hz]))
  let goal (P : MvPolynomial (Fin 2) K) :=
    ∃ Q R, P = F * Q + R ∧ (R = 0 ∨ R.degreeOf 0 < F.degreeOf 0) ∧
      R.degreeOf 1 ≤ P.degreeOf 1
  suffices hall : ∀ P, goal P from hall P
  intro P
  induction P using (measure (degreeOf (0 : Fin 2))).wf.induction with
  | h P ih =>
    by_cases hp : P = 0
    · exact ⟨0,0,by simp [hp],Or.inl rfl,by simp [hp]⟩
    by_cases hlt : P.degreeOf 0 < F.degreeOf 0
    · exact ⟨0,P,by simp,Or.inr hlt,le_rfl⟩
    let U := E P
    have hU : U ≠ 0 := by exact fun h => hp (E.injective (h.trans E.map_zero.symm))
    let d := U.natDegree - A.natDegree
    have hd : A.natDegree + d = U.natDegree := by
      have h : A.natDegree ≤ U.natDegree := by
        simpa only [A,U,E,natDegree_finSuccEquiv] using Nat.le_of_not_gt hlt
      dsimp [d]
      omega
    let c := C a⁻¹ * U.leadingCoeff
    have hc : c ≠ 0 := mul_ne_zero (by simpa using inv_ne_zero ha)
      (Polynomial.leadingCoeff_ne_zero.mpr hU)
    let M : MvPolynomial (Fin 2) K := rename Fin.succ c * X 0 ^ d
    have hM : E M = Polynomial.C c * Polynomial.X ^ d := by
      simp only [E,M,map_mul,map_pow,finSucc_rename,finSuccEquiv_X_zero]
    have he : (E (F*M)).natDegree = U.natDegree := by
      rw [map_mul, hM, Polynomial.natDegree_mul hA
        (mul_ne_zero (by simpa using hc) (pow_ne_zero _ Polynomial.X_ne_zero)),
        Polynomial.natDegree_mul (by simpa using hc) (pow_ne_zero _ Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow, Polynomial.natDegree_C, zero_add]
      exact hd
    have hlc : (E (F*M)).leadingCoeff = U.leadingCoeff := by
      rw [map_mul, hM, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_pow, mul_one]
      change A.leadingCoeff * c = _
      rw [hAc, show c = C a⁻¹ * U.leadingCoeff from rfl, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ ha, map_one, one_mul]
    let P' := P - F*M
    have hdec : (E P').degree < (U.natDegree : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro n hn
      change (E (P - F*M)).coeff n = 0
      rw [map_sub, Polynomial.coeff_sub]
      change U.coeff n - (E (F*M)).coeff n = 0
      rcases eq_or_lt_of_le hn with hh | hh
      · rw [← hh, Polynomial.coeff_natDegree, ← he, Polynomial.coeff_natDegree, hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hh,
          Polynomial.coeff_eq_zero_of_natDegree_lt (he ▸ hh), sub_self]
    have hMdeg : M.degreeOf 1 ≤ P.degreeOf 1 := by
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_X_pow_of_ne (i := (1 : Fin 2)) (j := 0) d (by decide), add_zero]
      change degreeOf (Fin.succ (0 : Fin 1)) (rename Fin.succ c) ≤ _
      rw [degreeOf_rename_of_injective (Fin.succ_injective 1)]
      refine (degreeOf_C_mul_le _ _ _).trans ?_
      exact degreeOf_coeff_finSuccEquiv P 0 U.natDegree
    have hP'deg : P'.degreeOf 1 ≤ P.degreeOf 1 := by
      refine (degreeOf_sub_le _ _ _).trans (max_le le_rfl ?_)
      exact (degreeOf_mul_le _ _ _).trans (by simpa [hF] using hMdeg)
    by_cases hP' : P' = 0
    · exact ⟨M,0, by simpa [P', sub_eq_zero] using hP', Or.inl rfl, by simp⟩
    have hP'0 : E P' ≠ 0 := fun h => hP' (E.injective (h.trans E.map_zero.symm))
    have hdec' : P'.degreeOf 0 < P.degreeOf 0 := by
      have hh := (Polynomial.degree_eq_natDegree hP'0).symm
      rw [← hh] at hdec
      have hd' : (E P').natDegree < U.natDegree := by exact_mod_cast hdec
      simpa only [E,U,natDegree_finSuccEquiv] using hd'
    obtain ⟨Q,R,hh,hr,hbound⟩ := ih P' hdec'
    refine ⟨M+Q,R,?_,hr,hbound.trans hP'deg⟩
    rw [mul_add, add_assoc, ← hh]
    dsimp [P']
    abel

theorem axis_division {K : Type*} [Field K] (i j : Fin 2) (hij : i ≠ j)
    (F P : MvPolynomial (Fin 2) K) (hF0 : F ≠ 0) (hF : F.degreeOf j = 0) :
    ∃ Q R, P = F * Q + R ∧ (R = 0 ∨ R.degreeOf i < F.degreeOf i) ∧
      R.degreeOf j ≤ P.degreeOf j := by
  let e := Equiv.swap i (0 : Fin 2)
  let E := renameEquiv K e
  have hi : e i = 0 := Equiv.swap_apply_left _ _
  have hj : e j = 1 := by
    have hne : e j ≠ (0 : Fin 2) := fun h => hij (e.injective (hi.trans h.symm))
    apply Fin.ext
    have hlt := (e j).isLt
    have h' : (e j).val ≠ 0 := fun h => hne (Fin.ext h)
    change (e j).val = 1
    omega
  have hdeg (A : MvPolynomial (Fin 2) K) (z : Fin 2) : (E A).degreeOf (e z) = A.degreeOf z :=
    degreeOf_rename_of_injective e.injective z
  have hF1 : (E F).degreeOf 1 = 0 := by rw [← hj,hdeg,hF]
  have hFE : E F ≠ 0 := fun h => hF0 (E.injective (h.trans E.map_zero.symm))
  obtain ⟨Q,R,he,hr,hd⟩ := axis_division_zero (E F) (E P) hFE hF1
  refine ⟨E.symm Q,E.symm R,?_,?_,?_⟩
  · have h := congrArg E.symm he
    simpa only [AlgEquiv.symm_apply_apply, map_add, map_mul] using h
  · rcases hr with rfl | hh
    · exact Or.inl E.symm.map_zero
    · have he' := hdeg (E.symm R) i
      rw [hi,E.apply_symm_apply] at he'
      rw [← he',← hdeg F i,hi]
      exact Or.inr hh
  · have he' := hdeg (E.symm R) j
    rw [hj,E.apply_symm_apply] at he'
    rw [← he',← hdeg P j,hj]
    exact hd

end Singmaster

end Src091

section Src092

namespace Singmaster

private theorem shift_bound (b k r : ℕ) (hk : k ≤ b) :
    ((b : ℤ) - (r : ℤ) * k) * (b + r).choose k ≤ (b : ℤ) * b.choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
    let n := b + r + 1
    have hn : k ≤ n := by dsimp [n]; omega
    have he0 : (b+r).choose k * n = n.choose k * (n-k) :=
      Nat.choose_mul_succ_eq (b+r) k
    have he : ((b+r).choose k : ℤ) * (n : ℤ) =
        (n.choose k : ℤ) * ((n : ℤ) - k) := by
      rw [← Int.ofNat_sub hn]
      exact_mod_cast he0
    have hc : ((b : ℤ) - (r+1 : ℕ) * k) * (n : ℤ) ≤
        ((b : ℤ) - r * k) * ((n : ℤ) - k) := by
      have hx : 0 ≤ (k : ℤ) * ((r : ℤ) + 1 + (r : ℤ) * k) := by
        exact mul_nonneg (by positivity) (by positivity)
      simp only [n, Nat.cast_add, Nat.cast_one] at *
      nlinarith only [hx]
    have hcn : 0 ≤ (n.choose k : ℤ) := by positivity
    have hnp : 0 < (n : ℤ) := by dsimp [n]; positivity
    change ((b : ℤ) - (r+1 : ℕ) * k) * (n.choose k : ℤ) ≤ _
    apply le_of_mul_le_mul_right ?_ hnp
    calc
      _ = (((b : ℤ) - (r+1 : ℕ) * k) * n) * n.choose k := by ring
      _ ≤ (((b : ℤ) - r * k) * ((n : ℤ) - k)) * n.choose k :=
        mul_le_mul_of_nonneg_right hc hcn
      _ = (((b : ℤ) - r * k) * (b+r).choose k) * n := by
        rw [mul_assoc, mul_comm ((n : ℤ) - k), ← he, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right ih hnp.le

theorem separated_rows {a b k l t : ℕ}
    (hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4 * l ^ 2 ≤ b) : b + l < a := by
  obtain ⟨hk, _, hat⟩ := hu
  obtain ⟨_, hb, hbt⟩ := hv
  change 1 ≤ k at hk
  change a.choose k = t at hat
  change 2 * l ≤ b at hb
  change b.choose l = t at hbt
  have hkb : k ≤ b := by omega
  have hprod : l * k ≤ l * l := Nat.mul_le_mul_left _ hkl.le
  have hlpos : 2 ≤ l := by omega
  have h'b : 2 * l * k ≤ b := by nlinarith only [hbig, hprod]
  have hlin : 4 * l ≤ b := by
    have h0 : l ≤ l*l := by nlinarith only [Nat.mul_le_mul_left l (show 1 ≤ l by omega)]
    nlinarith only [h0,hbig]
  have hfar : 2 * (k+1) < b-k := by omega
  have hshift : (b+l).choose k ≤ 2 * b.choose k := by
    have haux := shift_bound b k l hkb
    have hpos : 0 < (b : ℤ) := by exact_mod_cast (show 0 < b by omega)
    have h'bz : (2 : ℤ) * l * k ≤ b := by exact_mod_cast h'b
    have hmain : (b : ℤ) * (b+l).choose k ≤ (b : ℤ) * (2 * b.choose k) := by
      have hcoeff : (b : ℤ) ≤ 2 * ((b : ℤ) - l * k) := by linarith
      calc
        _ ≤ (2 * ((b : ℤ) - l * k)) * (b+l).choose k :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = 2 * (((b : ℤ) - l * k) * (b+l).choose k) := by ring
        _ ≤ 2 * ((b : ℤ) * b.choose k) := mul_le_mul_of_nonneg_left haux (by decide)
        _ = _ := by ring
    exact_mod_cast le_of_mul_le_mul_left hmain hpos
  have hstep : 2 * b.choose k < b.choose (k+1) := by
    have hp : 0 < b.choose k := Nat.choose_pos hkb
    apply Nat.lt_of_mul_lt_mul_right (a := k+1)
    calc
      _ = b.choose k * (2 * (k+1)) := by ring
      _ < b.choose k * (b-k) := Nat.mul_lt_mul_of_pos_left hfar hp
      _ = _ := (Nat.choose_succ_right_eq b k).symm
  have hmono : b.choose (k+1) ≤ b.choose l := by
    have hgen : ∀ j : ℕ, k+1 ≤ j → j ≤ b/2 → b.choose (k+1) ≤ b.choose j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j _ ih =>
        intro hj
        exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
    exact hgen l (by omega) (by omega)
  by_contra! h
  have hle := Nat.choose_le_choose k h
  omega

theorem factor_intervals_disjoint {a b k l t : ℕ}
    (hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4 * l ^ 2 ≤ b) :
    Disjoint (Set.Icc (a + 1 - k) a) (Set.Icc (b + 1 - l) b) := by
  have hsep := separated_rows hu hv hkl hbig
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨hxa, _⟩ := hx
  obtain ⟨_, hyb⟩ := hy
  omega

end Singmaster

end Src092

section Src093

namespace Singmaster

private theorem index_eq_of_half_eq {c d i i' j j' : ℕ}
    (hd : 0 < d) (hcd : d < c)
    (he : (c : ℤ) * ((i' : ℤ) - i) = (d : ℤ) * ((j' : ℤ) - j))
    (hj : j / 2 = j' / 2) : j = j' := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hcdZ : (d : ℤ) < c := by exact_mod_cast hcd
  have hcZ : (0 : ℤ) ≤ c := by linarith
  have hlow : (-1 : ℤ) ≤ (j' : ℤ) - j := by omega
  have hhigh : (j' : ℤ) - j ≤ 1 := by omega
  have h1 := mul_le_mul_of_nonneg_left hlow hdZ.le
  have h2 := mul_le_mul_of_nonneg_left hhigh hdZ.le
  have hi : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hgt
    · have hsz : (1 : ℤ) ≤ (i' : ℤ) - i := by omega
      have hh := mul_le_mul_of_nonneg_left hsz hcZ
      linarith
    · exact heq
    · have hsz : (i' : ℤ) - i ≤ -1 := by omega
      have hh := mul_le_mul_of_nonneg_left hsz hcZ
      linarith
  subst i'
  have hzero : (d : ℤ) * ((j' : ℤ) - j) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hd0 | hdiff
  · omega
  · omega

theorem matched_card_le {a b k l t c d : ℕ}
    (hu : (a,k) ∈ half t) (hv : (b,l) ∈ half t)
    (hkl : k < l) (hbig : 4 * l ^ 2 ≤ b)
    (hc : 0 < c) (hd : 0 < d) (S : Finset ℕ)
    (hs : ∀ j ∈ S, j < l ∧ ∃ i < k, c * (a-i) = d * (b-j)) :
    S.card ≤ l / 2 + 1 := by
  classical
  have ha : 2 * k ≤ a := hu.2.1
  have hb : 2 * l ≤ b := hv.2.1
  let f (j : ℕ) : ℕ := if h : j ∈ S then Classical.choose (hs j h).2 else 0
  have hf {j : ℕ} (hj : j ∈ S) : f j < k ∧ c * (a-f j) = d * (b-j) := by
    simpa only [f, dite_eq_left hj] using Classical.choose_spec (hs j hj).2
  have hz {j : ℕ} (hj : j ∈ S) :
      (c : ℤ) * ((a : ℤ) - f j) = (d : ℤ) * ((b : ℤ) - j) := by
    have hfa : f j ≤ a := by have := (hf hj).1; omega
    have hjb : j ≤ b := by have := (hs j hj).1; omega
    rw [← Int.ofNat_sub hfa, ← Int.ofNat_sub hjb]
    exact_mod_cast (hf hj).2
  have hdiff {j j' : ℕ} (hj : j ∈ S) (hj' : j' ∈ S) :
      (c : ℤ) * ((f j' : ℤ) - f j) = (d : ℤ) * ((j' : ℤ) - j) := by
    linarith only [hz hj, hz hj']
  rcases lt_trichotomy c d with hlt | heq | hgt
  · have hcard : S.card ≤ (Finset.range (l/2+1)).card := by
      apply Finset.card_le_card_of_injOn (fun j => f j / 2)
      · intro j hj
        change j ∈ S at hj
        have := (hf hj).1
        change f j / 2 ∈ Finset.range (l/2+1)
        exact Finset.mem_range.mpr (by omega)
      · intro j hj j' hj' hh
        change j ∈ S at hj
        change j' ∈ S at hj'
        change f j / 2 = f j' / 2 at hh
        have he : (d : ℤ) * ((j' : ℤ) - j) = (c : ℤ) * ((f j' : ℤ) - f j) :=
          (hdiff hj hj').symm
        have hfi : f j = f j' := index_eq_of_half_eq hc hlt he hh
        have hh0 : c * (a-f j) = d * (b-j) := (hf hj).2
        have hh1 : c * (a-f j') = d * (b-j') := (hf hj').2
        rw [← hfi, hh0] at hh1
        have := Nat.mul_left_cancel hd hh1
        have := (hs j hj).1
        have := (hs j' hj').1
        omega
    simpa using hcard
  · subst d
    have hsep := separated_rows hu hv hkl hbig
    have hempty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have := (hf hj).1
      have he := Nat.mul_left_cancel hc (hf hj).2
      omega
    simp [hempty]
  · have hcard : S.card ≤ (Finset.range (l/2+1)).card := by
      apply Finset.card_le_card_of_injOn (fun j => j / 2)
      · intro j hj
        change j ∈ S at hj
        have := (hs j hj).1
        change j / 2 ∈ Finset.range (l/2+1)
        exact Finset.mem_range.mpr (by omega)
      · intro j hj j' hj' hh
        exact index_eq_of_half_eq hd hgt (hdiff hj hj') hh
    simpa using hcard

end Singmaster

end Src093

section Src094

open scoped BigOperators

namespace Singmaster

theorem mod_prime_pow_lt_column {a k p e : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hp : Nat.Prime p) (hd : p ^ e ∣ a.choose k) : a % p ^ e < k := by
  by_cases he : e = 0
  · rw [he, pow_zero, Nat.mod_one]
    exact hk
  let : Fact p.Prime := ⟨hp⟩
  let b := Nat.log p a + 1
  let s := (Finset.Ico 1 b).filter (fun i => p ^ i ≤ k % p ^ i + (a - k) % p ^ i)
  have hecard : e ≤ s.card := by
    have hv := (padicValNat_dvd_iff_le (Nat.choose_ne_zero hka)).mp hd
    rwa [padicValNat_choose hka (show Nat.log p a < b by omega)] at hv
  have hi : ∃ i ∈ s, e ≤ i := by
    by_contra! hn
    have hsub : s ⊆ Finset.Ico 1 e := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1, hn i hi⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hc
    omega
  obtain ⟨i, his, hei⟩ := hi
  have hcarry := (Finset.mem_filter.mp his).2
  have hq : 0 < p ^ i := pow_pos hp.pos _
  have ha : a % p ^ i < k := by
    have hsum : k + (a - k) = a := by omega
    have hlt := Nat.mod_lt (a - k) hq
    have hadd := Nat.add_mod_add_of_le_add_mod hcarry
    rw [hsum] at hadd
    have hkm := Nat.mod_le k (p ^ i)
    omega
  have hdvd : p ^ e ∣ p ^ i := pow_dvd_pow p hei
  calc
    a % p ^ e = (a % p ^ i) % p ^ e := (Nat.mod_mod_of_dvd a hdvd).symm
    _ ≤ a % p ^ i := Nat.mod_le _ _
    _ < k := ha

theorem exists_prime_pow_dvd_row_sub {a k p e t : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (hp : Nat.Prime p) (ht : a.choose k = t) (hd : p ^ e ∣ t) :
    ∃ j < k, p ^ e ∣ a - j := by
  subst t
  refine ⟨a % p ^ e, mod_prime_pow_lt_column hk hka hp hd, ?_⟩
  exact Nat.dvd_sub_mod _

theorem exact_prime_power_residue {a k t p : ℕ} (hk : 0 < k) (hka : k ≤ a)
    (ht : a.choose k = t) (hp : p ∈ t.primeFactors) :
    a % p ^ t.factorization p < k ∧ p ^ t.factorization p ∣ a - a % p ^ t.factorization p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have ht0 : t ≠ 0 := ht ▸ Nat.choose_ne_zero hka
  have hd := (hpr.pow_dvd_iff_le_factorization ht0).2 le_rfl
  exact ⟨mod_prime_pow_lt_column hk hka hpr (ht ▸ hd), Nat.dvd_sub_mod _⟩

theorem grouped_exact_prime_powers_dvd {a k t j : ℕ} {s : Finset ℕ}
    (hk : 0 < k) (hka : k ≤ a) (ht : a.choose k = t)
    (hs : s ⊆ t.primeFactors) (hj : ∀ p ∈ s, a % p ^ t.factorization p = j) :
    (∏ p ∈ s, p ^ t.factorization p) ∣ a - j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have h₁ := (exact_prime_power_residue hk hka ht (hs (Finset.mem_insert_self p s))).2
    rw [hj p (Finset.mem_insert_self p s)] at h₁
    have h₂ := ih (fun _ h => hs (Finset.mem_insert_of_mem h))
      (fun q h => hj q (Finset.mem_insert_of_mem h))
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ h₁ h₂
    have hcop : ∀ q ∈ s, (p ^ t.factorization p).Coprime (q ^ t.factorization q) := by
      intro q hq
      exact Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_self p s)))
        (Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_of_mem hq)))
        (fun he => hp (he ▸ hq))
    clear h₁ h₂ hs hj hp ih
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      rw [Finset.prod_insert hq]
      exact (hcop q (Finset.mem_insert_self q s)).mul_right
        (ih (fun r hr => hcop r (Finset.mem_insert_of_mem hr)))

end Singmaster

end Src094
