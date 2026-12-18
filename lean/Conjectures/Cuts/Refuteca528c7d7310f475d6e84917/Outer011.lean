import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer005
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer006
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer007
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer008
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer009
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer010
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part013Pull
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part014Determinant
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part041TranslateBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src104

open scoped BigOperators
namespace Singmaster
open MvPolynomial

private theorem ideal_pair_pow_succ {A : Type*} [CommRing A] (I J : Ideal A) (M : ℕ) :
    (I ⊔ J)^(M+1) = J^(M+1) ⊔ I*(I ⊔ J)^M := by
  induction M with
  | zero => simp [sup_comm]
  | succ M ih =>
    conv_lhs => rw [pow_succ', Ideal.sup_mul]
    have hB : J * (I ⊔ J)^(M+1) ≤ J^(M+2) ⊔ I*(I ⊔ J)^(M+1) := by
      conv_lhs => rw [ih, Ideal.mul_sup]
      apply sup_le
      · rw [← pow_succ']; exact le_sup_left
      · rw [← mul_assoc, mul_comm J I, mul_assoc]
        exact (Ideal.mul_mono_right (Ideal.mul_mono_left (show J ≤ I ⊔ J from le_sup_right))).trans
          (by rw [← pow_succ']; exact le_sup_right)
    apply le_antisymm (sup_le le_sup_right hB)
    apply sup_le
    · rw [pow_succ']
      exact (Ideal.mul_mono_right (pow_le_pow_left' (show J ≤ I ⊔ J from le_sup_right) _)).trans le_sup_right
    · exact le_sup_left

private theorem low_remainder_unique {K : Type*} [Field K]
    {F P A B R S : MvPolynomial (Fin 2) K} (hF : F ≠ 0)
    (hP : P = F*A+R) (hQ : P = F*B+S)
    (hR : R = 0 ∨ R.degreeOf 0 < F.degreeOf 0)
    (hS : S = 0 ∨ S.degreeOf 0 < F.degreeOf 0) : R = S := by
  by_contra hne
  have hdiff : F*(B-A) = R-S := by
    rw [mul_sub]
    rw [← add_sub_cancel_right (F*B) S, ← hQ, hP]
    abel
  have hnz : R-S ≠ 0 := sub_ne_zero.mpr hne
  have hBA : B-A ≠ 0 := by
    intro he
    apply hnz
    simpa [he] using hdiff.symm
  have hd := degreeOf_mul_eq (n := (0 : Fin 2)) hF hBA
  rw [hdiff] at hd
  rcases hR with rfl | hR <;> rcases hS with rfl | hS
  · exact hne rfl
  · simp only [zero_sub, degreeOf_neg] at hd
    omega
  · simp only [sub_zero] at hd
    omega
  · have hh := degreeOf_sub_le (0 : Fin 2) R S
    omega

theorem exists_box_power_representation_of_division {K : Type*} [Field K]
    {F G : MvPolynomial (Fin 2) K} (hF : F ≠ 0) (hG : G ≠ 0)
    (hG0 : G.degreeOf 0 = 0)
    (hdiv : ∀ P : MvPolynomial (Fin 2) K, ∃ Q R, P = F * Q + R ∧
      (R = 0 ∨ R.degreeOf 0 < F.degreeOf 0) ∧ R.degreeOf 1 ≤ P.degreeOf 1)
    {u v M : ℕ} {P : MvPolynomial (Fin 2) K}
    (hbox : P ∈ box K u v) (hP : P ∈ (Ideal.span ({F,G} : Set _))^M) :
    ∃ Z : ℕ → MvPolynomial (Fin 2) K, (∀ j ≤ M, Z j ∈ box K u v) ∧
      P = ∑ j ∈ Finset.range (M+1), F^j * G^(M-j) * Z j := by
  classical
  have hspan : Ideal.span ({F,G} : Set _) = Ideal.span {F} ⊔ Ideal.span {G} := by
    rw [← Ideal.span_union]
    simp
    exact Ideal.span_pair_comm
  rw [hspan] at hP
  induction M generalizing P with
  | zero =>
    exact ⟨fun _ => P, fun _ _ => hbox, by simp⟩
  | succ M ih =>
    rw [ideal_pair_pow_succ, Ideal.span_singleton_pow] at hP
    obtain ⟨B,hB,C,hC,hBC⟩ := Submodule.mem_sup.mp hP
    obtain ⟨A,rfl⟩ := Ideal.mem_span_singleton.mp hB
    obtain ⟨T,hT,rfl⟩ := Ideal.mem_span_singleton_mul.mp hC
    obtain ⟨Q,R,hAR,hR,_⟩ := hdiv A
    let T' := T+G^(M+1)*Q
    have hTw : T' ∈ (Ideal.span ({F} : Set _) ⊔ Ideal.span {G})^M := by
      refine Ideal.add_mem _ hT ?_
      apply Ideal.mul_mem_right Q
      exact (Ideal.pow_le_pow_right (Nat.le_succ M)) (Ideal.pow_mem_pow
        (show G ∈ Ideal.span ({F} : Set _) ⊔ Ideal.span {G} from
          (show Ideal.span ({G} : Set _) ≤ Ideal.span {F} ⊔ Ideal.span {G} from le_sup_right)
            (Ideal.subset_span (by simp))) (M+1))
    let L := G^(M+1)*R
    have hsum : P = F*T'+L := by
      rw [← hBC,hAR]
      dsimp [T',L]
      ring
    have hLlow : L = 0 ∨ L.degreeOf 0 < F.degreeOf 0 := by
      rcases hR with rfl | hR
      · simp [L]
      · by_cases hr : R = 0
        · simp [L,hr]
        · right
          dsimp [L]
          rwa [degreeOf_mul_eq (pow_ne_zero _ hG) hr, degreeOf_pow_eq _ _ _ hG, hG0, mul_zero, zero_add]
    obtain ⟨U,V,hUV,hV,hV1⟩ := hdiv P
    have hLV : L = V := low_remainder_unique hF hsum hUV hLlow hV
    have hLbox : L ∈ box K u v := by
      have hPb := mem_box_iff.mp hbox
      apply mem_box_iff.mpr
      refine ⟨?_, (hLV ▸ hV1).trans hPb.2⟩
      by_cases hT0 : T' = 0
      · rw [hsum, hT0, mul_zero, zero_add] at hPb
        exact hPb.1
      rcases hLlow with hL0 | hL0
      · simp [hL0]
      · have hh : L.degreeOf 0 < (F*T').degreeOf 0 := by
          rw [degreeOf_mul_eq hF hT0]
          omega
        have hp' := hPb.1
        rw [hsum, degreeOf_add_eq_of_degreeOf_lt hh] at hp'
        exact hh.le.trans hp'
    have hRbox : R ∈ box K u v := by
      by_cases hR0 : R = 0
      · simp [hR0]
      exact box_of_dvd (mul_ne_zero (pow_ne_zero _ hG) hR0)
        (by exact ⟨_, mul_comm _ _⟩) hLbox
    have hprod : F*T' ∈ box K u v := by
      have hh := (box K u v).sub_mem hbox hLbox
      rwa [hsum, add_sub_cancel_right] at hh
    have hTbox : T' ∈ box K u v := by
      by_cases hT0 : T' = 0
      · simp [hT0]
      exact box_of_dvd (mul_ne_zero hF hT0) (by exact ⟨_, mul_comm _ _⟩) hprod
    obtain ⟨Z,hZ,hTe⟩ := ih hTbox hTw
    let Z' (j : ℕ) := match j with | 0 => R | j+1 => Z j
    refine ⟨Z', ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hRbox
      | succ j => exact hZ j (by omega)
    · rw [Finset.sum_range_succ', hsum, hTe, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        change F * (F ^ j * G ^ (M-j) * Z j) =
          F ^ (j+1) * G ^ (M+1-(j+1)) * Z j
        rw [show M+1-(j+1) = M-j by omega, pow_succ]
        ring
      · simp [Z',L]

theorem exists_grid_box_power_representation {K : Type*} [Field K]
    {m n u v M : ℕ} {P : MvPolynomial (Fin 2) K}
    (hbox : P ∈ box K u v)
    (hP : P ∈ (Ideal.span ({gridFactor K 0 m, gridFactor K 1 n} : Set _))^M) :
    ∃ Z : ℕ → MvPolynomial (Fin 2) K, (∀ j ≤ M, Z j ∈ box K u v) ∧
      P = ∑ j ∈ Finset.range (M+1), (gridFactor K 0 m)^j *
        (gridFactor K 1 n)^(M-j) * Z j := by
  refine exists_box_power_representation_of_division
    (gridFactor_ne_zero K 0 m) (gridFactor_ne_zero K 1 n)
    (gridFactor_degree_other K 1 0 n (by decide)) ?_ hbox hP
  intro Q
  exact axis_division 0 1 (by decide) (gridFactor K 0 m) Q
    (gridFactor_ne_zero K 0 m) (gridFactor_degree_other K 0 1 m (by decide))

end Singmaster

end Src104

section Src105

namespace Singmaster
open MvPolynomial

theorem exists_grid_box_ideal_lift {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (m n A L M : ℕ) (B : ι → MvPolynomial (Fin 2) K)
    (V : MvPolynomial (Fin 2) K)
    (hB : ∀ i, B i ∈ box K (A*m) (A*n)) (hv : V ∈ box K (L*m) (L*n))
    (hV : V ∈ Ideal.span (Set.range B) ⊔
      (Ideal.span ({gridFactor K 0 m, gridFactor K 1 n} : Set _))^M) :
    ∃ (U : ι → MvPolynomial (Fin 2) K) (Z : ℕ → MvPolynomial (Fin 2) K),
      (∀ i, U i ∈ box K (M*m) (M*n)) ∧
      (∀ j ≤ M, Z j ∈ box K ((L+A+M)*m) ((L+A+M)*n)) ∧
      V = (∑ i, U i * B i) +
        ∑ j ∈ Finset.range (M+1), (gridFactor K 0 m)^j * (gridFactor K 1 n)^(M-j) * Z j := by
  classical
  let F := gridFactor K 0 m
  let G := gridFactor K 1 n
  let I := Ideal.span ({F,G} : Set (MvPolynomial (Fin 2) K))
  change V ∈ Ideal.span (Set.range B) ⊔ I^M at hV
  obtain ⟨V₀,hV₀,W,hW,hVW⟩ := Submodule.mem_sup.mp hV
  obtain ⟨T,hT'⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin 2) K)).mp hV₀
  have hT : (∑ i, T i * B i) = V₀ := hT'
  have hf : F ≠ 0 := gridFactor_ne_zero K 0 m
  have hg : G ≠ 0 := gridFactor_ne_zero K 1 n
  have hfdeg : (F^M).degreeOf 0 = M*m := by
    rw [degreeOf_pow_eq _ _ _ hf, gridFactor_degree_self]
  have hgdeg : (G^M).degreeOf 1 = M*n := by
    rw [degreeOf_pow_eq _ _ _ hg, gridFactor_degree_self]
  have hf0 : (F^M).degreeOf 1 = 0 := by
    rw [degreeOf_pow_eq _ _ _ hf, gridFactor_degree_other K 0 1 m (by decide), mul_zero]
  have hg0 : (G^M).degreeOf 0 = 0 := by
    rw [degreeOf_pow_eq _ _ _ hg, gridFactor_degree_other K 1 0 n (by decide), mul_zero]
  have hdiv₁ (i : ι) : ∃ Q R, T i = F^M * Q + R ∧
      (R = 0 ∨ R.degreeOf 0 < M*m) ∧ R.degreeOf 1 ≤ (T i).degreeOf 1 := by
    simpa only [hfdeg] using axis_division 0 1 (by decide) (F^M) (T i)
      (pow_ne_zero _ hf) hf0
  choose Q₁ R₁ h₁ hR₁ _ using hdiv₁
  have hdiv₂ (i : ι) : ∃ Q U, R₁ i = G^M * Q + U ∧
      (U = 0 ∨ U.degreeOf 1 < M*n) ∧ U.degreeOf 0 ≤ (R₁ i).degreeOf 0 := by
    simpa only [hgdeg] using axis_division 1 0 (by decide) (G^M) (R₁ i)
      (pow_ne_zero _ hg) hg0
  choose Q₂ U h₂ hU₂ hU₀ using hdiv₂
  have hU (i : ι) : U i ∈ box K (M*m) (M*n) := by
    apply mem_box_iff.mpr
    constructor
    · refine (hU₀ i).trans ?_
      rcases hR₁ i with h | h
      · simp [h]
      · exact h.le
    · rcases hU₂ i with h | h
      · simp [h]
      · exact h.le
  have hFmem : F^M ∈ I^M := Ideal.pow_mem_pow (Ideal.subset_span (by simp)) M
  have hGmem : G^M ∈ I^M := Ideal.pow_mem_pow (Ideal.subset_span (by simp)) M
  have hdiff (i : ι) : T i - U i ∈ I^M := by
    rw [h₁ i,h₂ i]
    have he : F^M * Q₁ i + (G^M * Q₂ i + U i) - U i = Q₁ i * F^M + Q₂ i * G^M := by ring
    rw [he]
    exact (I^M).add_mem ((I^M).mul_mem_left _ hFmem) ((I^M).mul_mem_left _ hGmem)
  let H := V - ∑ i, U i * B i
  have hHI : H ∈ I^M := by
    change V - ∑ i, U i * B i ∈ I^M
    rw [← hVW, ← hT]
    have he : (∑ i, T i * B i) + W - ∑ i, U i * B i =
        (∑ i, (T i - U i) * B i) + W := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      abel
    rw [he]
    exact (I^M).add_mem ((I^M).sum_mem (fun i _ =>
      by simpa only [mul_comm] using (I^M).mul_mem_left (B i) (hdiff i))) hW
  have hsum : (∑ i, U i * B i) ∈ box K ((L+A+M)*m) ((L+A+M)*n) := by
    apply Submodule.sum_mem
    intro i _
    refine box_mono ?_ ?_ (box_mul (hU i) (hB i)) <;> nlinarith
  have hHV : H ∈ box K ((L+A+M)*m) ((L+A+M)*n) :=
    (box K _ _).sub_mem (box_mono (by nlinarith) (by nlinarith) hv) hsum
  obtain ⟨Z,hZ,he⟩ := exists_grid_box_power_representation hHV hHI
  refine ⟨U,Z,hU,hZ,?_⟩
  rw [← he]
  dsimp [H]
  abel

end Singmaster

end Src105

section Src106

open Module MvPolynomial
namespace Singmaster
variable {K : Type*} [Field K]

theorem shift₂_box {u v : ℕ} (x y : K) {B : MvPolynomial (Fin 2) K}
    (h : B ∈ box K u v) : shift₂ x y B ∈ box K u v := by
  rw [mem_box_iff,shift₂_degreeOf,shift₂_degreeOf]
  exact mem_box_iff.mp h

theorem local_common_divisibility {m n A : ℕ} {D B : MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (hD : ∀ i : Fin m × Fin n, D ∣ shift₂ (i.1.val:K) (i.2.val:K) B)
    (r : Fin m × Fin n) (R : MvPolynomial (Fin 2) K) (hirr : Irreducible R)
    (hz : R ∈ pointIdeal (r.1.val:K) (r.2.val:K))
    (e : ℕ) (he : 0 < e) (hdvd : R^e ∣ D) : R^e ∣ allLines K m n A := by
  obtain ⟨he',b,d,hbd,hassoc⟩ := common_power_line p ha hm hmn hp he hB hbox hirr
    (fun i => hdvd.trans (hD i)) _ _ hz
  let t : ℤ := b*(r.1.val:ℤ)+d*(r.2.val:ℤ)
  have ht : t ∈ normalValues m n b d :=
    Finset.mem_image.mpr ⟨(r.1.val,r.2.val),Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr r.1.isLt,Finset.mem_range.mpr r.2.isLt⟩,rfl⟩
  apply hassoc.pow_pow.dvd_iff_dvd_left.mpr
  simpa only [t,Int.cast_add,Int.cast_mul,Int.cast_natCast] using
    (admissible_power_dvd K hbd ht he')

theorem multiplier_local {m n A M : ℕ} {D B : MvPolynomial (Fin 2) K}
    {G : Fin m × Fin n → MvPolynomial (Fin 2) K}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (hG : ∀ i, shift₂ (i.1.val:K) (i.2.val:K) (shift₂ (m:K) (n:K) B) = D * G i)
    (z r : Fin m × Fin n)
    (hJ : (pointIdeal (z.1.val:K) (z.2.val:K))^truncOrder A ≤
      Ideal.span (Set.range G) ⊔ (pointIdeal (z.1.val:K) (z.2.val:K))^M) :
    multiplier K m n A ∈ Ideal.span (Set.range (gridShifts m n B)) ⊔
      (pointIdeal (r.1.val:K) (r.2.val:K))^M := by
  let Q := shift₂ ((z.1.val:K) - r.1.val) ((z.2.val:K) - r.2.val)
  let T := shift₂ (m:K) (n:K) B
  have hT : T ≠ 0 := (map_ne_zero_iff _ (shift₂ (m:K) (n:K)).injective).mpr hB
  have hQT : Q T ≠ 0 := (map_ne_zero_iff _ Q.injective).mpr hT
  have hQD (i : Fin m × Fin n) : Q D ∣ shift₂ (i.1.val:K) (i.2.val:K) (Q T) := by
    have h := congrArg Q (hG i)
    rw [map_mul] at h
    have he : Q (shift₂ (i.1.val:K) (i.2.val:K) T) =
        shift₂ (i.1.val:K) (i.2.val:K) (Q T) := by
      simp only [Q,T,shift₂_add,add_assoc,add_left_comm,add_comm]
    exact ⟨Q (G i),he.symm.trans h⟩
  have hD : Q D ≠ 0 := fun h =>
    (map_ne_zero_iff _ (shift₂ (r.1.val:K) (r.2.val:K)).injective).mpr hQT
      (zero_dvd_iff.mp (h ▸ hQD r))
  obtain ⟨J,hJ',hspan⟩ := exists_shifted_residual_ideal hG z r hJ
  have hlocal := local_common_divisibility p ha hm hmn hp hQT
    (shift₂_box _ _ (shift₂_box _ _ hbox)) hQD r
  have hW := Ideal.pow_mem_pow (gridFactor_mem_pointIdeal r.1 (r.2.val:K)) (truncOrder A)
  have hmem := mul_mem_span_mul_sup_pow_of_local_divisibility _ J
    (pointIdeal_isMaximal _ _) hD hlocal hW hJ'
  exact (sup_le_sup_right hspan _) hmem

set_option maxHeartbeats 500000 in
theorem multiplier_membership [Infinite K] {m n A : ℕ}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (B : MvPolynomial (Fin 2) K) (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (M : ℕ) :
    multiplier K m n A ∈ Ideal.span (Set.range (gridShifts m n B)) ⊔
      (Ideal.span ({gridFactor K 0 m,gridFactor K 1 n} : Set _))^M := by
  have hnp : n ≤ p := by
    have h₁ := Nat.le_mul_of_pos_right n (show 0 < n by omega)
    rw [Nat.pow_two] at hp
    omega
  have hmp := hmn.trans hnp
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0,by omega⟩,⟨0,by omega⟩)⟩
  let F : Fin m × Fin n → MvPolynomial (Fin 2) K :=
    fun i => shift₂ (i.1.val:K) (i.2.val:K) (shift₂ (m:K) (n:K) B)
  have hF (i : Fin m × Fin n) : F i ≠ 0 := by
    simp [F,hB]
  have hb (i : Fin m × Fin n) : F i ∈ box K (A*m) (A*n) :=
    shift₂_box _ _ (shift₂_box _ _ hbox)
  obtain ⟨D,G,hG,hfin,hdeg⟩ := factor_and_bound _ _ F hF hb
  let I := Ideal.span (Set.range G)
  let V : Fin m × Fin n → Ideal (MvPolynomial (Fin 2) K) :=
    fun r => pointIdeal (r.1.val:K) (r.2.val:K)
  have : Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) := hfin
  have hcol : finrank K (MvPolynomial (Fin 2) K ⧸ I) ≤
      truncOrder A * Fintype.card (Fin m × Fin n) := by
    apply hdeg.trans
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,truncOrder]
    calc
      _ = 2*A^2*(m*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hpair : Pairwise fun i j => V i ⊔ V j = ⊤ :=
    grid_pointIdeals_pairwise p m n hmp hnp
  obtain ⟨z,hz⟩ := exists_truncation_bound K I V hpair (truncOrder A) hcol
  rw [←grid_pointIdeal_iInf p m n hmp hnp]
  apply crt_truncated_membership V hpair
  intro r
  exact multiplier_local p ha hm hmn hp hB hbox hG z r (hz M)

theorem universal_certificate [Infinite K] {m n A : ℕ}
    (p : ℕ) [Fact (Nat.Prime p)] [CharP K p]
    (ha : 0 < A) (hm : 2*A < m) (hmn : m ≤ n) (hp : 10*n^2 < p)
    (B : MvPolynomial (Fin 2) K) (hB : B ≠ 0) (hbox : B ∈ box K (A*m) (A*n))
    (M : ℕ) :
    ∃ (U : Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K)
      (Z : ℕ → MvPolynomial (Fin 2) K),
      (∀ i, U i ∈ box K (M*m) (M*n)) ∧
      (∀ j ≤ M, Z j ∈ box K ((cost A+A+M)*m) ((cost A+A+M)*n)) ∧
      multiplier K m n A = (∑ i, U i * gridShifts m n B i) +
        ∑ j ∈ Finset.range (M+1), (gridFactor K 0 m)^j * (gridFactor K 1 n)^(M-j) * Z j := by
  exact exists_grid_box_ideal_lift m n A (cost A) M (gridShifts m n B) (multiplier K m n A)
    (fun _ => shift₂_box _ _ hbox) (multiplier_mem K m n A)
    (multiplier_membership p ha hm hmn hp B hB hbox M)

end Singmaster

end Src106

section Src107

namespace Singmaster
open MvPolynomial

private theorem eval_multiplier_nonzero_aux {R : Type*} [CommRing R] [IsDomain R]
    {w t a b k l A m n D u v : ℕ}
    (h : Conflict w t (a,k) (b,l)) (hA : 0 < A)
    (hmn : m ≤ n) (hn : n ≤ D*l) (hu : u ≤ D*l) (hv : v ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w)
    (hcast : ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ A*(a+b+4*(D*l)) → (z:R) ≠ 0) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (a:R)+u else (b:R)+v)
      (multiplier R m n A) ≠ 0 := by
  let E := MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (a:R)+u else (b:R)+v)
  have hEC (r : R) : E (C r) = r := by simp [E]
  have hE0 : E (X 0) = (a:R)+u := by simp [E]
  have hE1 : E (X 1) = (b:R)+v := by simp [E]
  have hlin (c d : ℤ) (i j : ℕ) (hcd : c ≠ 0 ∨ d ≠ 0)
      (hc : c.natAbs ≤ A) (hd : d.natAbs ≤ A) (hi : i ≤ D*l) (hj : j ≤ D*l) :
      (c:R)*((a:R)+u)+(d:R)*((b:R)+v) -
        ((c:R)*(i:R)+(d:R)*(j:R)) ≠ 0 := by
    let z : ℤ := c*((a:ℤ)+u)+d*((b:ℤ)+v) - (c*(i:ℤ)+d*(j:ℤ))
    have hz : z ≠ 0 := sub_ne_zero.mpr (bounded_direction_nonzero h hcd hc hd hu hv hi hj hw)
    have hbound : z.natAbs ≤ A*(a+b+4*(D*l)) := by
      have hrew : z = c*((a:ℤ)+u-i)+d*((b:ℤ)+v-j) := by dsimp [z]; ring
      rw [hrew]
      have h1 : ((a:ℤ)+u-i).natAbs ≤ a+u+i := by omega
      have h2 : ((b:ℤ)+v-j).natAbs ≤ b+v+j := by omega
      refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul]
      have hh1 := Nat.mul_le_mul hc h1
      have hh2 := Nat.mul_le_mul hd h2
      exact (Nat.add_le_add hh1 hh2).trans (by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega))
    simpa only [z,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast] using hcast z hz hbound
  change E (multiplier R m n A) ≠ 0
  simp only [multiplier, allLines, lineBlock, map_mul, map_pow, map_prod, map_sub,
    map_add, hEC, hE0, hE1]
  apply mul_ne_zero
  · apply pow_ne_zero
    apply Finset.prod_ne_zero_iff.mpr
    intro r hr
    have hr' : r ≤ D*l := ((Finset.mem_range.mp hr).le.trans hmn).trans hn
    simpa using hlin 1 0 r 0 (Or.inl (by decide)) (by omega)
      (by simp) hr' (by omega)
  · apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    obtain ⟨c,d⟩ := z
    have had := mem_normals.mp hz
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    apply pow_ne_zero
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast]
    exact hlin c d i j had.2.2.1 had.1 had.2.1
      (((Finset.mem_range.mp hi).le.trans hmn).trans hn)
      ((Finset.mem_range.mp hj).le.trans hn)

theorem multiplier_not_mem_pointIdeal {K : Type*} [Field K] {p : ℕ} [CharP K p]
    {w t a b k l A m n D u v : ℕ}
    (h : Conflict w t (a,k) (b,l)) (hA : 0 < A)
    (hmn : m ≤ n) (hn : n ≤ D*l) (hu : u ≤ D*l) (hv : v ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w)
    (hp : A*(a+b+4*(D*l)) < p) :
    multiplier K m n A ∉ pointIdeal ((a:K)+u) ((b:K)+v) := by
  rw [mem_pointIdeal]
  apply eval_multiplier_nonzero_aux h hA hmn hn hu hv hw
  intro z hz hbound he
  have hdiv := (CharP.intCast_eq_zero_iff K p z).mp he
  exact hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
    (by simpa using hbound.trans_lt hp))

theorem multiplier_eval_int_ne_zero
    {w t a b k l A m n D u v : ℕ}
    (h : Conflict w t (a,k) (b,l)) (hA : 0 < A)
    (hmn : m ≤ n) (hn : n ≤ D*l) (hu : u ≤ D*l) (hv : v ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w) :
    MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (a:ℤ)+u else (b:ℤ)+v)
      (multiplier ℤ m n A) ≠ 0 := by
  exact eval_multiplier_nonzero_aux h hA hmn hn hu hv hw (fun _ hz _ => hz)

end Singmaster

end Src107

section Src108

namespace Singmaster
open MvPolynomial
open scoped BigOperators

def trueY (a k U u : ℕ) : ℕ :=
  k.factorial * (a+u).descFactorial u * (a-k).descFactorial (U-u)

theorem trueGrid_factorization {a k U t u : ℕ} (hu : u ≤ U)
    (ht : a.choose k = t) :
    (a+u).descFactorial (k+U) = t * trueY a k U u := by
  have h1 := Nat.descFactorial_mul_descFactorial
    (n := a+u) (k := u) (m := k+U) (by omega)
  have h2 := Nat.descFactorial_mul_descFactorial
    (n := a) (k := k) (m := k+U-u) (by omega)
  rw [show a+u-u = a by omega] at h1
  rw [show k+U-u-k = U-u by omega, Nat.descFactorial_eq_factorial_mul_choose a k, ht] at h2
  rw [← h1, ← h2, trueY]
  ring

theorem trueY_pos {a k U u : ℕ} (ha : k+U ≤ a) :
    0 < trueY a k U u := by
  unfold trueY
  exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _)
    (Nat.descFactorial_pos.mpr (by omega))) (Nat.descFactorial_pos.mpr (by omega))

theorem trueY_le {a k U u : ℕ} (hu : u ≤ U) :
    trueY a k U u ≤ k^k*(a+U)^U := by
  have h1 : (a+u).descFactorial u ≤ (a+U)^u :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have h2 : (a-k).descFactorial (U-u) ≤ (a+U)^(U-u) :=
    (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  unfold trueY
  calc
    _ ≤ k^k * (a+U)^u * (a+U)^(U-u) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.factorial_le_pow _) h1) h2
    _ = k^k * (a+U)^U := by
      rw [mul_assoc, ← pow_add, show u+(U-u) = U by omega]

theorem trueY_succ_mul {a k U u : ℕ} (hu : u < U) :
    trueY a k U (u+1) * ((a-k) - (U-(u+1))) =
      trueY a k U u * (a+u+1) := by
  have he : U-u = (U-(u+1))+1 := by omega
  unfold trueY
  rw [show a+(u+1) = a+u+1 by omega, Nat.succ_descFactorial_succ, he,
    Nat.descFactorial_succ]
  ring

theorem eval_gridFactor_nat {K : Type*} [Field K] (i : Fin 2) (m a : ℕ)
    (h : m ≤ a) (x : Fin 2 → K) (hx : x i = (a:K)) :
    MvPolynomial.eval x (gridFactor K i m) = (a.descFactorial m : K) := by
  rw [gridFactor, map_prod, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j hj
  have hja : j ≤ a := (Finset.mem_range.mp hj).le.trans h
  rw [map_sub, eval_X, eval_C, hx, Nat.cast_sub hja]

theorem eval_gridFactor_true {K : Type*} [Field K] (i : Fin 2)
    {a k U t u : ℕ} (ha : k+U ≤ a) (hu : u < U) (ht : a.choose k = t)
    (x : Fin 2 → K) (hx : x i = ((a+u : ℕ):K)) :
    MvPolynomial.eval x (gridFactor K i (k+U)) = (t:K) * (trueY a k U u : K) := by
  rw [eval_gridFactor_nat i (k+U) (a+u) (by omega) x hx, trueGrid_factorization hu.le ht, Nat.cast_mul]

end Singmaster

end Src108

section Src109

open MvPolynomial
namespace Singmaster

def WeightedMargin (m n M : ℕ) (V : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ s ∈ V.support, 4*(s 0*n + s 1*m) + 3*(m*n) ≤ 4*M*(m*n)

theorem multiplier_margin {m n A M : ℕ} (hM : 2*cost A < M) :
    WeightedMargin m n M (multiplier ℤ m n A) := by
  intro s hs
  obtain ⟨h₀,h₁⟩ := multiplier_integral_degree m n A
  have h₀' := degreeOf_le_iff.mp h₀ _ hs
  have h₁' := degreeOf_le_iff.mp h₁ _ hs
  calc
    _ ≤ 4*((cost A*m)*n+(cost A*n)*m)+3*(m*n) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ h₀') (Nat.mul_le_mul_right _ h₁'))) _
    _ = (8*cost A+3)*(m*n) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def Certificate {K : Type*} [Field K] (m n A M : ℕ)
    (V B : MvPolynomial (Fin 2) K) : Prop :=
  ∃ (U : Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K)
    (Z : ℕ → MvPolynomial (Fin 2) K),
    (∀ i, U i ∈ box K (M*m) (M*n)) ∧
    (∀ j ≤ M, Z j ∈ box K ((cost A+A+M)*m) ((cost A+A+M)*n)) ∧
    V = (∑ i, U i * gridShifts m n B i) +
      ∑ j ∈ Finset.range (M+1), (gridFactor K 0 m)^j * (gridFactor K 1 n)^(M-j) * Z j

theorem universal_grid
    {w t a b k l A m n D : ℕ}
    (h : Conflict w t (a,k) (b,l)) (ha : 0 < A)
    (hm : 2*A < m) (hmn : m ≤ n) (hn : n ≤ D*l)
    (hw : 3*(2+2*((A+A)*(2*D)+A+A)) < w) :
    ∃ V : MvPolynomial (Fin 2) ℤ,
      (V.degreeOf 0 ≤ cost A*m ∧ V.degreeOf 1 ≤ cost A*n) ∧
      (∀ M : ℕ, 2*cost A < M → WeightedMargin m n M V) ∧
      (∀ u v : ℕ, u ≤ D*l → v ≤ D*l →
        eval (fun i : Fin 2 => if i=0 then (a:ℤ)+u else (b:ℤ)+v) V ≠ 0) ∧
      ∀ (p : ℕ) [Fact (Nat.Prime p)] (K : Type*) [Field K] [Infinite K] [CharP K p],
      10*n^2 < p → A*(a+b+4*(D*l)) < p →
      (∀ u v : ℕ, u ≤ D*l → v ≤ D*l →
        MvPolynomial.map (Int.castRingHom K) V ∉ pointIdeal ((a:K)+u) ((b:K)+v)) ∧
      ∀ B : MvPolynomial (Fin 2) K, B ≠ 0 → B ∈ box K (A*m) (A*n) →
        ∀ M : ℕ, Certificate m n A M (MvPolynomial.map (Int.castRingHom K) V) B := by
  refine ⟨multiplier ℤ m n A,multiplier_integral_degree m n A,
    fun _ hM => multiplier_margin hM,
    fun _ _ hu hv => multiplier_eval_int_ne_zero h ha hmn hn hu hv hw,?_⟩
  intro p _ K _ _ _ hp hp'
  rw [map_multiplier]
  exact ⟨fun _ _ hu hv => multiplier_not_mem_pointIdeal h ha hmn hn hu hv hw hp',
    fun B hB hbox M => universal_certificate p ha hm hmn hp B hB hbox M⟩

end Singmaster

end Src109

section Src110

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)

def wLift (K : Type*) [Field K] (s : ℕ) [NeZero s] (P : ℕ) :
    MvPolynomial (Fin 2) K →ₐ[K] WP (Fin 2) s K :=
  aeval (fun j => X (j,(0:Fin s))^P)

variable {K : Type*} [Field K] {p s : ℕ} [NeZero s]

private theorem weight_finTwo (w : Fin 2 → ℝ) (a : Fin 2 →₀ ℕ) :
    weight w a = (a 0:ℝ)*w 0 + (a 1:ℝ)*w 1 := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two]
  simp only [nsmul_eq_mul]

theorem deg_wLift (P : ℕ) (w : Fin 2 × Fin s → ℝ) (d : ℝ)
    {f : MvPolynomial (Fin 2) K}
    (hf : Deg (fun i => (P:ℝ)*w (i,0)) d f) :
    Deg w d (wLift K s P f) :=
  hf.aeval (fun _i => (Deg.X le_rfl).pow P)

theorem wLift_box {m n A P : ℕ} {f : MvPolynomial (Fin 2) K}
    (hf : f ∈ box K (A*m) (A*n)) :
    WBox p ![m,n] ((A:ℝ)*P) (wLift K s P f) := by
  obtain ⟨hf0,hf1⟩ := mem_box_iff.mp hf
  constructor
  · apply deg_wLift
    intro a ha
    change weight (fun i : Fin 2 => (P:ℝ)*energy p (i,(0:Fin s))) a ≤ (A:ℝ)*P
    rw [weight_finTwo]
    simp only [energy, Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    positivity
  · intro j
    apply deg_wLift
    intro a ha
    change weight (fun i : Fin 2 => (P:ℝ)*wAxis p j (i,(0:Fin s))) a ≤
      ((A:ℝ)*P)*(![m,n] j : ℕ)
    have h0 : (a 0:ℝ) ≤ (A:ℝ)*m := by exact_mod_cast degreeOf_le_iff.mp hf0 a ha
    have h1 : (a 1:ℝ) ≤ (A:ℝ)*n := by exact_mod_cast degreeOf_le_iff.mp hf1 a ha
    rw [weight_finTwo]
    fin_cases j
    · simp [wAxis,scaledWt,wt]
      nlinarith only [mul_le_mul_of_nonneg_right h0 (Nat.cast_nonneg (α := ℝ) P)]
    · simp [wAxis,scaledWt,wt]
      nlinarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) P)]

theorem wLift_weightedMargin {m n M P : ℕ} {V : MvPolynomial (Fin 2) ℤ}
    (hV : WeightedMargin m n M V) (hm : 0 < m) (hn : 0 < n)
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i)
    {c : ℝ} (hc0 : v 0*m ≤ c) (hc1 : v 1*n ≤ c) :
    Deg (scaledWt p v) (c*(M-3/4:ℝ)*P) (wLift K s P (MvPolynomial.map (Int.castRingHom K) V)) := by
  apply deg_wLift
  intro a ha
  have haV : a ∈ V.support := support_map_subset _ _ ha
  have hVm : (4:ℝ)*((a 0:ℝ)*n+(a 1:ℝ)*m)+3*((m:ℝ)*n) ≤ 4*M*((m:ℝ)*n) := by
    exact_mod_cast hV a haV
  have hmp : (0:ℝ) < m := by exact_mod_cast hm
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 ≤ c := (mul_nonneg (hv 0) hmp.le).trans hc0
  have hmargin : (a 0:ℝ)*n+(a 1:ℝ)*m ≤ (M-3/4:ℝ)*((m:ℝ)*n) := by nlinarith only [hVm]
  have hb : (a 0:ℝ)*v 0 + (a 1:ℝ)*v 1 ≤ c*(M-3/4:ℝ) := by
    apply le_of_mul_le_mul_right _ (mul_pos hmp hnp)
    calc
      _ = ((a 0:ℝ)*n)*(v 0*m) + ((a 1:ℝ)*m)*(v 1*n) := by ring
      _ ≤ ((a 0:ℝ)*n)*c + ((a 1:ℝ)*m)*c := add_le_add (mul_le_mul_of_nonneg_left hc0 (by positivity))
          (mul_le_mul_of_nonneg_left hc1 (by positivity))
      _ = c*((a 0:ℝ)*n+(a 1:ℝ)*m) := by ring
      _ ≤ c*((M-3/4:ℝ)*((m:ℝ)*n)) := mul_le_mul_of_nonneg_left hmargin hc
      _ = _ := by ring
  change weight (fun i : Fin 2 => (P:ℝ) * scaledWt p v (i,(0:Fin s))) a ≤ c*(M-3/4:ℝ)*P
  rw [weight_finTwo]
  have he (i : Fin 2) : scaledWt p v (i,(0:Fin s)) = v i := by simp [scaledWt,wt]
  simp only [he]
  nlinarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) P)]

theorem wLift_gridFactor [Fact p.Prime] [CharP K p] (i : Fin 2) (m : ℕ) :
    wLift K s (p^(s-1)) (gridFactor K i m) = wAxisChunk K s i m (p^(s-1)) := by
  have hcast (a : ℕ) : (C (a:K) : WP (Fin 2) s K)^(p^(s-1)) = C (a:K) := by
    rw [← map_pow, ← iterateFrobenius_def, map_natCast]
  rw [gridFactor,wAxisChunk,← Finset.prod_pow,map_prod,
    Fin.prod_univ_eq_prod_range (fun j : ℕ => (X (i,(0:Fin s)) - C (j:K))^(p^(s-1)))]
  apply Finset.prod_congr rfl
  intro j _
  simp only [wLift,map_sub,aeval_X,aeval_C,algebraMap_eq,sub_pow_char_pow,hcast]

end Singmaster
end

end Src110

section Src111

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ : Type} [DecidableEq σ] {K : Type*} [Field K] {p s : ℕ}
variable [Fact p.Prime] [CharP K p] [NeZero s]

def wGridResidual (m n T : ℕ) (Z : ℕ → MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
   ∑ j ∈ Finset.range (T+1), (gridFactor K 0 m)^j * (gridFactor K 1 n)^(T-j) * Z j

theorem wGridResidual_jetFactor (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ)
    (m n A T : ℕ) (hx : Function.Injective x)
    (hm : m ≤ M (x 0)) (hn : n ≤ M (x 1))
    (hy0 : 1 ≤ M (y 0)) (hy1 : 1 ≤ M (y 1))
    (Z : ℕ → MvPolynomial (Fin 2) K)
    (hZ : ∀ j ≤ T, Z j ∈ box K ((cost A+A+T)*m) ((cost A+A+T)*n)) :
    JetFactor (wCenters p s K x g y ![m,n]) M g (T*(p^(s-1))) ((((p:ℝ)^(s-1)))/2)
      ((cost A+A+2*T:ℝ)*(((p:ℝ)^(s-1))))
      (waeval (p := p) (fun j => wx (x j)) (wLift K s (p^(s-1)) (wGridResidual m n T Z))) := by
  let H : MvPolynomial (Fin 2) K →ₐ[K] WP σ s K :=
    (waeval (p := p) (fun j => wx (x j))).comp (wLift K s (p^(s-1)))
  change JetFactor (wCenters p s K x g y ![m,n]) M g (T*(p^(s-1))) ((((p:ℝ)^(s-1)))/2)
    ((cost A+A+2*T:ℝ)*(((p:ℝ)^(s-1)))) (H (wGridResidual m n T Z))
  have h0 : JetFactor (wCenters p s K x g y ![m,n]) M g (p^(s-1)) ((((p:ℝ)^(s-1)))/2) (((p:ℝ)^(s-1)))
      (H (gridFactor K 0 m)) := by
    simpa only [H, AlgHom.comp_apply, wLift_gridFactor, Nat.cast_pow, Matrix.cons_val_zero, Matrix.cons_val_one] using
      wAxisChunk_jetFactor (K:=K) (p:=p) (s:=s) x y g ![m,n] M 0 hy0
  have h1 : JetFactor (wCenters p s K x g y ![m,n]) M g (p^(s-1)) ((((p:ℝ)^(s-1)))/2) (((p:ℝ)^(s-1)))
      (H (gridFactor K 1 n)) := by
    simpa only [H, AlgHom.comp_apply, wLift_gridFactor, Nat.cast_pow, Matrix.cons_val_zero, Matrix.cons_val_one] using
      wAxisChunk_jetFactor (K:=K) (p:=p) (s:=s) x y g ![m,n] M 1 hy1
  rw [wGridResidual,map_sum]
  apply JetFactor.sum
  intro j hj
  have hj' : j ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjm (i : Fin 2) : ![m,n] i ≤ M (x i) := by
    fin_cases i
    · exact hm
    · exact hn
  have hZbox : WBox p M ((cost A+A+T:ℝ)*(((p:ℝ)^(s-1)))) (H (Z j)) := by
    have hB := wLift_box (p:=p) (s:=s) (P:=(p^(s-1))) (hZ j hj')
    simpa only [H,AlgHom.comp_apply,Nat.cast_add,Nat.cast_pow] using
      hB.waeval_axes (by positivity) hx hjm
  rw [map_mul,map_mul,map_pow,map_pow]
  have h := ((h0.pow j).mul (h1.pow (T-j))).mul_right hZbox
  have hexp : (p^(s-1))*j+(p^(s-1))*(T-j) = T*(p^(s-1)) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hj',Nat.mul_comm]
  rw [hexp] at h
  have hcost : (j:ℝ)*(((p:ℝ)^(s-1)))+((T-j:ℕ):ℝ)*(((p:ℝ)^(s-1)))+(cost A+A+T:ℝ)*(((p:ℝ)^(s-1))) =
      (cost A+A+2*T:ℝ)*(((p:ℝ)^(s-1))) := by
    rw [Nat.cast_sub hj']
    ring
  exact hcost ▸ h

theorem wGridResidual_jetFactor_mul_base_pow (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ)
    (m n A T b : ℕ) (hx : Function.Injective x)
    (hm : m ≤ M (x 0)) (hn : n ≤ M (x 1))
    (hy0 : 1 ≤ M (y 0)) (hy1 : 1 ≤ M (y 1))
    (Z : ℕ → MvPolynomial (Fin 2) K)
    (hZ : ∀ j ≤ T, Z j ∈ box K ((cost A+A+T)*m) ((cost A+A+T)*n)) :
    JetFactor (wCenters p s K x g y ![m,n]) M g ((T+b)*(p^(s-1))) ((((p:ℝ)^(s-1)))/2)
      ((cost A+A+2*T:ℝ)*(((p:ℝ)^(s-1))))
      (X (g,(0:Fin s))^(b*(p^(s-1))) *
        waeval (p := p) (fun j => wx (x j)) (wLift K s (p^(s-1)) (wGridResidual m n T Z))) := by
  have h := (JetFactor.base_pow (wCenters p s K x g y ![m,n]) M g (b*(p^(s-1))) ((((p:ℝ)^(s-1)))/2)).mul
    (wGridResidual_jetFactor x y g M m n A T hx hm hn hy0 hy1 Z hZ)
  simpa only [zero_add,Nat.add_mul,Nat.add_comm] using h

end Singmaster
end

end Src111

section Src112

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]

theorem shift_base_pow_aeval_int (h₀ h₁ : ℤ) (B : MvPolynomial (Fin 2) K) :
    shift (p := p) ![(h₀ : W p s K),(h₁ : W p s K)]
      (aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) B) =
    aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1)))
      (shift₂ (h₀:K) (h₁:K) B) := by
  let A : MvPolynomial (Fin 2) K →ₐ[K] WP (Fin 2) s K := aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1)))
  let z : Fin 2 → W p s K := ![(h₀ : W p s K),(h₁ : W p s K)]
  have hz (j : Fin 2) : shift z (X (j,(0:Fin s))) = C (W.base (z j)) + X (j,0) := by
    rw [shift_X, ← W.base_apply, map_add, base_wx]
    rfl
  have hcomp : (shift z).comp A = A.comp (shift₂ (h₀:K) (h₁:K)).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    have hh : ∀ a : ℤ, (C (a:K) : WP (Fin 2) s K)^(p^(s-1)) = C (a:K) := by
      intro a
      exact map_intCast (iterateFrobenius (WP (Fin 2) s K) p (s-1)) a
    fin_cases j
    · change shift z (A (X 0)) = A (shift₂ (h₀:K) (h₁:K) (X 0))
      simp only [A, aeval_X, shift₂_X_zero, map_add, aeval_C, algebraMap_eq,
        map_pow, hz]
      rw [show W.base (z 0) = (h₀:K) by simp [z], add_pow_char_pow, hh, add_comm]
    · change shift z (A (X 1)) = A (shift₂ (h₀:K) (h₁:K) (X 1))
      simp only [A, aeval_X, shift₂_X_one, map_add, aeval_C, algebraMap_eq,
        map_pow, hz]
      rw [show W.base (z 1) = (h₁:K) by simp [z], add_pow_char_pow, hh, add_comm]
  exact DFunLike.congr_fun hcomp B

theorem shift_base_pow_aeval (h₀ h₁ : ℕ) (B : MvPolynomial (Fin 2) K) :
    shift (p := p) ![(h₀ : W p s K),(h₁ : W p s K)]
      (aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) B) =
    aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1)))
      (shift₂ (h₀:K) (h₁:K) B) := by
  simpa only [Int.cast_natCast] using (shift_base_pow_aeval_int (p := p) (s := s) (h₀:ℤ) (h₁:ℤ) B)

theorem shift_base_pow_aeval_gridShifts {m n : ℕ} (B : MvPolynomial (Fin 2) K)
    (i : Fin (3*m) × Fin (3*n)) :
    shift (p := p) ![(i.1.val : W p s K),(i.2.val : W p s K)]
      (aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) B) =
    aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1)))
      (gridShifts m n B i) :=
  shift_base_pow_aeval i.1.val i.2.val B

theorem gridShifts_base_pow_eq_shifted_invDeriv_sum {m n : ℕ}
    (B : MvPolynomial (Fin 2) K) (i : Fin (3*m) × Fin (3*n))
    (f : WP (Fin 2) s K) (T : Finset (Fin 2 × Fin s →₀ ℕ)) (R : (Fin 2 × Fin s →₀ ℕ) → WP (Fin 2) s K)
    (h : aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) B =
      ∑ a ∈ T, R a * invDeriv p a f) :
    let z : Fin 2 → W p s K := ![(i.1.val : W p s K),(i.2.val : W p s K)]
    aeval (fun j => (X (j,(0:Fin s)) : WP (Fin 2) s K)^(p^(s-1))) (gridShifts m n B i) =
      ∑ a ∈ T, shift z (R a) * shift z (invDeriv p a f) := by
  dsimp only
  rw [← shift_base_pow_aeval_gridShifts B i, h, map_sum]
  simp only [map_mul]

omit [NeZero s] in

theorem eval_int_mapped_pow {τ : Type*} (B : MvPolynomial τ ℤ) (x : τ → K) (k : ℕ) :
    eval (fun j => x j ^ (p^k)) (MvPolynomial.map (Int.castRingHom K) B) =
      (eval x (MvPolynomial.map (Int.castRingHom K) B))^(p^k) := by
  simp only [eval_map]
  let F := iterateFrobenius K p k
  have h : eval₂Hom (Int.castRingHom K) (fun j => x j ^ (p^k)) =
      F.comp (eval₂Hom (Int.castRingHom K) x) := by
    apply ringHom_ext
    · intro c
      rw [RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
      exact (map_intCast F c).symm
    · intro j
      rw [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun h B

omit [NeZero s] in
theorem eval_int_mapped_base_pow_ne_zero {τ : Type*} (B : MvPolynomial τ ℤ) (x : τ → K)
    (h : eval x (MvPolynomial.map (Int.castRingHom K) B) ≠ 0) :
    eval (fun j => x j ^ (p^(s-1))) (MvPolynomial.map (Int.castRingHom K) B) ≠ 0 := by
  rw [eval_int_mapped_pow]
  exact pow_ne_zero _ h

end Singmaster
end

end Src112

section Src113

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
variable {σ : Type} {K : Type*} [DecidableEq σ] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {g : σ} {x y : Fin 2 → σ} {S : Set (σ → W p s K)}
variable {m n q t : ℕ} {w : σ → ℝ} {ρ η : ℝ}
variable {ζ : σ → W p s K} {V : MvPolynomial (Fin 2) ℤ}
variable {F H : WP (Fin 2) s K}

def wKeepCost (s q t : ℕ) : ℕ :=
  cost (wElimCost s q) + (3*(t+wElimCost s q)+2) + slotFactor s q

def wProbeCost (s q t : ℕ) : ℕ :=
  t + 200*q + wKeepCost s q t + wQuotCost s q +
    (5*(t+wElimCost s q)+200*q+2) + (cost (wElimCost s q)+wElimCost s q+2*t)

structure WProbeSite (p s q t m n : ℕ) (x y : Fin 2 → σ) (g : σ) (M : σ → ℕ)
    (w : σ → ℝ) (ρ η : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hη : 0 ≤ η
  hηt : η*t ≤ 1/16
  hρ : ρ*(t+wElimCost s q : ℕ) ≤ 1
  hx : Function.Injective x
  hg : 1 ≤ M g
  hm : ∀ i, ![m,n] i ≤ M (x i)
  hy : ∀ i, 1 ≤ M (y i)
  hn : ∀ i, 1200 ≤ ![m,n] i
  hnp : ∀ i, ![m,n] i ≤ p
  hp : wElimCost s q < p
  hw : ∀ i, 0 ≤ w i
  hwg : w g = 1
  hv : ∀ i, w (x i) ≤ ρ
  hc : ∀ i, w (x i)*(![m,n] i : ℕ) ≤ 1+η

def WProbe (S : Set (σ → W p s K)) (M : σ → ℕ) (g : σ) (w : σ → ℝ)
    (ζ : σ → W p s K) (j C : ℕ) : Prop :=
  ∃ h : WP σ s K, waeval ζ h ≠ 0 ∧ WBox p M ((C:ℝ)*(((p:ℝ)^(s-1)))) h ∧
    Deg (scaledWt p w) (((j:ℝ)-1/2)*(((p:ℝ)^(s-1)))) h ∧
    JetFactor S M g (j*(p^(s-1))) ((((p:ℝ)^(s-1)))/2) ((C:ℝ)*(((p:ℝ)^(s-1)))) h

namespace WProbeSite
variable (u : WProbeSite p s q t m n x y g M w ρ η)
omit [DecidableEq σ] [Fact p.Prime] [NeZero s]
include u

theorem pos (i : Fin 2) : 0 < (![m,n]) i := lt_of_lt_of_le (by decide) (u.hn i)

theorem ordinary_rate : (1+η)*((t:ℝ)-3/4) ≤ (t:ℝ)-1/2 := by
  linarith [u.hηt,u.hη]

theorem simple_rate : 4*q*(1+η) ≤ (↑(200*q):ℝ)-1/2 := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast u.scale.hq
  have ht : 4*(q:ℝ) ≤ t := by exact_mod_cast (show 4*q ≤ t by have := u.ht; omega)
  have h := mul_le_mul_of_nonneg_left ht u.hη
  push_cast
  linarith [u.hηt]

theorem correction_rate :
    ρ*((t+wElimCost s q):ℕ)+((↑(t-(200*q)):ℝ)+2)*(1+η) + 4*q*(1+η) ≤ (t:ℝ)-1/2 := by
  have hb := u.ht
  have ht : (↑(t-(200*q)):ℝ)+2+4*q ≤ t := by
    exact_mod_cast (show (t-(200*q))+2+4*q ≤ t by have := u.scale.hq; omega)
  have h := mul_le_mul_of_nonneg_left ht u.hη
  have hs : (↑(t-(200*q)):ℝ)+2+4*q+4 ≤ t := by
    exact_mod_cast (show (t-(200*q))+2+4*q+4 ≤ t by have := u.scale.hq; omega)
  linarith [u.hηt,u.hρ]
end WProbeSite
end Singmaster
end

end Src113

section Src114

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in

theorem deg_scaledWt_waeval_wx {ι σ : Type*} (w : σ → ℝ) (x : ι → σ)
    {d : ℝ} {f : WP ι s K} (hf : Deg (scaledWt p (w ∘ x)) d f) :
    Deg (scaledWt p w) d (waeval (p := p) (fun j => wx (R := K) (s := s) (x j)) f) :=
  hf.waeval_scaled fun _ => WDeg.wx_scaled

theorem waeval_waeval_wx {ι σ A : Type*} [CommRing A] [Algebra K A]
    (x : ι → σ) (ζ : σ → W p s A) (f : WP ι s K) :
    waeval ζ (waeval (p := p) (fun j => wx (R := K) (s := s) (x j)) f) = waeval (ζ ∘ x) f := by
  simp only [algHom_waeval, map_waeval_wx, Function.comp_def]

variable [NeZero s]

omit [Fact p.Prime] in

theorem deg_scaledWt_base_pow {σ : Type*} (w : σ → ℝ) (g : σ) (j : ℕ)
    (hg : w g = 1) :
    Deg (scaledWt p w) (j:ℝ) ((X (g,(0:Fin s)) : WP σ s K)^j) := by
  have he : scaledWt p w (g,(0:Fin s)) = 1 := by simp [scaledWt,wt,hg]
  have hh := (Deg.X (show scaledWt p w (g,(0:Fin s)) ≤ 1 by rw [he])
    (R := K)).pow j
  simpa only [mul_one] using hh

theorem wBox_base_pow {σ : Type*} [DecidableEq σ] (M : σ → ℕ) (g : σ) (j : ℕ)
    (hg : 1 ≤ M g) :
    WBox p M (j:ℝ) ((X (g,(0:Fin s)) : WP σ s K)^j) := by
  have h := ((WBound.wx (p := p) (s := s) (K := K) g hg).base (show (0:ℝ) ≤ 1 by norm_num)).pow j
  simpa [base_wx] using h

section Source
variable {L : Type*} [Field L] {q : ℕ} {n : Fin 2 → ℕ} {f : WP (Fin 2) s L}

theorem WittSource.deg_scaledWt_shift_invDeriv (hf : WittSource p n q f)
    (u : Fin 2 → W p s L) (a : Fin 2 × Fin s →₀ ℕ)
    (v : Fin 2 → ℝ) {c : ℝ} (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, v i*n i ≤ c) :
    Deg (scaledWt p v) (4*q*c*(p:ℝ)^(s-1)) (shift u (invDeriv p a f)) := by
  have hAxis (i : Fin 2) :
      Deg (wAxis p i) (2*q*(p:ℝ)^(s-1)*n i) (shift u (invDeriv p a f)) := by
    have hh := ((hf.axis i).invDeriv_scaled a).mono
      (sub_le_self _ (weight_nonneg (wAxis_nonneg i) a))
    exact hh.shift_scaled (fun _ => by split <;> norm_num) u
  intro t ht
  rw [weight_scaledWt_two_axes]
  have h0 := hAxis 0 t ht
  have h1 := hAxis 1 t ht
  change Finsupp.weight (wAxis p 0) t ≤ _ at h0
  change Finsupp.weight (wAxis p 1) t ≤ _ at h1
  rw [wAxis_zero_eq_xWt] at h0
  rw [wAxis_one_eq_yWt] at h1
  have hz := add_le_add (mul_le_mul_of_nonneg_left h0 (hv 0)) (mul_le_mul_of_nonneg_left h1 (hv 1))
  have hn : 0 ≤ 2*(q:ℝ)*(p:ℝ)^(s-1) := by positivity
  have hh := mul_le_mul_of_nonneg_left (add_le_add (hc 0) (hc 1)) hn
  refine hz.trans ?_
  nlinarith only [hh]

end Source
end Singmaster
end

end Src114

section Src115

noncomputable section

namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial
variable {K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p] [NeZero s]

def wDoubleShift {m n : ℕ} (i : Fin (3*m) × Fin (3*n)) :
    WP (Fin 2) s K →ₐ[K] WP (Fin 2) s K :=
  shift (p := p) ![(i.1.val : W p s K),(i.2.val : W p s K)]

def wDoubleCoeff {m n : ℕ} (U : MvPolynomial (Fin 2) K) (i : Fin (3*m) × Fin (3*n))
    (R : WP (Fin 2) s K) : WP (Fin 2) s K :=
  wLift K s (p^(s-1)) U * wDoubleShift (p := p) i R

omit [CharP K p] in

theorem wDoubleCoeff_box {m n t : ℕ} {d : ℝ} {U : MvPolynomial (Fin 2) K}
    (i : Fin (3*m) × Fin (3*n)) {R : WP (Fin 2) s K}
    (hU : U ∈ box K (t*m) (t*n)) (hR : WBox p ![m,n] d R) :
    WBox p ![m,n] (t*(((p:ℝ)^(s-1)))+d) (wDoubleCoeff (p := p) U i R) := by
  have hUL := wLift_box (p := p) (s := s) (P := (p^(s-1))) hU
  have hR' : WBox p ![m,n] d (wDoubleShift (p := p) i R) :=
    hR.shift ![(i.1.val : W p s K),(i.2.val : W p s K)]
  simpa only [wDoubleCoeff,Nat.cast_pow] using hUL.mul hR'

omit [CharP K p] in
theorem wDoubleCoeff_box_standard {m n A t : ℕ} {U : MvPolynomial (Fin 2) K}
    (i : Fin (3*m) × Fin (3*n)) {R : WP (Fin 2) s K}
    (hU : U ∈ box K (t*m) (t*n)) (hR : WBox p ![m,n] ((A:ℝ)*(((p:ℝ)^(s-1)))) R) :
    WBox p ![m,n] ((t+A:ℝ)*(((p:ℝ)^(s-1)))) (wDoubleCoeff (p := p) U i R) := by
  rw [add_mul]
  exact wDoubleCoeff_box i hU hR

theorem exists_witt_double_certificate {m n A t : ℕ} {V B : MvPolynomial (Fin 2) K}
    (hc : Certificate m n A t V B)
    (f : WP (Fin 2) s K) (T : Finset (Fin 2 × Fin s →₀ ℕ))
    (R : (Fin 2 × Fin s →₀ ℕ) → WP (Fin 2) s K)
    (h : wLift K s (p^(s-1)) B = ∑ a ∈ T, R a * invDeriv p a f) :
    ∃ (U : Fin (3*m) × Fin (3*n) → MvPolynomial (Fin 2) K)
      (Z : ℕ → MvPolynomial (Fin 2) K),
      (∀ i, U i ∈ box K (t*m) (t*n)) ∧
      (∀ j ≤ t, Z j ∈ box K ((cost A+A+t)*m) ((cost A+A+t)*n)) ∧
      wLift K s (p^(s-1)) V = wLift K s (p^(s-1)) (wGridResidual m n t Z) +
        ∑ i, ∑ a ∈ T, wDoubleCoeff (p := p) (U i) i (R a) *
          wDoubleShift (p := p) i (invDeriv p a f) := by
  obtain ⟨U,Z,hU,hZ,he⟩ := hc
  change V = (∑ i, U i * gridShifts m n B i) + wGridResidual m n t Z at he
  refine ⟨U,Z,hU,hZ,?_⟩
  rw [he,map_add,add_comm]
  congr 1
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hs : wLift K s (p^(s-1)) (gridShifts m n B i) =
      ∑ a ∈ T, wDoubleShift (p := p) i (R a) * wDoubleShift (p := p) i (invDeriv p a f) :=
    gridShifts_base_pow_eq_shifted_invDeriv_sum B i f T R h
  rw [map_mul,hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [wDoubleCoeff,mul_assoc]

end Singmaster
end

end Src115
