import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part2DoubleFrobenius
import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part4FullSpaceL1
import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part5Char2PolyBridge
import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part7EndToEndCosetChowla
import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part11EulerTraceAndResidueCollapse
import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part12DoubleFrobeniusAndCRTPlancherel
import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part15aMod8HenselAndInfCancel
import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part15bFinitePlaceEulerCollapse
import Conjectures.Goldbach.F2tPart25aShortIntervalMu.C.Part15cEulerFactorBridge

/-
来源：https://github.com/CappuChira/fq-char2-full-chowla-collapse
作者：HY Wang / CappuChira。复用步骤：迁移命名空间、拆分模块、调整合法语法并编译核对。
上游部分文件另有原始声明：Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
上游根目录许可如下：
MIT License

Copyright (c) 2026 CappuChira

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ’Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
namespace Char2Chowla.Part17b

open Polynomial Finset

section ResInfCRT

theorem resInf_mul_right {R : Type*} [CommRing R] {U W : R[X]}
    (hU : U.Monic) (hW : W.Monic) (h1U : 1 ≤ U.natDegree) (h1W : 1 ≤ W.natDegree) (P : R[X]) :
    Part11.resInf (P * W) (U * W) = Part11.resInf P U := by
  have hU1 : U ≠ 1 := Part11.ne_one_of_one_le_natDegree h1U
  have hRw : (P %ₘ U).natDegree < U.natDegree := Polynomial.natDegree_modByMonic_lt P hU hU1
  have hUW : (U * W).Monic := hU.mul hW
  have hUWdeg : (U * W).natDegree = U.natDegree + W.natDegree := hU.natDegree_mul hW
  have h1UW : 1 ≤ (U * W).natDegree := by omega
  have hsplit : P * W = (U * W) * (P /ₘ U) + (P %ₘ U) * W := by
    calc P * W = (P %ₘ U + U * (P /ₘ U)) * W := by rw [modByMonic_add_div]
      _ = (U * W) * (P /ₘ U) + (P %ₘ U) * W := by ring
  have hzero : ((U * W) * (P /ₘ U)) %ₘ (U * W) = 0 := by
    rw [modByMonic_eq_zero_iff_dvd hUW]
    exact ⟨P /ₘ U, by ring⟩
  have hdeg : ((P %ₘ U) * W).natDegree < (U * W).natDegree := by
    calc ((P %ₘ U) * W).natDegree ≤ (P %ₘ U).natDegree + W.natDegree := natDegree_mul_le
      _ < U.natDegree + W.natDegree := by omega
      _ = (U * W).natDegree := hUWdeg.symm
  have hmod : (P * W) %ₘ (U * W) = (P %ₘ U) * W := by
    rw [hsplit, add_modByMonic, hzero, zero_add,
      Part11.modByMonic_eq_self_of_natDegree_lt hUW hdeg]
  rw [Part11.resInf_eq_coeff h1UW, hmod, Part11.resInf_eq_coeff h1U]
  have hidx : (U * W).natDegree - 1 = (U.natDegree - 1) + W.natDegree := by omega
  rw [hidx, Part11.coeff_mul_of_le (P %ₘ U) W (Nat.le_sub_one_of_lt hRw) (le_refl _),
    hW.coeff_natDegree, mul_one]

theorem resInf_crt_split_two {R : Type*} [CommRing R] {U W eU eW : R[X]}
    (hU : U.Monic) (hW : W.Monic) (h1U : 1 ≤ U.natDegree) (h1W : 1 ≤ W.natDegree)
    (hbez : eU * W + eW * U = 1) (N : R[X]) :
    Part11.resInf N (U * W) = Part11.resInf (N * eU) U + Part11.resInf (N * eW) W := by
  have hN : N = N * eU * W + N * eW * U := by
    calc N = N * 1 := (mul_one N).symm
      _ = N * (eU * W + eW * U) := by rw [hbez]
      _ = N * eU * W + N * eW * U := by ring
  have hsplit : Part11.resInf N (U * W) =
      Part11.resInf (N * eU * W) (U * W) + Part11.resInf (N * eW * U) (U * W) := by
    conv_lhs => rw [hN]
    exact Part11.resInf_add _ _ _
  rw [hsplit, resInf_mul_right hU hW h1U h1W (N * eU)]
  rw [mul_comm U W, resInf_mul_right hW hU h1W h1U (N * eW)]

theorem resInf_modByMonic_eq {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (N : R[X]) :
    Part11.resInf (N %ₘ A) A = Part11.resInf N A := by
  have hrem : (N %ₘ A).natDegree < A.natDegree :=
    Polynomial.natDegree_modByMonic_lt N hA (Part11.ne_one_of_one_le_natDegree h1)
  rw [Part11.resInf_eq_coeff h1, Part11.resInf_eq_coeff h1,
    Part11.modByMonic_eq_self_of_natDegree_lt hA hrem]

theorem resInf_eq_zero_of_dvd {R : Type*} [CommRing R] {A : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) {N : R[X]} (h : A ∣ N) :
    Part11.resInf N A = 0 := by
  have h0 : N %ₘ A = 0 := (modByMonic_eq_zero_iff_dvd hA).mpr h
  rw [Part11.resInf_eq_coeff h1, h0, coeff_zero]

theorem resInf_crt_split_finset {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → K[X]) (hf : ∀ i ∈ s, (f i).Monic)
    (hdeg : ∀ i ∈ s, 1 ≤ (f i).natDegree)
    (N : K[X]) (cof : ι → K[X])
    (hdecomp : N %ₘ (∏ i ∈ s, f i) =
      ∑ i ∈ s, (N * cof i) %ₘ f i * ∏ j ∈ s.erase i, f j) :
    Part11.resInf N (∏ i ∈ s, f i) = ∑ i ∈ s, Part11.resInf (N * cof i) (f i) := by
  have hNi : ∀ i ∈ s, ((N * cof i) %ₘ f i).natDegree < (f i).natDegree := by
    intro i hi
    exact Polynomial.natDegree_modByMonic_lt (N * cof i) (hf i hi)
      (Part11.ne_one_of_one_le_natDegree (hdeg i hi))
  have key := Part11.local_residue_sum_partial_fraction s f hf N
    (fun i => (N * cof i) %ₘ f i) hNi hdecomp
  rw [key]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  exact resInf_modByMonic_eq (hf i hi) (hdeg i hi) (N * cof i)

theorem crt_idempotent_sum_eq_one_mod {K : Type*} [Field K] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → K[X]) (hf : ∀ i ∈ s, (f i).Monic)
    (hdeg : ∀ i ∈ s, 1 ≤ (f i).natDegree)
    (cof : ι → K[X])
    (hcof : ∀ i ∈ s, (cof i * ∏ j ∈ s.erase i, f j) %ₘ f i = 1)
    (hcpr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) :
    (∑ i ∈ s, cof i * ∏ j ∈ s.erase i, f j) %ₘ (∏ i ∈ s, f i) = 1 := by
  set E : K[X] := ∑ i ∈ s, cof i * ∏ j ∈ s.erase i, f j
  have hE : ∀ k ∈ s, E %ₘ f k = 1 := by
    intro k hk
    have hsplit : E = cof k * (∏ j ∈ s.erase k, f j) +
        ∑ i ∈ s.erase k, cof i * (∏ j ∈ s.erase i, f j) :=
      (Finset.add_sum_erase s _ hk).symm
    have hsum0 : (∑ i ∈ s.erase k, cof i * (∏ j ∈ s.erase i, f j)) %ₘ f k = 0 := by
      rw [modByMonic_eq_zero_iff_dvd (hf k hk)]
      refine ⟨∑ i ∈ s.erase k, cof i * (∏ j ∈ (s.erase k).erase i, f j), ?_⟩
      have hterm : ∀ i ∈ s.erase k,
          cof i * (∏ j ∈ s.erase i, f j) =
            f k * (cof i * (∏ j ∈ (s.erase k).erase i, f j)) := by
        intro i hi
        have hik : i ≠ k := (Finset.mem_erase.mp hi).1
        have hk_mem : k ∈ s.erase i := Finset.mem_erase.mpr ⟨hik.symm, hk⟩
        have hmul : ∏ j ∈ s.erase i, f j = f k * ∏ j ∈ (s.erase i).erase k, f j :=
          (Finset.mul_prod_erase (s.erase i) f hk_mem).symm
        rw [hmul, Finset.erase_right_comm]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [hsplit, add_modByMonic, hsum0, add_zero, hcof k hk]
  have hdvd : (∏ i ∈ s, f i) ∣ E - 1 := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij => hcpr i hi j hj hij) (fun i hi => ?_)
    have h1lt : (1 : K[X]).natDegree < (f i).natDegree := by
      rw [natDegree_one]
      have := hdeg i hi
      omega
    have hrem : (E - 1) %ₘ f i = 0 := by
      rw [sub_modByMonic, hE i hi, Part11.modByMonic_eq_self_of_natDegree_lt (hf i hi) h1lt,
        sub_self]
    exact (modByMonic_eq_zero_iff_dvd (hf i hi)).mp hrem
  have hmonic : (∏ i ∈ s, f i).Monic := monic_prod_of_monic s f hf
  have h1deg : (1 : K[X]).natDegree < (∏ i ∈ s, f i).natDegree := by
    rw [natDegree_one, natDegree_prod_of_monic s f hf]
    obtain ⟨i₀, hi₀⟩ := hs
    have hle : (f i₀).natDegree ≤ ∑ j ∈ s, (f j).natDegree :=
      Finset.single_le_sum (f := fun j => (f j).natDegree) (fun j _ => Nat.zero_le _) hi₀
    have := hdeg i₀ hi₀
    omega
  have hmod : (E - 1) %ₘ (∏ i ∈ s, f i) = 0 :=
    (modByMonic_eq_zero_iff_dvd hmonic).mpr hdvd
  rw [sub_modByMonic,
    Part11.modByMonic_eq_self_of_natDegree_lt hmonic h1deg] at hmod
  exact sub_eq_zero.mp hmod

theorem resInf_eq_of_dvd_sub {R : Type*} [CommRing R] {A N₁ N₂ : R[X]} (hA : A.Monic)
    (h1 : 1 ≤ A.natDegree) (h : A ∣ N₁ - N₂) :
    Part11.resInf N₁ A = Part11.resInf N₂ A := by
  obtain ⟨k, hk⟩ := h
  have hsplit : N₁ = N₂ + A * k := by
    calc N₁ = (N₁ - N₂) + N₂ := by ring
      _ = A * k + N₂ := by rw [hk]
      _ = N₂ + A * k := by ring
  have hdvd : A ∣ A * k := ⟨k, rfl⟩
  rw [hsplit, Part11.resInf_add, resInf_eq_zero_of_dvd hA h1 hdvd, add_zero]

theorem double_frob_local_phase_congruence {K : Type*} [Field K] [CharP K 2]
    {P A₁ A₂ B₁ B₂ : K[X]} (hP : P.Monic) (hPdeg : 1 ≤ P.natDegree) (e : ℕ) (he : 1 ≤ e)
    (hA : P ^ e ∣ (A₁ - A₂)) (hB : P ^ e ∣ (B₁ - B₂)) :
    Part11.resInf ((A₁ ^ 2 + Polynomial.X * B₁ ^ 2) *
        (A₁ ^ 2 + Polynomial.X * B₁ ^ 2).derivative) (P ^ (2 * e)) =
      Part11.resInf ((A₂ ^ 2 + Polynomial.X * B₂ ^ 2) *
        (A₂ ^ 2 + Polynomial.X * B₂ ^ 2).derivative) (P ^ (2 * e)) := by
  obtain ⟨hF, hD⟩ := Part2.double_frobenius_congruence_lift P A₁ A₂ B₁ B₂ e hA hB
  set F₁ : K[X] := A₁ ^ 2 + Polynomial.X * B₁ ^ 2
  set F₂ : K[X] := A₂ ^ 2 + Polynomial.X * B₂ ^ 2
  have hdvd : P ^ (2 * e) ∣ F₁ * F₁.derivative - F₂ * F₂.derivative := by
    have hrew : F₁ * F₁.derivative - F₂ * F₂.derivative =
        (F₁ - F₂) * F₁.derivative + F₂ * (F₁.derivative - F₂.derivative) := by ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_left hF _) (dvd_mul_of_dvd_right hD _)
  have hPm : (P ^ (2 * e)).Monic := hP.pow (2 * e)
  have h1 : 1 ≤ (P ^ (2 * e)).natDegree := by
    rw [hP.natDegree_pow]
    have hmul := Nat.mul_le_mul (by omega : 1 ≤ 2 * e) hPdeg
    omega
  exact resInf_eq_of_dvd_sub hPm h1 hdvd

end ResInfCRT

section ResidueTrace

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  rw [← sq]
  exact Part5.zmod2_sq x

lemma sum_offdiag_eq_zero {n : ℕ} (g : Fin n → Fin n → ZMod 2)
    (hsym : ∀ i j, g i j = g j i) (hdiag : ∀ i, g i i = 0) :
    (∑ i, ∑ j, g i j) = 0 := by
  have hV : (∑ i, ∑ j, if j < i then g i j else 0) =
      ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    split_ifs
    · exact hsym j i
    · rfl
  have hS : (∑ i, ∑ j, g i j) =
      (∑ i, ∑ j, if i < j then g i j else 0) + (∑ i, ∑ j, if j < i then g i j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hji' : ¬ j < i := by omega
      simp [hij, hji']
    · simp [hdiag i]
    · have hij' : ¬ i < j := by omega
      simp [hij', hji]
  rw [hS, hV, CharTwo.add_self_eq_zero]

lemma trace_sq_eq {n : ℕ} (N : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix.trace (N ^ 2) = Matrix.trace N := by
  have htrd : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2), Matrix.trace M = ∑ i, M i i := by
    intro M
    simp [Matrix.trace, Matrix.diag]
  have htr : Matrix.trace (N ^ 2) = ∑ i, ∑ j, N i j * N j i := by
    rw [htrd]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sq, Matrix.mul_apply]
  let g : Fin n → Fin n → ZMod 2 := fun i j => if j = i then 0 else N i j * N j i
  have hgi : ∀ i, (∑ j, g i j) = ∑ j ∈ Finset.univ.erase i, N i j * N j i := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hii : g i i = 0 := by simp [g]
    rw [hii, zero_add]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [g, hji]
  have hsplit : (∑ i, ∑ j, N i j * N j i) = ∑ i, (N i i * N i i + ∑ j, g i j) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hgi]
  have hg0 : (∑ i, ∑ j, g i j) = 0 :=
    sum_offdiag_eq_zero g
      (fun i j => by
        dsimp only [g]
        by_cases h : j = i
        · simp [h]
        · have h' : i ≠ j := fun he => h he.symm
          simp [h, h', mul_comm])
      (fun i => by simp [g])
  rw [htr, htrd N, hsplit, Finset.sum_add_distrib, hg0, add_zero]
  refine Finset.sum_congr rfl (fun i _ => zmod2_mul_self (N i i))

noncomputable def trE (P : (ZMod 2)[X]) (hP : P.Monic) : AdjoinRoot P →+ ZMod 2 where
  toFun z := Part11.resInf (Polynomial.derivative P * (AdjoinRoot.modByMonicHom hP z)) P
  map_zero' := by
    rw [map_zero, mul_zero, Part11.resInf_zero]
  map_add' x y := by
    rw [map_add, mul_add, Part11.resInf_add]

theorem trE_mk {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree) (r : (ZMod 2)[X]) :
    trE P hP (AdjoinRoot.mk P r) = Part11.resInf (Polynomial.derivative P * r) P := by
  change Part11.resInf
      (Polynomial.derivative P * (AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P r))) P = _
  rw [AdjoinRoot.modByMonicHom_mk]
  have hsplit : Polynomial.derivative P * r =
      Polynomial.derivative P * (r %ₘ P) +
        P * (Polynomial.derivative P * (r /ₘ P)) := by
    calc Polynomial.derivative P * r
        = Polynomial.derivative P * (r %ₘ P + P * (r /ₘ P)) := by rw [modByMonic_add_div]
      _ = Polynomial.derivative P * (r %ₘ P) +
            P * (Polynomial.derivative P * (r /ₘ P)) := by ring
  have hdvd : P ∣ P * (Polynomial.derivative P * (r /ₘ P)) := ⟨_, rfl⟩
  have hz : Part11.resInf (P * (Polynomial.derivative P * (r /ₘ P))) P = 0 :=
    resInf_eq_zero_of_dvd hP h1 hdvd
  rw [hsplit, Part11.resInf_add, hz, add_zero]

theorem trE_sq {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree) (z : AdjoinRoot P) :
    trE P hP (z ^ 2) = trE P hP z := by
  obtain ⟨r, rfl⟩ : ∃ r : (ZMod 2)[X], z = AdjoinRoot.mk P r :=
    AdjoinRoot.induction_on P z (fun r => ⟨r, rfl⟩)
  rw [← map_pow, trE_mk hP h1, trE_mk hP h1]
  have htr : ∀ Q : (ZMod 2)[X],
      Part11.resInf (Polynomial.derivative P * Q) P =
        Matrix.trace (Polynomial.aeval (Part11.companionMat P) Q) := by
    intro Q
    rw [Part11.resInf_eq_coeff h1, ← Part11.euler_trace_formula_companion hP h1]
  rw [htr, htr, map_pow, trace_sq_eq]

theorem trE_ne_zero {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (hIrr : Irreducible P) : ∃ z : AdjoinRoot P, trE P hP z ≠ 0 := by
  have : Fact (Irreducible P) := ⟨hIrr⟩
  have hder : Polynomial.derivative P ≠ 0 := by
    intro h0
    have hB : (Part5.split1 P) ^ 2 = 0 := by
      have h1' : Polynomial.derivative P = (Part5.split1 P) ^ 2 := by
        have he := congrArg Polynomial.derivative (Part5.frobenius_split_exists P)
        rw [he, Part2.double_frobenius_derivative]
      rw [← h1', h0]
    have hB0 : Part5.split1 P = 0 := sq_eq_zero_iff.mp hB
    have hP2 : P = (Part5.split0 P) ^ 2 := by
      have he := Part5.frobenius_split_exists P
      rw [hB0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
      exact he
    have hfac : P = Part5.split0 P * Part5.split0 P :=
      hP2.trans (sq (Part5.split0 P))
    have hunit : IsUnit (Part5.split0 P) := (hIrr.isUnit_or_isUnit hfac).elim id id
    have hunitP : IsUnit P :=
      Eq.mp (congrArg IsUnit hfac.symm) (hunit.mul hunit)
    exact hIrr.not_isUnit hunitP
  have hQdeg : (Polynomial.derivative P).natDegree < P.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  have hmkQ : AdjoinRoot.mk P (Polynomial.derivative P) ≠ 0 :=
    AdjoinRoot.mk_ne_zero_of_natDegree_lt hP hder hQdeg
  set t0 : AdjoinRoot P := AdjoinRoot.mk P (Polynomial.X ^ (P.natDegree - 1))
  set w : AdjoinRoot P := (AdjoinRoot.mk P (Polynomial.derivative P))⁻¹ * t0
  obtain ⟨wrep, hw⟩ : ∃ wrep : (ZMod 2)[X], w = AdjoinRoot.mk P wrep :=
    AdjoinRoot.induction_on P w (fun r => ⟨r, rfl⟩)
  refine ⟨w, ?_⟩
  have hkey : AdjoinRoot.mk P (Polynomial.derivative P * wrep) = t0 := by
    rw [map_mul, ← hw]
    change AdjoinRoot.mk P (Polynomial.derivative P) *
        ((AdjoinRoot.mk P (Polynomial.derivative P))⁻¹ * t0) = t0
    rw [← mul_assoc, mul_inv_cancel₀ hmkQ, one_mul]
  have hdvd : P ∣ Polynomial.derivative P * wrep - Polynomial.X ^ (P.natDegree - 1) :=
    AdjoinRoot.mk_eq_mk.mp hkey
  obtain ⟨k, hk⟩ := hdvd
  have hsplit : Polynomial.derivative P * wrep =
      Polynomial.X ^ (P.natDegree - 1) + P * k := by
    calc Polynomial.derivative P * wrep
        = (Polynomial.derivative P * wrep - Polynomial.X ^ (P.natDegree - 1)) +
            Polynomial.X ^ (P.natDegree - 1) := by ring
      _ = P * k + Polynomial.X ^ (P.natDegree - 1) := by rw [hk]
      _ = Polynomial.X ^ (P.natDegree - 1) + P * k := by ring
  have hdvd2 : P ∣ P * k := ⟨k, rfl⟩
  have hz : Part11.resInf (P * k) P = 0 := resInf_eq_zero_of_dvd hP h1 hdvd2
  have htr : Part11.resInf (Polynomial.derivative P * wrep) P =
      Part11.resInf (Polynomial.X ^ (P.natDegree - 1)) P := by
    rw [hsplit, Part11.resInf_add, hz, add_zero]
  have hXdeg : (Polynomial.X ^ (P.natDegree - 1) : (ZMod 2)[X]).natDegree < P.natDegree := by
    rw [Polynomial.natDegree_X_pow]
    omega
  have hX : Part11.resInf (Polynomial.X ^ (P.natDegree - 1)) P = 1 := by
    rw [Part11.resInf_eq_coeff h1,
      Part11.modByMonic_eq_self_of_natDegree_lt hP hXdeg, Polynomial.coeff_X_pow_self]
  rw [hw, trE_mk hP h1, htr, hX]
  decide

end ResidueTrace

section LocalPhase

lemma add_eq_zero_iff_eq {E : Type*} [Field E] [CharP E 2] (a b : E) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + (b + b) := by rw [CharTwo.add_self_eq_zero b]
      _ = (a + b) + b := by rw [add_assoc]
      _ = 0 + b := by rw [h]
      _ = b := zero_add b
  · rintro rfl
    exact CharTwo.add_self_eq_zero a

lemma zmod2_dichotomy (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

theorem charP_adjoinRoot_zmod2 (P : (ZMod 2)[X]) (hIrr : Irreducible P) :
    CharP (AdjoinRoot P) 2 := by
  have hdeg0 : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hIrr.ne_zero]
    intro h
    exact (Irreducible.natDegree_pos hIrr).ne' (WithBot.coe_eq_zero.mp h)
  have hinj : Function.Injective (AdjoinRoot.of P) :=
    AdjoinRoot.of.injective_of_degree_ne_zero hdeg0
  refine ⟨fun x => ?_⟩
  have hx : (x : AdjoinRoot P) = AdjoinRoot.of P (x : ZMod 2) :=
    (map_natCast (AdjoinRoot.of P) x).symm
  rw [hx, ← map_zero (AdjoinRoot.of P), hinj.eq_iff]
  exact CharP.cast_eq_zero_iff (ZMod 2) 2 x

noncomputable abbrev fintypeAdjoinRoot (P : (ZMod 2)[X]) (hP : P.Monic) :
    Fintype (AdjoinRoot P) :=
  Fintype.ofEquiv (Fin P.natDegree → ZMod 2)
    ((AdjoinRoot.powerBasis' hP).basis.equivFun.symm.toEquiv :
      (Fin P.natDegree → ZMod 2) ≃ AdjoinRoot P)

theorem card_adjoinRoot_zmod2 (P : (ZMod 2)[X]) (hP : P.Monic)
    [Fintype (AdjoinRoot P)] : Fintype.card (AdjoinRoot P) = 2 ^ P.natDegree := by
  rw [← Fintype.card_congr
    ((AdjoinRoot.powerBasis' hP).basis.equivFun.symm.toEquiv :
      (Fin P.natDegree → ZMod 2) ≃ AdjoinRoot P),
    Fintype.card_fun, Fintype.card_fin, ZMod.card]
  rfl

noncomputable def tRoot (P : (ZMod 2)[X]) : AdjoinRoot P := AdjoinRoot.mk P Polynomial.X

noncomputable def sigmaRoot (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : AdjoinRoot P :=
  let rt2 := (Part2.frobEquiv (AdjoinRoot P)).symm
  rt2 (rt2 (tRoot P))

theorem sigmaRoot_pow_four (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (sigmaRoot P) ^ 4 = tRoot P := by
  have h1 : ∀ z : AdjoinRoot P, ((Part2.frobEquiv (AdjoinRoot P)).symm z) ^ 2 = z :=
    Part2.frobEquiv_symm_sq
  dsimp only [sigmaRoot]
  calc ((Part2.frobEquiv (AdjoinRoot P)).symm
          ((Part2.frobEquiv (AdjoinRoot P)).symm (tRoot P))) ^ 4
      = (((Part2.frobEquiv (AdjoinRoot P)).symm
            ((Part2.frobEquiv (AdjoinRoot P)).symm (tRoot P))) ^ 2) ^ 2 := by ring
    _ = ((Part2.frobEquiv (AdjoinRoot P)).symm (tRoot P)) ^ 2 := by rw [h1]
    _ = tRoot P := h1 _

noncomputable def dLocal (P F₁ : (ZMod 2)[X]) : AdjoinRoot P :=
  AdjoinRoot.mk P (Part5.split1 F₁)

noncomputable def etaLocal (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] : AdjoinRoot P :=
  AdjoinRoot.mk P (Part5.split0 h₀) + (sigmaRoot P) ^ 2 * AdjoinRoot.mk P (Part5.split1 h₀)

theorem etaLocal_sq (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (etaLocal P h₀) ^ 2 = AdjoinRoot.mk P h₀ := by
  have hsplit : h₀ = (Part5.split0 h₀) ^ 2 + Polynomial.X * (Part5.split1 h₀) ^ 2 :=
    Part5.frobenius_split_exists h₀
  calc (etaLocal P h₀) ^ 2
      = (AdjoinRoot.mk P (Part5.split0 h₀)) ^ 2 +
          ((sigmaRoot P) ^ 2) ^ 2 * (AdjoinRoot.mk P (Part5.split1 h₀)) ^ 2 := by
        dsimp only [etaLocal]; rw [CharTwo.add_sq, mul_pow]
    _ = AdjoinRoot.mk P ((Part5.split0 h₀) ^ 2) +
          (sigmaRoot P) ^ 4 * AdjoinRoot.mk P ((Part5.split1 h₀) ^ 2) := by
        rw [map_pow, map_pow, ← pow_mul, show 2 * 2 = 4 by ring]
    _ = AdjoinRoot.mk P ((Part5.split0 h₀) ^ 2) +
          AdjoinRoot.mk P Polynomial.X * AdjoinRoot.mk P ((Part5.split1 h₀) ^ 2) := by
        rw [sigmaRoot_pow_four]; rfl
    _ = AdjoinRoot.mk P ((Part5.split0 h₀) ^ 2 +
          Polynomial.X * (Part5.split1 h₀) ^ 2) := by rw [← map_mul, ← map_add]
    _ = AdjoinRoot.mk P h₀ := by rw [← hsplit]

theorem etaLocal_ne_zero (P h₀ : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (hh : ¬ (P ∣ h₀)) :
    etaLocal P h₀ ≠ 0 := by
  intro hz
  have hsq := etaLocal_sq P h₀
  rw [hz] at hsq
  have h0 : AdjoinRoot.mk P h₀ = 0 := by
    rw [← hsq, zero_pow (by decide : 2 ≠ 0)]
  exact hh (AdjoinRoot.mk_eq_zero.mp h0)

theorem dLocal_ne_zero (P F₁ : (ZMod 2)[X]) [Fact (Irreducible P)]
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) : dLocal P F₁ ≠ 0 := by
  have hIrr : Irreducible P := Fact.out
  intro hz
  have hdD : P ∣ Part5.split1 F₁ := AdjoinRoot.mk_eq_zero.mp hz
  obtain ⟨e, he⟩ := hdD
  have hsplit : F₁ = (Part5.split0 F₁) ^ 2 + Polynomial.X * (Part5.split1 F₁) ^ 2 :=
    Part5.frobenius_split_exists F₁
  have hX : P ∣ Polynomial.X * (Part5.split1 F₁) ^ 2 :=
    ⟨P * Polynomial.X * e ^ 2, by rw [he]; ring⟩
  have hC2 : P ∣ (Part5.split0 F₁) ^ 2 := by
    have hsum : P ∣ (Part5.split0 F₁) ^ 2 + Polynomial.X * (Part5.split1 F₁) ^ 2 := by
      rw [← hsplit]; exact hP1
    exact (dvd_add_left hX).mp hsum
  have hC : P ∣ Part5.split0 F₁ := by
    rw [sq] at hC2
    exact (hIrr.prime.dvd_or_dvd hC2).elim id id
  obtain ⟨c, hc⟩ := hC
  have hsq : P ^ 2 ∣ F₁ := by
    refine ⟨c ^ 2 + Polynomial.X * e ^ 2, ?_⟩
    rw [hsplit, hc, he]
    ring
  exact hP2 hsq

noncomputable def chiLocal (P : (ZMod 2)[X]) (hP : P.Monic) (F₁ h₀ : (ZMod 2)[X])
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot P × AdjoinRoot P → ℤ :=
  fun p => Part2.localChi (trE P hP) (sigmaRoot P) (dLocal P F₁) (etaLocal P h₀) p.1 p.2

noncomputable def walshChiLocal (P : (ZMod 2)[X]) (hP : P.Monic) (F₁ h₀ : (ZMod 2)[X])
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot P × AdjoinRoot P → ℤ :=
  fun p => Part2.walsh2D (trE P hP) (sigmaRoot P) (dLocal P F₁) (etaLocal P h₀) p.1 p.2

theorem double_frob_simple_prime_pure_cube_trace
    (P : (ZMod 2)[X]) (hP : P.Monic) (h1 : 1 ≤ P.natDegree) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] (σ b d u : AdjoinRoot P) (hu : u ≠ 0) (hd : d ≠ 0) :
    trE P hP (b ^ 3 / (d ^ 2 * u) + σ ^ 2 * b / u +
        (σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) / (d ^ 2 * u ^ 2)) =
      trE P hP ((b + σ * d) ^ 3 / (d ^ 2 * u)) :=
  Part12.double_frob_pure_cube_law σ b d u hu hd (trE P hP) (trE_sq hP h1)

end LocalPhase

section LocalL1

open scoped Classical

theorem walsh2D_parseval {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_ne : ∃ z : E, tr z ≠ 0) (f : E → E → ℤ) :
    (∑ u : E, ∑ v : E, (∑ b : E, ∑ a : E, f a b * Part2.signZ2 (tr (u * a + v * b))) ^ 2) =
      (Fintype.card E : ℤ) ^ 2 * ∑ b : E, ∑ a : E, (f a b) ^ 2 := by
  let G : E → E → E × E → ℤ := fun u v p =>
    f p.2 p.1 * Part2.signZ2 (tr (u * p.2 + v * p.1))
  have hW : ∀ u v : E, (∑ b : E, ∑ a : E, f a b * Part2.signZ2 (tr (u * a + v * b))) =
      ∑ p : E × E, G u v p := by
    intro u v
    rw [Fintype.sum_prod_type]
  have hsq : ∀ u v : E, (∑ p : E × E, G u v p) ^ 2 =
      ∑ p : E × E, ∑ p' : E × E, G u v p * G u v p' := by
    intro u v
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum]
  have hprod : ∀ u v : E, ∀ p p' : E × E,
      G u v p * G u v p' =
        f p.2 p.1 * f p'.2 p'.1 *
          Part2.signZ2 (tr (u * (p.2 + p'.2) + v * (p.1 + p'.1))) := by
    intro u v p p'
    dsimp only [G]
    have hs : Part2.signZ2 (tr (u * p.2 + v * p.1)) *
        Part2.signZ2 (tr (u * p'.2 + v * p'.1)) =
        Part2.signZ2 (tr (u * (p.2 + p'.2) + v * (p.1 + p'.1))) := by
      have hlin : (u * p.2 + v * p.1) + (u * p'.2 + v * p'.1) =
          u * (p.2 + p'.2) + v * (p.1 + p'.1) := by ring
      rw [← Part2.signZ2_add, ← map_add, hlin]
    calc f p.2 p.1 * Part2.signZ2 (tr (u * p.2 + v * p.1)) *
            (f p'.2 p'.1 * Part2.signZ2 (tr (u * p'.2 + v * p'.1)))
        = f p.2 p.1 * f p'.2 p'.1 *
            (Part2.signZ2 (tr (u * p.2 + v * p.1)) *
              Part2.signZ2 (tr (u * p'.2 + v * p'.1))) := by ring
      _ = f p.2 p.1 * f p'.2 p'.1 *
            Part2.signZ2 (tr (u * (p.2 + p'.2) + v * (p.1 + p'.1))) := by rw [hs]
  have hinner : ∀ p p' : E × E,
      (∑ u : E, ∑ v : E, G u v p * G u v p') =
        f p.2 p.1 * f p'.2 p'.1 *
          ((if p.2 + p'.2 = 0 then (Fintype.card E : ℤ) else 0) *
            (if p.1 + p'.1 = 0 then (Fintype.card E : ℤ) else 0)) := by
    intro p p'
    simp_rw [hprod]
    have hsp : ∀ u v : E,
        f p.2 p.1 * f p'.2 p'.1 *
            Part2.signZ2 (tr (u * (p.2 + p'.2) + v * (p.1 + p'.1))) =
          (f p.2 p.1 * f p'.2 p'.1) *
            (Part2.signZ2 (tr (u * (p.2 + p'.2))) *
              Part2.signZ2 (tr (v * (p.1 + p'.1)))) := by
      intro u v
      rw [← Part2.signZ2_add, ← map_add]
    simp_rw [hsp]
    have hin : ∀ u : E, (∑ v : E, (f p.2 p.1 * f p'.2 p'.1) *
        (Part2.signZ2 (tr (u * (p.2 + p'.2))) *
          Part2.signZ2 (tr (v * (p.1 + p'.1))))) =
        (f p.2 p.1 * f p'.2 p'.1) * Part2.signZ2 (tr (u * (p.2 + p'.2))) *
          ∑ v : E, Part2.signZ2 (tr (v * (p.1 + p'.1))) := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => by ring)
    simp_rw [hin]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hA : (∑ u : E, Part2.signZ2 (tr (u * (p.2 + p'.2)))) =
        if p.2 + p'.2 = 0 then (Fintype.card E : ℤ) else 0 := by
      have hcomm : (∑ u : E, Part2.signZ2 (tr (u * (p.2 + p'.2)))) =
          ∑ u : E, Part2.signZ2 (tr ((p.2 + p'.2) * u)) :=
        Finset.sum_congr rfl (fun u _ => by rw [mul_comm])
      rw [hcomm]
      exact Part2.sum_signZ2_mul tr htr_ne (p.2 + p'.2)
    have hB : (∑ v : E, Part2.signZ2 (tr (v * (p.1 + p'.1)))) =
        if p.1 + p'.1 = 0 then (Fintype.card E : ℤ) else 0 := by
      have hcomm : (∑ v : E, Part2.signZ2 (tr (v * (p.1 + p'.1)))) =
          ∑ v : E, Part2.signZ2 (tr ((p.1 + p'.1) * v)) :=
        Finset.sum_congr rfl (fun v _ => by rw [mul_comm])
      rw [hcomm]
      exact Part2.sum_signZ2_mul tr htr_ne (p.1 + p'.1)
    rw [hA, hB]
    ring
  have hite : ∀ p p' : E × E,
      (if p.2 + p'.2 = 0 then (Fintype.card E : ℤ) else 0) *
        (if p.1 + p'.1 = 0 then (Fintype.card E : ℤ) else 0) =
      if p = p' then (Fintype.card E : ℤ) * (Fintype.card E : ℤ) else 0 := by
    intro p p'
    by_cases h : p = p'
    · subst h
      simp [CharTwo.add_self_eq_zero]
    · simp only [h, ↓reduceIte]
      by_cases h1 : p.2 + p'.2 = 0
      · have h2 : p.1 + p'.1 ≠ 0 := by
          intro h2'
          apply h
          exact Prod.ext ((add_eq_zero_iff_eq _ _).mp h2') ((add_eq_zero_iff_eq _ _).mp h1)
        simp [h2]
      · simp [h1]
  have htot : (∑ u : E, ∑ v : E, ∑ p : E × E, ∑ p' : E × E, G u v p * G u v p') =
      ∑ p : E × E, ∑ p' : E × E, (∑ u : E, ∑ v : E, G u v p * G u v p') := by
    calc (∑ u : E, ∑ v : E, ∑ p : E × E, ∑ p' : E × E, G u v p * G u v p')
        = ∑ u : E, ∑ p : E × E, ∑ v : E, ∑ p' : E × E, G u v p * G u v p' := by
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
      _ = ∑ p : E × E, ∑ u : E, ∑ v : E, ∑ p' : E × E, G u v p * G u v p' :=
            Finset.sum_comm
      _ = ∑ p : E × E, ∑ u : E, ∑ p' : E × E, ∑ v : E, G u v p * G u v p' := by
            refine Finset.sum_congr rfl (fun p _ =>
              Finset.sum_congr rfl (fun u _ => Finset.sum_comm))
      _ = ∑ p : E × E, ∑ p' : E × E, ∑ u : E, ∑ v : E, G u v p * G u v p' := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_comm)
  have hcollapse : ∀ p : E × E,
      (∑ p' : E × E, f p.2 p.1 * f p'.2 p'.1 *
        (if p = p' then (Fintype.card E : ℤ) * (Fintype.card E : ℤ) else 0)) =
        f p.2 p.1 * f p.2 p.1 * ((Fintype.card E : ℤ) * (Fintype.card E : ℤ)) := by
    intro p
    have h1 : (∑ p' : E × E, f p.2 p.1 * f p'.2 p'.1 *
        (if p = p' then (Fintype.card E : ℤ) * (Fintype.card E : ℤ) else 0)) =
        ∑ p' : E × E, (if p = p' then
          f p.2 p.1 * f p'.2 p'.1 * ((Fintype.card E : ℤ) * (Fintype.card E : ℤ)) else 0) := by
      refine Finset.sum_congr rfl (fun p' _ => ?_)
      split_ifs <;> ring
    rw [h1, Finset.sum_ite_eq]
    simp
  have hfinal : (∑ p : E × E, f p.2 p.1 * f p.2 p.1 *
      ((Fintype.card E : ℤ) * (Fintype.card E : ℤ))) =
      (Fintype.card E : ℤ) ^ 2 * ∑ b : E, ∑ a : E, (f a b) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => by ring)
  simp_rw [hW, hsq]
  rw [htot]
  simp_rw [hinner, hite, hcollapse]
  rw [hfinal]

theorem sum_localChi_sq {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (σ D η : E) (hη : η ≠ 0) :
    (∑ b : E, ∑ a : E, (Part2.localChi tr σ D η a b) ^ 2) =
      (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 2) := by
  have hpt : ∀ a b : E, (Part2.localChi tr σ D η a b) ^ 2 =
      if (a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b = η) then (0 : ℤ) else 1 := by
    intro a b
    unfold Part2.localChi
    dsimp only
    split_ifs
    · ring
    · rw [sq, Part2.signZ2_mul_self]
  simp_rw [hpt]
  have hin : ∀ b : E,
      (∑ a : E, if (a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b = η) then (0 : ℤ) else 1) =
        (Fintype.card E : ℤ) - 2 := by
    intro b
    set c : E := σ ^ 2 * b
    have hset : (Finset.univ.filter (fun a : E => a + c = 0 ∨ a + c = η)) = {c, η + c} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · left; exact (add_eq_zero_iff_eq a c).mp h
        · right
          calc a = (a + c) + c := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = η + c := by rw [h]
      · rintro (rfl | rfl)
        · left; exact CharTwo.add_self_eq_zero c
        · right; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hne : c ≠ η + c := by
      intro h
      apply hη
      calc η = (η + c) + c := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = c + c := by rw [← h]
        _ = 0 := CharTwo.add_self_eq_zero c
    have hsum : (∑ a : E, if (a + c = 0 ∨ a + c = η) then (0 : ℤ) else 1) =
        ((Finset.univ.filter (fun a : E => ¬ (a + c = 0 ∨ a + c = η))).card : ℤ) := by
      have h1 : (∑ a : E, if (a + c = 0 ∨ a + c = η) then (0 : ℤ) else 1) =
          ∑ a : E, (if ¬ (a + c = 0 ∨ a + c = η) then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases h : a + c = 0 ∨ a + c = η <;> simp [h]
      rw [h1, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun a : E => ¬ (a + c = 0 ∨ a + c = η))).card =
        Fintype.card E - 2 := by
      have htot := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun a : E => a + c = 0 ∨ a + c = η)
      rw [hset, Finset.card_pair hne, Finset.card_univ] at htot
      omega
    rw [hsum, hcard]
    have h2 : 2 ≤ Fintype.card E := by
      have := Fintype.one_lt_card (α := E)
      omega
    omega
  simp_rw [hin]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem local_walsh_half_space_annihilation {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (htr_ne : ∃ z : E, tr z ≠ 0) (σ D η u v : E) (hD : D ≠ 0) (hη : η ≠ 0)
    (hu : tr (η * u) = 1) :
    Part2.walsh2D tr σ D η u v = 0 :=
  Part2.exact_2d_walsh_trace_one_vanish tr htr_sq htr_ne σ D η u v hD hη hu

theorem local_walsh_abs_le_four_card {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (htr_ne : ∃ z : E, tr z ≠ 0) (σ D η u v : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    |Part2.walsh2D tr σ D η u v| ≤ 4 * (Fintype.card E : ℤ) :=
  Part2.exact_2d_walsh_abs_le_four_card tr htr_sq htr_ne σ D η u v hD hη

theorem local_walsh_parseval {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_ne : ∃ z : E, tr z ≠ 0) (σ D η : E) (hη : η ≠ 0) :
    (∑ p : E × E, (Part2.walsh2D tr σ D η p.1 p.2) ^ 2) =
      (Fintype.card E : ℤ) ^ 2 * ((Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 2)) := by
  have h := walsh2D_parseval tr htr_ne (fun a b => Part2.localChi tr σ D η a b)
  have hW : ∀ u v : E, Part2.walsh2D tr σ D η u v =
      ∑ b : E, ∑ a : E, Part2.localChi tr σ D η a b * Part2.signZ2 (tr (u * a + v * b)) :=
    fun _ _ => rfl
  have hl : (∑ p : E × E, (Part2.walsh2D tr σ D η p.1 p.2) ^ 2) =
      ∑ u : E, ∑ v : E, (Part2.walsh2D tr σ D η u v) ^ 2 := by
    rw [Fintype.sum_prod_type]
  rw [hl]
  simp_rw [hW]
  rw [h, sum_localChi_sq tr σ D η hη]

theorem local_l1_two_thirds {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (htr_ne : ∃ z : E, tr z ≠ 0) (σ D η : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ) / (Fintype.card E : ℝ)) /
      (Fintype.card E : ℝ) ^ 2 ≤ (2 / 3 : ℝ) := by
  let N : E → E → ℕ := fun u v =>
    (Finset.univ.filter (fun t : E =>
      Part2.walshCubic σ D η u v t ^ 2 + Part2.walshCubic σ D η u v t = η * u)).card
  let g : E × E → ℤ := fun p => if tr (η * p.1) = 0 then (N p.1 p.2 : ℤ) - 2 else 0
  let S : Finset (E × E) := Finset.univ.filter (fun p => tr (η * p.1) = 0)

  have habs : ∀ p : E × E,
      |Part2.walsh2D tr σ D η p.1 p.2| = (Fintype.card E : ℤ) * |g p| := by
    intro p
    rcases p with ⟨u, v⟩
    by_cases h : tr (η * u) = 0
    · have hg : g (u, v) = (N u v : ℤ) - 2 := by simp [g, h]
      have hW := Part2.exact_2d_walsh_master_identity tr htr_sq htr_ne σ D η u v hD hη
      dsimp only at hW
      rw [hW, h, Part2.signZ2_zero, hg, abs_mul, Part2.abs_signZ2, one_mul]
      have hring : (Fintype.card E : ℤ) * (N u v : ℤ) - (Fintype.card E : ℤ) * (1 + 1) =
          (Fintype.card E : ℤ) * ((N u v : ℤ) - 2) := by ring
      rw [hring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    · have h1' : tr (η * u) = 1 := (zmod2_dichotomy (tr (η * u))).resolve_left h
      have hW := Part2.exact_2d_walsh_trace_one_vanish tr htr_sq htr_ne σ D η u v hD hη h1'
      have hg : g (u, v) = 0 := by simp [g, h]
      rw [hW, hg, abs_zero, mul_zero]

  have hsupp : ∀ p : E × E, p ∉ S → g p = 0 := by
    intro p hp
    have h : tr (η * p.1) ≠ 0 := by
      intro h0
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    simp [g, h]

  have hAcard : 2 * (Finset.univ.filter (fun u : E => tr (η * u) = 0)).card = Fintype.card E := by
    set A := Finset.univ.filter (fun u : E => tr (η * u) = 0)
    set B := Finset.univ.filter (fun u : E => ¬ (tr (η * u) = 0))
    have htot : A.card + B.card = Fintype.card E := by
      have h := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun u : E => tr (η * u) = 0)
      rw [Finset.card_univ] at h
      exact h
    have hsign : (A.card : ℤ) = (B.card : ℤ) := by
      have hsum0 : (∑ u : E, Part2.signZ2 (tr (η * u))) = 0 := by
        rw [Part2.sum_signZ2_mul tr htr_ne η]
        simp [hη]
      have hsp : (∑ u : E, Part2.signZ2 (tr (η * u))) =
          (∑ u : E, (if tr (η * u) = 0 then (1 : ℤ) else 0)) +
            (∑ u : E, (if ¬ (tr (η * u) = 0) then (-1 : ℤ) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        unfold Part2.signZ2
        by_cases h : tr (η * u) = 0 <;> simp [h]
      have hA' : (∑ u : E, (if tr (η * u) = 0 then (1 : ℤ) else 0)) = (A.card : ℤ) := by
        rw [Finset.sum_boole]
      have hB' : (∑ u : E, (if ¬ (tr (η * u) = 0) then (-1 : ℤ) else 0)) = -(B.card : ℤ) := by
        have h1 : (∑ u : E, (if ¬ (tr (η * u) = 0) then (-1 : ℤ) else 0)) =
            -∑ u : E, (if ¬ (tr (η * u) = 0) then (1 : ℤ) else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          split_ifs <;> ring
        rw [h1, Finset.sum_boole]
      rw [hsp, hA', hB'] at hsum0
      linarith
    have hAB : A.card = B.card := Int.ofNat.inj hsign
    omega
  have hScard : S.card = (Finset.univ.filter (fun u : E => tr (η * u) = 0)).card *
      Fintype.card E := by
    have hS : S = (Finset.univ.filter (fun u : E => tr (η * u) = 0)).product Finset.univ := by
      ext p
      simp [S]
    have hcard := Finset.card_product
      (Finset.univ.filter (fun u : E => tr (η * u) = 0)) (Finset.univ : Finset E)
    rw [Finset.card_univ] at hcard
    rw [hS]
    exact hcard
  have hhalf : 2 * S.card ≤ Fintype.card (E × E) := by
    rw [Fintype.card_prod, hScard]
    calc 2 * ((Finset.univ.filter (fun u : E => tr (η * u) = 0)).card * Fintype.card E)
        = (2 * (Finset.univ.filter (fun u : E => tr (η * u) = 0)).card) * Fintype.card E := by ring
      _ = Fintype.card E * Fintype.card E := by rw [hAcard]
      _ ≤ Fintype.card E * Fintype.card E := le_refl _

  have hpars := local_walsh_parseval tr htr_ne σ D η hη
  have hgsq : (∑ p : E × E, (g p) ^ 2) =
      (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 2) := by
    have h1 : (∑ p : E × E, (Part2.walsh2D tr σ D η p.1 p.2) ^ 2) =
        (Fintype.card E : ℤ) ^ 2 * ∑ p : E × E, (g p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hsq : (Part2.walsh2D tr σ D η p.1 p.2) ^ 2 =
          ((Fintype.card E : ℤ) * |g p|) ^ 2 := by rw [← habs p, sq_abs]
      rw [hsq, mul_pow, sq_abs]
    rw [h1] at hpars
    have hq0 : (Fintype.card E : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact mul_left_cancel₀ (pow_ne_zero 2 hq0) hpars

  have hint : 3 * ∑ p : E × E, |g p| ≤
      (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 2) +
        (Fintype.card E : ℤ) * (Fintype.card E : ℤ) := by
    have h := Part4.half_space_integrality_two_thirds_bound S g hsupp hhalf
    rw [hgsq, Fintype.card_prod] at h
    push_cast at h
    exact h

  have hsumW : (∑ p : E × E, |Part2.walsh2D tr σ D η p.1 p.2|) =
      (Fintype.card E : ℤ) * ∑ p : E × E, |g p| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => habs p)
  have h3 : 3 * (∑ p : E × E, |Part2.walsh2D tr σ D η p.1 p.2|) ≤
      2 * (Fintype.card E : ℤ) ^ 3 := by
    have hmul : 3 * ((Fintype.card E : ℤ) * ∑ p : E × E, |g p|) =
        (Fintype.card E : ℤ) * (3 * ∑ p : E × E, |g p|) := by ring
    have hqnn : (0 : ℤ) ≤ (Fintype.card E : ℤ) := Nat.cast_nonneg _
    have hstep : (Fintype.card E : ℤ) * (3 * ∑ p : E × E, |g p|) ≤
        (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 2) +
          (Fintype.card E : ℤ) * (Fintype.card E : ℤ)) :=
      mul_le_mul_of_nonneg_left hint hqnn
    have hq3 : (Fintype.card E : ℤ) *
        ((Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 2) +
          (Fintype.card E : ℤ) * (Fintype.card E : ℤ)) ≤ 2 * (Fintype.card E : ℤ) ^ 3 := by
      have hdiff : 2 * (Fintype.card E : ℤ) ^ 3 -
          (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 2) +
            (Fintype.card E : ℤ) * (Fintype.card E : ℤ)) =
          (Fintype.card E : ℤ) ^ 2 * 2 := by ring
      have hnn : (0 : ℤ) ≤ (Fintype.card E : ℤ) ^ 2 * 2 := by positivity
      linarith
    rw [hsumW, hmul]
    linarith

  have hgoal : (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ) / (Fintype.card E : ℝ)) /
      (Fintype.card E : ℝ) ^ 2 =
      (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ)) / (Fintype.card E : ℝ) ^ 3 := by
    have h1 : (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ) / (Fintype.card E : ℝ)) =
        (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ)) / (Fintype.card E : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
    rw [h1, div_div]
    congr 1
    ring
  rw [hgoal]
  have hcast : (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ)) =
      ((∑ p : E × E, |(Part2.walsh2D tr σ D η p.1 p.2)| : ℤ) : ℝ) := by
    simp [Int.cast_sum]
  rw [hcast]
  have hpos : (0 : ℝ) < (Fintype.card E : ℝ) ^ 3 := by
    have : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [div_le_iff₀ hpos]
  have h3r : (3 : ℝ) * ((∑ p : E × E, |(Part2.walsh2D tr σ D η p.1 p.2)| : ℤ) : ℝ) ≤
      2 * (Fintype.card E : ℝ) ^ 3 := by
    have hcast2 : ((3 * (∑ p : E × E, |(Part2.walsh2D tr σ D η p.1 p.2)| : ℤ) : ℤ) : ℝ) ≤
        ((2 * (Fintype.card E : ℤ) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at hcast2
    linarith
  linarith

end LocalL1

section SimplePrime

open scoped Classical

theorem double_frob_simple_prime_pure_cube
    {P F₁ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (A B : (ZMod 2)[X])
    (hu : AdjoinRoot.mk P A + (sigmaRoot P) ^ 2 * AdjoinRoot.mk P B ≠ 0) :
    trE P hP
      ((AdjoinRoot.mk P B) ^ 3 / ((dLocal P F₁) ^ 2 *
          (AdjoinRoot.mk P A + (sigmaRoot P) ^ 2 * AdjoinRoot.mk P B)) +
        (sigmaRoot P) ^ 2 * AdjoinRoot.mk P B /
          (AdjoinRoot.mk P A + (sigmaRoot P) ^ 2 * AdjoinRoot.mk P B) +
        ((sigmaRoot P) ^ 2 * (AdjoinRoot.mk P B) ^ 4 +
          (sigmaRoot P) ^ 6 * (dLocal P F₁) ^ 4) /
          ((dLocal P F₁) ^ 2 *
            (AdjoinRoot.mk P A + (sigmaRoot P) ^ 2 * AdjoinRoot.mk P B) ^ 2)) =
      trE P hP
        ((AdjoinRoot.mk P B + sigmaRoot P * dLocal P F₁) ^ 3 /
          ((dLocal P F₁) ^ 2 *
            (AdjoinRoot.mk P A + (sigmaRoot P) ^ 2 * AdjoinRoot.mk P B))) :=
  double_frob_simple_prime_pure_cube_trace P hP (Irreducible.natDegree_pos hIrr)
    (sigmaRoot P) (AdjoinRoot.mk P B) (dLocal P F₁)
    (AdjoinRoot.mk P A + (sigmaRoot P) ^ 2 * AdjoinRoot.mk P B) hu
    (dLocal_ne_zero P F₁ hP1 hP2)

theorem double_frob_simple_prime_half_space_annihilation
    {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (u v : AdjoinRoot P)
    (hu : trE P hP (etaLocal P h₀ * u) = 1) :
    walshChiLocal P hP F₁ h₀ (u, v) = 0 :=
  local_walsh_half_space_annihilation (trE P hP) (trE_sq hP (Irreducible.natDegree_pos hIrr))
    (trE_ne_zero hP (Irreducible.natDegree_pos hIrr) hIrr)
    (sigmaRoot P) (dLocal P F₁) (etaLocal P h₀) u v (dLocal_ne_zero P F₁ hP1 hP2)
    (etaLocal_ne_zero P h₀ hh0) hu

theorem double_frob_simple_prime_local_linf
    {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (u v : AdjoinRoot P) :
    |walshChiLocal P hP F₁ h₀ (u, v)| ≤ 4 * (Fintype.card (AdjoinRoot P) : ℤ) :=
  local_walsh_abs_le_four_card (trE P hP) (trE_sq hP (Irreducible.natDegree_pos hIrr))
    (trE_ne_zero hP (Irreducible.natDegree_pos hIrr) hIrr)
    (sigmaRoot P) (dLocal P F₁) (etaLocal P h₀) u v (dLocal_ne_zero P F₁ hP1 hP2)
    (etaLocal_ne_zero P h₀ hh0)

theorem double_frob_simple_prime_local_parseval
    {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (∑ p : AdjoinRoot P × AdjoinRoot P, (walshChiLocal P hP F₁ h₀ p) ^ 2) =
      (Fintype.card (AdjoinRoot P) : ℤ) ^ 2 *
        ((Fintype.card (AdjoinRoot P) : ℤ) *
          ((Fintype.card (AdjoinRoot P) : ℤ) - 2)) :=
  local_walsh_parseval (trE P hP) (trE_ne_zero hP (Irreducible.natDegree_pos hIrr) hIrr)
    (sigmaRoot P) (dLocal P F₁) (etaLocal P h₀) (etaLocal_ne_zero P h₀ hh0)

theorem double_frob_simple_prime_local_l1_two_thirds
    {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|(walshChiLocal P hP F₁ h₀ p)| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (2 / 3 : ℝ) :=
  local_l1_two_thirds (trE P hP) (trE_sq hP (Irreducible.natDegree_pos hIrr))
    (trE_ne_zero hP (Irreducible.natDegree_pos hIrr) hIrr)
    (sigmaRoot P) (dLocal P F₁) (etaLocal P h₀) (dLocal_ne_zero P F₁ hP1 hP2)
    (etaLocal_ne_zero P h₀ hh0)

end SimplePrime

section PhaseArithmetic

theorem euler_factor_prod_eq_one_iff (a b : ZMod 2) :
    (if a = 0 then (1 : ZMod 8) else 5) * (if b = 0 then (1 : ZMod 8) else 5) = 1 ↔
      a + b = 0 := by
  rcases zmod2_dichotomy a with rfl | rfl <;> rcases zmod2_dichotomy b with rfl | rfl <;> decide

theorem euler_factor_prod_eq (a b : ZMod 2) :
    (if a = 0 then (1 : ZMod 8) else 5) * (if b = 0 then (1 : ZMod 8) else 5) =
      if a + b = 0 then 1 else 5 := by
  rcases zmod2_dichotomy a with rfl | rfl <;> rcases zmod2_dichotomy b with rfl | rfl <;> decide

theorem phase_sign_of_euler_factors (a b : ZMod 2) :
    (if (if a = 0 then (1 : ZMod 8) else 5) * (if b = 0 then (1 : ZMod 8) else 5) = 1
      then (1 : ℤ) else -1) =
      if a + b = 0 then 1 else -1 := by
  rcases zmod2_dichotomy a with rfl | rfl <;> rcases zmod2_dichotomy b with rfl | rfl <;> decide

end PhaseArithmetic

end Char2Chowla.Part17b
