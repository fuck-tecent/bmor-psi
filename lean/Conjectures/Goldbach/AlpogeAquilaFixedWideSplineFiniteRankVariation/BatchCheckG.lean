import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.BatchCheck
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.NodeTicksG

section

namespace AquilaSpline
namespace FiniteWideG

open KernelCert NodeCert

theorem span_column_bound_G {a : ℕ} {f : ℤ → ℤ} (ha : a ≤ 5) (hf : ∀ d, |f d| ≤ 2 ^ 128) :
    2 * |spanSumG (fun d ↦ d ^ a * f d)| ≤ (2 : ℤ) ^ 256 - 2 := by
  have hn := span_list_bound spanPairsG ha hf
  exact (mul_le_mul_of_nonneg_left hn (by decide : (0 : ℤ) ≤ 2)).trans (by decide +kernel)

theorem pack_span_G (B : ℤ) (n : ℕ) (g : ℤ → ℕ → ℤ) :
    Packed.pack B n (fun j ↦ spanSumG (fun d ↦ g d j)) =
      spanSumG (fun d ↦ Packed.pack B n (g d)) :=
  pack_span_list B n spanPairsG g

def coeffAtG (p a : ℕ) (v y : ℤ) : ℤ :=
  spanSumG (fun d ↦ d ^ a * cumMoment (cutCount (d * 4194304 - v) y) p)

def laneColumnG (W : ℕ → ℤ → ℕ → ℤ) (n p a : ℕ) (v y e : ℤ) : ℤ :=
  spanSumG (fun d ↦ d ^ a * stepWindowWith W p (d * 4194304 - v) y e n)

theorem span_pack_swap_G (a n : ℕ) (F : ℤ → ℕ → ℤ) :
    spanSumG (fun d ↦ d ^ a * Packed.pack laneBase n (F d)) =
      Packed.pack laneBase n (fun r ↦ spanSumG (fun d ↦ d ^ a * F d r)) := by
  rw [pack_span_G]
  congr 1
  funext d
  rw [Packed.pack_mul]

theorem laneColumnG_digit (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    {n p a r : ℕ} (hn : n ≤ 33) (hp : p < 6) (ha : a ≤ 5) (hr : r < n)
    (v : ℤ) {y e : ℤ} (hy : 0 < y) (he : 0 ≤ e) (hE : 32 * e ≤ y) :
    Packed.centeredDigit laneBase (laneColumnG W n p a v y e) r = coeffAtG p a (v + (y + e) * r) y := by
  unfold laneColumnG
  simp_rw [stepWindow_correct W hW hp hn _ hy he hE]
  rw [span_pack_swap_G, Packed.centeredDigit_pack (by decide : 1 < laneBase) hr]
  · unfold coeffAtG
    congr 1
    funext d
    rw [show d * 4194304 - v - (y + e) * r = d * 4194304 - (v + (y + e) * r) by ring]
  · intro i _
    exact span_column_bound_G ha (fun _ ↦ cumMoment_bound _ hp)

theorem fiveField_column_G (l t : ℤ) (hy : 0 < 2 * (l / 16)) :
    fiveField (2 * t) (2 * (l / 16)) (fun p a ↦ coeffAtG p a (2 * t) (2 * (l / 16))) = fastSpecG 5 l t := by
  unfold fastSpecG fiveField Fit.evalFive coeffAtG
  simp_rw [spanSumG_pairs, fastTerm_five _ hy]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [momentPoly, OfNat.ofNat_ne_one, ite_false, Fit.evalFive]
  norm_num
  ring

def rowOfColsG (W : ℕ → ℤ → ℕ → ℤ) (n p : ℕ) (v y e : ℤ) : SixCols :=
  foldColumns (fun d ↦ stepWindowWith W p (d * 4194304 - v) y e n) spanPairsG sixZero

theorem rowOfColsG_component (W : ℕ → ℤ → ℕ → ℤ) (n p : ℕ) (v y e : ℤ) {a : ℕ} (ha : a < 6) :
    (rowOfColsG W n p v y e).component a = laneColumnG W n p a v y e := by
  rw [rowOfColsG, foldColumns_component _ _ _ ha, sixZero_component ha, zero_add]
  rfl

def withColumnsG {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ)
    (F : (ℕ → ℕ → ℤ) → α) : α :=
  let R := fun p ↦ rowOfColsG W n p v y e
  forceSix (R 0) (fun a ↦ forceSix (R 1) (fun b ↦ forceSix (R 2) (fun c ↦
  forceSix (R 3) (fun d ↦ forceSix (R 4) (fun e ↦ forceSix (R 5) (fun f ↦
  F (fun p ↦ (selectCols a b c d e f p).component)))))))

def actualColsG (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ) (p a : ℕ) : ℤ :=
  (rowOfColsG W n (min p 5) v y e).component a

theorem withColumnsG_eq {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (n : ℕ) (v y e : ℤ)
    (F : (ℕ → ℕ → ℤ) → α) : withColumnsG W n v y e F = F (actualColsG W n v y e) := by
  simp only [withColumnsG, forceSix_eq]
  apply congrArg F
  funext p a
  by_cases hp : p < 5
  · interval_cases p <;> rfl
  · have hy : min p 5 = 5 := min_eq_right (by omega)
    unfold actualColsG
    rw [hy]
    obtain ⟨m, hm⟩ : ∃ m : ℕ, p = m + 5 := ⟨p - 5, by omega⟩
    subst p
    rfl

theorem actualColsG_digit (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    {n p a r : ℕ} (hn : n ≤ 33) (hp : p < 6) (ha : a ≤ 5) (hr : r < n)
    (v : ℤ) {y e : ℤ} (hy : 0 < y) (he : 0 ≤ e) (hE : 32 * e ≤ y) :
    Packed.centeredDigit laneBase (actualColsG W n v y e p a) r = coeffAtG p a (v + (y + e) * r) y := by
  rw [actualColsG, min_eq_left (by omega), rowOfColsG_component _ _ _ _ _ _ (by omega)]
  exact laneColumnG_digit W hW hn hp ha hr v hy he hE

def ofColumnsG (s y : ℤ) (E O : ℕ → ℕ → ℤ) (j : ℕ) : ℤ :=
  let A := if HMod.hMod j 2 = 0 then E else O
  fiveField (2 * (s * j)) y (fun p a ↦ Packed.centeredDigit laneBase (A p a) (j / 2))

def withGramSideG {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (l S : ℤ) (F : (ℕ → ℤ) → α) : α :=
  let s := S / 32
  let y := 2 * (l / 16)
  let e := 4 * s - y
  withColumnsG W 33 0 y e (fun E ↦ withColumnsG W 32 (2 * s) y e (fun O ↦
    listValues (ofColumnsG s y E O) (fun L ↦ F (fun j ↦ L[j]?.getD 0)) 65 []))

def sideFitsG (l S : ℤ) : Prop :=
  0 < 2 * (l / 16) ∧ 0 ≤ 4 * (S / 32) - 2 * (l / 16) ∧
    32 * (4 * (S / 32) - 2 * (l / 16)) ≤ 2 * (l / 16)

theorem ofColumnsG_eval (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) (l s : ℤ)
    {y e : ℤ} (hy' : y = 2 * (l / 16)) (he' : e = 4 * s - y) (hy : 0 < y) (he : 0 ≤ e)
    (hE : 32 * e ≤ y) {j : ℕ} (hj : j < 65) :
    ofColumnsG s y (actualColsG W 33 0 y e) (actualColsG W 32 (2 * s) y e) j =
      fastSpecG 5 l (s * j) := by
  unfold ofColumnsG
  rw [← fiveField_column_G _ _ (hy' ▸ hy)]
  rw [← hy']
  apply fiveField_congr
  intro p a hpa
  have hp : p < 6 := by omega
  have ha : a ≤ 5 := by omega
  have hpar := Nat.mod_add_div j 2
  have hrem := Nat.mod_lt j (by decide : 0 < 2)
  by_cases hb : HMod.hMod j 2 = 0
  · rw [if_pos hb, actualColsG_digit W hW (by decide : 33 ≤ 33) hp ha (by omega) _ hy he hE]
    have hd : (j : ℤ) = 2 * (j / 2 : ℕ) := by exact_mod_cast (show j = 2 * (j / 2) by omega)
    rw [show 0 + (y + e) * (j / 2 : ℕ) = 2 * (s * (j : ℤ)) by rw [he', hd]; ring]
  · rw [if_neg hb, actualColsG_digit W hW (by decide : 32 ≤ 33) hp ha (by omega) _ hy he hE]
    have hd : (j : ℤ) = 2 * (j / 2 : ℕ) + 1 := by exact_mod_cast (show j = 2 * (j / 2) + 1 by omega)
    rw [show 2 * s + (y + e) * (j / 2 : ℕ) = 2 * (s * (j : ℤ)) by rw [he', hd]; ring]

theorem withGramSideG_eq {α : Type*} (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W)
    (l S : ℤ) (hf : sideFitsG l S) (F : (ℕ → ℤ) → α) :
    withGramSideG W l S F = F (fun j ↦ if j < 65 then fastSpecG 5 l ((S / 32) * j) else 0) := by
  obtain ⟨hy, he, hE⟩ := hf
  simp only [withGramSideG, withColumnsG_eq, listValues_eq, List.append_nil]
  apply congrArg F
  funext j
  by_cases h : j < 65
  · rw [if_pos h, List.getElem?_eq_getElem (by simpa using h), Option.getD_some, List.getElem_map,
      List.getElem_range]
    exact ofColumnsG_eval W hW _ _ rfl rfl hy he hE h
  · rw [if_neg h, List.getElem?_eq_none (by simpa using (le_of_not_gt h)), Option.getD_none]

noncomputable def batchFieldG (K : ℕ → ℤ) (l h S : ℤ) (cap j : ℕ) : ℕ :=
  let v := sampleV S j
  sizeTickG l h S v 2 (sampleTickG 5 l S v 2 false) (sampleTickG 1 l S v 2 false)
    (rootTick (combGram K j) (rawNormDenG 5 true)) cap

noncomputable def batchSideG (W : ℕ → ℤ → ℕ → ℤ) (l h S : ℤ) : ℕ :=
  withGramSideG W l S (fun K ↦ forceNat (capTickG l) (fun cap ↦
    hatTick (fun j ↦ batchFieldG K l h S cap j)))

theorem batch_comb_G {l S : ℤ} (hd : 32 ∣ S) {j : ℕ} (hj : j < 33) :
    combGram (fun i ↦ if i < 65 then fastSpecG 5 l (S / 32 * i) else 0) j =
      rawNormNumG 5 l S (sampleV S j) 2 true := by
  have h := Int.ediv_mul_cancel hd
  have hj0 : j ≤ 32 := by omega
  let K := fun i : ℕ ↦ if i < 65 then fastSpecG 5 l (S / 32 * i) else 0
  have hK (i : ℕ) (hi : i < 65) : K i = fastSpecG 5 l (S / 32 * i) := if_pos hi
  change combGram K j = 4 * (fastSpecG 5 l 0 - fastSpecG 5 l (sampleV S j) - fastSpecG 5 l S) +
    2 * (fastSpecG 5 l (S - sampleV S j) + fastSpecG 5 l (S + sampleV S j))
  have hm : S / 32 * ((32 - j : ℕ) : ℤ) = S - sampleV S j := by
    rw [Nat.cast_sub hj0, sampleV_distribute hd, mul_sub]
    norm_num
    rw [h]
  have hp : S / 32 * ((32 + j : ℕ) : ℤ) = S + sampleV S j := by
    rw [Nat.cast_add, sampleV_distribute hd, mul_add]
    norm_num
    rw [h]
  rw [combGram, hK 0 (by decide), hK j (by omega), hK 32 (by decide), hK (32 - j) (by omega),
    hK (32 + j) (by omega), hm, hp, sampleV_distribute hd]
  simp only [Nat.cast_zero, mul_zero, Nat.cast_ofNat, h]

theorem batchSideG_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {l h S : ℤ}
    (hf : sideFitsG l S) (hd : 32 ∣ S) : batchSideG W l h S = sideTickG l h S := by
  rw [batchSideG, withGramSideG_eq W hW _ _ hf, forceNat_eq, sideTickG, hatTick, hatTick]
  apply congrArg (fun a ↦ ceilDiv a normUnit)
  apply Finset.sum_congr rfl
  intro j hj
  unfold batchFieldG fieldTickG
  have hg := batch_comb_G (l := l) hd (Finset.mem_range.mp hj)
  rw [hg]
  rfl

def rowFitsCheckG (k : ℕ) : Prop :=
  sideFitsG (gridInt k) (gridInt k) ∧ sideFitsG (gridInt k) (gridInt (k + 1))

instance rowFitsDecG (k : ℕ) : Decidable (rowFitsCheckG k) := by
  unfold rowFitsCheckG sideFitsG; infer_instance

theorem rowFitsG_all : ∀ k : Fin 456, rowFitsCheckG k.val := by decide +kernel

theorem batchLeftG_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {k : ℕ} (hk : k < 456) :
    batchSideG W (gridInt k) (gridInt (k + 1)) (gridInt k) = calcLeftG k :=
  batchSideG_eq W hW (rowFitsG_all ⟨k, hk⟩).1 (gridInt_dvd k)

theorem batchRightG_eq (W : ℕ → ℤ → ℕ → ℤ) (hW : windowValid W) {k : ℕ} (hk : k < 456) :
    batchSideG W (gridInt k) (gridInt (k + 1)) (gridInt (k + 1)) = calcRightG k :=
  batchSideG_eq W hW (rowFitsG_all ⟨k, hk⟩).2 (gridInt_dvd (k + 1))

noncomputable def sidePairTestG (k : ℕ) : Bool :=
  decide (batchSideG packedMomentWindow (gridInt k) (gridInt (k + 1)) (gridInt k) ≤ leftTickG k) &&
    decide (batchSideG packedMomentWindow (gridInt k) (gridInt (k + 1)) (gridInt (k + 1)) ≤ rightTickG k)

theorem sidePairG_true {k : ℕ} (hk : k < 456) (hi : sidePairTestG k = true) :
    calcLeftG k ≤ leftTickG k ∧ calcRightG k ≤ rightTickG k := by
  have ht := Bool.and_eq_true_iff.mp hi
  exact ⟨(batchLeftG_eq _ window_verified hk).symm.le.trans (of_decide_eq_true ht.1),
    (batchRightG_eq _ window_verified hk).symm.le.trans (of_decide_eq_true ht.2)⟩

end FiniteWideG
end AquilaSpline

end
