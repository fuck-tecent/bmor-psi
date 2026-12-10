import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP03

open scoped BigOperators
noncomputable section

namespace F260
namespace ZModEngine
open Finset PackedWord
noncomputable section
noncomputable def grC16Spec (N : ℕ) : GRSpec N (fun i => i < 16) (cyc1 16) (grC16 N (2 ^ N) (2 ^ N - 1)) where
  valid x := x.1.1 < 2 ^ N ∧ x.1.2.1 < 2 ^ N ∧ x.1.2.2.1 < 2 ^ N ∧ x.1.2.2.2 < 2 ^ N ∧
             x.2.1.length = 4 ∧ x.2.2.1.length = 4 ∧ x.2.2.2.length = 4 ∧
             ∀ j < 4, x.2.1.getD j 0 < 2 ^ N ∧ x.2.2.1.getD j 0 < 2 ^ N ∧ x.2.2.2.getD j 0 < 2 ^ N
  rep x F :=
    (x.1.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, F i) ∧
    (x.1.2.1 : ZMod (2 ^ N)) = (∑ i ∈ range 16, (if i % 2 = 0 then F i else -F i)) ∧
    (x.1.2.2.1 : ZMod (2 ^ N)) = (F 0 + F 4 + F 8 + F 12) - (F 2 + F 6 + F 10 + F 14) ∧
    (x.1.2.2.2 : ZMod (2 ^ N)) = (F 1 + F 5 + F 9 + F 13) - (F 3 + F 7 + F 11 + F 15) ∧
    ∀ j < 4,
      (x.2.1.getD j 0 : ZMod (2 ^ N)) = (F j + F (j + 8)) - (F (j + 4) + F (j + 12)) ∧
      (x.2.2.1.getD j 0 : ZMod (2 ^ N)) = F j - F (j + 8) ∧
      (x.2.2.2.getD j 0 : ZMod (2 ^ N)) = F (j + 4) - F (j + 12)
  rep_congr h hx :=
    ⟨by rw [hx.1]; exact Finset.sum_congr rfl fun i _ => h i,
     by rw [hx.2.1]; exact Finset.sum_congr rfl fun i _ => by rw [h i],
     by rw [hx.2.2.1]; simp only [h],
     by rw [hx.2.2.2.1]; simp only [h],
     fun j hj => ⟨by rw [(hx.2.2.2.2 j hj).1]; simp only [h],
                  by rw [(hx.2.2.2.2 j hj).2.1, h, h],
                  by rw [(hx.2.2.2.2 j hj).2.2, h, h]⟩⟩
  okAdd hx hy hrx hry := by
    have ha1 := listAddN_spec hx.2.2.2.2.1 hy.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).1) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).1)
    have ha2 := listAddN_spec hx.2.2.2.2.2.1 hy.2.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).2.1)
    have ha3 := listAddN_spec hx.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.2) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).2.2)
    refine ⟨⟨addN_lt hx.1 hy.1, addN_lt hx.2.1 hy.2.1, addN_lt hx.2.2.1 hy.2.2.1,
      addN_lt hx.2.2.2.1 hy.2.2.2.1, ha1.1, ha2.1, ha3.1,
      fun j hj => ⟨(ha1.2 j hj).1, (ha2.2 j hj).1, (ha3.2 j hj).1⟩⟩,
      by dsimp [grC16]; rw [addN_cast hx.1 hy.1, hrx.1, hry.1, Finset.sum_add_distrib],
      by dsimp [grC16]; rw [addN_cast hx.2.1 hy.2.1, hrx.2.1, hry.2.1, ← Finset.sum_add_distrib]
         exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring,
      by dsimp [grC16]; rw [addN_cast hx.2.2.1 hy.2.2.1, hrx.2.2.1, hry.2.2.1]; ring,
      by dsimp [grC16]; rw [addN_cast hx.2.2.2.1 hy.2.2.2.1, hrx.2.2.2.1, hry.2.2.2.1]; ring,
      fun j hj => ⟨by dsimp [grC16]; rw [(ha1.2 j hj).2, (hrx.2.2.2.2 j hj).1, (hry.2.2.2.2 j hj).1]; ring,
                   by dsimp [grC16]; rw [(ha2.2 j hj).2, (hrx.2.2.2.2 j hj).2.1, (hry.2.2.2.2 j hj).2.1]; ring,
                   by dsimp [grC16]; rw [(ha3.2 j hj).2, (hrx.2.2.2.2 j hj).2.2, (hry.2.2.2.2 j hj).2.2]; ring⟩⟩
  okSub hx hy hrx hry := by
    have hs1 := listSubN_spec hx.2.2.2.2.1 hy.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).1) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).1)
    have hs2 := listSubN_spec hx.2.2.2.2.2.1 hy.2.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.1) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).2.1)
    have hs3 := listSubN_spec hx.2.2.2.2.2.2.1 hy.2.2.2.2.2.2.1
      (fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.2) (fun j hj => (hy.2.2.2.2.2.2.2 j hj).2.2)
    refine ⟨⟨subN_lt hx.1 hy.1, subN_lt hx.2.1 hy.2.1, subN_lt hx.2.2.1 hy.2.2.1,
      subN_lt hx.2.2.2.1 hy.2.2.2.1, hs1.1, hs2.1, hs3.1,
      fun j hj => ⟨(hs1.2 j hj).1, (hs2.2 j hj).1, (hs3.2 j hj).1⟩⟩,
      by dsimp [grC16]; rw [subN_cast hx.1 hy.1, hrx.1, hry.1, Finset.sum_sub_distrib],
      by dsimp [grC16]; rw [subN_cast hx.2.1 hy.2.1, hrx.2.1, hry.2.1, ← Finset.sum_sub_distrib]
         exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring,
      by dsimp [grC16]; rw [subN_cast hx.2.2.1 hy.2.2.1, hrx.2.2.1, hry.2.2.1]; ring,
      by dsimp [grC16]; rw [subN_cast hx.2.2.2.1 hy.2.2.2.1, hrx.2.2.2.1, hry.2.2.2.1]; ring,
      fun j hj => ⟨by dsimp [grC16]; rw [(hs1.2 j hj).2, (hrx.2.2.2.2 j hj).1, (hry.2.2.2.2 j hj).1]; ring,
                   by dsimp [grC16]; rw [(hs2.2 j hj).2, (hrx.2.2.2.2 j hj).2.1, (hry.2.2.2.2 j hj).2.1]; ring,
                   by dsimp [grC16]; rw [(hs3.2 j hj).2, (hrx.2.2.2.2 j hj).2.2, (hry.2.2.2.2 j hj).2.2]; ring⟩⟩
  okMul {x y F G} hx hy hrx hry := by
    obtain ⟨hnv, hnr⟩ := c16_valid_rep_mul hx hy hrx hry
    obtain ⟨i1, i2, i3, i4⟩ := c16_c4_identities F G
    refine ⟨⟨mulN_lt, mulN_lt, subN_lt mulN_lt mulN_lt, subN_lt (subN_lt mulN_lt mulN_lt) mulN_lt, hnv⟩,
      by dsimp [grC16]; rw [mulN_cast, hrx.1, hry.1]; exact i1,
      by dsimp [grC16]; rw [mulN_cast, hrx.2.1, hry.2.1]; exact i2,
      by dsimp [grC16]; rw [subN_cast mulN_lt mulN_lt, mulN_cast, mulN_cast,
           hrx.2.2.1, hry.2.2.1, hrx.2.2.2.1, hry.2.2.2.1]; exact i3,
      by dsimp [grC16]; rw [subN_cast (subN_lt mulN_lt mulN_lt) mulN_lt, subN_cast mulN_lt mulN_lt,
           mulN_cast, mulN_cast, mulN_cast, addN_cast hx.2.2.1 hx.2.2.2.1, addN_cast hy.2.2.1 hy.2.2.2.1,
           hrx.2.2.1, hrx.2.2.2.1, hry.2.2.1, hry.2.2.2.1]; rw [← i4]; ring,
      hnr⟩
  okSq {x F} hx hrx := by
    have hS4 : 4 * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 2) := by
      rw [pow_add]; norm_num; nlinarith [Nat.two_pow_pos (2 * N)]
    have hp := hx.2.2.2.2.2.1; have hq := hx.2.2.2.2.2.2.1
    have hvp : ∀ j < 4, x.2.2.1.getD j 0 < 2 ^ N := fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.1
    have hvq : ∀ j < 4, x.2.2.2.getD j 0 < 2 ^ N := fun j hj => (hx.2.2.2.2.2.2.2 j hj).2.2
    have hadd := listAddN_spec hp hq hvp hvq
    have hsub := listSubN_spec hp hq hvp hvq
    have hu := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hp hp hvp hvp
    have hv := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hq hq hvq hvq
    have hw := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hadd.1 hadd.1
      (fun j hj => (hadd.2 j hj).1) (fun j hj => (hadd.2 j hj).1)
    have huv := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hadd.1 hsub.1
      (fun j hj => (hadd.2 j hj).1) (fun j hj => (hsub.2 j hj).1)
    have hpq := polyMulKron_spec (by decide : 1 ≤ 4) hS4 (by omega) hp hq hvp hvq
    have h2pq := listAddN_spec hpq.1 hpq.1 (fun k hk => (hpq.2 k hk).1) (fun k hk => (hpq.2 k hk).1)
    have huv0 := listSubN_spec hu.1 hv.1 (fun k hk => (hu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
    have hwu := listSubN_spec hw.1 hu.1 (fun k hk => (hw.2 k hk).1) (fun k hk => (hu.2 k hk).1)
    have hm0 := listSubN_spec hwu.1 hv.1 (fun k hk => (hwu.2 k hk).1) (fun k hk => (hv.2 k hk).1)
    have hcomm : ∀ k, ∑ i ∈ range 4, ∑ j ∈ range 4, (if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) =
        ∑ i ∈ range 4, ∑ j ∈ range 4, (if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := fun k => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm j i]; split_ifs <;> ring
    have huv_eq : polyMulKron 4 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.2.1 x.2.2.2) (listSubN (2 ^ N) x.2.2.1 x.2.2.2) =
        listSubN (2 ^ N) (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 x.2.2.1)
                         (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.2 x.2.2.2) := by
      apply List.ext_getElem (huv.1.trans huv0.1.symm); intro k hk1 _
      rw [huv.1] at hk1
      rw [← List.getD_eq_getElem _ 0 (huv.1.symm ▸ hk1), ← List.getD_eq_getElem _ 0 (huv0.1.symm ▸ hk1)]
      apply nat_eq_of_zmod_pow (huv.2 k hk1).1 (huv0.2 k hk1).1
      rw [(huv.2 k hk1).2, (huv0.2 k hk1).2, (hu.2 k hk1).2, (hv.2 k hk1).2]
      have hexp : ∑ i ∈ range 4, ∑ j ∈ range 4, (if i + j = k then ((listAddN (2 ^ N) x.2.2.1 x.2.2.2).getD i 0 : ZMod (2 ^ N)) *
            ((listSubN (2 ^ N) x.2.2.1 x.2.2.2).getD j 0 : ZMod (2 ^ N)) else 0) =
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(hadd.2 i (mem_range.mp hi)).2, (hsub.2 j (mem_range.mp hj)).2]; ring
        · ring
      rw [hexp, hcomm k]; ring
    have hm_eq : listAddN (2 ^ N) (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 x.2.2.2)
                                  (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 x.2.2.2) =
        listSubN (2 ^ N) (listSubN (2 ^ N)
            (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) (listAddN (2 ^ N) x.2.2.1 x.2.2.2) (listAddN (2 ^ N) x.2.2.1 x.2.2.2))
            (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.1 x.2.2.1))
          (polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.2.2 x.2.2.2) := by
      apply List.ext_getElem (h2pq.1.trans hm0.1.symm); intro k hk1 _
      rw [h2pq.1] at hk1
      rw [← List.getD_eq_getElem _ 0 (h2pq.1.symm ▸ hk1), ← List.getD_eq_getElem _ 0 (hm0.1.symm ▸ hk1)]
      apply nat_eq_of_zmod_pow (h2pq.2 k hk1).1 (hm0.2 k hk1).1
      rw [(h2pq.2 k hk1).2, (hpq.2 k hk1).2, (hm0.2 k hk1).2, (hwu.2 k hk1).2,
          (hw.2 k hk1).2, (hu.2 k hk1).2, (hv.2 k hk1).2]
      have hr : (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then ((listAddN (2 ^ N) x.2.2.1 x.2.2.2).getD i 0 : ZMod (2 ^ N)) *
            ((listAddN (2 ^ N) x.2.2.1 x.2.2.2).getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) -
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) =
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.1.getD i 0 : ZMod (2 ^ N)) * (x.2.2.2.getD j 0 : ZMod (2 ^ N)) else 0) +
          (∑ i ∈ range 4, ∑ j ∈ range 4, if i + j = k then (x.2.2.2.getD i 0 : ZMod (2 ^ N)) * (x.2.2.1.getD j 0 : ZMod (2 ^ N)) else 0) := by
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        split_ifs
        · rw [(hadd.2 i (mem_range.mp hi)).2, (hadd.2 j (mem_range.mp hj)).2]; ring
        · ring
      rw [hr, hcomm k]
    have hn4 : polySqKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 = polyMulKron 4 (2 * N + 2) (2 ^ N - 1) x.2.1 x.2.1 :=
      polySqKron_eq_mul hx.2.2.2.2.1 (fun j hj => (hx.2.2.2.2.2.2.2 j hj).1)
    obtain ⟨hnv, hnr⟩ := c16_valid_rep_mul hx hx hrx hrx
    obtain ⟨i1, i2, i3, i4⟩ := c16_c4_identities F F
    refine ⟨⟨mulN_lt, mulN_lt, mulN_lt, addN_lt mulN_lt mulN_lt,
        by dsimp only [grC16]; rw [hn4, huv_eq, hm_eq]; exact hnv⟩,
      by dsimp [grC16]; rw [mulN_cast, hrx.1]; exact i1,
      by dsimp [grC16]; rw [mulN_cast, hrx.2.1]; exact i2,
      by dsimp [grC16]; rw [mulN_cast, addN_cast hx.2.2.1 hx.2.2.2.1, subN_cast hx.2.2.1 hx.2.2.2.1,
           hrx.2.2.1, hrx.2.2.2.1]; rw [← i3]; ring,
      by dsimp [grC16]; rw [addN_cast mulN_lt mulN_lt, mulN_cast, hrx.2.2.1, hrx.2.2.2.1]; rw [← i4]; ring,
      by dsimp only [grC16]; rw [hn4, huv_eq, hm_eq]; exact hnr⟩
  scaleO_pos := Nat.one_pos
  scaleO_odd := Nat.coprime_one_left 2
  fwd_ok {f F} hf := by
    have hv : ∀ i < 16, f i < 2 ^ N := fun i hi => (hf i hi).1
    have hc : ∀ i < 16, (f i : ZMod (2 ^ N)) = F i := fun i hi => (hf i hi).2
    have he : ∀ i < 8, addN (2 ^ N) (f i) (f (i + 8)) < 2 ^ N := fun i hi =>
      addN_lt (hv i (by omega)) (hv (i + 8) (by omega))
    have hee : ∀ i < 4, addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
        (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) < 2 ^ N := fun i hi =>
      addN_lt (he i (by omega)) (he (i + 4) (by omega))
    have hs0 := addN_lt (hee 0 (by decide)) (hee 2 (by decide))
    have hs1 := addN_lt (hee 1 (by decide)) (hee 3 (by decide))
    have hmap : ∀ (g : ℕ → ℕ) (j : ℕ), j < 4 → ((List.range 4).map g).getD j 0 = g j := fun g j hj => by
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    refine ⟨⟨addN_lt hs0 hs1, subN_lt hs0 hs1, subN_lt (hee 0 (by decide)) (hee 2 (by decide)),
      subN_lt (hee 1 (by decide)) (hee 3 (by decide)), by simp [grC16], by simp [grC16], by simp [grC16],
      fun j hj => by
        dsimp only [grC16]; rw [hmap _ j hj, hmap _ j hj, hmap _ j hj]
        exact ⟨subN_lt (he j (by omega)) (he (j + 4) (by omega)),
               subN_lt (hv j (by omega)) (hv (j + 8) (by omega)),
               subN_lt (hv (j + 4) (by omega)) (hv (j + 12) (by omega))⟩⟩,
      ?_, ?_, ?_, ?_, fun j hj => by
        dsimp only [grC16]; rw [hmap _ j hj, hmap _ j hj, hmap _ j hj]
        refine ⟨?_, ?_, ?_⟩
        · rw [subN_cast (he j (by omega)) (he (j + 4) (by omega)),
              addN_cast (hv j (by omega)) (hv (j + 8) (by omega)),
              addN_cast (hv (j + 4) (by omega)) (hv (j + 4 + 8) (by omega)),
              hc j (by omega), hc (j + 8) (by omega), hc (j + 4) (by omega), hc (j + 4 + 8) (by omega),
              show j + 4 + 8 = j + 12 by omega]
        · rw [subN_cast (hv j (by omega)) (hv (j + 8) (by omega)), hc j (by omega), hc (j + 8) (by omega)]
        · rw [subN_cast (hv (j + 4) (by omega)) (hv (j + 12) (by omega)), hc (j + 4) (by omega), hc (j + 12) (by omega)]⟩
    · have hec : ∀ i < 8, ((addN (2 ^ N) (f i) (f (i + 8)) : ℕ) : ZMod (2 ^ N)) = F i + F (i + 8) := fun i hi => by
        rw [addN_cast (hv i (by omega)) (hv (i + 8) (by omega)), hc i (by omega), hc (i + 8) (by omega)]
      have heec : ∀ i < 4, ((addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
          (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) : ℕ) : ZMod (2 ^ N)) =
          (F i + F (i + 8)) + (F (i + 4) + F (i + 4 + 8)) := fun i hi => by
        rw [addN_cast (he i (by omega)) (he (i + 4) (by omega)), hec i (by omega), hec (i + 4) (by omega)]
      dsimp only [grC16]
      rw [addN_cast hs0 hs1, addN_cast (hee 0 (by decide)) (hee 2 (by decide)),
          addN_cast (hee 1 (by decide)) (hee 3 (by decide)),
          heec 0 (by decide), heec 1 (by decide), heec 2 (by decide), heec 3 (by decide)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
    · have hec : ∀ i < 8, ((addN (2 ^ N) (f i) (f (i + 8)) : ℕ) : ZMod (2 ^ N)) = F i + F (i + 8) := fun i hi => by
        rw [addN_cast (hv i (by omega)) (hv (i + 8) (by omega)), hc i (by omega), hc (i + 8) (by omega)]
      have heec : ∀ i < 4, ((addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
          (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) : ℕ) : ZMod (2 ^ N)) =
          (F i + F (i + 8)) + (F (i + 4) + F (i + 4 + 8)) := fun i hi => by
        rw [addN_cast (he i (by omega)) (he (i + 4) (by omega)), hec i (by omega), hec (i + 4) (by omega)]
      dsimp only [grC16]
      rw [subN_cast hs0 hs1, addN_cast (hee 0 (by decide)) (hee 2 (by decide)),
          addN_cast (hee 1 (by decide)) (hee 3 (by decide)),
          heec 0 (by decide), heec 1 (by decide), heec 2 (by decide), heec 3 (by decide)]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num; ring
    · have hec : ∀ i < 8, ((addN (2 ^ N) (f i) (f (i + 8)) : ℕ) : ZMod (2 ^ N)) = F i + F (i + 8) := fun i hi => by
        rw [addN_cast (hv i (by omega)) (hv (i + 8) (by omega)), hc i (by omega), hc (i + 8) (by omega)]
      have heec : ∀ i < 4, ((addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
          (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) : ℕ) : ZMod (2 ^ N)) =
          (F i + F (i + 8)) + (F (i + 4) + F (i + 4 + 8)) := fun i hi => by
        rw [addN_cast (he i (by omega)) (he (i + 4) (by omega)), hec i (by omega), hec (i + 4) (by omega)]
      dsimp only [grC16]
      rw [subN_cast (hee 0 (by decide)) (hee 2 (by decide)), heec 0 (by decide), heec 2 (by decide)]; ring
    · have hec : ∀ i < 8, ((addN (2 ^ N) (f i) (f (i + 8)) : ℕ) : ZMod (2 ^ N)) = F i + F (i + 8) := fun i hi => by
        rw [addN_cast (hv i (by omega)) (hv (i + 8) (by omega)), hc i (by omega), hc (i + 8) (by omega)]
      have heec : ∀ i < 4, ((addN (2 ^ N) (addN (2 ^ N) (f i) (f (i + 8)))
          (addN (2 ^ N) (f (i + 4)) (f (i + 4 + 8))) : ℕ) : ZMod (2 ^ N)) =
          (F i + F (i + 8)) + (F (i + 4) + F (i + 4 + 8)) := fun i hi => by
        rw [addN_cast (he i (by omega)) (he (i + 4) (by omega)), hec i (by omega), hec (i + 4) (by omega)]
      dsimp only [grC16]
      rw [subN_cast (hee 1 (by decide)) (hee 3 (by decide)), heec 1 (by decide), heec 3 (by decide)]; ring
  inv_ok {x F c} hx hrx hc := by
    have hs1 := hrx.1; have hs2 := hrx.2.1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs1 hs2
    norm_num at hs2
    have hvj := hx.2.2.2.2.2.2.2
    have hrj := hrx.2.2.2.2
    have hc4_lt : ∀ j < 4,
        (if j = 0 then addN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
         else if j = 1 then addN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)
         else if j = 2 then subN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
         else subN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)) < 2 ^ N := by
      intro j hj; interval_cases j <;> simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
      · exact addN_lt (addN_lt hx.1 hx.2.1) (addN_lt hx.2.2.1 hx.2.2.1)
      · exact addN_lt (subN_lt hx.1 hx.2.1) (addN_lt hx.2.2.2.1 hx.2.2.2.1)
      · exact subN_lt (addN_lt hx.1 hx.2.1) (addN_lt hx.2.2.1 hx.2.2.1)
      · exact subN_lt (subN_lt hx.1 hx.2.1) (addN_lt hx.2.2.2.1 hx.2.2.2.1)
    have hm4_lt : ∀ t, t < 2 ^ N → addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t) < 2 ^ N := fun t ht =>
      addN_lt (addN_lt ht ht) (addN_lt ht ht)
    have hm8_lt : ∀ t, t < 2 ^ N →
        addN (2 ^ N) (addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t))
          (addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t)) < 2 ^ N := fun t ht =>
      addN_lt (hm4_lt t ht) (hm4_lt t ht)
    have hm4_c : ∀ t (ht : t < 2 ^ N),
        ((addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t) : ℕ) : ZMod (2 ^ N)) = 4 * (t : ZMod (2 ^ N)) := fun t ht => by
      rw [addN_cast (addN_lt ht ht) (addN_lt ht ht), addN_cast ht ht]; ring
    have hm8_c : ∀ t (ht : t < 2 ^ N),
        ((addN (2 ^ N) (addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t))
          (addN (2 ^ N) (addN (2 ^ N) t t) (addN (2 ^ N) t t)) : ℕ) : ZMod (2 ^ N)) = 8 * (t : ZMod (2 ^ N)) := fun t ht => by
      rw [addN_cast (hm4_lt t ht) (hm4_lt t ht), hm4_c t ht]; ring
    dsimp only [grC16]
    set j := c % 4; set q4 := (c / 4) % 2; set q8 := c / 8
    have hj4 : j < 4 := Nat.mod_lt c (by decide)
    let c4j := if j = 0 then addN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
      else if j = 1 then addN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)
      else if j = 2 then subN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
      else subN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)
    have he8_lt : (if q4 = 0 then addN (2 ^ N) c4j (addN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)))
        else subN (2 ^ N) c4j (addN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)))) < 2 ^ N := by
      by_cases hq4 : q4 = 0
      · rw [if_pos hq4]; exact addN_lt (hc4_lt j hj4) (hm4_lt _ (hvj j hj4).1)
      · rw [if_neg hq4]; exact subN_lt (hc4_lt j hj4) (hm4_lt _ (hvj j hj4).1)
    have hto_lt : (if q4 = 0 then x.2.2.1.getD j 0 else x.2.2.2.getD j 0) < 2 ^ N := by
      by_cases hq4 : q4 = 0
      · rw [if_pos hq4]; exact (hvj j hj4).2.1
      · rw [if_neg hq4]; exact (hvj j hj4).2.2
    refine ⟨?_, ?_⟩
    · by_cases hq8 : q8 = 0
      · rw [ite_eq_left hq8]; exact addN_lt he8_lt (hm8_lt _ hto_lt)
      · rw [ite_eq_right hq8]; exact subN_lt he8_lt (hm8_lt _ hto_lt)
    have hc4_c : ∀ k < 4,
        ((if k = 0 then addN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
          else if k = 1 then addN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2)
          else if k = 2 then subN (2 ^ N) (addN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.1 x.1.2.2.1)
          else subN (2 ^ N) (subN (2 ^ N) x.1.1 x.1.2.1) (addN (2 ^ N) x.1.2.2.2 x.1.2.2.2) : ℕ) : ZMod (2 ^ N)) =
        4 * (F k + F (k + 4) + F (k + 8) + F (k + 12)) := by
      intro k hk; interval_cases k <;>
        simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff]
      · rw [addN_cast (addN_lt hx.1 hx.2.1) (addN_lt hx.2.2.1 hx.2.2.1), addN_cast hx.1 hx.2.1,
            addN_cast hx.2.2.1 hx.2.2.1, hs1, hs2, hrx.2.2.1]; ring
      · rw [addN_cast (subN_lt hx.1 hx.2.1) (addN_lt hx.2.2.2.1 hx.2.2.2.1), subN_cast hx.1 hx.2.1,
            addN_cast hx.2.2.2.1 hx.2.2.2.1, hs1, hs2, hrx.2.2.2.1]; ring
      · rw [subN_cast (addN_lt hx.1 hx.2.1) (addN_lt hx.2.2.1 hx.2.2.1), addN_cast hx.1 hx.2.1,
            addN_cast hx.2.2.1 hx.2.2.1, hs1, hs2, hrx.2.2.1]; ring
      · rw [subN_cast (subN_lt hx.1 hx.2.1) (addN_lt hx.2.2.2.1 hx.2.2.2.1), subN_cast hx.1 hx.2.1,
            addN_cast hx.2.2.2.1 hx.2.2.2.1, hs1, hs2, hrx.2.2.2.1]; ring
    have he8_c : ((if q4 = 0 then addN (2 ^ N) c4j (addN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)))
        else subN (2 ^ N) c4j (addN (2 ^ N) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0)) (addN (2 ^ N) (x.2.1.getD j 0) (x.2.1.getD j 0))) : ℕ) : ZMod (2 ^ N)) =
        if q4 = 0 then 8 * (F j + F (j + 8)) else 8 * (F (j + 4) + F (j + 12)) := by
      by_cases hq4 : q4 = 0
      · rw [if_pos hq4, if_pos hq4, addN_cast (hc4_lt j hj4) (hm4_lt _ (hvj j hj4).1), hc4_c j hj4, hm4_c _ (hvj j hj4).1, (hrj j hj4).1]; ring
      · rw [if_neg hq4, if_neg hq4, subN_cast (hc4_lt j hj4) (hm4_lt _ (hvj j hj4).1), hc4_c j hj4, hm4_c _ (hvj j hj4).1, (hrj j hj4).1]; ring
    have hto_c : ((if q4 = 0 then x.2.2.1.getD j 0 else x.2.2.2.getD j 0 : ℕ) : ZMod (2 ^ N)) =
        if q4 = 0 then F j - F (j + 8) else F (j + 4) - F (j + 12) := by
      by_cases hq4 : q4 = 0
      · rw [if_pos hq4, if_pos hq4]; exact (hrj j hj4).2.1
      · rw [if_neg hq4, if_neg hq4]; exact (hrj j hj4).2.2
    rw [show ((2 ^ 4 * 1 : ℕ) : ZMod (2 ^ N)) = 16 by norm_num]
    rcases (by omega : q8 = 0 ∨ q8 = 1) with hq8 | hq8 <;> rcases (by omega : q4 = 0 ∨ q4 = 1) with hq4 | hq4
    · have hce : c = j := by omega
      rw [if_pos hq8, addN_cast he8_lt (hm8_lt _ hto_lt), he8_c, hm8_c _ hto_lt, hto_c, if_pos hq4, if_pos hq4, hce]; ring
    · have hce : c = j + 4 := by omega
      rw [if_pos hq8, addN_cast he8_lt (hm8_lt _ hto_lt), he8_c, hm8_c _ hto_lt, hto_c, if_neg (by omega : q4 ≠ 0), if_neg (by omega : q4 ≠ 0), hce]; ring
    · have hce : c = j + 8 := by omega
      rw [if_neg (by omega : q8 ≠ 0), subN_cast he8_lt (hm8_lt _ hto_lt), he8_c, hm8_c _ hto_lt, hto_c, if_pos hq4, if_pos hq4, hce]; ring
    · have hce : c = j + 12 := by omega
      rw [if_neg (by omega : q8 ≠ 0), subN_cast he8_lt (hm8_lt _ hto_lt), he8_c, hm8_c _ hto_lt, hto_c, if_neg (by omega : q4 ≠ 0), if_neg (by omega : q4 ≠ 0), hce]; ring


theorem sumListN_spec {N : ℕ} (xs : List ℕ) (hx : ∀ i < xs.length, xs.getD i 0 < 2 ^ N) :
    sumListN (2 ^ N) xs < 2 ^ N ∧
    ((sumListN (2 ^ N) xs : ℕ) : ZMod (2 ^ N)) = ∑ i ∈ range xs.length, (xs.getD i 0 : ZMod (2 ^ N)) := by
  induction xs with
  | nil => exact ⟨Nat.two_pow_pos N, by simp [sumListN]⟩
  | cons a rest ih =>
    have ha : a < 2 ^ N := hx 0 (by simp)
    have hr := ih fun i hi => hx (i + 1) (by simpa using hi)
    refine ⟨addN_lt ha hr.1, ?_⟩
    simp only [sumListN, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]
    rw [addN_cast ha hr.1, hr.2, add_comm]


theorem foldl_addN_spec {N : ℕ} (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ N) :
    (List.range n).foldl (fun acc j => addN (2 ^ N) acc (f j)) 0 < 2 ^ N ∧
    (((List.range n).foldl (fun acc j => addN (2 ^ N) acc (f j)) 0 : ℕ) : ZMod (2 ^ N)) =
      ∑ i ∈ range n, (f i : ZMod (2 ^ N)) := by
  induction n with
  | zero => exact ⟨Nat.two_pow_pos N, by simp⟩
  | succ n ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have hfn : f n < 2 ^ N := hf n (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    exact ⟨addN_lt h1.1 hfn, by rw [addN_cast h1.1 hfn, h1.2]⟩

theorem mod_sub_lt_eq {p c a : ℕ} (hc : c < p) (ha : a < p) :
    (c + p - a) % p = if a ≤ c then c - a else c + p - a := by
  split_ifs with h
  · rw [show c + p - a = p + (c - a) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)


theorem mod_add_lt_eq {p i j : ℕ} (hi : i < p) (hj : j < p) :
    (i + j) % p = if i + j < p then i + j else i + j - p := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show i + j = p + (i + j - p) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]


theorem reducePhi_cyc {R : Type} [CommRing R] {p : ℕ} (hp : 3 ≤ p)
    (F G : ℕ → R) (j : ℕ) (hj : j < p - 1) :
    let dF := fun i => F i - F (p - 1)
    let dG := fun i => G i - G (p - 1)
    let P := fun k => ∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1), if a + b = k then dF a * dG b else 0
    (if j + p < 2 * p - 3 then P j + P (j + p) else P j) - P (p - 1) =
      cyc1 p F G j - cyc1 p F G (p - 1) := by
  intro dF dG P
  have hfold : ∀ c < p,
      cyc1 p dF dG c = cyc1 p F G c - F (p - 1) * (∑ b ∈ range p, G b) -
        G (p - 1) * (∑ a ∈ range p, F a) + (p : R) * F (p - 1) * G (p - 1) := fun c hc => by
    unfold cyc1
    have hbij : ∑ a ∈ range p, G ((c + p - a) % p) = ∑ b ∈ range p, G b := by
      refine Finset.sum_bij (fun a _ => (c + p - a) % p)
        (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
        (fun a1 h1 a2 h2 he => by
          have ha1 := mem_range.mp h1; have ha2 := mem_range.mp h2
          rw [mod_sub_lt_eq hc ha1, mod_sub_lt_eq hc ha2] at he
          split_ifs at he <;> omega)
        (fun b hb => ⟨(c + p - b) % p, mem_range.mpr (Nat.mod_lt _ (by omega)), by
          have hb' := mem_range.mp hb
          rw [mod_sub_lt_eq hc (Nat.mod_lt _ (by omega)), mod_sub_lt_eq hc hb']
          split_ifs <;> omega⟩)
        (fun _ _ => rfl)
    have hexp : ∑ a ∈ range p, (F a - F (p - 1)) * (G ((c + p - a) % p) - G (p - 1)) =
        (∑ a ∈ range p, F a * G ((c + p - a) % p)) -
        F (p - 1) * (∑ a ∈ range p, G ((c + p - a) % p)) -
        G (p - 1) * (∑ a ∈ range p, F a) +
        (∑ _a ∈ range p, F (p - 1) * G (p - 1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    change ∑ a ∈ range p, (F a - F (p - 1)) * (G ((c + p - a) % p) - G (p - 1)) = _
    rw [hexp, hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hP_eq : ∀ c < p, cyc1 p dF dG c = P c + P (c + p) := fun c hc => by
    have hlastF : dF (p - 1) = 0 := sub_self _
    have hlastG : dG (p - 1) = 0 := sub_self _
    have hpe : (p - 1) + 1 = p := by omega
    unfold cyc1
    conv_lhs => rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ, hpe]
    rw [hlastF, zero_mul, add_zero]
    dsimp only [P]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [← Finset.sum_add_distrib]
    by_cases hac : a ≤ c
    · have hm : (c + p - a) % p = c - a := by rw [mod_sub_lt_eq hc (by omega), if_pos hac]
      rw [hm]
      by_cases hca : c - a < p - 1
      · symm; rw [Finset.sum_eq_single (c - a)]
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), add_zero]
        · intro b hb' hb; have := mem_range.mp hb'; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        · intro hn; exact absurd (mem_range.mpr hca) hn
      · have hceq : c - a = p - 1 := by omega
        rw [hceq, hlastG, mul_zero]; symm; apply Finset.sum_eq_zero; intro b hb
        have := mem_range.mp hb; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · have hm : (c + p - a) % p = c + p - a := by rw [mod_sub_lt_eq hc (by omega), if_neg hac]
      rw [hm]
      by_cases hlt : c + p - a < p - 1
      · symm; rw [Finset.sum_eq_single (c + p - a)]
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
        · intro b hb' hb; have := mem_range.mp hb'; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        · intro hn; exact absurd (mem_range.mpr hlt) hn
      · have hceq : c + p - a = p - 1 := by omega
        rw [hceq, hlastG, mul_zero]; symm; apply Finset.sum_eq_zero; intro b hb
        have := mem_range.mp hb; rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  have hP_zero : ∀ k, 2 * p - 3 ≤ k → P k = 0 := fun k hk => by
    dsimp only [P]; apply Finset.sum_eq_zero; intro a ha; apply Finset.sum_eq_zero; intro b hb
    have := mem_range.mp ha; have := mem_range.mp hb; rw [ite_eq_right (by omega)]
  have hdiff : cyc1 p dF dG j - cyc1 p dF dG (p - 1) = cyc1 p F G j - cyc1 p F G (p - 1) := by
    rw [hfold j (by omega), hfold (p - 1) (by omega)]; ring
  rw [← hdiff, hP_eq j (by omega), hP_eq (p - 1) (by omega), hP_zero (p - 1 + p) (by omega), add_zero]
  split_ifs with hjp
  · rfl
  · rw [hP_zero (j + p) (by omega), add_zero]


theorem sum_cyc1_eq {R : Type} [CommRing R] {p : ℕ} (hp : 1 ≤ p) (F G : ℕ → R) :
    (∑ i ∈ range p, F i) * (∑ j ∈ range p, G j) = ∑ c ∈ range p, cyc1 p F G c := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, cyc1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  refine Finset.sum_bij (fun j _ => (i + j) % p)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun j1 h1 j2 h2 he => by
      have hj1 := mem_range.mp h1; have hj2 := mem_range.mp h2
      rw [mod_add_lt_eq hi' hj1, mod_add_lt_eq hi' hj2] at he
      split_ifs at he <;> omega)
    (fun c hc => ⟨(c + p - i) % p, mem_range.mpr (Nat.mod_lt _ (by omega)), by
      have hc' := mem_range.mp hc
      rw [mod_add_lt_eq hi' (Nat.mod_lt _ (by omega)), mod_sub_lt_eq hc' hi']
      split_ifs <;> omega⟩)
    (fun j hj => by
      have hj' := mem_range.mp hj
      congr 1; congr 1
      rw [mod_sub_lt_eq (Nat.mod_lt _ (by omega)) hi', mod_add_lt_eq hi' hj']
      split_ifs <;> omega)


noncomputable def grPrimeCycSpec {p : ℕ} (hp3 : 3 ≤ p) (hp23 : p ≤ 23) (hodd : p.Coprime 2) (N : ℕ) :
    GRSpec N (fun i => i < p) (cyc1 p) (grPrimeCyc p N (2 ^ N) (2 ^ N - 1)) where
  valid x := x.1 < 2 ^ N ∧ x.2.length = p - 1 ∧ ∀ i < p - 1, x.2.getD i 0 < 2 ^ N
  rep x F := (x.1 : ZMod (2 ^ N)) = (∑ i ∈ range p, F i) ∧
    ∀ i < p - 1, (x.2.getD i 0 : ZMod (2 ^ N)) = F i - F (p - 1)
  rep_congr h hx := ⟨hx.1.trans (Finset.sum_congr rfl fun i _ => h i), fun i hi => by rw [hx.2 i hi, h, h]⟩
  okAdd hx hy hrx hry := by
    have ha := listAddN_spec hx.2.1 hy.2.1 hx.2.2 hy.2.2
    exact ⟨⟨addN_lt hx.1 hy.1, ha.1, fun i hi => (ha.2 i hi).1⟩,
      by dsimp [grPrimeCyc]; rw [addN_cast hx.1 hy.1, hrx.1, hry.1, Finset.sum_add_distrib],
      fun i hi => by dsimp [grPrimeCyc]; rw [(ha.2 i hi).2, hrx.2 i hi, hry.2 i hi]; ring⟩
  okSub hx hy hrx hry := by
    have hs := listSubN_spec hx.2.1 hy.2.1 hx.2.2 hy.2.2
    exact ⟨⟨subN_lt hx.1 hy.1, hs.1, fun i hi => (hs.2 i hi).1⟩,
      by dsimp [grPrimeCyc]; rw [subN_cast hx.1 hy.1, hrx.1, hry.1, Finset.sum_sub_distrib],
      fun i hi => by dsimp [grPrimeCyc]; rw [(hs.2 i hi).2, hrx.2 i hi, hry.2 i hi]; ring⟩
  okMul {x y F G} hx hy hrx hry := by
    have hSm : (p - 1) * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 5) := by
      rw [pow_add, show (2 : ℕ) ^ 5 = 32 by decide, mul_comm (2 ^ (2 * N))]
      exact Nat.mul_le_mul_right _ (by omega)
    have hm := polyMulKron_spec (by omega : 1 ≤ p - 1) hSm (by omega) hx.2.1 hy.2.1 hx.2.2 hy.2.2
    dsimp only at hm
    have h2len : 2 * (p - 1) - 1 = 2 * p - 3 := by omega
    rw [h2len] at hm
    have hP : ∀ k < 2 * p - 3,
        ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2).getD k 0 : ZMod (2 ^ N)) =
        ∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1),
          if a + b = k then (F a - F (p - 1)) * (G b - G (p - 1)) else 0 := fun k hk => by
      rw [(hm.2 k hk).2]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      split_ifs
      · rw [hrx.2 a (mem_range.mp ha), hry.2 b (mem_range.mp hb)]
      · rfl
    have hzp := (hm.2 (p - 1) (by omega)).1
    have hget : ∀ j < p - 1,
        (reducePhi p (2 ^ N) (polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2)).getD j 0 =
        subN (2 ^ N)
          (if j + p < 2 * p - 3 then addN (2 ^ N)
            ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2).getD j 0)
            ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2).getD (j + p) 0)
           else (polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2).getD j 0)
          ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2).getD (p - 1) 0) := fun j hj => by
      unfold reducePhi
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    have htj_lt : ∀ j < p - 1,
        (if j + p < 2 * p - 3 then addN (2 ^ N)
          ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2).getD j 0)
          ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2).getD (j + p) 0)
         else (polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 y.2).getD j 0) < 2 ^ N := fun j hj => by
      split_ifs with hjp
      · exact addN_lt (hm.2 j (by omega)).1 (hm.2 (j + p) hjp).1
      · exact (hm.2 j (by omega)).1
    refine ⟨⟨mulN_lt, by simp [grPrimeCyc, reducePhi], fun j hj => by
        dsimp only [grPrimeCyc]; rw [hget j hj]; exact subN_lt (htj_lt j hj) hzp⟩,
      by dsimp only [grPrimeCyc]; rw [mulN_cast, hrx.1, hry.1]; exact sum_cyc1_eq (by omega) F G,
      fun j hj => by
        dsimp only [grPrimeCyc]; rw [hget j hj, subN_cast (htj_lt j hj) hzp, hP (p - 1) (by omega)]
        rw [← reducePhi_cyc hp3 F G j hj]
        congr 1; split_ifs with hjp
        · rw [addN_cast (hm.2 j (by omega)).1 (hm.2 (j + p) hjp).1, hP j (by omega), hP (j + p) hjp]
        · exact hP j (by omega)⟩
  okSq {x F} hx hrx := by
    have hSm : (p - 1) * 2 ^ (2 * N) ≤ 2 ^ (2 * N + 5) := by
      rw [pow_add, show (2 : ℕ) ^ 5 = 32 by decide, mul_comm (2 ^ (2 * N))]
      exact Nat.mul_le_mul_right _ (by omega)
    have hm := polyMulKron_spec (by omega : 1 ≤ p - 1) hSm (by omega) hx.2.1 hx.2.1 hx.2.2 hx.2.2
    dsimp only at hm
    have h2len : 2 * (p - 1) - 1 = 2 * p - 3 := by omega
    rw [h2len] at hm
    have hP : ∀ k < 2 * p - 3,
        ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2).getD k 0 : ZMod (2 ^ N)) =
        ∑ a ∈ range (p - 1), ∑ b ∈ range (p - 1),
          if a + b = k then (F a - F (p - 1)) * (F b - F (p - 1)) else 0 := fun k hk => by
      rw [(hm.2 k hk).2]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      split_ifs
      · rw [hrx.2 a (mem_range.mp ha), hrx.2 b (mem_range.mp hb)]
      · rfl
    have hzp := (hm.2 (p - 1) (by omega)).1
    have hget : ∀ j < p - 1,
        (reducePhi p (2 ^ N) (polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2)).getD j 0 =
        subN (2 ^ N)
          (if j + p < 2 * p - 3 then addN (2 ^ N)
            ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2).getD j 0)
            ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2).getD (j + p) 0)
           else (polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2).getD j 0)
          ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2).getD (p - 1) 0) := fun j hj => by
      unfold reducePhi
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    have htj_lt : ∀ j < p - 1,
        (if j + p < 2 * p - 3 then addN (2 ^ N)
          ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2).getD j 0)
          ((polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2).getD (j + p) 0)
         else (polyMulKron (p - 1) (2 * N + 5) (2 ^ N - 1) x.2 x.2).getD j 0) < 2 ^ N := fun j hj => by
      split_ifs with hjp
      · exact addN_lt (hm.2 j (by omega)).1 (hm.2 (j + p) hjp).1
      · exact (hm.2 j (by omega)).1
    refine ⟨⟨mulN_lt, by simp [grPrimeCyc, reducePhi], fun j hj => by
        dsimp only [grPrimeCyc]; rw [polySqKron_eq_mul hx.2.1 hx.2.2, hget j hj]; exact subN_lt (htj_lt j hj) hzp⟩,
      by dsimp only [grPrimeCyc]; rw [mulN_cast, hrx.1]; exact sum_cyc1_eq (by omega) F F,
      fun j hj => by
        dsimp only [grPrimeCyc]; rw [polySqKron_eq_mul hx.2.1 hx.2.2, hget j hj, subN_cast (htj_lt j hj) hzp, hP (p - 1) (by omega)]
        rw [← reducePhi_cyc hp3 F F j hj]
        congr 1; split_ifs with hjp
        · rw [addN_cast (hm.2 j (by omega)).1 (hm.2 (j + p) hjp).1, hP j (by omega), hP (j + p) hjp]
        · exact hP j (by omega)⟩
  scaleO_pos := by dsimp [grPrimeCyc]; omega
  scaleO_odd := hodd
  fwd_ok {f F} hf := by
    have hs := foldl_addN_spec f p (fun i hi => (hf i hi).1)
    have hget : ∀ i < p - 1,
        ((List.range (p - 1)).map fun j => subN (2 ^ N) (f j) (f (p - 1))).getD i 0 =
        subN (2 ^ N) (f i) (f (p - 1)) := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]
    refine ⟨⟨hs.1, by simp [grPrimeCyc], fun i hi => by
        dsimp only [grPrimeCyc]; rw [hget i hi]; exact subN_lt (hf i (by omega)).1 (hf (p - 1) (by omega)).1⟩,
      by dsimp only [grPrimeCyc]; rw [hs.2]; exact Finset.sum_congr rfl fun i hi => (hf i (mem_range.mp hi)).2,
      fun i hi => by
        dsimp only [grPrimeCyc]; rw [hget i hi, subN_cast (hf i (by omega)).1 (hf (p - 1) (by omega)).1,
            (hf i (by omega)).2, (hf (p - 1) (by omega)).2]⟩
  inv_ok {x F c} hx hrx hc := by
    have hsl := sumListN_spec x.2 (hx.2.1.symm ▸ hx.2.2)
    have hbase_lt : subN (2 ^ N) x.1 (sumListN (2 ^ N) x.2) < 2 ^ N := subN_lt hx.1 hsl.1
    have hsum_r : ∑ i ∈ range (p - 1), (x.2.getD i 0 : ZMod (2 ^ N)) =
        (∑ i ∈ range p, F i) - (p : ZMod (2 ^ N)) * F (p - 1) := by
      have h1 : ∑ i ∈ range (p - 1), (x.2.getD i 0 : ZMod (2 ^ N)) =
          (∑ i ∈ range (p - 1), F i) - ((p - 1 : ℕ) : ZMod (2 ^ N)) * F (p - 1) := by
        rw [show ∑ i ∈ range (p - 1), (x.2.getD i 0 : ZMod (2 ^ N)) =
            ∑ i ∈ range (p - 1), (F i - F (p - 1)) from Finset.sum_congr rfl fun i hi => hrx.2 i (mem_range.mp hi),
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : ∑ i ∈ range p, F i = (∑ i ∈ range (p - 1), F i) + F (p - 1) := by
        conv_lhs => rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ]
      have hp_cast : ((p - 1 : ℕ) : ZMod (2 ^ N)) + 1 = (p : ZMod (2 ^ N)) := by
        have h := congrArg (Nat.cast (R := ZMod (2 ^ N))) (Nat.sub_add_cancel (by omega : 1 ≤ p)); simpa only [Nat.cast_add, Nat.cast_one] using h
      rw [h1, h2, ← hp_cast]; ring
    have hbase_c : ((subN (2 ^ N) x.1 (sumListN (2 ^ N) x.2) : ℕ) : ZMod (2 ^ N)) =
        (p : ZMod (2 ^ N)) * F (p - 1) := by
      rw [subN_cast hx.1 hsl.1, hrx.1, hsl.2, hx.2.1, hsum_r]; ring
    dsimp only [grPrimeCyc]
    rw [pow_zero, one_mul]
    split_ifs with hcp
    · have hpm := andMask_spec N (p * x.2.getD c 0)
      refine ⟨addN_lt hbase_lt hpm.1, ?_⟩
      rw [addN_cast hbase_lt hpm.1, hbase_c, hpm.2, Nat.cast_mul, hrx.2 c (by omega)]; ring
    · have hce : c = p - 1 := by omega
      rw [hce]; exact ⟨hbase_lt, hbase_c⟩

end
end ZModEngine
end F260

namespace F260
namespace RowSieve
open Finset PackedWord HistSieve CarryFreeMul
noncomputable section
noncomputable def SpecValid (sp : ModSpec) : Prop :=
  3 ≤ sp.q ∧ sp.q ≤ 52 ∧ Odd sp.q ∧ sp.q.totient = sp.phi ∧
  sp.shMin ≤ 3 ∧
  (∀ k, 1 ≤ k → k ≤ 7 → sp.shMin ≤ shOf sp k ∧ shOf sp k ≤ 4 ∧ 2 ^ shOf sp k ∣ sp.st0) ∧
  (sp.st0 = 2 ∨ sp.st0 = 4 ∨ sp.st0 = 8 ∨ sp.st0 = 16 ∨ sp.st0 = 32 ∨ sp.st0 = 64) ∧
  (sp.m1 = 1 ∨ sp.m1 = 2) ∧ (sp.m2 = 1 ∨ sp.m2 = 2 ∨ sp.m2 = 3 ∨ sp.m2 = 4 ∨ sp.m2 = 8) ∧
  (sp.m3 = 1 ∨ sp.m3 = 3 ∨ sp.m3 = 4 ∨ sp.m3 = 5 ∨ sp.m3 = 7 ∨ sp.m3 = 9 ∨ sp.m3 = 11 ∨
    sp.m3 = 16 ∨ sp.m3 = 23 ∨ sp.m3 = 40) ∧
  sp.m1 * sp.m2 * sp.m3 = sp.phi ∧
  1 ≤ sp.g1 ∧ sp.g1 < sp.q ∧ 1 ≤ sp.g2 ∧ sp.g2 < sp.q ∧ 1 ≤ sp.g3 ∧ sp.g3 < sp.q ∧
  sp.g1 ^ sp.m1 % sp.q = 1 ∧ sp.g2 ^ sp.m2 % sp.q = 1 ∧ sp.g3 ^ sp.m3 % sp.q = 1 ∧
  (∀ i < sp.phi, 1 ≤ elemIdx sp i ∧ elemIdx sp i < sp.q ∧ (elemIdx sp i).Coprime sp.q) ∧
  (∀ i < sp.phi, ∀ j < sp.phi, elemIdx sp i = elemIdx sp j → i = j) ∧
  (∀ a < sp.q, a.Coprime sp.q → ∃ i < sp.phi, elemIdx sp i = a) ∧
  2 ^ 32 ≤ sp.q * sp.invQ ∧ sp.q * sp.invQ < 2 ^ 32 + sp.q ∧ sp.invQ ≤ 2 ^ 32 ∧
  sp.bitsQ ≤ 6 ∧ sp.q ≤ 2 ^ sp.bitsQ ∧ sp.patQ <<< (2 ^ sp.bitsQ - 1) < 2 ^ 128 ∧
  mkModPat sp.q = sp.patQ ∧ (∀ r < sp.q, sp.patQ <<< r < 2 ^ 128)


noncomputable def specCheckB (sp : ModSpec) : Bool :=
  decide (3 ≤ sp.q) && decide (sp.q ≤ 52) && decide (sp.q % 2 = 1) &&
  decide (((List.range sp.q).filter (fun n => decide (sp.q.Coprime n))).length = sp.phi) &&
  decide (sp.shMin ≤ 3) &&
  (List.range 7).all (fun t =>
    let s := shOf sp (t + 1)
    decide (sp.shMin ≤ s) && decide (s ≤ 4) && decide (sp.st0 % (2 ^ s) = 0)) &&
  (sp.st0 == 2 || sp.st0 == 4 || sp.st0 == 8 || sp.st0 == 16 || sp.st0 == 32 || sp.st0 == 64) &&
  (sp.m1 == 1 || sp.m1 == 2) && (sp.m2 == 1 || sp.m2 == 2 || sp.m2 == 3 || sp.m2 == 4 || sp.m2 == 8) &&
  (sp.m3 == 1 || sp.m3 == 3 || sp.m3 == 4 || sp.m3 == 5 || sp.m3 == 7 || sp.m3 == 9 || sp.m3 == 11 ||
    sp.m3 == 16 || sp.m3 == 23 || sp.m3 == 40) &&
  decide (sp.m1 * sp.m2 * sp.m3 = sp.phi) &&
  decide (1 ≤ sp.g1) && decide (sp.g1 < sp.q) &&
  decide (1 ≤ sp.g2) && decide (sp.g2 < sp.q) &&
  decide (1 ≤ sp.g3) && decide (sp.g3 < sp.q) &&
  decide (sp.g1 ^ sp.m1 % sp.q = 1) &&
  decide (sp.g2 ^ sp.m2 % sp.q = 1) &&
  decide (sp.g3 ^ sp.m3 % sp.q = 1) &&
  (List.range sp.phi).all (fun i =>
    let e := elemIdx sp i
    decide (1 ≤ e) && decide (e < sp.q) && decide (e.Coprime sp.q)) &&
  (List.range sp.phi).all (fun i =>
    (List.range sp.phi).all (fun j => decide (elemIdx sp i ≠ elemIdx sp j ∨ i = j))) &&
  (List.range sp.q).all (fun a =>
    if decide (a.Coprime sp.q) then (List.range sp.phi).any (fun i => elemIdx sp i == a) else true) &&
  decide (2 ^ 32 ≤ sp.q * sp.invQ) && decide (sp.q * sp.invQ < 2 ^ 32 + sp.q) &&
  decide (sp.invQ ≤ 2 ^ 32) &&
  decide (sp.bitsQ ≤ 6) && decide (sp.q ≤ 2 ^ sp.bitsQ) &&
  decide (sp.patQ <<< (2 ^ sp.bitsQ - 1) < 2 ^ 128) &&
  decide (mkModPat sp.q = sp.patQ) &&
  (List.range sp.q).all (fun r => decide (sp.patQ <<< r < 2 ^ 128))


theorem list_count_coprime (q : ℕ) :
    ∀ n, ((List.range n).filter (fun m => decide (q.Coprime m))).length =
      ((Finset.range n).filter (fun m => q.Coprime m)).card := by
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.range_add_one,
        Finset.filter_insert]
    by_cases h : q.Coprime n
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
      simp [List.filter, decide_eq_true h]
    · rw [ite_eq_right h]
      simp [List.filter, decide_eq_false h]


theorem specValid_of_check {sp : ModSpec} (h : specCheckB sp = true) : SpecValid sp := by
  unfold specCheckB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h9, h51⟩, hodd⟩, hphi⟩, hshMin⟩, hshk⟩, hst0⟩,
    hm1⟩, hm2⟩, hm3⟩, hmul⟩, hg1l⟩, hg1h⟩, hg2l⟩, hg2h⟩, hg3l⟩, hg3h⟩,
    hg1p⟩, hg2p⟩, hg3p⟩, hel⟩, hinj⟩, hsurj⟩, hinv1⟩, hinv2⟩, hinv3⟩,
    hbits⟩, hqb⟩, hpatsh⟩, hmkpat⟩, hpatlt⟩
  have htot : sp.q.totient = sp.phi := by
    rw [Nat.totient_eq_card_coprime, ← list_count_coprime]; exact hphi
  refine ⟨h9, h51, ⟨sp.q / 2, by omega⟩, htot, hshMin, ?_, ?_, ?_, ?_, ?_, hmul,
    hg1l, hg1h, hg2l, hg2h, hg3l, hg3h, hg1p, hg2p, hg3p, ?_, ?_, ?_,
    hinv1, hinv2, hinv3, hbits, hqb, hpatsh, hmkpat, fun r hr => hpatlt r hr⟩
  · intro k hk1 hk7
    have ht := hshk (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at ht
    exact ⟨ht.1.1, ht.1.2, Nat.dvd_of_mod_eq_zero ht.2⟩
  · rcases hst0 with (((((h | h) | h) | h) | h) | h) <;> simp [h]
  · exact hm1
  · rcases hm2 with ((((h | h) | h) | h) | h) <;> simp [h]
  · rcases hm3 with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) <;> simp [h]
  · intro i hi; have := hel i hi; exact ⟨this.1.1, this.1.2, this.2⟩
  · intro i hi j hj heq; rcases hinj i hi j hj with hne | rfl
    · exact absurd heq hne
    · rfl
  · intro a ha hcop
    have := hsurj a ha
    rw [ite_eq_left hcop] at this
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at this
    exact this


theorem pow_mod_period {g m q n : ℕ} (hm : 0 < m) (hq : 1 < q) (hp : g ^ m % q = 1) :
    g ^ n % q = g ^ (n % m) % q := by
  have hdm : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  conv_lhs => rw [hdm, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hp, one_pow,
    Nat.mod_eq_of_lt hq, one_mul, Nat.mod_mod]


theorem elem_mul {sp : ModSpec} (hsv : SpecValid sp) (u1 v1 w1 u2 v2 w2 : ℕ) :
    (elem sp u1 v1 w1 * elem sp u2 v2 w2) % sp.q =
      elem sp ((u1 + u2) % sp.m1) ((v1 + v2) % sp.m2) ((w1 + w2) % sp.m3) := by
  obtain ⟨hq9, _, _, _, _, _, _, hm1, hm2, hm3, _, _, _, _, _, _, _, hg1, hg2, hg3, _⟩ := hsv
  have hm1p : 0 < sp.m1 := by omega
  have hm2p : 0 < sp.m2 := by omega
  have hm3p : 0 < sp.m3 := by omega
  have hq1 : 1 < sp.q := by omega
  have hmod3 : ∀ a b c : ℕ, (a * b * c) % sp.q = ((a % sp.q) * (b % sp.q) * (c % sp.q)) % sp.q := by
    intro a b c; simp only [Nat.mul_mod, Nat.mod_mod]
  unfold elem
  rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod,
      show sp.g1 ^ u1 * sp.g2 ^ v1 * sp.g3 ^ w1 * (sp.g1 ^ u2 * sp.g2 ^ v2 * sp.g3 ^ w2) =
        sp.g1 ^ (u1 + u2) * sp.g2 ^ (v1 + v2) * sp.g3 ^ (w1 + w2) by
        rw [pow_add, pow_add, pow_add]; ring,
      hmod3, pow_mod_period hm1p hq1 hg1, pow_mod_period hm2p hq1 hg2, pow_mod_period hm3p hq1 hg3,
      ← hmod3]


theorem elemIdx_triple {sp : ModSpec} (hsv : SpecValid sp) {u v w : ℕ}
    (hu : u < sp.m1) (hv : v < sp.m2) (hw : w < sp.m3) :
    let idx := (u * sp.m2 + v) * sp.m3 + w
    idx < sp.phi ∧ elemIdx sp idx = elem sp u v w := by
  obtain ⟨_, _, _, _, _, _, _, hm1, hm2, hm3, hphi, _⟩ := hsv
  have hm2p : 0 < sp.m2 := by omega
  have hm3p : 0 < sp.m3 := by omega
  have hm23p : 0 < sp.m2 * sp.m3 := Nat.mul_pos hm2p hm3p
  dsimp only
  have hlt : (u * sp.m2 + v) * sp.m3 + w < sp.phi := by
    have h1 : u * sp.m2 + v + 1 ≤ sp.m1 * sp.m2 := by nlinarith
    nlinarith
  refine ⟨hlt, ?_⟩
  unfold elemIdx
  have e1 : ((u * sp.m2 + v) * sp.m3 + w) % sp.m3 = w := by
    rw [mul_comm _ sp.m3, Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  have e2 : ((u * sp.m2 + v) * sp.m3 + w) / sp.m3 = u * sp.m2 + v := by
    rw [mul_comm _ sp.m3, Nat.mul_add_div hm3p, Nat.div_eq_of_lt hw, add_zero]
  have e3 : (u * sp.m2 + v) % sp.m2 = v := by
    rw [mul_comm u sp.m2, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  have e4 : ((u * sp.m2 + v) * sp.m3 + w) / (sp.m2 * sp.m3) = u := by
    rw [show (u * sp.m2 + v) * sp.m3 + w = (sp.m2 * sp.m3) * u + (v * sp.m3 + w) by ring,
        Nat.mul_add_div hm23p, Nat.div_eq_of_lt (by nlinarith), add_zero]
  rw [e4, e2, e3, e1]


set_option maxHeartbeats 0 in
noncomputable def kAllSpecs : PLift (allSpecs12.all specCheckB = true) := ⟨by decide +kernel⟩

theorem specValid_of_idx (i : ℕ) (hi : i < 12) :
    SpecValid (allSpecs12[i]'(by simpa [allSpecs12] using hi)) := by
  have h := List.all_eq_true.mp kAllSpecs.down
  exact specValid_of_check (h _ (List.getElem_mem _))

theorem nextAnchorPow_eq : ∀ d b, nextAnchorPow d (MicroGrid.anchor b) = MicroGrid.anchor (b + 2 ^ d)
  | 0, _ => rfl
  | d + 1, b => by
    simp only [nextAnchorPow, nextAnchorPow_eq d]
    congr 1; rw [pow_succ]; omega

theorem step127_eq (b : ℕ) : step127 (MicroGrid.anchor b) = MicroGrid.anchor (b + 127) := by
  unfold step127
  simp only [nextAnchorPow_eq]; congr 1

theorem anchor6896_eq : anchor6896 = MicroGrid.anchor baseBlock := by
  unfold anchor6896 baseBlock
  simp only [nextAnchorPow_eq]; rfl


theorem checkRowAncChain_get : ∀ (xs : List (ℕ × ℕ × ℕ)),
    checkRowAncChain xs = true → ∀ r (hr : r + 1 < xs.length),
      checkRowAncPair (xs.getD r (0, 0, 0)) (xs.getD (r + 1) (0, 0, 0)) = true
  | [], _, _, hr => by simp at hr
  | [_], _, _, hr => by simp at hr
  | x :: y :: rest, h, r, hr => by
    simp only [checkRowAncChain, Bool.and_eq_true] at h
    cases r with
    | zero => simpa using h.1
    | succ r =>
      exact checkRowAncChain_get (y :: rest) h.2 r (by simp at hr ⊢; omega)

set_option maxHeartbeats 0 in
noncomputable def kRowAnc : PLift (checkRowAnc = true) := ⟨by decide +kernel⟩

theorem anchor_mono {i j : ℕ} (hij : i ≤ j) : MicroGrid.anchor i ≤ MicroGrid.anchor j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (Nat.le_add_right _ _)


theorem rowAnc_spec : ∀ r ≤ 234,
    (rowAnc r).1 = MicroGrid.anchor (baseBlock + 128 * r) ∧
    (rowAnc r).2.1 = MicroGrid.rawEdge (baseOrigin + r * NROW - 1) ∧
    (rowAnc r).2.2 = MicroGrid.left0 (baseOrigin + r * NROW) ∧
    MicroGrid.anchor (baseBlock + 128 * r) < 2 ^ 107 := by
  have hk := kRowAnc.down
  unfold checkRowAnc at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  rcases hk with ⟨⟨⟨⟨⟨⟨hlen, ha0⟩, hre0⟩, hpr0⟩, hpv0⟩, ha234⟩, hchain⟩
  have hraw0 : MicroGrid.rawEdge (baseOrigin - 1) = 28 := by
    have ha6895 : nextAnchorPow 0 (nextAnchorPow 1 (nextAnchorPow 2 (nextAnchorPow 3
        (nextAnchorPow 5 (nextAnchorPow 6 (nextAnchorPow 7 (nextAnchorPow 9
          (nextAnchorPow 11 (nextAnchorPow 12 (MicroGrid.anchor 0)))))))))) = MicroGrid.anchor 6895 := by
      simp only [nextAnchorPow_eq]; rfl
    rw [ha6895] at hre0
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hre0
    unfold MicroGrid.rawEdge MicroGrid.edge
    rw [show (baseOrigin - 1) / 256 = 6895 by decide,
        show Nat.mod (baseOrigin - 1) 256 + 1 = 256 by decide]
    generalize MicroGrid.anchor 6895 = A at hre0 ⊢
    exact hre0
  have hmain : ∀ r ≤ 234,
      (rowAnc r).1 = MicroGrid.anchor (baseBlock + 128 * r) ∧
      (rowAnc r).2.1 = MicroGrid.rawEdge (baseOrigin + r * NROW - 1) ∧
      (rowAnc r).2.2 = MicroGrid.left0 (baseOrigin + r * NROW) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simpa [anchor6896_eq] using ha0.symm, by simpa [hpr0] using hraw0.symm, ?_⟩
      simp only [zero_mul, add_zero, hpv0, MicroGrid.left0, MicroGrid.endpoint0]
      rw [ite_eq_right (by decide : baseOrigin ≠ 0), hraw0]; decide
    | succ r ih =>
      intro hr
      obtain ⟨har, _, _⟩ := ih (by omega)
      have hs := checkRowAncChain_get rowAncList hchain r (by omega)
      change checkRowAncPair (rowAnc r) (rowAnc (r + 1)) = true at hs
      unfold checkRowAncPair at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨han, hel⟩, hpvn⟩
      have h127 : step127 (rowAnc r).1 = MicroGrid.anchor (baseBlock + 128 * r + 127) := by
        rw [har, step127_eq]
      have hnext : (rowAnc (r + 1)).1 = MicroGrid.anchor (baseBlock + 128 * (r + 1)) := by
        rw [← han, h127]
        change MicroGrid.anchor (baseBlock + 128 * r + 127 + 1) = _
        exact congrArg MicroGrid.anchor (by omega)
      have hraw : (rowAnc (r + 1)).2.1 = MicroGrid.rawEdge (baseOrigin + (r + 1) * NROW - 1) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at hel
        rw [← hel, h127]
        unfold MicroGrid.rawEdge MicroGrid.edge
        have hd : (baseOrigin + (r + 1) * NROW - 1) / 256 = baseBlock + 128 * r + 127 := by
          unfold baseOrigin baseBlock NROW; omega
        have hm : Nat.mod (baseOrigin + (r + 1) * NROW - 1) 256 + 1 = 256 := by
          change (baseOrigin + (r + 1) * NROW - 1) % 256 + 1 = 256
          unfold baseOrigin NROW; omega
        rw [hd, hm]
      have hleft : (rowAnc (r + 1)).2.2 = MicroGrid.left0 (baseOrigin + (r + 1) * NROW) := by
        rw [← hpvn, hraw, MicroGrid.left0, MicroGrid.endpoint0,
            ite_eq_right (by unfold baseOrigin NROW; omega)]
      exact ⟨hnext, hraw, hleft⟩
  have h234_eq := (hmain 234 le_rfl).1
  have h234_lt : MicroGrid.anchor (baseBlock + 128 * 234) < 2 ^ 107 := by
    rw [← h234_eq]; simpa [Nat.one_shiftLeft] using ha234
  intro r hr
  obtain ⟨h1, h2, h3⟩ := hmain r hr
  exact ⟨h1, h2, h3, lt_of_le_of_lt (anchor_mono (by omega)) h234_lt⟩


theorem rowBitsOf_mem (sp : ModSpec) (r : ℕ) : rowBitsOf sp r = 1 ∨ rowBitsOf sp r = 2 ∨ rowBitsOf sp r = 4 := by
  unfold rowBitsOf rowBits
  split_ifs <;> simp

theorem rowBitsOf_le16 (sp : ModSpec) (r : ℕ) : 2 ^ rowBitsOf sp r ≤ 16 := by
  rcases rowBitsOf_mem sp r with h | h | h <;> rw [h] <;> decide

theorem rowBitsOf_notWide {sp : ModSpec} {r : ℕ} (hq : ¬ sp.q ≤ 5) : rowBitsOf sp r = rowBits r := by
  simp [rowBitsOf, hq]

theorem rowBitsOf_wide {sp : ModSpec} {r : ℕ} (hq : sp.q ≤ 5) : rowBitsOf sp r = if r < 196 then 2 else 4 := by
  simp [rowBitsOf, hq]

theorem rowBits_cases (r : ℕ) : rowBits r = 1 ∨ rowBits r = 2 ∨ rowBits r = 4 := by
  unfold rowBits; split_ifs <;> simp


theorem wideB_eq {b r : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 4) (hbr : b = rowBits r) :
    (if b = 1 then 2 else 4) = if r < 196 then 2 else 4 := by
  by_cases h1 : r < 196
  · have hr1 : rowBits r = 1 := by unfold rowBits; simp [h1]
    rw [hr1] at hbr
    rw [hbr]; simp [h1]
  · by_cases h2 : r < 219
    · have hr2 : rowBits r = 2 := by unfold rowBits; simp [h1, h2]
      rw [hr2] at hbr
      rw [hbr]; simp [h1, h2]
    · have hr4 : rowBits r = 4 := by unfold rowBits; simp [h1, h2]
      rw [hr4] at hbr
      rw [hbr]; simp [h1, h2]

theorem selMasks_1 (me1 me2 me4 : ℕ × List ℕ) : selMasks 1 me1 me2 me4 = me1 := by simp [selMasks]

theorem selMasks_2 (me1 me2 me4 : ℕ × List ℕ) : selMasks 2 me1 me2 me4 = me2 := by simp [selMasks]

theorem selMasks_4 (me1 me2 me4 : ℕ × List ℕ) : selMasks 4 me1 me2 me4 = me4 := by simp [selMasks]


theorem mapOption_spec {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : mapOption f xs = some ys) :
    ∃ hlen : ys.length = xs.length, ∀ i (hi : i < xs.length), f (xs[i]'hi) = some (ys[i]'(hlen.symm ▸ hi)) := by
  induction xs generalizing ys with
  | nil => simp [mapOption] at h; subst h; exact ⟨rfl, fun _ hi => by simp at hi⟩
  | cons a rest ih =>
    unfold mapOption at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hmr : mapOption f rest with
      | none => simp [hfa, hmr] at h
      | some bs =>
        simp only [hfa, hmr, Option.some.injEq] at h; subst h
        obtain ⟨hlen, hget⟩ := ih hmr
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => simpa using hfa
        | succ i => exact hget i (by simp at hi; omega)


theorem word_and_zero_iff {S M : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < M, f i < 2 ^ S) (hg : ∀ i < M, g i < 2 ^ S) :
    (word (2 ^ S) M f &&& word (2 ^ S) M g) = 0 ↔ ∀ i < M, (f i &&& g i) = 0 := by
  rw [word_and f g hf hg]
  constructor
  · intro hz i hi
    have hlt : ∀ j < M, (f j &&& g j) < 2 ^ S := fun j hj =>
      Nat.lt_of_le_of_lt Nat.and_le_left (hf j hj)
    have hlane := lane_word S M (fun j => f j &&& g j) hlt hi
    rw [hz] at hlane; simpa [lane] using hlane.symm
  · intro hall; unfold word
    exact Finset.sum_eq_zero fun i hi => by dsimp only; rw [hall i (mem_range.mp hi), zero_mul]


theorem pack4_eq_word (b : ℕ) (a0 a1 a2 a3 : ℕ) :
    a0 + 2 ^ b * a1 + 2 ^ (2 * b) * a2 + 2 ^ (3 * b) * a3 =
      word (2 ^ b) 4 (fun t => if t = 0 then a0 else if t = 1 then a1 else if t = 2 then a2 else a3) := by
  simp only [word, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    pow_one, ↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
    ← pow_mul]
  ring


theorem nib4_and_mask {m a0 a1 a2 a3 : ℕ} (hm : m < 16)
    (h0 : a0 < 16) (h1 : a1 < 16) (h2 : a2 < 16) (h3 : a3 < 16) :
    (a0 + 16 * a1 + 256 * a2 + 4096 * a3) &&& (m + 16 * m + 256 * m + 4096 * m) = 0 ↔
      (a0 &&& m = 0 ∧ a1 &&& m = 0 ∧ a2 &&& m = 0 ∧ a3 &&& m = 0) := by
  have e1 : a0 + 16 * a1 + 256 * a2 + 4096 * a3 =
      word (2 ^ 4) 4 (fun t => if t = 0 then a0 else if t = 1 then a1 else if t = 2 then a2 else a3) := by
    simpa only [show (2 : ℕ) ^ 4 = 16 by decide, show (2 : ℕ) ^ (2 * 4) = 256 by decide,
      show (2 : ℕ) ^ (3 * 4) = 4096 by decide] using pack4_eq_word 4 a0 a1 a2 a3
  have e2 : m + 16 * m + 256 * m + 4096 * m = word (2 ^ 4) 4 (fun _ => m) := by
    have h := pack4_eq_word 4 m m m m
    rw [show (fun t => if t = 0 then m else if t = 1 then m else if t = 2 then m else m) = fun _ => m by
      funext t; split_ifs <;> rfl] at h
    exact (by rfl : m + 16 * m + 256 * m + 4096 * m = m + 2 ^ 4 * m + 2 ^ (2 * 4) * m + 2 ^ (3 * 4) * m).trans h
  rw [e1, e2, word_and_zero_iff (S := 4) (M := 4)
    (fun t _ => by split_ifs <;> omega) (fun _ _ => by omega)]
  constructor
  · intro h
    exact ⟨by simpa using h 0 (by decide), by simpa using h 1 (by decide),
           by simpa using h 2 (by decide), by simpa using h 3 (by decide)⟩
  · rintro ⟨c0, c1, c2, c3⟩ t ht
    interval_cases t <;> simpa using ‹_›


theorem or_mul_two_pow {a b k : ℕ} (ha : a < 2 ^ k) :
    (a ||| (2 ^ k * b)) = a + 2 ^ k * b := by
  rw [mul_comm (2 ^ k) b, ← Nat.shiftLeft_eq]
  rw [Nat.add_comm, Nat.shiftLeft_add_eq_or_of_lt ha, Nat.or_comm]

theorem nib_lt8 {x : ℕ} (hx : x < 16) (h : x &&& 8 = 0) : x < 8 := by
  interval_cases x <;> simp_all

theorem nib_lt2 {x : ℕ} (hx : x < 16) (h : x &&& 14 = 0) : x < 2 := by
  interval_cases x <;> simp_all

theorem nib_lt4 {x : ℕ} (hx : x < 16) (h : x &&& 12 = 0) : x < 4 := by
  interval_cases x <;> simp_all


theorem fold_step_word_gen {S M : ℕ} (hS : 16 ≤ S) (f : ℕ → ℕ)
    (hf : ∀ i < 2 * M, f i < 2 ^ 16) :
    let m := repW (2 * S) M 0xffff
    (word (2 ^ S) (2 * M) f &&& m) + ((word (2 ^ S) (2 * M) f >>> S) &&& m) =
      word (2 ^ (2 * S)) M (fun i => f (2 * i) + f (2 * i + 1)) := by
  dsimp only
  have h2S : 0 < 2 * S := by omega
  have hreidx : word (2 ^ S) (2 * M) f =
      word (2 ^ (2 * S)) M (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ S) := by
    clear hf; unfold word
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 2 by ring, Finset.sum_range_add]
      conv_rhs => rw [Finset.sum_range_succ]
      refine congrArg₂ (· + ·) ih ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      have hp : (2 ^ S : ℕ) ^ (2 * M) = (2 ^ (2 * S)) ^ M := by
        rw [← pow_mul, ← pow_mul, show S * (2 * M) = 2 * S * M by ring]
      rw [pow_succ, hp]; ring
  have hv_pair : ∀ i < M, f (2 * i) + f (2 * i + 1) * 2 ^ S < 2 ^ (2 * S) := fun i hi => by
    have h1 : f (2 * i) < 2 ^ S := (hf _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hS)
    have h2 : f (2 * i + 1) < 2 ^ S := (hf _ (by omega)).trans_le (Nat.pow_le_pow_right (by decide) hS)
    conv_rhs => rw [two_mul, pow_add]
    nlinarith
  have hm : repW (2 * S) M 0xffff = word (2 ^ (2 * S)) M (fun _ => 2 ^ 16 - 1) := by
    rw [repW_eq (2 * S) M 0xffff h2S]; rfl
  rw [hreidx, hm, word_and _ _ hv_pair (fun _ _ =>
      (by decide : 2 ^ 16 - 1 < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      word_shift_mask (w := 2 * S) (s := S) (k := 16) _ hv_pair (by omega), word_add]
  refine word_congr fun i hi => ?_
  have h1 := hf (2 * i) (by omega); have h2 := hf (2 * i + 1) (by omega)
  have h1S : f (2 * i) < 2 ^ S := h1.trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hlo : (f (2 * i) + f (2 * i + 1) * 2 ^ S) &&& (2 ^ 16 - 1) = f (2 * i) := by
    rw [Nat.and_two_pow_sub_one_eq_mod, show 2 ^ S = 2 ^ 16 * 2 ^ (S - 16) by rw [← pow_add, Nat.add_sub_cancel' hS],
        mul_comm (f (2 * i + 1)), mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  have hhi : ((f (2 * i) + f (2 * i + 1) * 2 ^ S) >>> S) % 2 ^ 16 = f (2 * i + 1) := by
    rw [Nat.shiftRight_eq_div_pow, mul_comm (f (2 * i + 1)),
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos S), Nat.div_eq_of_lt h1S, Nat.zero_add,
        Nat.mod_eq_of_lt h2]
  rw [hlo, hhi]


theorem foldSafeStep_spec {S M y : ℕ} (hS : 16 ≤ S) {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ i < 2 * M, f0 i < 16 ∧ f1 i < 16 ∧ f2 i < 16 ∧ f3 i < 16)
    (hrun : foldSafeStep S M (word (2 ^ S) (2 * M) (pack4Fn 4 f0 f1 f2 f3)) = some y) :
    y = word (2 ^ (2 * S)) M (pack4Fn 4 (fun i => f0 (2 * i) + f0 (2 * i + 1))
      (fun i => f1 (2 * i) + f1 (2 * i + 1)) (fun i => f2 (2 * i) + f2 (2 * i + 1))
      (fun i => f3 (2 * i) + f3 (2 * i + 1))) ∧
    ∀ i < M, f0 (2 * i) + f0 (2 * i + 1) < 16 ∧ f1 (2 * i) + f1 (2 * i + 1) < 16 ∧
             f2 (2 * i) + f2 (2 * i + 1) < 16 ∧ f3 (2 * i) + f3 (2 * i + 1) < 16 := by
  unfold foldSafeStep nibHi3 at hrun
  split_ifs at hrun with hz
  simp only [Option.some.injEq] at hrun; subst hrun
  rw [beq_iff_eq] at hz
  have hfv16 : ∀ i < 2 * M, pack4Fn 4 f0 f1 f2 f3 i < 2 ^ 16 := fun i hi => by
    have := hf i hi; unfold pack4Fn; omega
  have hfv : ∀ i < 2 * M, pack4Fn 4 f0 f1 f2 f3 i < 2 ^ S := fun i hi =>
    (hfv16 i hi).trans_le (Nat.pow_le_pow_right (by decide) hS)
  have hmv : ∀ i < 2 * M, (0x8888 : ℕ) < 2 ^ S := fun _ _ =>
    (by decide : 0x8888 < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS)
  rw [repW_eq S (2 * M) 0x8888 (by omega), word_and_zero_iff hfv hmv] at hz
  have hlt8 : ∀ i < 2 * M, f0 i < 8 ∧ f1 i < 8 ∧ f2 i < 8 ∧ f3 i < 8 := fun i hi => by
    have hhi := hf i hi
    have hzi : (f0 i + 16 * f1 i + 256 * f2 i + 4096 * f3 i) &&& (8 + 16 * 8 + 256 * 8 + 4096 * 8) = 0 := by
      simpa [pack4Fn] using hz i hi
    obtain ⟨c0, c1, c2, c3⟩ := (nib4_and_mask (by decide) hhi.1 hhi.2.1 hhi.2.2.1 hhi.2.2.2).mp hzi
    exact ⟨nib_lt8 hhi.1 c0, nib_lt8 hhi.2.1 c1, nib_lt8 hhi.2.2.1 c2, nib_lt8 hhi.2.2.2 c3⟩
  refine ⟨?_, fun i hi => by
    have a := hlt8 (2 * i) (by omega); have b := hlt8 (2 * i + 1) (by omega); omega⟩
  rw [fold_step_word_gen hS _ hfv16]
  exact word_congr fun i _ => by unfold pack4Fn; ring


theorem pack4Nib_spec {S M b z : ℕ} (hS : 16 ≤ S) (hb : b = 1 ∨ b = 2 ∨ b = 4)
    {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ i < M, f0 i < 16 ∧ f1 i < 16 ∧ f2 i < 16 ∧ f3 i < 16)
    (hrun : pack4Nib S M b (word (2 ^ S) M (pack4Fn 4 f0 f1 f2 f3)) = some z) :
    z = word (2 ^ S) M (pack4Fn b f0 f1 f2 f3) ∧
    ∀ i < M, f0 i < 2 ^ b ∧ f1 i < 2 ^ b ∧ f2 i < 2 ^ b ∧ f3 i < 2 ^ b := by
  unfold pack4Nib at hrun
  split_ifs at hrun with hz hb4 hb2
  · subst hb4; simp only [Option.some.injEq] at hrun; subst hrun
    exact ⟨rfl, fun i hi => by simpa using hf i hi⟩
  · subst hb2; simp only [Option.some.injEq] at hrun; subst hrun
    unfold nibBad at hz; rw [beq_iff_eq] at hz
    have hfv : ∀ i < M, pack4Fn 4 f0 f1 f2 f3 i < 2 ^ S := fun i hi =>
      (by have := hf i hi; unfold pack4Fn; omega : _ < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS)
    simp only [show ¬(2 = 1) by decide, ↓reduceIte] at hz
    rw [repW_eq S M 0xcccc (by omega), word_and_zero_iff hfv
      (fun _ _ => (by decide : 0xcccc < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS))] at hz
    have hlt : ∀ i < M, f0 i < 4 ∧ f1 i < 4 ∧ f2 i < 4 ∧ f3 i < 4 := fun i hi => by
      have hhi := hf i hi
      have hzi : (f0 i + 16 * f1 i + 256 * f2 i + 4096 * f3 i) &&& (12 + 16 * 12 + 256 * 12 + 4096 * 12) = 0 := by
        simpa [pack4Fn] using hz i hi
      obtain ⟨c0, c1, c2, c3⟩ := (nib4_and_mask (by decide) hhi.1 hhi.2.1 hhi.2.2.1 hhi.2.2.2).mp hzi
      exact ⟨nib_lt4 hhi.1 c0, nib_lt4 hhi.2.1 c1, nib_lt4 hhi.2.2.1 c2, nib_lt4 hhi.2.2.2 c3⟩
    refine ⟨?_, fun i hi => by simpa using hlt i hi⟩
    have hm : repW S M 3 = word (2 ^ S) M (fun _ => 2 ^ 2 - 1) := by rw [repW_eq S M 3 (by omega)]; rfl
    have hext : ∀ r < 4, ((word (2 ^ S) M (pack4Fn 4 f0 f1 f2 f3) >>> (4 * r)) &&& repW S M 3) =
        word (2 ^ S) M (fun i => if r = 0 then f0 i else if r = 1 then f1 i else if r = 2 then f2 i else f3 i) := by
      intro r hr; rw [hm, word_shift_mask (w := S) (s := 4 * r) (k := 2) _ hfv (by omega)]
      refine word_congr fun i hi => ?_
      have := hlt i hi; unfold pack4Fn; rw [Nat.shiftRight_eq_div_pow]
      interval_cases r <;> simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;> omega
    have h0 := hext 0 (by decide)
    simp only [mul_zero, Nat.shiftRight_zero, ↓reduceIte] at h0
    have h1 := hext 1 (by decide)
    simp only [mul_one, show ¬(1 = 0) by decide, ↓reduceIte] at h1
    have h2 := hext 2 (by decide)
    simp only [show 4 * 2 = 8 by decide, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at h2
    have h3 := hext 3 (by decide)
    simp only [show 4 * 3 = 12 by decide, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, ↓reduceIte] at h3
    rw [h0, h1, h2, h3]
    have hsh : ∀ (g : ℕ → ℕ) (k : ℕ), word (2 ^ S) M g <<< k = word (2 ^ S) M (fun i => 2 ^ k * g i) := fun g k => by
      rw [Nat.shiftLeft_eq, mul_comm, word_mul_left]
    rw [hsh _ 2, hsh _ 4, hsh _ 6]
    have hlv : ∀ (g : ℕ → ℕ) (k : ℕ), (∀ i < M, g i < 4) → k ≤ 6 → ∀ i < M, 2 ^ k * g i < 2 ^ S := fun g k hg hk i hi =>
      (by have := hg i hi; have : 2 ^ k ≤ 64 := Nat.pow_le_pow_right (by decide) hk; nlinarith : _ < 2 ^ 16).trans_le
        (Nat.pow_le_pow_right (by decide) hS)
    rw [word_or _ _ (fun i hi => (hlt i hi).1.trans_le (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS; omega))
          (hlv f1 2 (fun i hi => (hlt i hi).2.1) (by decide)),
        word_or _ _ (fun i hi => (Nat.or_lt_two_pow (by have := (hlt i hi).1; omega) (by have := (hlt i hi).2.1; omega) : _ < 2 ^ 4).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
          (hlv f2 4 (fun i hi => (hlt i hi).2.2.1) (by decide)),
        word_or _ _ (fun i hi => (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by have := (hlt i hi).1; omega) (by have := (hlt i hi).2.1; omega))
          (by have := (hlt i hi).2.2.1; omega) : _ < 2 ^ 6).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
          (hlv f3 6 (fun i hi => (hlt i hi).2.2.2) (by decide))]
    refine word_congr fun i hi => ?_
    obtain ⟨c0, c1, c2, c3⟩ := hlt i hi
    unfold pack4Fn
    rw [or_mul_two_pow (k := 2) c0, or_mul_two_pow (k := 4) (by omega), or_mul_two_pow (k := 6) (by omega)]
  · have hb1 : b = 1 := by omega
    subst hb1; simp only [Option.some.injEq] at hrun; subst hrun
    unfold nibBad at hz; rw [beq_iff_eq] at hz
    have hfv : ∀ i < M, pack4Fn 4 f0 f1 f2 f3 i < 2 ^ S := fun i hi =>
      (by have := hf i hi; unfold pack4Fn; omega : _ < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS)
    simp only [↓reduceIte] at hz
    rw [repW_eq S M 0xeeee (by omega), word_and_zero_iff hfv
      (fun _ _ => (by decide : 0xeeee < 2 ^ 16).trans_le (Nat.pow_le_pow_right (by decide) hS))] at hz
    have hlt : ∀ i < M, f0 i < 2 ∧ f1 i < 2 ∧ f2 i < 2 ∧ f3 i < 2 := fun i hi => by
      have hhi := hf i hi
      have hzi : (f0 i + 16 * f1 i + 256 * f2 i + 4096 * f3 i) &&& (14 + 16 * 14 + 256 * 14 + 4096 * 14) = 0 := by
        simpa [pack4Fn] using hz i hi
      obtain ⟨c0, c1, c2, c3⟩ := (nib4_and_mask (by decide) hhi.1 hhi.2.1 hhi.2.2.1 hhi.2.2.2).mp hzi
      exact ⟨nib_lt2 hhi.1 c0, nib_lt2 hhi.2.1 c1, nib_lt2 hhi.2.2.1 c2, nib_lt2 hhi.2.2.2 c3⟩
    refine ⟨?_, fun i hi => by simpa using hlt i hi⟩
    have hm : repW S M 1 = word (2 ^ S) M (fun _ => 2 ^ 1 - 1) := by rw [repW_eq S M 1 (by omega)]; rfl
    have hext : ∀ r < 4, ((word (2 ^ S) M (pack4Fn 4 f0 f1 f2 f3) >>> (4 * r)) &&& repW S M 1) =
        word (2 ^ S) M (fun i => if r = 0 then f0 i else if r = 1 then f1 i else if r = 2 then f2 i else f3 i) := by
      intro r hr; rw [hm, word_shift_mask (w := S) (s := 4 * r) (k := 1) _ hfv (by omega)]
      refine word_congr fun i hi => ?_
      have := hlt i hi; unfold pack4Fn; rw [Nat.shiftRight_eq_div_pow]
      interval_cases r <;> simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff] <;> omega
    have h0 := hext 0 (by decide)
    simp only [mul_zero, Nat.shiftRight_zero, ↓reduceIte] at h0
    have h1 := hext 1 (by decide)
    simp only [mul_one, show ¬(1 = 0) by decide, ↓reduceIte] at h1
    have h2 := hext 2 (by decide)
    simp only [show 4 * 2 = 8 by decide, show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at h2
    have h3 := hext 3 (by decide)
    simp only [show 4 * 3 = 12 by decide, show ¬(3 = 0) by decide, show ¬(3 = 1) by decide, show ¬(3 = 2) by decide, ↓reduceIte] at h3
    rw [h0, h1, h2, h3]
    have hsh : ∀ (g : ℕ → ℕ) (k : ℕ), word (2 ^ S) M g <<< k = word (2 ^ S) M (fun i => 2 ^ k * g i) := fun g k => by
      rw [Nat.shiftLeft_eq, mul_comm, word_mul_left]
    rw [hsh _ 1, hsh _ 2, hsh _ 3]
    have hlv : ∀ (g : ℕ → ℕ) (k : ℕ), (∀ i < M, g i < 2) → k ≤ 3 → ∀ i < M, 2 ^ k * g i < 2 ^ S := fun g k hg hk i hi =>
      (by have := hg i hi; have : 2 ^ k ≤ 8 := Nat.pow_le_pow_right (by decide) hk; nlinarith : _ < 2 ^ 16).trans_le
        (Nat.pow_le_pow_right (by decide) hS)
    rw [word_or _ _ (fun i hi => (hlt i hi).1.trans_le (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hS; omega))
          (hlv f1 1 (fun i hi => (hlt i hi).2.1) (by decide)),
        word_or _ _ (fun i hi => (Nat.or_lt_two_pow (by have := (hlt i hi).1; omega) (by have := (hlt i hi).2.1; omega) : _ < 2 ^ 2).trans_le
          (Nat.pow_le_pow_right (by decide) (by omega)))
          (hlv f2 2 (fun i hi => (hlt i hi).2.2.1) (by decide)),
        word_or _ _ (fun i hi => (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by have := (hlt i hi).1; omega) (by have := (hlt i hi).2.1; omega))
          (by have := (hlt i hi).2.2.1; omega) : _ < 2 ^ 3).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
          (hlv f3 3 (fun i hi => (hlt i hi).2.2.2) (by decide))]
    refine word_congr fun i hi => ?_
    obtain ⟨c0, c1, c2, c3⟩ := hlt i hi
    unfold pack4Fn
    rw [or_mul_two_pow (k := 1) c0, or_mul_two_pow (k := 2) (by omega), or_mul_two_pow (k := 3) (by omega)]


theorem foldAndPack4_spec {sh b out : ℕ} (hsh : sh ≤ 3) (hb : b = 1 ∨ b = 2 ∨ b = 4)
    {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ i < NROW, f0 i < 16 ∧ f1 i < 16 ∧ f2 i < 16 ∧ f3 i < 16)
    (hrun : foldAndPack4 sh b (getCM (mkGroupMasks b) sh) (W128 (pack4Fn 4 f0 f1 f2 f3)) = some out) :
    let F := fun (f : ℕ → ℕ) (j : ℕ) => ∑ t ∈ range (2 ^ sh), f (j * 2 ^ sh + t)
    out = word (2 ^ (4 * b)) (rowLenQ sh) (pack4Fn b (F f0) (F f1) (F f2) (F f3)) ∧
    ∀ j < rowLenQ sh, F f0 j < 2 ^ b ∧ F f1 j < 2 ^ b ∧ F f2 j < 2 ^ b ∧ F f3 j < 2 ^ b := by
  have hp4_lt : ∀ {a0 a1 a2 a3 : ℕ}, a0 < 2 ^ b → a1 < 2 ^ b → a2 < 2 ^ b → a3 < 2 ^ b →
      a0 + 2 ^ b * a1 + 2 ^ (2 * b) * a2 + 2 ^ (3 * b) * a3 < 2 ^ (4 * b) := by
    intro a0 a1 a2 a3 h0 h1 h2 h3
    rcases hb with rfl | rfl | rfl <;> omega
  have hbw : 0 < 4 * b ∧ 4 * b ≤ 16 := by rcases hb with rfl | rfl | rfl <;> omega
  interval_cases sh
  · simp only [foldAndPack4, getCM, mkGroupMasks, Option.map_eq_some_iff] at hrun
    obtain ⟨z, hz, rfl⟩ := hrun
    obtain ⟨hzeq, hzlt⟩ := pack4Nib_spec (by decide : 16 ≤ 128) hb hf hz
    rw [compactWithMasks_zero, hzeq, show NROW = 2 ^ 15 by decide,
        compactN_word (S := 128) (w := 4 * b) (d := 15) hbw.1 (by omega) (by decide) _
          (fun i hi => by have := hzlt i hi; exact hp4_lt this.1 this.2.1 this.2.2.1 this.2.2.2)]
    exact ⟨word_congr fun j _ => by simp [pack4Fn], fun j hj => by simpa [rowLenQ] using hzlt j hj⟩
  · simp only [foldAndPack4, getCM, mkGroupMasks, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrun
    obtain ⟨y1, hy1, z, hz, rfl⟩ := hrun
    have hy1' : foldSafeStep 128 (NROW / 2) (word (2 ^ 128) (2 * (NROW / 2)) (pack4Fn 4 f0 f1 f2 f3)) = some y1 := by
      rw [show 2 * (NROW / 2) = NROW by decide]; exact hy1
    obtain ⟨hy1eq, hy1lt⟩ := foldSafeStep_spec (by decide : 16 ≤ 128)
      (fun i hi => hf i (by unfold NROW at *; omega)) hy1'
    obtain ⟨hzeq, hzlt⟩ := pack4Nib_spec (by decide : 16 ≤ 256) hb hy1lt (hy1eq ▸ hz)
    have hsum1 : ∀ (f : ℕ → ℕ) j, f (2 * j) + f (2 * j + 1) = ∑ t ∈ range 2, f (j * 2 + t) := fun f j => by
      simp [Finset.sum_range_succ, mul_comm 2 j]
    rw [compactWithMasks_zero, hzeq, show NROW / 2 = 2 ^ 14 by decide,
        compactN_word (S := 256) (w := 4 * b) (d := 14) hbw.1 (by omega) (by decide) _
          (fun i hi => by have := hzlt i hi; exact hp4_lt this.1 this.2.1 this.2.2.1 this.2.2.2)]
    refine ⟨word_congr fun j _ => by simp only [pack4Fn, pow_one, hsum1], fun j hj => ?_⟩
    have := hzlt j (by simpa [rowLenQ, NROW] using hj)
    simpa only [pow_one, ← hsum1] using this
  · simp only [foldAndPack4, getCM, mkGroupMasks, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrun
    obtain ⟨y1, hy1, y2, hy2, z, hz, rfl⟩ := hrun
    have hy1' : foldSafeStep 128 (NROW / 2) (word (2 ^ 128) (2 * (NROW / 2)) (pack4Fn 4 f0 f1 f2 f3)) = some y1 := by
      rw [show 2 * (NROW / 2) = NROW by decide]; exact hy1
    obtain ⟨hy1eq, hy1lt⟩ := foldSafeStep_spec (by decide : 16 ≤ 128)
      (fun i hi => hf i (by unfold NROW at *; omega)) hy1'
    rw [hy1eq, ← show 2 * (NROW / 4) = NROW / 2 by decide] at hy2
    obtain ⟨hy2eq, hy2lt⟩ := foldSafeStep_spec (by decide : 16 ≤ 256)
      (fun i hi => hy1lt i (by unfold NROW at *; omega)) hy2
    obtain ⟨hzeq, hzlt⟩ := pack4Nib_spec (by decide : 16 ≤ 512) hb hy2lt (hy2eq ▸ hz)
    have hsum2 : ∀ (f : ℕ → ℕ) j, (f (2 * (2 * j)) + f (2 * (2 * j) + 1)) +
        (f (2 * (2 * j + 1)) + f (2 * (2 * j + 1) + 1)) = ∑ t ∈ range 4, f (j * 4 + t) := fun f j => by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      rw [show 2 * (2 * j) = j * 4 by ring, show 2 * (2 * j + 1) = j * 4 + 2 by ring]; ring
    rw [compactWithMasks_zero, hzeq, show NROW / 4 = 2 ^ 13 by decide,
        compactN_word (S := 512) (w := 4 * b) (d := 13) hbw.1 (by omega) (by decide) _
          (fun i hi => by have := hzlt i hi; exact hp4_lt this.1 this.2.1 this.2.2.1 this.2.2.2)]
    refine ⟨word_congr fun j _ => by simp only [pack4Fn, show (2 : ℕ) ^ 2 = 4 by decide, hsum2], fun j hj => ?_⟩
    have := hzlt j (by simpa [rowLenQ, NROW] using hj)
    simpa only [show (2 : ℕ) ^ 2 = 4 by decide, ← hsum2] using this
  · simp only [foldAndPack4, getCM, mkGroupMasks, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrun
    obtain ⟨y1, hy1, y2, hy2, y3, hy3, z, hz, rfl⟩ := hrun
    have hy1' : foldSafeStep 128 (NROW / 2) (word (2 ^ 128) (2 * (NROW / 2)) (pack4Fn 4 f0 f1 f2 f3)) = some y1 := by
      rw [show 2 * (NROW / 2) = NROW by decide]; exact hy1
    obtain ⟨hy1eq, hy1lt⟩ := foldSafeStep_spec (by decide : 16 ≤ 128)
      (fun i hi => hf i (by unfold NROW at *; omega)) hy1'
    rw [hy1eq, ← show 2 * (NROW / 4) = NROW / 2 by decide] at hy2
    obtain ⟨hy2eq, hy2lt⟩ := foldSafeStep_spec (by decide : 16 ≤ 256)
      (fun i hi => hy1lt i (by unfold NROW at *; omega)) hy2
    rw [hy2eq, ← show 2 * (NROW / 8) = NROW / 4 by decide] at hy3
    obtain ⟨hy3eq, hy3lt⟩ := foldSafeStep_spec (by decide : 16 ≤ 512)
      (fun i hi => hy2lt i (by unfold NROW at *; omega)) hy3
    obtain ⟨hzeq, hzlt⟩ := pack4Nib_spec (by decide : 16 ≤ 1024) hb hy3lt (hy3eq ▸ hz)
    have hsum3 : ∀ (f : ℕ → ℕ) j,
        ((f (2 * (2 * (2 * j))) + f (2 * (2 * (2 * j)) + 1)) +
         (f (2 * (2 * (2 * j) + 1)) + f (2 * (2 * (2 * j) + 1) + 1))) +
        ((f (2 * (2 * (2 * j + 1))) + f (2 * (2 * (2 * j + 1)) + 1)) +
         (f (2 * (2 * (2 * j + 1) + 1)) + f (2 * (2 * (2 * j + 1) + 1) + 1))) =
        ∑ t ∈ range 8, f (j * 8 + t) := fun f j => by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
      rw [show 2 * (2 * (2 * j)) = j * 8 by ring, show 2 * (2 * (2 * j) + 1) = j * 8 + 2 by ring,
          show 2 * (2 * (2 * j + 1)) = j * 8 + 4 by ring, show 2 * (2 * (2 * j + 1) + 1) = j * 8 + 6 by ring]; ring
    rw [compactWithMasks_zero, hzeq, show NROW / 8 = 2 ^ 12 by decide,
        compactN_word (S := 1024) (w := 4 * b) (d := 12) hbw.1 (by omega) (by decide) _
          (fun i hi => by have := hzlt i hi; exact hp4_lt this.1 this.2.1 this.2.2.1 this.2.2.2)]
    refine ⟨word_congr fun j _ => by simp only [pack4Fn, show (2 : ℕ) ^ 3 = 8 by decide, hsum3], fun j hj => ?_⟩
    have := hzlt j (by simpa [rowLenQ, NROW] using hj)
    simpa only [show (2 : ℕ) ^ 3 = 8 by decide, ← hsum3] using this


noncomputable def RowModValid (sp : ModSpec) (r b : ℕ) (rgs : List ℕ) : Prop :=
  rgs.length = (sp.phi + 3) / 4 ∧
  ∀ g (hg : g < (sp.phi + 3) / 4),
    let getA (c : ℕ) := if c < sp.phi then elemIdx sp c else 1
    let F (a j : ℕ) := ∑ t ∈ range (2 ^ sp.shMin),
      cntW9 sp.q (MicroGrid.left0 (baseOrigin + r * NROW + (j * 2 ^ sp.shMin + t)))
        (MicroGrid.endpoint0 (baseOrigin + r * NROW + (j * 2 ^ sp.shMin + t))) a
    rgs.getD g 0 = word (2 ^ (4 * b)) (rowLenQ sp.shMin)
      (pack4Fn b (F (getA (4 * g))) (F (getA (4 * g + 1))) (F (getA (4 * g + 2))) (F (getA (4 * g + 3)))) ∧
    ∀ j < rowLenQ sp.shMin,
      F (getA (4 * g)) j < 2 ^ b ∧ F (getA (4 * g + 1)) j < 2 ^ b ∧
      F (getA (4 * g + 2)) j < 2 ^ b ∧ F (getA (4 * g + 3)) j < 2 ^ b


theorem expandWithMasks_eq (S w : ℕ) :
    ∀ d G x, expandWithMasks S w d (mkExpandMasks S w d G) x = expandRec S w d G x := by
  intro d; induction d with
  | zero => intro G x; rfl
  | succ d ih =>
    intro G x; simp only [mkExpandMasks, expandWithMasks, expandRec, estep, Nat.one_shiftLeft]
    exact ih (2 * G) _


theorem unpackClassRow_spec {b w d t : ℕ} (hb : 0 < b) (hbw : 4 * b ≤ w) (ht : t < 4)
    {f0 f1 f2 f3 : ℕ → ℕ}
    (hf : ∀ j < 2 ^ d, f0 j < 2 ^ b ∧ f1 j < 2 ^ b ∧ f2 j < 2 ^ b ∧ f3 j < 2 ^ b) :
    unpackClassRow b w d t (repW (4 * b) (1 <<< d) ((1 <<< b) - 1)) (mkExpandMasks w (4 * b) d 1)
      (word (2 ^ (4 * b)) (2 ^ d) (pack4Fn b f0 f1 f2 f3)) =
    word (2 ^ w) (2 ^ d) (fun j => if t = 0 then f0 j else if t = 1 then f1 j else if t = 2 then f2 j else f3 j) := by
  unfold unpackClassRow
  have hpv : ∀ j < 2 ^ d, pack4Fn b f0 f1 f2 f3 j < 2 ^ (4 * b) := fun j hj => by
    obtain ⟨h0, h1, h2, h3⟩ := hf j hj
    unfold pack4Fn
    have h2b : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
    have h3b : 2 ^ (3 * b) = 2 ^ (2 * b) * 2 ^ b := by rw [show 3 * b = 2 * b + b by omega, pow_add]
    have h4b : 2 ^ (4 * b) = 2 ^ (3 * b) * 2 ^ b := by rw [show 4 * b = 3 * b + b by omega, pow_add]
    nlinarith [Nat.two_pow_pos b, Nat.two_pow_pos (2 * b), Nat.two_pow_pos (3 * b)]
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, repW_eq (4 * b) (2 ^ d) (2 ^ b - 1) (by omega),
      word_shift_mask (w := 4 * b) (s := t * b) (k := b) _ hpv (by nlinarith)]
  have hslot : word (2 ^ (4 * b)) (2 ^ d) (fun j => (pack4Fn b f0 f1 f2 f3 j >>> (t * b)) % 2 ^ b) =
      word (2 ^ (4 * b)) (2 ^ d) (fun j => if t = 0 then f0 j else if t = 1 then f1 j else if t = 2 then f2 j else f3 j) := by
    refine word_congr fun j hj => ?_
    obtain ⟨h0, h1, h2, h3⟩ := hf j hj
    unfold pack4Fn; rw [Nat.shiftRight_eq_div_pow]
    have h2b : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, pow_add]
    have h3b : 2 ^ (3 * b) = 2 ^ b * (2 ^ b * 2 ^ b) := by rw [show 3 * b = b + (b + b) by omega, pow_add, pow_add]
    have hp : 0 < 2 ^ b := Nat.two_pow_pos b
    interval_cases t <;> simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
      zero_mul, one_mul, pow_zero, Nat.div_one]
    · rw [show f0 j + 2 ^ b * f1 j + 2 ^ (2 * b) * f2 j + 2 ^ (3 * b) * f3 j =
          f0 j + 2 ^ b * (f1 j + 2 ^ b * f2 j + 2 ^ (2 * b) * f3 j) by rw [h2b, h3b]; ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    · rw [show f0 j + 2 ^ b * f1 j + 2 ^ (2 * b) * f2 j + 2 ^ (3 * b) * f3 j =
          f0 j + 2 ^ b * (f1 j + 2 ^ b * (f2 j + 2 ^ b * f3 j)) by rw [h2b, h3b]; ring,
          Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt h0, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    · rw [show f0 j + 2 ^ b * f1 j + 2 ^ (2 * b) * f2 j + 2 ^ (3 * b) * f3 j =
          (f0 j + 2 ^ b * f1 j) + 2 ^ (2 * b) * (f2 j + 2 ^ b * f3 j) by rw [h2b, h3b]; ring,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (by rw [h2b]; nlinarith), zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    · rw [show f0 j + 2 ^ b * f1 j + 2 ^ (2 * b) * f2 j + 2 ^ (3 * b) * f3 j =
          (f0 j + 2 ^ b * f1 j + 2 ^ (2 * b) * f2 j) + 2 ^ (3 * b) * f3 j by ring,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (by rw [h2b, h3b]; nlinarith), zero_add,
          Nat.mod_eq_of_lt h3]
  rw [hslot, expandWithMasks_eq]
  exact expandN_word (S := w) (w := 4 * b) (d := d) (by omega) hbw _ (fun j hj => by
    obtain ⟨h0, h1, h2, h3⟩ := hf j hj
    have hle : 2 ^ b ≤ 2 ^ (4 * b) := Nat.pow_le_pow_right (by decide) (by omega)
    split_ifs <;> omega)


theorem foldRowWithMasks_spec {w : ℕ} (hw : 0 < w) :
    ∀ (dsh d : ℕ) (hd : dsh < d) (f : ℕ → ℕ),
      (∀ j < 2 ^ (d - dsh), (∑ t ∈ range (2 ^ dsh), f (j * 2 ^ dsh + t)) < 2 ^ w) →
      foldRowWithMasks w (mkFoldMasks w d dsh) (word (2 ^ w) (2 ^ d) f) =
        word (2 ^ w) (2 ^ (d - dsh)) (fun j => ∑ t ∈ range (2 ^ dsh), f (j * 2 ^ dsh + t)) := by
  intro dsh; induction dsh with
  | zero =>
    intro d _ f _; simp [mkFoldMasks, foldRowWithMasks]
  | succ dsh ih =>
    intro d hd f hsum
    simp only [mkFoldMasks, foldRowWithMasks, Nat.one_shiftLeft]
    have hd1 : d = (d - 1) + 1 := by omega
    have hpow2 : 2 ^ d = 2 * 2 ^ (d - 1) := by conv_lhs => rw [hd1, pow_succ']
    have hpair_lt : ∀ i < 2 ^ (d - 1), f (2 * i) + f (2 * i + 1) < 2 ^ w := fun i hi => by
      have hj : i / 2 ^ dsh < 2 ^ (d - (dsh + 1)) := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos dsh)).mpr
        rw [← pow_add, show d - (dsh + 1) + dsh = d - 1 by omega]; exact hi
      have htot := hsum (i / 2 ^ dsh) hj
      have hre : 2 * i = (i / 2 ^ dsh) * 2 ^ (dsh + 1) + 2 * (i % 2 ^ dsh) := by
        rw [pow_succ]; have := Nat.div_add_mod i (2 ^ dsh); linarith
      have hr : i % 2 ^ dsh < 2 ^ dsh := Nat.mod_lt _ (Nat.two_pow_pos dsh)
      have hm0 : 2 * (i % 2 ^ dsh) ∈ range (2 ^ (dsh + 1)) := mem_range.mpr (by rw [pow_succ]; omega)
      have hm1 : 2 * (i % 2 ^ dsh) + 1 ∈ range (2 ^ (dsh + 1)) := mem_range.mpr (by rw [pow_succ]; omega)
      have hsub : ({2 * (i % 2 ^ dsh), 2 * (i % 2 ^ dsh) + 1} : Finset ℕ) ⊆ range (2 ^ (dsh + 1)) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun t => f (i / 2 ^ dsh * 2 ^ (dsh + 1) + t)) hsub
      rw [Finset.sum_pair (by omega), ← hre, show i / 2 ^ dsh * 2 ^ (dsh + 1) + (2 * (i % 2 ^ dsh) + 1) = 2 * i + 1 by omega] at hle
      omega
    have hind : ∀ i < 2 * 2 ^ (d - 1), f i < 2 ^ w := fun i hi => by
      have hp := hpair_lt (i / 2) (by omega)
      by_cases he : i % 2 = 0
      · rw [show i = 2 * (i / 2) by omega]; omega
      · rw [show i = 2 * (i / 2) + 1 by omega]; omega
    have hfold : let half := 2 ^ (d - 1); let m := repW (2 * w) half (2 ^ w - 1)
        (word (2 ^ w) (2 * half) f &&& m) + ((word (2 ^ w) (2 * half) f >>> w) &&& m) =
        word (2 ^ (2 * w)) half (fun i => f (2 * i) + f (2 * i + 1)) := by
      dsimp only
      set half := 2 ^ (d - 1)
      have hreidx : word (2 ^ w) (2 * half) f =
          word (2 ^ (2 * w)) half (fun i => f (2 * i) + f (2 * i + 1) * 2 ^ w) := by
        clear hind hpair_lt hsum; unfold word
        induction half with
        | zero => simp
        | succ k ihk =>
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, Finset.sum_range_add]
          conv_rhs => rw [Finset.sum_range_succ]
          refine congrArg₂ (· + ·) ihk ?_
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
          rw [pow_succ, ← pow_mul, ← pow_mul, show w * (2 * k) = 2 * w * k by ring]; ring
      have hvp : ∀ i < half, f (2 * i) + f (2 * i + 1) * 2 ^ w < 2 ^ (2 * w) := fun i hi => by
        conv_rhs => rw [two_mul, pow_add]
        nlinarith [hind (2 * i) (by omega), hind (2 * i + 1) (by omega)]
      rw [hreidx, repW_eq (2 * w) half (2 ^ w - 1) (by omega),
          word_and _ _ hvp (fun _ _ => (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega))),
          word_shift_mask (w := 2 * w) (s := w) (k := w) _ hvp (by omega), word_add]
      refine word_congr fun i hi => ?_
      have h1 := hind (2 * i) (by omega); have h2 := hind (2 * i + 1) (by omega)
      rw [Nat.and_two_pow_sub_one_eq_mod, mul_comm (f (2 * i + 1)), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h1, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt h1, zero_add, Nat.mod_eq_of_lt h2]
    rw [hpow2, hfold, compactWithMasks_zero,
        compactN_word (S := 2 * w) (w := w) (d := d - 1) hw (by omega) (by omega) _ hpair_lt]
    have hsp : ∀ j, ∀ m, (∑ t ∈ range m, (f (2 * (j * m + t)) + f (2 * (j * m + t) + 1))) =
        ∑ t ∈ range (2 * m), f (j * (2 * m) + t) := fun j m => by
      have hgen : ∀ n (base : ℕ), (∑ t ∈ range n, (f (base + 2 * t) + f (base + 2 * t + 1))) =
          ∑ t ∈ range (2 * n), f (base + t) := fun n base => by
        induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, show 2 * (n + 1) = 2 * n + 2 by ring, Finset.sum_range_add, ihn]
          simp [Finset.sum_range_succ, add_assoc]
      simpa only [show ∀ t, 2 * (j * m + t) = j * (2 * m) + 2 * t by intro t; ring] using hgen m (j * (2 * m))
    have hsp2 : ∀ j, (∑ t ∈ range (2 ^ dsh), (f (2 * (j * 2 ^ dsh + t)) + f (2 * (j * 2 ^ dsh + t) + 1))) =
        ∑ t ∈ range (2 ^ (dsh + 1)), f (j * 2 ^ (dsh + 1) + t) := fun j => by
      rw [show 2 ^ (dsh + 1) = 2 * 2 ^ dsh by rw [pow_succ']]; exact hsp j (2 ^ dsh)
    rw [ih (d - 1) (by omega) _ (fun j hj => by
      rw [hsp2 j]; exact hsum j (by rwa [show d - 1 - dsh = d - (dsh + 1) by omega] at hj)),
      show d - 1 - dsh = d - (dsh + 1) by omega]
    exact word_congr fun j _ => hsp2 j


theorem word_split (B n k : ℕ) (hk : k ≤ n) (f : ℕ → ℕ) :
    word B n f = word B k f + B ^ k * word B (n - k) (fun j => f (k + j)) := by
  unfold word
  conv_lhs => rw [show n = k + (n - k) by omega, Finset.sum_range_add]
  refine congrArg (_ + ·) ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add]; ring


theorem foldl_add_W128 (xs : List ℕ) (f : ℕ → ℕ → ℕ)
    (hxs : ∀ t (ht : t < xs.length), xs[t] = W128 (f t)) :
    xs.foldl (· + ·) 0 = W128 (fun i => ∑ t : Fin xs.length, f t.val i) := by
  have hgen : ∀ (init : ℕ → ℕ) (ys : List ℕ) (g : ℕ → ℕ → ℕ),
      (∀ t (ht : t < ys.length), ys[t] = W128 (g t)) →
      ys.foldl (· + ·) (W128 init) = W128 (fun i => init i + ∑ t : Fin ys.length, g t.val i) := by
    intro init ys
    induction ys generalizing init with
    | nil => intro g _; rw [List.foldl_nil]; exact word_congr fun _ _ => by simp
    | cons y rest ih =>
      intro g hys
      have hy0 : y = W128 (g 0) := hys 0 (by simp)
      rw [List.foldl_cons, hy0, W128_add]
      have hrec := ih (fun i => init i + g 0 i) (fun t => g (t + 1)) (fun t ht => hys (t + 1) (by simp; omega))
      rw [hrec]; refine word_congr fun i _ => ?_
      simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; ring
  have h0 : (0 : ℕ) = W128 (fun _ => 0) := by unfold W128 word; exact (Finset.sum_eq_zero fun _ _ => zero_mul _).symm
  rw [h0, hgen (fun _ => 0) xs f hxs]
  exact word_congr fun i _ => zero_add _


theorem prevWord_eq {e : ℕ → ℕ} (he : Valid128 e) (prev : ℕ) (hprev : prev < 2 ^ 128) :
    ((W128 e <<< 128) % cap128) + prev = W128 (fun i => if i = 0 then prev else e (i - 1)) := by
  have hW : W128 e = word (2 ^ 128) (NROW - 1) e + (2 ^ 128) ^ (NROW - 1) * e (NROW - 1) := by
    unfold W128; rw [word_split (2 ^ 128) NROW (NROW - 1) (Nat.sub_le _ _) e]
    congr 1; rw [show NROW - (NROW - 1) = 1 by decide]; simp [word]
  have hshift : W128 e <<< 128 = word (2 ^ 128) (NROW - 1) e * 2 ^ 128 + (2 ^ 128) ^ NROW * e (NROW - 1) := by
    rw [hW, Nat.shiftLeft_eq, add_mul, mul_assoc, mul_comm (e (NROW - 1)), ← mul_assoc, ← pow_succ,
        show NROW - 1 + 1 = NROW by decide]
  have hlow : word (2 ^ 128) (NROW - 1) e * 2 ^ 128 < (2 ^ 128) ^ NROW := by
    have h1 := word_bound (2 ^ 128) (NROW - 1) e (Nat.two_pow_pos 128) (fun i hi => he i (by omega))
    have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos 128)
    rwa [← pow_succ, show NROW - 1 + 1 = NROW by decide] at h2
  rw [show cap128 = (2 ^ 128) ^ NROW by unfold cap128; rw [Nat.one_shiftLeft, pow_mul],
      hshift, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlow]
  unfold W128
  rw [word_split (2 ^ 128) NROW 1 (by decide) (fun i => if i = 0 then prev else e (i - 1))]
  have h0 : word (2 ^ 128) 1 (fun i => if i = 0 then prev else e (i - 1)) = prev := by simp [word]
  rw [h0, pow_one, Nat.add_comm, mul_comm (2 ^ 128)]
  exact congrArg (prev + ·) (congrArg (· * 2 ^ 128) (word_congr fun j _ => by simp))


theorem ones128_mul_eq (c : ℕ) : ones128 * c = W128 (fun _ => c) := by
  rw [ones128_eq, W128, W128, word_scale]; exact word_congr fun _ _ => one_mul _

theorem half128_eq (g : ℕ → ℕ) (M : ℕ) (hg : ∀ i < NROW, g i ≤ 2 * M) (hM : M < 128) :
    ((W128 g >>> 1) &&& (ones128 * 127)) = W128 (fun i => g i / 2) := by
  rw [ones128_mul_eq 127, show (127 : ℕ) = 2 ^ 7 - 1 by decide]; unfold W128
  rw [word_shift_mask (w := 128) (s := 1) (k := 7) g (fun i hi => (hg i hi).trans_lt (by omega)) (by decide)]
  exact word_congr fun i hi => by
    rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.mod_eq_of_lt (by have := hg i hi; omega)]


theorem half63_eq (g : ℕ → ℕ) (hg : ∀ i < NROW, g i ≤ 64) :
    ((W128 g >>> 1) &&& (ones128 * 63)) = W128 (fun i => g i / 2) := by
  rw [ones128_mul_eq 63, show (63 : ℕ) = 2 ^ 6 - 1 by decide]; unfold W128
  rw [word_shift_mask (w := 128) (s := 1) (k := 6) g (fun i hi => (hg i hi).trans_lt (by omega)) (by decide)]
  exact word_congr fun i hi => by
    rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.mod_eq_of_lt (by have := hg i hi; omega)]

theorem allLe128_sound {f g : ℕ → ℕ} (hf : ∀ i < NROW, f i < 2 ^ 127)
    (hg : ∀ i < NROW, g i < 2 ^ 127) (h : allLe128 (W128 f) (W128 g) = true) :
    ∀ i < NROW, f i ≤ g i := by
  unfold allLe128 at h; rw [beq_iff_eq, grd128_eq] at h; exact all_le 127 NROW f g hf hg h


noncomputable def PassesPart (q : ℕ) (pvf ef : ℕ → ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∃ (fs : List ((ℕ → ℕ) × (ℕ → ℕ))) (hflen : fs.length = ps.length),
    (∀ t (ht : t < ps.length),
      (ps[t]'ht).1 = W128 (fs[t]'(hflen.symm ▸ ht)).1 ∧
      (ps[t]'ht).2 = W128 (fs[t]'(hflen.symm ▸ ht)).2 ∧
      ∀ i < NROW, (fs[t]'(hflen.symm ▸ ht)).1 i ≤ BCUT ∧
        (fs[t]'(hflen.symm ▸ ht)).2 i ≤ 32 ∧ (fs[t]'(hflen.symm ▸ ht)).2 i ≤ (fs[t]'(hflen.symm ▸ ht)).1 i) ∧
    (∀ a, ∀ i < NROW, (∑ t : Fin fs.length, cntW9 q ((fs[t.val].1 i) - (fs[t.val].2 i)) (fs[t.val].1 i) a) =
      cntW9 q (pvf i) (ef i) a)


theorem rowPasses_part {q r prev : ℕ} {e : ℕ → ℕ}
    (heB : ∀ i < NROW, e i ≤ BCUT) (hprevB : prev ≤ BCUT)
    (hmono : ∀ i < NROW, (if i = 0 then prev else e (i - 1)) ≤ e i)
    (hw : ∀ i < NROW, e i - (if i = 0 then prev else e (i - 1)) ≤ rowWmax r) :
    PassesPart q (fun i => if i = 0 then prev else e (i - 1)) e (rowPasses r (W128 e) prev) := by
  let pvf := fun i => if i = 0 then prev else e (i - 1)
  let df := fun i => e i - pvf i
  unfold rowPasses; dsimp only
  rw [prevWord_eq (fun i hi => (heB i hi).trans_lt (by decide)) prev (hprevB.trans_lt (by decide)),
      W128_sub e pvf hmono]
  by_cases hr1 : r ≤ 211
  · rw [ite_eq_left hr1]
    refine ⟨[(e, df)], by simp, fun t ht => ?_, fun a i hi => ?_⟩
    · have : t = 0 := by simp at ht; omega
      subst this
      refine ⟨by simp, by simp [df], fun i hi => ?_⟩
      simp only [List.getElem_cons_zero]
      have h1 := hw i hi; unfold rowWmax at h1; rw [ite_eq_left hr1] at h1
      exact ⟨heB i hi, h1, Nat.sub_le _ _⟩
    · change ∑ t : Fin 1, _ = _
      simp only [Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero, df, pvf, Nat.sub_sub_self (hmono i hi)]
  · rw [ite_eq_right hr1]
    by_cases hr2 : r ≤ 222
    · rw [ite_eq_left hr2]
      have hd64 : ∀ i < NROW, df i ≤ 64 := fun i hi => by
        have h1 := hw i hi; unfold rowWmax at h1; rw [ite_eq_right hr1, ite_eq_left hr2] at h1; exact h1
      rw [half128_eq df 32 hd64 (by decide), W128_add,
          W128_sub df (fun i => df i / 2) (fun i _ => Nat.div_le_self _ _)]
      refine ⟨[(fun i => pvf i + df i / 2, fun i => df i / 2), (e, fun i => df i - df i / 2)], by simp,
        fun t ht => ?_, fun a i hi => ?_⟩
      · have ht2 : t < 2 := by simpa using ht
        interval_cases t
        · exact ⟨by simp [df, pvf], by simp [df, pvf], fun i hi => by simp only [List.getElem_cons_zero]; have := hd64 i hi; have := hmono i hi; have := heB i hi; dsimp [df, pvf] at *; omega⟩
        · exact ⟨by simp [df, pvf], by simp [df, pvf], fun i hi => by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; have := hd64 i hi; have := hmono i hi; have := heB i hi; dsimp [df, pvf] at *; omega⟩
      · change ∑ t : Fin 2, _ = _; rw [Fin.sum_univ_two]
        have h2 := hmono i hi
        simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [Nat.add_sub_cancel, show e i - (df i - df i / 2) = pvf i + df i / 2 by dsimp [df, pvf]; omega,
            cntW9_add (Nat.le_add_right _ _) (by dsimp [df, pvf]; omega)]
    · rw [ite_eq_right hr2]
      have hd128 : ∀ i < NROW, df i ≤ 128 := fun i hi => by
        have h1 := hw i hi; unfold rowWmax at h1; rw [ite_eq_right hr1, ite_eq_right hr2] at h1; exact h1
      let dh := fun i => df i / 2; let dr := fun i => df i - dh i
      have hdh64 : ∀ i < NROW, dh i ≤ 64 := fun i hi => by dsimp [dh]; have := hd128 i hi; omega
      have hdr64 : ∀ i < NROW, dr i ≤ 64 := fun i hi => by dsimp [dr, dh]; have := hd128 i hi; omega
      rw [half128_eq df 64 hd128 (by decide), W128_add, W128_sub df dh (fun i _ => Nat.div_le_self _ _),
          half63_eq dh hdh64, half63_eq dr hdr64, W128_add, W128_add,
          W128_sub dh (fun i => dh i / 2) (fun i _ => Nat.div_le_self _ _),
          W128_sub dr (fun i => dr i / 2) (fun i _ => Nat.div_le_self _ _)]
      let f0 := fun i => pvf i + dh i / 2
      let f1 := fun i => pvf i + dh i
      let f2 := fun i => pvf i + dh i + dr i / 2
      refine ⟨[(f0, fun i => dh i / 2), (f1, fun i => dh i - dh i / 2),
               (f2, fun i => dr i / 2), (e, fun i => dr i - dr i / 2)], by simp,
        fun t ht => ?_, fun a i hi => ?_⟩
      · have ht4 : t < 4 := by simpa using ht
        interval_cases t
        · exact ⟨by simp [f0, dh, dr, df, pvf], by simp [f0, dh, dr, df, pvf], fun i hi => by simp only [List.getElem_cons_zero]; have := hdh64 i hi; have := hmono i hi; have := heB i hi; dsimp [f0, dh, df, pvf] at *; omega⟩
        · exact ⟨by simp [f1, dh, dr, df, pvf], by simp [f1, dh, dr, df, pvf], fun i hi => by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; have := hdh64 i hi; have := hmono i hi; have := heB i hi; dsimp [f1, dh, df, pvf] at *; omega⟩
        · exact ⟨by simp [f2, dh, dr, df, pvf], by simp [f2, dh, dr, df, pvf], fun i hi => by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; have := hdr64 i hi; have := hmono i hi; have := heB i hi; dsimp [f2, dr, dh, df, pvf] at *; omega⟩
        · exact ⟨by simp [dh, dr, df, pvf], by simp [dh, dr, df, pvf], fun i hi => by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; have := hdr64 i hi; have := hmono i hi; have := heB i hi; dsimp [dr, dh, df, pvf] at *; omega⟩
      · change ∑ t : Fin 4, _ = _; rw [Fin.sum_univ_four]
        have h2 := hmono i hi
        have hfv2 : ((2 : Fin 4) : ℕ) = 2 := rfl; have hfv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
        simp only [Fin.val_zero, Fin.val_one, hfv2, hfv3, List.getElem_cons_zero, List.getElem_cons_succ]
        rw [show f0 i - dh i / 2 = pvf i by dsimp [f0, pvf]; omega,
            show f1 i - (dh i - dh i / 2) = f0 i by dsimp [f0, f1, dh, df, pvf]; omega,
            show f2 i - dr i / 2 = f1 i by dsimp [f1, f2, dr, dh, df, pvf]; omega,
            show e i - (dr i - dr i / 2) = f2 i by dsimp [f2, dr, dh, df, pvf]; omega,
            cntW9_add (by dsimp [f0, pvf]; omega) (by dsimp [f0, f1, dh, df, pvf]; omega),
            cntW9_add (by dsimp [f1, dh, df, pvf]; omega) (by dsimp [f1, f2, dr, dh, df, pvf]; omega),
            cntW9_add (by dsimp [f2, dr, dh, df, pvf]; omega) (by dsimp [f2, dr, dh, df, pvf]; omega)]


theorem rawEdge_lt_28 {j : ℕ} (hj : MicroGrid.anchor (j / 256) < 2 ^ 107) :
    MicroGrid.rawEdge j < 2 ^ 28 := by
  unfold MicroGrid.rawEdge MicroGrid.edge
  have ha_sh : MicroGrid.anchor (j / 256) / 2 ^ 49 < 2 ^ 58 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 49)).2 (hj.trans_le (by decide))
  have hs_lt : Nat.mod j 256 + 1 ≤ 256 := Nat.mod_lt j (by decide)
  have hg_lt : 2 * 524288 ^ 2 + 2 * 524288 * (Nat.mod j 256 + 1) + (Nat.mod j 256 + 1) ^ 2 < 2 ^ 40 := by
    have hsq : (Nat.mod j 256 + 1) ^ 2 ≤ 256 ^ 2 := Nat.pow_le_pow_left hs_lt 2
    have hml : 2 * 524288 * (Nat.mod j 256 + 1) ≤ 2 * 524288 * 256 := Nat.mul_le_mul_left _ hs_lt
    calc 2 * 524288 ^ 2 + 2 * 524288 * (Nat.mod j 256 + 1) + (Nat.mod j 256 + 1) ^ 2
        ≤ 2 * 524288 ^ 2 + 2 * 524288 * 256 + 256 ^ 2 := by omega
      _ < 2 ^ 40 := by decide
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 70)).2 ((Nat.mul_lt_mul'' ha_sh hg_lt).trans_le (by decide))


set_option maxRecDepth 200000 in
theorem rowEnds_sound {r : ℕ} (hr : r < 234) {v pv prev : ℕ}
    (h : rowEnds r = some (v, pv, prev)) :
    v = W128 (fun i => MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ∧
    pv = W128 (fun i => MicroGrid.left0 (baseOrigin + r * NROW + i)) ∧
    prev = (rowAnc r).2.2 ∧
    (∀ i < NROW, MicroGrid.left0 (baseOrigin + r * NROW + i) ≤ MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ∧
    (∀ i < NROW,
      MicroGrid.endpoint0 (baseOrigin + r * NROW + i) - MicroGrid.left0 (baseOrigin + r * NROW + i) ≤ rowWmax r) := by
  unfold rowEnds at h
  dsimp only at h
  have hite : ∀ {α : Type} {c : Bool} {x : Option α} {y : α},
      (if c = true then x else none) = some y → c = true ∧ x = some y := by
    intro _ c _ _ h; cases c <;> simp at h ⊢; exact h
  obtain ⟨hm1, h⟩ := hite h
  obtain ⟨hm2, h⟩ := hite h
  obtain ⟨hm3, h⟩ := hite h
  obtain ⟨hm4, h⟩ := hite h
  obtain ⟨ha_eq, hpr_eq, hpv_eq, _⟩ := rowAnc_spec r (by omega)
  simp only [ha_eq] at hm1 hm2 hm3 hm4
  have hanc_all : ∀ t < 2 ^ 7, MicroGrid.anchor (baseBlock + 128 * r + t) < 2 ^ 107 := fun t ht =>
    lt_of_le_of_lt (anchor_mono (by omega)) (rowAnc_spec 234 le_rfl).2.2.2
  have hblk := (block128_eq 7 (baseBlock + 128 * r) hanc_all).2
  have hraw_eq : (block128 7 (MicroGrid.anchor (baseBlock + 128 * r))).2 =
      W128 (fun i => MicroGrid.rawEdge (baseOrigin + r * NROW + i)) := by
    rw [hblk]; unfold W128
    rw [show 256 * 2 ^ 7 = NROW by decide]
    exact word_congr fun i _ => congrArg MicroGrid.rawEdge (by unfold baseBlock baseOrigin NROW; omega)
  have hraw_lt : ∀ i < NROW, MicroGrid.rawEdge (baseOrigin + r * NROW + i) < 2 ^ 28 := fun i hi =>
    rawEdge_lt_28 (lt_of_le_of_lt (anchor_mono (by unfold baseBlock baseOrigin NROW at *; omega))
      (rowAnc_spec 234 le_rfl).2.2.2)
  have hpr_lt : (rowAnc r).2.1 < 2 ^ 28 := by
    rw [hpr_eq]
    exact rawEdge_lt_28 (lt_of_le_of_lt (anchor_mono (by unfold baseBlock baseOrigin NROW; omega))
      (rowAnc_spec 234 le_rfl).2.2.2)
  rw [hraw_eq, prevWord_eq (fun i hi => (hraw_lt i hi).trans (by decide)) _ (hpr_lt.trans (by decide))] at hm1
  have hmono_raw := allLe128_sound
    (fun i hi => by split_ifs; exact hpr_lt.trans (by decide); exact (hraw_lt (i - 1) (by omega)).trans (by decide))
    (fun i hi => (hraw_lt i hi).trans (by decide)) hm1
  have hcl_eq : (if r = 233 then clampRow (block128 7 (MicroGrid.anchor (baseBlock + 128 * r))).2 23438
      else (block128 7 (MicroGrid.anchor (baseBlock + 128 * r))).2) =
      W128 (fun i => MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) := by
    rw [hraw_eq]
    by_cases hr233 : r = 233
    · rw [ite_eq_left hr233, clampRow_eq _ (fun i hi => (hraw_lt i hi).trans (by decide)) 23438 (by decide)]
      refine word_congr fun i hi => ?_
      unfold MicroGrid.endpoint0
      by_cases hi_keep : i < 23438
      · rw [ite_eq_left hi_keep]
        have hle_b : MicroGrid.rawEdge (baseOrigin + r * NROW + i) ≤ BCUT := by
          rw [hraw_eq, ite_eq_left hr233,
            clampRow_eq _ (fun j hj => (hraw_lt j hj).trans (by decide)) 23438 (by decide), ones128_mul_eq] at hm2
          have := allLe128_sound (fun j hj => by split_ifs; exact (hraw_lt j hj).trans (by decide); decide)
            (fun _ _ => by decide) hm2 i hi
          simpa [hi_keep] using this
        exact (min_eq_right hle_b).symm
      · rw [ite_eq_right hi_keep]
        have hge_b : BCUT ≤ MicroGrid.rawEdge (baseOrigin + 233 * NROW + i) := by
          have hlast : baseOrigin + 233 * NROW + 23438 = MicroGrid.last0 := by decide
          have hmono_k : ∀ k, 23438 ≤ k → k < NROW →
              MicroGrid.rawEdge (baseOrigin + 233 * NROW + 23438) ≤ MicroGrid.rawEdge (baseOrigin + 233 * NROW + k) := by
            intro k hk1 hk2
            induction k, hk1 using Nat.le_induction with
            | base => exact le_rfl
            | succ m hm ih =>
              have hstep := hmono_raw (m + 1) hk2
              simp only [hr233, show m + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel] at hstep
              exact (ih (by omega)).trans hstep
          exact MicroGrid.kEdgeLast.down.trans (hlast ▸ hmono_k i (by omega) hi)
        rw [hr233]; exact (min_eq_left hge_b).symm
    · rw [ite_eq_right hr233]; refine word_congr fun i hi => ?_
      rw [hraw_eq, ite_eq_right hr233, ones128_mul_eq] at hm2
      have hle_b := allLe128_sound (fun j hj => (hraw_lt j hj).trans (by decide))
        (fun _ _ => by decide) hm2 i hi
      exact (min_eq_right hle_b).symm
  have heB : ∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i) ≤ BCUT := fun _ _ => min_le_left ..
  have hpvB : (rowAnc r).2.2 ≤ BCUT := by
    rw [hpv_eq]; unfold MicroGrid.left0; split_ifs; · exact Nat.zero_le _
    · exact min_le_left ..
  have hpv_fn : ∀ i < NROW, (if i = 0 then (rowAnc r).2.2 else MicroGrid.endpoint0 (baseOrigin + r * NROW + (i - 1))) =
      MicroGrid.left0 (baseOrigin + r * NROW + i) := fun i _ => by
    split_ifs with hi0
    · subst hi0; rw [add_zero, hpv_eq]
    · unfold MicroGrid.left0; rw [ite_eq_right (by unfold baseOrigin; omega)]
      exact congrArg MicroGrid.endpoint0 (by omega)
  rw [hcl_eq, prevWord_eq (fun i hi => (heB i hi).trans_lt (by decide)) _ (hpvB.trans_lt (by decide))] at hm3 hm4
  have hmono_e := allLe128_sound
    (fun i hi => by split_ifs; exact hpvB.trans_lt (by decide); exact (heB (i - 1) (by omega)).trans_lt (by decide))
    (fun i hi => (heB i hi).trans_lt (by decide)) hm3
  have hmono_r : ∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i - 1) ≤
      MicroGrid.endpoint0 (baseOrigin + r * NROW + i) := fun i hi => by
    have hm := hmono_e i hi
    rw [hpv_fn i hi] at hm
    unfold MicroGrid.left0 at hm
    rwa [ite_eq_right (by unfold baseOrigin; omega)] at hm
  rw [W128_sub _ _ hmono_e, ones128_mul_eq] at hm4
  have hw_e := allLe128_sound
    (fun i hi => (Nat.sub_le _ _).trans_lt ((heB i hi).trans_lt (by decide)))
    (fun _ _ => by unfold rowWmax; split_ifs <;> decide) hm4
  simp only [ha_eq, hcl_eq] at h
  have ⟨hv, hpp⟩ := Prod.mk.inj (Option.some.inj h)
  have ⟨hpv, hprev⟩ := Prod.mk.inj hpp
  refine ⟨hv.symm, ?_, hprev.symm, fun i hi => by rw [← hpv_fn i hi]; exact hmono_e i hi,
    fun i hi => by rw [← hpv_fn i hi]; exact hw_e i hi⟩
  rw [← hpv]
  refine (prevWord_eq (fun i hi => (heB i hi).trans_lt (by decide)) _ (hpvB.trans_lt (by decide))).trans ?_
  refine word_congr fun i hi => ?_
  exact hpv_fn i hi


theorem cntW9_cell_lt16 {sp : ModSpec} (hsv : SpecValid sp) (hq5 : 5 ≤ sp.q) {r : ℕ} (hr : r < 234) {i : ℕ} (hi : i < NROW)
    (hw : MicroGrid.endpoint0 (baseOrigin + r * NROW + i) - MicroGrid.left0 (baseOrigin + r * NROW + i) ≤ 128)
    (a : ℕ) :
    cntW9 sp.q (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) a < 16 := by
  have hqge : 5 ≤ sp.q := hq5
  have hp := cntW9_le_pigeon (q := sp.q) (l := MicroGrid.left0 (baseOrigin + r * NROW + i))
    (e := MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (a := a) (by omega) hsv.2.2.1
  have hdiv : (MicroGrid.endpoint0 (baseOrigin + r * NROW + i) - MicroGrid.left0 (baseOrigin + r * NROW + i) +
      2 * sp.q - 1) / (2 * sp.q) ≤ 15 := Nat.div_le_of_le_mul (by omega)
  omega


theorem extractRowForSpec_sound {sp : ModSpec} (hsv : SpecValid sp) (hq5 : 5 ≤ sp.q)
    {b r : ℕ} (hb : b = 1 ∨ b = 2 ∨ b = 4) (hr : r < 234) {ps : List (ℕ × ℕ)} {rgs : List ℕ}
    (hpart : PassesPart sp.q
      (fun i => MicroGrid.left0 (baseOrigin + r * NROW + i))
      (fun i => MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ps)
    (hw128 : ∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i) -
      MicroGrid.left0 (baseOrigin + r * NROW + i) ≤ 128)
    (hrun : extractRowForSpec (mkGroupMasks b) (ps.map fun p => (p.1, liveW9 p.1 p.2)) sp = some rgs) :
    RowModValid sp r b rgs := by
  unfold extractRowForSpec at hrun
  obtain ⟨hlen, hget⟩ := mapOption_spec hrun
  have hclen : (classGroups sp).length = (sp.phi + 3) / 4 := by simp [classGroups]
  refine ⟨by rw [hlen, hclen], fun g hg => ?_⟩
  have hgi := hget g (by omega)
  have hcg : (classGroups sp)[g]'(by omega) =
      (if 4 * g < sp.phi then elemIdx sp (4 * g) else 1,
       if 4 * g + 1 < sp.phi then elemIdx sp (4 * g + 1) else 1,
       if 4 * g + 2 < sp.phi then elemIdx sp (4 * g + 2) else 1,
       if 4 * g + 3 < sp.phi then elemIdx sp (4 * g + 3) else 1) := by
    simp [classGroups]
  rw [hcg] at hgi
  set getA := fun c => if c < sp.phi then elemIdx sp c else 1
  have hsv_saved : SpecValid sp := hsv
  obtain ⟨hq9, hq51, hodd, _, hshMin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hel, _, _,
    hinv1, hinv2, hinv3, hbits, hqb, hpatsh, hmkpat, hpatlt⟩ := hsv
  have ha_ok : ∀ c, 1 ≤ getA c ∧ getA c < sp.q := fun c => by
    dsimp [getA]; split_ifs with hc
    · have := hel c hc; exact ⟨this.1, this.2.1⟩
    · omega
  obtain ⟨fs, hflen, hfs_spec, hfs_sum⟩ := hpart
  have hlm_eq : (ps.map fun p => (p.1, liveW9 p.1 p.2)).map (fun p => (p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)) =
      ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ) := by
    rw [List.map_map]; rfl
  rw [hlm_eq] at hgi
  have hpatOk : modPatOk sp.q sp.patQ := modPatOk_of_eq (by omega) hmkpat
  have hsg : sumGroup (ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ))
      (getA (4 * g)) (getA (4 * g + 1)) (getA (4 * g + 2)) (getA (4 * g + 3)) =
      W128 (pack4Fn 4
        (fun i => cntW9 sp.q (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (getA (4 * g)))
        (fun i => cntW9 sp.q (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (getA (4 * g + 1)))
        (fun i => cntW9 sp.q (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (getA (4 * g + 2)))
        (fun i => cntW9 sp.q (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) (getA (4 * g + 3)))) := by
    unfold sumGroup
    let el := (ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)).map
      fun p => extract4 p.1 p.2 (getA (4 * g)) (getA (4 * g + 1)) (getA (4 * g + 2)) (getA (4 * g + 3))
    let fp : ℕ → (ℕ → ℕ) × (ℕ → ℕ) := fun t => if h : t < fs.length then fs[t] else (fun _ => 0, fun _ => 0)
    have hel : ∀ t (ht : t < el.length), el[t] = W128 (fun i =>
        cntW9 sp.q ((fp t).1 i - (fp t).2 i) ((fp t).1 i) (getA (4 * g)) +
        16 * cntW9 sp.q ((fp t).1 i - (fp t).2 i) ((fp t).1 i) (getA (4 * g + 1)) +
        256 * cntW9 sp.q ((fp t).1 i - (fp t).2 i) ((fp t).1 i) (getA (4 * g + 2)) +
        4096 * cntW9 sp.q ((fp t).1 i - (fp t).2 i) ((fp t).1 i) (getA (4 * g + 3))) := by
      intro t ht
      have htp : t < ps.length := by simp [el] at ht; exact ht
      have htf : t < fs.length := by omega
      obtain ⟨hu, hd, hbd⟩ := hfs_spec t htp
      simp only [el, List.getElem_map]
      rw [hu, hd,
          liveW9_eq (fun i hi => (hbd i hi).1) (fun i hi => (hbd i hi).2.1),
          badP128_eq (fun i hi => (hbd i hi).1) (by omega) hq51 hinv1 hinv2 hinv3
            hbits hqb hpatsh]
      have hsub : ∀ i < NROW, (fs[t]'htf).1 i - ((fs[t]'htf).1 i - (fs[t]'htf).2 i) = (fs[t]'htf).2 i :=
        fun i hi => Nat.sub_sub_self (hbd i hi).2.2
      rw [show W128 (fun i => liveScalarW9 ((fs[t]'htf).2 i) ((fs[t]'htf).1 i)) =
          W128 (fun i => liveScalarW9 ((fs[t]'htf).1 i - ((fs[t]'htf).1 i - (fs[t]'htf).2 i)) ((fs[t]'htf).1 i)) from
          word_congr fun i hi => by rw [hsub i hi]]
      refine (extract4_eq (by omega) hq51 hodd hpatOk hpatlt (ha_ok _) (ha_ok _) (ha_ok _) (ha_ok _)
        (fun i _ => Nat.sub_le _ _) (fun i hi => by rw [hsub i hi]; exact (hbd i hi).2.1)).trans ?_
      exact word_congr fun i _ => by simp only [fp, dite_eq_left htf]
    rw [show List.foldl (fun acc p => acc + extract4 p.1 p.2 (getA (4 * g)) (getA (4 * g + 1)) (getA (4 * g + 2)) (getA (4 * g + 3))) 0
        (ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ)) = el.foldl (· + ·) 0 from
        (List.foldl_map ..).symm]
    rw [foldl_add_W128 el _ hel]
    refine word_congr fun i hi => ?_
    unfold pack4Fn; simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hre : ∀ a, (∑ t : Fin el.length, cntW9 sp.q ((fp t.val).1 i - (fp t.val).2 i) ((fp t.val).1 i) a) =
        cntW9 sp.q (MicroGrid.left0 (baseOrigin + r * NROW + i)) (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) a := fun a => by
      rw [← hfs_sum a i hi]
      have helf : el.length = fs.length := by simp [el, hflen]
      refine Finset.sum_bij (fun t _ => ⟨t.val, by omega⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
        (fun s _ => ⟨⟨s.val, by omega⟩, mem_univ _, Fin.ext rfl⟩)
        (fun t _ => by
          have htf : t.val < fs.length := by omega
          simp only [fp, dif_pos htf])
    rw [hre, hre, hre, hre]; try norm_num
  change foldAndPack4 sp.shMin b (getCM (mkGroupMasks b) sp.shMin)
    (sumGroup (ps.map fun p => (liveW9 p.1 p.2, badP128 p.1 sp.q sp.invQ sp.patQ sp.bitsQ))
      (getA (4 * g)) (getA (4 * g + 1)) (getA (4 * g + 2)) (getA (4 * g + 3))) = some _ at hgi
  rw [hsg] at hgi
  have hcnt16 : ∀ a, ∀ i < NROW, cntW9 sp.q (MicroGrid.left0 (baseOrigin + r * NROW + i))
      (MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) a < 16 := fun a i hi =>
    cntW9_cell_lt16 hsv_saved hq5 hr hi (hw128 i hi) a
  have hres := foldAndPack4_spec hshMin hb (fun i hi => ⟨hcnt16 _ i hi, hcnt16 _ i hi, hcnt16 _ i hi, hcnt16 _ i hi⟩) hgi
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact hres


set_option maxRecDepth 200000 in
theorem extractOneRowAll_sound {b bW r : ℕ} (hb : b = rowBits r) (hbW : bW = if r < 196 then 2 else 4)
    (hr : r < 234) {out : List (List ℕ)}
    (hrun : extractOneRowAllN (mkGroupMasks b) (mkGroupMasks bW) r = some out) :
    out.length = 12 ∧ (∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i - 1) ≤
      MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) ∧
    ∀ qi (hqi : qi < 12),
      RowModValid (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r
        (rowBitsOf (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)) r) (out.getD qi []) := by
  unfold extractOneRowAllN at hrun
  obtain ⟨⟨v, pv, prev⟩, hre, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨hv, hpv, hprev, hmono_e, hw_e⟩ := rowEnds_sound hr hre
  rw [hv] at hrun
  have heB : ∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i) ≤ BCUT := fun _ _ => min_le_left ..
  obtain ⟨_, _, hpv_eq, _⟩ := rowAnc_spec r (by omega)
  have hpvB : prev ≤ BCUT := by
    rw [hprev, hpv_eq]; unfold MicroGrid.left0; split_ifs
    · exact Nat.zero_le _
    · exact min_le_left ..
  have hpv_fn : ∀ i < NROW, (if i = 0 then prev else MicroGrid.endpoint0 (baseOrigin + r * NROW + (i - 1))) =
      MicroGrid.left0 (baseOrigin + r * NROW + i) := fun i _ => by
    split_ifs with hi0
    · subst hi0; rw [add_zero, hprev, hpv_eq]
    · unfold MicroGrid.left0; rw [ite_eq_right (by unfold baseOrigin; omega)]
      exact congrArg MicroGrid.endpoint0 (by omega)
  obtain ⟨holen, hoget⟩ := mapOption_spec hrun
  refine ⟨by rw [holen]; rfl, fun i hi => ?_, fun qi hqi => ?_⟩
  · have hm := hmono_e i hi
    unfold MicroGrid.left0 at hm
    rwa [ite_eq_right (by unfold baseOrigin; omega)] at hm
  · have hpart := rowPasses_part (q := (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)).q) heB hpvB
      (fun i hi => by rw [hpv_fn i hi]; exact hmono_e i hi)
      (fun i hi => by rw [hpv_fn i hi]; exact hw_e i hi)
    have hpart' : PassesPart (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)).q
        (fun i => MicroGrid.left0 (baseOrigin + r * NROW + i))
        (fun i => MicroGrid.endpoint0 (baseOrigin + r * NROW + i))
        (rowPasses r (W128 (fun i => MicroGrid.endpoint0 (baseOrigin + r * NROW + i))) prev) := by
      obtain ⟨fs, hfl, hfs, hsum⟩ := hpart
      exact ⟨fs, hfl, hfs, fun a i hi => (hsum a i hi).trans (congrArg (fun l => cntW9 _ l _ _) (hpv_fn i hi))⟩
    have hspv := specValid_of_idx qi hqi
    have hqrun := hoget qi (by simpa [allSpecs12] using hqi)
    rw [List.getD_eq_getElem _ _ (by rw [holen]; simpa [allSpecs12] using hqi)]
    have hw128 : ∀ i < NROW, MicroGrid.endpoint0 (baseOrigin + r * NROW + i) -
        MicroGrid.left0 (baseOrigin + r * NROW + i) ≤ 128 :=
      fun i hi => (hw_e i hi).trans (by unfold rowWmax; split_ifs <;> decide)
    have hqge5 : 5 ≤ (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)).q := by
      have hall : ∀ i (hi : i < allSpecs12.length), 5 ≤ allSpecs12[i].q := by decide
      exact hall qi (by simpa [allSpecs12] using hqi)
    by_cases hq5 : (allSpecs12[qi]'(by simpa [allSpecs12] using hqi)).q ≤ 5
    · rw [rowBitsOf_wide hq5, ← hbW]
      exact extractRowForSpec_sound hspv hqge5 (by rw [hbW]; split_ifs <;> simp) hr hpart' hw128
        (by simpa only [specGM, if_pos hq5] using hqrun)
    · rw [rowBitsOf_notWide hq5, ← hb]
      exact extractRowForSpec_sound hspv hqge5 (by rw [hb]; exact rowBits_cases r) hr hpart' hw128
        (by simpa only [specGM, if_neg hq5] using hqrun)


theorem bin0_eq_iff_Ioc {m j : ℕ}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (hm1 : 29 ≤ m) (hm2 : m ≤ BCUT) (hj1 : baseOrigin ≤ j) (hj2 : j < baseOrigin + 234 * NROW) :
    MicroGrid.bin0 m = j ↔ MicroGrid.left0 j < m ∧ m ≤ MicroGrid.endpoint0 j := by
  have hmono_le : ∀ a b, baseOrigin - 1 ≤ a → a ≤ b → b < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 a ≤ MicroGrid.endpoint0 b := by
    intro a b ha hab hb
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (hmono k (by omega) (by omega))
  have hne0 : j ≠ 0 := by unfold baseOrigin at hj1; omega
  have hleft : MicroGrid.left0 j = MicroGrid.endpoint0 (j - 1) := by unfold MicroGrid.left0; simp [hne0]
  rw [hleft]
  constructor
  · intro heq
    refine ⟨?_, heq ▸ MicroGrid.bin0_within hm2⟩
    by_contra! hle
    have hmin := MicroGrid.bin0_minimal hm2 hle
    omega
  · rintro ⟨hlt, hle⟩
    have hle_bin := MicroGrid.bin0_minimal hm2 hle
    by_contra hne
    have hge_first := MicroGrid.bin0_ge_first0 hm1 hm2
    have hge_base : baseOrigin - 1 ≤ MicroGrid.bin0 m := by unfold baseOrigin MicroGrid.first0 at *; omega
    have h1 := hmono_le (MicroGrid.bin0 m) (j - 1) hge_base (by omega) (by omega)
    have h2 := MicroGrid.bin0_within hm2
    omega


theorem sum_tuple1_eq (B : ℕ) (f : ℕ → ℕ) :
    (∑ t : Tuple B 1, f (aval (t 0))) =
      ∑ m ∈ (Icc 2 B).filter (fun m => m.Coprime W9), f m := by
  refine Finset.sum_bij (fun t _ => aval (t 0)) ?_ ?_ ?_ ?_
  · intro t _; exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(t 0).prop.1, aval_le (t 0)⟩, (t 0).prop.2⟩
  · intro t1 _ t2 _ h; funext i; fin_cases i; exact Subtype.ext (Fin.ext h)
  · intro m hm
    obtain ⟨hI, hcop⟩ := mem_filter.mp hm
    obtain ⟨h2, hB⟩ := mem_Icc.mp hI
    exact ⟨fun _ => ⟨⟨m, Nat.lt_succ_of_le hB⟩, Nat.lt_of_lt_of_le Nat.one_lt_two h2, hcop⟩, mem_univ _, rfl⟩
  · intro _ _; rfl


theorem cntW9_eq_countQ1 {q a j : ℕ}
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    (ha : a < q) (hj1 : baseOrigin ≤ j) (hj2 : j < baseOrigin + 234 * NROW) :
    cntW9 q (MicroGrid.left0 j) (MicroGrid.endpoint0 j) a = countQ q BCUT MicroGrid.bin0 1 a j := by
  have hmono_le : ∀ u v, baseOrigin - 1 ≤ u → u ≤ v → v < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 u ≤ MicroGrid.endpoint0 v := by
    intro u v hu huv hv
    induction v, huv using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (hmono k (by omega) (by omega))
  have h28 : 28 ≤ MicroGrid.left0 j := by
    unfold MicroGrid.left0
    have hne : j ≠ 0 := by unfold baseOrigin at hj1; omega
    rw [ite_eq_right hne]
    have h0 : MicroGrid.endpoint0 (baseOrigin - 1) = 28 := by
      have hr0 := (rowAnc_spec 0 (by decide)).2.1
      simp only [zero_mul, add_zero, rowAnc] at hr0
      unfold MicroGrid.endpoint0; rw [← hr0]; decide
    rw [← h0]; exact hmono_le (baseOrigin - 1) (j - 1) le_rfl (by omega) (by omega)
  unfold cntW9 countQ
  have hRHS : (∑ t : Tuple BCUT 1, if tindex MicroGrid.bin0 t = j ∧ Nat.mod (tprod t) q = Nat.mod a q then 1 else 0) =
      ∑ m ∈ (Icc 2 BCUT).filter (fun m => m.Coprime W9), if MicroGrid.bin0 m = j ∧ m % q = a then 1 else 0 := by
    rw [← sum_tuple1_eq BCUT]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [tindex, tprod, Fin.sum_univ_one, Fin.prod_univ_one]
    change (if MicroGrid.bin0 (aval (t 0)) = j ∧ aval (t 0) % q = a % q then 1 else 0) = _
    simp only [Nat.mod_eq_of_lt ha]
  rw [hRHS, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
  refine congrArg Finset.card (Finset.ext fun m => ?_)
  simp only [mem_filter, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨⟨hl, hu⟩, hcop, hmod⟩
    have hm29 : 29 ≤ m := by omega
    have hmB : m ≤ BCUT := hu.trans (min_le_left _ _)
    exact ⟨⟨by omega, hmB⟩, hcop, (bin0_eq_iff_Ioc hmono hm29 hmB hj1 hj2).mpr ⟨hl, hu⟩, hmod⟩
  · rintro ⟨⟨h2, hB⟩, hcop, hbin, hmod⟩
    have hm29 : 29 ≤ m := min_rough_W9 (by omega) hcop
    exact ⟨(bin0_eq_iff_Ioc hmono hm29 hB hj1 hj2).mp hbin, hcop, hmod⟩


theorem sum_countQ1_eq_wheelCountQ {q a sh : ℕ} (hq : 1 < q) (ha : a < q) (hsh : sh ≤ 4) :
    wheelCountQ W9 q a BCUT =
      (if a = 1 then 1 else 0) + ∑ s ∈ range (totalLenQ sh), countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s) := by
  have hsum_atoms : (∑ s ∈ range (totalLenQ sh),
      countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s)) =
      ((Icc 2 BCUT).filter fun m => m.Coprime W9 ∧ Nat.mod m q = Nat.mod a q).card := by
    unfold countQ; rw [Finset.sum_comm]
    have h1 : ∀ tup : Tuple BCUT 1,
        (∑ s ∈ range (totalLenQ sh),
          if tindex (MicroGrid.binQ sh) tup = origQ sh + s ∧
            Nat.mod (tprod tup) q = Nat.mod a q then 1 else 0) =
        if Nat.mod (tprod tup) q = Nat.mod a q then 1 else 0 := by
      intro tup
      have hm29 := aval_ge29 (tup 0); have hmB := aval_le (tup 0)
      have hge := MicroGrid.bin0_ge_first0 hm29 hmB
      have hle := MicroGrid.bin0_le_last0 hmB
      have hbq_ge : origQ sh ≤ MicroGrid.binQ sh (aval (tup 0)) := by
        unfold origQ MicroGrid.binQ; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        exact Nat.div_le_div_right (by unfold baseOrigin MicroGrid.first0 at *; omega)
      have hbq_lt : MicroGrid.binQ sh (aval (tup 0)) < origQ sh + totalLenQ sh := by
        unfold origQ MicroGrid.binQ totalLenQ rowLenQ
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        unfold baseOrigin NROW MicroGrid.last0 at *; interval_cases sh <;> omega
      by_cases hmod : Nat.mod (tprod tup) q = Nat.mod a q
      · simp only [hmod, and_true, ↓reduceIte, tindex, Fin.sum_univ_one]
        let s0 := MicroGrid.binQ sh (aval (tup 0)) - origQ sh
        rw [Finset.sum_eq_single_of_mem s0 (mem_range.mpr (by omega))]
        · rw [ite_eq_left (by omega)]
        · intro s _ hne; rw [ite_eq_right (by omega)]
      · simp [hmod]
    rw [Finset.sum_congr rfl fun tup _ => h1 tup]
    have hconv : (∑ tup : Tuple BCUT 1, if Nat.mod (tprod tup) q = Nat.mod a q then 1 else 0) =
        ∑ m ∈ (Icc 2 BCUT).filter (fun m => m.Coprime W9), if Nat.mod m q = Nat.mod a q then 1 else 0 := by
      rw [← sum_tuple1_eq BCUT]; exact Finset.sum_congr rfl fun tup _ => by simp only [tprod, Fin.prod_univ_one]
    rw [hconv, Finset.sum_boole, Nat.cast_id, Finset.filter_filter]
  rw [hsum_atoms]; unfold wheelCountQ
  have hsplit : Icc 1 BCUT = insert 1 (Icc 2 BCUT) := by
    ext m; simp only [mem_Icc, mem_insert]; unfold BCUT; omega
  have h1not : (1 : ℕ) ∉ Icc 2 BCUT := by simp
  rw [hsplit, Finset.filter_insert]
  have h1cond : ((1 : ℕ).Coprime W9 ∧ Nat.mod 1 q = Nat.mod a q) ↔ a = 1 := by
    refine ⟨fun h => ?_, fun h => ⟨Nat.coprime_one_left W9, by rw [h]⟩⟩
    have hm := h.2; change 1 % q = a % q at hm
    rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt ha] at hm; exact hm.symm
  by_cases hc1 : a = 1
  · rw [ite_eq_left (h1cond.mpr hc1), ite_eq_left hc1,
      Finset.card_insert_of_notMem (fun hm => h1not (mem_filter.mp hm).1)]; omega
  · rw [ite_eq_right (fun h => hc1 (h1cond.mp h)), ite_eq_right hc1]; omega


theorem mono_of_rows (hr : ∀ r < 234, ∀ i < NROW,
    MicroGrid.endpoint0 (baseOrigin + r * NROW + i - 1) ≤ MicroGrid.endpoint0 (baseOrigin + r * NROW + i)) :
    ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1) := by
  intro k hk1 hk2
  let d := k + 1 - baseOrigin
  have hd : d < 234 * NROW := by omega
  have h := hr (d / NROW) (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) (d % NROW) (Nat.mod_lt d (by decide))
  have heq : baseOrigin + d / NROW * NROW + d % NROW = k + 1 := by
    have hdm := Nat.div_add_mod d NROW; rw [mul_comm] at hdm; omega
  rwa [heq, Nat.add_sub_cancel] at h



end
end RowSieve
end F260
