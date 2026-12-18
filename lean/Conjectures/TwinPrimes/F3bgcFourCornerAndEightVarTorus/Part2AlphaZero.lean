import Mathlib
import Conjectures.Goldbach.TgfqtShort.ToricWeight

/-
Part 2 (alpha = 0 case) of F3bgcFourCornerAndEightVarTorus:
Bounds the five-variable torus exponential sum
  sum_{k, z_0..z_3 in F^*} psi(sum_i (z_i + c_i * k / z_i))
for pairwise distinct nonzero c_0..c_3 in char 3 with c_0 + c_3 = c_1 + c_2,
directly via TgfqtShortProof.Toric.Spin.bound on a 5D unimodular fan.
-/

noncomputable section

namespace F3bgcFourCorner

open Finset Dwork
open scoped Classical BigOperators
open TgfqtShortProof.Toric

section Fan0

def ray0 : Fin 4 ⊕ Fin 4 → Fin 5 → ℤ
  | .inl i => Pi.single i.succ 1
  | .inr i => Pi.single 0 1 - Pi.single i.succ 1

def lin0 : Fin 5 → ℤ := ![2, 1, 1, 1, 1]

lemma lin0_zero : lin0 0 = 2 := rfl
lemma lin0_succ (i : Fin 4) : lin0 i.succ = 1 := by fin_cases i <;> rfl

lemma ray0_unit (e : Fin 4 ⊕ Fin 4) : ∑ j : Fin 5, lin0 j * ray0 e j = 1 := by
  cases e with
  | inl i =>
    rw [ray0]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    exact lin0_succ i
  | inr i =>
    rw [ray0]
    simp only [Pi.sub_apply, Pi.single_apply, mul_sub, sum_sub_distrib, mul_ite, mul_one,
      mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [lin0_zero, lin0_succ i]
    norm_num

lemma ray0_full : Submodule.span ℚ (Set.range (castQ (Fin 5) ∘ ray0)) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = ∑ j : Fin 5, v j • (Pi.single j (1 : ℚ) : Fin 5 → ℚ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  refine Fin.cases ?_ ?_ j
  · have hsum : (Pi.single (0 : Fin 5) (1 : ℚ) : Fin 5 → ℚ) =
        castQ (Fin 5) (ray0 (.inl 0)) + castQ (Fin 5) (ray0 (.inr 0)) := by
      ext k
      simp only [Pi.add_apply, coord_cast, ray0, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> norm_num
    rw [hsum]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨.inl 0, rfl⟩)
      (Submodule.subset_span ⟨.inr 0, rfl⟩)
  · intro i
    have heq : (Pi.single i.succ (1 : ℚ) : Fin 5 → ℚ) = castQ (Fin 5) (ray0 (.inl i)) := by
      ext k
      simp only [coord_cast, ray0, Pi.single_apply]
      split_ifs <;> norm_num
    rw [heq]
    exact Submodule.subset_span ⟨.inl i, rfl⟩

def fan0 : Fan (Fin 5) (Fin 4 ⊕ Fin 4) where
  ray := ray0
  linear := lin0
  unit := ray0_unit
  full := ray0_full

lemma fan0_ray_inj : Function.Injective fan0.ray := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      congr 1
      have hk := congrFun h i.succ
      simp only [fan0, ray0, Pi.single_apply, if_pos rfl] at hk
      by_contra hne
      have hne' : j.succ ≠ i.succ := fun e => hne (Fin.succ_injective _ e).symm
      rw [if_neg hne'.symm] at hk
      exact one_ne_zero hk
    | inr j =>
      have h0 := congrFun h 0
      simp only [fan0, ray0, Pi.sub_apply, Pi.single_apply, (Fin.succ_ne_zero _).symm,
        ite_false, ite_true, sub_zero] at h0
      exact absurd h0 (by decide)
  | inr i =>
    cases b with
    | inl j =>
      have h0 := congrFun h 0
      simp only [fan0, ray0, Pi.sub_apply, Pi.single_apply, (Fin.succ_ne_zero _).symm,
        ite_false, ite_true, sub_zero] at h0
      exact absurd h0 (by decide)
    | inr j =>
      congr 1
      have hk := congrFun h i.succ
      simp only [fan0, ray0, Pi.sub_apply, Pi.single_apply, Fin.succ_ne_zero, ite_false,
        ite_true, zero_sub] at hk
      by_contra hne
      have hne' : j.succ ≠ i.succ := fun e => hne (Fin.succ_injective _ e).symm
      rw [if_neg hne'.symm] at hk
      norm_num at hk

def mark0 : Fin 5 → Fin 4 ⊕ Fin 4 := ![.inr 0, .inl 0, .inl 1, .inl 2, .inl 3]

lemma fan0_marking : fan0.marking (p := 3) mark0 := by
  intro x y h
  have hs : ∀ i : Fin 4, x (singleZ i.succ) = y (singleZ i.succ) := by
    intro i
    have hi := h i.succ
    have hm : mark0 i.succ = .inl i := by fin_cases i <;> rfl
    rw [hm] at hi
    convert hi using 2 <;> (ext k; simp [singleZ, fan0, ray0, Pi.single_apply])
  have h0 : x (singleZ 0) = y (singleZ 0) := by
    have heq : singleZ (0 : Fin 5) = fan0.ray (mark0 0) + fan0.ray (mark0 1) := by
      ext k
      simp only [singleZ, Pi.add_apply, fan0, mark0, Matrix.cons_val_zero, Matrix.cons_val_one,
        ray0, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> norm_num
    rw [heq, x.map_add_eq_mul, y.map_add_eq_mul, h 0, h 1]
  have hall : ∀ j : Fin 5, x (singleZ j) = y (singleZ j) := by
    intro j; exact Fin.cases h0 hs j
  apply AddChar.ext
  intro m
  rw [char_expansion x m, char_expansion y m]
  exact prod_congr rfl fun j _ => congrArg (· ^ m j) (hall j)

lemma fan0_unimod : fan0.unimod := by
  intro P
  let Aplus : Finset (Fin 4) := univ.filter fun i => P.onFace (fan0.point (.inl i))
  let Aminus : Finset (Fin 4) := univ.filter fun i => P.onFace (fan0.point (.inr i))
  let Ainter : Finset (Fin 4) := Aplus ∩ Aminus
  by_cases hne : Ainter.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    have hi₀p : i₀ ∈ Aplus := (mem_inter.mp hi₀).1
    have hi₀m : i₀ ∈ Aminus := (mem_inter.mp hi₀).2
    let Adiff : Finset (Fin 4) := Aminus \ Aplus
    let box : Finset (Fin 4 ⊕ Fin 4) :=
      insert (.inr i₀) (Aplus.image Sum.inl ∪ Adiff.image Sum.inr)
    let fAnchor : (Fin 5 → ℤ) →+ ℤ :=
      { toFun := fun m => m 0 + ∑ j ∈ Adiff, m j.succ
        map_zero' := by simp
        map_add' := fun a b => by simp only [Pi.add_apply, sum_add_distrib]; ring }
    let fInl0 : (Fin 5 → ℤ) →+ ℤ :=
      { toFun := fun m => m 0 + m i₀.succ + ∑ j ∈ Adiff, m j.succ
        map_zero' := by simp
        map_add' := fun a b => by simp only [Pi.add_apply, sum_add_distrib]; ring }
    let fCoord (i : Fin 4) : (Fin 5 → ℤ) →+ ℤ :=
      { toFun := fun m => m i.succ
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let fNegCoord (i : Fin 4) : (Fin 5 → ℤ) →+ ℤ :=
      { toFun := fun m => -m i.succ
        map_zero' := by simp
        map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
    let dual : Fin 4 ⊕ Fin 4 → (Fin 5 → ℤ) →+ ℤ
      | .inl i => if i = i₀ then fInl0 else fCoord i
      | .inr i => if i = i₀ then fAnchor else fNegCoord i
    have hdiff_sum_inl : ∀ k : Fin 4, (∑ j ∈ Adiff, ray0 (.inl k) j.succ) =
        if k ∈ Adiff then 1 else 0 := by
      intro k
      simp only [ray0, Pi.single_apply, Fin.succ_inj, sum_ite_eq']
    have hdiff_sum_inr : ∀ k : Fin 4, (∑ j ∈ Adiff, ray0 (.inr k) j.succ) =
        if k ∈ Adiff then -1 else 0 := by
      intro k
      simp only [ray0, Pi.sub_apply, Pi.single_apply, Fin.succ_ne_zero, ite_false, zero_sub,
        Fin.succ_inj, sum_neg_distrib, sum_ite_eq']
      split_ifs <;> simp
    have hi₀_not_diff : i₀ ∉ Adiff := fun h => (mem_sdiff.mp h).2 hi₀p
    have hsupp : ∀ e ∈ box, P.onFace (fan0.point e) := by
      intro e he
      rcases mem_insert.mp he with rfl | he'
      · exact (mem_filter.mp hi₀m).2
      · rcases mem_union.mp he' with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
          exact (mem_filter.mp hi).2
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
          exact (mem_filter.mp (mem_sdiff.mp hi).1).2
    have hmem_box_inl : ∀ i : Fin 4, Sum.inl i ∈ box ↔ i ∈ Aplus := by
      intro i
      simp only [box, mem_insert, mem_union, mem_image, reduceCtorEq, false_or]
      constructor
      · rintro (⟨k, hk, he⟩ | ⟨k, _, he⟩)
        · exact Sum.inl.inj he ▸ hk
        · cases he
      · intro hi; exact Or.inl ⟨i, hi, rfl⟩
    have hmem_box_inr : ∀ i : Fin 4, Sum.inr i ∈ box ↔ i = i₀ ∨ i ∈ Adiff := by
      intro i
      simp only [box, mem_insert, mem_union, mem_image, Sum.inr.injEq, reduceCtorEq]
      constructor
      · rintro (rfl | ⟨k, _, he⟩ | ⟨k, hk, he⟩)
        · exact Or.inl rfl
        · cases he
        · exact Or.inr (he ▸ hk)
      · rintro (rfl | hi)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, hi, rfl⟩)
    have hunit : ∀ a ∈ box, ∀ b ∈ box, dual a (fan0.ray b) = if a = b then 1 else 0 := by
      intro a ha b hb
      cases a with
      | inl i =>
        have hi : i ∈ Aplus := (hmem_box_inl i).mp ha
        cases b with
        | inl j =>
          have hj : j ∈ Aplus := (hmem_box_inl j).mp hb
          have hj_nd : j ∉ Adiff := fun h => (mem_sdiff.mp h).2 hj
          by_cases hi0 : i = i₀
          · subst i
            simp only [dual, ite_true, fInl0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0]
            rw [hdiff_sum_inl, if_neg hj_nd, add_zero]
            simp only [ray0, Pi.single_apply, (Fin.succ_ne_zero _).symm, ite_false, zero_add,
              Fin.succ_inj, Sum.inl.injEq]
          · simp only [dual, if_neg hi0, fCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0,
              ray0, Pi.single_apply, Fin.succ_inj, Sum.inl.injEq]
        | inr j =>
          have hj := (hmem_box_inr j).mp hb
          rw [if_neg (by intro h; cases h)]
          by_cases hi0 : i = i₀
          · subst i
            simp only [dual, ite_true, fInl0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0]
            rw [hdiff_sum_inr]
            rcases hj with hj0 | hjd
            · subst j
              simp only [if_neg hi₀_not_diff, add_zero, ray0, Pi.sub_apply, Pi.single_apply,
                ite_true, (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero, ite_false, sub_zero,
                zero_sub]
              norm_num
            · have hjne : j ≠ i₀ := fun e => hi₀_not_diff (e ▸ hjd)
              simp only [if_pos hjd, ray0, Pi.sub_apply, Pi.single_apply, ite_true,
                (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero, ite_false, sub_zero, Fin.succ_inj,
                if_neg hjne.symm]
              norm_num
          · simp only [dual, if_neg hi0, fCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0,
              ray0, Pi.sub_apply, Pi.single_apply, Fin.succ_ne_zero, ite_false, zero_sub,
              Fin.succ_inj]
            rcases hj with hj0 | hjd
            · subst j; simp [hi0]
            · have hne : j ≠ i := fun e => (mem_sdiff.mp hjd).2 (e ▸ hi)
              simp [hne.symm]
      | inr i =>
        have hi := (hmem_box_inr i).mp ha
        cases b with
        | inl j =>
          have hj : j ∈ Aplus := (hmem_box_inl j).mp hb
          have hj_nd : j ∉ Adiff := fun h => (mem_sdiff.mp h).2 hj
          rw [if_neg (by intro h; cases h)]
          by_cases hi0 : i = i₀
          · subst i
            simp only [dual, ite_true, fAnchor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0]
            rw [hdiff_sum_inl, if_neg hj_nd, add_zero]
            simp only [ray0, Pi.single_apply, (Fin.succ_ne_zero _).symm, ite_false]
          · have hid : i ∈ Adiff := hi.resolve_left hi0
            have hne : j ≠ i := fun e => (mem_sdiff.mp hid).2 (e ▸ hj)
            simp only [dual, if_neg hi0, fNegCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0,
              ray0, Pi.single_apply, Fin.succ_inj, if_neg hne.symm, neg_zero]
        | inr j =>
          have hj := (hmem_box_inr j).mp hb
          by_cases hi0 : i = i₀
          · subst i
            simp only [dual, ite_true, fAnchor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0,
              Sum.inr.injEq]
            rw [hdiff_sum_inr]
            rcases hj with hj0 | hjd
            · subst j
              simp only [if_neg hi₀_not_diff, add_zero, ray0, Pi.sub_apply, Pi.single_apply,
                ite_true, (Fin.succ_ne_zero _).symm, ite_false, sub_zero]
            · have hjne : j ≠ i₀ := fun e => hi₀_not_diff (e ▸ hjd)
              simp only [if_pos hjd, ray0, Pi.sub_apply, Pi.single_apply, ite_true,
                (Fin.succ_ne_zero _).symm, ite_false, sub_zero, if_neg hjne.symm]
              norm_num
          · have hid : i ∈ Adiff := hi.resolve_left hi0
            simp only [dual, if_neg hi0, fNegCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0,
              ray0, Pi.sub_apply, Pi.single_apply, Fin.succ_ne_zero, ite_false, zero_sub,
              neg_neg, Fin.succ_inj, Sum.inr.injEq]
    refine ⟨⟨box, dual, hsupp, fun a ha b hb => (hunit a ha b hb).trans (by split_ifs <;> rfl), ?_⟩⟩
    intro e he
    by_cases heb : e ∈ box
    · rw [sum_congr rfl fun a ha => by rw [hunit a ha e heb]]
      simp [heb]
    · cases e with
      | inl i =>
        exfalso
        exact heb ((hmem_box_inl i).mpr (mem_filter.mpr ⟨mem_univ i, he⟩))
      | inr i =>
        have him : i ∈ Aminus := mem_filter.mpr ⟨mem_univ i, he⟩
        have hine : i ≠ i₀ := fun h => heb ((hmem_box_inr i).mpr (Or.inl h))
        have hip : i ∈ Aplus := by
          by_contra hnp
          exact heb ((hmem_box_inr i).mpr (Or.inr (mem_sdiff.mpr ⟨him, hnp⟩)))
        have hi_nd : i ∉ Adiff := fun h => (mem_sdiff.mp h).2 hip
        have hval : ∀ a ∈ box, dual a (fan0.ray (.inr i)) =
            if a = .inr i₀ then 1 else if a = .inl i₀ then 1 else if a = .inl i then -1 else 0 := by
          intro a ha
          cases a with
          | inl k =>
            by_cases hk0 : k = i₀
            · subst k
              simp only [dual, ite_true, fInl0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0]
              rw [hdiff_sum_inr, if_neg hi_nd, add_zero]
              simp only [ray0, Pi.sub_apply, Pi.single_apply, ite_true,
                (Fin.succ_ne_zero _).symm, Fin.succ_ne_zero, ite_false, sub_zero, Fin.succ_inj,
                if_neg hine.symm, reduceCtorEq]
              norm_num
            · simp only [dual, if_neg hk0, fCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0,
                ray0, Pi.sub_apply, Pi.single_apply, Fin.succ_ne_zero, ite_false, zero_sub,
                Fin.succ_inj, reduceCtorEq, Sum.inl.injEq]
              by_cases hki : k = i
              · subst k; simp [hk0]
              · simp [hk0, hki, Ne.symm hki]
          | inr k =>
            by_cases hk0 : k = i₀
            · subst k
              simp only [dual, ite_true, fAnchor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0]
              rw [hdiff_sum_inr, if_neg hi_nd, add_zero]
              simp only [ray0, Pi.sub_apply, Pi.single_apply, ite_true,
                (Fin.succ_ne_zero _).symm, ite_false, sub_zero]
            · have hkd : k ∈ Adiff := ((hmem_box_inr k).mp ha).resolve_left hk0
              have hki : k ≠ i := fun e => (mem_sdiff.mp hkd).2 (e ▸ hip)
              simp only [dual, if_neg hk0, fNegCoord, AddMonoidHom.coe_mk, ZeroHom.coe_mk, fan0,
                ray0, Pi.sub_apply, Pi.single_apply, Fin.succ_ne_zero, ite_false, zero_sub,
                neg_neg, Fin.succ_inj, reduceCtorEq, Sum.inr.injEq]
              simp [hk0, hki]
        rw [sum_congr rfl fun a ha => by rw [hval a ha]]
        have hm1 : Sum.inr i₀ ∈ box := (hmem_box_inr i₀).mpr (Or.inl rfl)
        have hm2 : Sum.inl i₀ ∈ box := (hmem_box_inl i₀).mpr hi₀p
        have hm3 : Sum.inl i ∈ box := (hmem_box_inl i).mpr hip
        have hsum_eval : (∑ a ∈ box,
            (if a = .inr i₀ then (1 : ℤ) else if a = .inl i₀ then 1 else if a = .inl i then -1 else 0) •
              fan0.ray a) = fan0.ray (.inr i₀) + fan0.ray (.inl i₀) - fan0.ray (.inl i) := by
          rw [← add_sum_erase _ _ hm1]
          have hm2' : Sum.inl i₀ ∈ box.erase (.inr i₀) := mem_erase.mpr ⟨Sum.inl_ne_inr, hm2⟩
          rw [← add_sum_erase _ _ hm2']
          have hm3' : Sum.inl i ∈ (box.erase (.inr i₀)).erase (.inl i₀) :=
            mem_erase.mpr ⟨fun h => hine (Sum.inl.inj h), mem_erase.mpr ⟨Sum.inl_ne_inr, hm3⟩⟩
          rw [← add_sum_erase _ _ hm3']
          have hrest : ∑ a ∈ ((box.erase (.inr i₀)).erase (.inl i₀)).erase (.inl i),
              (if a = .inr i₀ then (1 : ℤ) else if a = .inl i₀ then 1 else if a = .inl i then -1 else 0) •
                fan0.ray a = 0 := by
            apply sum_eq_zero
            intro a ha
            have ha3 := (mem_erase.mp ha).1
            have ha2 := (mem_erase.mp (mem_erase.mp ha).2).1
            have ha1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp ha).2).2).1
            simp [ha1, ha2, ha3]
          rw [hrest, add_zero]
          simp only [ite_true, one_smul, neg_smul, reduceCtorEq, ite_false, Sum.inl.injEq,
            if_neg hine]
          abel
        rw [hsum_eval]
        ext k
        simp only [Pi.sub_apply, Pi.add_apply, fan0, ray0, Pi.single_apply]
        ring
  · rw [not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint Aplus Aminus := Finset.disjoint_iff_inter_eq_empty.mpr hne
    let box : Finset (Fin 4 ⊕ Fin 4) := Aplus.image Sum.inl ∪ Aminus.image Sum.inr
    let dual : Fin 4 ⊕ Fin 4 → (Fin 5 → ℤ) →+ ℤ
      | .inl i => { toFun := fun m => m i.succ, map_zero' := rfl, map_add' := fun _ _ => rfl }
      | .inr i => { toFun := fun m => -m i.succ, map_zero' := by simp,
                    map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
    have hsupp : ∀ e ∈ box, P.onFace (fan0.point e) := by
      intro e he
      rcases mem_union.mp he with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1; exact (mem_filter.mp hi).2
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2; exact (mem_filter.mp hi).2
    have hunit : ∀ a ∈ box, ∀ b ∈ box, dual a (fan0.ray b) = if a = b then 1 else 0 := by
      intro a ha b hb
      rcases mem_union.mp ha with h1 | h2 <;> rcases mem_union.mp hb with h3 | h4
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h1
        obtain ⟨j, _, rfl⟩ := mem_image.mp h3
        simp [dual, fan0, ray0, Pi.single_apply, eq_comm]
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h4
        have hne' : i ≠ j := fun e => Finset.disjoint_left.mp hdisj hi (e ▸ hj)
        simp [dual, fan0, ray0, Pi.single_apply, hne'.symm]
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp h2
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h3
        have hne' : i ≠ j := fun e => Finset.disjoint_right.mp hdisj hi (e ▸ hj)
        simp [dual, fan0, ray0, Pi.single_apply, hne'.symm]
      · obtain ⟨i, _, rfl⟩ := mem_image.mp h2
        obtain ⟨j, _, rfl⟩ := mem_image.mp h4
        simp [dual, fan0, ray0, Pi.single_apply, eq_comm]
    refine ⟨⟨box, dual, hsupp, fun a ha b hb => (hunit a ha b hb).trans (by split_ifs <;> rfl), ?_⟩⟩
    intro e he
    have heb : e ∈ box := by
      cases e with
      | inl i => exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i, he⟩))
      | inr i => exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ i, he⟩))
    rw [sum_congr rfl fun a ha => by rw [hunit a ha e heb]]
    simp [heb]

def coeff0 {L : Type} [Field L] (c : Fin 4 → L) : Fin 4 ⊕ Fin 4 → L :=
  Sum.elim (fun _ => 1) c

lemma fan0_ND {L : Type} [Field L] (h2 : (2 : L) ≠ 0) {c : Fin 4 → L}
    (hcnz : ∀ i, c i ≠ 0) (hcdist : ∀ i j, i ≠ j → c i ≠ c j)
    (hcsum : c 0 + c 3 = c 1 + c 2) : fan0.ND (coeff0 c) := by
  intro χ h0 hmul hgrad
  have hpair : ∀ i : Fin 4, χ (fan0.point (.inl i)) = c i * χ (fan0.point (.inr i)) := by
    intro i
    have hg := hgrad i.succ
    rw [Fintype.sum_sum_type] at hg
    have h1 : ∑ j : Fin 4, ((fan0.ray (.inl j) i.succ : L) * coeff0 c (.inl j)) *
        χ (fan0.point (.inl j)) = χ (fan0.point (.inl i)) := by
      rw [sum_eq_single i]
      · simp [fan0, ray0, coeff0]
      · intro j _ hji
        simp [fan0, ray0, Pi.single_apply, Fin.succ_inj, hji]
      · intro h; exact absurd (mem_univ i) h
    have h2' : ∑ j : Fin 4, ((fan0.ray (.inr j) i.succ : L) * coeff0 c (.inr j)) *
        χ (fan0.point (.inr j)) = -(c i * χ (fan0.point (.inr i))) := by
      rw [sum_eq_single i]
      · simp [fan0, ray0, coeff0]
      · intro j _ hji
        simp [fan0, ray0, Pi.single_apply, Fin.succ_ne_zero, Fin.succ_inj, hji]
      · intro h; exact absurd (mem_univ i) h
    rw [h1, h2'] at hg
    exact sub_eq_zero.mp (by linear_combination hg)
  have hsum : ∑ i : Fin 4, χ (fan0.point (.inl i)) = 0 := by
    have hg := hgrad 0
    rw [Fintype.sum_sum_type] at hg
    have h1 : ∑ j : Fin 4, ((fan0.ray (.inl j) 0 : L) * coeff0 c (.inl j)) *
        χ (fan0.point (.inl j)) = 0 := by
      apply sum_eq_zero; intro j _
      simp [fan0, ray0, Pi.single_apply, (Fin.succ_ne_zero j).symm]
    have h2' : ∑ j : Fin 4, ((fan0.ray (.inr j) 0 : L) * coeff0 c (.inr j)) *
        χ (fan0.point (.inr j)) = ∑ j : Fin 4, c j * χ (fan0.point (.inr j)) := by
      refine sum_congr rfl fun j _ => ?_
      simp [fan0, ray0, coeff0, Pi.single_apply, (Fin.succ_ne_zero j).symm]
    rw [h1, zero_add, h2'] at hg
    rw [← hg]
    exact sum_congr rfl fun i _ => hpair i
  have hprod_eq : ∀ i : Fin 4, fan0.point (.inl i) + fan0.point (.inr i) =
      fan0.point (.inl 0) + fan0.point (.inr 0) := by
    intro i
    apply Subtype.ext
    ext k
    change fan0.ray (.inl i) k + fan0.ray (.inr i) k = fan0.ray (.inl 0) k + fan0.ray (.inr 0) k
    simp only [fan0, ray0, Pi.sub_apply, Pi.single_apply]
    ring
  let lam : L := χ (fan0.point (.inl 0)) * χ (fan0.point (.inr 0))
  have hlam : ∀ i : Fin 4, χ (fan0.point (.inl i)) * χ (fan0.point (.inr i)) = lam := by
    intro i
    rw [← hmul, hprod_eq i, hmul]
  have hsq : ∀ i : Fin 4, χ (fan0.point (.inl i)) ^ 2 = c i * lam := by
    intro i
    rw [pow_two]
    conv_lhs => arg 1; rw [hpair i]
    rw [mul_assoc, mul_comm (χ (fan0.point (.inr i))), hlam i]
  by_cases hlam0 : lam = 0
  · have hinl : ∀ i : Fin 4, χ (fan0.point (.inl i)) = 0 := fun i => by
      have := hsq i
      rw [hlam0, mul_zero] at this
      exact eq_zero_of_pow_eq_zero this
    intro s
    cases s with
    | inl i => exact hinl i
    | inr i =>
      have hp := hpair i
      rw [hinl i] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left (hcnz i)
  · exfalso
    let z : Fin 4 → L := fun i => χ (fan0.point (.inl i))
    have hsum4 : z 0 + z 1 + z 2 + z 3 = 0 := by
      simpa only [Fin.sum_univ_four] using hsum
    have hsq1 : (z 0 + z 3) ^ 2 = (-(z 1 + z 2)) ^ 2 := by
      rw [show z 0 + z 3 = -(z 1 + z 2) by linear_combination hsum4]
    rw [neg_sq] at hsq1
    have h2prod : 2 * (z 0 * z 3 - z 1 * z 2) = 0 := by
      have hz0 := hsq 0; have hz1 := hsq 1; have hz2 := hsq 2; have hz3 := hsq 3
      change z 0 ^ 2 = c 0 * lam at hz0
      change z 1 ^ 2 = c 1 * lam at hz1
      change z 2 ^ 2 = c 2 * lam at hz2
      change z 3 ^ 2 = c 3 * lam at hz3
      linear_combination hsq1 - hz0 - hz3 + hz1 + hz2 - hcsum * lam
    have hprod : z 0 * z 3 = z 1 * z 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h2prod).resolve_left h2)
    have hprod_sq : (z 0 * z 3) ^ 2 = (z 1 * z 2) ^ 2 := by rw [hprod]
    have hcmul : (c 0 * c 3 - c 1 * c 2) * lam ^ 2 = 0 := by
      have hz0 := hsq 0; have hz1 := hsq 1; have hz2 := hsq 2; have hz3 := hsq 3
      change z 0 ^ 2 = c 0 * lam at hz0
      change z 1 ^ 2 = c 1 * lam at hz1
      change z 2 ^ 2 = c 2 * lam at hz2
      change z 3 ^ 2 = c 3 * lam at hz3
      linear_combination (c 3 * lam) * (-hz0) + (z 0 ^ 2) * (-hz3) +
        (c 2 * lam) * hz1 + (z 1 ^ 2) * hz2 + hprod_sq
    have hcc : c 0 * c 3 = c 1 * c 2 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcmul).resolve_right (pow_ne_zero 2 hlam0))
    have hfac : (c 0 - c 1) * (c 0 - c 2) = 0 := by
      linear_combination c 0 * hcsum - hcc
    rcases mul_eq_zero.mp hfac with h01 | h02
    · exact hcdist 0 1 (by decide) (sub_eq_zero.mp h01)
    · exact hcdist 0 2 (by decide) (sub_eq_zero.mp h02)

theorem alpha_zero_torus_bound {d : ℕ} (hd : 1 ≤ d) (ι : ℂ_[3] ≃+* ℂ)
    (c : Fin 4 → Ext 3 d 1)
    (hcnz : ∀ i, c i ≠ 0) (hcdist : ∀ i j, i ≠ j → c i ≠ c j)
    (hcsum : c 0 + c 3 = c 1 + c 2) :
    ‖∑ x : Tor (Fin 5) 3 d 1,
      ι (phaseChar 3 d 1 (∑ i : Fin 4,
        ((x i.succ : Ext 3 d 1) + c i * (x 0 : Ext 3 d 1) * (x i.succ : Ext 3 d 1)⁻¹)))‖ ≤
      (fan0.bound : ℝ) * Real.sqrt ((3 ^ d : ℕ) : ℝ) ^ 5 := by
  let b : Fin 4 ⊕ Fin 4 → Bar 3 := coeff0 (fun i => (c i).val)
  have hvalid : (Spin.neutral fan0).valid b (3 ^ (d * 1)) := by
    intro e
    rw [Nat.mul_one]
    cases e with
    | inl i => simp [Spin.neutral, b, coeff0]
    | inr i =>
      change ((c i).val) ^ (3 ^ d) = (c i).val
      have h := (mem_fqSubfield_of_pos (p := 3) hd (le_refl 1)).mp (c i).property
      rwa [Nat.mul_one] at h
  have hbnz : ∀ e, b e ≠ 0 := by
    intro e
    cases e with
    | inl i => simp [b, coeff0]
    | inr i =>
      change (c i).val ≠ 0
      intro h0
      exact hcnz i (Subtype.ext h0)
  have h2res : (2 : PadicResidueField 3) ≠ 0 := by
    have h2b : (2 : Bar 3) ≠ 0 := two_bar (p := 3) (by decide : Odd 3)
    simpa only [map_ofNat] using (map_ne_zero (padicResidueLift 3)).mpr h2b
  have hnd : fan0.ND (Fan.residue (ink b)) := by
    rw [Fan.res_map]
    have heq : padicResidueLift 3 ∘ b = coeff0 (fun i => padicResidueLift 3 (c i).val) := by
      funext e; cases e <;> simp [b, coeff0]
    rw [heq]
    refine fan0_ND h2res (fun i => ?_) (fun i j hij => ?_) ?_
    · exact (map_ne_zero (padicResidueLift 3)).mpr fun h0 => hcnz i (Subtype.ext h0)
    · intro h
      exact hcdist i j hij (Subtype.ext ((padicResidueLift 3).injective h))
    · simp only [← map_add]
      exact congrArg (padicResidueLift 3) (congrArg Subtype.val hcsum)
  have hbd := (Spin.neutral fan0).bound b ι hd (le_refl 1) hvalid
    (by decide : Odd 3) fan0_unimod fan0_ray_inj hbnz hnd fan0_marking
  rw [Nat.mul_one, Fintype.card_fin] at hbd
  refine le_trans (le_of_eq ?_) hbd
  congr 1
  let _ := (Spin.neutral fan0).enumerate ι (Nat.mul_pos hd (le_refl 1))
  rw [Spin.phaseSum, finsum_eq_sum_of_fintype, map_sum]
  refine Fintype.sum_bijective ((Spin.neutral fan0).splitMap (p := 3) hd (le_refl 1) rfl)
    ((Spin.neutral fan0).split_bij 3 hd (le_refl 1) rfl) _ _ fun x => ?_
  congr 1
  apply congrArg (phaseChar 3 d 1)
  apply Subtype.ext
  symm
  rw [(Spin.neutral fan0).phase_split b hd (le_refl 1) hvalid rfl x]
  simp only [Spin.splitValue, Fintype.sum_sum_type, b, coeff0, Sum.elim_inl, Sum.elim_inr,
    one_mul]
  rw [← sum_add_distrib]
  change _ = (FqSubfield 3 d 1).subtype (∑ i : Fin 4,
    ((x i.succ : Ext 3 d 1) + c i * (x 0 : Ext 3 d 1) * (x i.succ : Ext 3 d 1)⁻¹))
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_add, map_mul, map_mul, map_inv₀]
  have hinl : torChar x (fan0.ray (.inl i)) = (x i.succ : Ext 3 d 1).val := by
    rw [show fan0.ray (.inl i) = singleZ i.succ from by
      ext k; simp [fan0, ray0, singleZ, Pi.single_apply]]
    exact torChar_single x i.succ
  have hinr : torChar x (fan0.ray (.inr i)) =
      (x 0 : Ext 3 d 1).val * ((x i.succ : Ext 3 d 1).val)⁻¹ := by
    rw [show fan0.ray (.inr i) = singleZ 0 - singleZ i.succ from by
      ext k; simp [fan0, ray0, singleZ, Pi.single_apply]; split_ifs <;> rfl]
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, torChar_single,
      show torChar x (-singleZ i.succ) = (torChar x (singleZ i.succ))⁻¹ from
        by rw [AddChar.map_neg_eq_inv], torChar_single]
  rw [hinl, hinr]
  change (x i.succ : Ext 3 d 1).val + (c i).val * ((x 0 : Ext 3 d 1).val * ((x i.succ : Ext 3 d 1).val)⁻¹) =
    (x i.succ : Ext 3 d 1).val + (c i).val * (x 0 : Ext 3 d 1).val * ((x i.succ : Ext 3 d 1).val)⁻¹
  ring

end Fan0

end F3bgcFourCorner
