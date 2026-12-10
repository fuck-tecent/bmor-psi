import Conjectures.Goldbach.F2tExp2ApBdhChowla.Part30a0AnfCoreFq

-- Core §1-§4a subset ported from Char2Chowla.Part30aGlobalWalshU2Fq for Part30b.

namespace GoldbachF2tExp2BdhAux.Part30a

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27a3B
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C
open GoldbachF2tExp2CorrAux.Part27b2CS
open GoldbachF2tExp2CorrAux.Part27b2D
open GoldbachF2tExp2CorrAux.Part29a
open GoldbachF2tExp2CorrAux.Part29b
open GoldbachF2tExp2CorrAux.Part29c1
open GoldbachF2tExp2CorrAux.Part29d
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §3. Phase-Twisted T-Dual Multi-Fibre VdC (Step 2, `d_ANF ≤ 2`, Zero Extra Steps) -/

/-- Phase-twisted T-dual sub-box sum over `subBoxK data.α data.β data.x₀`. -/
noncomputable def subBoxTwistedSumK_tdual (data : TDualFibreSplitDataK K)
    (Ψ : (K[X] × K[X]) → ZMod 2) : ℤ :=
  ∑ x ∈ subBoxK data.α data.β data.x₀,
    data.fR x *
      (∏ r : Fin data.t,
        chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r) x) *
      chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar x *
      signZ2 (Ψ x)

private theorem binSubgroupListK_tdual_length_30 (data : TDualFibreSplitDataK K) :
    (binSubgroupListK_tdual data).length = 3 * data.t := by
  unfold binSubgroupListK_tdual; rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]; ring

private theorem binSubgroupListK_tdual_getElem_30 (data : TDualFibreSplitDataK K)
    (r : Fin data.t) (q : Fin 3) :
    (binSubgroupListK_tdual data)[3 * r.1 + q.1]'(by rw [binSubgroupListK_tdual_length_30]; omega) =
      subgroupFNK data.α data.β (data.B r) := by
  unfold binSubgroupListK_tdual
  have hgen : ∀ (l : List (Fin data.t)) (f : Fin data.t → AddSubgroup (GBoxK K data.α data.β))
      (i : ℕ) (hi : i < l.length) (q : ℕ) (hq : q < 3),
      (l.flatMap (fun a => [f a, f a, f a]))[3 * i + q]'(by
        rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul]; omega) = f l[i] := by
    intro l f; induction l with
    | nil => intro i hi; simp at hi
    | cons a l ih =>
      intro i hi q hq; cases i with
      | zero =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, mul_zero, zero_add]
        interval_cases q <;> rfl
      | succ i' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have hidx : 3 * (i' + 1) + q = (3 * i' + q) + 3 := by omega
        simpa [hidx] using ih i' (by simp at hi; omega) q hq
  simpa using hgen (List.finRange data.t) (fun r => subgroupFNK data.α data.β (data.B r)) r.1
    (by simp [r.2]) q.1 q.2

private theorem vdc_bin_vaporization_pt_tdual_twisted_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] (Ψ : (K[X] × K[X]) → ZMod 2)
    {ds : List (GBoxK K data.α data.β)}
    (hds : ds ∈ listProd (subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data)) :
    let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
      (((∏ r : Fin data.t,
          chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)
            (data.x₀ + gboxValK g)) *
        (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar
          (data.x₀ + gboxValK g) * signZ2 (Ψ (data.x₀ + gboxValK g))) : ℤ) : ℝ)
    |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) / (qK K : ℝ) ^ data.mBox| ≤
      data.E_ind +
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| := by
  intro fBQ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
  let fB : (K[X] × K[X]) → ℤ := fun x =>
    ∏ r : Fin data.t, chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r) x
  let fQΨ : (K[X] × K[X]) → ℤ := fun x =>
    chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar x * signZ2 (Ψ x)
  have hdl_shift : ∀ (l : List (GBoxK K data.α data.β)) (h : (K[X] × K[X]) → ℤ) (g : GBoxK K data.α data.β),
      deltaListR l (fun u => (h (data.x₀ + gboxValK u) : ℝ)) g =
        (deltaList (l.map gboxValK) h (data.x₀ + gboxValK g) : ℝ) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons d l ih =>
      intro h g; simp only [List.map_cons, deltaListR, deltaList_cons]
      have h1 : deltaOneR d (fun u => (h (data.x₀ + gboxValK u) : ℝ)) =
          fun u => (deltaOne (gboxValK d) h (data.x₀ + gboxValK u) : ℝ) := by
        ext u; dsimp only [deltaOneR, deltaOne]; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
      rw [h1]; exact ih (deltaOne (gboxValK d) h) g
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; unfold subBoxK
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hfBQ_eq : (∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) =
      ∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) := by
    have h1 : ∀ g, deltaListR ds fBQ g =
        (deltaList (ds.map gboxValK) fB (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK) fQΨ (data.x₀ + gboxValK g) : ℝ) := fun g => by
      change deltaListR ds (fun u => ((fB (data.x₀ + gboxValK u) * fQΨ (data.x₀ + gboxValK u) : ℤ) : ℝ)) g = _
      rw [hdl_shift ds (fun x => fB x * fQΨ x) g, deltaList_mul]; push_cast; rfl
    simp_rw [h1]
    exact hsum_box (fun x => (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ))
  rw [hfBQ_eq]
  have hdiff_le : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
      (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| ≤
      (qK K : ℝ) ^ data.mBox * data.E_ind := by
    rw [← Finset.sum_sub_distrib]
    have hQ1 : ∀ x, |(deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤ 1 := fun x => by
      have h1 : ∀ y, |fQΨ y| ≤ 1 := fun y => by
        dsimp only [fQΨ]; rw [abs_mul, abs_signZ2, mul_one]
        exact abs_chiProdK_tdual_le_one _ _ _ _ _ _ _
      exact_mod_cast deltaList_abs_le_one (ds.map gboxValK) h1 x
    have htri : |∑ x ∈ subBoxK data.α data.β data.x₀,
        ((deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) -
          (deltaList (ds.map gboxValK) fQΨ x : ℝ))| ≤
        ∑ x ∈ subBoxK data.α data.β data.x₀,
          |(1 : ℝ) - ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
      have hfB_prod : (deltaList (ds.map gboxValK) fB x : ℝ) =
          ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ) := by
        unfold fB; rw [deltaList_finset_prod]; push_cast; rfl
      rw [hfB_prod, show (∏ r : Fin data.t,
          (deltaList (ds.map gboxValK)
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
          (deltaList (ds.map gboxValK) fQΨ x : ℝ) - (deltaList (ds.map gboxValK) fQΨ x : ℝ) =
          -((1 : ℝ) - ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
            (deltaList (ds.map gboxValK) fQΨ x : ℝ) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hQ1 x) (abs_nonneg _)).trans_eq (mul_one _)
    have hlen_ds : ds.length = data.kSteps := by
      rw [mem_listProd_length hds]; simp [Ys, binSubgroupListK_tdual_length_30, TDualFibreSplitDataK.kSteps]
    have h3 : ∀ r : Fin data.t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
        (ds.map gboxValK).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
        δ₁ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₂ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₃ ∈ frobNormSubspaceK data.α data.β (data.B r) := by
      intro r
      have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupListK_tdual_length_30]
      have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
      have hmem_fn : ∀ q : Fin 3, gboxValK (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
          frobNormSubspaceK data.α data.β (data.B r) := fun q => by
        have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
        have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFNK data.α data.β (data.B r) := by
          simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using
            binSubgroupListK_tdual_getElem_30 data r q
        rw [hYg] at hg
        exact (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) (by have := data.hBdeg r; omega) _).mpr
          ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hg⟩
      set L := ds.map gboxValK
      have hLlen : L.length = 3 * data.t + 1 := by simp [L, hlen_ds, TDualFibreSplitDataK.kSteps]
      set i0 := 1 + 3 * r.1; set pre := L.take i0; set suf := L.drop (i0 + 3)
      have hsplit : L = pre ++ [L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega)] ++ suf := by
        have h0 := (List.take_append_drop i0 L).symm
        have h1 := List.drop_eq_getElem_cons (i := i0) (l := L) (by omega)
        have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := L) (by omega)
        have h3' := List.drop_eq_getElem_cons (i := i0 + 2) (l := L) (by omega)
        rw [h3'] at h2; rw [h2] at h1; rw [h1] at h0
        simp only [pre, suf, List.append_assoc] at h0 ⊢; exact h0
      refine ⟨pre ++ suf, L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega), ?_,
        by simpa [L, i0] using hmem_fn ⟨0, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨1, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨2, by omega⟩⟩
      conv_lhs => rw [hsplit, List.append_assoc]
      rw [List.append_assoc]; exact List.Perm.append_left pre List.perm_append_comm
    have hl1 := lem_3step_cubic_annihilation_tdual_l1_multi_Fq data.hbal data.x₀
      data.compγ data.compIsTdiv data.compCaff data.compM data.compU
      data.B data.hBm (fun r => by have := data.hBdeg r; omega)
      (fun r P hP => ⟨data.ne_X_of_mem_B r hP, data.hB_γ r P hP⟩)
      data.hB_U (ds.map gboxValK) h3
    rw [List.length_map, hlen_ds] at hl1
    have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    have hmul_l1 : (∑ x ∈ subBoxK data.α data.β data.x₀,
        |(1 : ℝ) - ∏ r : Fin data.t,
          (deltaList (ds.map gboxValK)
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)|) ≤
        (qK K : ℝ) ^ data.mBox * data.E_ind := by
      have := mul_le_mul_of_nonneg_left hl1 hqm_pos.le
      change _ ≤ (qK K : ℝ) ^ data.mBox * _ at this
      have hcancel : (qK K : ℝ) ^ data.mBox * (1 / (qK K : ℝ) ^ (data.α + data.β)) = 1 := by
        unfold TDualFibreSplitDataK.mBox; field_simp [hqpos.ne']
      rw [← mul_assoc, hcancel, one_mul] at this; exact this
    exact htri.trans hmul_l1
  have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
  calc |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox|
      ≤ |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
          (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| / (qK K : ℝ) ^ data.mBox +
        |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
        rw [abs_div, abs_div, abs_of_pos hqm_pos, ← add_div]
        have htri_top :
            |∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤
              |(∑ x ∈ subBoxK data.α data.β data.x₀,
                  (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
                (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| +
              |∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)| := by
          simpa using abs_add_le
            ((∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
              ∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))
            (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))
        exact div_le_div_of_nonneg_right htri_top hqm_pos.le
    _ ≤ data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := add_le_add (by rw [div_le_iff₀ hqm_pos, mul_comm]; exact hdiff_le) (le_refl _)

private theorem vdc_phase_vaporization_step_tdual_twisted_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] (Ψ : (K[X] × K[X]) → ZMod 2) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    (|(subBoxTwistedSumK_tdual data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                    signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK TDualFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hk_eq : (binSubgroupListK_tdual data).length + 1 = data.kSteps := by
    rw [binSubgroupListK_tdual_length_30]; rfl
  let gR : GBoxK K data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxValK g) : ℝ)
  let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
    (((∏ r : Fin data.t,
        chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)
          (data.x₀ + gboxValK g)) *
      (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar
        (data.x₀ + gboxValK g) * signZ2 (Ψ (data.x₀ + gboxValK g))) : ℤ) : ℝ)
  have hsum_eq : (subBoxTwistedSumK_tdual data Ψ : ℝ) = ∑ g : GBoxK K data.α data.β, gR g * fBQ g := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxTwistedSumK_tdual subBoxK; rw [Finset.sum_image]
    · push_cast; refine Finset.sum_congr rfl (fun g _ => ?_)
      have hadd : (data.x₀.1 + g.1.1, data.x₀.2 + g.2.1) = data.x₀ + gboxValK g := rfl
      rw [hadd]; dsimp only [gR, fBQ]; push_cast; ring
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hgR_inv : ∀ g y, y ∈ subgroupRK data.α data.β data.R → gR (g + y) = gR g := by
    intro g y ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩; dsimp only [gR]; congr 1
    have hxy : data.x₀ + gboxValK (g + y) =
        ((data.x₀ + gboxValK g).1 + data.R * t₁, (data.x₀ + gboxValK g).2 + data.R * t₂) := by
      ext <;> simp [gboxValK, ht₁, ht₂, add_assoc]
    rw [hxy, data.hfR_inv]
  have hCS := weightedIteratedSubgroupCS (subgroupRK data.α data.β data.R) (binSubgroupListK_tdual data)
    gR fBQ (fun g => by dsimp only [gR]; exact_mod_cast data.hfR_abs _) hgR_inv
  rw [← hsum_eq, hGcard, hk_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.mBox)] at hCS
  have hprod_one := listProd_weight_mul_card_30 Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  calc (|(subBoxTwistedSumK_tdual data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind +
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                    signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox|) :=
        hCS.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun ds hds => vdc_bin_vaporization_pt_tdual_twisted_K data Ψ hds)) hprod_nn)
    _ = data.E_ind + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                    signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1; rw [← mul_assoc, hprod_one, one_mul]

private def isStabDegAtK_tdual_30 (data : TDualFibreSplitDataK K)
    (ds : List (GBoxK K data.α data.β)) : Prop :=
  ∃ P ∈ irredSuppK data.Qstar, ∃ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    iterSymmDiff ((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
      (poleSetK P (data.compU P)) = ∅

private def isBadStabStepK_tdual_30 (data : TDualFibreSplitDataK K) (P : K[X])
    (pre : List (GBoxK K data.α data.β)) (y : GBoxK K data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    let Sprev := iterSymmDiff
      ((pre.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
      (poleSetK P (data.compU P))
    Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev

private theorem vdc_stab_prob_bound_tdual_30 (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) ≤ data.stabTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hstep : ∀ P ∈ irredSuppK data.Qstar, ∀ j : Fin Ys.length, ∀ pre : List (GBoxK K data.α data.β),
      pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => isBadStabStepK_tdual_30 data P pre y)).card : ℝ) ≤
        ((2 : ℝ) ^ j.1 * (data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
            (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) *
        (subgroupCard (Ys[j.1]) : ℝ) := by
    intro P hP j pre hpre
    have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
    let : Fact (Irreducible P) := ⟨hIrr⟩
    let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    set Yj : Finset (GBoxK K data.α data.β) := Finset.univ.filter (· ∈ Ys[j.1])
    set Sprev := iterSymmDiff
      ((pre.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
      (poleSetK P (data.compU P))
    refine (Nat.cast_le.mpr (Finset.card_le_card (fun y hy => by
      have hm := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hm.1, hm.2 hIrr⟩))).trans ?_
    by_cases hne : Sprev.Nonempty
    · have hstab_card : (poleStab Sprev).card ≤ 2 ^ j.1 * data.L := by
        calc (poleStab Sprev).card ≤ Sprev.card := card_poleStab_le hne
          _ ≤ 2 ^ ((pre.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P))).length *
                (poleSetK P (data.compU P)).card := card_iterSymmDiff_le _ _
          _ ≤ 2 ^ j.1 * data.L := by
              rw [List.length_map, List.length_map, hpre]
              exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
      have hunion : (Yj.filter (fun y =>
          Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev)).card ≤
          ∑ t ∈ poleStab Sprev,
            (Yj.filter (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card := by
        refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
        have hm := Finset.mem_filter.mp hy
        exact Finset.mem_biUnion.mpr
          ⟨tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y), hm.2.2,
            Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
      have hsumR : ((Yj.filter (fun y =>
          Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev)).card : ℝ) ≤
          ∑ t ∈ poleStab Sprev,
            ((Yj.filter (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card : ℝ) :=
        (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
      set B := ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
        (subgroupCard (Ys[j.1]) : ℝ)
      have hBnn : 0 ≤ B := mul_nonneg
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
        (Nat.cast_nonneg _)
      calc _ ≤ ∑ _t ∈ poleStab Sprev, B :=
            hsumR.trans (Finset.sum_le_sum (fun t _ => vdc_stab_fiber_bound_tdual_K data hP j t))
        _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ j.1 * (data.L : ℝ)) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hstab_card) hBnn
        _ = _ := by dsimp only [B]; ring
    · have hemp : Yj.filter (fun y =>
          Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (Finset.mem_filter.mp hy).2.1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg))
        (Nat.cast_nonneg _)
  have hpt : ∀ ds ∈ listProd Ys, (if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, isBadStabStepK_tdual_30 data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
    intro ds hds; by_cases hst : isStabDegAtK_tdual_30 data ds
    · rw [ite_eq_left hst]; obtain ⟨P, hP, hIrr, hemp⟩ := hst
      let : Fact (Irreducible P) := ⟨hIrr⟩
      let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      have hUne : (poleSetK P (data.compU P)).Nonempty := Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
      obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty _ hUne hemp
      have hlen_ds : ds.length = Ys.length := mem_listProd_length hds
      have hjlt : j.1 < Ys.length := by have := j.2; simp [hlen_ds] at this; exact this
      have hj_ok : ∃ h : j.1 < ds.length, isBadStabStepK_tdual_30 data P (ds.take j.1) ds[j.1] := by
        refine ⟨by omega, fun _ => ?_⟩
        have h1 : (((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P))).take j.1) =
            ((ds.take j.1).map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)) := by
          rw [List.map_take, List.map_take]
        have h2 : ((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))[j.1] =
            tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK ds[j.1]) := by simp
        rw [h1] at hjne hjmem; rw [h2] at hjmem; exact ⟨hjne, hjmem⟩
      have hle1 : (1 : ℝ) ≤ ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual_30 data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0 := by
        have hterm := Finset.single_le_sum (f := fun i : Fin Ys.length =>
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual_30 data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨j.1, hjlt⟩ : Fin Ys.length))
        rwa [ite_eq_left hj_ok] at hterm
      exact hle1.trans (Finset.single_le_sum (f := fun Q => ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual_30 data Q (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hP)
    · rw [ite_eq_right hst]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hmain := listProd_union_prob_le_30 Ys (irredSuppK data.Qstar)
    (isStabDegAtK_tdual_30 data) (isBadStabStepK_tdual_30 data)
    (fun _ j => (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))
    hpt hstep
  have hgeom : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) ≤ (2 : ℝ) ^ data.kSteps := by
    have hlen : Ys.length = data.kSteps := by simp [Ys, binSubgroupListK_tdual_length_30, TDualFibreSplitDataK.kSteps]
    have hsum : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) = (2 : ℝ) ^ Ys.length - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => (2 : ℝ) ^ n)]
      have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) Ys.length; linarith
    rw [hsum, hlen]; linarith
  have hnn : 0 ≤ (data.L : ℝ) * ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
      (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
  have hsum_j : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) =
      (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine hmain.trans ?_; simp_rw [hsum_j, Finset.sum_const, nsmul_eq_mul]
  unfold TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.omegaStar
  calc _ ≤ ((irredSuppK data.Qstar).card : ℝ) * ((2 : ℝ) ^ data.kSteps * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hnn) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem vdc_final_Qstar_and_strata_tdual_twisted_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set YQ := subgroupFNK data.α data.β data.Qstar
  have hYQ_card : (subgroupCard YQ : ℝ) = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    exact_mod_cast card_subgroupFNK data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQ_card_filt : ((Finset.univ.filter (· ∈ YQ)).card : ℝ) = (subgroupCard YQ : ℝ) := rfl
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK TDualFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hprod_one := listProd_weight_mul_card_30 Ys
  have hLP_ne : (listProd Ys).Nonempty := Finset.card_pos.mp (by
    by_contra hle; push Not at hle
    have h0 : ((listProd Ys).card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hle
    rw [h0, mul_zero] at hprod_one; norm_num at hprod_one)
  have hLP_pos : (0 : ℝ) < ((listProd Ys).card : ℝ) := by exact_mod_cast hLP_ne.card_pos
  have hprod_eq_inv : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod =
      1 / ((listProd Ys).card : ℝ) := by rw [eq_div_iff hLP_pos.ne']; exact hprod_one
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod := by rw [hprod_eq_inv]; positivity
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxK; rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hsq_le : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK ++ [gboxValK δk])
                  (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
    have hjen := avg_pow_two_pow_le (listProd Ys) hLP_ne (fun ds =>
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y)) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds => ?_)) (by positivity)
    let fds : GBoxK K data.α data.β → ℝ := fun g =>
      (deltaList (ds.map gboxValK)
        (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
          signZ2 (Ψ y))
        (data.x₀ + gboxValK g) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    rw [hsum_box (fun x => (deltaList (ds.map gboxValK)
      (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
        signZ2 (Ψ y)) x : ℝ))] at hcs1
    refine hcs1.trans_eq ?_; congr 1
    refine Finset.sum_congr rfl (fun δk _ => ?_)
    have hlen2 : 2 ≤ (ds.map gboxValK ++ [gboxValK δk]).length := by
      have hlen := mem_listProd_length hds
      simp only [Ys, List.length_append, List.length_map,
        List.length_cons, binSubgroupListK_tdual_length_30] at hlen ⊢
      omega
    obtain ⟨c, hc1, hc_eq⟩ := deltaList_signZ2_const hlen2 hΨ
    have heq_in : ∀ g, deltaOneR δk fds g =
        (c : ℝ) * (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar)
          (data.x₀ + gboxValK g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]
      have hstep : deltaOne (gboxValK δk)
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y)))
          (data.x₀ + gboxValK g) =
          deltaList (ds.map gboxValK ++ [gboxValK δk])
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar)
            (data.x₀ + gboxValK g) * c := by
        rw [← deltaList_nil (deltaOne _ _), ← deltaList_cons, ← deltaList_append, deltaList_mul, hc_eq]
      have hadd : (data.x₀ + gboxValK g) + gboxValK δk = data.x₀ + gboxValK (g + δk) := by
        rw [gboxValK_add, add_assoc]
      have hcast : ((deltaOne (gboxValK δk)
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y)))
          (data.x₀ + gboxValK g) : ℤ) : ℝ) =
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y))
            (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y))
            (data.x₀ + gboxValK (g + δk)) : ℝ) := by
        unfold deltaOne; rw [hadd]; push_cast; rfl
      rw [← hcast, hstep]; push_cast; ring
    simp_rw [heq_in]
    rw [hsum_box (fun x => (c : ℝ) * (deltaList (ds.map gboxValK ++ [gboxValK δk])
      (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)),
      ← Finset.mul_sum, mul_div_assoc, abs_mul, show |(c : ℝ)| = 1 by exact_mod_cast hc1, one_mul]
  let isDivDeg : GBoxK K data.α data.β → Prop := fun δk =>
    δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
  have hpt_strata : ∀ ds ∈ listProd Ys, ∀ δk ∈ Finset.univ.filter (· ∈ YQ),
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK ++ [gboxValK δk])
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤
        (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
          (if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) + data.walshTerm := by
    intro ds hds δk hδk
    have htriv : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤ 1 := by
      have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
      rw [abs_div, abs_of_pos hqm, div_le_one hqm]
      calc _ ≤ ∑ _x ∈ subBoxK data.α data.β data.x₀, (1 : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by
              exact_mod_cast deltaList_abs_le_one _
                (abs_chiProdK_tdual_le_one data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x))
        _ = (qK K : ℝ) ^ data.mBox := by simp [card_subBoxK, TDualFibreSplitDataK.mBox]
    have hw_nn : 0 ≤ data.walshTerm := by
      unfold TDualFibreSplitDataK.walshTerm; exact mul_nonneg (pow_nonneg (by positivity) _) (zpow_nonneg hqpos.le _)
    by_cases h0 : δk = 0
    · rw [ite_eq_left h0]
      have h1 : 0 ≤ if isDivDeg δk then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h2 : 0 ≤ if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hdiv : isDivDeg δk
      · rw [ite_eq_left hdiv, ite_eq_right h0]
        have h2 : 0 ≤ if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases hst : isStabDegAtK_tdual_30 data ds
        · rw [ite_eq_left hst, ite_eq_right h0, ite_eq_right hdiv]; linarith
        · have hku : data.Qstar ∣ frobNormMapK (gboxValK δk) := (Finset.mem_filter.mp hδk).2
          have hgood : ∀ P ∈ irredSuppK data.Qstar,
              P ≠ Polynomial.X ∧ data.compγ P ≠ 0 ∧
              P ∣ data.compM P ∧ ¬ (P ^ 2 ∣ data.compM P) ∧ (data.compU P).card ≤ data.L ∧
              (∀ u₁ ∈ data.compU P, ∀ u₂ ∈ data.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
              ¬ (P ∣ (gboxValK δk).2) ∧
              ∀ (hIrr : Irreducible P),
                let _ : Fact (Irreducible P) := ⟨hIrr⟩
                let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
                let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
                (iterSymmDiff ((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
                  (poleSetK P (data.compU P))).Nonempty := by
            intro P hP; obtain ⟨hP1, hP2, _, _, hUL, hUinj⟩ := data.hQ_good P hP
            exact ⟨data.ne_X_of_mem_Qstar hP, data.hQ_γ P hP, hP1, hP2, hUL, hUinj,
              fun hPd => hdiv ⟨h0, P, hP, hPd⟩,
              fun hIrr => Finset.nonempty_iff_ne_empty.mpr (fun hemp => hst ⟨P, hP, hIrr, hemp⟩)⟩
          have hlen_ds : (ds.map gboxValK).length = data.kSteps := by
            rw [List.length_map, mem_listProd_length hds]
            simp [Ys, binSubgroupListK_tdual_length_30, TDualFibreSplitDataK.kSteps]
          have hb := abs_subBoxK_delta_chiProdK_tdual_le data.x₀
            data.compγ data.compIsTdiv data.compCaff data.compM data.compU
            data.hQmon data.hQsqf data.hQdegA data.hQdegB (ds.map gboxValK) (gboxValK δk) hku hgood
          rw [hlen_ds] at hb
          have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
          have hbr : |(∑ x ∈ subBoxK data.α data.β data.x₀,
              (deltaList (ds.map gboxValK ++ [gboxValK δk])
                (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
            (qK K : ℝ) ^ data.mBox| ≤ data.walshTerm := by
            rw [abs_div, abs_of_pos hqm, div_le_iff₀ hqm]
            refine hb.trans_eq ?_
            unfold TDualFibreSplitDataK.walshTerm TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.mBox
            have hle : data.Qstar.natDegree ≤ data.α + data.β := le_of_lt data.hQdeg_lt
            have hsub_int : (-(↑(data.α + data.β) - ↑data.Qstar.natDegree : ℤ)) =
                -((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ) := by omega
            have hpow : (qK K : ℝ) ^ (-((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ)) *
                (qK K : ℝ) ^ (data.α + data.β) = (qK K : ℝ) ^ data.Qstar.natDegree := by
              rw [zpow_neg, zpow_natCast, show (qK K : ℝ) ^ (data.α + data.β) =
                (qK K : ℝ) ^ (data.α + data.β - data.Qstar.natDegree) * (qK K : ℝ) ^ data.Qstar.natDegree by
                  rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp [hqpos.ne']
            rw [hsub_int]
            linear_combination
              (((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ (irredSuppK data.Qstar).card) * hpow.symm
          rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]; linarith
  have hdiag : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤ data.diagTerm := by
    have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]; unfold TDualFibreSplitDataK.diagTerm
    have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold TDualFibreSplitDataK.mBox at *; omega
    rw [hsub, zpow_neg, zpow_natCast, one_div]
  have hdiv_b : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤ data.divTerm := by
    have hsum_le : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤
        ∑ P ∈ irredSuppK data.Qstar,
          (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) := by
      calc _ ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ), ∑ P ∈ irredSuppK data.Qstar,
                if δk ≠ 0 ∧ P ∣ (gboxValK δk).2 then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum (fun δk _ => ?_)
            by_cases h : isDivDeg δk
            · rw [ite_eq_left h]; obtain ⟨h0, P, hP, hPd⟩ := h
              simpa [h0, hPd] using Finset.single_le_sum
                (f := fun Q => if δk ≠ 0 ∧ Q ∣ (gboxValK δk).2 then (1 : ℝ) else 0)
                (fun _ _ => by split_ifs <;> norm_num) hP
            · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        _ = ∑ P ∈ irredSuppK data.Qstar,
              (((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxValK δk).2)).card : ℝ) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := by
            refine Finset.sum_le_sum (fun P _ => ?_)
            exact_mod_cast Finset.card_le_card_of_injOn gboxValK (fun δk hδk => by
              have hm := Finset.mem_filter.mp hδk
              have hQmem : gboxValK δk ∈ frobNormSubspaceK data.α data.β data.Qstar :=
                (mem_frobNormSubspaceK_iff data.hbal data.hQmon (le_of_lt data.hQdeg_lt) _).mpr
                  ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, (Finset.mem_filter.mp hm.1).2⟩
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
                ⟨hQmem, fun h0 => hm.2.1 (gboxValK_injective h0), hm.2.2⟩))
              (fun _ _ _ _ h => gboxValK_injective h)
    calc _ ≤ (1 / (subgroupCard YQ : ℝ)) * ∑ P ∈ irredSuppK data.Qstar,
              (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ ∑ P ∈ irredSuppK data.Qstar, (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun P hP => ?_)
          have hcard := card_frobNormK_dvd_snd_le (α := data.α) (β := data.β) data.hQmon data.hQsqf hP
          have hcardR : (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) *
              (qK K : ℝ) ^ P.natDegree ≤ (subgroupCard YQ : ℝ) := by rw [hYQ_card]; exact_mod_cast hcard
          have hpow_le : (qK K : ℝ) ^ data.j₀ ≤ (qK K : ℝ) ^ P.natDegree :=
            pow_le_pow_right₀ hqge1 (le_of_lt (data.hQ_good P hP).2.2.1)
          rw [zpow_neg, zpow_natCast, one_div, inv_mul_le_iff₀ hYQpos, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.j₀)]
          exact (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans hcardR
      _ = data.divTerm := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
  have hstab_b := vdc_stab_prob_bound_tdual_30 data
  have havg_const : ∀ c : ℝ,
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hYQ_card_filt]; field_simp [hYQpos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
            ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
              ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
                (if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) + data.walshTerm) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk => hpt_strata ds hds δk hδk)) (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (∑ ds ∈ listProd Ys, if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) + data.walshTerm := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
        simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by linarith

/-- **Zero-extra-step Phase-Twisted T-Dual Multi-Fibre VdC Inequality (`prop_multifibre_vdc_tdual_twisted_Fq`)**:
identical RHS to untwisted `Part29a.prop_multifibre_vdc_tdual_Fq`, valid for every `ANFDegreeLeK 2 Ψ`! -/
theorem prop_multifibre_vdc_tdual_twisted_Fq (data : TDualFibreSplitDataK K)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    (|(subBoxTwistedSumK_tdual data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  let : Fintype (GBoxK K data.α data.β) := fintypeGBoxK K data.α data.β
  have h1 := vdc_phase_vaporization_step_tdual_twisted_K data Ψ
  have h2 := vdc_final_Qstar_and_strata_tdual_twisted_K data hΨ
  exact h1.trans (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le h2))

/-- Root-extracted `tdualSplitVdCRhsK`-shaped bound on `|subBoxTwistedSumK_tdual data Ψ| / q^{mBox}`. -/
theorem subBoxTwistedSumK_tdual_avg_le (data : TDualFibreSplitDataK K)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    |(subBoxTwistedSumK_tdual data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
  have hvdc := prop_multifibre_vdc_tdual_twisted_Fq data hΨ
  have hle := Real.rpow_le_rpow (by positivity) hvdc
    (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
  exact hle

/-! ## §4. Phase-Twisted Fibre Sums, Full-Space Averages & Step-1 Good-Row `O(m^{-3})` Bounds -/

/-- Phase-twisted even-degree fibre sum on `F₀ ∈ MonicDegK K m` for fixed `F₁ ∈ K[X]`. -/
noncomputable def evenPhaseFibreSumK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₁ : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ F₀ : MonicDegK K m,
    (∏ i : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2))

/-- Phase-twisted odd-degree fibre sum on `F₀ ∈ degreeLT K (m + 1)` for fixed `F₁ ∈ K[X]`. -/
noncomputable def oddPhaseFibreSumK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₁ : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  ∑ F₀ : Polynomial.degreeLT K (m + 1),
    (∏ i : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2))

/-- Phase-twisted full even-degree `L¹` fibre average (`deg F = 2m`) over `K[X]`. -/
noncomputable def evenFullSpacePhaseFibreL1K {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) : ℝ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  (1 / (qK K : ℝ) ^ m) *
    ∑ F₁ : Polynomial.degreeLT K m, (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m

/-- Phase-twisted full odd-degree `L¹` fibre average (`deg F = 2m + 1`) over `K[X]`. -/
noncomputable def oddFullSpacePhaseFibreL1K {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) : ℝ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  (1 / (qK K : ℝ) ^ m) *
    ∑ F₁ : MonicDegK K m, (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1)

/-- Unified phase-twisted full-space `L¹` fibre average for any degree `n` over `K[X]`. -/
noncomputable def fullSpacePhaseFibreL1K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (Φ : K[X] → ZMod 2) : ℝ :=
  if Even n then evenFullSpacePhaseFibreL1K h (n / 2) Φ else oddFullSpacePhaseFibreL1K h (n / 2) Φ

/-- Phase-twisted full-space Chowla correlation `(1 / q^n) ∑_{F ∈ MonicDegK K n} (∏ μ(F + h_j)) (-1)^{Φ(F)}`. -/
noncomputable def fullSpacePhaseCorrK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (Φ : K[X] → ZMod 2) : ℝ :=
  letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  (1 / (qK K : ℝ) ^ n) *
    ((∑ F : MonicDegK K n, (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1) : ℤ) : ℝ)

/-- Walsh-twisted full-space `L¹` fibre average for any additive character `γ : K[X] →+ ZMod 2`. -/
noncomputable def fullSpaceWalshFibreL1K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (γ : K[X] →+ ZMod 2) : ℝ :=
  fullSpacePhaseFibreL1K K h n γ

/-- Full-space Walsh coefficient `(1 / q^n) ∑_{F ∈ MonicDegK K n} (∏ μ(F + h_j)) (-1)^{γ(F)}`. -/
noncomputable def fullSpaceWalshCorrK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (γ : K[X] →+ ZMod 2) : ℝ :=
  fullSpacePhaseCorrK K h n γ

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_le_one_30 {L : ℕ} (f : Fin L → K[X]) :
    |∏ i : Fin L, muK (f i)| ≤ 1 := by
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (f a)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f a)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact hgen Finset.univ

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_mul_signZ2_le_one_30 {L : ℕ} (f : Fin L → K[X]) (a : ZMod 2) :
    |(∏ i : Fin L, muK (f i)) * signZ2 a| ≤ 1 := by
  rw [abs_mul, abs_signZ2, mul_one]; exact abs_prod_muK_le_one_30 f

theorem evenFullSpacePhaseFibreL1K_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) : evenFullSpacePhaseFibreL1K h m Φ ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold evenFullSpacePhaseFibreL1K
  have hpt : ∀ F₁ : Polynomial.degreeLT K m,
      (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤ 1 := fun F₁ => by
    rw [div_le_one (by positivity)]
    have h1 : |evenPhaseFibreSumK h m Φ F₁.1| ≤ (qK K : ℤ) ^ m := by
      unfold evenPhaseFibreSumK
      calc _ ≤ ∑ _F₀ : MonicDegK K m, (1 : ℤ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun _ _ => abs_prod_muK_mul_signZ2_le_one_30 _ _))
        _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
    exact_mod_cast h1
  calc _ ≤ (1 / (qK K : ℝ) ^ m) * ∑ _F₁ : Polynomial.degreeLT K m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hpt F₁)) (by positivity)
    _ = 1 := by simp [card_degreeLTK, hqpos.ne']

theorem oddFullSpacePhaseFibreL1K_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) : oddFullSpacePhaseFibreL1K h m Φ ≤ 1 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold oddFullSpacePhaseFibreL1K
  have hpt : ∀ F₁ : MonicDegK K m,
      (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤ 1 := fun F₁ => by
    rw [div_le_one (by positivity)]
    have h1 : |oddPhaseFibreSumK h m Φ F₁.1| ≤ (qK K : ℤ) ^ (m + 1) := by
      unfold oddPhaseFibreSumK
      calc _ ≤ ∑ _F₀ : Polynomial.degreeLT K (m + 1), (1 : ℤ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun _ _ => abs_prod_muK_mul_signZ2_le_one_30 _ _))
        _ = (qK K : ℤ) ^ (m + 1) := by simp [card_degreeLTK]
    exact_mod_cast h1
  calc _ ≤ (1 / (qK K : ℝ) ^ m) * ∑ _F₁ : MonicDegK K m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hpt F₁)) (by positivity)
    _ = 1 := by simp [card_monicDegK, hqpos.ne']

/-- Triangle inequality: `|fullSpacePhaseCorrK K h n Φ| ≤ fullSpacePhaseFibreL1K K h n Φ`. -/
theorem abs_fullSpacePhaseCorrK_le_fullSpacePhaseFibreL1K {L : ℕ} (h : Fin L → K[X])
    (n : ℕ) (Φ : K[X] → ZMod 2) :
    |fullSpacePhaseCorrK K h n Φ| ≤ fullSpacePhaseFibreL1K K h n Φ := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold fullSpacePhaseCorrK fullSpacePhaseFibreL1K
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hnm_ex : ∃ m, n = 2 * m := by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩
    obtain ⟨m, rfl⟩ := hnm_ex
    let _ : Fintype (MonicDegK K (2 * m)) := fintypeMonicDegK K (2 * m)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : MonicDegK K (2 * m), (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1)) =
        ∑ F₁ : Polynomial.degreeLT K m, evenPhaseFibreSumK h m Φ F₁.1 := by
      have heq := Fintype.sum_equiv (frobSplitEquivEvenK (K := K) m)
        (fun F => (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1))
        (fun p => (∏ i : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        (fun F => by
          have hsp := (frobenius_split_exists_K F.1).symm
          simp only [frobSplitEquivEvenK, Equiv.coe_fn_mk]
          congr 1
          · exact Finset.prod_congr rfl (fun i _ => by conv_lhs => rw [← hsp])
          · congr 1; conv_lhs => rw [← hsp])
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m))]
    unfold evenFullSpacePhaseFibreL1K
    have hpow : (qK K : ℝ) ^ (2 * m) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ m := by rw [two_mul, pow_add]
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (qK K : ℝ) ^ m) * ((∑ i : Polynomial.degreeLT K m, (|evenPhaseFibreSumK h m Φ i.1| : ℝ)) / (qK K : ℝ) ^ m) =
        (∑ i : Polynomial.degreeLT K m, (|evenPhaseFibreSumK h m Φ i.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ m) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _
  · rw [ite_eq_right hev]
    rw [Nat.not_even_iff_odd] at hev
    obtain ⟨m, rfl⟩ := hev
    let _ : Fintype (MonicDegK K (2 * m + 1)) := fintypeMonicDegK K (2 * m + 1)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : MonicDegK K (2 * m + 1), (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1)) =
        ∑ F₁ : MonicDegK K m, oddPhaseFibreSumK h m Φ F₁.1 := by
      have heq := Fintype.sum_equiv (frobSplitEquivOddK (K := K) m)
        (fun F => (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1))
        (fun p => (∏ i : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        (fun F => by
          have hsp := (frobenius_split_exists_K F.1).symm
          simp only [frobSplitEquivOddK, Equiv.coe_fn_mk]
          congr 1
          · exact Finset.prod_congr rfl (fun i _ => by conv_lhs => rw [← hsp])
          · congr 1; conv_lhs => rw [← hsp])
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m + 1))]
    unfold oddFullSpacePhaseFibreL1K
    have hpow : (qK K : ℝ) ^ (2 * m + 1) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (qK K : ℝ) ^ m) * ((∑ i : MonicDegK K m, (|oddPhaseFibreSumK h m Φ i.1| : ℝ)) / (qK K : ℝ) ^ (m + 1)) =
        (∑ i : MonicDegK K m, (|oddPhaseFibreSumK h m Φ i.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1)) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _

end GeneralChar2Field

end GoldbachF2tExp2BdhAux.Part30a
