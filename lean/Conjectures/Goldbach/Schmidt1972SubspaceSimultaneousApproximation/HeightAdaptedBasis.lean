import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.PID

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.AdaptedBasis
section

open Module Set Submodule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace ZLattice

omit [NormedSpace ℝ E] in

theorem discreteTopology_of_le {L N : Submodule ℤ E} [DiscreteTopology L] (h : N ≤ L) :
    DiscreteTopology N := by
  refine DiscreteTopology.of_continuous_injective (f := fun x : N ↦ (⟨(x : E), h x.2⟩ : L))
    (continuous_subtype_val.subtype_mk _) fun x y hxy ↦ ?_
  have hxy' : (x : E) = (y : E) := congrArg (fun z : L ↦ (z : E)) hxy
  exact Subtype.ext hxy'

theorem finrank_int_eq_finrank_real [FiniteDimensional ℝ E] {L N : Submodule ℤ E}
    [DiscreteTopology L] (h : N ≤ L) : finrank ℤ N = finrank ℝ (span ℝ (N : Set E)) := by
  have hdisc : DiscreteTopology (span ℤ (N : Set E)) := by
    rw [Submodule.span_eq]
    exact discreteTopology_of_le h
  have h2 := Real.finrank_eq_int_finrank_of_discrete hdisc
  rw [Set.finrank, Set.finrank, Submodule.span_eq] at h2
  exact h2.symm

def flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) : Submodule ℤ E :=
  L ⊓ (span ℝ (v '' {i : Fin n | (i : ℕ) < j})).restrictScalars ℤ

theorem mem_flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) {x : E} :
    x ∈ flagPart L v j ↔ x ∈ L ∧ x ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) :=
  Iff.rfl

theorem flagPart_le {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (j : ℕ) : flagPart L v j ≤ L :=
  inf_le_left

theorem flagPart_zero {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) : flagPart L v 0 = ⊥ := by
  have hempty : {i : Fin n | (i : ℕ) < 0} = (∅ : Set (Fin n)) := by ext i; simp
  rw [flagPart, hempty]
  simp

theorem flagPart_mono {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) {j k : ℕ} (hjk : j ≤ k) :
    flagPart L v j ≤ flagPart L v k := by
  rintro x ⟨hxL, hxW⟩
  exact ⟨hxL, span_mono (Set.image_mono fun i hi ↦ lt_of_lt_of_le hi hjk) hxW⟩

theorem mem_flagPart_of_lt {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (hvL : ∀ i, v i ∈ L)
    {i : Fin n} {j : ℕ} (hij : (i : ℕ) < j) : v i ∈ flagPart L v j :=
  ⟨hvL i, subset_span ⟨i, hij, rfl⟩⟩

theorem span_flagPart {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) (hvL : ∀ i, v i ∈ L) (j : ℕ) :
    span ℝ ((flagPart L v j : Submodule ℤ E) : Set E) = span ℝ (v '' {i : Fin n | (i : ℕ) < j}) :=
  le_antisymm (span_le.2 fun _ hx ↦ hx.2) (span_le.2 (by
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span (mem_flagPart_of_lt L v hvL hi)))

theorem flagPart_saturated {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E) {c : ℤ} (hc : c ≠ 0)
    {j : ℕ} {z : E} (hz : z ∈ L) (hcz : c • z ∈ flagPart L v j) : z ∈ flagPart L v j := by
  rw [mem_flagPart]
  refine ⟨hz, ?_⟩
  have h1 : (c : ℝ) • z ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) := by
    rw [Int.cast_smul_eq_zsmul]
    exact ((mem_flagPart L v j).1 hcz).2
  have hz' : z = ((c : ℝ))⁻¹ • ((c : ℝ) • z) := by
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc), one_smul]
  rw [hz']
  exact Submodule.smul_mem _ _ h1

theorem finrank_flagPart [FiniteDimensional ℝ E] {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L]
    (v : Fin n → E) (hv : LinearIndependent ℝ v) (hvL : ∀ i, v i ∈ L) {j : ℕ} (hj : j ≤ n) :
    finrank ℤ (flagPart L v j) = j := by
  have hset : v '' {i : Fin n | (i : ℕ) < j} = Set.range (v ∘ Fin.castLE hj) := by
    rw [Set.range_comp, Fin.range_castLE]
  rw [finrank_int_eq_finrank_real (flagPart_le L v j), span_flagPart L v hvL j, hset,
    finrank_span_eq_card (hv.comp _ (Fin.castLE_injective hj)), Fintype.card_fin]

theorem flagPart_eq_self [FiniteDimensional ℝ E] {n : ℕ} (L : Submodule ℤ E) (v : Fin n → E)
    (hn : n = finrank ℝ E) (hv : LinearIndependent ℝ v) : flagPart L v n = L := by
  have huniv : {i : Fin n | (i : ℕ) < n} = (Set.univ : Set (Fin n)) := by ext i; simp
  have hWn : span ℝ (v '' {i : Fin n | (i : ℕ) < n}) = ⊤ := by
    rw [huniv, Set.image_univ]
    exact hv.span_eq_top_of_card_eq_finrank' (by simp [hn])
  rw [flagPart, hWn, Submodule.restrictScalars_top, inf_top_eq]

omit [NormedSpace ℝ E] in

theorem exists_extending {N N' : Submodule ℤ E} (hle : N ≤ N') [Module.Finite ℤ N']
    (hsat : ∀ c : ℤ, c ≠ 0 → ∀ z ∈ N', c • z ∈ N → z ∈ N)
    (hrank : finrank ℤ N' = finrank ℤ N + 1) :
    ∃ y ∈ N', (∀ c : ℤ, ∀ x ∈ N, c • y + x = 0 → c = 0) ∧
      ∀ z ∈ N', ∃ c : ℤ, z + c • y ∈ N := by
  classical
  set P : Submodule ℤ N' := Submodule.comap N'.subtype N with hP
  have hPrank : finrank ℤ P = finrank ℤ N := by
    rw [hP, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq]
  have hQrank : finrank ℤ (N' ⧸ P) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank (R := ℤ) P
    omega
  have htf : Module.IsTorsionFree ℤ (N' ⧸ P) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun c q hq ↦ ?_
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inl rfl
    refine Or.inr ?_
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective P q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hP,
      Submodule.mem_comap] at hq
    rw [Submodule.Quotient.mk_eq_zero, hP, Submodule.mem_comap]
    exact hsat c hc z z.2 (by simpa using hq)
  have hfree : Module.Free ℤ (N' ⧸ P) := Module.free_iff_isTorsionFree.2 htf
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (N' ⧸ P)) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, hQrank]
  set e : Basis (Fin 1) ℤ (N' ⧸ P) :=
    (Module.Free.chooseBasis ℤ (N' ⧸ P)).reindex (Fintype.equivFinOfCardEq hcard) with he
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective P (e 0)
  have hyN : (y : E) ∉ N := by
    intro hmem
    have : Submodule.Quotient.mk y = (0 : N' ⧸ P) :=
      (Submodule.Quotient.mk_eq_zero P).2 (by rw [hP, Submodule.mem_comap]; exact hmem)
    rw [hy] at this
    exact e.ne_zero 0 this
  have hli : ∀ c : ℤ, ∀ x ∈ N, c • (y : E) + x = 0 → c = 0 := by
    intro c x hx hcx
    by_contra hc
    refine hyN (hsat c hc _ y.2 ?_)
    rw [eq_neg_of_add_eq_zero_left hcx]
    exact neg_mem hx
  have hsp : ∀ z ∈ N', ∃ c : ℤ, z + c • (y : E) ∈ N := by
    intro z hz
    refine ⟨-(e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0), ?_⟩
    have hz' : Submodule.Quotient.mk (⟨z, hz⟩ : N')
        = e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0 • e 0 := by
      conv_lhs => rw [← e.sum_repr (Submodule.Quotient.mk (⟨z, hz⟩ : N'))]
      simp
    have hzero : Submodule.Quotient.mk
        ((⟨z, hz⟩ : N') + (-(e.repr (Submodule.Quotient.mk (⟨z, hz⟩ : N')) 0)) • y)
          = (0 : N' ⧸ P) := by
      rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, hy, neg_smul, ← hz']
      simp
    simpa [hP] using (Submodule.Quotient.mk_eq_zero P).1 hzero
  exact ⟨(y : E), y.2, hli, hsp⟩

omit [NormedSpace ℝ E] in

theorem extending_congr {N N' : Submodule ℤ E} {y y' : E} (hyy' : y' - y ∈ N)
    (hli : ∀ c : ℤ, ∀ x ∈ N, c • y + x = 0 → c = 0)
    (hsp : ∀ z ∈ N', ∃ c : ℤ, z + c • y ∈ N) :
    (∀ c : ℤ, ∀ x ∈ N, c • y' + x = 0 → c = 0) ∧ ∀ z ∈ N', ∃ c : ℤ, z + c • y' ∈ N := by
  constructor
  · intro c x hx hcx
    refine hli c (c • (y' - y) + x) (N.add_mem (N.smul_mem c hyy') hx) ?_
    rw [← hcx, smul_sub]
    abel
  · intro z hz
    obtain ⟨c, hc⟩ := hsp z hz
    refine ⟨c, ?_⟩
    have heq : z + c • y' = z + c • y + c • (y' - y) := by
      rw [smul_sub]
      abel
    rw [heq]
    exact N.add_mem hc (N.smul_mem c hyy')

theorem exists_basis_adapted [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    {n : ℕ} (hn : n = finrank ℝ E) {v : Fin n → E} (hvL : ∀ i, v i ∈ L)
    (hv : LinearIndependent ℝ v) :
    ∃ b : Basis (Fin n) ℤ L,
      (∀ j : ℕ, span ℤ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) =
          L ⊓ (span ℝ (v '' {i : Fin n | (i : ℕ) < j})).restrictScalars ℤ) ∧
      ∀ j : ℕ, span ℝ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) =
          span ℝ (v '' {i : Fin n | (i : ℕ) < j}) := by
  classical
  have key : ∀ j, j ≤ n → ∃ b : Basis (Fin j) ℤ (flagPart L v j), ∀ k, k ≤ j →
      span ℤ ((fun i ↦ ((b i : flagPart L v j) : E)) '' {i : Fin j | (i : ℕ) < k})
        = flagPart L v k := by
    intro j
    induction j with
    | zero =>
      intro _
      have h0 : flagPart L v 0 = ⊥ := flagPart_zero L v
      have : Subsingleton (flagPart L v 0) := by rw [h0]; infer_instance
      refine ⟨Basis.empty _, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := Nat.le_zero.1 hk
      rw [show {i : Fin 0 | (i : ℕ) < 0} = (∅ : Set (Fin 0)) from Set.eq_empty_of_isEmpty _,
        Set.image_empty, Submodule.span_empty, h0]
    | succ j ih =>
      intro hj
      obtain ⟨b, hb⟩ := ih (Nat.le_of_succ_le hj)
      have hdisc : DiscreteTopology (flagPart L v (j + 1)) :=
        discreteTopology_of_le (flagPart_le L v (j + 1))
      have hmono : flagPart L v j ≤ flagPart L v (j + 1) := flagPart_mono L v (Nat.le_succ j)
      obtain ⟨y, hyN, hli, hsp⟩ := exists_extending hmono
        (fun c hc z hz hcz ↦ flagPart_saturated L v hc (flagPart_le L v (j + 1) hz) hcz)
        (by rw [finrank_flagPart L v hv hvL hj,
              finrank_flagPart L v hv hvL (Nat.le_of_succ_le hj)])
      refine ⟨Basis.mkFinSnocOfLE b hmono y hyN hli hsp, fun k hk ↦ ?_⟩
      have hcs : ∀ i : Fin j,
          ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp (Fin.castSucc i) :
              flagPart L v (j + 1)) : E) = ((b i : flagPart L v j) : E) := by
        intro i
        simp
      rcases eq_or_lt_of_le hk with rfl | hk'
      · have huniv : {i : Fin (j + 1) | (i : ℕ) < j + 1} = (Set.univ : Set (Fin (j + 1))) := by
          ext i; simpa using i.isLt
        rw [huniv, Set.image_univ,
          show (fun i ↦ ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp i :
              flagPart L v (j + 1)) : E))
            = (flagPart L v (j + 1)).subtype ∘ Basis.mkFinSnocOfLE b hmono y hyN hli hsp from rfl,
          Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]
      · have hkj : k ≤ j := Nat.lt_succ_iff.1 hk'
        have hset : {i : Fin (j + 1) | (i : ℕ) < k}
            = Fin.castSucc '' {i : Fin j | (i : ℕ) < k} := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          constructor
          · intro hi
            exact ⟨⟨i, lt_of_lt_of_le hi hkj⟩, hi, by ext; rfl⟩
          · rintro ⟨i', hi', rfl⟩
            simpa using hi'
        rw [hset, ← Set.image_comp,
          show ((fun i ↦ ((Basis.mkFinSnocOfLE b hmono y hyN hli hsp i :
              flagPart L v (j + 1)) : E)) ∘ Fin.castSucc)
            = fun i ↦ ((b i : flagPart L v j) : E) from funext hcs]
        exact hb k hkj
  obtain ⟨b, hb⟩ := key n le_rfl
  have hmin : ∀ j : ℕ, {i : Fin n | (i : ℕ) < j} = {i : Fin n | (i : ℕ) < min j n} := by
    intro j
    ext i
    simp only [Set.mem_ofPred_eq, lt_min_iff, and_iff_left i.isLt]
  have hLn : flagPart L v n = L := flagPart_eq_self L v hn hv
  have hcoe : (fun i ↦ (((b.map (LinearEquiv.ofEq _ _ hLn)) i : L) : E))
      = fun i ↦ ((b i : flagPart L v n) : E) := by
    funext i
    simp
  refine ⟨b.map (LinearEquiv.ofEq _ _ hLn), fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [hcoe, hmin j]
    exact hb _ (min_le_right j n)
  · rw [hcoe, hmin j, ← Submodule.span_span_of_tower (R := ℤ) (S := ℝ),
      hb _ (min_le_right j n)]
    exact span_flagPart L v hvL _

theorem exists_basis_mem_span_int_of_mem_span_real [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] {n : ℕ} (hn : n = finrank ℝ E) {v : Fin n → E} (hvL : ∀ i, v i ∈ L)
    (hv : LinearIndependent ℝ v) :
    ∃ b : Basis (Fin n) ℤ L, ∀ (j : ℕ) (x : E), x ∈ L →
      x ∈ span ℝ (v '' {i : Fin n | (i : ℕ) < j}) →
        x ∈ span ℤ ((fun i ↦ ((b i : L) : E)) '' {i : Fin n | (i : ℕ) < j}) := by
  obtain ⟨b, hb, -⟩ := exists_basis_adapted L hn hvL hv
  exact ⟨b, fun j x hxL hxs ↦ (hb j).ge (Submodule.mem_inf.2
    ⟨hxL, (Submodule.restrictScalars_mem ℤ _ x).2 hxs⟩)⟩

end ZLattice
