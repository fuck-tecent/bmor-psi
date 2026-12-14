import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.DiffSocle.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
# Semisimplicity from a semilinear symmetry

Use the sum of all differential subspaces of least positive dimension.
A semilinear injection sends such a subspace to a set spanning another
one, even when the field endomorphism is not surjective.
-/

noncomputable section

namespace Dwork.Birch

open Module

section

variable {K L M : Type*} [Field K] [Field L] [Algebra K L] {D : Derivation K L L}
    [AddCommGroup M] [Module L M] [FiniteDimensional L M]
    {dM : DiffMod K L D M}

private lemma exists_diff_image
    {F : M → M}
    (h0 : F 0 = 0) (hinj : Function.Injective F)
    (hadd : ∀ x y, F (x + y) = F x + F y)
    (hsmul : ∀ a : L, ∀ x, ∃ b : L, F (a • x) = b • F x)
    (hD : ∀ x, ∃ b : L, dM.nabla (F x) = b • F (dM.nabla x))
    (V : DiffSubmodule dM) (hV : V.toSubmodule ≠ ⊥) :
    ∃ W : DiffSubmodule dM, W.toSubmodule ≠ ⊥ ∧
      finrank L W.toSubmodule ≤ finrank L V.toSubmodule ∧
      ∀ x ∈ V.toSubmodule, F x ∈ W.toSubmodule := by
  classical
  let b := Module.finBasis L V.toSubmodule
  let s := Set.range (fun i => F (b i).val)
  let W := Submodule.span L s
  have him : ∀ x ∈ V.toSubmodule, F x ∈ W := by
    intro x hx
    let v : V.toSubmodule := ⟨x, hx⟩
    have hv : v ∈ Submodule.span L (Set.range b) := by rw [b.span_eq]; trivial
    change F v.val ∈ W
    refine Submodule.span_induction (p := fun y _ => F y.val ∈ W) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩
    · exact h0.symm ▸ W.zero_mem
    · intro y z _ _ hy hz
      change F (y.val + z.val) ∈ W
      rw [hadd]
      exact W.add_mem hy hz
    · intro a y _ hy
      obtain ⟨c, hc⟩ := hsmul a y.val
      change F (a • y.val) ∈ W
      rw [hc]
      exact W.smul_mem _ hy
  have hW : ∀ x ∈ W, dM.nabla x ∈ W := by
    intro x hx
    refine Submodule.span_induction (p := fun y _ => dM.nabla y ∈ W) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      obtain ⟨c, hc⟩ := hD (b i).val
      rw [hc]
      exact W.smul_mem _ (him _ (V.nabla_mem (b i).property))
    · rw [map_zero]; exact W.zero_mem
    · intro y z _ _ hy hz
      rw [map_add]; exact W.add_mem hy hz
    · intro a y hy hd
      rw [dM.leibniz]
      exact W.add_mem (W.smul_mem _ hy) (W.smul_mem _ hd)
  refine ⟨⟨W, fun x => hW x⟩, ?_, ?_, him⟩
  · change W ≠ ⊥
    intro he
    apply hV
    refine bot_unique ?_
    intro x hx
    have hf := him x hx
    rw [he, Submodule.mem_bot] at hf
    rw [Submodule.mem_bot]
    exact hinj (hf.trans h0.symm)
  · change finrank L W ≤ finrank L V.toSubmodule
    exact (finrank_range_le_card (fun i => F (b i).val)).trans (by simp)

private lemma exists_maximal_disjoint_diff (N : DiffSubmodule dM) :
    ∃ V : DiffSubmodule dM, N ⊓ V = ⊥ ∧ ∀ W : DiffSubmodule dM,
      N ⊓ W = ⊥ → V ≤ W → V = W := by
  classical
  let P : ℕ → Prop := fun j => ∃ V : DiffSubmodule dM, N ⊓ V = ⊥ ∧ finrank L V.toSubmodule = j
  have hp : P 0 := ⟨⊥, by simp, by simp⟩
  obtain ⟨V, hV, hdim⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank L M)) hp
  refine ⟨V, hV, fun W hW hle => DiffSubmodule.ext
    (Submodule.eq_of_le_of_finrank_le hle ?_)⟩
  rw [hdim]
  exact Nat.le_findGreatest W.toSubmodule.finrank_le (P := P) ⟨W, hW, rfl⟩

omit [FiniteDimensional L M] in
private lemma disjoint_diff_grow {N V W : DiffSubmodule dM}
    (hV : N ⊓ V = ⊥) (hW : (N ⊔ V) ⊓ W = ⊥) :
    N ⊓ (V ⊔ W) = ⊥ := by
  have hNV : Disjoint N.toSubmodule V.toSubmodule :=
    disjoint_iff.mpr (congrArg DiffSubmodule.toSubmodule hV)
  have hNVW : Disjoint (N.toSubmodule ⊔ V.toSubmodule) W.toSubmodule :=
    disjoint_iff.mpr (congrArg DiffSubmodule.toSubmodule hW)
  apply DiffSubmodule.ext
  rw [DiffSubmodule.toSubmodule_inf, DiffSubmodule.toSubmodule_sup,
    DiffSubmodule.toSubmodule_bot, ← disjoint_iff, Submodule.disjoint_def]
  rintro x hx h
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h
  have hz' : z ∈ N.toSubmodule ⊔ V.toSubmodule := by
    have hz' := (N.toSubmodule ⊔ V.toSubmodule).sub_mem (Submodule.mem_sup_left hx)
      (Submodule.mem_sup_right hy)
    simpa using hz'
  obtain rfl : z = 0 := Submodule.disjoint_def.mp hNVW z hz' hz
  rw [add_zero] at hx ⊢
  exact Submodule.disjoint_def.mp hNV y hx hy

/-- A semilinear injection that commutes with the connection up to scalars
and has no proper nonzero stable differential space forces semisimplicity. -/
theorem semisimple_of_no_fixed [Nontrivial M]
    (F : M → M) (h0 : F 0 = 0) (hinj : Function.Injective F)
    (hadd : ∀ x y, F (x + y) = F x + F y)
    (hsmul : ∀ a : L, ∀ x, ∃ b : L, F (a • x) = b • F x)
    (hD : ∀ x, ∃ b : L, dM.nabla (F x) = b • F (dM.nabla x))
    (hfixed : ∀ V : DiffSubmodule dM, V.toSubmodule ≠ ⊥ →
      (∀ x ∈ V.toSubmodule, F x ∈ V.toSubmodule) → V.toSubmodule = ⊤) :
    IsDiffSemisimple dM := by
  classical
  let P : ℕ → Prop := fun j =>
    ∃ V : DiffSubmodule dM, V.toSubmodule ≠ ⊥ ∧ finrank L V.toSubmodule = j
  have hp : ∃ j, P j := ⟨_, ⊤, by simp, rfl⟩
  let d := Nat.find hp
  obtain ⟨V₀, hV₀, hdim₀⟩ := Nat.find_spec hp
  have hmin : ∀ V : DiffSubmodule dM, V.toSubmodule ≠ ⊥ → d ≤ finrank L V.toSubmodule :=
    fun V hV => Nat.find_min' hp ⟨V, hV, rfl⟩
  let J := {V : DiffSubmodule dM // V.toSubmodule ≠ ⊥ ∧ finrank L V.toSubmodule = d}
  let W : J → Submodule L M := fun j => j.val.toSubmodule
  let S := ⨆ j, W j
  have hS : ∀ x ∈ S, dM.nabla x ∈ S := by
    intro x hx
    refine Submodule.iSup_induction W (motive := fun y => dM.nabla y ∈ S) hx
      (fun j y hy => (le_iSup W j) (j.val.nabla_mem hy)) ?_ ?_
    · rw [map_zero]; exact S.zero_mem
    · intro y z hy hz
      rw [map_add]; exact S.add_mem hy hz
  have hne : S ≠ ⊥ := by
    intro h
    have hle : V₀.toSubmodule ≤ S := le_iSup W ⟨V₀, hV₀, hdim₀⟩
    rw [h] at hle
    exact hV₀ (bot_unique hle)
  have htop : S = ⊤ := by
    apply hfixed ⟨S, fun x => hS x⟩ hne
    intro x hx
    refine Submodule.iSup_induction W (motive := fun y => F y ∈ S) hx ?_ ?_ ?_
    · intro j y hy
      obtain ⟨V, hV, hd, him⟩ := exists_diff_image h0 hinj hadd hsmul hD j.val j.property.1
      have hdim : finrank L V.toSubmodule = d :=
        le_antisymm (hd.trans j.property.2.le) (hmin _ hV)
      exact (le_iSup W ⟨V, hV, hdim⟩) (him y hy)
    · rw [h0]; exact S.zero_mem
    · intro y z hy hz
      rw [hadd]; exact S.add_mem hy hz
  intro N
  obtain ⟨V, hV, hmax⟩ := exists_maximal_disjoint_diff N
  refine ⟨V, hV, DiffSubmodule.ext (top_unique ?_)⟩
  rw [← htop]
  refine iSup_le fun j => ?_
  change j.val.toSubmodule ≤ (N ⊔ V).toSubmodule
  by_cases hbot : ((N ⊔ V) ⊓ j.val).toSubmodule = ⊥
  · have he := hmax (V ⊔ j.val) (disjoint_diff_grow hV (DiffSubmodule.ext hbot)) le_sup_left
    have hle : j.val ≤ V := he.symm ▸ le_sup_right
    exact le_trans (show j.val.toSubmodule ≤ V.toSubmodule from hle) le_sup_right
  · have hd := (hmin _ hbot)
    have he : ((N ⊔ V) ⊓ j.val).toSubmodule = j.val.toSubmodule :=
      Submodule.eq_of_le_of_finrank_le inf_le_right (j.property.2.le.trans hd)
    exact he ▸ inf_le_left

end

end Dwork.Birch
