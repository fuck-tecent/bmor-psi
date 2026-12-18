import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPairedModule
import Mathlib.GroupTheory.SemidirectProduct

namespace SelectionLeinster

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

abbrev StablePairedSubmodules :=
  {W : Submodule (ZMod 2) (PairedModule ι κ) //
    ∀ g : Matrix.SpecialLinearGroup ι (ZMod 2), ∀ v ∈ W, pairedLinearEquiv g v ∈ W}

noncomputable def stablePairedEquiv [Nontrivial ι] (i₀ : ι) (hcard : 3 ≤ Fintype.card ι) :
    StablePairedSubmodules (ι := ι) (κ := κ) ≃
      Submodule (ZMod 2) (κ → ZMod 2) × Submodule (ZMod 2) (κ → ZMod 2) where
  toFun W := (naturalMultiplicity W.1 i₀,dualMultiplicity W.1 i₀)
  invFun R := ⟨pairedSubmodule R.1 R.2,pairedSubmodule_stable R.1 R.2⟩
  left_inv W := by
    apply Subtype.ext
    exact (stable_submodule_eq_pairedSubmodule i₀ hcard W.1 W.2).symm
  right_inv R := by simp

noncomputable def rowsToPaired (u u' : ι → κ → ZMod 2) : PairedModule ι κ :=
  (∑ i, naturalRow i (u i)) + (∑ i, dualRow i (u' i))

@[simp] lemma rowsToPaired_natural (u u' : ι → κ → ZMod 2) (a : κ) (i : ι) :
    (rowsToPaired u u').1 a i = u i a := by
  simp [rowsToPaired,Prod.fst_sum,Finset.sum_apply,Pi.single_apply]

@[simp] lemma rowsToPaired_dual (u u' : ι → κ → ZMod 2) (a : κ) (i : ι) :
    (rowsToPaired u u').2 a (Pi.single i 1) = u' i a := by
  simp [rowsToPaired,Prod.snd_sum,Finset.sum_apply,Pi.single_apply,map_sum, mul_comm]

noncomputable def pairedSubmoduleEquivRows
    (R R' : Submodule (ZMod 2) (κ → ZMod 2)) :
    (pairedSubmodule (ι := ι) R R') ≃ (ι → R) × (ι → R') where
  toFun v := (fun i => ⟨fun a => v.1.1 a i,v.2.1 i⟩,
    fun i => ⟨fun a => v.1.2 a (Pi.single i 1),v.2.2 i⟩)
  invFun u := ⟨rowsToPaired (fun i => (u.1 i).1) (fun i => (u.2 i).1),by
    constructor
    · intro i
      simpa only [rowsToPaired_natural] using (u.1 i).2
    · intro i
      simpa only [rowsToPaired_dual] using (u.2 i).2⟩
  left_inv v := by
    apply Subtype.ext
    exact pairedModule_row_decomposition v.1
  right_inv u := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      funext a
      exact rowsToPaired_natural _ _ a i
    · funext i
      apply Subtype.ext
      funext a
      exact rowsToPaired_dual _ _ a i

theorem card_pairedSubmodule (R R' : Submodule (ZMod 2) (κ → ZMod 2)) :
    Nat.card (pairedSubmodule (ι := ι) R R') =
      (Nat.card R)^(Fintype.card ι) * (Nat.card R')^(Fintype.card ι) := by
  rw [Nat.card_congr (pairedSubmoduleEquivRows (ι := ι) R R'),Nat.card_prod,
    Nat.card_fun,Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

lemma pairedSubmodule_le_iff (i₀ : ι)
    (R R' K K' : Submodule (ZMod 2) (κ → ZMod 2)) :
    pairedSubmodule (ι := ι) R R' ≤ pairedSubmodule K K' ↔ R ≤ K ∧ R' ≤ K' := by
  constructor
  · intro h
    constructor
    · intro r hr
      have hv : naturalRow i₀ r ∈ pairedSubmodule R R' := by
        change r ∈ naturalMultiplicity (pairedSubmodule R R') i₀
        simpa using hr
      have ht := h hv
      simpa using ht.1 i₀
    · intro r hr
      have hv : dualRow i₀ r ∈ pairedSubmodule R R' := by
        change r ∈ dualMultiplicity (pairedSubmodule R R') i₀
        simpa using hr
      have ht := h hv
      simpa using ht.2 i₀
  · rintro ⟨h,h'⟩ v hv
    exact ⟨fun i => h (hv.1 i),fun i => h' (hv.2 i)⟩

noncomputable def stablePairedUnderEquiv [Nontrivial ι] (i₀ : ι) (hcard : 3 ≤ Fintype.card ι)
    (K K' : Submodule (ZMod 2) (κ → ZMod 2)) :
    {W : StablePairedSubmodules (ι := ι) (κ := κ) // W.1 ≤ pairedSubmodule K K'} ≃
      {R : Submodule (ZMod 2) (κ → ZMod 2) // R ≤ K} ×
        {R : Submodule (ZMod 2) (κ → ZMod 2) // R ≤ K'} where
  toFun W := by
    have h := W.2
    rw [stable_submodule_eq_pairedSubmodule i₀ hcard W.1.1 W.1.2] at h
    have hc := (pairedSubmodule_le_iff i₀ _ _ _ _).mp h
    exact (⟨naturalMultiplicity W.1.1 i₀,hc.1⟩,⟨dualMultiplicity W.1.1 i₀,hc.2⟩)
  invFun R := ⟨⟨pairedSubmodule R.1.1 R.2.1,pairedSubmodule_stable _ _⟩,
    (pairedSubmodule_le_iff i₀ _ _ _ _).mpr ⟨R.1.2,R.2.2⟩⟩
  left_inv W := by
    apply Subtype.ext
    apply Subtype.ext
    exact (stable_submodule_eq_pairedSubmodule i₀ hcard W.1.1 W.1.2).symm
  right_inv R := by
    apply Prod.ext <;> apply Subtype.ext <;> simp

end SelectionLeinster
