import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.Core
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.PermOrbits
import Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep.Euler

/-!
# Edge Contraction, Chord Insertion, and Face Triangulation for Dart Maps

Proves:
- `contractEdge`: contracts a non-loop edge `{d₀, M.α d₀}`, preserving `eulerDefect` and `IsPlanar`
- `insertChord`: splits a face of length `L ≥ 2` along two distinct darts in the same face,
  preserving `eulerDefect`, `IsPlanar`, and `V`, while recording exact new orbit lengths
- `exists_triangulated_supermap`: embeds any planar `DartMap` into a planar `DartMap` on an
  equivalent vertex set whose every `φ`-orbit has length at most `3`
-/

namespace Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep

open Conjectures.Cuts.Refute386f98f1c42de874af53aaf5

section ContractEdge

/-- Vertex merge map sending `M.src (M.α d₀)` to `M.src d₀` and keeping all other vertices. -/
def contractMergeV (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀))
    (w : M.V) : {x : M.V // x ≠ M.src (M.α d₀)} :=
  if h : w = M.src (M.α d₀) then ⟨M.src d₀, hne⟩ else ⟨w, h⟩

lemma contractMergeV_src_α (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀)) :
    contractMergeV M d₀ hne (M.src (M.α d₀)) = ⟨M.src d₀, hne⟩ := by
  simp [contractMergeV]

lemma contractMergeV_src_d0 (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀)) :
    contractMergeV M d₀ hne (M.src d₀) = ⟨M.src d₀, hne⟩ := by
  simp [contractMergeV, hne]

lemma contractMergeV_of_ne (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀))
    {w : M.V} (hw : w ≠ M.src (M.α d₀)) :
    contractMergeV M d₀ hne w = ⟨w, hw⟩ := by
  simp [contractMergeV, hw]

lemma contractMergeV_eq_iff (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀))
    (w₁ w₂ : M.V) :
    contractMergeV M d₀ hne w₁ = contractMergeV M d₀ hne w₂ ↔
      w₁ = w₂ ∨
      (w₁ = M.src d₀ ∧ w₂ = M.src (M.α d₀)) ∨
      (w₁ = M.src (M.α d₀) ∧ w₂ = M.src d₀) := by
  dsimp only [contractMergeV]
  split_ifs with h1 h2 h2
  · exact ⟨fun _ => Or.inl (h1.trans h2.symm), fun _ => rfl⟩
  · constructor
    · intro h; exact Or.inr (Or.inr ⟨h1, (congrArg Subtype.val h).symm⟩)
    · rintro (rfl | ⟨h', _⟩ | ⟨_, rfl⟩)
      · exact (h2 h1).elim
      · exact (hne (h'.symm.trans h1)).elim
      · rfl
  · constructor
    · intro h; exact Or.inr (Or.inl ⟨congrArg Subtype.val h, h2⟩)
    · rintro (rfl | ⟨rfl, _⟩ | ⟨h', _⟩)
      · exact (h1 h2).elim
      · rfl
      · exact (h1 h').elim
  · constructor
    · intro h; exact Or.inl (congrArg Subtype.val h)
    · rintro (rfl | ⟨_, h'⟩ | ⟨h', _⟩)
      · rfl
      · exact (h2 h').elim
      · exact (h1 h').elim

/-- Merged rotation permutation `swap d₀ (M.α d₀) * M.σ` on `M.D`. -/
def conσm (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  Equiv.swap d₀ (M.α d₀) * M.σ

/-- Intermediate permutation detaching `d₀` from `conσm`. -/
def conσ1 (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  detach d₀ (conσm M d₀)

/-- Intermediate permutation detaching `M.α d₀` from `conσ1`. -/
def conσ2 (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  detach (M.α d₀) (conσ1 M d₀)

lemma conσm_mergeV (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀)) (d : M.D) :
    contractMergeV M d₀ hne (M.src (conσm M d₀ d)) = contractMergeV M d₀ hne (M.src d) := by
  change contractMergeV M d₀ hne (M.src (Equiv.swap d₀ (M.α d₀) (M.σ d))) = _
  by_cases h1 : M.σ d = d₀
  · rw [h1, Equiv.swap_apply_left, contractMergeV_src_α, ← M.src_σ d, h1, contractMergeV_src_d0]
  · by_cases h2 : M.σ d = M.α d₀
    · rw [h2, Equiv.swap_apply_right, contractMergeV_src_d0, ← M.src_σ d, h2, contractMergeV_src_α]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, M.src_σ]

lemma conσ1_self (M : DartMap) (d₀ : M.D) : conσ1 M d₀ d₀ = d₀ :=
  detach_self d₀ (conσm M d₀)

lemma conσ2_self_α (M : DartMap) (d₀ : M.D) : conσ2 M d₀ (M.α d₀) = M.α d₀ :=
  detach_self (M.α d₀) (conσ1 M d₀)

lemma conσ2_self (M : DartMap) (d₀ : M.D) : conσ2 M d₀ d₀ = d₀ := by
  have hne : d₀ ≠ M.α d₀ := (M.α_ne_self d₀).symm
  rw [conσ2, detach_of_ne (M.α d₀) (conσ1 M d₀) hne, conσ1_self]
  simp [hne]

lemma conσ1_mergeV (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀)) (d : M.D) :
    contractMergeV M d₀ hne (M.src (conσ1 M d₀ d)) = contractMergeV M d₀ hne (M.src d) := by
  by_cases hd : d = d₀
  · rw [hd, conσ1_self]
  · rw [conσ1, detach_of_ne d₀ (conσm M d₀) hd]
    split_ifs with h
    · calc
        contractMergeV M d₀ hne (M.src (conσm M d₀ d₀))
            = contractMergeV M d₀ hne (M.src d₀) := conσm_mergeV M d₀ hne d₀
        _ = contractMergeV M d₀ hne (M.src (conσm M d₀ d)) :=
            congrArg (fun x => contractMergeV M d₀ hne (M.src x)) h.symm
        _ = contractMergeV M d₀ hne (M.src d) := conσm_mergeV M d₀ hne d
    · exact conσm_mergeV M d₀ hne d

lemma conσ2_mergeV (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀)) (d : M.D) :
    contractMergeV M d₀ hne (M.src (conσ2 M d₀ d)) = contractMergeV M d₀ hne (M.src d) := by
  by_cases hd : d = M.α d₀
  · rw [hd, conσ2_self_α]
  · rw [conσ2, detach_of_ne (M.α d₀) (conσ1 M d₀) hd]
    split_ifs with h
    · calc
        contractMergeV M d₀ hne (M.src (conσ1 M d₀ (M.α d₀)))
            = contractMergeV M d₀ hne (M.src (M.α d₀)) := conσ1_mergeV M d₀ hne (M.α d₀)
        _ = contractMergeV M d₀ hne (M.src (conσ1 M d₀ d)) :=
            congrArg (fun x => contractMergeV M d₀ hne (M.src x)) h.symm
        _ = contractMergeV M d₀ hne (M.src d) := conσ1_mergeV M d₀ hne d
    · exact conσ1_mergeV M d₀ hne d

lemma conσ2_preserves_sub (M : DartMap) (d₀ d : M.D) :
    (conσ2 M d₀ d ≠ d₀ ∧ conσ2 M d₀ d ≠ M.α d₀) ↔ (d ≠ d₀ ∧ d ≠ M.α d₀) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => h1 (by rw [heq, conσ2_self]),
            fun heq => h2 (by rw [heq, conσ2_self_α])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => h1 ((conσ2 M d₀).injective (heq.trans (conσ2_self M d₀).symm)),
            fun heq => h2 ((conσ2 M d₀).injective (heq.trans (conσ2_self_α M d₀).symm))⟩

lemma conσm_sameOrbit_iff (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀))
    (d₁ d₂ : M.D) :
    SameOrbit (conσm M d₀) d₁ d₂ ↔
      contractMergeV M d₀ hne (M.src d₁) = contractMergeV M d₀ hne (M.src d₂) := by
  constructor
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, conσm_mergeV M d₀ hne, ih]
  · intro hm
    have hreach_u : ∀ d : M.D, M.src d = M.src d₀ → SameOrbit (conσm M d₀) d (M.α d₀) := by
      intro d hd
      have hex : ∃ k : ℕ, (M.σ ^ k) d = M.σ⁻¹ d₀ :=
        M.σ_trans d (M.σ⁻¹ d₀) (hd.trans (dm_src_σ_inv M d₀).symm)
      let k := Nat.find hex
      have hk_eq : (M.σ ^ k) d = M.σ⁻¹ d₀ := Nat.find_spec hex
      have hpow : ∀ i ≤ k, (conσm M d₀ ^ i) d = (M.σ ^ i) d := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
          change Equiv.swap d₀ (M.α d₀) (M.σ ((M.σ ^ i) d)) = M.σ ((M.σ ^ i) d)
          have hne1 : M.σ ((M.σ ^ i) d) ≠ d₀ := by
            intro h
            have hi_eq : (M.σ ^ i) d = M.σ⁻¹ d₀ := by rw [← h, perm_inv_apply]
            exact Nat.find_min hex (by omega) hi_eq
          have hne2 : M.σ ((M.σ ^ i) d) ≠ M.α d₀ := by
            intro h
            apply hne
            calc M.src d₀ = M.src d := hd.symm
              _ = M.src ((M.σ ^ i) d) := (dm_src_σ_pow M i d).symm
              _ = M.src (M.σ ((M.σ ^ i) d)) := (M.src_σ _).symm
              _ = M.src (M.α d₀) := congrArg M.src h
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hpow k (le_refl _), hk_eq]
      change Equiv.swap d₀ (M.α d₀) (M.σ (M.σ⁻¹ d₀)) = M.α d₀
      rw [perm_apply_inv, Equiv.swap_apply_left]
    have hreach_v : ∀ d : M.D, M.src d = M.src (M.α d₀) → SameOrbit (conσm M d₀) d d₀ := by
      intro d hd
      have hex : ∃ k : ℕ, (M.σ ^ k) d = M.σ⁻¹ (M.α d₀) :=
        M.σ_trans d (M.σ⁻¹ (M.α d₀)) (hd.trans (dm_src_σ_inv M (M.α d₀)).symm)
      let k := Nat.find hex
      have hk_eq : (M.σ ^ k) d = M.σ⁻¹ (M.α d₀) := Nat.find_spec hex
      have hpow : ∀ i ≤ k, (conσm M d₀ ^ i) d = (M.σ ^ i) d := by
        intro i hi
        induction i with
        | zero => rfl
        | succ i ih =>
          rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
          change Equiv.swap d₀ (M.α d₀) (M.σ ((M.σ ^ i) d)) = M.σ ((M.σ ^ i) d)
          have hne2 : M.σ ((M.σ ^ i) d) ≠ M.α d₀ := by
            intro h
            have hi_eq : (M.σ ^ i) d = M.σ⁻¹ (M.α d₀) := by rw [← h, perm_inv_apply]
            exact Nat.find_min hex (by omega) hi_eq
          have hne1 : M.σ ((M.σ ^ i) d) ≠ d₀ := by
            intro h
            apply hne
            calc M.src d₀ = M.src (M.σ ((M.σ ^ i) d)) := (congrArg M.src h).symm
              _ = M.src ((M.σ ^ i) d) := M.src_σ _
              _ = M.src d := dm_src_σ_pow M i d
              _ = M.src (M.α d₀) := hd
          exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      refine ⟨k + 1, ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, hpow k (le_refl _), hk_eq]
      change Equiv.swap d₀ (M.α d₀) (M.σ (M.σ⁻¹ (M.α d₀))) = d₀
      rw [perm_apply_inv, Equiv.swap_apply_right]
    have hlink : SameOrbit (conσm M d₀) d₀ (M.α d₀) := hreach_u d₀ rfl
    rcases (contractMergeV_eq_iff M d₀ hne _ _).mp hm with hsame | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hu : M.src d₁ = M.src d₀
      · exact sameOrbit_trans _ (hreach_u d₁ hu) (sameOrbit_symm _ (hreach_u d₂ (hsame ▸ hu)))
      · by_cases hv : M.src d₁ = M.src (M.α d₀)
        · exact sameOrbit_trans _ (hreach_v d₁ hv) (sameOrbit_symm _ (hreach_v d₂ (hsame ▸ hv)))
        · rcases M.σ_trans d₁ d₂ hsame with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [← hk]
          clear hk hsame hm
          induction k with
          | zero => rfl
          | succ k ih =>
            rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            change Equiv.swap d₀ (M.α d₀) (M.σ ((M.σ ^ k) d₁)) = M.σ ((M.σ ^ k) d₁)
            have hsrc_k : M.src (M.σ ((M.σ ^ k) d₁)) = M.src d₁ := by
              rw [M.src_σ, dm_src_σ_pow]
            have hne1 : M.σ ((M.σ ^ k) d₁) ≠ d₀ := fun h => hu (hsrc_k.symm.trans (congrArg M.src h))
            have hne2 : M.σ ((M.σ ^ k) d₁) ≠ M.α d₀ := fun h => hv (hsrc_k.symm.trans (congrArg M.src h))
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · exact sameOrbit_trans _ (hreach_u d₁ h1)
        (sameOrbit_trans _ (sameOrbit_symm _ hlink) (sameOrbit_symm _ (hreach_v d₂ h2)))
    · exact sameOrbit_trans _ (hreach_v d₁ h1)
        (sameOrbit_trans _ hlink (sameOrbit_symm _ (hreach_u d₂ h2)))

lemma conσ2_sameOrbit_iff (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀))
    (d₁ d₂ : {d : M.D // d ≠ d₀ ∧ d ≠ M.α d₀}) :
    SameOrbit (restrictPerm (conσ2 M d₀) (fun d => d ≠ d₀ ∧ d ≠ M.α d₀)
      (conσ2_preserves_sub M d₀)) d₁ d₂ ↔
      contractMergeV M d₀ hne (M.src d₁.1) = contractMergeV M d₀ hne (M.src d₂.1) := by
  rw [sameOrbit_restrictPerm_iff]
  have h1 : SameOrbit (conσ2 M d₀) d₁.1 d₂.1 ↔
      SameOrbit (bypass (M.α d₀) (conσ1 M d₀)) ⟨d₁.1, d₁.2.2⟩ ⟨d₂.1, d₂.2.2⟩ := by
    symm
    exact sameOrbit_restrictPerm_iff (conσ2 M d₀) (fun d => d ≠ M.α d₀) _ _ _
  rw [h1, sameOrbit_bypass_iff]
  have h2 : SameOrbit (conσ1 M d₀) d₁.1 d₂.1 ↔
      SameOrbit (bypass d₀ (conσm M d₀)) ⟨d₁.1, d₁.2.1⟩ ⟨d₂.1, d₂.2.1⟩ := by
    symm
    exact sameOrbit_restrictPerm_iff (conσ1 M d₀) (fun d => d ≠ d₀) _ _ _
  rw [h2, sameOrbit_bypass_iff]
  exact conσm_sameOrbit_iff M d₀ hne d₁.1 d₂.1

/-- Contract a non-loop edge `{d₀, M.α d₀}`, merging `M.src (M.α d₀)` into `M.src d₀`. -/
def contractEdge (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀)) : DartMap where
  V := {w : M.V // w ≠ M.src (M.α d₀)}
  finV := inferInstance
  decV := inferInstance
  D := {d : M.D // d ≠ d₀ ∧ d ≠ M.α d₀}
  finD := inferInstance
  decD := inferInstance
  src d := contractMergeV M d₀ hne (M.src d.1)
  α := restrictPerm M.α (fun d => d ≠ d₀ ∧ d ≠ M.α d₀) (by
    intro d
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun heq => h2 (by rw [heq]), fun heq => h1 (by rw [heq, M.α_invol])⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun heq => h2 (by rw [← M.α_invol d, heq]), fun heq => h1 (M.α.injective heq)⟩)
  σ := restrictPerm (conσ2 M d₀) (fun d => d ≠ d₀ ∧ d ≠ M.α d₀) (conσ2_preserves_sub M d₀)
  α_invol d := Subtype.ext (M.α_invol d.1)
  α_ne_self d h := M.α_ne_self d.1 (congrArg Subtype.val h)
  src_σ d := conσ2_mergeV M d₀ hne d.1
  σ_trans d₁ d₂ h := (conσ2_sameOrbit_iff M d₀ hne d₁ d₂).mpr h

lemma contractEdge_adj_iff (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀))
    (u v : {w : M.V // w ≠ M.src (M.α d₀)}) :
    (contractEdge M d₀ hne).Adj u v ↔
      ∃ d : M.D, d ≠ d₀ ∧ d ≠ M.α d₀ ∧
        contractMergeV M d₀ hne (M.src d) = u ∧
        contractMergeV M d₀ hne (M.src (M.α d)) = v := by
  constructor
  · rintro ⟨d, h1, h2⟩
    exact ⟨d.1, d.2.1, d.2.2, h1, h2⟩
  · rintro ⟨d, h1, h2, h3, h4⟩
    exact ⟨⟨d, h1, h2⟩, h3, h4⟩

/-- Auxiliary face permutation for `contractEdge`: double detach of `d₀` and `M.α d₀` from `M.φ`. -/
def conφ1 (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  detach d₀ M.φ

def conφ2 (M : DartMap) (d₀ : M.D) : Equiv.Perm M.D :=
  detach (M.α d₀) (conφ1 M d₀)

lemma conφ1_self (M : DartMap) (d₀ : M.D) : conφ1 M d₀ d₀ = d₀ :=
  detach_self d₀ M.φ

lemma conφ2_self_α (M : DartMap) (d₀ : M.D) : conφ2 M d₀ (M.α d₀) = M.α d₀ :=
  detach_self (M.α d₀) (conφ1 M d₀)

lemma conφ2_self (M : DartMap) (d₀ : M.D) : conφ2 M d₀ d₀ = d₀ := by
  have hne : d₀ ≠ M.α d₀ := (M.α_ne_self d₀).symm
  rw [conφ2, detach_of_ne (M.α d₀) (conφ1 M d₀) hne, conφ1_self]
  simp [hne]

lemma conφ2_preserves_sub (M : DartMap) (d₀ d : M.D) :
    (conφ2 M d₀ d ≠ d₀ ∧ conφ2 M d₀ d ≠ M.α d₀) ↔ (d ≠ d₀ ∧ d ≠ M.α d₀) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => h1 (by rw [heq, conφ2_self]),
            fun heq => h2 (by rw [heq, conφ2_self_α])⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => h1 ((conφ2 M d₀).injective (heq.trans (conφ2_self M d₀).symm)),
            fun heq => h2 ((conφ2 M d₀).injective (heq.trans (conφ2_self_α M d₀).symm))⟩

/-- Key identity: `(contractEdge M d₀ hne).φ` equals `conφ2 M d₀` restricted to `D'`. -/
lemma contractEdge_φ_eq (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀)) :
    (contractEdge M d₀ hne).φ =
      restrictPerm (conφ2 M d₀) (fun d => d ≠ d₀ ∧ d ≠ M.α d₀) (conφ2_preserves_sub M d₀) := by
  have hα_ne : M.α d₀ ≠ d₀ := M.α_ne_self d₀
  have hσ2_inv_val : ∀ d : {d : M.D // d ≠ d₀ ∧ d ≠ M.α d₀},
      M.α ((conσ2 M d₀)⁻¹ d.1) = conφ2 M d₀ d.1 := by
    intro d
    have hinv_conσm : ∀ x : M.D, (conσm M d₀)⁻¹ x = M.σ⁻¹ (Equiv.swap d₀ (M.α d₀) x) := by
      intro x
      change (Equiv.swap d₀ (M.α d₀) * M.σ)⁻¹ x = _
      rw [mul_inv_rev, Equiv.swap_inv]
      rfl
    have hinv1 : ∀ x : M.D, x ≠ d₀ →
        (conσ1 M d₀)⁻¹ x =
          if (conσm M d₀)⁻¹ x = d₀ then (conσm M d₀)⁻¹ d₀ else (conσm M d₀)⁻¹ x := by
      intro x hx
      have h1 : (bypass d₀ (conσm M d₀))⁻¹ ⟨x, hx⟩ = bypass d₀ (conσm M d₀)⁻¹ ⟨x, hx⟩ := by
        rw [bypass_inv]
      have h2 := congrArg Subtype.val h1
      rw [bypass_apply_val] at h2
      have h3 : ((bypass d₀ (conσm M d₀))⁻¹ ⟨x, hx⟩).1 = (conσ1 M d₀)⁻¹ x := by
        apply (conσ1 M d₀).injective
        rw [perm_apply_inv]
        exact congrArg Subtype.val (perm_apply_inv (bypass d₀ (conσm M d₀)) ⟨x, hx⟩)
      exact h3.symm.trans h2
    have hinv2 : ∀ x : M.D, x ≠ M.α d₀ →
        (conσ2 M d₀)⁻¹ x =
          if (conσ1 M d₀)⁻¹ x = M.α d₀ then (conσ1 M d₀)⁻¹ (M.α d₀) else (conσ1 M d₀)⁻¹ x := by
      intro x hx
      have h1 : (bypass (M.α d₀) (conσ1 M d₀))⁻¹ ⟨x, hx⟩ =
          bypass (M.α d₀) (conσ1 M d₀)⁻¹ ⟨x, hx⟩ := by
        rw [bypass_inv]
      have h2 := congrArg Subtype.val h1
      rw [bypass_apply_val] at h2
      have h3 : ((bypass (M.α d₀) (conσ1 M d₀))⁻¹ ⟨x, hx⟩).1 = (conσ2 M d₀)⁻¹ x := by
        apply (conσ2 M d₀).injective
        rw [perm_apply_inv]
        exact congrArg Subtype.val (perm_apply_inv (bypass (M.α d₀) (conσ1 M d₀)) ⟨x, hx⟩)
      exact h3.symm.trans h2
    have h_cm_d : (conσm M d₀)⁻¹ d.1 = M.σ⁻¹ d.1 := by
      rw [hinv_conσm, Equiv.swap_apply_of_ne_of_ne d.2.1 d.2.2]
    have h_cm_d0 : (conσm M d₀)⁻¹ d₀ = M.σ⁻¹ (M.α d₀) := by
      rw [hinv_conσm, Equiv.swap_apply_left]
    have h_cm_α : (conσm M d₀)⁻¹ (M.α d₀) = M.σ⁻¹ d₀ := by
      rw [hinv_conσm, Equiv.swap_apply_right]
    have h1_α : (conσ1 M d₀)⁻¹ (M.α d₀) =
        if M.σ⁻¹ d₀ = d₀ then M.σ⁻¹ (M.α d₀) else M.σ⁻¹ d₀ := by
      rw [hinv1 (M.α d₀) hα_ne, h_cm_α, h_cm_d0]
    have h1_d : (conσ1 M d₀)⁻¹ d.1 =
        if M.σ⁻¹ d.1 = d₀ then M.σ⁻¹ (M.α d₀) else M.σ⁻¹ d.1 := by
      rw [hinv1 d.1 d.2.1, h_cm_d, h_cm_d0]
    have h2_d : (conσ2 M d₀)⁻¹ d.1 =
        if (conσ1 M d₀)⁻¹ d.1 = M.α d₀ then (conσ1 M d₀)⁻¹ (M.α d₀) else (conσ1 M d₀)⁻¹ d.1 :=
      hinv2 d.1 d.2.2
    have hφ1_d : conφ1 M d₀ d.1 = if M.φ d.1 = d₀ then M.φ d₀ else M.φ d.1 :=
      detach_of_ne d₀ M.φ d.2.1
    have hφ1_α : conφ1 M d₀ (M.α d₀) =
        if M.φ (M.α d₀) = d₀ then M.φ d₀ else M.φ (M.α d₀) :=
      detach_of_ne d₀ M.φ hα_ne
    have hφ2_d : conφ2 M d₀ d.1 =
        if conφ1 M d₀ d.1 = M.α d₀ then conφ1 M d₀ (M.α d₀) else conφ1 M d₀ d.1 :=
      detach_of_ne (M.α d₀) (conφ1 M d₀) d.2.2
    rw [h2_d, h1_d, h1_α, hφ2_d, hφ1_d, hφ1_α]
    by_cases hs1 : M.σ⁻¹ d.1 = d₀
    · have hφd : M.φ d.1 = M.α d₀ := by rw [dm_φ_apply, hs1]
      simp only [hs1, hφd, hα_ne, ↓reduceIte]
      by_cases hsα : M.σ⁻¹ (M.α d₀) = M.α d₀
      · have hφα0 : M.φ (M.α d₀) = d₀ := by rw [dm_φ_apply, hsα, M.α_invol]
        simp only [hsα, hφα0, ↓reduceIte]
        by_cases hs0 : M.σ⁻¹ d₀ = d₀
        · exact (d.2.1 (M.σ⁻¹.injective (hs1.trans hs0.symm))).elim
        · simp only [hs0, ↓reduceIte]; rfl
      · have hφα_ne0 : M.φ (M.α d₀) ≠ d₀ := by
          intro h
          apply hsα
          rw [dm_φ_apply] at h
          apply M.α.injective
          rw [M.α_invol]
          exact h
        simp only [hsα, hφα_ne0, ↓reduceIte]; rfl
    · by_cases hs2 : M.σ⁻¹ d.1 = M.α d₀
      · have hφd : M.φ d.1 = d₀ := by rw [dm_φ_apply, hs2, M.α_invol]
        simp only [hs2, hφd, hα_ne, ↓reduceIte]
        by_cases hs0 : M.σ⁻¹ d₀ = d₀
        · have hφ0 : M.φ d₀ = M.α d₀ := by rw [dm_φ_apply, hs0]
          simp only [hs0, hφ0, ↓reduceIte]
          by_cases hsα : M.σ⁻¹ (M.α d₀) = M.α d₀
          · exact (d.2.2 (M.σ⁻¹.injective (hs2.trans hsα.symm))).elim
          · have hφα_ne0 : M.φ (M.α d₀) ≠ d₀ := by
              intro h
              apply hsα
              rw [dm_φ_apply] at h
              apply M.α.injective
              rw [M.α_invol]
              exact h
            simp only [hφα_ne0, ↓reduceIte]; rfl
        · have hφ0_ne : M.φ d₀ ≠ M.α d₀ := fun h => hs0 (M.α.injective h)
          simp only [hs0, hφ0_ne, ↓reduceIte]; rfl
      · have hφd_ne0 : M.φ d.1 ≠ d₀ := by
          intro h
          apply hs2
          rw [dm_φ_apply] at h
          apply M.α.injective
          rw [M.α_invol]
          exact h
        have hφd_neα : M.φ d.1 ≠ M.α d₀ := fun h => hs1 (M.α.injective h)
        simp only [hs1, hs2, hφd_ne0, hφd_neα, ↓reduceIte]; rfl
  apply Equiv.ext
  intro d
  apply Subtype.ext
  exact hσ2_inv_val d

/-- Edge contraction preserves `eulerDefect` identically. -/
lemma contractEdge_eulerDefect (M : DartMap) (d₀ : M.D) (hne : M.src d₀ ≠ M.src (M.α d₀)) :
    eulerDefect (contractEdge M d₀ hne) = eulerDefect M := by
  classical
  have hV : Fintype.card (contractEdge M d₀ hne).V + 1 = Fintype.card M.V := by
    have h1 : Fintype.card (contractEdge M d₀ hne).V =
        (Finset.univ.filter (fun w : M.V => w ≠ M.src (M.α d₀))).card :=
      Fintype.card_subtype _
    have h2 : Finset.univ.filter (fun w : M.V => w ≠ M.src (M.α d₀)) =
        Finset.univ.erase (M.src (M.α d₀)) := by
      ext w; simp [Finset.mem_erase]
    rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card M.V := Fintype.card_pos_iff.mpr ⟨M.src (M.α d₀)⟩
    omega
  have hE : (contractEdge M d₀ hne).numEdges + 1 = M.numEdges := by
    have hD : Fintype.card (contractEdge M d₀ hne).D + 2 = Fintype.card M.D := deleteEdge_card_D M d₀
    have h1 := dm_two_mul_numEdges (contractEdge M d₀ hne)
    have h2 := dm_two_mul_numEdges M
    omega
  have hne_σ_d0 : M.σ⁻¹ d₀ ≠ M.α d₀ := fun h => hne (by rw [← dm_src_σ_inv M d₀, h])
  have hφ_d0_ne : M.φ d₀ ≠ d₀ := by
    intro h
    apply hne_σ_d0
    rw [dm_φ_apply] at h
    apply M.α.injective
    rw [M.α_invol]
    exact h
  have hDF_split : (contractEdge M d₀ hne).numDartFaces + 2 = numOrbits (conφ2 M d₀) := by
    let P : M.D → Prop := fun d => d ≠ d₀ ∧ d ≠ M.α d₀
    have hP := conφ2_preserves_sub M d₀
    have hsplit := numOrbits_split (conφ2 M d₀) P hP
    rw [← contractEdge_φ_eq M d₀ hne] at hsplit
    have htwo : numOrbits (restrictPerm (conφ2 M d₀) (fun d => ¬ P d)
        (fun d => not_congr (hP d))) = 2 := by
      let q2 := restrictPerm (conφ2 M d₀) (fun d => ¬ P d) (fun d => not_congr (hP d))
      have hd0_mem : ¬ P d₀ := fun h => h.1 rfl
      have hα_mem : ¬ P (M.α d₀) := fun h => h.2 rfl
      have hq2_fix : ∀ x : {d : M.D // ¬ P d}, q2 x = x := by
        intro x
        apply Subtype.ext
        by_cases h1 : x.1 = d₀
        · change conφ2 M d₀ x.1 = x.1; rw [h1, conφ2_self]
        · have h2 : x.1 = M.α d₀ := by by_contra h2; exact x.2 ⟨h1, h2⟩
          change conφ2 M d₀ x.1 = x.1; rw [h2, conφ2_self_α]
      have hq2_orb : ∀ x y : {d : M.D // ¬ P d}, SameOrbit q2 x y ↔ x = y := by
        intro x y
        constructor
        · rintro ⟨k, hk⟩
          have hpow : ∀ n : ℕ, (q2 ^ n) x = x := by
            intro n; induction n with
            | zero => rfl
            | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hq2_fix]
          rw [hpow k] at hk
          exact hk
        · rintro rfl; exact sameOrbit_refl _ _
      let eqv : Quot (SameOrbit q2) ≃ Bool :=
        { toFun := Quot.lift (fun x => decide (x.1 = d₀)) (fun x y h => by
            rw [(hq2_orb x y).mp h])
          invFun := fun b => if b then Quot.mk _ ⟨d₀, hd0_mem⟩ else Quot.mk _ ⟨M.α d₀, hα_mem⟩
          left_inv := fun c => Quot.inductionOn c (fun x => by
            by_cases h1 : x.1 = d₀
            · simp only [h1, decide_true, ↓reduceIte]
              congr 1; exact Subtype.ext h1.symm
            · have h2 : x.1 = M.α d₀ := by by_contra h2; exact x.2 ⟨h1, h2⟩
              simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
              congr 1; exact Subtype.ext h2.symm)
          right_inv := fun b => by
            cases b
            · simp [M.α_ne_self d₀]
            · simp }
      rw [numOrbits, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hsplit, htwo]
    rfl
  have hconφ1_orbs : numOrbits (conφ1 M d₀) = M.numDartFaces + 1 := by
    have h1 := numOrbits_bypass_add_one d₀ M.φ
    have h2 := numOrbits_bypass_of_ne d₀ M.φ hφ_d0_ne
    change numOrbits (detach d₀ M.φ) = numOrbits M.φ + 1
    omega
  have hconφ1_fix_iff : conφ1 M d₀ (M.α d₀) = M.α d₀ ↔ M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀ := by
    rw [conφ1, detach_of_ne d₀ M.φ (M.α_ne_self d₀)]
    constructor
    · intro h
      by_cases hφα : M.φ (M.α d₀) = d₀
      · simp only [hφα, ↓reduceIte] at h
        have hs0 : M.σ⁻¹ d₀ = d₀ := M.α.injective h
        have hsα : M.σ⁻¹ (M.α d₀) = M.α d₀ := by
          apply M.α.injective; rw [M.α_invol]; exact hφα
        exact ⟨by calc M.σ d₀ = M.σ (M.σ⁻¹ d₀) := by rw [hs0]
                   _ = d₀ := perm_apply_inv _ _,
               by calc M.σ (M.α d₀) = M.σ (M.σ⁻¹ (M.α d₀)) := by rw [hsα]
                   _ = M.α d₀ := perm_apply_inv _ _⟩
      · simp only [hφα, ↓reduceIte] at h
        have hsα : M.σ⁻¹ (M.α d₀) = d₀ := M.α.injective h
        exact (hne (by rw [← dm_src_σ_inv M (M.α d₀), hsα])).elim
    · rintro ⟨h1, h2⟩
      have hs0 : M.σ⁻¹ d₀ = d₀ := by apply M.σ.injective; rw [perm_apply_inv, h1]
      have hsα : M.σ⁻¹ (M.α d₀) = M.α d₀ := by apply M.σ.injective; rw [perm_apply_inv, h2]
      have hφα : M.φ (M.α d₀) = d₀ := by rw [dm_φ_apply, hsα, M.α_invol]
      have hφ0 : M.φ d₀ = M.α d₀ := by rw [dm_φ_apply, hs0]
      simp [hφα, hφ0]
  have hconφ2_orbs :
      (contractEdge M d₀ hne).numDartFaces +
        (if M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀ then 1 else 0) =
        M.numDartFaces := by
    by_cases hboth : M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀
    · simp only [hboth.1, hboth.2, and_self, ↓reduceIte]
      have hfix1 : conφ1 M d₀ (M.α d₀) = M.α d₀ := hconφ1_fix_iff.mpr hboth
      have hdet : conφ2 M d₀ = conφ1 M d₀ := by
        have hinv : (conφ1 M d₀)⁻¹ (M.α d₀) = M.α d₀ := by
          apply (conφ1 M d₀).injective; rw [perm_apply_inv, hfix1]
        apply Equiv.ext; intro d; simp [conφ2, detach, hinv]
      rw [hdet] at hDF_split
      omega
    · simp only [hboth, ↓reduceIte, add_zero]
      have hne1 : conφ1 M d₀ (M.α d₀) ≠ M.α d₀ := fun h => hboth (hconφ1_fix_iff.mp h)
      have h1 := numOrbits_bypass_add_one (M.α d₀) (conφ1 M d₀)
      have h2 := numOrbits_bypass_of_ne (M.α d₀) (conφ1 M d₀) hne1
      change numOrbits (bypass (M.α d₀) (conφ1 M d₀)) + 1 = numOrbits (conφ2 M d₀) at h1
      omega
  have hIso :
      (contractEdge M d₀ hne).numIsolated =
        M.numIsolated + (if M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀ then 1 else 0) := by
    let S_old := Finset.univ.filter (fun w : M.V => ∀ d : M.D, M.src d ≠ w)
    let S_new := Finset.univ.filter (fun w : (contractEdge M d₀ hne).V =>
      ∀ d : (contractEdge M d₀ hne).D, (contractEdge M d₀ hne).src d ≠ w)
    let u0 : (contractEdge M d₀ hne).V := ⟨M.src d₀, hne⟩
    have hu_not_old : M.src d₀ ∉ S_old := by simp [S_old]
    have hv_not_old : M.src (M.α d₀) ∉ S_old := by simp [S_old]
    have hmem_other : ∀ w : (contractEdge M d₀ hne).V, w.1 ≠ M.src d₀ →
        (w ∈ S_new ↔ w.1 ∈ S_old) := by
      intro w hwu
      simp only [S_new, S_old, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h d hd
        have hd0 : d ≠ d₀ := fun heq => hwu (hd.symm.trans (congrArg M.src heq))
        have hdα : d ≠ M.α d₀ := fun heq => w.2 (hd.symm.trans (congrArg M.src heq))
        apply h ⟨d, hd0, hdα⟩
        change contractMergeV M d₀ hne (M.src d) = w
        rw [hd, contractMergeV_of_ne M d₀ hne w.2]
        rfl
      · intro h d hd
        change contractMergeV M d₀ hne (M.src d.1) = w at hd
        have hsrc_ne_v : M.src d.1 ≠ M.src (M.α d₀) := by
          intro hv_eq
          rw [hv_eq, contractMergeV_src_α] at hd
          exact hwu (congrArg Subtype.val hd.symm)
        rw [contractMergeV_of_ne M d₀ hne hsrc_ne_v] at hd
        exact h d.1 (congrArg Subtype.val hd)
    have hu_in_new_iff : u0 ∈ S_new ↔ M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀ := by
      have hfix_iff : ∀ x : M.D, M.σ x = x ↔ ∀ d : M.D, M.src d = M.src x → d = x := by
        intro x
        constructor
        · intro hfix d hd
          rcases M.σ_trans x d hd.symm with ⟨k, hk⟩
          have hpow : ∀ n : ℕ, (M.σ ^ n) x = x := by
            intro n; induction n with
            | zero => rfl
            | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
          rw [← hk, hpow k]
        · intro hall; exact hall (M.σ x) (M.src_σ x)
      rw [hfix_iff d₀, hfix_iff (M.α d₀)]
      constructor
      · intro hmem
        have h := (Finset.mem_filter.mp hmem).2
        refine ⟨fun d hd => ?_, fun d hd => ?_⟩
        · by_contra hnd0
          have hndα : d ≠ M.α d₀ := fun heq => hne (hd.symm.trans (congrArg M.src heq))
          apply h ⟨d, hnd0, hndα⟩
          change contractMergeV M d₀ hne (M.src d) = u0
          rw [hd, contractMergeV_src_d0]
        · by_contra hndα
          have hnd0 : d ≠ d₀ := fun heq => hne ((congrArg M.src heq).symm.trans hd)
          apply h ⟨d, hnd0, hndα⟩
          change contractMergeV M d₀ hne (M.src d) = u0
          rw [hd, contractMergeV_src_α]
      · rintro ⟨hu_all, hv_all⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro d hd
        change contractMergeV M d₀ hne (M.src d.1) = u0 at hd
        by_cases hv_eq : M.src d.1 = M.src (M.α d₀)
        · exact d.2.2 (hv_all d.1 hv_eq)
        · rw [contractMergeV_of_ne M d₀ hne hv_eq] at hd
          exact d.2.1 (hu_all d.1 (congrArg Subtype.val hd))
    have hbij_erase : (S_new.erase u0).card = S_old.card := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [Finset.mem_erase] at hw
        have hwu : w.1 ≠ M.src d₀ := fun h => hw.1 (Subtype.ext h)
        exact (hmem_other w hwu).mp hw.2
      · intro a _ b _ h; exact Subtype.ext h
      · intro w hw
        have hne_v : w ≠ M.src (M.α d₀) := fun h => hv_not_old (h ▸ hw)
        have hne_u : w ≠ M.src d₀ := fun h => hu_not_old (h ▸ hw)
        let w' : (contractEdge M d₀ hne).V := ⟨w, hne_v⟩
        refine ⟨w', ?_, rfl⟩
        rw [Finset.mem_erase]
        exact ⟨fun h => hne_u (congrArg Subtype.val h), (hmem_other w' hne_u).mpr hw⟩
    change S_new.card = S_old.card + _
    by_cases hboth : M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀
    · simp only [hboth.1, hboth.2, and_self, ↓reduceIte]
      have hmem : u0 ∈ S_new := hu_in_new_iff.mpr hboth
      rw [← hbij_erase, Finset.card_erase_of_mem hmem]
      have hpos : 0 < S_new.card := Finset.card_pos.mpr ⟨u0, hmem⟩
      omega
    · simp only [hboth, ↓reduceIte, add_zero]
      have hnmem : u0 ∉ S_new := fun h => hboth (hu_in_new_iff.mp h)
      rw [← hbij_erase, Finset.erase_eq_of_notMem hnmem]
  have hSC_lift : ∀ a b : (contractEdge M d₀ hne).V,
      (contractEdge M d₀ hne).SameComp a b → M.SameComp a.1 b.1 := by
    intro a b h
    have hstep_lift : ∀ p q : (contractEdge M d₀ hne).V,
        (contractEdge M d₀ hne).Adj p q → M.SameComp p.1 q.1 := by
      intro p q hpq
      rcases (contractEdge_adj_iff M d₀ hne p q).mp hpq with ⟨d, _, _, h1, h2⟩
      have hsrc1 : M.SameComp (M.src d) p.1 := by
        by_cases hv : M.src d = M.src (M.α d₀)
        · rw [hv, contractMergeV_src_α] at h1
          rw [hv, ← congrArg Subtype.val h1]
          exact dm_sameComp_symm M (dm_sameComp_src_α M d₀)
        · rw [contractMergeV_of_ne M d₀ hne hv] at h1
          rw [← congrArg Subtype.val h1]
          exact dm_sameComp_refl M _
      have hsrc2 : M.SameComp (M.src (M.α d)) q.1 := by
        by_cases hv : M.src (M.α d) = M.src (M.α d₀)
        · rw [hv, contractMergeV_src_α] at h2
          rw [hv, ← congrArg Subtype.val h2]
          exact dm_sameComp_symm M (dm_sameComp_src_α M d₀)
        · rw [contractMergeV_of_ne M d₀ hne hv] at h2
          rw [← congrArg Subtype.val h2]
          exact dm_sameComp_refl M _
      exact dm_sameComp_trans M (dm_sameComp_symm M hsrc1)
        (dm_sameComp_trans M (dm_sameComp_src_α M d) hsrc2)
    induction h with
    | refl => exact dm_sameComp_refl M _
    | tail _ hstep ih => exact dm_sameComp_trans M ih (hstep_lift _ _ hstep)
  have hSC_iff : ∀ x y : M.V,
      (contractEdge M d₀ hne).SameComp (contractMergeV M d₀ hne x) (contractMergeV M d₀ hne y) ↔
        M.SameComp x y := by
    intro x y
    constructor
    · intro h
      have hsc_val := hSC_lift _ _ h
      have hmerge_sc : ∀ w : M.V, M.SameComp w (contractMergeV M d₀ hne w).1 := by
        intro w
        by_cases hv : w = M.src (M.α d₀)
        · rw [hv, contractMergeV_src_α]
          exact dm_sameComp_symm M (dm_sameComp_src_α M d₀)
        · rw [contractMergeV_of_ne M d₀ hne hv]
          exact dm_sameComp_refl M w
      exact dm_sameComp_trans M (hmerge_sc x)
        (dm_sameComp_trans M hsc_val (dm_sameComp_symm M (hmerge_sc y)))
    · intro h
      induction h with
      | refl => exact dm_sameComp_refl (contractEdge M d₀ hne) _
      | tail _ hstep ih =>
        rcases hstep with ⟨d, rfl, rfl⟩
        by_cases h1 : d = d₀
        · rw [h1] at ih ⊢
          rw [contractMergeV_src_d0] at ih
          rw [contractMergeV_src_α]
          exact ih
        · by_cases h2 : d = M.α d₀
          · rw [h2] at ih ⊢
            rw [M.α_invol, contractMergeV_src_d0]
            rw [contractMergeV_src_α] at ih
            exact ih
          · exact dm_sameComp_trans (contractEdge M d₀ hne) ih
              (Relation.ReflTransGen.single ((contractEdge_adj_iff M d₀ hne _ _).mpr
                ⟨d, h1, h2, rfl, rfl⟩))
  have hComp : (contractEdge M d₀ hne).numComponents = M.numComponents := by
    let eqv : Quot (contractEdge M d₀ hne).SameComp ≃ Quot M.SameComp :=
      { toFun := Quot.lift (fun w => Quot.mk M.SameComp w.1) (fun a b h =>
          Quot.sound (hSC_lift a b h))
        invFun := Quot.lift (fun x => Quot.mk (contractEdge M d₀ hne).SameComp
            (contractMergeV M d₀ hne x))
          (fun x y h => Quot.sound ((hSC_iff x y).mpr h))
        left_inv := fun c => Quot.inductionOn c (fun w => by
          have hw : contractMergeV M d₀ hne w.1 = w := contractMergeV_of_ne M d₀ hne w.2
          change Quot.mk (contractEdge M d₀ hne).SameComp (contractMergeV M d₀ hne w.1) = _
          rw [hw])
        right_inv := fun c => Quot.inductionOn c (fun x => by
          apply Quot.sound
          by_cases hv : x = M.src (M.α d₀)
          · rw [hv, contractMergeV_src_α]
            exact dm_sameComp_src_α M d₀
          · rw [contractMergeV_of_ne M d₀ hne hv]
            exact dm_sameComp_refl M x) }
    exact Nat.card_congr eqv
  simp only [eulerDefect, DartMap.numFaces]
  omega

lemma contractEdge_isPlanar (M : DartMap) (hP : M.IsPlanar) (d₀ : M.D)
    (hne : M.src d₀ ≠ M.src (M.α d₀)) :
    (contractEdge M d₀ hne).IsPlanar := by
  rw [isPlanar_iff_eulerDefect] at hP ⊢
  rw [contractEdge_eulerDefect M d₀ hne]
  exact hP

end ContractEdge

section InsertChordAndTriangulate

/-- Vertex rotation permutation after inserting chord `{Sum.inr false, Sum.inr true}` before `d₁, d₂`. -/
def insertChordσ (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂) : Equiv.Perm (M.D ⊕ Bool) where
  toFun x := match x with
    | Sum.inl d =>
      if d = M.σ⁻¹ d₁ then Sum.inr false
      else if d = M.σ⁻¹ d₂ then Sum.inr true
      else Sum.inl (M.σ d)
    | Sum.inr false => Sum.inl d₁
    | Sum.inr true => Sum.inl d₂
  invFun x := match x with
    | Sum.inl d =>
      if d = d₁ then Sum.inr false
      else if d = d₂ then Sum.inr true
      else Sum.inl (M.σ⁻¹ d)
    | Sum.inr false => Sum.inl (M.σ⁻¹ d₁)
    | Sum.inr true => Sum.inl (M.σ⁻¹ d₂)
  left_inv x := by
    cases x with
    | inl d =>
      dsimp only
      by_cases h1 : d = M.σ⁻¹ d₁
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : d = M.σ⁻¹ d₂
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          have hs1 : M.σ d ≠ d₁ := fun h => h1 (by rw [← h, perm_inv_apply])
          have hs2 : M.σ d ≠ d₂ := fun h => h2 (by rw [← h, perm_inv_apply])
          simp only [hs1, hs2, ↓reduceIte, perm_inv_apply]
    | inr b =>
      cases b
      · simp
      · simp [hne.symm]
  right_inv x := by
    cases x with
    | inl d =>
      dsimp only
      by_cases h1 : d = d₁
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : d = d₂
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          have hs1 : M.σ⁻¹ d ≠ M.σ⁻¹ d₁ := fun h => h1 (M.σ⁻¹.injective h)
          have hs2 : M.σ⁻¹ d ≠ M.σ⁻¹ d₂ := fun h => h2 (M.σ⁻¹.injective h)
          simp only [hs1, hs2, ↓reduceIte, perm_apply_inv]
    | inr b =>
      cases b
      · simp
      · dsimp only
        have hne' : M.σ⁻¹ d₂ ≠ M.σ⁻¹ d₁ := fun h => hne.symm (M.σ⁻¹.injective h)
        simp only [hne', ↓reduceIte]

/-- Insert a new chord `{Sum.inr false, Sum.inr true}` inside the common face of `d₁ ≠ d₂`,
    placing `Sum.inr false` just before `d₁` and `Sum.inr true` just before `d₂` in `σ`-order. -/
def insertChord (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂) : DartMap where
  V := M.V
  finV := M.finV
  decV := M.decV
  D := M.D ⊕ Bool
  finD := inferInstance
  decD := inferInstance
  src x := match x with
    | Sum.inl d => M.src d
    | Sum.inr false => M.src d₁
    | Sum.inr true => M.src d₂
  α :=
    { toFun := fun x => match x with
        | Sum.inl d => Sum.inl (M.α d)
        | Sum.inr b => Sum.inr (!b)
      invFun := fun x => match x with
        | Sum.inl d => Sum.inl (M.α d)
        | Sum.inr b => Sum.inr (!b)
      left_inv := fun x => by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
      right_inv := fun x => by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl }
  σ := insertChordσ M d₁ d₂ hne
  α_invol x := by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
  α_ne_self x := by
    cases x with
    | inl d => intro h; exact M.α_ne_self d (Sum.inl.inj h)
    | inr b => cases b <;> simp
  src_σ x := by
    cases x with
    | inl d =>
      change (match (if d = M.σ⁻¹ d₁ then Sum.inr false
                     else if d = M.σ⁻¹ d₂ then Sum.inr true
                     else Sum.inl (M.σ d)) with
              | Sum.inl y => M.src y
              | Sum.inr false => M.src d₁
              | Sum.inr true => M.src d₂) = M.src d
      by_cases h1 : d = M.σ⁻¹ d₁
      · simp only [h1, ↓reduceIte, dm_src_σ_inv]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : d = M.σ⁻¹ d₂
        · simp only [h2, ↓reduceIte, dm_src_σ_inv]
        · simp only [h2, ↓reduceIte, M.src_σ]
    | inr b => cases b <;> rfl
  σ_trans x₁ x₂ hsrc := by
    have hstep : ∀ d : M.D, SameOrbit (insertChordσ M d₁ d₂ hne) (Sum.inl d) (Sum.inl (M.σ d)) := by
      intro d
      by_cases h1 : d = M.σ⁻¹ d₁
      · refine ⟨2, ?_⟩
        rw [pow_two, Equiv.Perm.mul_apply]
        have hstep1 : insertChordσ M d₁ d₂ hne (Sum.inl d) = Sum.inr false := by
          change (if d = M.σ⁻¹ d₁ then _ else _) = _; simp only [h1, ↓reduceIte]
        rw [hstep1, h1, perm_apply_inv]
        rfl
      · by_cases h2 : d = M.σ⁻¹ d₂
        · refine ⟨2, ?_⟩
          rw [pow_two, Equiv.Perm.mul_apply]
          have hstep1 : insertChordσ M d₁ d₂ hne (Sum.inl d) = Sum.inr true := by
            change (if d = M.σ⁻¹ d₁ then _ else if d = M.σ⁻¹ d₂ then _ else _) = _
            simp only [h1, ↓reduceIte]
            simp only [h2, ↓reduceIte]
          rw [hstep1, h2, perm_apply_inv]
          rfl
        · refine ⟨1, ?_⟩
          change (if d = M.σ⁻¹ d₁ then _ else if d = M.σ⁻¹ d₂ then _ else Sum.inl (M.σ d)) =
            Sum.inl (M.σ d)
          simp only [h1, h2, ↓reduceIte]
    have hlift : ∀ a b : M.D, M.src a = M.src b →
        SameOrbit (insertChordσ M d₁ d₂ hne) (Sum.inl a) (Sum.inl b) := by
      intro a b hab
      rcases M.σ_trans a b hab with ⟨k, hk⟩
      rw [← hk]
      clear hk hab
      induction k with
      | zero => exact sameOrbit_refl _ _
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact sameOrbit_trans _ ih (hstep _)
    have hto_inl : ∀ x : M.D ⊕ Bool, ∃ d : M.D,
        (match x with | Sum.inl y => M.src y | Sum.inr false => M.src d₁ | Sum.inr true => M.src d₂) =
          M.src d ∧ SameOrbit (insertChordσ M d₁ d₂ hne) x (Sum.inl d) := by
      intro x
      cases x with
      | inl d => exact ⟨d, rfl, sameOrbit_refl _ _⟩
      | inr b =>
        cases b
        · exact ⟨d₁, rfl, ⟨1, rfl⟩⟩
        · exact ⟨d₂, rfl, ⟨1, rfl⟩⟩
    obtain ⟨a, ha_src, ha_orb⟩ := hto_inl x₁
    obtain ⟨b, hb_src, hb_orb⟩ := hto_inl x₂
    exact sameOrbit_trans _ ha_orb
      (sameOrbit_trans _ (hlift a b (ha_src.symm.trans (hsrc.trans hb_src)))
        (sameOrbit_symm _ hb_orb))

lemma insertChord_φ_inl_d1 (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂) :
    (insertChord M d₁ d₂ hne).φ (Sum.inl d₁) = Sum.inr true := by
  change (insertChord M d₁ d₂ hne).α ((insertChordσ M d₁ d₂ hne)⁻¹ (Sum.inl d₁)) = Sum.inr true
  have hinv : (insertChordσ M d₁ d₂ hne)⁻¹ (Sum.inl d₁) = Sum.inr false := by
    change (if d₁ = d₁ then Sum.inr false else _) = _; simp
  rw [hinv]
  rfl

lemma insertChord_φ_inl_d2 (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂) :
    (insertChord M d₁ d₂ hne).φ (Sum.inl d₂) = Sum.inr false := by
  change (insertChord M d₁ d₂ hne).α ((insertChordσ M d₁ d₂ hne)⁻¹ (Sum.inl d₂)) = Sum.inr false
  have hinv : (insertChordσ M d₁ d₂ hne)⁻¹ (Sum.inl d₂) = Sum.inr true := by
    change (if d₂ = d₁ then Sum.inr false else if d₂ = d₂ then Sum.inr true else _) = _
    simp [hne.symm]
  rw [hinv]
  rfl

lemma insertChord_φ_inl_other (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂)
    {d : M.D} (h1 : d ≠ d₁) (h2 : d ≠ d₂) :
    (insertChord M d₁ d₂ hne).φ (Sum.inl d) = Sum.inl (M.φ d) := by
  change (insertChord M d₁ d₂ hne).α ((insertChordσ M d₁ d₂ hne)⁻¹ (Sum.inl d)) = Sum.inl (M.φ d)
  have hinv : (insertChordσ M d₁ d₂ hne)⁻¹ (Sum.inl d) = Sum.inl (M.σ⁻¹ d) := by
    change (if d = d₁ then Sum.inr false else if d = d₂ then Sum.inr true else Sum.inl (M.σ⁻¹ d)) = _
    simp only [h1, h2, ↓reduceIte]
  rw [hinv]
  rfl

lemma insertChord_φ_inr_false (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂) :
    (insertChord M d₁ d₂ hne).φ (Sum.inr false) = Sum.inl (M.φ d₁) := rfl

lemma insertChord_φ_inr_true (M : DartMap) (d₁ d₂ : M.D) (hne : d₁ ≠ d₂) :
    (insertChord M d₁ d₂ hne).φ (Sum.inr true) = Sum.inl (M.φ d₂) := rfl

/-- Exact face-split analysis for `insertChord M d₁ d₂ hne` when `M.SameFace d₁ d₂`. -/
lemma insertChord_orbit_analysis (M : DartMap) (d₁ d₂ : M.D)
    (hface : M.SameFace d₁ d₂) (hne : d₁ ≠ d₂) :
    let k1 := Nat.find (exists_pos_pow_eq_of_ne M.φ hface hne)
    let k2 := Nat.find (exists_pos_pow_eq_of_ne M.φ (sameOrbit_symm M.φ hface) hne.symm)
    (insertChord M d₁ d₂ hne).numDartFaces = M.numDartFaces + 1 ∧
    k1 + k2 = orbitLen M.φ d₁ ∧
    (∀ d : M.D, ¬ M.SameFace d₁ d →
      orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) = orbitLen M.φ d) ∧
    (∀ i < k1, orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl ((M.φ ^ (i + 1)) d₁)) = k1 + 1) ∧
    orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inr false) = k1 + 1 ∧
    (∀ j < k2, orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl ((M.φ ^ (j + 1)) d₂)) = k2 + 1) ∧
    orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inr true) = k2 + 1 := by
  classical
  let k1 := Nat.find (exists_pos_pow_eq_of_ne M.φ hface hne)
  have hk1_spec := Nat.find_spec (exists_pos_pow_eq_of_ne M.φ hface hne)
  have hk1_pos : 0 < k1 := hk1_spec.1
  have hk1_eq : (M.φ ^ k1) d₁ = d₂ := hk1_spec.2
  let k2 := Nat.find (exists_pos_pow_eq_of_ne M.φ (sameOrbit_symm M.φ hface) hne.symm)
  have hk2_spec := Nat.find_spec (exists_pos_pow_eq_of_ne M.φ (sameOrbit_symm M.φ hface) hne.symm)
  have hk2_pos : 0 < k2 := hk2_spec.1
  have hk2_eq : (M.φ ^ k2) d₂ = d₁ := hk2_spec.2
  have hk1_lt : k1 < orbitLen M.φ d₁ := by
    by_contra hge
    rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d₁ d₂).mp hface with ⟨m, hm, hmeq⟩
    have hmpos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero, Equiv.Perm.one_apply] at hmeq
      exact hne hmeq
    have hle : k1 ≤ m := Nat.find_min' (exists_pos_pow_eq_of_ne M.φ hface hne) ⟨hmpos, hmeq⟩
    omega
  have hk2_lt : k2 < orbitLen M.φ d₁ := by
    rw [orbitLen_eq_of_sameOrbit M.φ hface]
    by_contra hge
    rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d₂ d₁).mp (sameOrbit_symm M.φ hface) with ⟨m, hm, hmeq⟩
    have hmpos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero, Equiv.Perm.one_apply] at hmeq
      exact hne.symm hmeq
    have hle : k2 ≤ m :=
      Nat.find_min' (exists_pos_pow_eq_of_ne M.φ (sameOrbit_symm M.φ hface) hne.symm) ⟨hmpos, hmeq⟩
    omega
  have hk_sum : k1 + k2 = orbitLen M.φ d₁ := by
    have hpow_sum : (M.φ ^ (k1 + k2)) d₁ = d₁ := by
      rw [add_comm, pow_add, Equiv.Perm.mul_apply, hk1_eq, hk2_eq]
    have hge : orbitLen M.φ d₁ ≤ k1 + k2 :=
      Nat.find_min' (exists_pos_pow_eq_self M.φ d₁) ⟨by omega, hpow_sum⟩
    have hmod : (k1 + k2) % orbitLen M.φ d₁ = 0 := by
      by_contra hnz
      have hpos : 0 < (k1 + k2) % orbitLen M.φ d₁ := Nat.pos_of_ne_zero hnz
      have heq : (M.φ ^ ((k1 + k2) % orbitLen M.φ d₁)) d₁ = d₁ := by
        rw [← pow_mod_orbitLen, hpow_sum]
      exact pow_ne_self_of_lt_orbitLen M.φ d₁ hpos (Nat.mod_lt _ (orbitLen_pos M.φ d₁)) heq
    rcases Nat.dvd_of_mod_eq_zero hmod with ⟨c, hc⟩
    have hc1 : c = 1 := by nlinarith [orbitLen_pos M.φ d₁]
    rw [hc1, mul_one] at hc
    exact hc
  let φ' : Equiv.Perm (M.D ⊕ Bool) := (insertChord M d₁ d₂ hne).φ
  have hpow_false : ∀ i ≤ k1, (φ' ^ i) (Sum.inr false) =
      if i = 0 then Sum.inr false else Sum.inl ((M.φ ^ i) d₁) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      cases i with
      | zero =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact insertChord_φ_inr_false M d₁ d₂ hne
      | succ i' =>
        have hih : (φ' ^ (i' + 1)) (Sum.inr false) = Sum.inl ((M.φ ^ (i' + 1)) d₁) := by
          simpa using ih (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, hih]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hlt1 : i' + 1 < k1 := by omega
        have hne1 : (M.φ ^ (i' + 1)) d₁ ≠ d₁ :=
          pow_ne_self_of_lt_orbitLen M.φ d₁ (by omega) (by omega)
        have hne2 : (M.φ ^ (i' + 1)) d₁ ≠ d₂ := fun h =>
          Nat.find_min (exists_pos_pow_eq_of_ne M.φ hface hne) hlt1 ⟨by omega, h⟩
        rw [show φ' (Sum.inl ((M.φ ^ (i' + 1)) d₁)) = Sum.inl (M.φ ((M.φ ^ (i' + 1)) d₁)) from
              insertChord_φ_inl_other M d₁ d₂ hne hne1 hne2]
        congr 1
        symm
        rw [pow_succ', Equiv.Perm.mul_apply]
  have hpow_false_cycle : (φ' ^ (k1 + 1)) (Sum.inr false) = Sum.inr false := by
    rw [pow_succ', Equiv.Perm.mul_apply, hpow_false k1 (le_refl _)]
    have hk1_ne0 : k1 ≠ 0 := by omega
    simp only [hk1_ne0, ↓reduceIte, hk1_eq]
    exact insertChord_φ_inl_d2 M d₁ d₂ hne
  have hlen_false : orbitLen φ' (Sum.inr false) = k1 + 1 := by
    have hle : orbitLen φ' (Sum.inr false) ≤ k1 + 1 :=
      Nat.find_min' (exists_pos_pow_eq_self φ' (Sum.inr false)) ⟨by omega, hpow_false_cycle⟩
    have hge : k1 + 1 ≤ orbitLen φ' (Sum.inr false) := by
      by_contra hlt
      have hpos := orbitLen_pos φ' (Sum.inr false)
      have heq := pow_orbitLen_eq_self φ' (Sum.inr false)
      rw [hpow_false (orbitLen φ' (Sum.inr false)) (by omega)] at heq
      have hnz : orbitLen φ' (Sum.inr false) ≠ 0 := by omega
      simp [hnz] at heq
    omega
  have hpow_true : ∀ j ≤ k2, (φ' ^ j) (Sum.inr true) =
      if j = 0 then Sum.inr true else Sum.inl ((M.φ ^ j) d₂) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      cases j with
      | zero =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        exact insertChord_φ_inr_true M d₁ d₂ hne
      | succ j' =>
        have hih : (φ' ^ (j' + 1)) (Sum.inr true) = Sum.inl ((M.φ ^ (j' + 1)) d₂) := by
          simpa using ih (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, hih]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hlt2 : j' + 1 < k2 := by omega
        have hne2 : (M.φ ^ (j' + 1)) d₂ ≠ d₂ := by
          have horb : orbitLen M.φ d₂ = orbitLen M.φ d₁ := (orbitLen_eq_of_sameOrbit M.φ hface).symm
          exact pow_ne_self_of_lt_orbitLen M.φ d₂ (by omega) (by omega)
        have hne1 : (M.φ ^ (j' + 1)) d₂ ≠ d₁ := fun h =>
          Nat.find_min (exists_pos_pow_eq_of_ne M.φ (sameOrbit_symm M.φ hface) hne.symm)
            hlt2 ⟨by omega, h⟩
        rw [show φ' (Sum.inl ((M.φ ^ (j' + 1)) d₂)) = Sum.inl (M.φ ((M.φ ^ (j' + 1)) d₂)) from
              insertChord_φ_inl_other M d₁ d₂ hne hne1 hne2]
        congr 1
        symm
        rw [pow_succ', Equiv.Perm.mul_apply]
  have hpow_true_cycle : (φ' ^ (k2 + 1)) (Sum.inr true) = Sum.inr true := by
    rw [pow_succ', Equiv.Perm.mul_apply, hpow_true k2 (le_refl _)]
    have hk2_ne0 : k2 ≠ 0 := by omega
    simp only [hk2_ne0, ↓reduceIte, hk2_eq]
    exact insertChord_φ_inl_d1 M d₁ d₂ hne
  have hlen_true : orbitLen φ' (Sum.inr true) = k2 + 1 := by
    have hle : orbitLen φ' (Sum.inr true) ≤ k2 + 1 :=
      Nat.find_min' (exists_pos_pow_eq_self φ' (Sum.inr true)) ⟨by omega, hpow_true_cycle⟩
    have hge : k2 + 1 ≤ orbitLen φ' (Sum.inr true) := by
      by_contra hlt
      have hpos := orbitLen_pos φ' (Sum.inr true)
      have heq := pow_orbitLen_eq_self φ' (Sum.inr true)
      rw [hpow_true (orbitLen φ' (Sum.inr true)) (by omega)] at heq
      have hnz : orbitLen φ' (Sum.inr true) ≠ 0 := by omega
      simp [hnz] at heq
    omega
  have hlen_arc1 : ∀ i < k1, orbitLen φ' (Sum.inl ((M.φ ^ (i + 1)) d₁)) = k1 + 1 := by
    intro i hi
    have hsame : SameOrbit φ' (Sum.inr false) (Sum.inl ((M.φ ^ (i + 1)) d₁)) := by
      refine ⟨i + 1, ?_⟩
      simpa using hpow_false (i + 1) (by omega)
    rw [← orbitLen_eq_of_sameOrbit φ' hsame, hlen_false]
  have hlen_arc2 : ∀ j < k2, orbitLen φ' (Sum.inl ((M.φ ^ (j + 1)) d₂)) = k2 + 1 := by
    intro j hj
    have hsame : SameOrbit φ' (Sum.inr true) (Sum.inl ((M.φ ^ (j + 1)) d₂)) := by
      refine ⟨j + 1, ?_⟩
      simpa using hpow_true (j + 1) (by omega)
    rw [← orbitLen_eq_of_sameOrbit φ' hsame, hlen_true]
  have hout_pow : ∀ d : M.D, ¬ M.SameFace d₁ d → ∀ m : ℕ,
      (φ' ^ m) (Sum.inl d) = Sum.inl ((M.φ ^ m) d) := by
    intro d hnd m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      have hne1 : (M.φ ^ m) d ≠ d₁ := fun h => hnd (sameOrbit_symm M.φ ⟨m, h⟩)
      have hne2 : (M.φ ^ m) d ≠ d₂ := fun h =>
        hnd (sameOrbit_trans M.φ hface (sameOrbit_symm M.φ ⟨m, h⟩))
      exact insertChord_φ_inl_other M d₁ d₂ hne hne1 hne2
  have hlen_out : ∀ d : M.D, ¬ M.SameFace d₁ d → orbitLen φ' (Sum.inl d) = orbitLen M.φ d := by
    intro d hnd
    have hiff : ∀ m : ℕ, (φ' ^ m) (Sum.inl d) = Sum.inl d ↔ (M.φ ^ m) d = d := by
      intro m
      rw [hout_pow d hnd m]
      exact ⟨Sum.inl.inj, congrArg Sum.inl⟩
    have hle1 : orbitLen φ' (Sum.inl d) ≤ orbitLen M.φ d :=
      Nat.find_min' (exists_pos_pow_eq_self φ' (Sum.inl d))
        ⟨orbitLen_pos M.φ d, (hiff _).mpr (pow_orbitLen_eq_self M.φ d)⟩
    have hle2 : orbitLen M.φ d ≤ orbitLen φ' (Sum.inl d) :=
      Nat.find_min' (exists_pos_pow_eq_self M.φ d)
        ⟨orbitLen_pos φ' (Sum.inl d), (hiff _).mp (pow_orbitLen_eq_self φ' (Sum.inl d))⟩
    omega
  have hnot_same_ft : ¬ SameOrbit φ' (Sum.inr false) (Sum.inr true) := by
    intro h
    rcases (sameOrbit_iff_exists_lt_orbitLen φ' _ _).mp h with ⟨m, hm, hmeq⟩
    rw [hlen_false] at hm
    rw [hpow_false m (by omega)] at hmeq
    split_ifs at hmeq
    simp at hmeq
  let P : M.D ⊕ Bool → Prop := fun x => match x with
    | Sum.inl d => M.SameFace d₁ d
    | Sum.inr _ => True
  have hP : ∀ x, P (φ' x) ↔ P x := by
    intro x
    cases x with
    | inl d =>
      by_cases h1 : d = d₁
      · rw [h1, show φ' (Sum.inl d₁) = Sum.inr true from insertChord_φ_inl_d1 M d₁ d₂ hne]
        exact ⟨fun _ => sameOrbit_refl M.φ d₁, fun _ => trivial⟩
      · by_cases h2 : d = d₂
        · rw [h2, show φ' (Sum.inl d₂) = Sum.inr false from insertChord_φ_inl_d2 M d₁ d₂ hne]
          exact ⟨fun _ => hface, fun _ => trivial⟩
        · rw [show φ' (Sum.inl d) = Sum.inl (M.φ d) from insertChord_φ_inl_other M d₁ d₂ hne h1 h2]
          exact sameOrbit_apply_right M.φ d₁ d
    | inr b =>
      cases b
      · rw [show φ' (Sum.inr false) = Sum.inl (M.φ d₁) from insertChord_φ_inr_false M d₁ d₂ hne]
        exact ⟨fun _ => trivial, fun _ => (sameOrbit_apply_right M.φ d₁ d₁).mpr (sameOrbit_refl M.φ d₁)⟩
      · rw [show φ' (Sum.inr true) = Sum.inl (M.φ d₂) from insertChord_φ_inr_true M d₁ d₂ hne]
        exact ⟨fun _ => trivial, fun _ => (sameOrbit_apply_right M.φ d₁ d₂).mpr hface⟩
  let PM : M.D → Prop := fun d => M.SameFace d₁ d
  have hPM : ∀ d, PM (M.φ d) ↔ PM d := fun d => sameOrbit_apply_right M.φ d₁ d
  have h_in_M : numOrbits (restrictPerm M.φ PM hPM) = 1 := by
    let p1 := restrictPerm M.φ PM hPM
    have : Unique (Quot (SameOrbit p1)) :=
      { default := Quot.mk _ ⟨d₁, sameOrbit_refl M.φ d₁⟩
        uniq := fun c => Quot.inductionOn c (fun x =>
          Quot.sound ((sameOrbit_restrictPerm_iff M.φ PM hPM x ⟨d₁, sameOrbit_refl M.φ d₁⟩).mpr
            (sameOrbit_symm M.φ x.2))) }
    exact Nat.card_unique
  have h_in_M' : numOrbits (restrictPerm φ' P hP) = 2 := by
    let q1 := restrictPerm φ' P hP
    have hcov : ∀ x : {z : M.D ⊕ Bool // P z},
        SameOrbit φ' (Sum.inr false) x.1 ∨ SameOrbit φ' (Sum.inr true) x.1 := by
      rintro ⟨val, prop⟩
      cases val with
      | inr b =>
        cases b
        · exact Or.inl (sameOrbit_refl _ _)
        · exact Or.inr (sameOrbit_refl _ _)
      | inl d =>
        have hd : M.SameFace d₁ d := prop
        rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d₁ d).mp hd with ⟨m, hm, hmeq⟩
        by_cases hm0 : m = 0
        · right
          refine ⟨k2, ?_⟩
          rw [hpow_true k2 (le_refl _)]
          have hk2_ne0 : k2 ≠ 0 := by omega
          simp only [hk2_ne0, ↓reduceIte, hk2_eq]
          rw [hm0, pow_zero, Equiv.Perm.one_apply] at hmeq
          exact congrArg Sum.inl hmeq
        · by_cases hle : m ≤ k1
          · left
            refine ⟨m, ?_⟩
            rw [hpow_false m hle]
            simp only [hm0, ↓reduceIte, hmeq]
          · right
            refine ⟨m - k1, ?_⟩
            rw [hpow_true (m - k1) (by omega)]
            have hsub_ne0 : m - k1 ≠ 0 := by omega
            simp only [hsub_ne0, ↓reduceIte]
            congr 1
            rw [← hk1_eq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hmeq]
    let eqv : Quot (SameOrbit q1) ≃ Bool :=
      { toFun := Quot.lift
          (fun x => if SameOrbit φ' (Sum.inr false) x.1 then true else false)
          (by
            intro x y hxy
            have h' := (sameOrbit_restrictPerm_iff φ' P hP x y).mp hxy
            have hiff : SameOrbit φ' (Sum.inr false) x.1 ↔ SameOrbit φ' (Sum.inr false) y.1 :=
              ⟨fun h => sameOrbit_trans _ h h', fun h => sameOrbit_trans _ h (sameOrbit_symm _ h')⟩
            simp [hiff])
        invFun := fun b =>
          if b then Quot.mk _ ⟨Sum.inr false, trivial⟩ else Quot.mk _ ⟨Sum.inr true, trivial⟩
        left_inv := fun c => Quot.inductionOn c (fun x => by
          by_cases hf : SameOrbit φ' (Sum.inr false) x.1
          · simp only [hf, ↓reduceIte]
            exact Quot.sound
              ((sameOrbit_restrictPerm_iff φ' P hP ⟨Sum.inr false, trivial⟩ x).mpr hf)
          · simp only [hf, ↓reduceIte]
            have ht := (hcov x).resolve_left hf
            exact Quot.sound
              ((sameOrbit_restrictPerm_iff φ' P hP ⟨Sum.inr true, trivial⟩ x).mpr ht))
        right_inv := fun b => by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            simp [hnot_same_ft]
          · simp only [↓reduceIte]
            have hrefl : SameOrbit φ' (Sum.inr false) (Sum.inr false) := sameOrbit_refl _ _
            simp [hrefl] }
    rw [numOrbits, Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]
  have h_out_eq :
      numOrbits (restrictPerm φ' (fun x => ¬ P x) (fun x => not_congr (hP x))) =
      numOrbits (restrictPerm M.φ (fun d => ¬ PM d) (fun d => not_congr (hPM d))) := by
    let e_out : {d : M.D // ¬ PM d} ≃ {x : M.D ⊕ Bool // ¬ P x} :=
      { toFun := fun d => ⟨Sum.inl d.1, d.2⟩
        invFun := fun ⟨val, prop⟩ =>
          match val, prop with
          | Sum.inl d, hp => ⟨d, hp⟩
          | Sum.inr _, hp => (hp trivial).elim
        left_inv := fun _ => rfl
        right_inv := fun ⟨val, prop⟩ => by
          cases val with
          | inl d => rfl
          | inr _ => exact (prop trivial).elim }
    apply numOrbits_congr _ _ e_out
    intro d
    apply Subtype.ext
    have h1 : d.1 ≠ d₁ := fun h => d.2 (h ▸ sameOrbit_refl M.φ d₁)
    have h2 : d.1 ≠ d₂ := fun h => d.2 (h ▸ hface)
    exact insertChord_φ_inl_other M d₁ d₂ hne h1 h2
  have hnumFaces : (insertChord M d₁ d₂ hne).numDartFaces = M.numDartFaces + 1 := by
    change numOrbits φ' = numOrbits M.φ + 1
    rw [numOrbits_split φ' P hP, numOrbits_split M.φ PM hPM, h_in_M', h_in_M, h_out_eq]
    omega
  exact ⟨hnumFaces, hk_sum, hlen_out, hlen_arc1, hlen_false, hlen_arc2, hlen_true⟩

/-- Chord insertion inside a face preserves `eulerDefect` and hence `IsPlanar`. -/
lemma insertChord_eulerDefect (M : DartMap) (d₁ d₂ : M.D)
    (hface : M.SameFace d₁ d₂) (hne : d₁ ≠ d₂) :
    eulerDefect (insertChord M d₁ d₂ hne) = eulerDefect M := by
  have hDF : (insertChord M d₁ d₂ hne).numDartFaces = M.numDartFaces + 1 :=
    (insertChord_orbit_analysis M d₁ d₂ hface hne).1
  have hE : (insertChord M d₁ d₂ hne).numEdges = M.numEdges + 1 := by
    have hD : Fintype.card (insertChord M d₁ d₂ hne).D = Fintype.card M.D + 2 := by
      change Fintype.card (M.D ⊕ Bool) = Fintype.card M.D + 2
      rw [Fintype.card_sum, Fintype.card_bool]
    have h1 := dm_two_mul_numEdges (insertChord M d₁ d₂ hne)
    have h2 := dm_two_mul_numEdges M
    omega
  have hIso : (insertChord M d₁ d₂ hne).numIsolated = M.numIsolated := by
    dsimp only [DartMap.numIsolated]
    refine Finset.card_bij (fun (v : (insertChord M d₁ d₂ hne).V) _ => (v : M.V)) ?_ ?_ ?_
    · intro v hv
      have h := (Finset.mem_filter.mp hv).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun d => h (Sum.inl d)⟩
    · intro _ _ _ _ h; exact h
    · intro v hv
      have h := (Finset.mem_filter.mp hv).2
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      intro x
      cases x with
      | inl d => exact h d
      | inr b =>
        cases b
        · exact h d₁
        · exact h d₂
  have hSC_iff : ∀ u v : M.V, (insertChord M d₁ d₂ hne).SameComp u v ↔ M.SameComp u v := by
    intro u v
    constructor
    · intro h
      induction h with
      | refl => exact dm_sameComp_refl M _
      | tail _ hstep ih =>
        rcases hstep with ⟨x, rfl, rfl⟩
        cases x with
        | inl d => exact dm_sameComp_trans M ih (dm_sameComp_src_α M d)
        | inr b =>
          cases b
          · exact dm_sameComp_trans M ih (dm_sameComp_of_sameFace M hface)
          · exact dm_sameComp_trans M ih (dm_sameComp_symm M (dm_sameComp_of_sameFace M hface))
    · intro h
      induction h with
      | refl => exact dm_sameComp_refl (insertChord M d₁ d₂ hne) _
      | tail _ hstep ih =>
        rcases hstep with ⟨d, rfl, rfl⟩
        exact dm_sameComp_trans (insertChord M d₁ d₂ hne) ih
          (Relation.ReflTransGen.single ⟨Sum.inl d, rfl, rfl⟩)
  have hComp : (insertChord M d₁ d₂ hne).numComponents = M.numComponents := by
    let eqv : Quot (insertChord M d₁ d₂ hne).SameComp ≃ Quot M.SameComp :=
      { toFun := Quot.lift (Quot.mk _) (fun _ _ h => Quot.sound ((hSC_iff _ _).mp h))
        invFun := Quot.lift (Quot.mk _) (fun _ _ h => Quot.sound ((hSC_iff _ _).mpr h))
        left_inv := fun c => Quot.inductionOn c (fun _ => rfl)
        right_inv := fun c => Quot.inductionOn c (fun _ => rfl) }
    exact Nat.card_congr eqv
  simp only [eulerDefect, DartMap.numFaces]
  change (Fintype.card M.V : ℤ) - ((insertChord M d₁ d₂ hne).numEdges : ℤ) + _ - _ = _
  omega

lemma insertChord_isPlanar (M : DartMap) (hP : M.IsPlanar) (d₁ d₂ : M.D)
    (hface : M.SameFace d₁ d₂) (hne : d₁ ≠ d₂) :
    (insertChord M d₁ d₂ hne).IsPlanar := by
  rw [isPlanar_iff_eulerDefect] at hP ⊢
  rw [insertChord_eulerDefect M d₁ d₂ hface hne]
  exact hP

/-- Triangulation potential `∑ d, (orbitLen M.φ d - 3)`. Equals `0` iff all faces have length `≤ 3`. -/
noncomputable def triPotential (M : DartMap) : ℕ :=
  ∑ d : M.D, (orbitLen M.φ d - 3)

lemma triPotential_insertChord_lt (M : DartMap) (d₁ : M.D) (hge : 4 ≤ orbitLen M.φ d₁) :
    let d₂ := (M.φ ^ 2) d₁
    have hne : d₁ ≠ d₂ := (pow_ne_self_of_lt_orbitLen M.φ d₁ (by omega) (by omega)).symm
    triPotential (insertChord M d₁ d₂ hne) < triPotential M := by
  classical
  dsimp only
  let d₂ := (M.φ ^ 2) d₁
  have hface : M.SameFace d₁ d₂ := ⟨2, rfl⟩
  have hne : d₁ ≠ d₂ := (pow_ne_self_of_lt_orbitLen M.φ d₁ (by omega) (by omega)).symm
  have hana := insertChord_orbit_analysis M d₁ d₂ hface hne
  rcases hana with ⟨_, hk_sum, hlen_out, hlen_arc1, hlen_false, hlen_arc2, hlen_true⟩
  let k1 := Nat.find (exists_pos_pow_eq_of_ne M.φ hface hne)
  let k2 := Nat.find (exists_pos_pow_eq_of_ne M.φ (sameOrbit_symm M.φ hface) hne.symm)
  have hk1_eq2 : k1 = 2 := by
    have hle : k1 ≤ 2 := Nat.find_min' (exists_pos_pow_eq_of_ne M.φ hface hne) ⟨by omega, rfl⟩
    have hk1_pos : 0 < k1 := (Nat.find_spec (exists_pos_pow_eq_of_ne M.φ hface hne)).1
    have hne1 : k1 ≠ 1 := by
      intro h1
      have hspec : (M.φ ^ k1) d₁ = d₂ := (Nat.find_spec (exists_pos_pow_eq_of_ne M.φ hface hne)).2
      rw [h1] at hspec
      have : (1 : ℕ) = 2 := pow_inj_of_lt_orbitLen M.φ d₁ (by omega) (by omega) hspec
      omega
    omega
  have hk2_eq : k2 = orbitLen M.φ d₁ - 2 := by
    change k1 + k2 = orbitLen M.φ d₁ at hk_sum
    omega
  let F_in : Finset M.D := Finset.univ.filter (fun d => M.SameFace d₁ d)
  let F_out : Finset M.D := Finset.univ.filter (fun d => ¬ M.SameFace d₁ d)
  have hM_split : triPotential M =
      (∑ d ∈ F_out, (orbitLen M.φ d - 3)) + (∑ d ∈ F_in, (orbitLen M.φ d - 3)) := by
    dsimp only [triPotential]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => ¬ M.SameFace d₁ d)]
    congr 1
    apply Finset.sum_congr
    · ext d; simp [F_in]
    · intro _ _; rfl
  have hM'_split : triPotential (insertChord M d₁ d₂ hne) =
      (∑ d ∈ F_out, (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3)) +
      ((∑ d ∈ F_in, (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3)) +
        (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inr false) - 3) +
        (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inr true) - 3)) := by
    dsimp only [triPotential]
    change ∑ x : M.D ⊕ Bool, (orbitLen (insertChord M d₁ d₂ hne).φ x - 3) = _
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    have hsplitD : (∑ d : M.D, (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3)) =
        (∑ d ∈ F_out, (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3)) +
        (∑ d ∈ F_in, (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => ¬ M.SameFace d₁ d)]
      congr 1
      apply Finset.sum_congr
      · ext d; simp [F_in]
      · intro _ _; rfl
    rw [hsplitD]
    omega
  have hout_sum :
      (∑ d ∈ F_out, (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3)) =
      (∑ d ∈ F_out, (orbitLen M.φ d - 3)) := by
    apply Finset.sum_congr rfl
    intro d hd
    have hnd : ¬ M.SameFace d₁ d := (Finset.mem_filter.mp hd).2
    rw [hlen_out d hnd]
  have hFin_card : F_in.card = orbitLen M.φ d₁ := by
    have hbij : (Finset.range (orbitLen M.φ d₁)).card = F_in.card := by
      refine Finset.card_bij (fun i _ => (M.φ ^ i) d₁) ?_ ?_ ?_
      · intro i _
        simp only [F_in, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨i, rfl⟩
      · intro i hi j hj heq
        exact pow_inj_of_lt_orbitLen M.φ d₁ (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) heq
      · intro d hd
        have hsf : M.SameFace d₁ d := (Finset.mem_filter.mp hd).2
        rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d₁ d).mp hsf with ⟨i, hi, hieq⟩
        exact ⟨i, Finset.mem_range.mpr hi, hieq⟩
    rw [← hbij, Finset.card_range]
  have hsum_old : (∑ d ∈ F_in, (orbitLen M.φ d - 3)) = orbitLen M.φ d₁ * (orbitLen M.φ d₁ - 3) := by
    have hconst : ∀ d ∈ F_in, orbitLen M.φ d - 3 = orbitLen M.φ d₁ - 3 := by
      intro d hd
      have hsf : M.SameFace d₁ d := (Finset.mem_filter.mp hd).2
      rw [← orbitLen_eq_of_sameOrbit M.φ hsf]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, hFin_card]
  have hbound_new : ∀ d ∈ F_in,
      orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3 ≤ orbitLen M.φ d₁ - 4 := by
    intro d hd
    have hsf : M.SameFace d₁ d := (Finset.mem_filter.mp hd).2
    rcases (sameOrbit_iff_exists_lt_orbitLen M.φ d₁ d).mp hsf with ⟨m, hm, rfl⟩
    by_cases hm0 : m = 0
    · subst hm0
      have hd_eq : (M.φ ^ 0) d₁ = (M.φ ^ ((k2 - 1) + 1)) d₂ := by
        have hk2_pos : 0 < k2 := by omega
        have hk2_spec := (Nat.find_spec (exists_pos_pow_eq_of_ne M.φ (sameOrbit_symm M.φ hface) hne.symm)).2
        rw [Nat.sub_add_cancel hk2_pos]
        exact hk2_spec.symm
      rw [hd_eq, hlen_arc2 (k2 - 1) (by omega)]
      omega
    · by_cases hm12 : m ≤ 2
      · have hlen := hlen_arc1 (m - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hlen
        rw [hlen]
        omega
      · have hd_eq : (M.φ ^ m) d₁ = (M.φ ^ ((m - 3) + 1)) d₂ := by
          dsimp only [d₂]
          rw [← Equiv.Perm.mul_apply, ← pow_add]
          have hexp : m = (m - 3) + 1 + 2 := by omega
          rw [← hexp]
        have hlt_k2 : m - 3 < k2 := by omega
        rw [hd_eq, hlen_arc2 (m - 3) hlt_k2]
        omega
  have hmem_φd1 : M.φ d₁ ∈ F_in := by
    simp only [F_in, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨1, by simp⟩
  have hzero_φd1 : orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl (M.φ d₁)) - 3 = 0 := by
    have h := hlen_arc1 0 (by omega)
    simp only [zero_add, pow_one] at h
    rw [h]
    omega
  have hsum_new_in : (∑ d ∈ F_in, (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3)) ≤
      (orbitLen M.φ d₁ - 1) * (orbitLen M.φ d₁ - 4) := by
    rw [← Finset.add_sum_erase _ _ hmem_φd1, hzero_φd1, zero_add]
    calc
      ∑ d ∈ F_in.erase (M.φ d₁), (orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inl d) - 3)
          ≤ ∑ _d ∈ F_in.erase (M.φ d₁), (orbitLen M.φ d₁ - 4) :=
            Finset.sum_le_sum (fun d hd => hbound_new d (Finset.mem_of_mem_erase hd))
      _ = (F_in.erase (M.φ d₁)).card * (orbitLen M.φ d₁ - 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (orbitLen M.φ d₁ - 1) * (orbitLen M.φ d₁ - 4) := by
            rw [Finset.card_erase_of_mem hmem_φd1, hFin_card]
  have hfalse_zero : orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inr false) - 3 = 0 := by
    rw [hlen_false]; omega
  have htrue_val : orbitLen (insertChord M d₁ d₂ hne).φ (Sum.inr true) - 3 = orbitLen M.φ d₁ - 4 := by
    rw [hlen_true]; omega
  have hlt_in : (orbitLen M.φ d₁ - 1) * (orbitLen M.φ d₁ - 4) + (orbitLen M.φ d₁ - 4) <
      orbitLen M.φ d₁ * (orbitLen M.φ d₁ - 3) := by
    have h1 : (orbitLen M.φ d₁ - 1) * (orbitLen M.φ d₁ - 4) + (orbitLen M.φ d₁ - 4) =
        orbitLen M.φ d₁ * (orbitLen M.φ d₁ - 4) := by
      calc (orbitLen M.φ d₁ - 1) * (orbitLen M.φ d₁ - 4) + (orbitLen M.φ d₁ - 4)
          = (orbitLen M.φ d₁ - 1 + 1) * (orbitLen M.φ d₁ - 4) := by ring
        _ = orbitLen M.φ d₁ * (orbitLen M.φ d₁ - 4) := by rw [Nat.sub_add_cancel (by omega)]
    rw [h1]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  rw [hM'_split, hM_split, hout_sum, hsum_old, hfalse_zero, htrue_val]
  omega

/-- Every planar `DartMap` embeds into a planar `DartMap` on an equivalent vertex set
    via an `α`- and `src`-preserving injection `ι : M.D → M_tri.D` such that every
    `φ`-orbit of `M_tri` has length at most `3`. -/
theorem exists_triangulated_supermap (M : DartMap) (hP : M.IsPlanar) :
    ∃ (M_tri : DartMap) (eV : M_tri.V ≃ M.V) (ι : M.D → M_tri.D),
      M_tri.IsPlanar ∧
      Function.Injective ι ∧
      (∀ d : M.D, M_tri.α (ι d) = ι (M.α d)) ∧
      (∀ d : M.D, eV (M_tri.src (ι d)) = M.src d) ∧
      (∀ d : M_tri.D, orbitLen M_tri.φ d ≤ 3) := by
  suffices h : ∀ n : ℕ, ∀ N : DartMap, N.IsPlanar → triPotential N = n →
      ∃ (M_tri : DartMap) (eV : M_tri.V ≃ N.V) (ι : N.D → M_tri.D),
        M_tri.IsPlanar ∧
        Function.Injective ι ∧
        (∀ d : N.D, M_tri.α (ι d) = ι (N.α d)) ∧
        (∀ d : N.D, eV (M_tri.src (ι d)) = N.src d) ∧
        (∀ d : M_tri.D, orbitLen M_tri.φ d ≤ 3) by
    exact h (triPotential M) M hP rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro N hNP hn
    by_cases hall : ∀ d : N.D, orbitLen N.φ d ≤ 3
    · exact ⟨N, Equiv.refl N.V, id, hNP, Function.injective_id, fun _ => rfl, fun _ => rfl, hall⟩
    · push Not at hall
      obtain ⟨d₁, hd₁⟩ := hall
      have hge : 4 ≤ orbitLen N.φ d₁ := by omega
      let d₂ := (N.φ ^ 2) d₁
      have hface : N.SameFace d₁ d₂ := ⟨2, rfl⟩
      have hne : d₁ ≠ d₂ := (pow_ne_self_of_lt_orbitLen N.φ d₁ (by omega) (by omega)).symm
      let N' := insertChord N d₁ d₂ hne
      have hN'P : N'.IsPlanar := insertChord_isPlanar N hNP d₁ d₂ hface hne
      have hlt : triPotential N' < n := hn ▸ triPotential_insertChord_lt N d₁ hge
      obtain ⟨M_tri, eV, ι', hMP, hinj', hα', hsrc', htri⟩ := ih (triPotential N') hlt N' hN'P rfl
      refine ⟨M_tri, eV, fun d => ι' (Sum.inl d), hMP, ?_, ?_, ?_, htri⟩
      · intro a b hab
        exact Sum.inl.inj (hinj' hab)
      · intro d
        exact hα' (Sum.inl d)
      · intro d
        exact hsrc' (Sum.inl d)

end InsertChordAndTriangulate

end Conjectures.Cuts.Refute386f98f1c42de874af53aaf5.M4PlanarSep
