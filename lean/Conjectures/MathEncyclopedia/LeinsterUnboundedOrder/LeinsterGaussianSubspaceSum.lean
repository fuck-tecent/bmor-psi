import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.GaussianCount
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterPairedCount

namespace LeinsterLattice

noncomputable section


set_option maxHeartbeats 0 in
noncomputable def rankedSubspaceEquiv (j : ℕ) :
    (Σ i : Fin (j+1), DimSubspace j i) ≃ Submodule (ZMod 2) (BinarySpace j) where
  toFun p := p.2.1
  invFun R := ⟨⟨Module.finrank (ZMod 2) R,by
    have h := Submodule.finrank_le R
    rw [binary_finrank] at h
    omega⟩,⟨R,rfl⟩⟩
  left_inv p := by
    rcases p with ⟨i,R,hR⟩
    have hi : (⟨Module.finrank (ZMod 2) R,by
      have h := Submodule.finrank_le R
      rw [binary_finrank] at h
      omega⟩ : Fin (j+1))=i := Fin.ext hR
    apply Sigma.ext hi
    apply (Subtype.heq_iff_coe_eq (by intro U; simp only [hR])).mpr
    rfl
  right_inv R := rfl

set_option maxHeartbeats 0 in
theorem card_binary_subspace (j : ℕ) (R : Submodule (ZMod 2) (BinarySpace j)) :
    Nat.card R=2^(Module.finrank (ZMod 2) R) := by
  letI : Fintype R := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2) (V := R)]
  simp

set_option maxHeartbeats 0 in
theorem gaussian_subspace_weight_sum (j d : ℕ) :
    (∑ R : Submodule (ZMod 2) (BinarySpace j), (Nat.card R)^d)=phi j (2^d) := by
  classical
  have he := Fintype.sum_equiv (rankedSubspaceEquiv j)
    (fun p => (Nat.card p.2.1)^d) (fun R => (Nat.card R)^d) (fun _ => rfl)
  rw [← he,Fintype.sum_sigma]
  have hf : ∀ i : Fin (j+1), (∑ R : DimSubspace j i, (Nat.card R.1)^d)=
      Gaussian j i*(2^d)^(i : ℕ) := by
    intro i
    have hcard : ∀ R : DimSubspace j i, Nat.card R.1=2^(i : ℕ) := by
      intro R
      rw [card_binary_subspace,R.2]
    simp only [hcard,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
    change Gaussian j i*(2^(i : ℕ))^d=Gaussian j i*(2^d)^(i : ℕ)
    simp only [← pow_mul,Nat.mul_comm]
  simp_rw [hf]
  exact (Fin.sum_univ_eq_sum_range (fun i => Gaussian j i*(2^d)^i) (j+1)).trans rfl

end
end LeinsterLattice


namespace LeinsterLattice

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

set_option maxHeartbeats 0 in
abbrev SubspacesWithin (K : Submodule (ZMod 2) V) :=
  {R : Submodule (ZMod 2) V // R ≤ K}

local instance (K : Submodule (ZMod 2) V) : Fintype (SubspacesWithin K) := Fintype.ofFinite _

set_option maxHeartbeats 0 in
noncomputable def subspacesWithinEquiv (K : Submodule (ZMod 2) V) :
    SubspacesWithin K ≃ Submodule (ZMod 2) K where
  toFun R := R.1.comap K.subtype
  invFun R := ⟨R.map K.subtype,K.map_subtype_le R⟩
  left_inv R := by
    apply Subtype.ext
    change (R.1.comap K.subtype).map K.subtype=R.1
    rw [Submodule.map_comap_subtype]
    exact inf_eq_right.mpr R.2
  right_inv R := by
    change (R.map K.subtype).comap K.subtype=R
    rw [Submodule.comap_map_eq]
    rw [LinearMap.ker_eq_bot.mpr K.subtype_injective]
    simp

set_option maxHeartbeats 0 in
noncomputable def finiteSpaceEquiv : V ≃ₗ[ZMod 2] BinarySpace (Module.finrank (ZMod 2) V) :=
  (Module.finBasis (ZMod 2) V).equivFun

set_option maxHeartbeats 0 in
theorem subspace_weight_sum (d : ℕ) :
    (∑ R : Submodule (ZMod 2) V, (Nat.card R)^d)=
      phi (Module.finrank (ZMod 2) V) (2^d) := by
  classical
  let e := Submodule.orderIsoMapComap (finiteSpaceEquiv (V := V))
  have he := Fintype.sum_equiv e.toEquiv
    (fun R => (Nat.card R)^d) (fun R => (Nat.card R)^d) (by
      intro R
      have hcard : Nat.card R=Nat.card (e R) :=
        Nat.card_congr (Submodule.equivMapOfInjective (finiteSpaceEquiv (V := V)).toLinearMap
          (finiteSpaceEquiv (V := V)).injective R).toEquiv
      rw [hcard]
      rfl)
  rw [he]
  exact gaussian_subspace_weight_sum _ _

set_option maxHeartbeats 0 in
theorem subspaces_within_weight_sum (K : Submodule (ZMod 2) V) (d : ℕ) :
    (∑ R : SubspacesWithin K, (Nat.card R.1)^d)=
      phi (Module.finrank (ZMod 2) K) (2^d) := by
  classical
  have he := Fintype.sum_equiv (subspacesWithinEquiv K)
    (fun R => (Nat.card R.1)^d) (fun R => (Nat.card R)^d) (by
      intro R
      have hcard : Nat.card R.1=Nat.card (R.1.comap K.subtype) :=
        Nat.card_congr (Submodule.comapSubtypeEquivOfLe R.2).symm.toEquiv
      change (Nat.card R.1)^d=(Nat.card (R.1.comap K.subtype))^d
      rw [hcard])
  rw [he]
  exact subspace_weight_sum _

end
end LeinsterLattice


namespace SelectionLeinster

open LeinsterLattice
noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local instance (K : Submodule (ZMod 2) (κ → ZMod 2)) : Fintype (SubspacesWithin K) := Fintype.ofFinite _

set_option maxHeartbeats 0 in
theorem paired_subspaces_within_weight_sum
    (K K' : Submodule (ZMod 2) (κ → ZMod 2)) :
    (∑ R : SubspacesWithin K, ∑ R' : SubspacesWithin K',
      Nat.card (pairedSubmodule (ι := ι) R.1 R'.1))=
    phi (Module.finrank (ZMod 2) K) (2^(Fintype.card ι))*
      phi (Module.finrank (ZMod 2) K') (2^(Fintype.card ι)) := by
  classical
  simp_rw [card_pairedSubmodule,← Finset.mul_sum]
  rw [← Finset.sum_mul,subspaces_within_weight_sum,subspaces_within_weight_sum]

set_option maxHeartbeats 0 in
noncomputable def pairedContributionPolynomial
    (K K' : Submodule (ZMod 2) (κ → ZMod 2)) (t : ℕ) : Polynomial ℚ :=
  ∑ R : SubspacesWithin K, ∑ R' : SubspacesWithin K',
    Polynomial.C (Nat.card (pairedSubmodule (ι := ι) R.1 R'.1) : ℚ)*Polynomial.X^t

set_option maxHeartbeats 0 in
theorem pairedContributionPolynomial_eq
    (K K' : Submodule (ZMod 2) (κ → ZMod 2)) (t : ℕ) :
    pairedContributionPolynomial (ι := ι) K K' t=
      Polynomial.C ((phi (Module.finrank (ZMod 2) K) (2^(Fintype.card ι)) : ℚ)*
        (phi (Module.finrank (ZMod 2) K') (2^(Fintype.card ι)) : ℚ))*Polynomial.X^t := by
  classical
  dsimp [pairedContributionPolynomial]
  simp_rw [← Finset.sum_mul]
  simp_rw [← map_sum]
  have h := paired_subspaces_within_weight_sum (ι := ι) K K'
  have hQ : (∑ R : SubspacesWithin K, ∑ R' : SubspacesWithin K',
      (Nat.card (pairedSubmodule (ι := ι) R.1 R'.1) : ℚ))=
    (phi (Module.finrank (ZMod 2) K) (2^(Fintype.card ι)) : ℚ)*
      (phi (Module.finrank (ZMod 2) K') (2^(Fintype.card ι)) : ℚ) := by
    exact_mod_cast h
  rw [hQ]

end
end SelectionLeinster


namespace SelectionLeinster

open LeinsterLattice
noncomputable section

variable {S : Type*} [Fintype S] [DecidableEq S] {κ : S → Type*} [∀ s, Fintype (κ s)]
    (d : S → ℕ) (K K' : ∀ s, Submodule (ZMod 2) (κ s → ZMod 2))

local instance (s : S) : Fintype (SubspacesWithin (K s)) := Fintype.ofFinite _
local instance (s : S) : Fintype (SubspacesWithin (K' s)) := Fintype.ofFinite _

set_option maxHeartbeats 0 in
abbrev FamilySubspacePairs := ∀ s, SubspacesWithin (K s) × SubspacesWithin (K' s)

set_option maxHeartbeats 0 in
theorem family_paired_subspaces_weight_sum :
    (∑ p : FamilySubspacePairs K K', ∏ s,
      Nat.card (pairedSubmodule (ι := Fin (d s)) (p s).1.1 (p s).2.1))=
    ∏ s, phi (Module.finrank (ZMod 2) (K s)) (2^(d s))*
      phi (Module.finrank (ZMod 2) (K' s)) (2^(d s)) := by
  classical
  calc
    _ = ∏ s, ∑ p : SubspacesWithin (K s) × SubspacesWithin (K' s),
        Nat.card (pairedSubmodule (ι := Fin (d s)) p.1.1 p.2.1) :=
      (Fintype.prod_sum (fun s (p : SubspacesWithin (K s) × SubspacesWithin (K' s)) =>
        Nat.card (pairedSubmodule (ι := Fin (d s)) p.1.1 p.2.1))).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro s hs
      rw [Fintype.sum_prod_type,paired_subspaces_within_weight_sum]
      simp

set_option maxHeartbeats 0 in
noncomputable def familyPairedContributionPolynomial (t : ℕ) : Polynomial ℚ :=
  ∑ p : FamilySubspacePairs K K',
    Polynomial.C ((∏ s, Nat.card (pairedSubmodule (ι := Fin (d s)) (p s).1.1 (p s).2.1)) : ℚ)*Polynomial.X^t

set_option maxHeartbeats 0 in
theorem familyPairedContributionPolynomial_eq (t : ℕ) :
    familyPairedContributionPolynomial d K K' t=
      Polynomial.C (∏ s,
        (phi (Module.finrank (ZMod 2) (K s)) (2^(d s)) : ℚ)*
        (phi (Module.finrank (ZMod 2) (K' s)) (2^(d s)) : ℚ))*Polynomial.X^t := by
  classical
  dsimp [familyPairedContributionPolynomial]
  rw [← Finset.sum_mul,← map_sum]
  have h := family_paired_subspaces_weight_sum d K K'
  have hQ : (∑ p : FamilySubspacePairs K K',
      ((∏ s, Nat.card (pairedSubmodule (ι := Fin (d s)) (p s).1.1 (p s).2.1)) : ℚ))=
    ∏ s, (phi (Module.finrank (ZMod 2) (K s)) (2^(d s)) : ℚ)*
      (phi (Module.finrank (ZMod 2) (K' s)) (2^(d s)) : ℚ) := by
    exact_mod_cast h
  rw [hQ]

end
end SelectionLeinster
