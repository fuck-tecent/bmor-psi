import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineSubspaces
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterGaussianSubspaceSum

namespace SelectionLeinster

open BigOperators LeinsterLattice Polynomial

noncomputable instance nonemptyAffine_fintype {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] :
    Fintype (NonemptyAffineSubspaces (V := V)) := by
  classical
  letI : Finite (AffineSubspace (ZMod 2) V) :=
    Finite.of_injective (fun L => (L : Set V)) SetLike.coe_injective
  exact Fintype.ofFinite _

lemma card_binary_quotient (j : ℕ) (R : Submodule (ZMod 2) (BinarySpace j)) :
    Nat.card ((BinarySpace j) ⧸ R)=2^(j-Module.finrank (ZMod 2) R) := by
  classical
  letI : Fintype ((BinarySpace j) ⧸ R) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := ZMod 2)]
  simp only [ZMod.card]
  congr 1
  have h := Submodule.finrank_quotient_add_finrank R
  rw [binary_finrank] at h
  omega

open scoped Classical in
noncomputable def actualAffinePolynomial (j : ℕ) : Polynomial ℚ :=
  ∑ L : NonemptyAffineSubspaces (V := BinarySpace j), X^(Module.finrank (ZMod 2) L.1.direction+1)

open scoped Classical in
noncomputable def cosetAffinePolynomial (j : ℕ) : Polynomial ℚ :=
  ∑ R : Submodule (ZMod 2) (BinarySpace j),
    ∑ c : (BinarySpace j) ⧸ R, X^(Module.finrank (ZMod 2) R+1)

open scoped Classical in
lemma actualAffinePolynomial_eq_coset (j : ℕ) :
    actualAffinePolynomial j=cosetAffinePolynomial j := by
  have h := Fintype.sum_equiv (affineCosetEquiv (V := BinarySpace j))
    (fun L => (X^(Module.finrank (ZMod 2) L.1.direction+1) : Polynomial ℚ))
    (fun p => (X^(Module.finrank (ZMod 2) p.1+1) : Polynomial ℚ)) (fun L => rfl)
  dsimp [actualAffinePolynomial,cosetAffinePolynomial]
  rw [h,Fintype.sum_sigma]

open scoped Classical in
lemma cosetAffinePolynomial_eq_subspace_sum (j : ℕ) :
    cosetAffinePolynomial j=
      ∑ R : Submodule (ZMod 2) (BinarySpace j),
        C ((2:ℚ)^(j-Module.finrank (ZMod 2) R))*X^(Module.finrank (ZMod 2) R+1) := by
  dsimp [cosetAffinePolynomial]
  apply Finset.sum_congr rfl
  intro R _
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Nat.card_eq_fintype_card,card_binary_quotient]
  simp only [Nat.cast_pow,Nat.cast_ofNat,map_pow,C_ofNat]

open scoped Classical in
theorem actualAffinePolynomial_eq (j : ℕ) : actualAffinePolynomial j=affinePolynomial j := by
  rw [actualAffinePolynomial_eq_coset,cosetAffinePolynomial_eq_subspace_sum]
  have h := Fintype.sum_equiv (rankedSubspaceEquiv j)
    (fun p => (C ((2:ℚ)^(j-(p.1:ℕ)))*X^((p.1:ℕ)+1) : Polynomial ℚ))
    (fun R => (C ((2:ℚ)^(j-Module.finrank (ZMod 2) R))*X^(Module.finrank (ZMod 2) R+1) : Polynomial ℚ))
    (fun p => by
      change C ((2:ℚ)^(j-(p.1:ℕ)))*X^((p.1:ℕ)+1) =
        C ((2:ℚ)^(j-Module.finrank (ZMod 2) p.2.1))*X^(Module.finrank (ZMod 2) p.2.1+1)
      rw [p.2.2])
  rw [← h,Fintype.sum_sigma]
  have hterm : ∀ i : Fin (j+1),
      (∑ R : DimSubspace j i, (C ((2:ℚ)^(j-(i:ℕ)))*X^((i:ℕ)+1) : Polynomial ℚ)) =
        C ((Gaussian j i : ℚ)*2^(j-(i:ℕ)))*X^((i:ℕ)+1) := by
    intro i
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card]
    change (Gaussian j i : Polynomial ℚ)*(C ((2:ℚ)^(j-(i:ℕ)))*X^((i:ℕ)+1)) = _
    rw [← C_eq_natCast,← mul_assoc,← map_mul]
  simp_rw [hterm]
  change (∑ i : Fin (j+1), (fun n : ℕ => C ((Gaussian j n : ℚ)*2^(j-n))*X^(n+1)) i.val) = _
  exact Fin.sum_univ_eq_sum_range (fun n => C ((Gaussian j n : ℚ)*2^(j-n))*X^(n+1)) (j+1)

end SelectionLeinster
