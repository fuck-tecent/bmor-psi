import Conjectures.MathEncyclopedia.BerkovichOuterOrder.OddPrime
import Conjectures.MathEncyclopedia.BerkovichOuterOrder.TwoGroupC

/-!
# Berkovich's Conjecture on Noninner Automorphisms of Order `p`

Every finite nonabelian `p`-group admits a noninner automorphism of exact order `p`.

Original formalization of the proof of M. Yaşır Kızmaz,
*Berkovich's conjecture on noninner automorphisms of order p* (`arXiv:2611.29482`).
-/

private def SmallCarrier (n : ℕ) : Type := Fin n

private lemma berkovich_universe_lift {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) (hnc : ¬ ∀ a b : G, a * b = b * a) :
    ∃ f : MulAut G, f ∉ (MulAut.conj (G := G)).range ∧ orderOf f = p := by
  classical
  let e : G ≃ SmallCarrier (Nat.card G) := Finite.equivFin G
  letI : Finite (SmallCarrier (Nat.card G)) := Finite.of_equiv G e
  letI : Group (SmallCarrier (Nat.card G)) :=
    { mul := fun x y => e (e.symm x * e.symm y)
      one := e 1
      inv := fun x => e (e.symm x)⁻¹
      mul_assoc := fun a b c => by
        show e (e.symm (e (e.symm a * e.symm b)) * e.symm c) =
          e (e.symm a * e.symm (e (e.symm b * e.symm c)))
        simp [mul_assoc]
      one_mul := fun a => by show e (e.symm (e 1) * e.symm a) = a; simp
      mul_one := fun a => by show e (e.symm a * e.symm (e 1)) = a; simp
      inv_mul_cancel := fun a => by show e (e.symm (e (e.symm a)⁻¹) * e.symm a) = e 1; simp }
  let eMul : G ≃* SmallCarrier (Nat.card G) :=
    { toEquiv := e
      map_mul' := fun a b => by
        change e (a * b) = e (e.symm (e a) * e.symm (e b))
        simp }
  have hP : IsPGroup p (SmallCarrier (Nat.card G)) := fun x => by
    obtain ⟨k, hk⟩ := hG (eMul.symm x)
    refine ⟨k, ?_⟩
    have h1 : eMul ((eMul.symm x) ^ (p ^ k)) = eMul 1 := congrArg eMul hk
    simpa [map_pow, map_one] using h1
  have hP_nc : ¬ ∀ a b : SmallCarrier (Nat.card G), a * b = b * a := fun hab =>
    hnc fun a b => eMul.injective (by rw [map_mul, map_mul, hab])
  have hres : ∃ f : MulAut (SmallCarrier (Nat.card G)),
      f ∉ (MulAut.conj (G := SmallCarrier (Nat.card G))).range ∧ orderOf f = p := by
    by_cases hp2 : p = 2
    · subst hp2
      exact BerkovichOuterOrder.berkovich_two hP hP_nc
    · have : Fact p.Prime := ⟨hp⟩
      exact BerkovichOuterOrder.berkovich_odd hp2 hP hP_nc
  obtain ⟨f, hf_out, hf_ord⟩ := hres
  let Φ : MulAut (SmallCarrier (Nat.card G)) ≃* MulAut G :=
    { toFun := fun φ => eMul.trans (φ.trans eMul.symm)
      invFun := fun ψ => eMul.symm.trans (ψ.trans eMul)
      left_inv := fun φ => by ext x; simp
      right_inv := fun ψ => by ext x; simp
      map_mul' := fun φ₁ φ₂ => by ext x; simp }
  refine ⟨Φ f, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    apply hf_out
    refine ⟨eMul g, ?_⟩
    ext x
    have h1 := congrArg (fun ψ : MulAut G => eMul (ψ (eMul.symm x))) hg
    simpa [Φ, map_mul, map_inv] using h1
  · change orderOf (Φ.toMonoidHom f) = p
    rw [orderOf_injective Φ.toMonoidHom Φ.injective f, hf_ord]

theorem Conjectures.MathEncyclopedia.BerkovichOuterOrder : (
by
  classical
  exact
    ∀ p : ℕ, p.Prime → ∀ (G : Type*) [Group G] [Finite G], IsPGroup p G → (¬ ∀ a b : G, a*b=b*a) → ∃ f : MulAut G, f ∉ (MulAut.conj (G := G)).range ∧ orderOf f = p
) := by
  intro p hp G _ _ hG hnc
  exact berkovich_universe_lift hp hG hnc
