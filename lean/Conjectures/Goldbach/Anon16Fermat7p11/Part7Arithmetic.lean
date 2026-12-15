import Conjectures.Goldbach.Anon16Fermat7p11.Part5Field

noncomputable section
namespace F711.D0
open NumberField NumberField.InfinitePlace Polynomial

/- For a degree eleven binomial over the cubic base, restriction is a
bijection on real embeddings. This also applies to the other two models. -/
theorem real_places {p : K[X]} [Fact (Irreducible p)] [NumberField (AdjoinRoot p)]
    {a b : K} (ha : a ≠ 0) (hp : p = C a * X^11 - C b) :
    nrRealPlaces (AdjoinRoot p) = nrRealPlaces K := by
  classical
  let r : {φ : AdjoinRoot p →+* ℂ // ComplexEmbedding.IsReal φ} →
      {φ : K →+* ℂ // ComplexEmbedding.IsReal φ} :=
    fun φ => ⟨φ.val.comp (AdjoinRoot.of p), φ.prop.comp _⟩
  rw [← card_real_embeddings, ← card_real_embeddings]
  refine Fintype.card_of_bijective (f := r) ?_
  constructor
  · intro φ ψ h
    have e : φ.val.comp (AdjoinRoot.of p) = ψ.val.comp (AdjoinRoot.of p) :=
      congrArg Subtype.val h
    apply Subtype.ext
    apply AdjoinRoot.ringHom_ext e
    have root (g : AdjoinRoot p →+* ℂ) :
        (g.comp (AdjoinRoot.of p)) a * g (AdjoinRoot.root p)^11 =
          (g.comp (AdjoinRoot.of p)) b := by
      have hz : AdjoinRoot.mk p (C a * X^11 - C b) = 0 := by rw [← hp, AdjoinRoot.mk_self]
      rw [map_sub, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
        AdjoinRoot.mk_C, sub_eq_zero] at hz
      simpa only [RingHom.comp_apply, map_mul, map_pow] using congrArg g hz
    have he := root φ.val
    rw [e] at he
    have he' := mul_left_cancel₀ ((map_ne_zero_iff _ (RingHom.injective _)).mpr ha)
      (he.trans (root ψ.val).symm)
    rw [← φ.prop.coe_embedding_apply, ← ψ.prop.coe_embedding_apply] at he' ⊢
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow] at he'
    exact congrArg Complex.ofReal ((show Odd 11 by decide).pow_injective
      (Complex.ofReal_injective he'))
  · intro φ
    let g := φ.prop.embedding
    have power (x : ℝ) : ∃ y : ℝ, y^11 = x := by
      rcases le_total 0 x with h|h
      · exact ⟨_, Real.rpow_inv_natCast_pow h (by decide : (11:ℕ) ≠ 0)⟩
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y^11 = -x :=
        ⟨_, Real.rpow_inv_natCast_pow (neg_nonneg.mpr h) (by decide : (11:ℕ) ≠ 0)⟩
      exact ⟨-y, by rw [(show Odd 11 by decide).neg_pow, hy, neg_neg]⟩
    obtain ⟨y, hy⟩ := power (g b / g a)
    have hy' : p.eval₂ g y = 0 := by
      rw [hp, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_C, hy,
        mul_div_cancel₀ _ (map_ne_zero_iff g g.injective |>.mpr ha), sub_self]
    let f := Complex.ofRealHom.comp (AdjoinRoot.lift g y hy')
    have hf : ComplexEmbedding.IsReal f := by
      apply ComplexEmbedding.isReal_iff.mpr
      refine DFunLike.ext _ _ fun x => ?_
      simp [f, ComplexEmbedding.conjugate_coe_eq]
    refine ⟨⟨f, hf⟩, Subtype.ext (DFunLike.ext _ _ fun x => ?_)⟩
    change ((AdjoinRoot.lift g y hy' (AdjoinRoot.of p x) : ℝ) : ℂ) = φ.val x
    rw [AdjoinRoot.lift_of]
    exact φ.prop.coe_embedding_apply x

abbrev L := AdjoinRoot d0
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

theorem relative_degree : Module.finrank K L = 11 := by
  rw [(AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim]
  have h : (C (196 : K) * X^11).natDegree = 11 := by
    rw [natDegree_C_mul (by norm_num : (196 : K) ≠ 0), natDegree_X_pow]
  exact (natDegree_sub_eq_left_of_natDegree_lt
    (show (C ((4*t^2+12*t+9)/7)).natDegree < (C (196 : K)*X^11).natDegree by
      rw [h]; simp)).trans h

theorem absolute_degree : Module.finrank ℚ L = 33 := by
  rw [← Module.finrank_mul_finrank ℚ K L, F711.degree, relative_degree]

theorem rank_difference : NumberField.Units.rank L = NumberField.Units.rank K + 15 := by
  have hr : nrRealPlaces L = nrRealPlaces K := real_places (a := 196)
    (b := (4*t^2+12*t+9)/7) (by norm_num) rfl
  have hl := card_add_two_mul_card_eq_rank L
  have hk := card_add_two_mul_card_eq_rank K
  rw [absolute_degree] at hl
  rw [F711.degree] at hk
  simp only [NumberField.Units.rank, card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

/- Square classes of units. The coordinates use Dirichlet's theorem as in
bangbangcow's Anon16Fermat5p11.Part079, with uniqueness in both directions. -/
section
variable (F : Type) [Field F] [NumberField F]

abbrev USC := (𝓞 F)ˣ ⧸ (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
private abbrev Index := Fin (NumberField.Units.rank F)
private abbrev Codes := NumberField.Units.torsion F × (Index F → Fin 2)
private def unitProd (e : Index F → ℤ) : (𝓞 F)ˣ :=
  ∏ i, NumberField.Units.fundSystem F i ^ e i

private theorem prod_add_two (e z : Index F → ℤ) :
    unitProd F (fun i => e i + 2*z i) = unitProd F e * unitProd F z ^ 2 := by
  unfold unitProd
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_add, mul_comm (2 : ℤ), zpow_mul]
  norm_num

private def repr (c : Codes F) : (𝓞 F)ˣ :=
  c.1.val * unitProd F (fun i => ((c.2 i).val : ℤ))

private theorem codes_bijective (hod : Odd (Module.finrank ℚ F)) :
    Function.Bijective (fun c : Codes F => (↑(repr F c) : USC F)) := by
  constructor
  · intro c d h
    obtain ⟨u, hu⟩ := QuotientGroup.eq.mp h
    change u^2 = (repr F c)⁻¹ * repr F d at hu
    obtain ⟨⟨ζ,z⟩,hz,_⟩ := NumberField.Units.exist_unique_eq_mul_prod F u
    change u = ζ.val * unitProd F z at hz
    have ht := NumberField.Units.pow_torsionOrder_eq_one F ζ.prop
    rw [NumberField.Units.torsionOrder_eq_two_of_odd_finrank hod] at ht
    let e : Index F → ℤ := fun i => (c.2 i).val
    have hd : repr F d = c.1.val * unitProd F (fun i => e i + 2*z i) := by
      rw [prod_add_two, ← mul_assoc]
      change repr F d = repr F c * unitProd F z ^ 2
      rw [hz, mul_pow, ht, one_mul] at hu
      rw [hu, mul_inv_cancel_left]
    have he := (NumberField.Units.exist_unique_eq_mul_prod F (repr F d)).unique
      (y₁ := (c.1, fun i => e i + 2*z i)) (y₂ := (d.1, fun i => ((d.2 i).val : ℤ))) hd rfl
    have hfst := congrArg Prod.fst he
    refine Prod.ext hfst (funext fun i => Fin.ext ?_)
    have hi : e i + 2 * z i = (d.2 i).val := congrFun (congrArg Prod.snd he) i
    unfold e at hi
    omega
  · intro x
    induction x using QuotientGroup.induction_on with
    | _ u =>
      obtain ⟨⟨ζ,e⟩,he,_⟩ := NumberField.Units.exist_unique_eq_mul_prod F u
      let c : Codes F := (ζ, fun i => ⟨(e i % 2).toNat, by omega⟩)
      let z : Index F → ℤ := fun i => e i / 2
      have hu : u = repr F c * (unitProd F z)^2 := by
        change u = ζ.val * unitProd F e at he
        rw [he, repr, mul_assoc, ← prod_add_two]
        exact congrArg (ζ.val * ·) (congrArg (unitProd F) (funext fun i => by
          dsimp [c,z]; omega))
      refine ⟨c, QuotientGroup.eq.mpr ⟨unitProd F z, ?_⟩⟩
      rw [hu, inv_mul_cancel_left]
      rfl

theorem card_USC (hod : Odd (Module.finrank ℚ F)) :
    Nat.card (USC F) = 2 * 2 ^ NumberField.Units.rank F := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (codes_bijective F hod)), Nat.card_prod,
    Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact congrArg (· * 2 ^ NumberField.Units.rank F)
    (NumberField.Units.torsionOrder_eq_two_of_odd_finrank hod)

end

section
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def unitNorm : USC E →* USC F :=
  QuotientGroup.map _ _ (Units.map (NumberField.RingOfIntegers.norm F)) (by
    rintro _ ⟨u, rfl⟩
    exact ⟨Units.map (NumberField.RingOfIntegers.norm F) u, (map_pow _ u 2).symm⟩)

omit [NumberField F] [NumberField E] in
theorem unitNorm_surjective (h : Module.finrank F E = 11) :
    Function.Surjective (unitNorm F E) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | _ u =>
    let v := Units.map (algebraMap (𝓞 F) (𝓞 E) : 𝓞 F →* 𝓞 E) u
    have hv : Units.map (NumberField.RingOfIntegers.norm F) v = u^11 := by
      apply Units.ext
      change NumberField.RingOfIntegers.norm F (algebraMap (𝓞 F) (𝓞 E) (u : 𝓞 F)) = _
      rw [NumberField.RingOfIntegers.norm_algebraMap, h, Units.val_pow_eq_pow_val]
    refine ⟨(↑v : USC E), ?_⟩
    change (↑(Units.map (NumberField.RingOfIntegers.norm F) v) : USC F) = ↑u
    rw [hv]
    symm
    apply QuotientGroup.eq.mpr
    refine ⟨u^5, ?_⟩
    change (u^5)^2 = u⁻¹ * u^11
    rw [← pow_mul, pow_succ' u 10, inv_mul_cancel_left]

theorem relative_card (h : Module.finrank F E = 11) (hf : Odd (Module.finrank ℚ F))
    (he : Odd (Module.finrank ℚ E))
    (hr : NumberField.Units.rank E = NumberField.Units.rank F + 15) :
    Nat.card (unitNorm F E).ker = 32768 := by
  have H := (unitNorm F E).ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _
    (unitNorm_surjective F E h)).toEquiv, card_USC F hf, card_USC E he,
    hr, pow_add, ← mul_assoc] at H
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) H).symm

end

theorem relative_unit_classes : Nat.card (unitNorm K L).ker = 32768 :=
  relative_card K L relative_degree (by rw [F711.degree]; decide)
    (by rw [absolute_degree]; decide) rank_difference

end F711.D0
end
