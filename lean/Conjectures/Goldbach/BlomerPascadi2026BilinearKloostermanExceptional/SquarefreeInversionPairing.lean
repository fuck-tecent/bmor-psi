import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.ProductFrequencies

section

open scoped BigOperators Classical
open Matrix OnePoint

namespace BlomerPascadiResearch

abbrev ProductLine (q : ℕ) := ∀ p : q.primeFactors, OnePoint (ZMod (p : ℕ))

scoped instance primeFactorFact {q : ℕ} (p : q.primeFactors) : Fact (Nat.Prime (p : ℕ)) :=
  ⟨Nat.prime_of_mem_primeFactors p.property⟩

noncomputable def productAffine {q : ℕ} (hq : Squarefree q) (x : ZMod q) : ProductLine q :=
  fun p => (squarefreeCRT hq x p : OnePoint (ZMod (p : ℕ)))

theorem product_affine_injective {q : ℕ} (hq : Squarefree q) : Function.Injective (productAffine hq) := by
  intro x y he
  apply (squarefreeCRT hq).injective
  funext i
  exact OnePoint.coe_injective (congrFun he i)

theorem product_affine_or_boundary {q : ℕ} (hq : Squarefree q) (z : ProductLine q) :
    (∃ x, productAffine hq x = z) ∨ ∃ p, z p = ∞ := by
  by_cases h : ∃ p, z p = ∞
  · exact Or.inr h
  · have ha (p : q.primeFactors) : ∃ y : ZMod (p : ℕ), (y : OnePoint (ZMod (p : ℕ))) = z p :=
      OnePoint.ne_infty_iff_exists.mp (fun he => h ⟨p, he⟩)
    choose y hy using ha
    refine Or.inl ⟨(squarefreeCRT hq).symm y, ?_⟩
    funext p
    simpa only [productAffine, RingEquiv.apply_symm_apply] using hy p

theorem sum_product_affine {q : ℕ} [NeZero q] (hq : Squarefree q) {A : Type*} [AddCommMonoid A]
    (f : ProductLine q → A) (hf : ∀ z, (∃ p, z p = ∞) → f z = 0) :
    (∑ z, f z) = ∑ x, f (productAffine hq x) := by
  classical
  calc
    _ = ∑ z ∈ Finset.univ.image (productAffine hq), f z := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro z _ hz
      exact hf z ((product_affine_or_boundary hq z).resolve_left (fun ⟨x, hx⟩ =>
        hz (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)))
    _ = _ := Finset.sum_image (product_affine_injective hq).injOn

noncomputable def productBasis {q : ℕ} [NeZero q] (hq : Squarefree q) (m : ZMod q)
    (z : ProductLine q) : ℂ :=
  ∏ p : q.primeFactors, affineLift (axisCharacter (crtFrequency hq m) p) (z p)

theorem product_basis_affine {q : ℕ} [NeZero q] (hq : Squarefree q) (m x : ZMod q) :
    productBasis hq m (productAffine hq x) = ZMod.stdAddChar (m * x) :=
  (factor_crt_frequency hq m x).symm

theorem product_basis_boundary {q : ℕ} [NeZero q] (hq : Squarefree q) (m : ZMod q)
    {z : ProductLine q} (hz : ∃ p, z p = ∞) : productBasis hq m z = 0 := by
  obtain ⟨p, hp⟩ := hz
  unfold productBasis
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  rw [hp]
  rfl

noncomputable def productPacket {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*} (s : Finset ι)
    (freq : ι → ZMod q) (a : ι → ℂ) (z : ProductLine q) : ℂ :=
  ∑ i ∈ s, a i * productBasis hq (freq i) z

theorem product_packet_affine {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*} (s : Finset ι)
    (freq : ι → ZMod q) (a : ι → ℂ) (x : ZMod q) :
    productPacket hq s freq a (productAffine hq x) = packet s freq a x := by
  simp only [packet, productPacket, product_basis_affine]

theorem product_packet_boundary {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*} (s : Finset ι)
    (freq : ι → ZMod q) (a : ι → ℂ) {z : ProductLine q} (hz : ∃ p, z p = ∞) :
    productPacket hq s freq a z = 0 := by
  simp only [productPacket, product_basis_boundary hq _ hz, mul_zero, Finset.sum_const_zero]

theorem product_packet_energy {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*} (s : Finset ι)
    (freq : ι → ZMod q) (a : ι → ℂ) (hi : Set.InjOn freq (s : Set ι)) :
    (∑ z, ‖productPacket hq s freq a z‖ ^ 2) = (q : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  rw [sum_product_affine hq _ (fun z hz => by rw [product_packet_boundary _ _ _ _ hz]; norm_num)]
  simp only [product_packet_affine]
  exact packet_parseval s freq a hi

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix OnePoint

namespace BlomerPascadiResearch

abbrev ProductGL (q : ℕ) := ∀ p : q.primeFactors, GL (Fin 2) (ZMod (p : ℕ))

noncomputable def productR {q : ℕ} (g : ProductGL q) : Matrix (ProductLine q) (ProductLine q) ℂ :=
  productKernel (fun p => projectiveR (g p))

theorem productR_mul {q : ℕ} (g h : ProductGL q) : productR g * productR h = productR (fun p => h p * g p) := by
  unfold productR
  rw [product_kernel_mul (fun p => projectiveR (g p)) (fun p => projectiveR (h p))]
  simp only [projectiveR_mul]

theorem productR_adjoint {q : ℕ} (g : ProductGL q) : (productR g).conjTranspose = productR (fun p => (g p)⁻¹) := by
  simp only [productR, product_kernel_adjoint, projectiveR_adjoint]

theorem productR_trace {q : ℕ} (g : ProductGL q) :
    (productR g).trace = ∏ p, (projectiveReducedTrace (g p) : ℂ) := by
  unfold productR
  rw [product_kernel_trace (fun p => projectiveR (g p))]
  simp only [projectiveR_trace]

theorem productR_real {q : ℕ} (g : ProductGL q) : (productR g).transpose = (productR g).conjTranspose := by
  rw [productR, product_kernel_adjoint]
  ext x y
  change (∏ p, projectiveR (g p) (y p) (x p)) = ∏ p, (projectiveR (g p)).conjTranspose (x p) (y p)
  apply Finset.prod_congr rfl
  intro p _
  suffices h : (projectiveR (g p)).transpose = (projectiveR (g p)).conjTranspose from
    congrArg (fun M : Matrix _ _ ℂ => M (x p) (y p)) h
  unfold projectiveR reducedPermutation
  rw [Matrix.transpose_sub, Matrix.conjTranspose_sub, Matrix.transpose_permMatrix, Matrix.conjTranspose_permMatrix]
  congr 1
  ext i j
  simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, meanMatrix]

noncomputable def simultaneousTranslation (q : ℕ) (h : ℤ) : Matrix (ProductLine q) (ProductLine q) ℂ :=
  productR (fun p : q.primeFactors => primeTranslation (h : ZMod (p : ℕ)))

noncomputable def simultaneousInversion (q : ℕ) : Matrix (ProductLine q) (ProductLine q) ℂ :=
  productR (fun p : q.primeFactors => primeInversion (ZMod (p : ℕ)))

theorem simultaneous_translation_add (q : ℕ) (h k : ℤ) :
    simultaneousTranslation q h * simultaneousTranslation q k = simultaneousTranslation q (h + k) := by
  simp only [simultaneousTranslation, productR_mul, translation_add, Int.cast_add, add_comm]

theorem simultaneous_translation_adjoint (q : ℕ) (h : ℤ) :
    (simultaneousTranslation q h).conjTranspose = simultaneousTranslation q (-h) := by
  simp only [simultaneousTranslation, productR_adjoint, translation_neg, Int.cast_neg]

theorem simultaneous_inversion_adjoint (q : ℕ) :
    (simultaneousInversion q).conjTranspose = simultaneousInversion q := by
  simp only [simultaneousInversion, productR, product_kernel_adjoint, inversion_self_adjoint]

theorem productR_apply_basis {q : ℕ} [NeZero q] (hq : Squarefree q) (g : ProductGL q)
    (m : ZMod q) (hm : IsUnit m) :
    productR g *ᵥ productBasis hq m = fun x => productBasis hq m (fun p => g p • x p) := by
  let f (p : q.primeFactors) := affineLift (axisCharacter (crtFrequency hq m) p)
  have hmean (p : q.primeFactors) : ∑ z, f p z = 0 := (affine_lift_sum _).trans
    (axis_character_zero_mean (crtFrequency hq m) (crt_frequency_injective hq hm) p)
  change productKernel (fun p => projectiveR (g p)) *ᵥ (fun x => ∏ p, f p (x p)) = _
  rw [product_kernel_mulVec (fun p => projectiveR (g p)) f]
  funext x
  change (∏ p, (projectiveR (g p) *ᵥ f p) (x p)) = ∏ p, f p (g p • x p)
  exact Finset.prod_congr rfl (fun p _ => congrFun (projectiveR_apply (g p) (f p) (hmean p)) (x p))

theorem product_translation_basis {q : ℕ} [NeZero q] (hq : Squarefree q) (k : ℤ)
    (m : ZMod q) (hm : IsUnit m) : simultaneousTranslation q k *ᵥ productBasis hq m =
      ZMod.stdAddChar (m * (k : ZMod q)) • productBasis hq m := by
  rw [simultaneousTranslation, productR_apply_basis hq _ m hm]
  let χ := crtFrequency hq m
  have hloc (p : q.primeFactors) (z : OnePoint (ZMod (p : ℕ))) :
      affineLift (axisCharacter χ p) (primeTranslation (k : ZMod (p : ℕ)) • z) =
        axisCharacter χ p (k : ZMod (p : ℕ)) * affineLift (axisCharacter χ p) z := by
    cases z with
    | infty => simp [translation_infty, affineLift]
    | coe z => simp [translation_affine, affineLift, AddChar.map_add_eq_mul, mul_comm]
  have hfreq := factor_crt_frequency hq m (k : ZMod q)
  simp only [squarefree_crt_intCast] at hfreq
  funext z
  change (∏ p, affineLift (axisCharacter χ p) (primeTranslation (k : ZMod (p : ℕ)) • z p)) =
    ZMod.stdAddChar (m * (k : ZMod q)) * productBasis hq m z
  simp only [hloc, Finset.prod_mul_distrib, productBasis, hfreq, χ]

theorem product_packet_as_vector {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    (s : Finset ι) (freq : ι → ZMod q) (a : ι → ℂ) :
    productPacket hq s freq a = ∑ i ∈ s, a i • productBasis hq (freq i) := by
  funext z
  simp [productPacket, Finset.sum_apply]

theorem productR_apply_packet {q : ℕ} [NeZero q] (hq : Squarefree q) {ι : Type*}
    (s : Finset ι) (freq : ι → ZMod q) (a : ι → ℂ) (hu : ∀ i ∈ s, IsUnit (freq i)) (g : ProductGL q) :
    productR g *ᵥ productPacket hq s freq a = fun z => productPacket hq s freq a (fun p => g p • z p) := by
  rw [product_packet_as_vector, Matrix.mulVec_sum]
  funext x
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mulVec_smul, productR_apply_basis hq g _ (hu i hi)]
  rfl

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix OnePoint

namespace BlomerPascadiResearch

noncomputable def invertProduct {q : ℕ} (z : ProductLine q) : ProductLine q :=
  fun p => primeInversion (ZMod (p : ℕ)) • z p

theorem invert_unit_affine {q : ℕ} (hq : Squarefree q) (u : (ZMod q)ˣ) :
    invertProduct (productAffine hq (u : ZMod q)) = productAffine hq (-(↑(u⁻¹) : ZMod q)) := by
  funext p
  let e := (Pi.evalRingHom (fun p : q.primeFactors => ZMod (p : ℕ)) p).comp (squarefreeCRT hq).toRingHom
  have hu : e (u : ZMod q) ≠ 0 := (u.isUnit.map e).ne_zero
  change primeInversion (ZMod (p : ℕ)) • ((e (u : ZMod q) : ZMod (p : ℕ)) : OnePoint (ZMod (p : ℕ))) =
    ((e (-(↑(u⁻¹) : ZMod q)) : ZMod (p : ℕ)) : OnePoint (ZMod (p : ℕ)))
  rw [inversion_affine _ hu, map_neg, map_units_inv]

theorem invert_nonunit_boundary {q : ℕ} (hq : Squarefree q) (x : ZMod q) (hx : ¬ IsUnit x) :
    ∃ p, invertProduct (productAffine hq x) p = ∞ := by
  have hz : ∃ p : q.primeFactors, squarefreeCRT hq x p = 0 := by
    by_contra! hn
    apply hx
    have h : IsUnit (squarefreeCRT hq x) := Pi.isUnit_iff.mpr (fun p => isUnit_iff_ne_zero.mpr (hn p))
    exact (isUnit_map_iff (squarefreeCRT hq) x).mp h
  obtain ⟨p, hp⟩ := hz
  refine ⟨p, ?_⟩
  change primeInversion (ZMod (p : ℕ)) • ((squarefreeCRT hq x p : ZMod (p : ℕ)) : OnePoint (ZMod (p : ℕ))) = ∞
  rw [hp, inversion_zero]

/-- Exact inversion pairing on a product of projective lines, including arbitrary
squarefree composite moduli. The individual coprimality mask supplies unit frequencies. -/
theorem squarefree_frozen_projective {q : ℕ} [NeZero q] (hq : Squarefree q)
    (s t : Finset ℕ) (a b : ℕ → ℂ) (ht : ∀ n ∈ t, IsUnit (n : ZMod q)) :
    (∑ m ∈ s, ∑ n ∈ t, a m * b n * frozenKernel q m n) =
      productPacket hq s (fun m => (m : ZMod q)) a ⬝ᵥ
        (simultaneousInversion q *ᵥ productPacket hq t (fun n => -(n : ZMod q)) b) := by
  let F := productPacket hq s (fun m => (m : ZMod q)) a
  let G := productPacket hq t (fun n => -(n : ZMod q)) b
  let P (z : ProductLine q) := F z * G (invertProduct z)
  let W (x : ZMod q) := P (productAffine hq x)
  have hG : simultaneousInversion q *ᵥ G = fun z => G (invertProduct z) :=
    productR_apply_packet hq t _ b (fun n hn => (ht n hn).neg) _
  have hchart : (∑ z, P z) = ∑ x, W x := sum_product_affine hq P (by
    intro z hz
    change F z * _ = 0
    rw [show F z = 0 from product_packet_boundary hq s _ a hz, zero_mul])
  have hnon (x : ZMod q) (hx : ¬ IsUnit x) : W x = 0 := by
    change F _ * G (invertProduct (productAffine hq x)) = 0
    rw [show G _ = 0 from product_packet_boundary hq t _ b (invert_nonunit_boundary hq x hx), mul_zero]
  have hunit (u : (ZMod q)ˣ) : W u = packet s (fun m => (m : ZMod q)) a u *
      packet t (fun n => (n : ZMod q)) b (↑(u⁻¹) : ZMod q) := by
    dsimp only [W, P, F, G]
    rw [invert_unit_affine hq u, product_packet_affine, product_packet_affine]
    simp only [packet, neg_mul_neg]
  rw [frozen_as_reciprocal_packets]
  change _ = F ⬝ᵥ (simultaneousInversion q *ᵥ G)
  rw [hG]
  change _ = ∑ z, P z
  rw [hchart]
  calc
    _ = ∑ x ∈ Finset.univ.filter IsUnit, W x := by
      apply Finset.sum_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
      · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩
      · intro u _ v _ he; exact Units.ext he
      · intro x hx; exact ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _, (Finset.mem_filter.mp hx).2.unit_spec⟩
      · intro u _; exact (hunit u).symm
    _ = _ := Finset.sum_subset (Finset.filter_subset ..) fun x hx hnx =>
      hnon x (fun hu => hnx (Finset.mem_filter.mpr ⟨hx, hu⟩))

end BlomerPascadiResearch

end
