import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk042

-- FaltReducedPrimitiveAdelicMahler
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped Padic BigOperators
namespace DotFaltMumford
open DotFaltReciprocity DotFaltIncidence
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℤ) [Fact ((c:ℚ)≠0)]
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
local instance : IsDedekindDomain (CurveAffineIntegers g (c:ℚ)) := DotFaltGenusSpanning.model_affine_dedekind (2*g+1) (c:ℚ)
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem reduced_primitive_sum_local_x_height {K : Type} [NormedField K] [CharZero K] [IsAlgClosed K]
    (u v : ℚ[X]) (hu : u.Monic) (hd : u∣(((X:ℚ[X])^(2*g+1)+C (c:ℚ)))-v^2) (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C (c:ℚ)))) :
    ((normalizedFactors (primitiveAffineIdeal g (c:ℚ) u v)).map
      (actualLocalXOrbitHeight (K:=K) (g:=g) (c:=(c:ℚ)))).sum =
        (((u.map (Rat.castHom K)).roots).map (fun a => Real.log (max 1 ‖a‖))).sum := by
  have h := reduced_primitive_actual_orbit_packing (K:=K) g (c:ℚ) u v hu hd hc
  have hh := congrArg (fun T : Multiset (K × K) =>
    (T.map (fun a => Real.log (max 1 ‖a.1‖))).sum) h
  simp only [Multiset.map_bind,Multiset.sum_bind,Multiset.map_map,Function.comp_apply] at hh
  exact hh.symm
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem reduced_primitive_effective_x_height_mahler (u v : ℚ[X]) (hu : u.Monic)
    (hd : u∣(((X:ℚ[X])^(2*g+1)+C (c:ℚ)))-v^2) (hc : IsCoprime u (((X:ℚ[X])^(2*g+1)+C (c:ℚ)))) :
    actualEffectiveXOrbitHeight g c (primitiveAffineIdeal g (c:ℚ) u v) =
      Real.log (((primitiveRationalLift u).map (Int.castRingHom ℂ)).mahlerMeasure) := by
  classical
  let T := normalizedFactors (primitiveAffineIdeal g (c:ℚ) u v)
  have hExists (P : Ideal (CurveAffineIntegers g (c:ℚ))) (hp : P∈T.toFinset) :
      ∃ S : Finset ℕ,Function.support (fun p => actualFiniteXOrbitHeight p P)⊆↑S :=
    actual_finite_x_orbit_support c P (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp hp))
  let Sp (P : Ideal (CurveAffineIntegers g (c:ℚ))) := if hp : P∈T.toFinset then (hExists P hp).choose else ∅
  let U := T.toFinset.biUnion Sp
  let S := U∪(primitiveRationalLift u).leadingCoeff.natAbs.factorization.support
  have hs (P : Ideal (CurveAffineIntegers g (c:ℚ))) (hp : P∈T) :
      Function.support (fun p => actualFiniteXOrbitHeight p P)⊆↑S := by
    intro n hn
    have hp' := Multiset.mem_toFinset.mpr hp
    have hsp : n∈Sp P := by
      simpa only [Sp,dif_pos hp'] using Finset.mem_coe.mp ((hExists P hp').choose_spec hn)
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P,hp',hsp⟩)
  have hA : (T.map (actualLocalXOrbitHeight (K:=ℂ) (g:=g) (c:=(c:ℚ)))).sum =
      Real.log ((u.map (Rat.castHom ℂ)).mahlerMeasure) := by
    rw [reduced_primitive_sum_local_x_height g c u v hu hd hc,monic_split_mahler_root_height _ (hu.map _),
      log_multiset_product_of_pos _ _ (fun x _ => zero_lt_one.trans_le (le_max_left _ _))]
  have hF (p : ℕ) : (T.map (fun q => actualFiniteXOrbitHeight p q)).sum=rationalSupportFiniteGaussLog u p := by
    by_cases hp : p.Prime
    · letI : Fact p.Prime := ⟨hp⟩
      have he (q : Ideal (CurveAffineIntegers g (c:ℚ))) : actualFiniteXOrbitHeight p q=actualLocalXOrbitHeight (K:=PadicAlgCl p) q := by
        rw [actualFiniteXOrbitHeight,dif_pos hp]
      simp only [he,rationalSupportFiniteGaussLog,dif_pos hp]
      rw [reduced_primitive_sum_local_x_height g c u v hu hd hc,
        monic_split_gauss_root_height (PadicAlgCl.isNonarchimedean p) _ (hu.map _) (IsAlgClosed.splits _),
        log_multiset_product_of_pos _ _ (fun x _ => zero_lt_one.trans_le (le_max_left _ _))]
    · have he (q : Ideal (CurveAffineIntegers g (c:ℚ))) : actualFiniteXOrbitHeight p q=0 := by simp [actualFiniteXOrbitHeight,hp]
      simp only [he,rationalSupportFiniteGaussLog,dif_neg hp]
      exact multiset_sum_map_zero_of_each _ _ (fun _ _ => rfl)
  unfold actualEffectiveXOrbitHeight actualAdelicXOrbitHeight
  simp only [Multiset.sum_map_add]
  change _+((T.map (fun q => ∑ᶠ p,actualFiniteXOrbitHeight p q)).sum)=_
  have he : (T.map (fun q => ∑ᶠ p,actualFiniteXOrbitHeight p q)).sum =
      (T.map (fun q => ∑ p∈S,actualFiniteXOrbitHeight p q)).sum := by
    congr 1
    exact Multiset.map_congr rfl (fun q hq => finsum_eq_sum_of_support_subset _ (hs q hq))
  rw [he,←multiset_finite_prime_sum_comm,hA]
  simp only [hF]
  exact (monic_support_total_gauss_mahler u hu S (fun p hp => Finset.mem_union_right _ hp)).symm
end DotFaltMumford
end

-- FaltActualClassMahlerNorthcott
section
open Polynomial
open scoped NNReal
noncomputable section
namespace DotFaltMumford
variable (g : ℕ) [Fact (Odd (2*g+1))] (c : ℚ) (hc : c ≠ 0)
theorem actual_class_support_mahler_northcott (B : ℝ≥0) :
    {γ : ClassGroup (CurveAffineIntegers g c) |
      ((primitiveRationalLift (classSupport g c hc γ)).map
        (Int.castRingHom ℂ)).mahlerMeasure ≤ B}.Finite := by
  refine (finite_classes_of_finite_supports g c hc _
    (finite_monic_rational_support_mahler_le g B)).subset ?_
  intro γ hγ
  exact ⟨classSupport_monic g c hc γ,classSupport_natDegree g c hc γ,hγ⟩
theorem class_northcott_of_support_mahler_bound
    (H : ClassGroup (CurveAffineIntegers g c) → ℝ)
    (hBound : ∀ a : ℝ, ∃ B : ℝ≥0, ∀ γ, H γ ≤ a →
      ((primitiveRationalLift (classSupport g c hc γ)).map
        (Int.castRingHom ℂ)).mahlerMeasure ≤ B) (a : ℝ) :
    {γ : ClassGroup (CurveAffineIntegers g c) | H γ ≤ a}.Finite := by
  obtain ⟨B,hB⟩ := hBound a
  exact (actual_class_support_mahler_northcott g c hc B).subset
    (fun γ hγ => hB γ hγ)
end DotFaltMumford
end
end

-- FaltPairingFiniteTranslates
section
open scoped BigOperators Pointwise
namespace DotFaltGraphHomogenize
variable {G : Type*} [AddCommGroup G]
theorem graph_pairing_psd_of_finite_translates
    (B : G →+ G →+ ℝ) (hsym : ∀ x y, B x y=B y x)
    (T : Finset G) (S : Set G) (C : ℝ) (hC : 0≤C)
    (hcover : ∀ x : G, ∃ r ∈ T, x-r∈S)
    (hlower : ∀ x∈S, -C≤B x x) :
    ∀ x, 0≤B x x := by
  classical
  intro x
  by_contra! hneg
  let D := ∑ r ∈ T, |B x r|
  let E := ∑ r ∈ T, |B r r|
  have hD : 0≤D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hE : 0≤E := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let W := 2*D+E+C+1
  have hW : 0<W := by dsimp [W]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (W/(-B x x)))
  have hn1 : 1≤(n:ℝ) := (le_max_left _ _).trans hn.le
  have hnW : W < (n:ℝ)*(-B x x) :=
    (div_lt_iff₀ (neg_pos.mpr hneg)).mp ((le_max_right _ _).trans_lt hn)
  obtain ⟨r,hr,hrS⟩ := hcover (n • x)
  have hrD : |B x r|≤D := Finset.single_le_sum (fun r _ => abs_nonneg (B x r)) hr
  have hrE : |B r r|≤E := Finset.single_le_sum (fun r _ => abs_nonneg (B r r)) hr
  have hbd : B (n • x-r) (n • x-r) =
      (n:ℝ)^2*B x x-2*(n:ℝ)*B x r+B r r := by
    simp only [map_sub,AddMonoidHom.sub_apply,map_nsmul,AddMonoidHom.nsmul_apply,nsmul_eq_mul,map_sub,hsym r x]
    ring
  have hm := hlower (n • x-r) hrS
  rw [hbd] at hm
  have H₁ : -(B x r)≤D := (neg_le_abs _).trans hrD
  have H₂ : B r r≤E := (le_abs_self _).trans hrE
  have hmul := mul_lt_mul_of_pos_left hnW (show 0<(n:ℝ) by linarith)
  have hlin := mul_le_mul_of_nonneg_left H₁ (show 0≤2*(n:ℝ) by positivity)
  have hplus := mul_le_mul_of_nonneg_right hn1 (show 0≤E+C by positivity)
  dsimp only [W] at hmul
  nlinarith only [hm,H₂,hmul,hlin,hplus,hn1]
theorem graph_pairing_northcott_of_finite_translates
    (B : G →+ G →+ ℝ) (T : Finset G) (S : Set G)
    (hpsd : ∀ x,0≤B x x)
    (hcover : ∀ x : G, ∃ r ∈ T, x-r∈S)
    (hNorth : ∀ R : ℝ, {x ∈ S | B x x≤R}.Finite) :
    ∀ R : ℝ, {x : G | B x x≤R}.Finite := by
  classical
  intro R
  let E := ∑ r ∈ T, B r r
  let S₀ := {x ∈ S | B x x≤2*R+2*E}
  have hFin : S₀.Finite := hNorth _
  have hSum : ((↑T : Set G) + S₀).Finite := T.finite_toSet.add hFin
  apply hSum.subset
  intro x hx
  obtain ⟨r,hr,hrS⟩ := hcover x
  have hrE : B r r≤E := Finset.single_le_sum (fun r _ => hpsd r) hr
  have hpar : B (x-r) (x-r)+B (x+r) (x+r)=2*B x x+2*B r r := by
    simp only [map_sub,map_add,AddMonoidHom.sub_apply,AddMonoidHom.add_apply]
    ring
  have hm : x-r∈S₀ := by
    refine ⟨hrS,?_⟩
    have h0 := hpsd (x+r)
    change B x x≤R at hx
    linarith only [hpar,h0,hx,hrE]
  refine ⟨r,hr,x-r,hm,?_⟩
  abel
end DotFaltGraphHomogenize
end

-- FaltMordellWeilHeightDescent
section
namespace DotFaltMordellWeil
theorem finite_generators_of_bounded_doubling_descent
    {G : Type*} [AddCommGroup G] (H : G → ℝ) (C D R : ℝ)
    (hH : ∀ x, 0 ≤ H x) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hNorthcott : ∀ B : ℝ, { x : G | H x ≤ B }.Finite)
    (hrep : ∀ x : G, ∃ r y : G, x = r + (y+y) ∧ H r ≤ R)
    (hdbl : ∀ y : G, 4*H y ≤ H (y+y)+D)
    (hpar : ∀ x r : G, H (x-r)+H (x+r) ≤ 2*H x+2*H r+C) :
    ∃ s : Finset G, AddSubgroup.closure (↑s : Set G) = ⊤ := by
  classical
  let B : ℝ := R + C + D + 2
  let S := { x : G | H x ≤ B }
  let s := (hNorthcott B).toFinset
  have hs : (↑s : Set G) = S := Set.Finite.coe_toFinset _
  let M := AddSubgroup.closure (↑s : Set G)
  have hbase (x : G) (hx : H x ≤ B) : x ∈ M := by
    apply AddSubgroup.subset_closure
    rw [hs]
    exact hx
  have aux (n : ℕ) : ∀ x : G, H x ≤ B+(n:ℝ) → x ∈ M := by
    induction n with
    | zero =>
      intro x hx
      exact hbase x (by simpa using hx)
    | succ n ih =>
      intro x hx
      obtain ⟨r,y,hr,hrH⟩ := hrep x
      have hrM : r ∈ M := hbase r (hrH.trans (by dsimp [B]; linarith))
      have hsx : x-r = y+y := by rw [hr]; abel
      have h := hpar x r
      rw [hsx] at h
      have hyH : H y ≤ B+(n:ℝ) := by
        push_cast at hx
        dsimp [B] at hx ⊢
        linarith only [hdbl y,h,hH (x+r),hrH,hx,hC,hD,hR,
          show (0:ℝ) ≤ n by positivity]
      rw [hr]
      exact M.add_mem hrM (M.add_mem (ih y hyH) (ih y hyH))
  refine ⟨s,top_unique ?_⟩
  intro x _
  obtain ⟨n,hn⟩ := exists_nat_gt (H x-B)
  exact aux n x (by linarith)
theorem finite_generators_of_quadratic_comparison
    {G : Type*} [AddCommGroup G] (H Q : G → ℝ) (E R : ℝ)
    (hH : ∀ x, 0 ≤ H x) (hE : 0 ≤ E) (hR : 0 ≤ R)
    (hNorthcott : ∀ B : ℝ, { x : G | H x ≤ B }.Finite)
    (hrep : ∀ x : G, ∃ r y : G, x = r + (y+y) ∧ H r ≤ R)
    (hQ : ∀ x, |H x-Q x| ≤ E)
    (hdbl : ∀ y : G, Q (y+y) = 4*Q y)
    (hpar : ∀ x r : G, Q (x-r)+Q (x+r) = 2*Q x+2*Q r) :
    ∃ s : Finset G, AddSubgroup.closure (↑s : Set G) = ⊤ := by
  apply finite_generators_of_bounded_doubling_descent H (6*E) (5*E) R
    hH (by positivity) (by positivity) hR hNorthcott hrep
  · intro y
    have h₁ := abs_le.mp (hQ y)
    have h₂ := abs_le.mp (hQ (y+y))
    linarith only [h₁.2,h₂.1,hdbl y]
  · intro x r
    have h₁ := abs_le.mp (hQ x)
    have h₂ := abs_le.mp (hQ r)
    have h₃ := abs_le.mp (hQ (x-r))
    have h₄ := abs_le.mp (hQ (x+r))
    linarith only [h₁.1,h₂.1,h₃.2,h₄.2,hpar x r]
end DotFaltMordellWeil
end

-- FaltSupportDifferenceLocalParity
section
open scoped BigOperators
namespace DotFaltMumford
theorem integral_support_difference_even
    {R F k : Type*} [CommRing R] [Field F] [Field k]
    (i : R →+* F) (hi : Function.Injective i) (ε : R →+* k) (ν : F → ℤ)
    (hunit : ∀ z : R, ε z ≠ 0 → ν (i z) = 0)
    (νmul : ∀ a b : F, a ≠ 0 → b ≠ 0 → ν (a*b) = ν a+ν b)
    (νpow : ∀ a : F, ∀ n : ℕ, ν (a^n) = (n:ℤ)*ν a)
    (d : ℕ) (c γ : F) (α β : R)
    (hα : (i α)^d+c = 0) (hβ : γ^2=(i β)^d+c)
    (hβne : i α ≠ i β)
    (hgood : (d:k)*(ε α)^(d-1) ≠ 0) :
    Even (ν (i α-i β)) := by
  by_cases h : ε (α-β) = 0
  · have hres : ε α = ε β := by
      rwa [map_sub,sub_eq_zero] at h
    let q : R := ∑ l ∈ Finset.range d, α^l*β^(d-1-l)
    have hqmod : ε q = (d:k)*(ε α)^(d-1) := by
      unfold q
      simp only [map_sum,map_mul,map_pow,← hres]
      exact geom_sum₂_self (ε α) d
    have hq0 : ε q ≠ 0 := hqmod ▸ hgood
    have hq : ν (i q) = 0 := hunit q hq0
    have hfactor : q*(α-β) = α^d-β^d := geom_sum₂_mul α β d
    have hfactorF : i q*(i α-i β) = (i α)^d-(i β)^d := by
      simpa only [map_mul,map_sub,map_pow] using congrArg i hfactor
    have hsq : (i α-i β)*i q = -(γ^2) := by rw [mul_comm,hfactorF]; linear_combination hα+hβ
    have hδ : i α-i β ≠ 0 := sub_ne_zero.mpr hβne
    have hiq : i q ≠ 0 := by
      intro hz
      have hz' : q = 0 := hi (hz.trans (map_zero i).symm)
      exact hq0 (by simp [hz'])
    have hγ : γ ≠ 0 := by
      intro hz
      exact mul_ne_zero hδ hiq (by simpa [hz] using hsq)
    have hneg : ν (-(γ^2)) = 2*ν γ := by
      have hminus : ν (i (-1:R)) = 0 := hunit _ (by simp)
      rw [map_neg,map_one] at hminus
      rw [show -(γ^2) = (-1:F)*(γ^2) by ring,
        νmul _ _ (by simp) (pow_ne_zero _ hγ),hminus,zero_add,νpow]
      norm_num
    have hh := congrArg ν hsq
    rw [νmul _ _ hδ hiq,hq,add_zero,hneg] at hh
    exact ⟨ν γ,by omega⟩
  · rw [← map_sub,hunit _ h]
    exact ⟨0,by simp⟩
theorem support_difference_even_at_good_residue
    {R F k : Type*} [CommRing R] [Field F] [Field k]
    (i : R →+* F) (hi : Function.Injective i) (ε : R →+* k) (ν : F → ℤ)
    (hunit : ∀ z : R, ε z ≠ 0 → ν (i z) = 0)
    (νzero : ν 0 = 0) (νneg : ∀ a, ν (-a) = ν a)
    (νmul : ∀ a b : F, a ≠ 0 → b ≠ 0 → ν (a*b) = ν a+ν b)
    (νpow : ∀ a : F, ∀ n : ℕ, ν (a^n) = (n:ℤ)*ν a)
    (νadd : ∀ a b, a ≠ 0 → b ≠ 0 → ν a < ν b → ν (a+b) = ν a)
    (d : ℕ) (hd : Odd d) (c β γ : F) (α : R)
    (hc : 0 ≤ ν c) (hαint : 0 ≤ ν (i α))
    (hβcases : (∃ b : R, i b = β) ∨ ν β < 0)
    (hα : (i α)^d+c = 0) (hβ : γ^2=β^d+c) (hβne : i α ≠ β)
    (hgood : (d:k)*(ε α)^(d-1) ≠ 0) :
    Even (ν (i α-β)) := by
  rcases hβcases with ⟨b,rfl⟩ | hn
  · exact integral_support_difference_even i hi ε ν hunit νmul νpow d c γ α b
      hα hβ hβne hgood
  · exact nonintegral_support_difference_even ν νzero νneg νpow νadd d hd c
      (i α) β γ hc hαint hn hβ
end DotFaltMumford
end

-- FaltAmbientGoodPrimeSupportParity
section
open scoped WithZero
open IsDedekindDomain DotFaltPointwiseDescent
namespace DotFaltMumford
noncomputable section
variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
theorem support_difference_parity_in_ambient_fraction_ring
    (p : HeightOneSpectrum R)
    (hord : ∀ x : K, x ≠ 0 →
      p.valuation K x = WithZero.exp (-ambientFieldOrder p x))
    (hzero : ambientFieldOrder p (0 : K) = 0)
    (hneg : ∀ a : K, ambientFieldOrder p (-a) = ambientFieldOrder p a)
    (hpow : ∀ (a : K) (n : ℕ), ambientFieldOrder p (a^n) = (n:ℤ)*ambientFieldOrder p a)
    (hadd : ∀ (a b : K), a ≠ 0 → b ≠ 0 → ambientFieldOrder p a < ambientFieldOrder p b →
      ambientFieldOrder p (a+b) = ambientFieldOrder p a)
    (d : ℕ) (hd : Odd d) (c : ℤ) (α : R) (β y : K)
    (hdp : (d : R) ∉ p.asIdeal) (hcp : (c : R) ∉ p.asIdeal)
    (hα : (algebraMap R K α)^d+(c : K)=0)
    (hβ : y^2=β^d+(c : K))
    (hne : algebraMap R K α ≠ β) :
    Even (ambientFieldOrder p (algebraMap R K α-β)) := by
  let v := p.valuation K
  let A := v.valuationSubring
  let j : A →+* K := A.subtype
  let k := IsLocalRing.ResidueField A
  let ε : A →+* k := IsLocalRing.residue A
  let α' : A := ⟨algebraMap R K α,p.valuation_le_one α⟩
  have hj : Function.Injective j := Subtype.val_injective
  have hnonnegative (x : K) (hx : v x ≤ 1) : 0 ≤ ambientFieldOrder p x := by
    by_cases h : x=0
    · rw [h,hzero]
    · change p.valuation K x ≤ 1 at hx
      rw [hord x h,WithZero.exp_le_one_iff] at hx
      omega
  have hεunit (x : A) (hx : ε x ≠ 0) : ambientFieldOrder p (j x) = 0 := by
    have hnot : ¬ v (j x) < 1 := by
      intro h
      exact hx ((IsLocalRing.residue_eq_zero_iff x).mpr ((v.mem_maximalIdeal_iff).mpr h))
    have hle : v (j x) ≤ 1 := x.property
    have he : v (j x) = 1 := le_antisymm hle (le_of_not_gt hnot)
    have hn : j x ≠ 0 := by intro h; rw [h,map_zero] at he; exact zero_ne_one he
    have hh : WithZero.exp (-ambientFieldOrder p (j x)) = (1 : ℤᵐ⁰) := (hord (j x) hn).symm.trans he
    have h₁ := WithZero.exp_le_one_iff.mp hh.le
    have h₂ := WithZero.one_le_exp_iff.mp hh.ge
    omega
  have hres_nat : (d : k) ≠ 0 := by
    intro H
    have Hz : ε (d : A) = 0 := (map_natCast ε d).trans H
    have hm := (v.mem_maximalIdeal_iff).mp ((IsLocalRing.residue_eq_zero_iff (d : A)).mp Hz)
    have hv : v (algebraMap R K (d : R)) < 1 := by
      rw [map_natCast]
      simpa only [show (↑(d : A) : K) = (d : K) from map_natCast j d] using hm
    exact hdp ((p.valuation_lt_one_iff_mem (K := K) (d : R)).mp hv)
  have hres_int : (c : k) ≠ 0 := by
    intro H
    have Hz : ε (c : A) = 0 := (map_intCast ε c).trans H
    have hm := (v.mem_maximalIdeal_iff).mp ((IsLocalRing.residue_eq_zero_iff (c : A)).mp Hz)
    have hv : v (algebraMap R K (c : R)) < 1 := by
      rw [map_intCast]
      simpa only [show (↑(c : A) : K) = (c : K) from map_intCast j c] using hm
    exact hcp ((p.valuation_lt_one_iff_mem (K := K) (c : R)).mp hv)
  have hαres : ε α' ≠ 0 := by
    intro H
    have hh : α'^d+(c:A)=0 := by
      apply hj
      rw [map_add,map_pow,map_intCast,map_zero]
      change (algebraMap R K α)^d+(c:K)=0
      exact hα
    have hm := congrArg ε hh
    simp only [map_add,map_pow,map_intCast,map_zero,H,
      zero_pow (by obtain ⟨l,hl⟩ := hd; omega : d ≠ 0),zero_add] at hm
    exact hres_int hm
  have hcases : (∃ b : A, j b=β) ∨ ambientFieldOrder p β < 0 := by
    by_cases H : v β ≤ 1
    · exact Or.inl ⟨⟨β,H⟩,rfl⟩
    · right
      have hn : β ≠ 0 := by intro e; exact H (by simp [e])
      change ¬ p.valuation K β ≤ 1 at H
      rw [hord β hn,WithZero.exp_le_one_iff] at H
      omega
  have hcv : v (c:K) ≤ 1 := by
    simpa only [map_intCast] using p.valuation_le_one (K := K) (c:R)
  exact support_difference_even_at_good_residue j hj ε (ambientFieldOrder p) hεunit hzero hneg
    (ambientFieldOrder_mul p) hpow hadd d hd c β y α' (hnonnegative c hcv)
    (hnonnegative (j α') α'.property) hcases hα hβ hne (mul_ne_zero hres_nat (pow_ne_zero _ hαres))
theorem ambient_good_prime_support_parity (p : HeightOneSpectrum R)
    (d : ℕ) (hd : Odd d) (c : ℤ) (α : R) (β y : K)
    (hdp : (d:R) ∉ p.asIdeal) (hcp : (c:R) ∉ p.asIdeal)
    (hα : (algebraMap R K α)^d+(c:K)=0) (hβ : y^2=β^d+(c:K))
    (hne : algebraMap R K α ≠ β) :
    Even (ambientFieldOrder p (algebraMap R K α-β)) :=
  support_difference_parity_in_ambient_fraction_ring p
    (valuation_eq_exp_neg_ambientFieldOrder p) (ambientFieldOrder_zero p)
    (ambientFieldOrder_neg p) (ambientFieldOrder_pow_all p)
    (fun a b ha hb hlt => (ambientFieldOrder_add_of_lt p a b ha hb hlt).2)
    d hd c α β y hdp hcp hα hβ hne
end
end DotFaltMumford
end

-- FaltSupportRootNumberFieldDraft
section
open Polynomial IsDedekindDomain
open scoped NumberField
namespace DotFaltMumford
section Contraction
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
theorem intCast_not_mem_of_contraction (P : Ideal (𝓞 L)) (Q : Ideal (𝓞 K))
    (hP : P.comap (algebraMap (𝓞 K) (𝓞 L)) = Q) (a : ℤ)
    (ha : (a : 𝓞 K) ∉ Q) : (a : 𝓞 L) ∉ P := by
  intro h
  apply ha
  rw [← hP]
  exact Ideal.mem_comap.mpr (by simpa only [map_intCast] using h)
end Contraction
section SupportField
variable {K : Type*} [Field K] [NumberField K]
variable (p : K[X]) [Fact (Irreducible p)]
instance supportRootNumberField : NumberField (AdjoinRoot p) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap K (AdjoinRoot p)).injective
  to_finiteDimensional := by
    letI : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis
      (Fact.out : Irreducible p).ne_zero).finite
    exact FiniteDimensional.trans ℚ K (AdjoinRoot p)
theorem supportRoot_coeff_tower : IsScalarTower ℚ K (AdjoinRoot p) :=
  inferInstance
theorem supportRoot_aeval_eq_zero {u : K[X]} (hpu : p ∣ u) :
    aeval (AdjoinRoot.root p) u = 0 := by
  obtain ⟨q,hq⟩ := hpu
  rw [hq,map_mul,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self,zero_mul]
theorem supportRoot_good_prime (P : HeightOneSpectrum (𝓞 (AdjoinRoot p)))
    (d : ℕ) (c : ℤ)
    (hd : (d : 𝓞 K) ∉ (contractHeightOne (R := 𝓞 K) P).asIdeal)
    (hc : (c : 𝓞 K) ∉ (contractHeightOne (R := 𝓞 K) P).asIdeal) :
    (d : 𝓞 (AdjoinRoot p)) ∉ P.asIdeal ∧
      (c : 𝓞 (AdjoinRoot p)) ∉ P.asIdeal := by
  let Q := (contractHeightOne (R := 𝓞 K) P).asIdeal
  have hP : P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 (AdjoinRoot p))) = Q := rfl
  constructor
  · have h := intCast_not_mem_of_contraction P.asIdeal Q hP (d : ℤ)
      (by simpa only [Int.cast_natCast] using hd)
    simpa only [Int.cast_natCast] using h
  · exact intCast_not_mem_of_contraction P.asIdeal Q hP c hc
end SupportField
end DotFaltMumford
end

-- FaltMumfordSupportNormProduct
section
open Polynomial UniqueFactorizationMonoid
noncomputable section
namespace DotFaltMumford
variable {K : Type*} [Field K] [DecidableEq K]
theorem support_factor_point (u f v p : K[X]) (hu : u.Monic)
    (hdiv : u ∣ f-v^2) (hp : p ∈ normalizedFactors u) :
    Irreducible p ∧ p.Monic ∧
      (AdjoinRoot.mk p v)^2 = aeval (AdjoinRoot.root p) f := by
  classical
  obtain ⟨hirr,hmon,hpu⟩ := (Polynomial.mem_normalizedFactors_iff hu.ne_zero).mp hp
  have hquot : AdjoinRoot.mk p (f-v^2) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (dvd_trans hpu hdiv)
  rw [map_sub,map_pow,sub_eq_zero] at hquot
  exact ⟨hirr,hmon,by rw [AdjoinRoot.aeval_eq]; exact hquot.symm⟩
theorem support_eval_eq_prod_norm (u : K[X]) (hu : u.Monic) (α : K) :
    u.eval α = ((normalizedFactors u).map (fun p =>
      Algebra.norm K (algebraMap K (AdjoinRoot p) α - AdjoinRoot.root p))).prod := by
  classical
  have hp : (normalizedFactors u).prod = u :=
    (prod_normalizedFactors_eq hu.ne_zero).trans hu.normalize_eq_self
  calc
    u.eval α = ((normalizedFactors u).map (fun p => p.eval α)).prod := by
      exact (congrArg (fun q : K[X] => q.eval α) hp.symm).trans
        (map_multiset_prod (Polynomial.evalRingHom α) (normalizedFactors u))
    _ = _ := by
      congr 1
      apply Multiset.map_congr rfl
      intro p hm
      exact (norm_sub_adjoinRoot_eq_eval p
        ((Polynomial.mem_normalizedFactors_iff hu.ne_zero).mp hm).2.1 α).symm
theorem support_factor_eval_ne_zero (u p : K[X]) (hu : u.Monic)
    (hp : p ∈ normalizedFactors u) (α : K) (ha : u.eval α ≠ 0) :
    p.eval α ≠ 0 := by
  intro h
  obtain ⟨q,hq⟩ := dvd_of_mem_normalizedFactors hp
  exact ha (by rw [hq,eval_mul,h,zero_mul])
end DotFaltMumford
end
end

-- FaltActualSupportEvaluationParity
section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
open scoped NumberField nonZeroDivisors
open scoped Classical
namespace DotFaltMumford
noncomputable section
noncomputable local instance fractionRingLiftForProofFaltActualSupportEvaluationParity {A K : Type*} [CommRing A] [Field K] [Algebra A K] [FaithfulSMul A K] : Algebra (FractionRing A) K := FractionRing.liftAlgebra A K
variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]
theorem support_factor_eval_ambient_even
    (d : ℕ) (hd : Odd d) (c : ℤ) (u v p : K[X]) (hu : u.Monic)
    (hdiv : u ∣ (X^d + C (c : K))-v^2) (hp : p ∈ normalizedFactors u)
    (α : 𝓞 K) (hα : (α : K)^d+(c:K)=0) (hue : u.eval (α : K) ≠ 0)
    (P : HeightOneSpectrum (𝓞 K))
    (hdp : (d : 𝓞 K) ∉ P.asIdeal) (hcp : (c : 𝓞 K) ∉ P.asIdeal) :
    Even (ambientFieldOrder P (p.eval (α : K))) := by
  obtain ⟨hirr,hpm,hβpoly⟩ := support_factor_point u (X^d+C (c:K)) v p hu hdiv hp
  letI : Fact (Irreducible p) := ⟨hirr⟩
  let L := AdjoinRoot p
  letI : FiniteDimensional K L := (AdjoinRoot.powerBasis hpm.ne_zero).finite
  let β : L := AdjoinRoot.root p
  let y : L := AdjoinRoot.mk p v
  have hβ : y^2=β^d+(c:L) := by
    simpa only [map_add,map_pow,aeval_X,aeval_C,map_intCast] using hβpoly
  let αL : 𝓞 L := algebraMap (𝓞 K) (𝓞 L) α
  have hαL : algebraMap (𝓞 L) L αL = algebraMap K L (α : K) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 K) K L]
  have heq : (algebraMap (𝓞 L) L αL)^d+(c:L)=0 := by
    rw [hαL]
    simpa only [map_add,map_pow,map_intCast,map_zero] using congrArg (algebraMap K L) hα
  let z : L := algebraMap K L (α : K)-β
  have hnorm : Algebra.norm K z=p.eval (α : K) := norm_sub_adjoinRoot_eq_eval p hpm (α : K)
  have hn : p.eval (α : K) ≠ 0 := support_factor_eval_ne_zero u p hu hp _ hue
  have hz : z ≠ 0 := by
    intro e
    apply hn
    rw [← hnorm,e,Algebra.norm_zero]
  obtain ⟨a,b,hb,hzratio⟩ := IsFractionRing.div_surjective (𝓞 L) z
  have hb₀ : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by intro e; exact hz (by rw [← hzratio,e,map_zero,zero_div])
  have hpar (Q : HeightOneSpectrum (𝓞 L)) (hQ : contractHeightOne (R := 𝓞 K) Q = P) :
      Even (ambientFieldOrder Q ((algebraMap (𝓞 L) L a)/(algebraMap (𝓞 L) L b))) := by
    obtain ⟨hdQ,hcQ⟩ := supportRoot_good_prime p Q d c (by rwa [hQ]) (by rwa [hQ])
    have hne : algebraMap (𝓞 L) L αL ≠ β := by
      rw [hαL]
      exact sub_ne_zero.mp hz
    have hnow := ambient_good_prime_support_parity Q d hd c αL β y hdQ hcQ heq hβ hne
    rw [hαL] at hnow
    exact hzratio.symm ▸ hnow
  have H := ambientFieldOrder_norm_ratio_even (R := 𝓞 K) (S := 𝓞 L)
    (K := K) (L := L) P a b ha hb₀ hpar
  rw [hzratio,hnorm] at H
  exact H
theorem ambient_even_order_multiset_product {I : Type*} (s : Multiset I) (f : I → K)
    (P : HeightOneSpectrum (𝓞 K))
    (hne : ∀ i ∈ s, f i ≠ 0) (hpar : ∀ i ∈ s, Even (ambientFieldOrder P (f i))) :
    Even (ambientFieldOrder P (s.map f).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    change Even (ambientFieldOrder P (1:K))
    have h₁ : ambientFieldOrder P (1:K) = 0 := by
      unfold ambientFieldOrder
      rw [map_one,FractionalIdeal.count_one]
    rw [h₁]
    exact ⟨0,rfl⟩
  | cons a t ih =>
    have ha := hne a (Multiset.mem_cons_self _ _)
    have hn : (t.map f).prod ≠ 0 := by
      apply Multiset.prod_ne_zero
      intro hx
      obtain ⟨i,hi,hi0⟩ := Multiset.mem_map.mp hx
      exact hne i (Multiset.mem_cons_of_mem hi) hi0
    have ht := ih (fun i hi => hne i (Multiset.mem_cons_of_mem hi))
      (fun i hi => hpar i (Multiset.mem_cons_of_mem hi))
    rw [Multiset.map_cons,Multiset.prod_cons,ambientFieldOrder_mul P _ _ ha hn]
    exact (hpar a (Multiset.mem_cons_self _ _)).add ht
theorem support_eval_ambient_even
    (d : ℕ) (hd : Odd d) (c : ℤ) (u v : K[X]) (hu : u.Monic)
    (hdiv : u ∣ (X^d + C (c : K))-v^2)
    (α : 𝓞 K) (hα : (α : K)^d+(c:K)=0) (hue : u.eval (α : K) ≠ 0)
    (P : HeightOneSpectrum (𝓞 K))
    (hdp : (d : 𝓞 K) ∉ P.asIdeal) (hcp : (c : 𝓞 K) ∉ P.asIdeal) :
    Even (ambientFieldOrder P (u.eval (α : K))) := by
  have hprod : (normalizedFactors u).prod = u :=
    (prod_normalizedFactors_eq hu.ne_zero).trans hu.normalize_eq_self
  have heq : u.eval (α : K) = ((normalizedFactors u).map (fun p => p.eval (α : K))).prod :=
    (congrArg (fun P : K[X] => P.eval (α : K)) hprod.symm).trans
      (map_multiset_prod (Polynomial.evalRingHom (α : K)) (normalizedFactors u))
  rw [heq]
  apply ambient_even_order_multiset_product
  · intro p hp
    exact support_factor_eval_ne_zero u p hu hp _ hue
  · intro p hp
    exact support_factor_eval_ambient_even d hd c u v p hu hdiv hp α hα hue P hdp hcp
end
end DotFaltMumford
end

-- FaltEtaleFactorCRTDraft
section
open Polynomial UniqueFactorizationMonoid
namespace DotFaltEtale
noncomputable section
noncomputable def factors (f : ℚ[X]) : Finset ℚ[X] := by
  classical
  exact (normalizedFactors f).toFinset
abbrev Factor (f : ℚ[X]) := ↥(factors f)
theorem factor_spec {f : ℚ[X]} (hf : f ≠ 0) (i : Factor f) :
    Irreducible i.val ∧ i.val.Monic ∧ i.val ∣ f := by
  classical
  exact (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp i.property)
instance factor_irreducible {f : ℚ[X]} [h : Fact (f ≠ 0)] (i : Factor f) :
    Fact (Irreducible i.val) :=
  ⟨(factor_spec h.out i).1⟩
instance factor_numberField {f : ℚ[X]} [h : Fact (f ≠ 0)] (i : Factor f) :
    NumberField (AdjoinRoot i.val) := by
  letI : CharZero (AdjoinRoot i.val) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot i.val)).injective
  letI : Module.Finite ℚ (AdjoinRoot i.val) :=
    (factor_spec h.out i).2.1.finite_adjoinRoot
  exact ⟨⟩
theorem factor_product {f : ℚ[X]} (hf : f.Monic) (hs : Squarefree f) :
    (∏ i : Factor f, i.val) = f := by
  classical
  have hd := (squarefree_iff_nodup_normalizedFactors hf.ne_zero).mp hs
  change (∏ i : (normalizedFactors f).toFinset, (fun x : ℚ[X] => x) i.val) = f
  rw [Finset.prod_coe_sort _ (fun x : ℚ[X] => x)]
  change (((normalizedFactors f).toFinset.val.map id).prod) = f
  rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hd]
  exact (prod_normalizedFactors_eq hf.ne_zero).trans hf.normalize_eq_self
abbrev factorIdeal {f : ℚ[X]} (i : Factor f) : Ideal ℚ[X] := Ideal.span {i.val}
theorem factorIdeal_pairwise {f : ℚ[X]} (h0 : f ≠ 0) :
    Pairwise (Function.onFun IsCoprime (factorIdeal (f := f))) := by
  intro i j hij
  have hi := factor_spec h0 i
  have hj := factor_spec h0 j
  letI : (factorIdeal i).IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hi.1.ne_zero).mp hi.1
  letI : (factorIdeal j).IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hj.1.ne_zero).mp hj.1
  apply Ideal.isCoprime_of_isMaximal
  intro he
  have ha := Ideal.span_singleton_eq_span_singleton.mp he
  have hn := normalize_eq_normalize_iff.mpr ⟨ha.dvd, ha.symm.dvd⟩
  rw [hi.2.1.normalize_eq_self, hj.2.1.normalize_eq_self] at hn
  exact hij (Subtype.ext hn)
theorem span_eq_factorInf {f : ℚ[X]} (hf : f.Monic) (hs : Squarefree f) :
    (Ideal.span {f} : Ideal ℚ[X]) = ⨅ i : Factor f, factorIdeal i := by
  classical
  calc
    _ = Ideal.span ({∏ i : Factor f, i.val} : Set ℚ[X]) :=
      congrArg (fun p : ℚ[X] => Ideal.span ({p} : Set ℚ[X])) (factor_product hf hs).symm
    _ = ∏ i : Factor f, factorIdeal i :=
      (Ideal.prod_span_singleton Finset.univ (fun i : Factor f => i.val)).symm
    _ = _ := by
      simpa only [Finset.mem_univ, iInf_pos] using
        (Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ)
          (J := factorIdeal (f := f)) (fun _ _ _ _ h => factorIdeal_pairwise hf.ne_zero h))
def factorRingEquiv {f : ℚ[X]} (hf : f.Monic) (hs : Squarefree f) :
    AdjoinRoot f ≃+* (∀ i : Factor f, AdjoinRoot i.val) :=
  (Ideal.quotEquivOfEq (span_eq_factorInf hf hs)).trans
    (Ideal.quotientInfRingEquivPiQuotient _ (factorIdeal_pairwise hf.ne_zero))
@[simp] theorem factorRingEquiv_mk {f : ℚ[X]} (hf : f.Monic) (hs : Squarefree f)
    (g : ℚ[X]) (i : Factor f) :
    factorRingEquiv hf hs (AdjoinRoot.mk f g) i = AdjoinRoot.mk i.val g := by
  dsimp [factorRingEquiv]
  rfl
def affineFactorRingEquiv (d : ℕ) (c : ℚ) (hd : 0 < d) (hc : c ≠ 0) :
    AdjoinRoot (X ^ d + C c) ≃+*
      (∀ i : Factor (X ^ d + C c), AdjoinRoot i.val) :=
  factorRingEquiv (DotFaltPolynomial.affine_monic d c hd)
    (DotFaltPolynomial.affine_squarefree d c hd hc)
end
end DotFaltEtale
end

-- FaltDirichletUnitsFGPort
section
noncomputable section
open Module NumberField NumberField.InfinitePlace NumberField.Units
variable (K : Type*) [Field K]
namespace DotFaltUnitsFGPort
namespace dirichletUnitTheorem
open Finset
variable {K}
section NumberField
variable [NumberField K]
def w₀ : InfinitePlace K := (inferInstance : Nonempty (InfinitePlace K)).some
variable (K) in
abbrev logSpace := {w : InfinitePlace K // w ≠ w₀} → ℝ
variable (K) in
def logEmbedding :
    Additive ((𝓞 K)ˣ) →+ logSpace K :=
{ toFun := fun x w ↦ mult w.val * Real.log (w.val ↑x.toMul)
  map_zero' := by simp; rfl
  map_add' := fun _ _ ↦ by simp [Real.log_mul, mul_add]; rfl }
@[simp]
theorem logEmbedding_component (x : (𝓞 K)ˣ) (w : {w : InfinitePlace K // w ≠ w₀}) :
    (logEmbedding K (Additive.ofMul x)) w = mult w.val * Real.log (w.val x) := rfl
open scoped Classical in
theorem sum_logEmbedding_component (x : (𝓞 K)ˣ) :
    ∑ w, logEmbedding K (Additive.ofMul x) w =
      -mult (w₀ : InfinitePlace K) * Real.log (w₀ (x : K)) := by
  have h := sum_mult_mul_log x
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, add_comm, add_eq_zero_iff_eq_neg, ← neg_mul] at h
  simpa [logEmbedding_component] using h
end NumberField
theorem mult_log_place_eq_zero {x : (𝓞 K)ˣ} {w : InfinitePlace K} :
    mult w * Real.log (w x) = 0 ↔ w x = 1 := by
  rw [mul_eq_zero, or_iff_right, Real.log_eq_zero, or_iff_right, or_iff_left]
  · linarith [(apply_nonneg _ _ : 0 ≤ w x)]
  · exact (Units.pos_at_place _ _).ne'
  · exact mult_coe_ne_zero
variable [NumberField K]
theorem logEmbedding_eq_zero_iff {x : (𝓞 K)ˣ} :
    logEmbedding K (Additive.ofMul x) = 0 ↔ x ∈ torsion K := by
  rw [mem_torsion]
  refine ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · by_cases hw : w = w₀
    · suffices -mult w₀ * Real.log (w₀ (x : K)) = 0 by
        rw [neg_mul, neg_eq_zero, ← hw] at this
        exact mult_log_place_eq_zero.mp this
      rw [← sum_logEmbedding_component, sum_eq_zero]
      exact fun w _ ↦ congr($h w)
    · exact mult_log_place_eq_zero.mp congr($h ⟨w, hw⟩)
  · ext w
    rw [logEmbedding_component, h w.val, Real.log_one, mul_zero, Pi.zero_apply]
theorem logEmbedding_ker : (logEmbedding K).ker = (torsion K).toAddSubgroup := by
  ext x
  rw [AddMonoidHom.mem_ker, ← ofMul_toMul x, logEmbedding_eq_zero_iff]
  simp
theorem map_logEmbedding_sup_torsion (s : AddSubgroup (Additive (𝓞 K)ˣ)) :
    (s ⊔ (torsion K).toAddSubgroup).map (logEmbedding K) = s.map (logEmbedding K) := by
  rw [← logEmbedding_ker, AddSubgroup.map_eq_map_iff, sup_right_idem]
open scoped Classical in
theorem logEmbedding_component_le {r : ℝ} {x : (𝓞 K)ˣ} (hr : 0 ≤ r) (h : ‖logEmbedding K x‖ ≤ r)
    (w : {w : InfinitePlace K // w ≠ w₀}) : |logEmbedding K (Additive.ofMul x) w| ≤ r := by
  lift r to NNReal using hr
  simp_rw [Pi.norm_def, NNReal.coe_le_coe, Finset.sup_le_iff, ← NNReal.coe_le_coe] at h
  exact h w (mem_univ _)
open scoped Classical in
theorem log_le_of_logEmbedding_le {r : ℝ} {x : (𝓞 K)ˣ} (hr : 0 ≤ r)
    (h : ‖logEmbedding K (Additive.ofMul x)‖ ≤ r) (w : InfinitePlace K) :
    |Real.log (w x)| ≤ (Fintype.card (InfinitePlace K)) * r := by
  have tool : ∀ x : ℝ, 0 ≤ x → x ≤ mult w * x := fun x hx ↦ by
    nth_rw 1 [← one_mul x]
    refine mul_le_mul ?_ le_rfl hx ?_
    all_goals { rw [mult]; split_ifs <;> norm_num }
  by_cases hw : w = w₀
  · have hyp := congrArg (fun z : ℝ => ‖z‖) (sum_logEmbedding_component x).symm
    replace hyp := (le_of_eq hyp).trans (norm_sum_le _ _)
    simp_rw [norm_mul, norm_neg, Real.norm_eq_abs, Nat.abs_cast] at hyp
    refine (le_trans ?_ hyp).trans ?_
    · rw [← hw]
      exact tool _ (abs_nonneg _)
    · refine (sum_le_card_nsmul univ _ _
        (fun w _ ↦ logEmbedding_component_le hr h w)).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul ?_ le_rfl hr (Fintype.card (InfinitePlace K)).cast_nonneg
      simp
  · have hyp := logEmbedding_component_le hr h ⟨w, hw⟩
    change |(logEmbedding K (Additive.ofMul x)) ⟨w, hw⟩| ≤ r at hyp
    rw [logEmbedding_component, abs_mul, Nat.abs_cast] at hyp
    refine (le_trans ?_ hyp).trans ?_
    · exact tool _ (abs_nonneg _)
    · nth_rw 1 [← one_mul r]
      exact mul_le_mul (Nat.one_le_cast.mpr Fintype.card_pos) (le_of_eq rfl) hr (Nat.cast_nonneg _)
variable (K)
noncomputable def unitLattice :
    Submodule ℤ (logSpace K) :=
  Submodule.map (logEmbedding K).toIntLinearMap ⊤
open scoped Classical in
theorem unitLattice_inter_ball_finite (r : ℝ) :
    ((unitLattice K : Set (logSpace K)) ∩ Metric.closedBall 0 r).Finite := by
  obtain hr | hr := lt_or_ge r 0
  · convert Set.finite_empty
    rw [Metric.closedBall_eq_empty.mpr hr]
    exact Set.inter_empty _
  · suffices {x : (𝓞 K)ˣ | IsIntegral ℤ (x : K) ∧
        ∀ (φ : K →+* ℂ), ‖φ x‖ ≤ Real.exp ((Fintype.card (InfinitePlace K)) * r)}.Finite by
      refine (Set.Finite.image (logEmbedding K) this).subset ?_
      rintro _ ⟨⟨x, ⟨_, rfl⟩⟩, hx⟩
      refine ⟨x, ⟨x.val.prop, (le_iff_le _ _).mp (fun w ↦ (Real.log_le_iff_le_exp ?_).mp ?_)⟩, rfl⟩
      · exact pos_iff.mpr (coe_ne_zero x)
      · rw [mem_closedBall_zero_iff] at hx
        exact (le_abs_self _).trans (log_le_of_logEmbedding_le hr hx w)
    refine Set.Finite.of_finite_image ?_ (coe_injective K).injOn
    refine (Embeddings.finite_of_norm_le K ℂ
        (Real.exp ((Fintype.card (InfinitePlace K)) * r))).subset ?_
    rintro _ ⟨x, ⟨⟨h_int, h_le⟩, rfl⟩⟩
    exact ⟨h_int, h_le⟩
section span_top
open NumberField.mixedEmbedding NNReal
variable (w₁ : InfinitePlace K) {B : ℕ} (hB : minkowskiBound K 1 < (convexBodyLTFactor K) * B)
include hB in
theorem seq_next {x : 𝓞 K} (hx : x ≠ 0) :
    ∃ y : 𝓞 K, y ≠ 0 ∧
      (∀ w, w ≠ w₁ → w y < w x) ∧
      |Algebra.norm ℚ (y : K)| ≤ B := by
  have hx' := RingOfIntegers.coe_ne_zero_iff.mpr hx
  let f : InfinitePlace K → ℝ≥0 :=
    fun w ↦ ⟨(w x) / 2, div_nonneg (AbsoluteValue.nonneg _ _) (by simp)⟩
  suffices ∀ w, w ≠ w₁ → f w ≠ 0 by
    obtain ⟨g, h_geqf, h_gprod⟩ := adjust_f K B this
    obtain ⟨y, h_ynz, h_yle⟩ := exists_ne_zero_mem_ringOfIntegers_lt K (f := g)
      (by rw [convexBodyLT_volume]; convert hB; congrm $h_gprod)
    refine ⟨y, h_ynz, fun w hw ↦ (h_geqf w hw ▸ h_yle w).trans ?_, ?_⟩
    · rw [← Rat.cast_le (K := ℝ), Rat.cast_natCast]
      calc
        _ = ∏ w : InfinitePlace K, w (algebraMap _ K y) ^ mult w :=
          (prod_eq_abs_norm (algebraMap _ K y)).symm
        _ ≤ ∏ w : InfinitePlace K, (g w : ℝ) ^ mult w := by gcongr with w; exact (h_yle w).le
        _ ≤ (B : ℝ) := by
          simp_rw [← NNReal.coe_pow, ← NNReal.coe_prod]
          exact le_of_eq congr(toReal $h_gprod)
    · refine div_lt_self ?_ (by simp)
      exact pos_iff.mpr hx'
  intro w hw
  change (⟨(w x) / 2, div_nonneg (AbsoluteValue.nonneg _ _) (by simp)⟩ : ℝ≥0) ≠ 0
  rw [ne_eq, Nonneg.mk_eq_zero, div_eq_zero_iff, map_eq_zero, not_or]
  exact ⟨hx', by simp⟩
def seq : ℕ → { x : 𝓞 K // x ≠ 0 }
  | 0 => ⟨1, by simp⟩
  | n + 1 =>
    ⟨(seq_next K w₁ hB (seq n).prop).choose, (seq_next K w₁ hB (seq n).prop).choose_spec.1⟩
theorem seq_ne_zero (n : ℕ) : algebraMap (𝓞 K) K (seq K w₁ hB n) ≠ 0 :=
  RingOfIntegers.coe_ne_zero_iff.mpr (seq K w₁ hB n).prop
theorem seq_decreasing {n m : ℕ} (h : n < m) (w : InfinitePlace K) (hw : w ≠ w₁) :
    w (algebraMap (𝓞 K) K (seq K w₁ hB m)) < w (algebraMap (𝓞 K) K (seq K w₁ hB n)) := by
  induction m with
  | zero =>
      exfalso
      exact Nat.not_succ_le_zero n h
  | succ m m_ih =>
      cases eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | inl hr =>
          rw [hr]
          exact (seq_next K w₁ hB (seq K w₁ hB m).prop).choose_spec.2.1 w hw
      | inr hr =>
          refine lt_trans ?_ (m_ih hr)
          exact (seq_next K w₁ hB (seq K w₁ hB m).prop).choose_spec.2.1 w hw
theorem seq_norm_le (n : ℕ) :
    Int.natAbs (Algebra.norm ℤ (seq K w₁ hB n : 𝓞 K)) ≤ B := by
  cases n with
  | zero =>
      have : 1 ≤ B := by
        contrapose! hB
        simp only [Nat.lt_one_iff.mp hB, CharP.cast_eq_zero, mul_zero, zero_le]
      simp only [ne_eq, seq, map_one, Int.natAbs_one, this]
  | succ n =>
      rw [← Nat.cast_le (α := ℚ), Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int]
      exact (seq_next K w₁ hB (seq K w₁ hB n).prop).choose_spec.2.2
theorem exists_unit (w₁ : InfinitePlace K) :
    ∃ u : (𝓞 K)ˣ, ∀ w : InfinitePlace K, w ≠ w₁ → Real.log (w u) < 0 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, minkowskiBound K 1 < (convexBodyLTFactor K) * B := by
    conv => congr; ext; rw [mul_comm]
    exact ENNReal.exists_nat_mul_gt (ENNReal.coe_ne_zero.mpr (convexBodyLTFactor_ne_zero K))
      (ne_of_lt (minkowskiBound_lt_top K 1))
  rsuffices ⟨n, m, hnm, h⟩ : ∃ n m, n < m ∧
      (Ideal.span ({ (seq K w₁ hB n : 𝓞 K) }) = Ideal.span ({ (seq K w₁ hB m : 𝓞 K) }))
  · have hu := Ideal.span_singleton_eq_span_singleton.mp h
    refine ⟨hu.choose, fun w hw ↦ Real.log_neg (pos_at_place hu.choose w) ?_⟩
    calc
      _ = w (algebraMap (𝓞 K) K (seq K w₁ hB m) * (algebraMap (𝓞 K) K (seq K w₁ hB n))⁻¹) := by
        rw [← congr(algebraMap (𝓞 K) K $hu.choose_spec), mul_comm, map_mul (algebraMap _ _),
          ← mul_assoc, inv_mul_cancel₀ (seq_ne_zero K w₁ hB n), one_mul]
      _ = w (algebraMap (𝓞 K) K (seq K w₁ hB m)) * w (algebraMap (𝓞 K) K (seq K w₁ hB n))⁻¹ :=
        map_mul _ _ _
      _ < 1 := by
        rw [map_inv₀, mul_inv_lt_iff₀' (pos_iff.mpr (seq_ne_zero K w₁ hB n)), mul_one]
        exact seq_decreasing K w₁ hB hnm w hw
  refine Set.Finite.exists_lt_map_eq_of_forall_mem (t := {I : Ideal (𝓞 K) | Ideal.absNorm I ≤ B})
    (fun n ↦ ?_) (Ring.HasFiniteQuotients.finite_absNorm_le B)
  rw [Set.mem_ofPred_eq, Ideal.absNorm_span_singleton]
  exact seq_norm_le K w₁ hB n
theorem unitLattice_span_eq_top :
    Submodule.span ℝ (unitLattice K : Set (logSpace K)) = ⊤ := by
  classical
  refine le_antisymm le_top ?_
  let B := Pi.basisFun ℝ {w : InfinitePlace K // w ≠ w₀}
  let v := fun w : { w : InfinitePlace K // w ≠ w₀ } ↦
    logEmbedding K (Additive.ofMul (exists_unit K w).choose)
  suffices B.det v ≠ 0 by
    rw [← isUnit_iff_ne_zero, ← Basis.is_basis_iff_det] at this
    rw [← this.2]
    refine Submodule.span_monotone fun _ ⟨w, hw⟩ ↦ ⟨(exists_unit K w).choose, trivial, hw⟩
  rw [Basis.det_apply]
  refine det_ne_zero_of_sum_col_lt_diag (fun w ↦ ?_)
  change (∑ x ∈ univ.erase w, ‖v w x‖) < ‖v w w‖
  simp_rw [Real.norm_eq_abs]
  rw [← sub_pos, sum_congr rfl (fun x hx ↦ abs_of_neg ?_), sum_neg_distrib, sub_neg_eq_add,
    sum_erase_eq_sub (mem_univ _), ← add_comm_sub]
  · refine add_pos_of_nonneg_of_pos ?_ ?_
    · rw [sub_nonneg]
      exact le_abs_self _
    · rw [sum_logEmbedding_component (exists_unit K w).choose]
      refine mul_pos_of_neg_of_neg ?_ ((exists_unit K w).choose_spec _ w.prop.symm)
      rw [mult]; split_ifs <;> norm_num
  · refine mul_neg_of_pos_of_neg ?_ ((exists_unit K w).choose_spec x ?_)
    · rw [mult]; split_ifs <;> norm_num
    · exact Subtype.ext_iff.not.mp (ne_of_mem_erase hx)
end span_top
end dirichletUnitTheorem
section statements
variable [NumberField K]
open dirichletUnitTheorem Module
def rank : ℕ := Fintype.card (InfinitePlace K) - 1
instance instDiscrete_unitLattice : DiscreteTopology (unitLattice K) := by
  classical
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine isOpen_singleton_of_finite_mem_nhds 0 (s := Metric.closedBall 0 1) ?_ ?_
  · exact Metric.closedBall_mem_nhds _ (by simp)
  · refine Set.Finite.of_finite_image ?_ (Set.injOn_of_injective Subtype.val_injective)
    convert unitLattice_inter_ball_finite K 1
    ext x
    refine ⟨?_, fun ⟨hx1, hx2⟩ ↦ ⟨⟨x, hx1⟩, hx2, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩
    exact ⟨Subtype.mem x, hx⟩
open scoped Classical in
instance instZLattice_unitLattice : IsZLattice ℝ (unitLattice K) where
  span_top := unitLattice_span_eq_top K
protected theorem finrank_eq_rank :
    finrank ℝ (logSpace K) = DotFaltUnitsFGPort.rank K := by
  classical
  simp only [finrank_fintype_fun_eq_card, Fintype.card_subtype_compl,
    rank]
  letI : Unique { x : InfinitePlace K // x = w₀ } := ⟨⟨w₀,rfl⟩, fun x => Subtype.ext x.property⟩
  have hOne : Fintype.card { x : InfinitePlace K // x = w₀ } = 1 := Fintype.card_unique
  rw [hOne]
@[simp]
theorem unitLattice_rank :
    finrank ℤ (unitLattice K) = DotFaltUnitsFGPort.rank K := by
  classical
  rw [← DotFaltUnitsFGPort.finrank_eq_rank, ZLattice.rank ℝ]
instance : Module.Finite ℤ (Additive (𝓞 K)ˣ) := by
  classical
  rw [Module.finite_def]
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (logEmbedding K).toIntLinearMap ?_ ?_
  · change (unitLattice K).FG
    exact ZLattice.FG ℝ (E := logSpace K) (unitLattice K)
  · rw [inf_of_le_right le_top, AddMonoidHom.coe_toIntLinearMap_ker, logEmbedding_ker,
      Submodule.fg_iff_addSubgroup_fg, AddSubgroup.toIntSubmodule_toAddSubgroup,
      ← AddGroup.fg_iff_addSubgroup_fg]
    have : Finite (Subgroup.toAddSubgroup (torsion K)) := (inferInstance : Finite (torsion K))
    infer_instance
instance : Monoid.FG (𝓞 K)ˣ := by
  rw [Monoid.fg_iff_add_fg, ← AddGroup.fg_iff_addMonoid_fg, ← Module.Finite.iff_addGroup_fg]
  infer_instance
end statements
end DotFaltUnitsFGPort
end
end

-- FaltSquareClassNumberFieldDraft
section
open scoped NumberField
namespace DotFaltSquareClasses
variable (K : Type*) [Field K] [NumberField K]
noncomputable local instance ringOfIntegersClassGroupFintype : Fintype (ClassGroup (𝓞 K)) :=
  ClassGroup.fintypeOfAdmissibleOfFinite ℚ K AbsoluteValue.absIsAdmissible
local instance ringOfIntegersUnitsFG : Group.FG (𝓞 K)ˣ :=
  Group.fg_iff_monoid_fg.mpr inferInstance
theorem finite_numberRing_squareclasses :
    (squarePrincipalImage (toPrincipalIdeal (𝓞 K) (FractionRing (𝓞 K)))).Finite :=
  finite_squareclasses_of_units_fg (𝓞 K)
theorem finite_numberRing_parity_classes
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    Set.Finite {q : SquareQ (𝓞 K) | ∀ w ∉ S, parity (𝓞 K) w q = 1} :=
  finite_arithmetic_parity_classes (𝓞 K) S hS
end DotFaltSquareClasses
end

-- FaltSquareClassSplitProduct
section
namespace DotFaltSquareClasses
abbrev SqQuot (A : Type*) [CommGroup A] := A ⧸ (powMonoidHom (α := A) 2).range
variable {ι : Type*} (A : ι → Type*) [∀ i, CommGroup (A i)]
def coord (i : ι) : (∀ j, A j) →* A i where
  toFun x := x i
  map_one' := rfl
  map_mul' _ _ := rfl
def squareCoord (i : ι) : SqQuot (∀ j, A j) →* SqQuot (A i) :=
  QuotientGroup.map (powMonoidHom (α := ∀ j, A j) 2).range
    (powMonoidHom (α := A i) 2).range (coord A i) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨x i, rfl⟩)
def squareCoords : SqQuot (∀ j, A j) →* (∀ i, SqQuot (A i)) where
  toFun q i := squareCoord A i q
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
theorem squareCoords_injective : Function.Injective (squareCoords A) := by
  classical
  suffices hker : ∀ q, squareCoords A q = 1 → q = 1 by
    intro a b hab
    apply div_eq_one.mp
    apply hker
    rw [map_div, hab, div_self']
  intro q hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx (i : ι) : ∃ y : A i, y ^ 2 = x i := by
    have hi : (x i : SqQuot (A i)) = 1 := congrFun hq i
    exact (QuotientGroup.eq_one_iff _).mp hi
  choose y hy using hx
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨y, funext hy⟩
theorem finite_square_product_conditions [Finite ι] (S : ∀ i, Set (SqQuot (A i)))
    (hS : ∀ i, (S i).Finite) :
    Set.Finite {q : SqQuot (∀ i, A i) | ∀ i, squareCoord A i q ∈ S i} := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (S i) := (hS i).fintype
  exact Finite.of_injective (f := fun q : {q : SqQuot (∀ i, A i) |
      ∀ i, squareCoord A i q ∈ S i} => fun i => (⟨squareCoord A i q.val, q.property i⟩ : S i))
    (fun a b h => Subtype.ext (squareCoords_injective A (funext fun i =>
      congrArg (fun z : S i => z.val) (congrFun h i))))
end DotFaltSquareClasses
end

-- FaltEtaleArithmeticSquareclassesDraft
section
open scoped NumberField nonZeroDivisors
open Polynomial DotFaltSquareClasses
namespace DotFaltEtale
noncomputable section
def squareCongr {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) :
    SqQuot G ≃* SqQuot H :=
  QuotientGroup.congr (powMonoidHom (α := G) 2).range (powMonoidHom (α := H) 2).range e
    (by
      ext y
      constructor
      · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
        exact ⟨e t, (map_pow e t 2).symm⟩
      · rintro ⟨t, rfl⟩
        refine ⟨(e.symm t)^2, ⟨e.symm t,rfl⟩,?_⟩
        rw [map_pow]
        change e (e.symm t)^2 = t^2
        rw [e.apply_symm_apply])
abbrev FactorField {f : ℚ[X]} (i : Factor f) := AdjoinRoot i.val
abbrev FactorIntegers {f : ℚ[X]} [Fact (f ≠ 0)] (i : Factor f) := 𝓞 (FactorField i)
abbrev FactorFraction {f : ℚ[X]} [Fact (f ≠ 0)] (i : Factor f) :=
  FractionRing (FactorIntegers i)
def factorFractionEquiv {f : ℚ[X]} [Fact (f ≠ 0)] (i : Factor f) :
    FactorField i ≃+* FactorFraction i :=
  (IsLocalization.algEquiv (FactorIntegers i)⁰ (FactorField i) (FactorFraction i)).toRingEquiv
def unitsFactorEquiv {f : ℚ[X]} [Fact (f ≠ 0)] (hm : f.Monic) (hs : Squarefree f) :
    (AdjoinRoot f)ˣ ≃* (∀ i : Factor f, (FactorFraction i)ˣ) :=
  (Units.mapEquiv (factorRingEquiv hm hs).toMulEquiv).trans
    ((MulEquiv.piUnits).trans (MulEquiv.piCongrRight fun i : Factor f =>
      Units.mapEquiv (factorFractionEquiv i).toMulEquiv))
def arithmeticSquareclassCoord {f : ℚ[X]} [Fact (f ≠ 0)] (hm : f.Monic) (hs : Squarefree f)
    (i : Factor f) : SqQuot (AdjoinRoot f)ˣ →* SquareQ (FactorIntegers i) :=
  (squareCoord (fun j : Factor f => (FactorFraction j)ˣ) i).comp
    (squareCongr (unitsFactorEquiv hm hs)).toMonoidHom
theorem finite_etale_parity_classes {f : ℚ[X]} [Fact (f ≠ 0)] (hm : f.Monic) (hs : Squarefree f)
    (S : ∀ i : Factor f, Set (IsDedekindDomain.HeightOneSpectrum (FactorIntegers i)))
    (hS : ∀ i, (S i).Finite) :
    Set.Finite {q : SqQuot (AdjoinRoot f)ˣ | ∀ i w, w ∉ S i →
      parity (FactorIntegers i) w (arithmeticSquareclassCoord hm hs i q) = 1} := by
  let E := squareCongr (unitsFactorEquiv hm hs)
  have h := finite_square_product_conditions
    (fun i : Factor f => (FactorFraction i)ˣ)
    (fun i => {q : SquareQ (FactorIntegers i) | ∀ w ∉ S i, parity (FactorIntegers i) w q = 1})
    (fun i => finite_numberRing_parity_classes (FactorField i) (S i) (hS i))
  exact h.preimage E.injective.injOn
end
end DotFaltEtale
end

-- FaltPointwiseResidueGlueDraft
section
namespace DotFaltPointwiseDescent
open scoped NumberField
open IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
noncomputable def integerRoot (d : ℕ) (c : ℤ) (α : K)
    (hd : 0 < d) (hα : α^d = -(c:K)) : 𝓞 K :=
  ⟨α, IsIntegral.of_pow hd (by
    rw [hα]
    simpa only [Int.cast_neg] using (isIntegral_intCast (R := ℤ) (-c) : IsIntegral ℤ ((-c : ℤ) : K)))⟩
theorem integerRoot_relation (d : ℕ) (c : ℤ) (α : K)
    (hd : 0 < d) (hα : α^d = -(c:K)) :
    (integerRoot d c α hd hα)^d = -(c:𝓞 K) := by
  apply NumberField.RingOfIntegers.coe_injective
  rw [map_pow, map_neg, map_intCast]
  change α^d = -(c:K)
  exact hα
abbrev Residue (v : HeightOneSpectrum (𝓞 K)) := (𝓞 K) ⧸ v.asIdeal
instance residue_finite (v : HeightOneSpectrum (𝓞 K)) : Finite (Residue v) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
theorem residueChar_prime (v : HeightOneSpectrum (𝓞 K)) :
    (ringChar (Residue v)).Prime := CharP.prime_ringChar (Residue v)
theorem residue_contraction (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.comap (Int.castRingHom (𝓞 K)) =
      Ideal.span {(ringChar (Residue v) : ℤ)} := by
  ext n
  change ((n : 𝓞 K) ∈ v.asIdeal) ↔ n ∈ Ideal.span {(ringChar (Residue v) : ℤ)}
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_intCast, Ideal.mem_span_singleton]
  exact CharP.intCast_eq_zero_iff (Residue v) (ringChar (Residue v)) n
theorem rational_point_count_even
    (v : HeightOneSpectrum (𝓞 K)) {d : ℕ} (ho : Odd d) (hd : 0 < d)
    {c : ℤ} {x y : ℚ} (h : y^2 = x^d+(c:ℚ)) (hy : y ≠ 0)
    (α : K) (hα : α^d = -(c:K))
    (hgd : ¬ ringChar (Residue v) ∣ d)
    (hgc : ¬ (ringChar (Residue v) : ℤ) ∣ c) :
    Even (fieldOrder v ((x : FractionRing (𝓞 K)) -
      algebraMap (𝓞 K) (FractionRing (𝓞 K)) (integerRoot d c α hd hα))) := by
  obtain ⟨b,u,w,hb,hu,hx,hy',hw⟩ :=
    DotFaltRewrite.primitive_weighted_curve_coordinates ho h
  let t := integerRoot d c α hd hα
  let F := FractionRing (𝓞 K)
  let i : 𝓞 K →+* F := algebraMap (𝓞 K) F
  letI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  letI : Field (Residue v) := Ideal.Quotient.field v.asIdeal
  let p := ringChar (Residue v)
  letI : Fact p.Prime := ⟨residueChar_prime v⟩
  have ht : t^d = -(c:𝓞 K) := integerRoot_relation d c α hd hα
  have hβ : (b : F) ≠ 0 := by exact_mod_cast hb.ne'
  have hW : w ≠ 0 := by
    intro hz
    apply hy
    simp [hy', hz]
  have hxc : (x:F) = (u:F)/(b:F)^2 := by
    exact_mod_cast hx
  have htc : (i t)^d = -(c:F) := by
    simpa only [map_pow, map_neg, map_intCast] using congrArg i ht
  have hyc : (y:F)^2 = (x:F)^d+(c:F) := by exact_mod_cast h
  have hyn : (y:F) ≠ 0 := by exact_mod_cast hy
  have hnum : (u:F)-(b:F)^2*i t ≠ 0 := by
    intro hz
    have hxroot : (x:F) = i t := by
      rw [hxc, div_eq_iff (pow_ne_zero _ hβ)]
      exact (sub_eq_zero.mp hz).trans (mul_comm _ _)
    rw [hxroot, htc, neg_add_cancel] at hyc
    exact pow_ne_zero _ hyn hyc
  apply even_order_weighted_sub v (x:F) (i t) (u:F) (b:F) hβ hxc hnum
  have he := weighted_numerator_count_even (K := Residue v) (p := p) v (Ideal.Quotient.mk v.asIdeal)
    (fun r => Ideal.Quotient.eq_zero_iff_mem) d b c u w t ht
      (fun hz => hgd ((CharP.cast_eq_zero_iff (Residue v) p d).mp hz))
      (fun hz => by
        change ((c : ℤ) : Residue v) = 0 at hz
        exact hgc ((CharP.intCast_eq_zero_iff (Residue v) p c).mp hz))
      hu hw hW
  simpa only [map_sub, map_mul, map_pow, map_intCast, map_natCast] using he
end DotFaltPointwiseDescent
end
