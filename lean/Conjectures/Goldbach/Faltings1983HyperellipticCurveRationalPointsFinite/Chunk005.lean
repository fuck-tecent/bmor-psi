import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk004

-- FaltLocalInfinityRegularDraft
section
open scoped BigOperators
open DotFaltAuxiliarySection
namespace DotFaltLocalInfinityRegular
variable {R F : Type*} [CommRing R] [Field F]
theorem one_chart_has_regular_representative [IsLocalRing R]
    (f : R →+* F) (k : ℕ) (u v w x y : R)
    (hlocal : u ∈ IsLocalRing.maximalIdeal R)
    (hu : f u ≠ 0) (hw : v^2 = u*w) :
    ∃ r : R, f r = (f v)^(2*k+1) *
      ((f y + f v/(f u)^(k+2))/(f x - (f u)⁻¹)) := by
  have hm : x*u ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.maximalIdeal R).mul_mem_left x hlocal
  have hn : x*u ∈ nonunits R := hm
  have he : IsUnit (x*u-1) := by
    have h := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (x*u) hn
    exact (show -(1-x*u) = x*u-1 by ring) ▸ h.neg
  let e := he.unit
  have e_eq : (e : R) = x*u-1 := he.unit_spec
  have hd : f x * f u - 1 ≠ 0 := by
    have hmap := (Units.map f.toMonoidHom e).ne_zero
    change f (e : R) ≠ 0 at hmap
    simpa only [e_eq, map_sub, map_mul, map_one] using hmap
  let p := w^k*(w+y*v*u^(k+1))
  refine ⟨p * (↑e⁻¹ : R), ?_⟩
  rw [sharp_one_infinity k (f u) (f v) (f w) (f x) (f y) hu hd
    (by simpa only [map_pow, map_mul] using congrArg f hw)]
  apply (eq_div_iff hd).2
  have hre : (p*(↑e⁻¹ : R))*(e : R) = p := by
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hm := congrArg f hre
  simpa only [p, e_eq, map_pow, map_sub, map_add, map_mul, map_one] using hm
theorem secant_mem_maximal [IsLocalRing R] {a b : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) (hb : b ∈ IsLocalRing.maximalIdeal R)
    {d : ℕ} (hd : 2 ≤ d) :
    secantSum d a b ∈ IsLocalRing.maximalIdeal R := by
  let I := IsLocalRing.maximalIdeal R
  unfold secantSum
  apply I.sum_mem
  intro j hj
  have hj' := Finset.mem_range.mp hj
  by_cases h0 : j = 0
  · have hex : d-1-j ≠ 0 := by omega
    exact I.mul_mem_left _ (I.pow_mem_of_mem ha _ (by omega))
  · exact I.mul_mem_right _ (I.pow_mem_of_mem hb _ (by omega))
theorem double_secant_isUnit [IsLocalRing R] (g : ℕ) (c a b : R)
    (ha : a ∈ IsLocalRing.maximalIdeal R) (hb : b ∈ IsLocalRing.maximalIdeal R) :
    IsUnit (1+c*secantSum (2*g+2) a b) := by
  have hm : c*secantSum (2*g+2) a b ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.maximalIdeal R).mul_mem_left c (secant_mem_maximal ha hb (by omega))
  have hn : -(c*secantSum (2*g+2) a b) ∈ nonunits R :=
    (IsLocalRing.maximalIdeal R).neg_mem hm
  simpa only [sub_neg_eq_add] using
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hn
theorem diagonal_generator_of_unit_secant (u₁ v₁ u₂ v₂ J : R)
    (h : v₁^2-v₂^2 = (u₁-u₂)*J) (hJ : IsUnit J) :
    Ideal.span ({u₁-u₂, v₁-v₂} : Set R) = Ideal.span ({v₁-v₂} : Set R) := by
  obtain ⟨e, he⟩ := hJ
  have hf : u₁-u₂ = (v₁-v₂)*((v₁+v₂)*(↑e⁻¹ : R)) := by
    calc
      u₁-u₂ = ((u₁-u₂)*J)*(↑e⁻¹ : R) := by rw [← he, mul_assoc, Units.mul_inv, mul_one]
      _ = (v₁^2-v₂^2)*(↑e⁻¹ : R) := by rw [← h]
      _ = _ := by ring
  apply le_antisymm
  · apply Ideal.span_le.2
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · have hm : ((v₁+v₂)*(↑e⁻¹ : R))*(v₁-v₂) ∈
          Ideal.span ({v₁-v₂} : Set R) :=
        (Ideal.span ({v₁-v₂} : Set R)).mul_mem_left _ (Ideal.mem_span_singleton_self _)
      rw [mul_comm _ (v₁-v₂), ← hf] at hm
      exact hm
    · exact Ideal.mem_span_singleton_self _
  · exact Ideal.span_mono (by simp)
theorem double_diagonal_generator [IsLocalRing R] (g : ℕ) (c u₁ v₁ u₂ v₂ : R)
    (hu₁ : u₁ ∈ IsLocalRing.maximalIdeal R) (hu₂ : u₂ ∈ IsLocalRing.maximalIdeal R)
    (h₁ : v₁^2 = u₁*(1+c*u₁^(2*g+1))) (h₂ : v₂^2 = u₂*(1+c*u₂^(2*g+1))) :
    Ideal.span ({u₁-u₂, v₁-v₂} : Set R) = Ideal.span ({v₁-v₂} : Set R) := by
  apply diagonal_generator_of_unit_secant _ _ _ _ (1+c*secantSum (2*g+2) u₁ u₂)
  · rw [h₁, h₂]
    exact (explicit_infinity_divided_differences g c u₁ u₂).1
  · exact double_secant_isUnit g c u₁ u₂ hu₁ hu₂
theorem double_chart_has_regular_representative
    (f : R →+* F) (k : ℕ) (c u₁ v₁ u₂ v₂ : R)
    (hu₁ : f u₁ ≠ 0) (hu₂ : f u₂ ≠ 0) (hΔ : f u₁-f u₂ ≠ 0)
    (h₁ : v₁^2 = u₁*(1+c*u₁^(2*(k+1)+1))) (h₂ : v₂^2 = u₂*(1+c*u₂^(2*(k+1)+1))) :
    ∃ r : R, f r = (f v₁-f v₂) * ((f v₁)^(2*k+1)*(f v₂)^(2*k+1)) *
      ((f v₂/(f u₂)^(k+2)+f v₁/(f u₁)^(k+2))/((f u₂)⁻¹-(f u₁)⁻¹)) := by
  let g := k+1
  let W (t : R) := 1+c*t^(2*g+1)
  let J := 1+c*secantSum (2*g+2) u₁ u₂
  let B := secantSum g u₁ u₂-c*u₁^g*u₂^g*secantSum (g+1) u₁ u₂
  have hH := explicit_infinity_divided_differences g c u₁ u₂
  have hJ : v₁^2-v₂^2 = (u₁-u₂)*J := by
    rw [h₁, h₂]
    exact hH.1
  have hB : u₁^(k+1)*W u₂-u₂^(k+1)*W u₁ = (u₁-u₂)*B := hH.2
  refine ⟨(W u₁^k*W u₂^k)*(J*u₁^(k+1)*W u₂-(v₁-v₂)*v₂*B), ?_⟩
  simp only [map_mul, map_sub, map_pow]
  symm
  apply double_infinity_normalized k (f u₁) (f v₁) (f (W u₁)) (f u₂) (f v₂) (f (W u₂))
    (f J) (f B) hu₁ hu₂ hΔ
  · simpa only [map_pow, map_mul] using congrArg f h₁
  · simpa only [map_pow, map_mul] using congrArg f h₂
  · simpa only [map_sub, map_pow, map_mul] using congrArg f hJ
  · simpa only [map_sub, map_pow, map_mul] using congrArg f hB
end DotFaltLocalInfinityRegular
end

-- FaltNumeratorColumns
section
open scoped BigOperators
namespace DotFaltAuxiliarySection
abbrev CurveMonomial (g b : ℕ) := Fin (evenCount b) ⊕ Fin (oddCount g b)
def monoXPow {g b : ℕ} : CurveMonomial g b → ℕ
  | .inl i => i
  | .inr i => i
def monoYPow {g b : ℕ} : CurveMonomial g b → ℕ
  | .inl _ => 0
  | .inr _ => 1
theorem monoYPow_le_one {g b : ℕ} (i : CurveMonomial g b) : monoYPow i ≤ 1 := by
  cases i <;> simp [monoYPow]
theorem mono_weight {g b : ℕ} (i : CurveMonomial g b) :
    2*monoXPow i+(2*g+1)*monoYPow i ≤ b := by
  cases i with
  | inl i =>
    simpa [monoXPow,monoYPow] using (even_slot b (i:ℕ)).mp i.isLt
  | inr i =>
    simpa [monoXPow,monoYPow,add_comm] using (odd_slot g b (i:ℕ)).mp i.isLt
theorem monomial_count (g b : ℕ) (hb : 2*g ≤ b+1) :
    Fintype.card (CurveMonomial g b) = b+1-g := by
  simp only [CurveMonomial,Fintype.card_sum,Fintype.card_fin,total_slots g b hb]
abbrev NumeratorColumn (g A B : ℕ) := CurveMonomial g A × CurveMonomial g B
theorem numerator_column_count (g A B : ℕ) (hA : 2*g ≤ A+1) (hB : 2*g ≤ B+1) :
    Fintype.card (NumeratorColumn g A B) = (A+1-g)*(B+1-g) := by
  simp only [NumeratorColumn,Fintype.card_prod,monomial_count g A hA,monomial_count g B hB]
end DotFaltAuxiliarySection
end

-- FaltActualMixedInfinityRegular
section
namespace DotFaltLocalInfinityRegular
open DotFaltAuxiliarySection
open scoped BigOperators
variable {R F : Type*} [CommRing R] [Field F]
def mixedWeightedNumerator {I : Type*} (g B : ℕ) (x y v W : R)
    (T : Finset I) (α : I → R) (i j r s : I → ℕ) : R :=
  ∑ a ∈ T, α a*x^(i a)*y^(j a)*v^(B-(2*r a+(2*g+1)*s a))*W^(r a+(g+1)*s a)
theorem mixedWeightedNumerator_map {I : Type*} (f : R →+* F) (g B : ℕ)
    (x y u v W : R) (hu : f u ≠ 0) (hW : v^2 = u*W)
    (T : Finset I) (α : I → R) (i j r s : I → ℕ)
    (hB : ∀ a ∈ T, 2*r a+(2*g+1)*s a ≤ B) :
    f (mixedWeightedNumerator g B x y v W T α i j r s) =
      (f v)^B * (∑ a ∈ T, f (α a)*(f x)^(i a)*(f y)^(j a)*
        ((f u)⁻¹)^(r a)*(f v/(f u)^(g+1))^(s a)) := by
  rw [mixedWeightedNumerator,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [map_mul,map_pow]
  have hw : (f v)^2 = (f u)*(f W) := by
    simpa only [map_mul,map_pow] using congrArg f hW
  rw [show (f v)^B * (f (α a)*(f x)^(i a)*(f y)^(j a)*
        ((f u)⁻¹)^(r a)*(f v/(f u)^(g+1))^(s a)) =
      (f (α a)*(f x)^(i a)*(f y)^(j a)) *
        ((f v)^B*((f u)⁻¹)^(r a)*(f v/(f u)^(g+1))^(s a)) by ac_rfl]
  rw [infinity_weighted_monomial g _ _ B _ _ _ hu hw (hB a ha)]
  ac_rfl
theorem mixed_section_regular_representative [IsLocalRing R]
    (f : R →+* F) (k A B m : ℕ) (x y u v W : R)
    (hlocal : u ∈ IsLocalRing.maximalIdeal R)
    (hu : f u ≠ 0) (hW : v^2 = u*W)
    (T : Finset (NumeratorColumn (k+1) A B))
    (α : NumeratorColumn (k+1) A B → R) :
    ∃ r : R, f r =
      ((f v)^(2*k+1) * ((f y + f v/(f u)^(k+2))/(f x-(f u)⁻¹)))^m *
      ((f v)^B * (∑ a ∈ T, f (α a)*(f x)^(monoXPow a.1)*(f y)^(monoYPow a.1)*
        ((f u)⁻¹)^(monoXPow a.2)*(f v/(f u)^(k+2))^(monoYPow a.2))) := by
  obtain ⟨r,hr⟩ := one_chart_has_regular_representative f k u v W x y hlocal hu hW
  refine ⟨r^m * mixedWeightedNumerator (k+1) B x y v W T α
    (fun a => monoXPow a.1) (fun a => monoYPow a.1)
    (fun a => monoXPow a.2) (fun a => monoYPow a.2),?_⟩
  rw [map_mul,map_pow,hr,mixedWeightedNumerator_map f _ _ _ _ u _ _ hu hW]
  intro a _
  exact mono_weight a.2
end DotFaltLocalInfinityRegular
end

-- FaltPadicMixedChartFar
section
namespace DotFaltLocalInfinityRegular
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_mixed_pivot_minor_unit (g : ℕ) (x u : ℤ_[p]) (hu : ‖u‖ < 1) :
    ‖1 - x^(g+1)*u^(g+1)‖ = 1 := by
  have hm : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := PadicInt.mem_nonunits.mpr hu
  have hz : x^(g+1)*u^(g+1) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (IsLocalRing.maximalIdeal ℤ_[p]).mul_mem_left _
      ((IsLocalRing.maximalIdeal ℤ_[p]).pow_mem_of_mem hm _ (by omega))
  exact PadicInt.isUnit_iff.mp (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ hz)
theorem padic_mixed_normalized_bound {ι : Type*} (g B m : ℕ)
    (x y u v c : ℤ_[p]) (hu : ‖u‖ < 1)
    (T : Finset ι) (α : ι → ℤ_[p]) (i j r s : ι → ℕ) :
    ‖mixedWeightedNumerator g B x y v (1+c*u^(2*g+1)) T α i j r s‖ ≤
      ‖1-x^(g+1)*u^(g+1)‖^m := by
  rw [padic_mixed_pivot_minor_unit g x u hu, one_pow]
  exact PadicInt.norm_le_one _
end DotFaltLocalInfinityRegular
end

-- FaltPadicChartDistance
section
namespace DotFaltLocalInfinityRegular
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_minor_le_of_pivot_diff {ι : Type*} (x y : ι → ℤ_[p]) (D : ℝ)
    (hD : ∀ i, ‖y i-x i‖ ≤ D) (i j : ι) :
    ‖x i*y j - x j*y i‖ ≤ D := by
  rw [show x i*y j - x j*y i = x i*(y j-x j) + -(x j*(y i-x i)) by ring]
  apply (PadicInt.nonarchimedean _ _).trans
  rw [norm_neg, norm_mul, norm_mul]
  exact max_le
    ((mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hD j))
    ((mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hD i))
theorem padic_pow_sub_pow_le (x y : ℤ_[p]) (n : ℕ) :
    ‖y^n-x^n‖ ≤ ‖y-x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y^(n+1)-x^(n+1) = y*(y^n-x^n)+x^n*(y-x) by simp only [pow_succ]; ring]
    exact (PadicInt.nonarchimedean _ _).trans (max_le
      (by rw [norm_mul]; exact
        (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ih)
      (by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)))
theorem padic_power_ordinate_minor_max (N : ℕ) (hN : 1 < N)
    (x y z w : ℤ_[p]) :
    let X : Fin N ⊕ Unit → ℤ_[p] := Sum.elim (fun k => x^k.val) (fun _ => z)
    let Y : Fin N ⊕ Unit → ℤ_[p] := Sum.elim (fun k => y^k.val) (fun _ => w)
    let D := max ‖y-x‖ ‖w-z‖
    (∀ i j, ‖X i * Y j - X j * Y i‖ ≤ D) ∧
    (∃ i j, ‖X i * Y j - X j * Y i‖ = D) := by
  intro X Y D
  constructor
  · apply padic_minor_le_of_pivot_diff X Y D
    intro k
    cases k with
    | inl k => exact (padic_pow_sub_pow_le x y k.val).trans (le_max_left _ _)
    | inr k => exact le_max_right _ _
  · rcases le_total ‖y-x‖ ‖w-z‖ with h | h
    · refine ⟨Sum.inl ⟨0, by omega⟩, Sum.inr (), ?_⟩
      simpa [X,Y,D,max_eq_right h]
    · refine ⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, hN⟩, ?_⟩
      simpa [X,Y,D,max_eq_left h]
end DotFaltLocalInfinityRegular
end

-- FaltPadicPencilGauss
section
namespace DotFaltIncidence
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem affine_pencil_gauss_padic (g : ℕ) (x y a b : ℤ_[p]) :
    max ‖y-b-(x-a)*x^g‖ ‖x-a‖ = max ‖y-b‖ ‖x-a‖ := by
  let d := x-a
  let z := y-b
  change max ‖z-d*x^g‖ ‖d‖=max ‖z‖ ‖d‖
  have hd : ‖d*x^g‖≤‖d‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  have h₁ : ‖z-d*x^g‖≤max ‖z‖ ‖d‖ := by
    rw [sub_eq_add_neg]
    apply (PadicInt.nonarchimedean _ _).trans
    rw [norm_neg]
    exact max_le_max le_rfl hd
  have h₂ : ‖z‖≤max ‖z-d*x^g‖ ‖d‖ := by
    calc
      ‖z‖ = ‖(z-d*x^g)+d*x^g‖ := congrArg norm (sub_add_cancel _ _).symm
      _ ≤ _ := (PadicInt.nonarchimedean _ _).trans (max_le_max le_rfl hd)
  exact le_antisymm (max_le h₁ (le_max_right _ _)) (max_le h₂ (le_max_right _ _))
theorem affine_pencil_gauss_at_infinity_padic
    (g : ℕ) (a b u v : ℤ_[p]) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    max ‖v-b*u^(g+1)-(1-a*u)‖ ‖(1-a*u)*u^g‖ = 1 := by
  have hU : ‖u^(g+1)‖<1 := by
    rw [pow_succ,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hu
  have hb : ‖b*u^(g+1)‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hU
  have ha : ‖a*u‖<1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans_lt hu
  have h₁ : ‖v-b*u^(g+1)‖<1 := by
    rw [sub_eq_add_neg]
    exact (PadicInt.nonarchimedean _ _).trans_lt (by rw [norm_neg]; exact max_lt hv hb)
  let e := v-b*u^(g+1)+a*u
  have he : ‖e‖<1 := (PadicInt.nonarchimedean _ _).trans_lt (max_lt h₁ ha)
  have hunit : ‖e + (-1:ℤ_[p])‖=1 := by
    rw [PadicInt.norm_add_eq_max_of_ne (by rw [norm_neg,norm_one]; exact he.ne : ‖e‖≠‖(-1:ℤ_[p])‖),
      norm_neg,norm_one,max_eq_right he.le]
  have hval : ‖v-b*u^(g+1)-(1-a*u)‖=1 := by
    convert hunit using 1 <;> dsimp [e] <;> ring
  rw [hval,max_eq_left (PadicInt.norm_le_one _)]
end DotFaltIncidence
end

-- FaltPrimitiveResidueGauss
section
open Polynomial
open scoped Padic
namespace DotFaltReciprocity
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem gauss_one_of_residue_polynomial_ne_zero
    {k : Type*} [Field k] (red : ℤ_[p] →+* k)
    (hker : RingHom.ker red=IsLocalRing.maximalIdeal ℤ_[p])
    (P : (ℤ_[p])[X]) (hP : P.map red≠0) :
    P.gaussNorm (normRingSeminorm ℤ_[p]) 1=1 := by
  let ν := normRingSeminorm ℤ_[p]
  obtain ⟨j,hj⟩ := exists_eq_gaussNorm ν 1 P
  have hup : P.gaussNorm ν 1≤1 := by
    rw [hj,one_pow,mul_one]
    exact PadicInt.norm_le_one _
  let i := (P.map red).natDegree
  have hc : red (P.coeff i)≠0 := by
    rw [←coeff_map,show i=(P.map red).natDegree from rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hP
  have hu : IsUnit (P.coeff i) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro hin
    rw [←hker] at hin
    exact hc (RingHom.mem_ker.mp hin)
  have hnorm : ν (P.coeff i)=1 := by
    obtain ⟨q,hq⟩ := hu
    rw [←hq]
    exact PadicInt.norm_units q
  have hlo := le_gaussNorm ν P (show (0:ℝ)≤1 by norm_num) i
  simpa only [hnorm,one_pow,mul_one] using le_antisymm hup (by simpa only [hnorm,one_pow,mul_one] using hlo)
end DotFaltReciprocity
end

-- FaltPrincipalNormQuotientMap
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem principal_norm_inverse (a b f : K[X]) (hab : IsCoprime a b) :
    let N := a^2-b^2*f
    ∃ B : K[X], N ∣ (1-b*B) ∧ N ∣ ((a*B)^2-f) := by
  obtain ⟨u,v,huv⟩ := hab
  dsimp only
  let N := a^2-b^2*f
  let B := b*(v^2+u^2*f)+2*u*v*a
  have he : b*B=1-u^2*N := by
    calc
      _ = (u*a+v*b)^2-u^2*N := by dsimp [B,N]; ring
      _ = _ := by rw [huv,one_pow]
  have h1 : 1-b*B = N*u^2 := by rw [he]; ring
  change ∃ B : K[X], N ∣ 1-b*B ∧ N ∣ (a*B)^2-f
  refine ⟨B,⟨u^2,h1⟩,⟨B^2-f*(u^2*(1+b*B)),?_⟩⟩
  calc
    _ = N*B^2-f*((1-b*B)*(1+b*B)) := by dsimp [N]; ring
    _ = _ := by rw [h1]; ring
theorem exists_principal_norm_map (a b f : K[X]) (hab : IsCoprime a b) :
    let N := a^2-b^2*f
    ∃ F : AdjoinRoot (X^2-C f : (K[X])[X]) →+* AdjoinRoot N,
      (∀ s : K[X], F (AdjoinRoot.of (X^2-C f : (K[X])[X]) s) = AdjoinRoot.mk N s) ∧
      F (AdjoinRoot.of (X^2-C f : (K[X])[X]) a +
        AdjoinRoot.of (X^2-C f : (K[X])[X]) b *
          AdjoinRoot.root (X^2-C f : (K[X])[X])) = 0 := by
  let N := a^2-b^2*f
  obtain ⟨B,hunit,hrel⟩ := principal_norm_inverse a b f hab
  have hq : AdjoinRoot.mk N ((a*B)^2-f)=0 := AdjoinRoot.mk_eq_zero.mpr hrel
  have hz : AdjoinRoot.mk N (1-b*B)=0 := AdjoinRoot.mk_eq_zero.mpr hunit
  let F : AdjoinRoot (X^2-C f : (K[X])[X]) →+* AdjoinRoot N :=
    AdjoinRoot.lift (AdjoinRoot.mk N) (-(AdjoinRoot.mk N (a*B))) (by
      simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,neg_sq,map_sub,map_pow] using hq)
  refine ⟨F,?_,?_⟩
  · intro s
    exact AdjoinRoot.lift_of _
  · have hl (s : K[X]) : F (AdjoinRoot.of (X^2-C f : (K[X])[X]) s)=AdjoinRoot.mk N s :=
      AdjoinRoot.lift_of _
    have hy : F (AdjoinRoot.root (X^2-C f : (K[X])[X])) = -(AdjoinRoot.mk N (a*B)) :=
      AdjoinRoot.lift_root _
    rw [map_add,map_mul,hl,hl,hy]
    simp only [map_sub,map_one,map_mul,sub_eq_zero] at hz
    rw [map_mul]
    calc
      _ = AdjoinRoot.mk N a * (1-AdjoinRoot.mk N b*AdjoinRoot.mk N B) := by ring
      _ = 0 := by rw [←hz,sub_self,mul_zero]
end DotFaltReciprocity
end

-- FaltPrincipalNormIdealElimination
section
open Polynomial
namespace DotFaltReciprocity
theorem principal_span_norm_ring {R : Type*} [CommRing R]
    (a b f y u v : R) (hy : y^2=f) (huv : u*a+v*b=1) :
    let N := a^2-b^2*f
    let B := b*(v^2+u^2*f)+2*u*v*a
    Ideal.span ({a+b*y} : Set R) = Ideal.span ({N,y+a*B} : Set R) := by
  dsimp only
  let N := a^2-b^2*f
  let B := b*(v^2+u^2*f)+2*u*v*a
  let h := a+b*y
  let H := y+a*B
  have hn : N = (a-b*y)*h := by dsimp [N,h]; rw [←hy]; ring
  have hb : b*B=1-u^2*N := by
    calc
      _ = (u*a+v*b)^2-u^2*N := by dsimp [B,N]; ring
      _ = _ := by rw [huv,one_pow]
  have hh : b*H + a*u^2*N = h := by dsimp [H,h]; linear_combination a*hb
  have hOne : u*h+(v-u*y)*b=1 := by dsimp [h]; linear_combination huv
  have hmul : H=(u*H+(v-u*y)*(1-a*u^2*(a-b*y)))*h := by
    calc
      _ = H*(u*h+(v-u*y)*b) := by rw [hOne,mul_one]
      _ = _ := by linear_combination (v-u*y)*hh-(v-u*y)*a*u^2*hn
  change Ideal.span ({h} : Set R) = Ideal.span ({N,H} : Set R)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    have hz' : z=h := Set.mem_singleton_iff.mp hz
    subst z
    rw [←hh]
    apply Ideal.add_mem
    · exact Ideal.mul_mem_left _ b (Ideal.subset_span (by simp))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · exact Ideal.mem_span_singleton'.mpr ⟨a-b*y,hn.symm⟩
    · have hz' : z=H := Set.mem_singleton_iff.mp hz
      subst z
      exact Ideal.mem_span_singleton'.mpr ⟨_,hmul.symm⟩
variable {K : Type*} [Field K]
theorem principal_span_norm (a b f : K[X]) (hab : IsCoprime a b) :
    let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
    let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
    let N := a^2-b^2*f
    ∃ B : K[X], Ideal.span ({of₀ a+of₀ b*Y} : Set _) =
      Ideal.span ({of₀ N,Y+of₀ (a*B)} : Set _) := by
  obtain ⟨u,v,huv⟩ := hab
  dsimp only
  let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
  let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
  have hy : Y^2=of₀ f := by
    have hh := AdjoinRoot.eval₂_root (X^2-C f : (K[X])[X])
    simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using hh
  have h : of₀ u*of₀ a+of₀ v*of₀ b=1 := by
    simpa only [map_add,map_mul,map_one] using congrArg of₀ huv
  refine ⟨b*(v^2+u^2*f)+2*u*v*a,?_⟩
  simpa only [map_mul,map_pow,map_add,map_sub,map_ofNat] using
    principal_span_norm_ring (of₀ a) (of₀ b) (of₀ f) Y (of₀ u) (of₀ v) hy h
end DotFaltReciprocity
end

-- FaltPrincipalNormBranchSimple
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem principal_norm_branch_simple (a b f : K[X]) (z : K)
    (hab : IsCoprime a b) (hf : f.eval z=0)
    (hf' : f.derivative.eval z ≠ 0) (hn : a^2-b^2*f ≠ 0) :
    (a^2-b^2*f).rootMultiplicity z ≤ 1 := by
  by_contra! h
  obtain ⟨hr,hr'⟩ := (one_lt_rootMultiplicity_iff_isRoot hn).mp h
  have ha : a.eval z = 0 := by
    have hh : a.eval z ^ 2 = 0 := by
      simpa only [IsRoot.def,eval_sub,eval_mul,eval_pow,hf,mul_zero,sub_zero] using hr
    exact (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp hh
  have hb : b.eval z ≠ 0 := by
    intro hz
    obtain ⟨u,v,huv⟩ := hab
    have he := congrArg (fun p : K[X] => p.eval z) huv
    simp only [eval_add,eval_mul,ha,hz,mul_zero,add_zero,eval_one] at he
    exact zero_ne_one he
  have hder : (a^2-b^2*f).derivative.eval z = -(b.eval z)^2*f.derivative.eval z := by
    rw [derivative_sub,derivative_mul,derivative_pow,derivative_pow]
    simp [eval_mul,eval_pow,ha,hf]
  have hne : -(b.eval z)^2*f.derivative.eval z ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hb)) hf'
  exact hne (hder.symm.trans hr')
end DotFaltReciprocity
end

-- FaltSplitPrimitiveIdealFactorsDraft
section
open Polynomial
open scoped Classical
namespace DotFaltMumford
section Split
variable {K B : Type*} [Field K] [CommRing B] [Algebra K[X] B]
def splitPrimitiveIdeal (y : B) (p v : K[X]) : Ideal B :=
  Ideal.span {algebraMap K[X] B p,y+algebraMap K[X] B v}
theorem splitPrimitiveIdeal_mul (y : B) (f p q v : K[X])
    (hy : y^2=algebraMap K[X] B f) (h₂ : IsUnit (2:K[X]))
    (h : p*q ∣ f-v^2) (hcop : IsCoprime (p*q) f) :
    splitPrimitiveIdeal y p v * splitPrimitiveIdeal y q v =
      splitPrimitiveIdeal y (p*q) v := by
  let i := algebraMap K[X] B
  obtain ⟨r,hr⟩ := h
  obtain ⟨a,b,hab⟩ := hcop
  obtain ⟨h,hhalf⟩ := isUnit_iff_exists_inv.mp h₂
  let D := b*v*h
  let A := (a+b*r)*q
  have hhalf' : h*2 = 1 := by rw [mul_comm]; exact hhalf
  have hBez : A*p+0*q+D*(2*v)=1 := by
    calc
      _ = a*(p*q)+b*((p*q)*r+v^2*(h*2)) := by dsimp [A,D]; ring
      _ = a*(p*q)+b*f := by
        rw [hhalf',mul_one,show (p*q)*r+v^2=f by linear_combination -hr]
      _ = 1 := hab
  have hBez' : i A*i p+0*i q+i D*(2*i v)=1 := by
    simpa only [map_add,map_mul,map_zero,map_ofNat,map_one] using congrArg i hBez
  have hNorm : y^2-(i v)^2=(i p*i q)*i r := by
    rw [hy]
    simpa only [map_sub,map_pow,map_mul] using congrArg i hr
  unfold splitPrimitiveIdeal
  rw [map_mul]
  exact same_mumford_product_of_bezout (i p) (i q) (i v) y (i r) (i A) 0 (i D) hNorm hBez'
noncomputable def splitMumfordPointIdeal (y : B) (v : K[X]) (a : K) : Ideal B :=
  splitPrimitiveIdeal y (X-C a) (C (v.eval a))
theorem splitPrimitiveIdeal_linear_eq (y : B) (v : K[X]) (a : K) :
    splitPrimitiveIdeal y (X-C a) v = splitMumfordPointIdeal y v a := by
  let i := algebraMap K[X] B
  have h : i (X-C a) ∣ i v-i (C (v.eval a)) := by
    simpa only [map_sub] using map_dvd i (X_sub_C_dvd_sub_C_eval (p := v) (a := a))
  exact mumford_span_congr_of_dvd (i (X-C a)) y (i v) (i (C (v.eval a))) h
theorem splitPrimitiveIdeal_root_multiset (y : B) (f v : K[X]) (S : Multiset K)
    (hy : y^2=algebraMap K[X] B f) (h₂ : IsUnit (2:K[X]))
    (h : (S.map (fun a => X-C a)).prod ∣ f-v^2)
    (hcop : IsCoprime (S.map (fun a => X-C a)).prod f) :
    splitPrimitiveIdeal y (S.map (fun a => X-C a)).prod v =
      (S.map (splitMumfordPointIdeal y v)).prod := by
  induction S using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Multiset.map_zero,Multiset.prod_zero]
    change splitPrimitiveIdeal y 1 v = (1 : Ideal B)
    rw [Ideal.one_eq_top]
    apply (Ideal.eq_top_iff_one _).mpr
    have hm : algebraMap K[X] B 1 ∈ splitPrimitiveIdeal y 1 v :=
      Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
    simpa only [map_one] using hm
  | cons a T ih =>
    rw [Multiset.map_cons,Multiset.prod_cons] at h hcop ⊢
    rw [Multiset.map_cons,Multiset.prod_cons]
    rw [← splitPrimitiveIdeal_mul y f (X-C a) _ v hy h₂ h hcop,
      splitPrimitiveIdeal_linear_eq,
      ih (dvd_trans (dvd_mul_left _ _) h) hcop.of_mul_left_right]
end Split
end DotFaltMumford
end

-- FaltSplitIdealAllowBranch
section
open Polynomial
open scoped Classical
namespace DotFaltMumford
variable {K B : Type*} [Field K] [CommRing B] [Algebra K[X] B]
private theorem split_product_eval_ne (a : K) (T : Multiset K) (ha : a ∉ T) :
    ((T.map (fun z => X-C z)).prod).eval a ≠ 0 := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons z T ih =>
    have hab : a ≠ z := fun h => ha (h ▸ Multiset.mem_cons_self z T)
    have haT : a ∉ T := fun h => ha (Multiset.mem_cons_of_mem h)
    simp only [Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (sub_ne_zero.mpr hab) (ih haT)
theorem splitPrimitiveIdeal_root_multiset_allow_branch
    (y : B) (f v : K[X]) (S : Multiset K)
    (hy : y^2=algebraMap K[X] B f) (h₂ : (2:K) ≠ 0)
    (h : (S.map (fun a => X-C a)).prod ∣ f-v^2)
    (hv : ∀ a : K, 1 < S.count a → v.eval a ≠ 0) :
    splitPrimitiveIdeal y (S.map (fun a => X-C a)).prod v =
      (S.map (splitMumfordPointIdeal y v)).prod := by
  let I := algebraMap K[X] B
  induction S using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,Multiset.map_zero,Multiset.prod_zero]
    change splitPrimitiveIdeal y 1 v = (1 : Ideal B)
    rw [Ideal.one_eq_top]
    apply (Ideal.eq_top_iff_one _).mpr
    have hm : I 1 ∈ splitPrimitiveIdeal y 1 v :=
      Ideal.subset_span (Set.mem_insert_iff.mpr (Or.inl rfl))
    simpa only [map_one] using hm
  | cons a T ih =>
    let p : K[X] := X-C a
    let q : K[X] := (T.map (fun z => X-C z)).prod
    have hd : p*q ∣ f-v^2 := by simpa only [Multiset.map_cons,Multiset.prod_cons,p,q] using h
    have hbez : ∃ u w e : K[X], u*p+w*q+e*(2*v)=1 := by
      by_cases ht : a ∈ T
      · have hn : 1 < (a ::ₘ T).count a := by
          rw [Multiset.count_cons_self]
          exact Nat.succ_lt_succ (Multiset.count_pos.mpr ht)
        have he : (2*v).eval a ≠ 0 := by
          simpa using mul_ne_zero h₂ (hv a hn)
        have hc : IsCoprime p (2*v) := (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
          (fun h => he ((dvd_iff_isRoot.mp h) : (2*v).eval a = 0))
        obtain ⟨u,e,heq⟩ := hc
        exact ⟨u,0,e,by simpa only [zero_mul,add_zero] using heq⟩
      · have he := split_product_eval_ne a T ht
        have hc : IsCoprime p q := (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr
          (fun h => he ((dvd_iff_isRoot.mp h) : q.eval a = 0))
        obtain ⟨u,w,heq⟩ := hc
        exact ⟨u,w,0,by simpa only [zero_mul,add_zero] using heq⟩
    obtain ⟨r,hr⟩ := hd
    obtain ⟨u,w,e,he⟩ := hbez
    have hRel : y^2-(I v)^2=(I p*I q)*I r := by
      rw [hy]
      simpa only [map_sub,map_pow,map_mul] using congrArg I hr
    have hBez : I u*I p+I w*I q+I e*(2*I v)=1 := by
      simpa only [map_add,map_mul,map_ofNat,map_one] using congrArg I he
    have hMul : splitPrimitiveIdeal y p v * splitPrimitiveIdeal y q v =
        splitPrimitiveIdeal y (p*q) v := by
      unfold splitPrimitiveIdeal
      rw [map_mul]
      exact same_mumford_product_of_bezout _ _ _ _ _ _ _ _ hRel hBez
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.prod_cons]
    change splitPrimitiveIdeal y (p*q) v = _
    rw [←hMul,show p=X-C a by rfl,splitPrimitiveIdeal_linear_eq]
    have hdq : q ∣ f-v^2 := dvd_trans (dvd_mul_left _ _) ⟨r,hr⟩
    exact congrArg (fun J => splitMumfordPointIdeal y v a * J)
      (ih hdq (fun z hz => hv z (lt_of_lt_of_le hz
        (Multiset.count_le_of_le z (Multiset.le_cons_self T a)))))
end DotFaltMumford
end

-- FaltPrincipalNormSplitFactors
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem principal_span_norm_compatible (a b f : K[X]) (hab : IsCoprime a b) :
    let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
    let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
    let N := a^2-b^2*f
    ∃ v : K[X], N ∣ f-v^2 ∧ Ideal.span ({of₀ a+of₀ b*Y} : Set _) =
      Ideal.span ({of₀ N,Y+of₀ v} : Set _) := by
  obtain ⟨u,v,huv⟩ := hab
  dsimp only
  let N := a^2-b^2*f
  let B := b*(v^2+u^2*f)+2*u*v*a
  let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
  let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
  have hy : Y^2=of₀ f := by
    have hh := AdjoinRoot.eval₂_root (X^2-C f : (K[X])[X])
    simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using hh
  have h : of₀ u*of₀ a+of₀ v*of₀ b=1 := by
    simpa only [map_add,map_mul,map_one] using congrArg of₀ huv
  have hb : b*B=1-u^2*N := by
    calc
      _ = (u*a+v*b)^2-u^2*N := by dsimp [B,N]; ring
      _ = _ := by rw [huv,one_pow]
  have h1 : 1-b*B = N*u^2 := by rw [hb]; ring
  refine ⟨a*B,⟨f*(u^2*(1+b*B))-B^2,?_⟩,?_⟩
  · change f-(a*B)^2 = N*_
    calc
      _ = f*((1-b*B)*(1+b*B))-N*B^2 := by dsimp [N]; ring
      _ = _ := by rw [h1]; ring
  · simpa only [B,map_mul,map_pow,map_add,map_sub,map_ofNat] using
      principal_span_norm_ring (of₀ a) (of₀ b) (of₀ f) Y (of₀ u) (of₀ v) hy h
theorem principal_span_split_factors (a b f : K[X]) (hab : IsCoprime a b)
    (h₂ : (2:K) ≠ 0) (hf : ∀ z : K, f.eval z=0 → f.derivative.eval z ≠ 0)
    (hn : a^2-b^2*f ≠ 0) (hspl : (a^2-b^2*f).Splits) :
    let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
    let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
    let N := a^2-b^2*f
    ∃ v : K[X], N ∣ f-v^2 ∧ Ideal.span ({of₀ a+of₀ b*Y} : Set _) =
      (N.roots.map (DotFaltMumford.splitMumfordPointIdeal Y v)).prod := by
  classical
  dsimp only
  let N := a^2-b^2*f
  let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
  let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
  let D : K[X] := (N.roots.map (fun z => X-C z)).prod
  obtain ⟨v,hdiv,hId⟩ := principal_span_norm_compatible a b f hab
  change N ∣ f-v^2 at hdiv
  have hN : N = C N.leadingCoeff * D := hspl.eq_prod_roots
  have hD : D ∣ f-v^2 := dvd_trans ⟨C N.leadingCoeff,hN.trans (mul_comm _ _)⟩ hdiv
  have hRep (z : K) (hz : 1 < N.roots.count z) : v.eval z ≠ 0 := by
    intro hv
    have hMem : z ∈ N.roots := Multiset.count_pos.mp (by omega)
    have hroot : N.eval z = 0 := (mem_roots hn).mp hMem
    obtain ⟨e,he⟩ := hdiv
    have hd : f.eval z = 0 := by
      have he' := congrArg (fun q : K[X] => q.eval z) he
      simpa only [eval_sub,eval_pow,eval_mul,hroot,zero_mul,hv,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] using he'
    rw [count_roots] at hz
    exact (not_lt.mpr (principal_norm_branch_simple a b f z hab hd (hf z hd) hn)) hz
  have hy : Y^2=of₀ f := by
    have hh := AdjoinRoot.eval₂_root (X^2-C f : (K[X])[X])
    simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using hh
  refine ⟨v,hdiv,?_⟩
  rw [hId]
  change Ideal.span ({of₀ N,Y+of₀ v} : Set _) = _
  have he := DotFaltMumford.splitPrimitiveIdeal_root_multiset_allow_branch Y f v N.roots hy h₂ hD hRep
  change Ideal.span ({of₀ D,Y+of₀ v} : Set _) = _ at he
  have hm : of₀ N = of₀ (C N.leadingCoeff)*of₀ D :=
    (congrArg of₀ hN).trans (map_mul of₀ _ _)
  rw [←he,hm]
  rw [Ideal.span_insert,Ideal.span_insert,
    Ideal.span_singleton_mul_left_unit ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr hn))).map of₀)]
end DotFaltReciprocity
end

-- FaltPrincipalNormOrdinate
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem principal_span_norm_compatible_ordinate (a b f : K[X]) (hab : IsCoprime a b) :
    let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
    let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
    let N := a^2-b^2*f
    ∃ v : K[X], N ∣ f-v^2 ∧
      (∀ z : K, N.eval z=0 → b.eval z ≠ 0 ∧ v.eval z = a.eval z / b.eval z) ∧ Ideal.span ({of₀ a+of₀ b*Y} : Set _) =
      Ideal.span ({of₀ N,Y+of₀ v} : Set _) := by
  obtain ⟨u,v,huv⟩ := hab
  dsimp only
  let N := a^2-b^2*f
  let B := b*(v^2+u^2*f)+2*u*v*a
  let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
  let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
  have hy : Y^2=of₀ f := by
    have hh := AdjoinRoot.eval₂_root (X^2-C f : (K[X])[X])
    simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using hh
  have h : of₀ u*of₀ a+of₀ v*of₀ b=1 := by
    simpa only [map_add,map_mul,map_one] using congrArg of₀ huv
  have hb : b*B=1-u^2*N := by
    calc
      _ = (u*a+v*b)^2-u^2*N := by dsimp [B,N]; ring
      _ = _ := by rw [huv,one_pow]
  have h1 : 1-b*B = N*u^2 := by rw [hb]; ring
  refine ⟨a*B,⟨f*(u^2*(1+b*B))-B^2,?_⟩,?_,?_⟩
  · change f-(a*B)^2 = N*_
    calc
      _ = f*((1-b*B)*(1+b*B))-N*B^2 := by dsimp [N]; ring
      _ = _ := by rw [h1]; ring
  · intro z hz
    change N.eval z = 0 at hz
    have h1z : b.eval z * B.eval z = 1 := by
      have h' := congrArg (fun p : K[X] => p.eval z) hb
      simpa only [eval_mul,eval_sub,eval_one,hz,mul_zero,sub_zero] using h'
    have hbz : b.eval z ≠ 0 := by
      intro h0
      rw [h0,zero_mul] at h1z
      exact zero_ne_one h1z
    refine ⟨hbz, (eq_div_iff hbz).mpr ?_⟩
    calc
      _ = a.eval z * (b.eval z * B.eval z) := by rw [eval_mul]; ring
      _ = _ := by rw [h1z, mul_one]
  · simpa only [B,map_mul,map_pow,map_add,map_sub,map_ofNat] using
      principal_span_norm_ring (of₀ a) (of₀ b) (of₀ f) Y (of₀ u) (of₀ v) hy h
theorem principal_span_split_factors_ordinate (a b f : K[X]) (hab : IsCoprime a b)
    (h₂ : (2:K) ≠ 0) (hf : ∀ z : K, f.eval z=0 → f.derivative.eval z ≠ 0)
    (hn : a^2-b^2*f ≠ 0) (hspl : (a^2-b^2*f).Splits) :
    let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
    let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
    let N := a^2-b^2*f
    ∃ v : K[X], N ∣ f-v^2 ∧
      (∀ z : K, N.eval z=0 → b.eval z ≠ 0 ∧ v.eval z = a.eval z / b.eval z) ∧ Ideal.span ({of₀ a+of₀ b*Y} : Set _) =
      (N.roots.map (DotFaltMumford.splitMumfordPointIdeal Y v)).prod := by
  classical
  dsimp only
  let N := a^2-b^2*f
  let Y := AdjoinRoot.root (X^2-C f : (K[X])[X])
  let of₀ := AdjoinRoot.of (X^2-C f : (K[X])[X])
  let D : K[X] := (N.roots.map (fun z => X-C z)).prod
  obtain ⟨v,hdiv,hcoord,hId⟩ := principal_span_norm_compatible_ordinate a b f hab
  change N ∣ f-v^2 at hdiv
  have hN : N = C N.leadingCoeff * D := hspl.eq_prod_roots
  have hD : D ∣ f-v^2 := dvd_trans ⟨C N.leadingCoeff,hN.trans (mul_comm _ _)⟩ hdiv
  have hRep (z : K) (hz : 1 < N.roots.count z) : v.eval z ≠ 0 := by
    intro hv
    have hMem : z ∈ N.roots := Multiset.count_pos.mp (by omega)
    have hroot : N.eval z = 0 := (mem_roots hn).mp hMem
    obtain ⟨e,he⟩ := hdiv
    have hd : f.eval z = 0 := by
      have he' := congrArg (fun q : K[X] => q.eval z) he
      simpa only [eval_sub,eval_pow,eval_mul,hroot,zero_mul,hv,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero] using he'
    rw [count_roots] at hz
    exact (not_lt.mpr (principal_norm_branch_simple a b f z hab hd (hf z hd) hn)) hz
  have hy : Y^2=of₀ f := by
    have hh := AdjoinRoot.eval₂_root (X^2-C f : (K[X])[X])
    simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] using hh
  refine ⟨v,hdiv,hcoord,?_⟩
  rw [hId]
  change Ideal.span ({of₀ N,Y+of₀ v} : Set _) = _
  have he := DotFaltMumford.splitPrimitiveIdeal_root_multiset_allow_branch Y f v N.roots hy h₂ hD hRep
  change Ideal.span ({of₀ D,Y+of₀ v} : Set _) = _ at he
  have hm : of₀ N = of₀ (C N.leadingCoeff)*of₀ D :=
    (congrArg of₀ hN).trans (map_mul of₀ _ _)
  rw [←he,hm]
  rw [Ideal.span_insert,Ideal.span_insert,
    Ideal.span_singleton_mul_left_unit ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr
      (leadingCoeff_ne_zero.mpr hn))).map of₀)]
theorem principal_norm_line_product (a b q f v : K[X])
    (hn : a^2-b^2*f ≠ 0)
    (hcoord : ∀ z : K, (a^2-b^2*f).eval z=0 →
      b.eval z ≠ 0 ∧ v.eval z = a.eval z / b.eval z) :
    rootEval (a^2-b^2*f) b *
      (((a^2-b^2*f).roots).map (fun z => -v.eval z - q.eval z)).prod =
      rootEval (a^2-b^2*f) (-(a+b*q)) := by
  unfold rootEval
  rw [← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  obtain ⟨hb,hv⟩ := hcoord z ((mem_roots hn).mp hz)
  have hmul := (eq_div_iff hb).mp hv
  simp only [eval_neg,eval_add,eval_mul]
  linear_combination -hmul
end DotFaltReciprocity
end

-- FaltHyperellipticReciprocityElimination
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem hyp_rootEval_eliminate_ordinate (a b q f : K[X])
    (hb : b.Splits) (hw : (a+b*q).Splits) :
    (a+b*q).leadingCoeff^(2*b.natDegree) * rootEval (a+b*q) (a^2-b^2*f) =
      b.leadingCoeff^(2*(a+b*q).natDegree) * rootEval b (a^2-b^2*f) *
        rootEval (a+b*q) (q^2-f) := by
  have h₁ := congrArg (fun z : K => z^2) (rootEval_swap (a+b*q) b hw hb)
  have hs (n : ℕ) : (((-1:K)^n)^2)=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; simp
  simp only [mul_pow,hs,one_mul,←pow_mul,Nat.mul_comm _ 2] at h₁
  rw [hyp_rootEval_norm_on_line,←mul_assoc,h₁,←hyp_rootEval_norm_on_ordinate a b q f]
end DotFaltReciprocity
end

-- FaltHyperellipticReciprocityCross
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem hyp_rootEval_cross (a b q f : K[X])
    (hb : b.Splits) (hw : (a+b*q).Splits)
    (hn : (a^2-b^2*f).Splits) (hf : (q^2-f).Splits) :
    let W := a+b*q
    let N := a^2-b^2*f
    let F := q^2-f
    W.leadingCoeff^(2*b.natDegree) * N.leadingCoeff^W.natDegree *
      b.leadingCoeff^N.natDegree * W.leadingCoeff^F.natDegree * rootEval N W =
      (-1 : K)^(N.natDegree*W.natDegree) *
      (-1 : K)^(b.natDegree*N.natDegree) *
      (-1 : K)^(W.natDegree*F.natDegree) *
      W.leadingCoeff^N.natDegree * F.leadingCoeff^W.natDegree *
      b.leadingCoeff^(2*W.natDegree) * N.leadingCoeff^b.natDegree *
      rootEval N b * rootEval F W := by
  dsimp only
  let W := a+b*q
  let N := a^2-b^2*f
  let F := q^2-f
  have he : W.leadingCoeff^(2*b.natDegree) * rootEval W N =
      b.leadingCoeff^(2*W.natDegree) * rootEval b N * rootEval W F :=
    hyp_rootEval_eliminate_ordinate a b q f hb hw
  have h₁ := rootEval_swap N W hn hw
  have h₂ := rootEval_swap b N hb hn
  have h₃ := rootEval_swap W F hw hf
  change _ = _
  calc
    _ = W.leadingCoeff^(2*b.natDegree) * b.leadingCoeff^N.natDegree *
      W.leadingCoeff^F.natDegree * (N.leadingCoeff^W.natDegree * rootEval N W) := by
      dsimp [W,N,F]
      ring
    _ = (-1 : K)^(N.natDegree*W.natDegree) * W.leadingCoeff^N.natDegree *
        b.leadingCoeff^N.natDegree * W.leadingCoeff^F.natDegree *
        (W.leadingCoeff^(2*b.natDegree) * rootEval W N) := by rw [h₁]; ring
    _ = (-1 : K)^(N.natDegree*W.natDegree) * W.leadingCoeff^N.natDegree *
        b.leadingCoeff^(2*W.natDegree) *
        (b.leadingCoeff^N.natDegree * rootEval b N) *
        (W.leadingCoeff^F.natDegree * rootEval W F) := by rw [he]; ring
    _ = _ := by
      rw [h₂,h₃]
      dsimp [W,N,F]
      ring
end DotFaltReciprocity
end

-- FaltHyperellipticReciprocityLeading
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem hyp_rootEval_cancel_leading
    (a b q f : K[X])
    (hb : b.Splits) (hw : (a+b*q).Splits)
    (hn : (a^2-b^2*f).Splits) (hf : (q^2-f).Splits)
    (hbne : b ≠ 0) (hwne : a+b*q ≠ 0)
    (hnne : a^2-b^2*f ≠ 0) (hfne : q^2-f ≠ 0)
    (L : K)
    (hscale :
      let W := a+b*q
      let N := a^2-b^2*f
      let F := q^2-f
      W.leadingCoeff^(2*b.natDegree) * N.leadingCoeff^W.natDegree *
        b.leadingCoeff^N.natDegree * W.leadingCoeff^F.natDegree *
        q.leadingCoeff^N.natDegree =
      (-1 : K)^(N.natDegree*W.natDegree) *
        (-1 : K)^(b.natDegree*N.natDegree) *
        (-1 : K)^(W.natDegree*F.natDegree) *
        W.leadingCoeff^N.natDegree * F.leadingCoeff^W.natDegree *
        b.leadingCoeff^(2*W.natDegree) * N.leadingCoeff^b.natDegree *
        L^F.natDegree) :
    let W := a+b*q
    let N := a^2-b^2*f
    let F := q^2-f
    q.leadingCoeff^N.natDegree * rootEval N b * rootEval F W =
      L^F.natDegree * rootEval N W := by
  dsimp only at hscale ⊢
  let W := a+b*q
  let N := a^2-b^2*f
  let F := q^2-f
  let A := W.leadingCoeff^(2*b.natDegree) * N.leadingCoeff^W.natDegree *
    b.leadingCoeff^N.natDegree * W.leadingCoeff^F.natDegree
  let B := (-1 : K)^(N.natDegree*W.natDegree) *
    (-1 : K)^(b.natDegree*N.natDegree) * (-1 : K)^(W.natDegree*F.natDegree) *
    W.leadingCoeff^N.natDegree * F.leadingCoeff^W.natDegree *
    b.leadingCoeff^(2*W.natDegree) * N.leadingCoeff^b.natDegree
  have hAB : A*q.leadingCoeff^N.natDegree = B*L^F.natDegree := hscale
  have hc : A * rootEval N W = B * rootEval N b * rootEval F W :=
    hyp_rootEval_cross a b q f hb hw hn hf
  have hB : B ≠ 0 := by
    have hbl := leadingCoeff_ne_zero.mpr hbne
    have hwl : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hwne
    have hnl : N.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hnne
    have hfl : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hfne
    unfold B
    simp [mul_ne_zero,pow_ne_zero,hbl,hwl,hnl,hfl]
  change q.leadingCoeff^N.natDegree * rootEval N b * rootEval F W =
      L^F.natDegree * rootEval N W
  apply mul_left_cancel₀ hB
  calc
    _ = q.leadingCoeff^N.natDegree * (B * rootEval N b * rootEval F W) := by ring
    _ = (A*q.leadingCoeff^N.natDegree) * rootEval N W := by rw [←hc]; ring
    _ = _ := by rw [hAB]; ring
theorem hyp_rootEval_scalar (a q F : K[X]) (k : ℕ)
    (ha : a.Splits) (hF : F.Splits) (hd : F.natDegree = 2*k)
    (hFlead : F.leadingCoeff = q.leadingCoeff^2) :
    q.leadingCoeff^(2*a.natDegree) * rootEval F a =
      a.leadingCoeff^(2*k) * rootEval a F := by
  have h := rootEval_swap F a hF ha
  rw [hd,hFlead,pow_mul] at h
  have he : (-1:K)^(2*k*a.natDegree)=1 := by
    rw [Nat.mul_assoc,pow_mul]
    simp
  simpa only [he,one_mul,←pow_mul] using h
end DotFaltReciprocity
end

-- FaltHyperellipticLeadingBalance
section
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
def leadBalance (n k l e : ℕ) (α β δ γ s L : K) : Prop :=
  δ^(2*e) * α^l * γ^n * δ^k * s^n =
    (-1 : K)^(n*l) * (-1 : K)^(e*n) * (-1 : K)^(l*k) *
      δ^n * β^l * γ^(2*l) * α^e * L^k
private theorem minus_one_even (j : ℕ) : (-1:K)^(2*j)=1 := by
  rw [pow_mul]
  simp
theorem leadBalance_upper (u t e : ℕ) (s L γ : K) :
    leadBalance (2*u) (2*t) u e (L^2) (s^2) L γ s L := by
  unfold leadBalance
  have h₁ : (-1:K)^(2*u*u)=1 := by rw [Nat.mul_assoc]; exact minus_one_even _
  have h₂ : (-1:K)^(e*(2*u))=1 := by rw [Nat.mul_comm e,Nat.mul_assoc]; exact minus_one_even _
  have h₃ : (-1:K)^(u*(2*t))=1 := by rw [Nat.mul_comm u,Nat.mul_assoc]; exact minus_one_even _
  rw [h₁,h₂,h₃]
  simp only [one_mul,←pow_mul]
  ring
theorem leadBalance_tie (t e l : ℕ) (s L γ δ : K)
    (h : l=e+t ∨ L=γ*s ∨ L=-(γ*s)) :
    leadBalance (2*(e+t)) (2*t) l e (L^2) (s^2) δ γ s L := by
  unfold leadBalance
  have h₁ : (-1:K)^(2*(e+t)*l)=1 := by rw [Nat.mul_assoc]; exact minus_one_even _
  have h₂ : (-1:K)^(e*(2*(e+t)))=1 := by
    rw [Nat.mul_comm e,Nat.mul_assoc]; exact minus_one_even _
  have h₃ : (-1:K)^(l*(2*t))=1 := by rw [Nat.mul_comm l,Nat.mul_assoc]; exact minus_one_even _
  rw [h₁,h₂,h₃]
  simp only [one_mul,←pow_mul]
  have he : δ^(2*(e+t)) = δ^(2*e)*δ^(2*t) := by rw [Nat.mul_add,pow_add]
  have hL : L^(2*e)*L^(2*t)=L^(2*(e+t)) := by rw [Nat.mul_add,pow_add]
  have hh : L^(2*l) * (γ^(2*(e+t))*s^(2*(e+t))) =
      s^(2*l)*γ^(2*l)*L^(2*(e+t)) := by
    rcases h with rfl|heq|heq
    · ring
    · rw [heq]
      simp only [mul_pow]
      ring
    · have hs (m : ℕ) : L^(2*m) = (γ*s)^(2*m) := by
        rw [heq,neg_pow,minus_one_even,one_mul]
      rw [hs,hs]
      simp only [mul_pow]
      ring
  calc
    _ = (δ^(2*e)*δ^(2*t))*(L^(2*l)*(γ^(2*(e+t))*s^(2*(e+t)))) := by ring
    _ = δ^(2*(e+t))*(s^(2*l)*γ^(2*l)*L^(2*(e+t))) := by rw [←he,hh]
    _ = _ := by rw [←hL]; ring
theorem leadBalance_lower (t e : ℕ) (ht : 0 < t) (s γ : K) :
    leadBalance (2*(e+t)-1) (2*t) (e+t) e (-(γ^2)) (s^2) (γ*s) γ s γ := by
  unfold leadBalance
  let l := e+t
  let n := 2*l-1
  change (γ*s)^(2*e) * (-(γ^2))^l * γ^n * (γ*s)^(2*t) * s^n =
    (-1 : K)^(n*l) * (-1 : K)^(e*n) * (-1 : K)^(l*(2*t)) *
      (γ*s)^n * (s^2)^l * γ^(2*l) * (-(γ^2))^e * γ^(2*t)
  have hodd : (-1:K)^n = -1 := by
    have hn : n=2*(l-1)+1 := by dsimp [n,l]; omega
    rw [hn,pow_succ,minus_one_even,one_mul]
  have h₁ : (-1:K)^(n*l)=(-1)^l := by rw [pow_mul,hodd]
  have h₂ : (-1:K)^(e*n)=(-1)^e := by rw [Nat.mul_comm e,pow_mul,hodd]
  have h₃ : (-1:K)^(l*(2*t))=1 := by
    rw [Nat.mul_comm l,Nat.mul_assoc]; exact minus_one_even _
  have he : (-1:K)^e * (-1)^e = 1 := by
    rw [←pow_add,show e+e=2*e by omega,minus_one_even]
  have hg : γ^(2*l) = γ^(2*e)*γ^(2*t) := by dsimp [l]; rw [Nat.mul_add,pow_add]
  have hs : s^(2*l) = s^(2*e)*s^(2*t) := by dsimp [l]; rw [Nat.mul_add,pow_add]
  rw [h₁,h₂,h₃]
  rw [neg_pow (γ^2),neg_pow (γ^2)]
  simp only [one_mul,mul_one,mul_pow,←pow_mul]
  rw [hg,hs]
  calc
    _ = (-1:K)^l * γ^(2*e)*γ^(2*t)*γ^n*γ^(2*e)*γ^(2*t) *
        s^(2*e)*s^(2*t)*s^n := by ring
    _ = _ := by
      calc
        _ = ((-1:K)^e * (-1)^e) *
          ((-1:K)^l * γ^(2*e)*γ^(2*t)*γ^n*γ^(2*e)*γ^(2*t) *
          s^(2*e)*s^(2*t)*s^n) := by rw [he,one_mul]
        _ = _ := by ring
end DotFaltReciprocity
end

-- FaltHyperellipticActualLeading
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem hyp_actual_leadBalance (t : ℕ) (ht : 0 < t) (a b q f : K[X])
    (hb : b ≠ 0) (hq : q ≠ 0) (hdq : q.natDegree=t)
    (hf : f.Monic) (hdf : f.natDegree=2*t-1) :
    let W := a+b*q
    let N := a^2-b^2*f
    let F := q^2-f
    let L := if b.natDegree+t ≤ a.natDegree then a.leadingCoeff else b.leadingCoeff
    leadBalance N.natDegree F.natDegree W.natDegree b.natDegree
      N.leadingCoeff F.leadingCoeff W.leadingCoeff b.leadingCoeff q.leadingCoeff L := by
  dsimp only
  have hq2 : (q^2).natDegree=2*t := by rw [natDegree_pow,hdq]
  have hltF : f.natDegree < (q^2).natDegree := by omega
  have hdF := natDegree_sub_eq_left_of_natDegree_lt hltF
  have hcF := leadingCoeff_sub_of_degree_lt (degree_lt_degree hltF)
  rw [hq2] at hdF
  rw [leadingCoeff_pow] at hcF
  rw [hdF,hcF]
  have hdB : (b^2*f).natDegree=2*b.natDegree+(2*t-1) := by
    rw [natDegree_mul (pow_ne_zero _ hb) hf.ne_zero,natDegree_pow,hdf]
  have hdA := natDegree_pow a 2
  have hdW : (b*q).natDegree=b.natDegree+t := by rw [natDegree_mul hb hq,hdq]
  rcases lt_trichotomy (b.natDegree+t) a.natDegree with ha|ha|ha
  · have hn : (b^2*f).natDegree < (a^2).natDegree := by omega
    have hw : (b*q).natDegree < a.natDegree := by omega
    rw [if_pos (le_of_lt ha),natDegree_sub_eq_left_of_natDegree_lt hn,hdA,
      leadingCoeff_sub_of_degree_lt (degree_lt_degree hn),leadingCoeff_pow,
      natDegree_add_eq_left_of_natDegree_lt hw,leadingCoeff_add_of_degree_lt' (degree_lt_degree hw)]
    exact leadBalance_upper _ _ _ _ _ _
  · have hn : (b^2*f).natDegree < (a^2).natDegree := by omega
    rw [if_pos (le_of_eq ha),natDegree_sub_eq_left_of_natDegree_lt hn,hdA,
      leadingCoeff_sub_of_degree_lt (degree_lt_degree hn),leadingCoeff_pow,←ha]
    apply leadBalance_tie
    by_cases hW : (a+b*q).natDegree=b.natDegree+t
    · exact Or.inl hW
    · have hle : (a+b*q).natDegree ≤ b.natDegree+t :=
        natDegree_add_le_of_degree_le (by omega) (by omega)
      have hzero := coeff_eq_zero_of_natDegree_lt (show (a+b*q).natDegree < b.natDegree+t by omega)
      rw [coeff_add,ha,coeff_natDegree,←ha,←hdW,coeff_natDegree,leadingCoeff_mul] at hzero
      exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left hzero))
  · have hn : (a^2).natDegree < (b^2*f).natDegree := by omega
    have hw : a.natDegree < (b*q).natDegree := by omega
    rw [if_neg (not_le.mpr ha),natDegree_sub_eq_right_of_natDegree_lt hn,hdB,
      leadingCoeff_sub_of_degree_lt' (degree_lt_degree hn),leadingCoeff_mul,
      leadingCoeff_pow,hf.leadingCoeff,mul_one,
      natDegree_add_eq_right_of_natDegree_lt hw,hdW,
      leadingCoeff_add_of_degree_lt (degree_lt_degree hw),leadingCoeff_mul]
    rw [show 2*b.natDegree+(2*t-1)=2*(b.natDegree+t)-1 by omega]
    exact leadBalance_lower t b.natDegree ht _ _
end DotFaltReciprocity
end

-- FaltHyperellipticRootReciprocityExact
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
theorem hyp_reciprocity_root_products (t : ℕ) (ht : 0 < t) (a b q f : K[X])
    (hb : b ≠ 0) (hq : q ≠ 0) (hdq : q.natDegree=t)
    (hf : f.Monic) (hdf : f.natDegree=2*t-1) (hw : a+b*q ≠ 0)
    (hbs : b.Splits) (hws : (a+b*q).Splits)
    (hns : (a^2-b^2*f).Splits) (hfs : (q^2-f).Splits) :
    let W := a+b*q
    let N := a^2-b^2*f
    let F := q^2-f
    let L := if b.natDegree+t ≤ a.natDegree then a.leadingCoeff else b.leadingCoeff
    q.leadingCoeff^N.natDegree * rootEval N b * rootEval F W =
      L^F.natDegree * rootEval N W := by
  have hn : a^2-b^2*f ≠ 0 := by
    intro h
    have hd := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_pow,natDegree_mul (pow_ne_zero _ hb) hf.ne_zero,natDegree_pow,hdf] at hd
    omega
  have hF : q^2-f ≠ 0 := by
    intro h
    have hd := congrArg natDegree (sub_eq_zero.mp h)
    rw [natDegree_pow,hdq,hdf] at hd
    omega
  dsimp only
  apply hyp_rootEval_cancel_leading a b q f hbs hws hns hfs hb hw hn hF
  have he := hyp_actual_leadBalance t ht a b q f hb hq hdq hf hdf
  dsimp only at he
  exact he
end DotFaltReciprocity
end

-- FaltPrincipalNormPencilRatio
section
open Polynomial
namespace DotFaltReciprocity
variable {K : Type*} [Field K]
noncomputable def principalPencilProduct (N v q : K[X]) : K :=
  (N.roots.map fun z => v.eval z + q.eval z).prod
theorem principalPencilProduct_mul (a b q f v : K[X])
    (hn : a^2-b^2*f ≠ 0)
    (hcoord : ∀ z : K, (a^2-b^2*f).eval z=0 →
      b.eval z ≠ 0 ∧ v.eval z = a.eval z / b.eval z) :
    rootEval (a^2-b^2*f) b * principalPencilProduct (a^2-b^2*f) v q =
      rootEval (a^2-b^2*f) (a+b*q) := by
  unfold rootEval principalPencilProduct
  rw [← Multiset.prod_map_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  obtain ⟨hb,hv⟩ := hcoord z ((mem_roots hn).mp hz)
  have hmul := (eq_div_iff hb).mp hv
  simp only [eval_add,eval_mul]
  linear_combination hmul
theorem principalPencilRatio (t : ℕ) (ht : 0 < t) (a b f v q r : K[X])
    (hb : b ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hdq : q.natDegree=t) (hdr : r.natDegree=t)
    (hf : f.Monic) (hdf : f.natDegree=2*t-1)
    (hwq : a+b*q ≠ 0) (hwr : a+b*r ≠ 0)
    (hbs : b.Splits) (hwqs : (a+b*q).Splits) (hwrs : (a+b*r).Splits)
    (hfsq : (q^2-f).Splits) (hfsr : (r^2-f).Splits)
    (hn : a^2-b^2*f ≠ 0) (hns : (a^2-b^2*f).Splits)
    (hcoord : ∀ z : K, (a^2-b^2*f).eval z=0 →
      b.eval z ≠ 0 ∧ v.eval z = a.eval z / b.eval z) :
    let N := a^2-b^2*f
    q.leadingCoeff^N.natDegree * rootEval (q^2-f) (a+b*q) * principalPencilProduct N v r =
      r.leadingCoeff^N.natDegree * rootEval (r^2-f) (a+b*r) * principalPencilProduct N v q := by
  classical
  dsimp only
  let N := a^2-b^2*f
  have hB : rootEval N b ≠ 0 := by
    unfold rootEval
    have hprod (S : Multiset K) (h : ∀ z ∈ S, b.eval z ≠ 0) :
        (S.map b.eval).prod ≠ 0 := by
      induction S using Multiset.induction_on with
      | empty => simp
      | cons x T ih =>
        rw [Multiset.map_cons, Multiset.prod_cons]
        exact mul_ne_zero (h x (by simp)) (ih (fun z hz => h z (by simp [hz])))
    apply hprod
    intro z hz
    exact (hcoord z ((mem_roots hn).mp hz)).1
  have hdeg (s : K[X]) (hd : s.natDegree=t) : (s^2-f).natDegree=2*t := by
    have hh : (s^2).natDegree=2*t := by rw [natDegree_pow,hd]
    rw [natDegree_sub_eq_left_of_natDegree_lt (show f.natDegree < (s^2).natDegree by omega),hh]
  let L := if b.natDegree+t ≤ a.natDegree then a.leadingCoeff else b.leadingCoeff
  have step (s : K[X]) (hs : s ≠ 0) (hd : s.natDegree=t)
      (hws : a+b*s ≠ 0) (hwss : (a+b*s).Splits) (hfss : (s^2-f).Splits) :
      s.leadingCoeff^N.natDegree * rootEval (s^2-f) (a+b*s) =
        L^(2*t) * principalPencilProduct N v s := by
    have he := hyp_reciprocity_root_products t ht a b s f hb hs hd hf hdf hws hbs hwss hns hfss
    change _ * rootEval N b * _ = L^(s^2-f).natDegree * _ at he
    rw [hdeg s hd, ← principalPencilProduct_mul a b s f v hn hcoord] at he
    apply mul_left_cancel₀ hB
    linear_combination he
  change q.leadingCoeff^N.natDegree * rootEval (q^2-f) (a+b*q) * _ =
    r.leadingCoeff^N.natDegree * rootEval (r^2-f) (a+b*r) * _
  rw [step q hq hdq hwq hwqs hfsq,step r hr hdr hwr hwrs hfsr]
  ring
end DotFaltReciprocity
end

-- FaltPrincipalPencilDetRatio
section
open Polynomial
namespace DotFaltReciprocity
variable {K L : Type*} [Field K] [Field L]
noncomputable def monicPencilRelation (F : K[X]) : K[X] :=
  F * C F.leadingCoeff⁻¹
noncomputable def pencilDet (F W : K[X]) : K :=
  Algebra.norm K (AdjoinRoot.mk (monicPencilRelation F) W)
theorem map_pencilDet (e : K →+* L) (F W : K[X]) (hF : F ≠ 0) :
    e (pencilDet F W) = pencilDet (F.map e) (W.map e) := by
  unfold pencilDet
  have hM : (monicPencilRelation F).Monic := monic_mul_leadingCoeff_inv hF
  rw [map_norm_mk e _ _ hM]
  have he : (monicPencilRelation F).map e = monicPencilRelation (F.map e) := by
    simp only [monicPencilRelation, Polynomial.map_mul, Polynomial.map_C,
      leadingCoeff_map_of_injective e.injective, map_inv₀]
  exact congrArg (fun P : L[X] => Algebra.norm L (AdjoinRoot.mk P (W.map e))) he
theorem pencilDet_eq_rootEval (F W : K[X]) (hF : F ≠ 0) (hFs : F.Splits) :
    pencilDet F W = rootEval F W := by
  unfold pencilDet
  have hM : (monicPencilRelation F).Monic := monic_mul_leadingCoeff_inv hF
  have hMS : (monicPencilRelation F).Splits := hFs.mul (Splits.C _)
  rw [norm_mk_eq_rootEval_of_split _ _ hM hMS]
  unfold rootEval monicPencilRelation
  rw [mul_comm F (C _), roots_C_mul F
    (inv_ne_zero (leadingCoeff_ne_zero.mpr hF))]
theorem map_pencilDet_eq_rootEval (e : K →+* L) (F W : K[X]) (hF : F ≠ 0)
    (hs : (F.map e).Splits) :
    e (pencilDet F W) = rootEval (F.map e) (W.map e) := by
  rw [map_pencilDet e F W hF,
    pencilDet_eq_rootEval _ _ (Polynomial.map_ne_zero hF) hs]
theorem principalPencilDetRatio (t : ℕ) (ht : 0 < t) (a b f v q r : K[X])
    (hb : b ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hdq : q.natDegree=t) (hdr : r.natDegree=t)
    (hf : f.Monic) (hdf : f.natDegree=2*t-1)
    (hwq : a+b*q ≠ 0) (hwr : a+b*r ≠ 0)
    (hbs : b.Splits) (hwqs : (a+b*q).Splits) (hwrs : (a+b*r).Splits)
    (hfsq : (q^2-f).Splits) (hfsr : (r^2-f).Splits)
    (hn : a^2-b^2*f ≠ 0) (hns : (a^2-b^2*f).Splits)
    (hcoord : ∀ z : K, (a^2-b^2*f).eval z=0 →
      b.eval z ≠ 0 ∧ v.eval z = a.eval z / b.eval z) :
    let N := a^2-b^2*f
    q.leadingCoeff^N.natDegree * pencilDet (q^2-f) (a+b*q) * principalPencilProduct N v r =
      r.leadingCoeff^N.natDegree * pencilDet (r^2-f) (a+b*r) * principalPencilProduct N v q := by
  dsimp only
  have hsec (s : K[X]) (hs : s.natDegree=t) : s^2-f ≠ 0 := by
    intro he
    have he' := congrArg natDegree (sub_eq_zero.mp he)
    rw [natDegree_pow, hs, hdf] at he'
    omega
  rw [pencilDet_eq_rootEval _ _ (hsec q hdq) hfsq,
    pencilDet_eq_rootEval _ _ (hsec r hdr) hfsr]
  exact principalPencilRatio t ht a b f v q r hb hq hr hdq hdr hf hdf hwq hwr
    hbs hwqs hwrs hfsq hfsr hn hns hcoord
end DotFaltReciprocity
end
