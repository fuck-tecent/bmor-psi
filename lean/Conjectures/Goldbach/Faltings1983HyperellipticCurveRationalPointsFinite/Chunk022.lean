import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk021

-- FaltPadicActualIntegralAffineBound
section
namespace DotFaltActualTensorJet
open DotFaltBadPrimeScale DotFaltIntegralJet DotFaltActualAntidiagonal
open DotFaltAffineCatalan DotFaltOverlap DotFaltAuxiliarySection
open Polynomial
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padic_actual_integral_affine_bound
    {g A B : ℕ} (c : ℤ) (w : NumeratorColumn g A B → ℤ) (m i j : ℕ)
    (hN : affineColumnNumerator (c:ℚ) w ∈ (affineAntidiagonalIdeal g (c:ℚ))^m)
    (x y x' y' : ℤ_[p]) (hc : (c:ℤ_[p]) ≠ 0)
    (hxy : y^2=x^(2*g+1)+(c:ℤ_[p]))
    (hxy' : y'^2=x'^(2*g+1)+(c:ℤ_[p]))
    (e : ℤ_[p] →+* ℚ_[p]) (he : Function.Injective e) :
    let C₀ := (2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p])).valuation
    ‖evalFour (![x,y,x',y'] : Fin 4 → ℤ_[p])
      (freeMixed (2*g+1) i j (freeColumnNumerator w))‖ ≤
      ((p:ℝ)^(2*C₀+1)*max ‖x'-x‖ ‖y'+y‖)^(m-(i+j)) := by
  let C₀ : ℕ := (2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p])).valuation
  let J : ℤ_[p] := evalFour (![x,y,x',y'] : Fin 4 → ℤ_[p])
      (freeMixed (2*g+1) i j (freeColumnNumerator w))
  change ‖J‖ ≤ ((p:ℝ)^(2*C₀+1)*max ‖x'-x‖ ‖y'+y‖)^(m-(i+j))
  have hp : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero
  have hCL : C₀+1 ≤ 2*C₀+1 := by omega
  rcases affine_reflected_derivative_small (2*g) (c:ℤ_[p]) x y hxy hc with h | h
  · obtain ⟨a,u,ha,hu⟩ := h
    refine affine_near_far_bound (x'-x) (y'+y) J (2*C₀+1) (C₀+1) _ hCL ?_
    intro t s ht hs
    have hx' : x + (p:ℤ_[p])^(2*C₀+1)*t = x' := by rw [← ht]; ring
    have hy' : -y + (p:ℤ_[p])^(C₀+1)*s = y' := by rw [← hs]; ring
    have hJ : (if false then -(centeredPower x (2*g+1)) else
        centeredPower (-y) 2).coeff 1 = (p:ℤ_[p])^a*(u:ℤ_[p]) := by
      change (centeredPower (-y) (1+1)).coeff 1 = _
      rw [centeredPower_one_succ]
      simpa only [Nat.cast_one, pow_one, one_add_one_eq_two] using hu
    have hb := padic_actual_scaled_affine_bound c w m i j hN x y hxy false C₀ a ha
      (u:ℤ_[p]) (↑(u⁻¹):ℤ_[p]) u.mul_inv hp hJ t s
      (by simpa [hx',hy'] using hxy') e he
    simpa [J,hx',hy'] using hb
  · obtain ⟨a,u,ha,hu⟩ := h
    rw [max_comm]
    refine affine_near_far_bound (y'+y) (x'-x) J (2*C₀+1) (C₀+1) _ hCL ?_
    intro t s ht hs
    have hx' : x + (p:ℤ_[p])^(C₀+1)*s = x' := by rw [← hs]; ring
    have hy' : -y + (p:ℤ_[p])^(2*C₀+1)*t = y' := by rw [← ht]; ring
    have hJ : (if true then -(centeredPower x (2*g+1)) else
        centeredPower (-y) 2).coeff 1 = (p:ℤ_[p])^a*(u:ℤ_[p]) := by
      simpa only [ite_true, coeff_neg, centeredPower_one_succ] using hu
    have hb := padic_actual_scaled_affine_bound c w m i j hN x y hxy true C₀ a ha
      (u:ℤ_[p]) (↑(u⁻¹):ℤ_[p]) u.mul_inv hp hJ t s
      (by simpa [hx',hy'] using hxy') e he
    simpa [J,hx',hy'] using hb
end DotFaltActualTensorJet
end

-- FaltPadicAllChartsRoth
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
open scoped Padic BigOperators
variable {p : ℕ} [Fact (Nat.Prime p)]
noncomputable def padicRothLoss (p g : ℕ) [Fact (Nat.Prime p)] (c : ℤ) : ℝ :=
  let C := (2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p])).valuation
  if C=0 then 1 else (p:ℝ)^(2*C+1)
theorem one_le_padicRothLoss (g : ℕ) (c : ℤ) : 1 ≤ padicRothLoss p g c := by
  unfold padicRothLoss
  dsimp only
  split
  · rfl
  · have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
    exact one_le_pow₀ hp
theorem padic_affine_field_bound {g A B : ℕ} (m i j : ℕ) (c : ℤ) (hc : c ≠ 0)
    (w : NumeratorColumn g A B → ℤ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (x y x' y' : ℚ_[p]) (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1)
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hxy' : y'^2=x'^(2*g+1)+(c:ℚ_[p])) :
    ‖evalFour (![x,y,x',y'] : Fin 4 → ℚ_[p]) (freeMixed (2*g+1) i j (freeColumnNumerator w))‖ ≤
      (padicRothLoss p g c * max ‖x'-x‖ ‖y'+y‖)^(m-(i+j)) := by
  let X : ℤ_[p] := ⟨x,hx⟩
  let Y : ℤ_[p] := ⟨y,padic_affine_ordinate_integral g c x y hxy hx⟩
  let X' : ℤ_[p] := ⟨x',hx'⟩
  let Y' : ℤ_[p] := ⟨y',padic_affine_ordinate_integral g c x' y' hxy' hx'⟩
  let e : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have he : Function.Injective e := Subtype.coe_injective
  have h₁ : Y^2=X^(2*g+1)+(c:ℤ_[p]) := Subtype.ext hxy
  have h₂ : Y'^2=X'^(2*g+1)+(c:ℤ_[p]) := Subtype.ext hxy'
  have hc' : (c:ℤ_[p]) ≠ 0 := by exact_mod_cast hc
  let P := freeMixed (2*g+1) i j (freeColumnNumerator w)
  let J := evalFour (![X,Y,X',Y'] : Fin 4 → ℤ_[p]) P
  have hcoe : (J:ℚ_[p]) = evalFour (![x,y,x',y'] : Fin 4 → ℚ_[p]) P := by
    rw [show J = evalFour (![X,Y,X',Y'] : Fin 4 → ℤ_[p]) P from rfl,
      evalFour_support,evalFour_support, PadicInt.coe_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_intCast]
    rfl
  rw [← hcoe,PadicInt.norm_coe]
  change ‖J‖ ≤ (padicRothLoss p g c *
      max ‖((X'-X : ℤ_[p]):ℚ_[p])‖ ‖((Y'+Y : ℤ_[p]):ℚ_[p])‖)^(m-(i+j))
  rw [PadicInt.norm_coe,PadicInt.norm_coe]
  unfold padicRothLoss
  dsimp only
  split
  · rename_i hgood
    rw [one_mul]
    exact padic_actual_good_integral_affine_bound c w m i j hN X Y X' Y' hc' h₁ h₂ hgood e he
  · exact padic_actual_integral_affine_bound c w m i j hN X Y X' Y' hc' h₁ h₂ e he
noncomputable def padicRothScaleAt (g : ℕ) (x y : ℚ_[p]) : ℚ_[p] :=
  if ‖x‖ ≤ 1 then 1 else y*(x⁻¹)^(g+1)
noncomputable def padicRothDistance (g : ℕ) (x y x' y' : ℚ_[p]) : ℝ :=
  if ‖x‖ ≤ 1 then
    if ‖x'‖ ≤ 1 then max ‖x'-x‖ ‖y'+y‖ else 1
  else
    if ‖x'‖ ≤ 1 then 1 else
      max ‖x'⁻¹-x⁻¹‖ ‖y'*(x'⁻¹)^(g+1)+y*(x⁻¹)^(g+1)‖
theorem padic_all_charts_roth_bound {g A B : ℕ} (m i j : ℕ) (c : ℤ) (hc : c ≠ 0)
    (w : NumeratorColumn g A B → ℤ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (x y x' y' : ℚ_[p])
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hxy' : y'^2=x'^(2*g+1)+(c:ℚ_[p])) :
    let P := freeMixed (2*g+1) i j (freeColumnNumerator w)
    ‖((padicRothScaleAt g x y)^(A+2*(2*g)*i) *
       (padicRothScaleAt g x' y')^(B+2*(2*g)*j)) *
      evalFour (![x,y,x',y'] : Fin 4 → ℚ_[p]) P‖ ≤
      (padicRothLoss p g c * padicRothDistance g x y x' y')^(m-(i+j)) := by
  intro P
  have hC := one_le_padicRothLoss (p:=p) g c
  obtain ⟨hA,hB⟩ := freeColumnNumerator_support w
  obtain ⟨hA',hB'⟩ := freeMixed_support (d:=2*g+1) (by omega) i j _ hA hB
  by_cases h : ‖x‖ ≤ 1 <;> by_cases h' : ‖x'‖ ≤ 1
  · simpa only [padicRothScaleAt,padicRothDistance,ite_eq_left h,ite_eq_left h',one_pow,one_mul] using
      padic_affine_field_bound m i j c hc w hN x y x' y' h h' hxy hxy'
  · let X : ℤ_[p] := ⟨x,h⟩
    let Y : ℤ_[p] := ⟨y,padic_affine_ordinate_integral g c x y hxy h⟩
    simp only [padicRothScaleAt,padicRothDistance,ite_eq_left h,ite_eq_right h',one_pow,one_mul,mul_one]
    exact (padic_mixed_field_bound (g:=g) m c P
      (by simpa only [Nat.add_sub_cancel] using hB') X Y x' y' (lt_of_not_ge h') hxy').trans
      (one_le_pow₀ hC)
  · let X' : ℤ_[p] := ⟨x',h'⟩
    let Y' : ℤ_[p] := ⟨y',padic_affine_ordinate_integral g c x' y' hxy' h'⟩
    simp only [padicRothScaleAt,padicRothDistance,ite_eq_right h,ite_eq_left h',one_pow,mul_one]
    exact (padic_mixed_field_bound_left (g:=g) c P
      (by simpa only [Nat.add_sub_cancel] using hA') X' Y' x y (lt_of_not_ge h) hxy).trans
      (one_le_pow₀ hC)
  · simp only [padicRothScaleAt,padicRothDistance,ite_eq_right h,ite_eq_right h']
    refine (padic_reciprocal_field_bound m i j c w hN x y x' y'
      (lt_of_not_ge h) (lt_of_not_ge h') hxy hxy').trans ?_
    exact pow_le_pow_left₀ ((norm_nonneg _).trans (le_max_left _ _))
      (le_mul_of_one_le_left ((norm_nonneg _).trans (le_max_left _ _)) hC) _
theorem padicRothScaleAt_norm_sq (g : ℕ) (c : ℤ) (x y : ℚ_[p])
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) :
    ‖padicRothScaleAt g x y‖^2 = (max 1 ‖x‖)⁻¹ := by
  by_cases h : ‖x‖ ≤ 1
  · simp [padicRothScaleAt,h,max_eq_left h]
  · have hx : 1 < ‖x‖ := lt_of_not_ge h
    obtain ⟨_,_,_,_,_,_,hv⟩ := padic_reciprocal_density g c x y hxy hx
    rw [padicRothScaleAt,ite_eq_right h,max_eq_right hx.le]
    exact hv.trans (norm_inv x)
end DotFaltActualTensorJet
end

-- FaltPadicGoodPrimeCriterion
section
namespace DotFaltBadPrimeScale
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem valuation_intCast_zero_of_not_dvd (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    (a : ℤ_[p]).valuation = 0 := by
  have ha0 : a ≠ 0 := fun hz => ha (hz.symm ▸ dvd_zero _)
  have ha' : (a : ℤ_[p]) ≠ 0 := by exact_mod_cast ha0
  by_contra h
  have hx := (PadicInt.mem_span_pow_iff_le_valuation (a : ℤ_[p]) ha' 1).2
    (Nat.one_le_iff_ne_zero.mpr h)
  have hd := Ideal.mem_span_singleton.mp hx
  have hd' := (PadicInt.pow_p_dvd_int_iff (p := p) 1 a).mp hd
  exact ha (by simpa using hd')
end DotFaltBadPrimeScale
end

-- FaltPadicSquaredHeightBound
section
namespace DotFaltActualTensorJet
open DotFaltIntegralJet DotFaltActualAntidiagonal DotFaltAuxiliarySection
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
theorem padicRothLoss_eq_one_of_not_dvd (g : ℕ) (c : ℤ)
    (h : ¬ (p:ℤ) ∣ 2*(2*(g:ℤ)+1)*c) : padicRothLoss p g c = 1 := by
  have hv := DotFaltBadPrimeScale.valuation_intCast_zero_of_not_dvd
    (p:=p) (2*(2*(g:ℤ)+1)*c) h
  have hv' : (2*(((2*g:ℕ):ℤ_[p])+1)*(c:ℤ_[p])).valuation = 0 := by
    push_cast at hv ⊢
    norm_num at hv ⊢
    exact hv
  unfold padicRothLoss
  dsimp only
  rw [ite_eq_left hv']
theorem padic_roth_squared_height_bound {g A B : ℕ} (m i j : ℕ) (c : ℤ) (hc : c ≠ 0)
    (w : NumeratorColumn g A B → ℤ)
    (hN : affineColumnNumerator c w ∈ (affineAntidiagonalIdeal g c)^m)
    (x y x' y' : ℚ_[p])
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hxy' : y'^2=x'^(2*g+1)+(c:ℚ_[p])) :
    let P := freeMixed (2*g+1) i j (freeColumnNumerator w)
    ‖evalFour (![x,y,x',y'] : Fin 4 → ℚ_[p]) P‖^2 ≤
      (max 1 ‖x‖)^(A+2*(2*g)*i) * (max 1 ‖x'‖)^(B+2*(2*g)*j) *
      ((padicRothLoss p g c * padicRothDistance g x y x' y')^(m-(i+j)))^2 := by
  intro P
  let a := A+2*(2*g)*i
  let b := B+2*(2*g)*j
  let X := max 1 ‖x‖
  let Y := max 1 ‖x'‖
  let J := evalFour (![x,y,x',y'] : Fin 4 → ℚ_[p]) P
  let M := (padicRothLoss p g c * padicRothDistance g x y x' y')^(m-(i+j))
  change ‖J‖^2 ≤ X^a*Y^b*M^2
  have hx : 0 < X := zero_lt_one.trans_le (le_max_left _ _)
  have hy : 0 < Y := zero_lt_one.trans_le (le_max_left _ _)
  have h := padic_all_charts_roth_bound m i j c hc w hN x y x' y' hxy hxy'
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_mul,norm_mul,norm_pow,norm_pow,mul_pow,mul_pow,
    ← pow_mul,← pow_mul, Nat.mul_comm a 2, Nat.mul_comm b 2,
    pow_mul _ 2 a,pow_mul _ 2 b,padicRothScaleAt_norm_sq g c x y hxy,
    padicRothScaleAt_norm_sq g c x' y' hxy'] at hs
  change X⁻¹^a * Y⁻¹^b * ‖J‖^2 ≤ M^2 at hs
  rw [inv_pow,inv_pow,← mul_inv] at hs
  have hpos : 0 < X^a*Y^b := mul_pos (pow_pos hx _) (pow_pos hy _)
  rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ hpos] at hs
  simpa only [mul_comm (M^2)] using hs
end DotFaltActualTensorJet
end

-- FaltPadicProjectiveWedge
section
namespace DotFaltActualTensorJet
open DotFaltLocalInfinityRegular
open scoped Padic
variable {p : ℕ} [Fact (Nat.Prime p)]
abbrev WedgeCoords (g : ℕ) := Fin (g+2) ⊕ Unit
def powOrdinate {R : Type*} [Monoid R] (g : ℕ) (x y : R) : WedgeCoords g → R :=
  Sum.elim (fun k => x^k.val) (fun _ => y)
def reversePowers (g : ℕ) : WedgeCoords g → WedgeCoords g :=
  Sum.map Fin.rev id
theorem reversePowers_involutive (g : ℕ) : Function.Involutive (reversePowers g) := by
  intro k
  cases k <;> simp [reversePowers,Fin.rev_rev]
def IsWedgeMax {ι : Type*} (X Y : ι → ℚ_[p]) (D : ℝ) : Prop :=
  (∀ i j, ‖X i*Y j-X j*Y i‖ ≤ D) ∧
  (∃ i j, ‖X i*Y j-X j*Y i‖ = D)
theorem IsWedgeMax.reindex {ι : Type*} {X Y : ι → ℚ_[p]} {D : ℝ}
    (h : IsWedgeMax X Y D) {e : ι → ι} (he : Function.Surjective e) :
    IsWedgeMax (X ∘ e) (Y ∘ e) D := by
  refine ⟨fun i j => h.1 (e i) (e j), ?_⟩
  obtain ⟨i,j,hij⟩ := h.2
  obtain ⟨i',rfl⟩ := he i
  obtain ⟨j',rfl⟩ := he j
  exact ⟨i',j',hij⟩
theorem IsWedgeMax.swap {ι : Type*} {X Y : ι → ℚ_[p]} {D : ℝ}
    (h : IsWedgeMax X Y D) : IsWedgeMax Y X D := by
  have hEq (i j : ι) : Y i*X j-Y j*X i = X j*Y i-X i*Y j := by ring
  refine ⟨fun i j => by rw [hEq]; exact h.1 j i, ?_⟩
  obtain ⟨i,j,hij⟩ := h.2
  exact ⟨j,i,by rw [hEq]; exact hij⟩
theorem powerOrdinate_wedge_integral (g : ℕ) (x y z w : ℤ_[p]) :
    IsWedgeMax (powOrdinate g (x:ℚ_[p]) (z:ℚ_[p]))
      (powOrdinate g (y:ℚ_[p]) (w:ℚ_[p]))
      (max ‖(y:ℚ_[p])-(x:ℚ_[p])‖ ‖(w:ℚ_[p])-(z:ℚ_[p])‖) := by
  obtain ⟨hle,⟨i,j,hij⟩⟩ := padic_power_ordinate_minor_max (g+2) (by omega) x y z w
  have hh (a : WedgeCoords g) :
      powOrdinate g (x:ℚ_[p]) (z:ℚ_[p]) a = ((powOrdinate g x z a : ℤ_[p]) : ℚ_[p]) := by
    cases a <;> rfl
  have hh' (a : WedgeCoords g) :
      powOrdinate g (y:ℚ_[p]) (w:ℚ_[p]) a = ((powOrdinate g y w a : ℤ_[p]) : ℚ_[p]) := by
    cases a <;> rfl
  refine ⟨fun a b => ?_, ⟨i,j,?_⟩⟩
  · rw [hh,hh,hh',hh',← PadicInt.coe_mul,← PadicInt.coe_mul,← PadicInt.coe_sub,PadicInt.norm_coe]
    simpa only [← PadicInt.coe_sub,PadicInt.norm_coe,powOrdinate] using hle a b
  · rw [hh,hh,hh',hh',← PadicInt.coe_mul,← PadicInt.coe_mul,← PadicInt.coe_sub,PadicInt.norm_coe]
    simpa only [← PadicInt.coe_sub,PadicInt.norm_coe,powOrdinate] using hij
theorem mixedWedgeOne (g : ℕ) (x y u v : ℤ_[p]) (hu : ‖u‖ < 1) :
    IsWedgeMax (powOrdinate g (x:ℚ_[p]) (y:ℚ_[p]))
      (powOrdinate g (u:ℚ_[p]) (v:ℚ_[p]) ∘ reversePowers g) 1 := by
  have hh (a : WedgeCoords g) :
      powOrdinate g (x:ℚ_[p]) (y:ℚ_[p]) a = ((powOrdinate g x y a : ℤ_[p]) : ℚ_[p]) := by
    cases a <;> rfl
  have hh' (a : WedgeCoords g) :
      (powOrdinate g (u:ℚ_[p]) (v:ℚ_[p]) ∘ reversePowers g) a =
      ((powOrdinate g u v (reversePowers g a) : ℤ_[p]) : ℚ_[p]) := by
    change powOrdinate g (u:ℚ_[p]) (v:ℚ_[p]) (reversePowers g a) = _
    generalize reversePowers g a = b
    cases b <;> rfl
  refine ⟨fun a b => ?_,⟨Sum.inl 0,Sum.inl (Fin.last (g+1)),?_⟩⟩
  · rw [hh,hh,hh',hh',← PadicInt.coe_mul,← PadicInt.coe_mul,← PadicInt.coe_sub,PadicInt.norm_coe]
    exact PadicInt.norm_le_one _
  · rw [hh,hh,hh',hh',← PadicInt.coe_mul,← PadicInt.coe_mul,← PadicInt.coe_sub,PadicInt.norm_coe]
    simpa [powOrdinate,reversePowers] using padic_mixed_pivot_minor_unit g x u hu
noncomputable def padicRothTuple (g : ℕ) (x y : ℚ_[p]) : WedgeCoords g → ℚ_[p] :=
  if ‖x‖ ≤ 1 then powOrdinate g x y else
    powOrdinate g x⁻¹ (y*(x⁻¹)^(g+1)) ∘ reversePowers g
theorem padicRothDistance_isWedgeMax (g : ℕ) (c : ℤ) (x y x' y' : ℚ_[p])
    (hxy : y^2=x^(2*g+1)+(c:ℚ_[p])) (hxy' : y'^2=x'^(2*g+1)+(c:ℚ_[p])) :
    IsWedgeMax (padicRothTuple g x (-y)) (padicRothTuple g x' y')
      (padicRothDistance g x y x' y') := by
  by_cases h : ‖x‖ ≤ 1 <;> by_cases h' : ‖x'‖ ≤ 1
  · let X : ℤ_[p] := ⟨x,h⟩
    let Y : ℤ_[p] := ⟨y,padic_affine_ordinate_integral g c x y hxy h⟩
    let X' : ℤ_[p] := ⟨x',h'⟩
    let Y' : ℤ_[p] := ⟨y',padic_affine_ordinate_integral g c x' y' hxy' h'⟩
    simpa only [padicRothTuple,padicRothDistance,ite_eq_left h,ite_eq_left h',
      PadicInt.coe_neg,sub_neg_eq_add] using powerOrdinate_wedge_integral g X X' (-Y) Y'
  · let X : ℤ_[p] := ⟨x,h⟩
    let Y : ℤ_[p] := ⟨y,padic_affine_ordinate_integral g c x y hxy h⟩
    obtain ⟨hu,hv,_,_,_,_,_⟩ := padic_reciprocal_density g c x' y' hxy' (lt_of_not_ge h')
    let U : ℤ_[p] := ⟨x'⁻¹,hu.le⟩
    let V : ℤ_[p] := ⟨y'*(x'⁻¹)^(g+1),hv.le⟩
    simpa only [padicRothTuple,padicRothDistance,ite_eq_left h,ite_eq_right h',
      PadicInt.coe_neg] using mixedWedgeOne g X (-Y) U V hu
  · let X' : ℤ_[p] := ⟨x',h'⟩
    let Y' : ℤ_[p] := ⟨y',padic_affine_ordinate_integral g c x' y' hxy' h'⟩
    obtain ⟨hu,hv,_,_,_,_,_⟩ := padic_reciprocal_density g c x y hxy (lt_of_not_ge h)
    let U : ℤ_[p] := ⟨x⁻¹,hu.le⟩
    let V : ℤ_[p] := ⟨y*(x⁻¹)^(g+1),hv.le⟩
    simpa only [padicRothTuple,padicRothDistance,ite_eq_right h,ite_eq_left h',
      PadicInt.coe_neg,neg_mul] using (mixedWedgeOne g X' Y' U (-V) hu).swap
  · obtain ⟨hu,hv,_,_,_,_,_⟩ := padic_reciprocal_density g c x y hxy (lt_of_not_ge h)
    obtain ⟨hu',hv',_,_,_,_,_⟩ := padic_reciprocal_density g c x' y' hxy' (lt_of_not_ge h')
    let U : ℤ_[p] := ⟨x⁻¹,hu.le⟩
    let V : ℤ_[p] := ⟨y*(x⁻¹)^(g+1),hv.le⟩
    let U' : ℤ_[p] := ⟨x'⁻¹,hu'.le⟩
    let V' : ℤ_[p] := ⟨y'*(x'⁻¹)^(g+1),hv'.le⟩
    simpa only [padicRothTuple,padicRothDistance,ite_eq_right h,ite_eq_right h',
      PadicInt.coe_neg,neg_mul,sub_neg_eq_add] using
      (powerOrdinate_wedge_integral g U U' (-V) V').reindex (reversePowers_involutive g).surjective
end DotFaltActualTensorJet
end

-- FaltGraphSaturationMonic
section
open Polynomial
namespace DotFaltGraphSaturation
variable {R K : Type*} [CommRing R] [CommRing K]
theorem adjoinRoot_map_mk (f : R →+* K) (P : R[X]) (a : R[X]) :
    AdjoinRoot.map f P (P.map f) (dvd_refl _) (AdjoinRoot.mk P a) =
      AdjoinRoot.mk (P.map f) (a.map f) := by
  rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
    ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]
theorem monic_adjoinRoot_map_injective (f : R →+* K) (hf : Function.Injective f)
    (P : R[X]) (hP : P.Monic) :
    Function.Injective (AdjoinRoot.map f P (P.map f) (dvd_refl _)) := by
  intro a b h
  obtain ⟨A,rfl⟩ := (AdjoinRoot.mk_surjective (g:=P)) a
  obtain ⟨B,rfl⟩ := (AdjoinRoot.mk_surjective (g:=P)) b
  simp only [adjoinRoot_map_mk] at h
  have h' := congrArg (AdjoinRoot.modByMonicHom (hP.map f)) h
  simp only [AdjoinRoot.modByMonicHom_mk, ← Polynomial.map_modByMonic f hP] at h'
  have h'' := Polynomial.map_injective f hf h'
  have H : AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P A) =
      AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P B) := by
    simpa only [AdjoinRoot.modByMonicHom_mk] using h''
  exact (AdjoinRoot.mk_leftInverse hP).injective H
end DotFaltGraphSaturation
end

-- FaltGraphSaturationPivot
section
open scoped Pointwise
namespace DotFaltGraphSaturation
variable {R K : Type*} [CommRing R] [CommRing K]
theorem pivot_mul_pow_dvd (w b s n : R) (m : ℕ)
    (hb : w ∣ s*b) (hn : n ∈ (Ideal.span ({w,b} : Set R))^m) :
    w^m ∣ s^m*n := by
  let I : Ideal R := Ideal.span ({w,b} : Set R)
  let J : Ideal R := Ideal.span ({s} : Set R)
  let W : Ideal R := Ideal.span ({w} : Set R)
  have hJW : J*I ≤ W := by
    dsimp [J,I,W]
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨a,ha,t,ht,rfl⟩
    have ha' : a = s := by simpa using ha
    rcases (show t = w ∨ t = b by simpa using ht) with rfl | rfl
    · change a * t ∈ Ideal.span ({t} : Set R)
      rw [Ideal.mem_span_singleton]
      exact dvd_mul_left _ _
    · change a * t ∈ Ideal.span ({w} : Set R)
      rwa [ha',Ideal.mem_span_singleton]
  have hPow : (J*I)^m ≤ W^m := by gcongr
  have hmem : s^m*n ∈ J^m*I^m :=
    Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self s) m) hn
  have h := hPow (by simpa only [mul_pow] using hmem)
  change s^m*n ∈ (Ideal.span ({w} : Set R))^m at h
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
theorem pivot_nilpotent_descent (f : R →+* K) (hf : Function.Injective f)
    (w b s n : R) (m : ℕ) (hw : w^m = 0)
    (hb : f w ∣ f s * f b)
    (hn : f n ∈ (Ideal.span ({f w,f b} : Set K))^m) :
    s^m*n = 0 := by
  have hm : (f w)^m = 0 := by rw [←map_pow,hw,map_zero]
  have h := pivot_mul_pow_dvd (f w) (f b) (f s) (f n) m hb hn
  rw [hm,zero_dvd_iff] at h
  apply hf
  simpa only [map_mul,map_pow,map_zero] using h
end DotFaltGraphSaturation
end

-- FaltGraphSaturationTower
section
open Polynomial
noncomputable section
namespace DotFaltGraphSaturation
variable {R K S : Type*} [CommRing R] [CommRing K] [CommRing S]
private theorem monic_inj_of_eq (f : R →+* K) (hf : Function.Injective f)
    (P : R[X]) (Q : K[X]) (hp : P.Monic) (h : P.map f = Q) (hq : Q ∣ P.map f) :
    Function.Injective (AdjoinRoot.map f P Q hq) := by
  subst Q
  exact monic_adjoinRoot_map_injective f hf P hp
abbrev Trunc (R : Type*) [CommRing R] (m : ℕ) :=
  AdjoinRoot ((X : R[X])^m)
def truncMap (f : R →+* K) (m : ℕ) : Trunc R m →+* Trunc K m :=
  AdjoinRoot.map f _ _ (by simp)
theorem truncMap_inj (f : R →+* K) (hf : Function.Injective f) (m : ℕ) :
    Function.Injective (truncMap f m) := by
  exact monic_inj_of_eq f hf _ _ (monic_X.pow m) (by simp) _
@[simp] theorem truncMap_root (f : R →+* K) (m : ℕ) :
    truncMap f m (AdjoinRoot.root _) = AdjoinRoot.root _ := by simp [truncMap]
theorem trunc_root_pow (m : ℕ) :
    (AdjoinRoot.root ((X:R[X])^m))^m = 0 := by
  simpa only [eval₂_pow, eval₂_X] using AdjoinRoot.eval₂_root ((X:R[X])^m)
def truncLift (f : R →+* S) (w : S) (m : ℕ) (hw : w^m = 0) :
    Trunc R m →+* S :=
  AdjoinRoot.lift f w (by simpa only [eval₂_pow,eval₂_X] using hw)
def rootPowerMap (f : R →+* K) (d : ℕ) (a : R) :
    AdjoinRoot (X^d-C a) →+* AdjoinRoot (X^d-C (f a)) :=
  AdjoinRoot.map f _ _ (by simp)
theorem rootPowerMap_inj (f : R →+* K) (hf : Function.Injective f) (d : ℕ)
    (hd : 0 < d) (a : R) : Function.Injective (rootPowerMap f d a) := by
  exact monic_inj_of_eq f hf _ _ (monic_X_pow_sub_C a hd.ne') (by simp) _
theorem rootPower_eq (d : ℕ) (a : R) :
    (AdjoinRoot.root (X^d-C a))^d = AdjoinRoot.of (X^d-C a) a := by
  apply sub_eq_zero.mp
  have h := (AdjoinRoot.mk_self (f := X^d-C a))
  simpa only [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] using h
def rootPowerLift (f : R →+* S) (w : S) (d : ℕ) (a : R) (hw : w^d = f a) :
    AdjoinRoot (X^d-C a) →+* S :=
  AdjoinRoot.lift f w (by simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] using sub_eq_zero.mpr hw)
end DotFaltGraphSaturation
end
end

-- FaltArchRootMass
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def rootMass (μ : RingSeminorm R) (t : ℝ) (P : R[X]) (hP : P.Monic)
    (z : AdjoinRoot P) : ℝ :=
  ∑ i : Fin P.natDegree, μ ((AdjoinRoot.powerBasisAux' hP).repr z i)*t^i.val
theorem rootMass_nonneg (μ : RingSeminorm R) {t : ℝ} (ht : 0≤t)
    (P : R[X]) (hP : P.Monic) (z : AdjoinRoot P) :
    0≤rootMass μ t P hP z := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (apply_nonneg _ _) (pow_nonneg ht _)
theorem rootMass_repr (P : R[X]) (hP : P.Monic) (z : AdjoinRoot P) :
    (∑ i : Fin P.natDegree, AdjoinRoot.of P ((AdjoinRoot.powerBasisAux' hP).repr z i) *
      (AdjoinRoot.root P)^i.val) = z := by
  have h := (AdjoinRoot.powerBasis' hP).basis.sum_repr z
  have h' := h
  simp only [Algebra.smul_def,AdjoinRoot.algebraMap_eq,PowerBasis.basis_eq_pow] at h'
  exact h'
private theorem seminorm_sum_le {ι : Type*} (ν : RingSeminorm S) (s : Finset ι) (f : ι → S) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (map_add_le_add ν _ _).trans (add_le_add (le_refl _) ih)
theorem rootMass_eval_bound (μ : RingSeminorm R) (ν : RingSeminorm S)
    {t : ℝ} (ht : 0≤t) (h1 : ν 1≤1) (P : R[X]) (hP : P.Monic)
    (E : AdjoinRoot P →+* S) (hbase : ∀ b : R, ν (E (AdjoinRoot.of P b)) ≤ μ b)
    (hroot : ν (E (AdjoinRoot.root P)) ≤ t) (z : AdjoinRoot P) :
    ν (E z) ≤ rootMass μ t P hP z := by
  let f := fun i : Fin P.natDegree =>
    AdjoinRoot.of P ((AdjoinRoot.powerBasisAux' hP).repr z i)*(AdjoinRoot.root P)^i.val
  calc
    ν (E z) = ν (∑ i : Fin P.natDegree, E (f i)) := by
      rw [←map_sum]
      have h : (∑ i : Fin P.natDegree, f i) = z := rootMass_repr P hP z
      rw [h]
    _ ≤ ∑ i : Fin P.natDegree, ν (E (f i)) := seminorm_sum_le ν _ _
    _ ≤ rootMass μ t P hP z := by
      apply Finset.sum_le_sum
      intro i _
      simp only [f,map_mul,map_pow]
      refine (map_mul_le_mul ν _ _).trans ?_
      have hh := (map_pow_le_pow' h1 (E (AdjoinRoot.root P)) i.val).trans
        (pow_le_pow_left₀ (apply_nonneg _ _) hroot _)
      exact mul_le_mul (hbase _) hh (apply_nonneg _ _) (apply_nonneg _ _)
end DotFaltArchRootMass
end

-- FaltArchRootMassBasic
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem rootMass_add_le (μ : RingSeminorm R) (t : ℝ) (ht : 0≤t)
    (P : R[X]) (hP : P.Monic) (x y : AdjoinRoot P) :
    rootMass μ t P hP (x+y) ≤ rootMass μ t P hP x+rootMass μ t P hP y := by
  unfold rootMass
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [←add_mul]
  simp only [map_add,Finsupp.add_apply]
  exact mul_le_mul_of_nonneg_right (map_add_le_add μ _ _) (pow_nonneg ht _)
theorem rootMass_zero (μ : RingSeminorm R) (t : ℝ) (P : R[X]) (hP : P.Monic) :
    rootMass μ t P hP 0 = 0 := by simp [rootMass]
theorem rootMass_finset_sum_le {ι : Type*} (μ : RingSeminorm R) (t : ℝ) (ht : 0≤t)
    (P : R[X]) (hP : P.Monic) (s : Finset ι) (f : ι → AdjoinRoot P) :
    rootMass μ t P hP (∑ i ∈ s, f i) ≤ ∑ i ∈ s, rootMass μ t P hP (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rootMass_zero]
  | insert a s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (rootMass_add_le μ t ht P hP _ _).trans (add_le_add (le_refl _) ih)
theorem rootMass_small_monomial (μ : RingSeminorm R) (t : ℝ) (P : R[X])
    (hP : P.Monic) (b : R) (i : Fin P.natDegree) :
    rootMass μ t P hP (AdjoinRoot.of P b*(AdjoinRoot.root P)^i.val) = μ b*t^i.val := by
  classical
  let B := AdjoinRoot.powerBasisAux' hP
  have he : B i=(AdjoinRoot.root P)^i.val := (AdjoinRoot.powerBasis' hP).basis_eq_pow i
  have hrepr : B.repr (AdjoinRoot.of P b*(AdjoinRoot.root P)^i.val) =
      Finsupp.single i b := by
    rw [←he,←AdjoinRoot.algebraMap_eq,←Algebra.smul_def,map_smul,B.repr_self,
      Finsupp.smul_single,smul_eq_mul,mul_one]
  unfold rootMass
  change (∑ j : Fin P.natDegree, μ (B.repr (AdjoinRoot.of P b*(AdjoinRoot.root P)^i.val) j)*t^j.val) = _
  rw [hrepr]
  rw [Finset.sum_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro j _ hn
    simp [Finsupp.single_eq_of_ne hn]
  · simp
end DotFaltArchRootMass
end

-- FaltArchRootMassProduct
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R] [Nontrivial R]
private theorem power_root_remainder (d n : ℕ) (a : R) :
    let q : R[X] := X^d-C a
    (AdjoinRoot.root q)^n =
      AdjoinRoot.of q (a^(n/d))*(AdjoinRoot.root q)^(n % d) := by
  intro q
  let u := AdjoinRoot.root q
  have h := Nat.mod_add_div n d
  have hd : u^d=AdjoinRoot.of q a := DotFaltGraphSaturation.rootPower_eq d a
  calc
    u^n = u^(n % d+d*(n/d)) :=
      congrArg (fun k : ℕ => u^k) h.symm
    _ = _ := by rw [pow_add,pow_mul,hd,←map_pow,mul_comm]
theorem rootMass_monomial_le (μ : RingSeminorm R) {t : ℝ} (ht : 0≤t) (h1 : μ 1≤1)
    (d : ℕ) (hd : 0<d) (a : R) (ha : μ a≤t^d) (b : R) (n : ℕ) :
    let q : R[X] := X^d-C a
    rootMass μ t q (monic_X_pow_sub_C a hd.ne') (AdjoinRoot.of q b*AdjoinRoot.root q^n) ≤ μ b*t^n := by
  intro q
  let hq : q.Monic := monic_X_pow_sub_C a hd.ne'
  have hdeg : q.natDegree=d := natDegree_X_pow_sub_C a
  let i : Fin q.natDegree := ⟨n % d, by rw [hdeg]; exact Nat.mod_lt _ hd⟩
  have he : AdjoinRoot.of q b*AdjoinRoot.root q^n =
      AdjoinRoot.of q (b*a^(n/d))*AdjoinRoot.root q^i.val := by
    conv_lhs => rw [power_root_remainder d n a]
    rw [←mul_assoc,←map_mul]
  rw [he,rootMass_small_monomial]
  have hpow := (map_pow_le_pow' h1 a (n/d)).trans
    (pow_le_pow_left₀ (apply_nonneg _ _) ha _)
  calc
    _ ≤ (μ b*(t^d)^(n/d))*t^(n % d) := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht _)
      exact (map_mul_le_mul μ _ _).trans (mul_le_mul_of_nonneg_left hpow (apply_nonneg _ _))
    _ = _ := by
      rw [←pow_mul, mul_assoc,←pow_add,Nat.add_comm (d*(n/d)),Nat.mod_add_div]
theorem rootMass_mul_le (μ : RingSeminorm R) {t : ℝ} (ht : 0≤t) (h1 : μ 1≤1)
    (d : ℕ) (hd : 0<d) (a : R) (ha : μ a≤t^d)
    (x y : AdjoinRoot (X^d-C a)) :
    let q : R[X] := X^d-C a
    let hq := monic_X_pow_sub_C a hd.ne'
    rootMass μ t q hq (x*y) ≤ rootMass μ t q hq x * rootMass μ t q hq y := by
  intro q hq
  let v := AdjoinRoot.root q
  let rx := (AdjoinRoot.powerBasisAux' hq).repr x
  let ry := (AdjoinRoot.powerBasisAux' hq).repr y
  let fv := fun (b : R) (k : ℕ) => AdjoinRoot.of q b*v^k
  have hX : (∑ i : Fin q.natDegree, fv (rx i) i.val)=x := rootMass_repr q hq x
  have hY : (∑ j : Fin q.natDegree, fv (ry j) j.val)=y := rootMass_repr q hq y
  have hmul (i j : Fin q.natDegree) :
      fv (rx i) i.val * fv (ry j) j.val = fv (rx i*ry j) (i.val+j.val) := by
    simp only [fv,map_mul,pow_add]
    ring
  have hxy : x*y=∑ i : Fin q.natDegree, ∑ j : Fin q.natDegree,
      fv (rx i*ry j) (i.val+j.val) := by
    rw [←hX,←hY,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hmul i j
  rw [hxy]
  refine (rootMass_finset_sum_le μ t ht q hq _ _).trans ?_
  change (∑ i : Fin q.natDegree, rootMass μ t q hq
      (∑ j : Fin q.natDegree, fv (rx i*ry j) (i.val+j.val))) ≤ _
  change _ ≤ (∑ i : Fin q.natDegree, μ (rx i)*t^i.val)*
    (∑ j : Fin q.natDegree, μ (ry j)*t^j.val)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  refine (rootMass_finset_sum_le μ t ht q hq _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  change rootMass μ t q hq (AdjoinRoot.of q (rx i*ry j)*AdjoinRoot.root q^(i.val+j.val)) ≤ _
  refine (rootMass_monomial_le μ ht h1 d hd a ha _ _).trans ?_
  rw [pow_add]
  have H := mul_le_mul_of_nonneg_right (map_mul_le_mul μ (rx i) (ry j))
    (mul_nonneg (pow_nonneg ht i.val) (pow_nonneg ht j.val))
  exact H.trans_eq (by ring)
end DotFaltArchRootMass
end

-- FaltArchRootSeminorm
section
namespace DotFaltArchRootMass
open Polynomial
variable {R : Type*} [CommRing R] [Nontrivial R]
noncomputable def rootSeminorm (μ : RingSeminorm R) (t : ℝ) (ht : 0≤t) (h1 : μ 1≤1)
    (d : ℕ) (hd : 0<d) (a : R) (ha : μ a≤t^d) :
    RingSeminorm (AdjoinRoot (X^d-C a)) :=
  { add_le' := rootMass_add_le μ t ht _ _,
    toFun := rootMass μ t _ (monic_X_pow_sub_C a hd.ne'),
    map_zero' := rootMass_zero _ _ _ _,
    neg' := by intro x; simp [rootMass],
    mul_le' := rootMass_mul_le μ ht h1 d hd a ha
  }
theorem rootMass_of (μ : RingSeminorm R) (t : ℝ) (d : ℕ) (hd : 0<d) (a b : R) :
    let q : R[X] := X^d-C a
    rootMass μ t q (monic_X_pow_sub_C a hd.ne') (AdjoinRoot.of q b) = μ b := by
  intro q
  let i : Fin q.natDegree := ⟨0, by rw [show q.natDegree=d from natDegree_X_pow_sub_C a]; exact hd⟩
  have h := rootMass_small_monomial μ t q (monic_X_pow_sub_C a hd.ne') b i
  simpa only [i,pow_zero,mul_one] using h
theorem rootSeminorm_one (μ : RingSeminorm R) (t : ℝ) (ht : 0≤t) (h1 : μ 1≤1)
    (d : ℕ) (hd : 0<d) (a : R) (ha : μ a≤t^d) :
    rootSeminorm μ t ht h1 d hd a ha 1 = μ 1 := by
  change rootMass μ t (X^d-C a) (monic_X_pow_sub_C a hd.ne') 1=_
  simpa only [map_one] using rootMass_of μ t d hd a 1
end DotFaltArchRootMass
end

-- FaltArchPolynomialMassShift
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]
noncomputable def polynomialMass (μ : RingSeminorm R) (r : ℝ) (P : R[X]) : ℝ :=
  ∑ n ∈ P.support, μ (P.coeff n)*r^n
private def shiftIndex (m : ℕ) : ℕ ↪ ℕ :=
  ⟨fun i => i+m, fun _ _ h => Nat.add_right_cancel h⟩
private theorem shiftIndex_apply (m i : ℕ) : shiftIndex m i = i+m := rfl
theorem support_X_pow_mul_eq_map (m : ℕ) (P : R[X]) :
    ((X:R[X])^m*P).support = P.support.map (shiftIndex m) := by
  classical
  ext i
  simp only [Finset.mem_map,shiftIndex_apply,Polynomial.mem_support_iff,coeff_X_pow_mul']
  by_cases h : m ≤ i
  · rw [ite_eq_left h]
    refine ⟨fun hn => ⟨i-m,hn, by omega⟩, ?_⟩
    rintro ⟨j,hj,he⟩
    have hj' : j=i-m := by omega
    rwa [←hj']
  · simp only [ite_eq_right h,ne_eq,not_true_eq_false,false_iff]
    rintro ⟨j,_,hj⟩
    omega
theorem polynomialMass_shift (μ : RingSeminorm R) (r : ℝ) (m : ℕ) (P : R[X]) :
    polynomialMass μ r ((X:R[X])^m*P) = r^m*polynomialMass μ r P := by
  classical
  unfold polynomialMass
  rw [support_X_pow_mul_eq_map,Finset.sum_map,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [shiftIndex_apply,coeff_X_pow_mul',ite_eq_left (show m ≤ i+m by omega),Nat.add_sub_cancel,pow_add]
  ring
end DotFaltArchRootMass
end

-- FaltArchPolynomialMassProduct
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R] [Nontrivial R]
theorem polynomialMass_eq_sum_range (μ : RingSeminorm R) (r : ℝ) (P : R[X]) (N : ℕ)
    (hN : P.natDegree < N) :
    polynomialMass μ r P = ∑ i ∈ Finset.range N, μ (P.coeff i)*r^i := by
  unfold polynomialMass
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hi)).trans_lt hN)
  · intro i _ hi
    have hz : P.coeff i=0 := not_not.mp (mt mem_support_iff.mpr hi)
    rw [hz,map_zero,zero_mul]
theorem polynomialMass_eq_rootMass (μ : RingSeminorm R) (r : ℝ) (P Q : R[X])
    (hQ : Q.Monic) (hdeg : P.degree<Q.degree) (hN : P.natDegree<Q.natDegree) :
    rootMass μ r Q hQ (AdjoinRoot.mk Q P) = polynomialMass μ r P := by
  unfold rootMass
  simp only [AdjoinRoot.powerBasisAux'_repr_apply_to_fun,AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hQ).mpr hdeg]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => μ (P.coeff i)*r^i) _).trans
    (polynomialMass_eq_sum_range μ r P Q.natDegree hN).symm
theorem polynomialMass_mul_le (μ : RingSeminorm R) (r : ℝ) (hr : 0≤r) (h1 : μ 1≤1)
    (P Q : R[X]) :
    polynomialMass μ r (P*Q) ≤ polynomialMass μ r P*polynomialMass μ r Q := by
  let N := P.natDegree+Q.natDegree+1
  have hN : 0<N := by omega
  let W : R[X] := X^N-C 0
  have hW : W.Monic := monic_X_pow_sub_C 0 hN.ne'
  have hNd : W.natDegree=N := natDegree_X_pow_sub_C 0
  have hWd : W.degree=(N:WithBot ℕ) := by
    rw [degree_eq_natDegree hW.ne_zero,hNd]
  have hEval (T : R[X]) (ht : T.natDegree<N) :
      rootMass μ r W hW (AdjoinRoot.mk W T)=polynomialMass μ r T := by
    apply polynomialMass_eq_rootMass
    · rw [hWd]
      exact T.degree_le_natDegree.trans_lt (by exact_mod_cast ht)
    · rwa [hNd]
  have hP : P.natDegree<N := by omega
  have hQ : Q.natDegree<N := by omega
  have hPQ : (P*Q).natDegree<N := natDegree_mul_le.trans_lt (by omega)
  have hb := rootMass_mul_le μ hr h1 N hN (0:R) (by rw [map_zero]; exact pow_nonneg hr _)
    (AdjoinRoot.mk W P) (AdjoinRoot.mk W Q)
  change rootMass μ r W hW (AdjoinRoot.mk W P * AdjoinRoot.mk W Q) ≤ _ at hb
  rw [←map_mul,hEval _ hPQ,hEval _ hP,hEval _ hQ] at hb
  exact hb
end DotFaltArchRootMass
end

-- FaltArchPolynomialSeminorm
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
theorem polynomialMass_C (μ : RingSeminorm R) (r : ℝ) (a : R) :
    polynomialMass μ r (C a) = μ a := by
  rw [polynomialMass_eq_sum_range _ _ _ 1 (by simp)]
  simp
theorem polynomialMass_X (μ : RingSeminorm R) (r : ℝ) :
    polynomialMass μ r X = μ 1*r := by
  rw [polynomialMass_eq_sum_range _ _ _ 2 (by simp)]
  simp [Finset.sum_range_succ,Polynomial.coeff_X]
theorem polynomialMass_add_le (μ : RingSeminorm R) (r : ℝ) (hr : 0≤r) (P Q : R[X]) :
    polynomialMass μ r (P+Q) ≤ polynomialMass μ r P+polynomialMass μ r Q := by
  let N := max P.natDegree Q.natDegree + 1
  have hP : P.natDegree<N := by
    have hh := le_max_left P.natDegree Q.natDegree
    omega
  have hQ : Q.natDegree<N := by
    have hh := le_max_right P.natDegree Q.natDegree
    omega
  have hsum : (P+Q).natDegree<N := (natDegree_add_le P Q).trans_lt (max_lt hP hQ)
  rw [polynomialMass_eq_sum_range _ _ _ N hsum,polynomialMass_eq_sum_range _ _ _ N hP,
    polynomialMass_eq_sum_range _ _ _ N hQ,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [coeff_add,←add_mul]
  exact mul_le_mul_of_nonneg_right (map_add_le_add μ _ _) (pow_nonneg hr _)
noncomputable def polynomialSeminorm (μ : RingSeminorm R) (r : ℝ) (hr : 0≤r) (h1 : μ 1≤1) :
    RingSeminorm R[X] :=
  { add_le' := polynomialMass_add_le μ r hr,
    toFun := polynomialMass μ r,
    map_zero' := by simp [polynomialMass],
    neg' := by intro x; simp [polynomialMass,coeff_neg,support_neg],
    mul_le' := polynomialMass_mul_le μ r hr h1
  }
theorem polynomialSeminorm_one (μ : RingSeminorm R) (r : ℝ) (hr : 0≤r) (h1 : μ 1≤1) :
    polynomialSeminorm μ r hr h1 1 = μ 1 := by
  change polynomialMass μ r (C 1) = _
  exact polynomialMass_C μ r 1
private theorem seminorm_sum_bound {ι : Type*} (ν : RingSeminorm S) (s : Finset ι) (f : ι → S) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (map_add_le_add ν _ _).trans (add_le_add (le_refl _) ih)
theorem polynomialMass_eval_bound (μ : RingSeminorm R) (ν : RingSeminorm S) (r : ℝ)
    (h1 : ν 1≤1) (f : R →+* S) (z : S) (hf : ∀ b : R, ν (f b) ≤ μ b) (hz : ν z≤r) (P : R[X]) :
    ν (P.eval₂ f z) ≤ polynomialMass μ r P := by
  rw [eval₂_eq_sum,Polynomial.sum_def]
  refine (seminorm_sum_bound ν _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  refine (map_mul_le_mul ν _ _).trans ?_
  exact mul_le_mul (hf _) ((map_pow_le_pow' h1 z i).trans (pow_le_pow_left₀ (apply_nonneg _ _) hz i))
    (apply_nonneg _ _) (apply_nonneg _ _)
end DotFaltArchRootMass
end

-- FaltArchRootMassShift
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]
theorem rootMass_scale_exact (μ : RingSeminorm R) (t C₀ : ℝ) (a : R)
    (ha : ∀ b : R, μ (a*b)=C₀*μ b)
    (P : R[X]) (hP : P.Monic) (z : AdjoinRoot P) :
    rootMass μ t P hP (AdjoinRoot.of P a*z)=C₀*rootMass μ t P hP z := by
  unfold rootMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (AdjoinRoot.powerBasisAux' hP).repr (AdjoinRoot.of P a*z) i =
      a*((AdjoinRoot.powerBasisAux' hP).repr z i) := by
    rw [←AdjoinRoot.algebraMap_eq,←Algebra.smul_def,map_smul]
    rfl
  rw [h,ha,mul_assoc]
end DotFaltArchRootMass
end

-- FaltArchDoubleRootMass
section
namespace DotFaltArchRootMass
open Polynomial DotFaltGraphSaturation
noncomputable section
variable {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
abbrev DoubleRoot (R : Type*) [CommRing R] (d : ℕ) (a b : R) :=
  AdjoinRoot (X^d-C (AdjoinRoot.of (X^d-C a) b))
def doubleOf (d : ℕ) (a b : R) : R →+* DoubleRoot R d a b :=
  (AdjoinRoot.of _).comp (AdjoinRoot.of _)
def doubleFirst (d : ℕ) (a b : R) : DoubleRoot R d a b :=
  AdjoinRoot.of _ (AdjoinRoot.root (X^d-C a))
def doubleSecond (d : ℕ) (a b : R) : DoubleRoot R d a b :=
  AdjoinRoot.root _
theorem doubleFirst_pow (d : ℕ) (a b : R) :
    (doubleFirst d a b)^d = doubleOf d a b a := by
  simp only [doubleFirst,doubleOf,RingHom.comp_apply,←map_pow,rootPower_eq]
theorem doubleSecond_pow (d : ℕ) (a b : R) :
    (doubleSecond d a b)^d = doubleOf d a b b :=
  rootPower_eq _ _
def doubleLift (d : ℕ) (a b : R) (f : R →+* S)
    (y z : S) (hy : y^d=f a) (hz : z^d=f b) :
    DoubleRoot R d a b →+* S :=
  rootPowerLift (rootPowerLift f y d a hy) z d (AdjoinRoot.of _ b)
    (by simpa [rootPowerLift] using hz)
@[simp] theorem doubleLift_of (d : ℕ) (a b : R) (f : R →+* S)
    (y z : S) (hy : y^d=f a) (hz : z^d=f b) (q : R) :
    doubleLift d a b f y z hy hz (doubleOf d a b q)=f q := by
  simp [doubleLift,doubleOf,rootPowerLift]
@[simp] theorem doubleLift_first (d : ℕ) (a b : R) (f : R →+* S)
    (y z : S) (hy : y^d=f a) (hz : z^d=f b) :
    doubleLift d a b f y z hy hz (doubleFirst d a b)=y := by
  simp [doubleLift,doubleFirst,rootPowerLift]
@[simp] theorem doubleLift_second (d : ℕ) (a b : R) (f : R →+* S)
    (y z : S) (hy : y^d=f a) (hz : z^d=f b) :
    doubleLift d a b f y z hy hz (doubleSecond d a b)=z := by
  simp [doubleLift,doubleSecond,rootPowerLift]
noncomputable def doubleRootSeminorm (μ : RingSeminorm R) (T : ℝ) (hT : 0≤T) (hμ : μ 1≤1)
    (d : ℕ) (hd : 0<d) (a b : R) (ha : μ a≤T^d) (hb : μ b≤T^d) :
    RingSeminorm (DoubleRoot R d a b) := by
  have hm : ((X:R[X])^d-C a).Monic := monic_X_pow_sub_C a hd.ne'
  letI : Nontrivial (AdjoinRoot ((X:R[X])^d-C a)) :=
    (AdjoinRoot.nontrivial_iff_of_monic hm).mpr (by
      rw [degree_eq_natDegree hm.ne_zero, natDegree_X_pow_sub_C]
      exact_mod_cast hd)
  let ν := rootSeminorm μ T hT hμ d hd a ha
  exact rootSeminorm ν T hT (by rw [rootSeminorm_one]; exact hμ)
    d hd (AdjoinRoot.of (X^d-C a) b)
    (by change rootMass μ T _ _ _ ≤ _; rw [rootMass_of μ T d hd a b]; exact hb)
theorem doubleRootSeminorm_one (μ : RingSeminorm R) (T : ℝ) (hT : 0≤T) (hμ : μ 1≤1)
    (d : ℕ) (hd : 0<d) (a b : R) (ha : μ a≤T^d) (hb : μ b≤T^d) :
    doubleRootSeminorm μ T hT hμ d hd a b ha hb 1=μ 1 := by
  simp only [doubleRootSeminorm,rootSeminorm_one]
theorem doubleRootSeminorm_of (μ : RingSeminorm R) (T : ℝ) (hT : 0≤T) (hμ : μ 1≤1)
    (d : ℕ) (hd : 0<d) (a b : R) (ha : μ a≤T^d) (hb : μ b≤T^d) (q : R) :
    doubleRootSeminorm μ T hT hμ d hd a b ha hb (doubleOf d a b q)=μ q := by
  let hq : ((X:R[X])^d-C a).Monic := monic_X_pow_sub_C a hd.ne'
  letI : Nontrivial (AdjoinRoot ((X:R[X])^d-C a)) :=
    (AdjoinRoot.nontrivial_iff_of_monic hq).mpr (by
      rw [degree_eq_natDegree hq.ne_zero,natDegree_X_pow_sub_C]
      exact_mod_cast hd)
  change rootMass _ T _ _ (AdjoinRoot.of _ (AdjoinRoot.of _ q))=_
  rw [rootMass_of _ T d hd _ _]
  change rootMass μ T _ _ (AdjoinRoot.of _ q)=_
  exact rootMass_of μ T d hd a q
theorem doubleRootSeminorm_shift (μ : RingSeminorm R) (T : ℝ) (hT : 0≤T) (hμ : μ 1≤1)
    (d : ℕ) (hd : 0<d) (a b : R) (ha : μ a≤T^d) (hb : μ b≤T^d)
    (D : ℝ) (w : R) (hw : ∀ q, μ (w*q)=D*μ q) (q : DoubleRoot R d a b) :
    let ν := doubleRootSeminorm μ T hT hμ d hd a b ha hb
    ν (doubleOf d a b w*q)=D*ν q := by
  intro ν
  let μ' := rootSeminorm μ T hT hμ d hd a ha
  change rootMass μ' T _ _ (AdjoinRoot.of _ (AdjoinRoot.of _ w)*q)=_
  apply rootMass_scale_exact
  intro z
  exact rootMass_scale_exact μ T D w hw _ _ z
end
end DotFaltArchRootMass
end

-- FaltArchDoubleRootEval
section
namespace DotFaltArchRootMass
open Polynomial DotFaltGraphSaturation
variable {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S]
theorem rootMass_root (μ : RingSeminorm R) (T : ℝ) (d : ℕ) (hd : 1<d) (a : R) :
    let q : R[X] := X^d-C a
    rootMass μ T q (monic_X_pow_sub_C a (by omega)) (AdjoinRoot.root q) = μ 1*T := by
  intro q
  let i : Fin q.natDegree := ⟨1, by rw [show q.natDegree=d from natDegree_X_pow_sub_C a]; exact hd⟩
  have h := rootMass_small_monomial μ T q (monic_X_pow_sub_C a (by omega)) 1 i
  simpa only [i,pow_one,map_one,one_mul] using h
theorem doubleRootSeminorm_first (μ : RingSeminorm R) (T : ℝ) (hT : 0≤T) (hμ : μ 1≤1)
    (d : ℕ) (hd : 1<d) (a b : R) (ha : μ a≤T^d) (hb : μ b≤T^d) :
    doubleRootSeminorm μ T hT hμ d (by omega) a b ha hb (doubleFirst d a b)=μ 1*T := by
  let hq : ((X:R[X])^d-C a).Monic := monic_X_pow_sub_C a (by omega)
  letI : Nontrivial (AdjoinRoot ((X:R[X])^d-C a)) :=
    (AdjoinRoot.nontrivial_iff_of_monic hq).mpr (by
      rw [degree_eq_natDegree hq.ne_zero,natDegree_X_pow_sub_C]
      exact_mod_cast (show 0<d by omega))
  change rootMass _ T _ _ (AdjoinRoot.of _ (AdjoinRoot.root (X^d-C a)))=_
  rw [rootMass_of _ T d (by omega)]
  exact rootMass_root μ T d hd a
theorem doubleRootSeminorm_second (μ : RingSeminorm R) (T : ℝ) (hT : 0≤T) (hμ : μ 1≤1)
    (d : ℕ) (hd : 1<d) (a b : R) (ha : μ a≤T^d) (hb : μ b≤T^d) :
    doubleRootSeminorm μ T hT hμ d (by omega) a b ha hb (doubleSecond d a b)=μ 1*T := by
  let hq : ((X:R[X])^d-C a).Monic := monic_X_pow_sub_C a (by omega)
  letI : Nontrivial (AdjoinRoot ((X:R[X])^d-C a)) :=
    (AdjoinRoot.nontrivial_iff_of_monic hq).mpr (by
      rw [degree_eq_natDegree hq.ne_zero,natDegree_X_pow_sub_C]
      exact_mod_cast (show 0<d by omega))
  change rootMass _ T _ _ (AdjoinRoot.root _) = _
  rw [rootMass_root _ T d hd,rootSeminorm_one]
theorem doubleRootSeminorm_eval (μ : RingSeminorm R) (ν : RingSeminorm S) (T : ℝ)
    (hT : 0≤T) (hμ : μ 1≤1) (hν : ν 1≤1)
    (d : ℕ) (hd : 0<d) (a b : R) (ha : μ a≤T^d) (hb : μ b≤T^d)
    (f : R →+* S) (hf : ∀ u : R, ν (f u)≤μ u)
    (y z : S) (hy : y^d=f a) (hz : z^d=f b) (hY : ν y≤T) (hZ : ν z≤T)
    (Q : DoubleRoot R d a b) :
    ν (doubleLift d a b f y z hy hz Q) ≤ doubleRootSeminorm μ T hT hμ d hd a b ha hb Q := by
  let A := (X:R[X])^d-C a
  let B := (X:Polynomial (AdjoinRoot A))^d-C (AdjoinRoot.of A b)
  let E₁ := rootPowerLift f y d a hy
  let E := doubleLift d a b f y z hy hz
  let ν' := rootSeminorm μ T hT hμ d hd a ha
  have eh₁ (q : R) : E₁ (AdjoinRoot.of A q)=f q := AdjoinRoot.lift_of _
  have eu₁ : E₁ (AdjoinRoot.root A)=y := AdjoinRoot.lift_root _
  have eEq : B.eval₂ E₁ z=0 := by
    simp only [B,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,eh₁,hz,sub_self]
  have eDef : E=AdjoinRoot.lift E₁ z eEq := rfl
  have eh (q : AdjoinRoot A) : E (AdjoinRoot.of B q)=E₁ q := by rw [eDef,AdjoinRoot.lift_of]
  have eu : E (AdjoinRoot.root B)=z := by rw [eDef,AdjoinRoot.lift_root]
  have h₁ (q : AdjoinRoot A) : ν (E₁ q)≤ν' q := by
    exact rootMass_eval_bound μ ν hT hν A (monic_X_pow_sub_C a hd.ne') E₁
      (fun b => by rw [eh₁]; exact hf _) (by rwa [eu₁]) q
  exact rootMass_eval_bound ν' ν hT hν B (monic_X_pow_sub_C _ hd.ne') E
    (fun q => by rw [eh]; exact h₁ q) (by rwa [eu]) Q
end DotFaltArchRootMass
end

-- FaltArchGraphPolynomialMass
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
noncomputable section
abbrev FullGraphBase := (Polynomial ℝ)[X]
def graphX : FullGraphBase := C (X:ℝ[X])
def graphW : FullGraphBase := X
def realScalarMass : RingSeminorm ℝ := normRingSeminorm ℝ
theorem realScalarMass_one : realScalarMass 1=1 := by
  change ‖(1:ℝ)‖=1
  norm_num
def firstGraphMass (R₀ : ℝ) (hR : 0≤R₀) : RingSeminorm (Polynomial ℝ) :=
  polynomialSeminorm realScalarMass R₀ hR realScalarMass_one.le
theorem firstGraphMass_one (R₀ : ℝ) (hR : 0≤R₀) : firstGraphMass R₀ hR 1=1 :=
  (polynomialSeminorm_one _ _ _ _).trans realScalarMass_one
def graphMass (R₀ W₀ : ℝ) (hR : 0≤R₀) (hW : 0≤W₀) : RingSeminorm FullGraphBase :=
  polynomialSeminorm (firstGraphMass R₀ hR) W₀ hW (firstGraphMass_one _ _).le
theorem graphMass_one (R₀ W₀ : ℝ) (hR : 0≤R₀) (hW : 0≤W₀) :
    graphMass R₀ W₀ hR hW 1=1 :=
  (polynomialSeminorm_one _ _ _ _).trans (firstGraphMass_one _ _)
theorem graphMass_X (R₀ W₀ : ℝ) (hR : 0≤R₀) (hW : 0≤W₀) :
    graphMass R₀ W₀ hR hW graphX=R₀ := by
  change polynomialMass (firstGraphMass R₀ hR) W₀ (C (X:ℝ[X]))=_
  rw [polynomialMass_C]
  change polynomialMass realScalarMass R₀ (X:ℝ[X])=_
  rw [polynomialMass_X,realScalarMass_one,one_mul]
theorem graphMass_W (R₀ W₀ : ℝ) (hR : 0≤R₀) (hW : 0≤W₀) :
    graphMass R₀ W₀ hR hW graphW=W₀ := by
  change polynomialMass (firstGraphMass R₀ hR) W₀ (X:FullGraphBase)=_
  rw [polynomialMass_X,firstGraphMass_one,one_mul]
theorem graphMass_int (R₀ W₀ : ℝ) (hR : 0≤R₀) (hW : 0≤W₀) (c : ℤ) :
    graphMass R₀ W₀ hR hW (c:FullGraphBase)=|(c:ℝ)| := by
  change polynomialMass (firstGraphMass R₀ hR) W₀ (C (C (c:ℝ)))=_
  rw [polynomialMass_C]
  change polynomialMass realScalarMass R₀ (C (c:ℝ))=_
  rw [polynomialMass_C]
  exact Real.norm_eq_abs _
theorem graphMass_shift (R₀ W₀ : ℝ) (hR : 0≤R₀) (hW : 0≤W₀) (m : ℕ) (P : FullGraphBase) :
    graphMass R₀ W₀ hR hW (graphW^m*P)=W₀^m*graphMass R₀ W₀ hR hW P :=
  polynomialMass_shift _ _ _ _
variable {S : Type*} [CommRing S]
def graphEval (f : ℝ →+* S) (x w : S) : FullGraphBase →+* S :=
  eval₂RingHom (eval₂RingHom f x) w
@[simp] theorem graphEval_X (f : ℝ →+* S) (x w : S) : graphEval f x w graphX=x := by
  simp [graphEval,graphX]
@[simp] theorem graphEval_W (f : ℝ →+* S) (x w : S) : graphEval f x w graphW=w := by
  simp [graphEval,graphW]
theorem graphMass_eval (ν : RingSeminorm S) (hν : ν 1≤1)
    (R₀ W₀ : ℝ) (hR : 0≤R₀) (hW : 0≤W₀)
    (f : ℝ →+* S) (hf : ∀ q : ℝ, ν (f q)≤|q|) (x w : S) (hx : ν x≤R₀) (hw : ν w≤W₀)
    (P : FullGraphBase) :
    ν (graphEval f x w P)≤graphMass R₀ W₀ hR hW P :=
  polynomialMass_eval_bound (firstGraphMass R₀ hR) ν W₀ hν _ w
    (fun q => polynomialMass_eval_bound realScalarMass ν R₀ hν f x hf hx q) hw P
end
end DotFaltArchRootMass
end

-- FaltArchColumnMass
section
namespace DotFaltArchRootMass
open DotFaltIntegralJet DotFaltActualTensorJet DotFaltAuxiliarySection
open scoped BigOperators
noncomputable def columnMass (P : FourPoly) : ℝ :=
  ∑ a ∈ P.support, |(P.coeff a:ℝ)|
variable {R : Type*} [CommRing R]
private theorem finite_sum_bound {ι : Type*} (ν : RingSeminorm R) (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (map_add_le_add ν _ _).trans (add_le_add (le_refl _) ih)
theorem evalFour_mass_bound (ν : RingSeminorm R) (M : ℝ) (hM : 1≤M)
    (hν : ν 1≤1) (hc : ∀ c : ℤ, ν (c:R)≤|(c:ℝ)|)
    (z : Fin 4 → R) (hz : ∀ i,ν (z i)≤M)
    (P : FourPoly) (D : ℕ)
    (hD : ∀ a ∈ P.support, a 0+a 1+a 2+a 3≤D) :
    ν (evalFour z P)≤columnMass P*M^D := by
  rw [evalFour_support,columnMass,Finset.sum_mul]
  refine (finite_sum_bound ν _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have hm : 0≤M := zero_le_one.trans hM
  have hp (j : Fin 4) : ν (z j^i j)≤M^(i j) :=
    (map_pow_le_pow' hν _ _).trans (pow_le_pow_left₀ (apply_nonneg _ _) (hz _) _)
  have hmul (a b : R) (A B : ℝ) (ha : ν a≤A) (hb : ν b≤B) : ν (a*b)≤A*B :=
    (map_mul_le_mul ν _ _).trans (mul_le_mul ha hb (apply_nonneg _ _) ((apply_nonneg _ _).trans ha))
  have h := hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ (hmul _ _ _ _ (hc (P.coeff i)) (hp 0))
    (hp 1)) (hp 2)) (hp 3)
  refine h.trans ?_
  simp only [mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM (hD i hi)) (abs_nonneg _)
theorem column_mass_degree {g A B : ℕ} (w : NumeratorColumn g A B → ℤ)
    (a : Fin 4 →₀ ℕ) (ha : a ∈ (freeColumnNumerator w).support) :
    a 0+a 1+a 2+a 3≤A+B := by
  obtain ⟨hA,hB⟩ := freeColumnNumerator_support w
  have H := hA a ha
  have K := hB a ha
  rw [exponentWeight,Fin.sum_univ_four] at H K
  change 2*a 0+(2*g+1)*a 1+0*a 2+0*a 3≤A at H
  change 0*a 0+0*a 1+2*a 2+(2*g+1)*a 3≤B at K
  simp only [zero_mul,zero_add,add_zero] at H K
  have h₁ : a 1 ≤ (2*g+1)*a 1 := Nat.le_mul_of_pos_left _ (by omega)
  have h₃ : a 3 ≤ (2*g+1)*a 3 := Nat.le_mul_of_pos_left _ (by omega)
  omega
end DotFaltArchRootMass
end

-- FaltArchFiniteSeriesSeminorm
section
namespace DotFaltArchRootMass
open Polynomial
open scoped BigOperators
variable {R : Type*} [CommRing R]
abbrev PowerTrunc (R : Type*) [CommRing R] (N : ℕ) := AdjoinRoot ((X:R[X])^N-C 0)
noncomputable def toPowerTrunc (N : ℕ) (hN : 0<N) : PowerSeries R →+* PowerTrunc R N where
  toFun F := AdjoinRoot.mk _ (PowerSeries.trunc N F)
  map_zero' := by simp
  map_one' := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [PowerSeries.trunc_one,map_one]
  map_add' F G := by simp only [map_add]
  map_mul' F G := by
    rw [←map_mul,AdjoinRoot.mk_eq_mk,map_zero,sub_zero,Polynomial.X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub,PowerSeries.coeff_trunc,ite_eq_left hi]
    have h := PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc F G hi
    rw [←Polynomial.coeff_coe,Polynomial.coe_mul]
    exact sub_eq_zero.mpr h
noncomputable def pullbackSeminorm {A : Type*} [CommRing A]
    (μ : RingSeminorm R) (f : A →+* R) : RingSeminorm A :=
  { add_le' x y := by rw [map_add]; exact map_add_le_add μ _ _,
    toFun x := μ (f x),
    map_zero' := by simp,
    neg' x := by simp,
    mul_le' x y := by rw [map_mul]; exact map_mul_le_mul μ _ _
  }
variable [Nontrivial R]
noncomputable def finiteSeriesSeminorm (μ : RingSeminorm R) (r : ℝ) (hr : 0≤r)
    (h1 : μ 1≤1) (N : ℕ) (hN : 0<N) : RingSeminorm (PowerSeries R) :=
  pullbackSeminorm (rootSeminorm μ r hr h1 N hN 0 (by rw [map_zero]; exact pow_nonneg hr _)) (toPowerTrunc N hN)
theorem finiteSeriesSeminorm_coeffs (μ : RingSeminorm R) (r : ℝ) (hr : 0≤r)
    (h1 : μ 1≤1) (N : ℕ) (hN : 0<N) (F : PowerSeries R) :
    finiteSeriesSeminorm μ r hr h1 N hN F =
      ∑ i ∈ Finset.range N, μ (PowerSeries.coeff i F)*r^i := by
  let Q : R[X] := X^N-C 0
  have hdeg : Q.natDegree=N := natDegree_X_pow_sub_C (0:R)
  have hn : (PowerSeries.trunc N F).natDegree<N := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact PowerSeries.natDegree_trunc_lt F n
  have hd : (PowerSeries.trunc N F).degree<Q.degree := by
    rw [degree_eq_natDegree ((monic_X_pow_sub_C 0 hN.ne').ne_zero : Q≠0),hdeg]
    exact (degree_le_natDegree (p := PowerSeries.trunc N F)).trans_lt (by exact_mod_cast hn)
  change rootMass μ r Q (monic_X_pow_sub_C 0 hN.ne') (AdjoinRoot.mk Q (PowerSeries.trunc N F))=_
  rw [polynomialMass_eq_rootMass _ _ _ _ _ hd (hdeg.symm ▸ hn),polynomialMass_eq_sum_range _ _ _ N hn]
  exact Finset.sum_congr rfl fun i hi => by rw [PowerSeries.coeff_trunc,ite_eq_left (Finset.mem_range.mp hi)]
theorem finiteSeriesSeminorm_one (μ : RingSeminorm R) (r : ℝ) (hr : 0≤r)
    (h1 : μ 1≤1) (N : ℕ) (hN : 0<N) :
    finiteSeriesSeminorm μ r hr h1 N hN 1=μ 1 := by
  have h0 : μ 0 ≤ r^N := by rw [map_zero]; exact pow_nonneg hr _
  change rootSeminorm μ r hr h1 N hN 0 h0 (toPowerTrunc N hN 1)=_
  rw [map_one,rootSeminorm_one]
end DotFaltArchRootMass
end
