import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle005

section
open Finset Set MeasureTheory ArithmeticFunction
open scoped BigOperators Interval ENNReal ArithmeticFunction.Moebius

noncomputable section
namespace SmoothPred.V2.BV




def primitivePlanar (U a b : ℝ) (W r₁ r₂ : ℕ) (F : ℝ → ℝ → ℂ) : ℂ :=
  U⁻¹ • ∑ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊,
    (u:ℝ)⁻¹ • ∑ c ∈ Finset.Ico 0 u,
      if u ≡ r₁ [MOD W] ∧ c ≡ r₂ [MOD W] ∧ u.Coprime c then
        F ((u:ℝ)/U) ((c:ℝ)/u) else 0



theorem primitivePlanar_eq_mobius {U a b : ℝ} {N W r₁ r₂ : ℕ}
    (hU : 1 ≤ U) (ha : 1 ≤ a) (hN : ⌊U*b⌋₊ ≤ N)
    (hp : Primitive.PrimitiveMod W r₁ r₂) (F : ℝ → ℝ → ℂ) :
    primitivePlanar U a b W r₁ r₂ F =
      ∑ l ∈ Primitive.moduli N W, (μ l:ℝ) •
        planarSample U a b (l*W) (Primitive.liftResidue l W r₁)
          (Primitive.liftResidue l W r₂) F := by
  classical
  unfold primitivePlanar
  let X := Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊
  let C (u c : ℕ) := F ((u:ℝ)/U) ((c:ℝ)/u)
  let G (u c : ℕ) := (u:ℝ)⁻¹ • C u c
  have hu (u : ℕ) (hu' : u ∈ X) : 1 < u := by
    have hUa : (1:ℝ) ≤ U*a := by nlinarith
    exact (Nat.one_le_floor_iff _).mpr hUa |>.trans_lt (mem_Ioc.mp hu').1
  have hX (u : ℕ) (hu' : u ∈ X) : 0 < u ∧ u ≤ N :=
    ⟨zero_lt_one.trans (hu u hu'),(mem_Ioc.mp hu').2.trans hN⟩
  have h₁ :
      (∑ u ∈ X, (u:ℝ)⁻¹ • ∑ c ∈ Finset.Ico 0 u,
        if u ≡ r₁ [MOD W] ∧ c ≡ r₂ [MOD W] ∧ u.Coprime c then C u c else 0) =
      ∑ u ∈ X, ∑ c ∈ Finset.Ioc 0 u,
        if u ≡ r₁ [MOD W] ∧ c ≡ r₂ [MOD W] ∧ u.Coprime c then G u c else 0 := by
    apply Finset.sum_congr rfl
    intro u hu'
    rw [primitive_rho_endpoints u W r₁ r₂ (hu u hu') (C u)]
    simp only [Finset.smul_sum, smul_ite, smul_zero, G]
  change (U⁻¹ • ∑ u ∈ X, (u:ℝ)⁻¹ • ∑ c ∈ Finset.Ico 0 u,
    if u ≡ r₁ [MOD W] ∧ c ≡ r₂ [MOD W] ∧ u.Coprime c then C u c else 0) = _
  rw [h₁,complex_mobius_inversion hp X (fun u => Finset.Ioc 0 u) hX G,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [smul_comm U⁻¹]
  congr 2
  let a₁ := Primitive.liftResidue l W r₁
  let b₁ := Primitive.liftResidue l W r₂
  let m := l*W
  change (∑ u ∈ X, ∑ c ∈ Finset.Ioc 0 u,
    if u ≡ a₁ [MOD m] ∧ c ≡ b₁ [MOD m] then G u c else 0) =
    ∑ u ∈ X.filter (fun u => u ≡ a₁ [MOD m]), (u:ℝ)⁻¹ •
      ∑ c ∈ (Finset.Ioc 0 u).filter (fun c => c ≡ b₁ [MOD m]), C u c
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hux
  by_cases hur : u ≡ a₁ [MOD m]
  · simp only [hur,true_and,ite_true,G,Finset.smul_sum,Finset.sum_filter,smul_ite,smul_zero]
  · simp [hur]



theorem moduli_inverse_sum_le (N W : ℕ) (hW : 0 < W) :
    (∑ l ∈ Primitive.moduli N W, ((l*W:ℕ):ℝ)⁻¹) ≤ (1+Real.log N)/(W:ℝ) := by
  have hW0 : 0 ≤ (W:ℝ) := by positivity
  calc
    _ ≤ ∑ l ∈ Finset.Icc 1 N, ((l*W:ℕ):ℝ)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset _ _
      · intro l hl hl'; positivity
    _ = (W:ℝ)⁻¹ * (harmonic N : ℝ) := by
      simp_rw [Nat.cast_mul, mul_inv_rev]
      rw [← Finset.mul_sum]
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := by
      rw [div_eq_mul_inv,mul_comm (1+Real.log N)]
      exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (inv_nonneg.mpr hW0)




theorem primitivePlanar_density_error {U a b Mρ Ms D : ℝ} {N W r₁ r₂ : ℕ}
    (hU : 1 ≤ U) (ha : 1 ≤ a) (hab : a ≤ b) (hN : ⌊U*b⌋₊ ≤ N)
    (hW : 0 < W) (hp : Primitive.PrimitiveMod W r₁ r₂)
    (F : ℝ → ℝ → ℂ) (hMρ : 0 ≤ Mρ) (hMs : 0 ≤ Ms) (hD : 0 ≤ D)
    (hρbound : ∀ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊, ∀ ρ ∈ Icc (0:ℝ) 1,
      ‖F ((u:ℝ)/U) ρ‖ ≤ Mρ)
    (hρint : ∀ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊,
      IntervalIntegrable (F ((u:ℝ)/U)) volume 0 1)
    (hρbv : ∀ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊,
      eVariationOn (F ((u:ℝ)/U)) (Icc (0:ℝ) 1) ≠ ∞)
    (hρcost : ∀ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊,
      bvCost (F ((u:ℝ)/U)) 0 1 Mρ ≤ D)
    (hsbound : ∀ s ∈ Icc a b, ‖rhoMean F s‖ ≤ Ms)
    (hsint : IntervalIntegrable (rhoMean F) volume a b)
    (hsbv : eVariationOn (rhoMean F) (Icc a b) ≠ ∞)
    (hscost : bvCost (rhoMean F) a b Ms ≤ D) :
    ‖primitivePlanar U a b W r₁ r₂ F -
      Primitive.density N W • (∫ s in a..b, rhoMean F s)‖ ≤
      U⁻¹ * (D*(b-a+1)*((1+Real.log N)/(W:ℝ)) + 2*D*(N:ℝ)*U⁻¹) := by
  let I := ∫ s in a..b, rhoMean F s
  let L := Primitive.moduli N W
  let K := D*(b-a+1)
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hK : 0 ≤ K := mul_nonneg hD (by linarith)
  have hUi := inv_nonneg.mpr hU0.le
  have hLcard : L.card ≤ N := by
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
  have hcoef :
      (∑ l ∈ L, (μ l : ℝ) • ((((l*W:ℕ):ℝ)⁻¹*(((l*W:ℕ):ℝ)⁻¹)) • I)) =
        Primitive.density N W • I := by
    rw [Primitive.density,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [smul_smul,div_eq_mul_inv,pow_two,mul_inv_rev]
  rw [primitivePlanar_eq_mobius hU ha hN hp,← hcoef,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l ∈ L, U⁻¹ * (K * ((l*W:ℕ):ℝ)⁻¹ + 2*D*U⁻¹) := by
      apply Finset.sum_le_sum
      intro l hl
      let m := l*W
      let R₁ := Primitive.liftResidue l W r₁
      let R₂ := Primitive.liftResidue l W r₂
      let S := scaledResidues U a b m R₁
      have hl0 : 0 < l :=
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1).1
      have hm : 0 < m := Nat.mul_pos hl0 hW
      have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
      have hmi := inv_nonneg.mpr hmR.le
      have hin {u : ℕ} (hu : u ∈ S) :
          u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊ := (Finset.mem_filter.mp hu).1
      have hP := planarSample_error (r₁ := R₁) (r₂ := R₂) hU0 (zero_le_one.trans ha) hab hm
        F hMρ hMs (fun u hu => hρbound u (hin hu)) (fun u hu => hρint u (hin hu))
        (fun u hu => hρbv u (hin hu)) hsbound hsint hsbv
      have hρ :
          (∑ u ∈ S, (u:ℝ)⁻¹ * bvCost (F ((u:ℝ)/U)) 0 1 Mρ) ≤
            ((U*(b-a)/(m:ℝ)+2)*U⁻¹)*D := by
        calc
          _ ≤ ∑ u ∈ S, (u:ℝ)⁻¹*D := by
            apply Finset.sum_le_sum
            intro u hu
            exact mul_le_mul_of_nonneg_left (hρcost u (hin hu)) (by positivity)
          _ ≤ _ := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (scaledResidues_inverse_sum (r:=R₁) hU0 ha hab hm) hD
      have hP' :
          ‖planarSample U a b m R₁ R₂ F - ((m:ℝ)⁻¹*(m:ℝ)⁻¹) • I‖ ≤
            U⁻¹ * (K * (m:ℝ)⁻¹+2*D*U⁻¹) := by
        refine hP.trans ((add_le_add (mul_le_mul_of_nonneg_left hρ hUi)
          (mul_le_mul_of_nonneg_left hscost (mul_nonneg hUi hmi))).trans ?_)
        apply le_of_eq
        unfold K
        rw [div_eq_mul_inv]
        field_simp [hU0.ne',hmR.ne']
        ring
      rw [← smul_sub,norm_smul,Real.norm_eq_abs]
      have hmu : |(μ l:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := l))
      exact ((mul_le_mul_of_nonneg_right hmu (norm_nonneg _)).trans_eq
        (one_mul _)).trans hP'
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_left _ hUi
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (moduli_inverse_sum_le N W hW) hK
      · have hcast : (L.card:ℝ) ≤ (N:ℝ) := by exact_mod_cast hLcard
        calc
          _ ≤ (N:ℝ)*(2*D*U⁻¹) :=
            mul_le_mul_of_nonneg_right hcast (mul_nonneg (mul_nonneg zero_le_two hD) hUi)
          _ = _ := by ring




theorem density_smul_tail {N W : ℕ} (hN : 0 < N) (hW : 0 < W) (Z : ℂ) :
    ‖Primitive.density N W • Z - Primitive.eulerDensity W • Z‖ ≤
      (1/((N:ℝ)*(W:ℝ)^2))*‖Z‖ := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (Primitive.density_tail hN hW) (norm_nonneg _)

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.BV

private theorem lower_grid_eq {a b V : ℝ} {u v r q : ℤ}
    (hV : 0 < V) (hu : 0 < u) (hq : 0 < q) :
    V2.grid ⌊V*a⌋ ⌊V*b⌋ (v+r*u) (q*u) =
      affineGrid a b ((v+r*u:ℤ)/V) ((q*u:ℤ)/V) := by
  have hz : 0 < q*u := mul_pos hq hu
  have hp : 0 < ((q*u:ℤ):ℝ)/V := div_pos (by exact_mod_cast hz) hV
  ext j
  rw [V2.mem_grid hz, mem_affineGrid hp, Int.floor_lt, Int.le_floor]
  have he :
      ((v+r*u:ℤ):ℝ)/V + (((q*u:ℤ):ℝ)/V)*(j:ℝ) =
        ((v+r*u+j*(q*u):ℤ):ℝ)/V := by
    push_cast
    ring
  rw [he, lt_div_iff₀ hV, div_le_iff₀ hV]
  simp only [mul_comm V a, mul_comm V b]



theorem lowerRows_sum_on_scaled_grid {a b V : ℝ} {u c v d r q : ℤ}
    (hV : 0 < V) (hu : 0 < u) (hq : 0 < q) (f : ℝ → ℂ) :
    (∑ w ∈ V2.lowerRows ⌊V*a⌋ ⌊V*b⌋ u c v d r q, f ((w.1:ℝ)/V)) =
      ∑ j ∈ affineGrid a b ((v+r*u:ℤ)/V) ((q*u:ℤ)/V),
        f (((v+r*u:ℤ):ℝ)/V + (((q*u:ℤ):ℝ)/V)*(j:ℝ)) := by
  rw [V2.lowerRows_sum hu hq (fun w => f ((w.1:ℝ)/V)),
    lower_grid_eq hV hu hq]
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  simp only [V2.shiftedRow, Int.cast_add, Int.cast_mul]
  ring






theorem normalized_lowerRows_error {a b V M : ℝ} {u c v d r q : ℤ}
    (hV : 0 < V) (hu : 0 < u) (hq : 0 < q) (hab : a ≤ b)
    (f : ℝ → ℂ) (hM : 0 ≤ M) (hbound : ∀ t ∈ Icc a b, ‖f t‖ ≤ M)
    (hint : IntervalIntegrable f volume a b) (hv : eVariationOn f (Icc a b) ≠ ∞) :
    ‖V⁻¹ • (∑ w ∈ V2.lowerRows ⌊V*a⌋ ⌊V*b⌋ u c v d r q, f ((w.1:ℝ)/V)) -
      (((q*u:ℤ):ℝ)⁻¹) • (∫ t in a..b, f t)‖ ≤
      V⁻¹ * ((eVariationOn f (Icc a b)).toReal + 2*M) := by
  rw [lowerRows_sum_on_scaled_grid hV hu hq]
  let Q : ℝ := ((q*u:ℤ):ℝ)
  have hQ : 0 < Q := by
    change 0 < ((q*u:ℤ):ℝ)
    exact_mod_cast (mul_pos hq hu)
  let S := ∑ j ∈ affineGrid a b ((v+r*u:ℤ)/V) (Q/V),
    f (((v+r*u:ℤ):ℝ)/V + (Q/V)*(j:ℝ))
  let I := ∫ t in a..b, f t
  have h0 := affine_progression_error (o := ((v+r*u:ℤ)/V)) f
    (div_pos hQ hV) hab hM hbound hint hv
  change ‖(Q/V) • S - I‖ ≤ _ at h0
  have hX : Q⁻¹ * (Q/V) = V⁻¹ := by
    field_simp [hQ.ne',hV.ne']
  have hY : Q⁻¹ • ((Q/V) • S - I) = V⁻¹ • S - Q⁻¹ • I := by
    rw [smul_sub,smul_smul,hX]
  change ‖V⁻¹ • S - Q⁻¹ • I‖ ≤ _
  rw [← hY, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hQ)]
  exact (mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hQ.le)).trans (by rw [← mul_assoc,hX])





theorem normalized_lowerRows_weighted_error {ι : Type*}
    (S : Finset ι) (w : ι → ℂ) (a b M : ι → ℝ)
    (u c v d r : ι → ℤ) (f : ι → ℝ → ℂ) {q : ℤ} {V : ℝ}
    (hV : 0 < V) (hq : 0 < q)
    (hu : ∀ i ∈ S, 0 < u i) (hab : ∀ i ∈ S, a i ≤ b i)
    (hM : ∀ i ∈ S, 0 ≤ M i)
    (hbound : ∀ i ∈ S, ∀ t ∈ Icc (a i) (b i), ‖f i t‖ ≤ M i)
    (hint : ∀ i ∈ S, IntervalIntegrable (f i) volume (a i) (b i))
    (hv : ∀ i ∈ S, eVariationOn (f i) (Icc (a i) (b i)) ≠ ∞) :
    ‖V⁻¹ • (∑ i ∈ S, w i *
        ∑ z ∈ V2.lowerRows ⌊V*a i⌋ ⌊V*b i⌋ (u i) (c i) (v i) (d i) (r i) q,
          f i ((z.1:ℝ)/V)) -
        ∑ i ∈ S, w i * ((((q*u i : ℤ):ℝ)⁻¹) • (∫ t in a i..b i, f i t))‖ ≤
      V⁻¹ * ∑ i ∈ S, ‖w i‖ * ((eVariationOn (f i) (Icc (a i) (b i))).toReal + 2*M i) := by
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_smul_comm, ← mul_sub, norm_mul]
  have h := normalized_lowerRows_error (c := c i) (v := v i) (d := d i) (r := r i)
    hV (hu i hi) hq (hab i hi) (f i) (hM i hi) (hbound i hi) (hint i hi) (hv i hi)
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_of_eq (by ac_rfl))

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.BV

def upperPairs (U a b : ℝ) (W r₁ r₂ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊ ×ˢ Finset.range ⌊U*b⌋₊).filter
    (fun p => p.2 < p.1 ∧ p.1 ≡ r₁ [MOD W] ∧ p.2 ≡ r₂ [MOD W] ∧ p.1.Coprime p.2)

theorem mem_upperPairs {U a b : ℝ} {W r₁ r₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ upperPairs U a b W r₁ r₂ ↔
      ⌊U*a⌋₊ < p.1 ∧ p.1 ≤ ⌊U*b⌋₊ ∧ p.2 < p.1 ∧
        p.1 ≡ r₁ [MOD W] ∧ p.2 ≡ r₂ [MOD W] ∧ p.1.Coprime p.2 := by
  simp only [upperPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Ioc,Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,_⟩,h₃⟩; exact ⟨h₁,h₂,h₃⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩; exact ⟨⟨⟨h₁,h₂⟩,h₃.trans_le h₂⟩,h₃,h₄⟩

theorem upperPairs_card (U a b : ℝ) (W r₁ r₂ : ℕ) :
    (upperPairs U a b W r₁ r₂).card ≤ ⌊U*b⌋₊^2 := by
  unfold upperPairs
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,Finset.card_range,Nat.card_Ioc,pow_two]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)


theorem sum_upperPairs {A : Type*} [AddCommMonoid A]
    (U a b : ℝ) (W r₁ r₂ : ℕ) (F : ℕ × ℕ → A) :
    (∑ p ∈ upperPairs U a b W r₁ r₂, F p) =
      ∑ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊, ∑ c ∈ Finset.Ico 0 u,
        if u ≡ r₁ [MOD W] ∧ c ≡ r₂ [MOD W] ∧ u.Coprime c then F (u,c) else 0 := by
  classical
  rw [upperPairs,Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro u hu
  have hC : (Finset.range ⌊U*b⌋₊).filter (fun c => c < u) = Finset.Ico 0 u := by
    ext c
    simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico]
    have hub := (Finset.mem_Ioc.mp hu).2
    omega
  rw [← hC,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hcu : c < u <;> simp [hcu]

def tSection (U : ℝ) (F : ℝ → ℝ → ℝ → ℂ) (p : ℕ × ℕ) (t : ℝ) : ℂ :=
  F ((p.1:ℝ)/U) t ((p.2:ℝ)/p.1)

def tMean (g h : ℝ) (F : ℝ → ℝ → ℝ → ℂ) (s ρ : ℝ) : ℂ :=
  ∫ t in g..h, F s t ρ

variable {q : ℕ} [NeZero q]



def normalizedRootSum (U V a b g h : ℝ) (W r₁ r₂ : ℕ) (x y : ZMod q)
    (F : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  V⁻¹ • ∑ p ∈ upperPairs U a b W r₁ r₂, ((U⁻¹:ℝ):ℂ) *
    ∑ z ∈ Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y p.1 p.2,
      tSection U F p ((z.1:ℝ)/V)

omit [NeZero q] in
theorem normalizedRootSum_plain (U V a b g h : ℝ) (W r₁ r₂ : ℕ) (x y : ZMod q)
    (F : ℝ → ℝ → ℝ → ℂ) :
    normalizedRootSum U V a b g h W r₁ r₂ x y F =
      (U*V)⁻¹ • ∑ p ∈ upperPairs U a b W r₁ r₂,
        ∑ z ∈ Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y p.1 p.2,
          tSection U F p ((z.1:ℝ)/V) := by
  unfold normalizedRootSum
  simp only [← Complex.real_smul, ← Finset.smul_sum, smul_smul,mul_inv_rev]



theorem mem_rootLower {U a b V g h : ℝ} {W r₁ r₂ : ℕ}
    {x y : ZMod q} {p : ℕ × ℕ} {v d : ℤ}
    (hV : 0 < V) (hqW : q ∣ W) (hp : p ∈ upperPairs U a b W r₁ r₂)
    (hd : (r₁:ZMod q)*y-(r₂:ZMod q)*x=1) :
    (v,d) ∈ Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y p.1 p.2 ↔
      g < (v:ℝ)/V ∧ (v:ℝ)/V ≤ h ∧
      (p.1:ℤ)*d-(p.2:ℤ)*v=1 ∧ (v:ZMod q)=x ∧ (d:ZMod q)=y := by
  have ht := mem_upperPairs.mp hp
  rw [Primitive.mem_prescribed ((Nat.zero_le _).trans_lt ht.1)
    ht.2.2.2.2.2 hqW ht.2.2.2.1 ht.2.2.2.2.1 hd]
  rw [Int.floor_lt,Int.le_floor,lt_div_iff₀ hV,div_le_iff₀ hV,mul_comm V g,mul_comm V h]

private theorem shear_main_eq (U a b g h : ℝ) (W r₁ r₂ q : ℕ)
    (F : ℝ → ℝ → ℝ → ℂ) :
    (∑ p ∈ upperPairs U a b W r₁ r₂, ((U⁻¹:ℝ):ℂ) *
      ((((q:ℤ)*(p.1:ℤ):ℤ):ℝ)⁻¹ • (∫ t in g..h, tSection U F p t))) =
    (q:ℝ)⁻¹ • primitivePlanar U a b W r₁ r₂ (tMean g h F) := by
  classical
  rw [sum_upperPairs,primitivePlanar,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases hh : u ≡ r₁ [MOD W] ∧ c ≡ r₂ [MOD W] ∧ u.Coprime c
  · simp only [ite_eq_left hh,← Complex.real_smul,smul_smul, Int.cast_mul,Int.cast_natCast,
      mul_inv_rev,tSection,tMean]
    congr 1
    ring
  · simp [hh]

set_option maxHeartbeats 1200000 in



theorem normalizedRootSum_shear_error {U V a b g h Mt Dt : ℝ}
    (hU : 0 < U) (hV : 0 < V) (ha : 0 ≤ a) (hab : a ≤ b) (hgh : g ≤ h)
    (W r₁ r₂ : ℕ) (x y : ZMod q) (F : ℝ → ℝ → ℝ → ℂ)
    (hMt : 0 ≤ Mt) (hDt : 0 ≤ Dt)
    (hbound : ∀ p ∈ upperPairs U a b W r₁ r₂, ∀ t ∈ Icc g h, ‖tSection U F p t‖ ≤ Mt)
    (hint : ∀ p ∈ upperPairs U a b W r₁ r₂, IntervalIntegrable (tSection U F p) volume g h)
    (hbv : ∀ p ∈ upperPairs U a b W r₁ r₂, eVariationOn (tSection U F p) (Icc g h) ≠ ∞)
    (hcost : ∀ p ∈ upperPairs U a b W r₁ r₂, bvCost (tSection U F p) g h Mt ≤ Dt) :
    ‖normalizedRootSum U V a b g h W r₁ r₂ x y F -
      (q:ℝ)⁻¹ • primitivePlanar U a b W r₁ r₂ (tMean g h F)‖ ≤
      Dt*b^2*U/V := by
  let T := upperPairs U a b W r₁ r₂
  have hq : 0 < (q:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hu (p : ℕ × ℕ) (hp : p ∈ T) : 0 < (p.1:ℤ) := by
    exact_mod_cast (Nat.zero_le _).trans_lt (mem_upperPairs.mp hp).1
  have herr := normalized_lowerRows_weighted_error T (fun _ => ((U⁻¹:ℝ):ℂ))
    (fun _ => g) (fun _ => h) (fun _ => Mt) (fun p => (p.1:ℤ)) (fun p => (p.2:ℤ))
    (fun p => -(p.1.gcdB p.2)) (fun p => p.1.gcdA p.2)
    (fun p => rowResidue (-(p.1.gcdB p.2)) (p.1.gcdA p.2) x y)
    (tSection U F) hV hq hu (fun _ _ => hgh) (fun _ _ => hMt) hbound hint hbv
  have h' :
      ‖normalizedRootSum U V a b g h W r₁ r₂ x y F -
        (q:ℝ)⁻¹ • primitivePlanar U a b W r₁ r₂ (tMean g h F)‖ ≤
      V⁻¹ * ∑ p ∈ T, U⁻¹ * bvCost (tSection U F p) g h Mt := by
    have hU0 := inv_nonneg.mpr hU.le
    change ‖normalizedRootSum U V a b g h W r₁ r₂ x y F -
        (∑ p ∈ T, ((U⁻¹:ℝ):ℂ) * ((((q:ℤ)*(p.1:ℤ):ℤ):ℝ)⁻¹ •
          (∫ t in g..h, tSection U F p t)))‖ ≤ _ at herr
    rw [shear_main_eq] at herr
    simpa only [Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg hU0,bvCost] using herr
  have hcard : (T.card:ℝ) ≤ (U*b)^2 := by
    have hcast : (T.card:ℝ) ≤ (⌊U*b⌋₊:ℝ)^2 := by
      exact_mod_cast upperPairs_card U a b W r₁ r₂
    exact hcast.trans (pow_le_pow_left₀ (by positivity)
      (Nat.floor_le (mul_nonneg hU.le (ha.trans hab))) 2)
  refine h'.trans ?_
  calc
    _ ≤ V⁻¹ * ∑ p ∈ T, U⁻¹ * Dt := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV.le)
      exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hcost p hp)
        (inv_nonneg.mpr hU.le)
    _ = V⁻¹ * ((T.card:ℝ)*(U⁻¹*Dt)) := by simp
    _ ≤ V⁻¹ * ((U*b)^2*(U⁻¹*Dt)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (inv_nonneg.mpr hU.le) hDt)) (inv_nonneg.mpr hV.le)
    _ = _ := by field_simp [hV.ne',hU.ne']

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.BV
variable {q : ℕ} [NeZero q]

set_option maxHeartbeats 2000000 in




theorem normalizedRootSum_euler_error
    {U V a b g h Mt Dt Mρ Ms D : ℝ} {N W r₁ r₂ : ℕ}
    (hU : 1 ≤ U) (hV : 0 < V) (ha : 1 ≤ a) (hab : a ≤ b) (hgh : g ≤ h)
    (hN : ⌊U*b⌋₊ ≤ N) (hW : 0 < W) (hp : Primitive.PrimitiveMod W r₁ r₂)
    (x y : ZMod q) (F : ℝ → ℝ → ℝ → ℂ)
    (hMt : 0 ≤ Mt) (hDt : 0 ≤ Dt)
    (htbound : ∀ p ∈ upperPairs U a b W r₁ r₂, ∀ t ∈ Icc g h, ‖tSection U F p t‖ ≤ Mt)
    (htint : ∀ p ∈ upperPairs U a b W r₁ r₂, IntervalIntegrable (tSection U F p) volume g h)
    (htbv : ∀ p ∈ upperPairs U a b W r₁ r₂, eVariationOn (tSection U F p) (Icc g h) ≠ ∞)
    (htcost : ∀ p ∈ upperPairs U a b W r₁ r₂, bvCost (tSection U F p) g h Mt ≤ Dt)
    (hMρ : 0 ≤ Mρ) (hMs : 0 ≤ Ms) (hD : 0 ≤ D)
    (hρbound : ∀ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊, ∀ ρ ∈ Icc (0:ℝ) 1,
      ‖tMean g h F ((u:ℝ)/U) ρ‖ ≤ Mρ)
    (hρint : ∀ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊,
      IntervalIntegrable (tMean g h F ((u:ℝ)/U)) volume 0 1)
    (hρbv : ∀ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊,
      eVariationOn (tMean g h F ((u:ℝ)/U)) (Icc (0:ℝ) 1) ≠ ∞)
    (hρcost : ∀ u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊,
      bvCost (tMean g h F ((u:ℝ)/U)) 0 1 Mρ ≤ D)
    (hsbound : ∀ s ∈ Icc a b, ‖rhoMean (tMean g h F) s‖ ≤ Ms)
    (hsint : IntervalIntegrable (rhoMean (tMean g h F)) volume a b)
    (hsbv : eVariationOn (rhoMean (tMean g h F)) (Icc a b) ≠ ∞)
    (hscost : bvCost (rhoMean (tMean g h F)) a b Ms ≤ D) :
    ‖normalizedRootSum U V a b g h W r₁ r₂ x y F -
      ((q:ℝ)⁻¹*Primitive.eulerDensity W) • (∫ s in a..b, rhoMean (tMean g h F) s)‖ ≤
      Dt*b^2*U/V + (q:ℝ)⁻¹ *
        (U⁻¹*(D*(b-a+1)*((1+Real.log N)/(W:ℝ)) + 2*D*(N:ℝ)*U⁻¹) +
          (1/((N:ℝ)*(W:ℝ)^2))*((b-a)*Ms)) := by
  let I := ∫ s in a..b, rhoMean (tMean g h F) s
  let X := normalizedRootSum U V a b g h W r₁ r₂ x y F
  let P := primitivePlanar U a b W r₁ r₂ (tMean g h F)
  let Dens := Primitive.density N W • I
  let Euler := Primitive.eulerDensity W • I
  let PE := U⁻¹*(D*(b-a+1)*((1+Real.log N)/(W:ℝ)) + 2*D*(N:ℝ)*U⁻¹)
  have hN0 : 0 < N := by
    have hb : 1 ≤ b := ha.trans hab
    have hUb : (1:ℝ) ≤ U*b := by
      calc
        1 = 1*1 := by norm_num
        _ ≤ U*b := mul_le_mul hU hb (by norm_num) (zero_le_one.trans hU)
    exact (Nat.floor_pos.mpr hUb).trans_le hN
  have hX : ‖X-(q:ℝ)⁻¹ • P‖ ≤ Dt*b^2*U/V :=
    normalizedRootSum_shear_error (zero_lt_one.trans_le hU) hV
      (zero_le_one.trans ha) hab hgh W r₁ r₂ x y F hMt hDt htbound htint htbv htcost
  have hP : ‖P-Dens‖ ≤ PE :=
    primitivePlanar_density_error hU ha hab hN hW hp (tMean g h F)
      hMρ hMs hD hρbound hρint hρbv hρcost hsbound hsint hsbv hscost
  have hIB : ‖I‖ ≤ (b-a)*Ms := by
    have hf (s : ℝ) (hs : s ∈ Ι a b) : ‖rhoMean (tMean g h F) s‖ ≤ Ms := by
      rw [Set.uIoc_of_le hab] at hs
      exact hsbound s ⟨hs.1.le,hs.2⟩
    simpa [I,abs_of_nonneg (sub_nonneg.mpr hab),mul_comm Ms] using
      intervalIntegral.norm_integral_le_of_norm_le_const hf
  have hE : ‖Dens-Euler‖ ≤ (1/((N:ℝ)*(W:ℝ)^2))*((b-a)*Ms) :=
    (density_smul_tail hN0 hW I).trans (mul_le_mul_of_nonneg_left hIB (by positivity))
  have hPE :
    ‖P-Euler‖ ≤ PE+(1/((N:ℝ)*(W:ℝ)^2))*((b-a)*Ms) := by
    rw [show P-Euler = (P-Dens)+(Dens-Euler) by abel]
    exact (norm_add_le _ _).trans (add_le_add hP hE)
  change ‖X - ((q:ℝ)⁻¹*Primitive.eulerDensity W) • I‖ ≤ _
  rw [← smul_smul]
  change ‖X - (q:ℝ)⁻¹ • Euler‖ ≤ _
  rw [show X-(q:ℝ)⁻¹ • Euler = (X-(q:ℝ)⁻¹ • P)+(q:ℝ)⁻¹ • (P-Euler) by
    rw [smul_sub]; abel]
  apply (norm_add_le _ _).trans
  apply add_le_add hX
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left hPE (by positivity)

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.BV




theorem variation_intervalMean_le {α : Type*} [LinearOrder α] {S : Set α}
    (F : α → ℝ → ℂ) {c d B : ℝ} (hcd : c ≤ d) (hB : 0 ≤ B)
    (hi : ∀ x ∈ S, IntervalIntegrable (F x) volume c d)
    (hv : ∀ t ∈ Icc c d, eVariationOn (fun x => F x t) S ≤ ENNReal.ofReal B) :
    eVariationOn (fun x => ∫ t in c..d, F x t) S ≤ ENNReal.ofReal (B*(d-c)) := by
  apply iSup_le
  rintro ⟨n, ⟨xs, hmono, hmem⟩⟩
  let Δ (i : ℕ) (t : ℝ) := F (xs (i+1)) t - F (xs i) t
  have hint (i : ℕ) : IntervalIntegrable (Δ i) volume c d :=
    (hi (xs (i+1)) (hmem (i+1))).sub (hi (xs i) (hmem i))
  have hiΔ (i : ℕ) :
      ‖(∫ t in c..d, F (xs (i+1)) t) - (∫ t in c..d, F (xs i) t)‖ ≤
      ∫ t in c..d, ‖Δ i t‖ := by
    rw [← intervalIntegral.integral_sub (hi _ (hmem (i+1))) (hi _ (hmem i))]
    exact intervalIntegral.norm_integral_le_integral_norm hcd
  have hpoint (t : ℝ) (ht : t ∈ Icc c d) :
      (∑ i ∈ range n, ‖Δ i t‖) ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    have he := (eVariationOn.sum_le (f := fun x => F x t) (n := n) hmono hmem).trans (hv t ht)
    simpa only [edist_dist,dist_eq_norm,Δ] using he
  have h_int_norm :
      ‖∫ t in c..d, ∑ i ∈ range n, ‖Δ i t‖‖ ≤ B*(d-c) := by
    have hpt (t : ℝ) (ht : t ∈ Ι c d) :
        ‖∑ i ∈ range n, ‖Δ i t‖‖ ≤ B := by
      rw [Set.uIoc_of_le hcd] at ht
      rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
      exact hpoint t ⟨ht.1.le,ht.2⟩
    simpa only [abs_of_nonneg (sub_nonneg.mpr hcd)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simp only [edist_dist,dist_eq_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ∑ i ∈ range n, ∫ t in c..d, ‖Δ i t‖ := Finset.sum_le_sum fun i _ => hiΔ i
    _ = ∫ t in c..d, ∑ i ∈ range n, ‖Δ i t‖ :=
      (intervalIntegral.integral_finsetSum fun i _ => (hint i).norm).symm
    _ ≤ _ := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h_int_norm)



theorem bvCost_intervalMean_le (F : ℝ → ℝ → ℂ) {a b c d M B : ℝ}
    (hcd : c ≤ d) (_hM : 0 ≤ M) (hB : 0 ≤ B)
    (hi : ∀ x ∈ Icc a b, IntervalIntegrable (F x) volume c d)
    (hf : ∀ x ∈ Icc a b, ∀ t ∈ Icc c d, ‖F x t‖ ≤ M)
    (hv : ∀ t ∈ Icc c d, eVariationOn (fun x => F x t) (Icc a b) ≤ ENNReal.ofReal B) :
    let H x := ∫ t in c..d, F x t
    (∀ x ∈ Icc a b, ‖H x‖ ≤ M*(d-c)) ∧
    eVariationOn H (Icc a b) ≠ ∞ ∧
    bvCost H a b (M*(d-c)) ≤ (B+2*M)*(d-c) := by
  dsimp only
  have he := variation_intervalMean_le F hcd hB hi hv
  refine ⟨?_,ne_top_of_le_ne_top ENNReal.ofReal_ne_top he,?_⟩
  · intro x hx
    have hF (t : ℝ) (ht : t ∈ Ι c d) : ‖F x t‖ ≤ M := by
      rw [Set.uIoc_of_le hcd] at ht
      exact hf x hx t ⟨ht.1.le,ht.2⟩
    simpa only [abs_of_nonneg (sub_nonneg.mpr hcd)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hF
  · have he' := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    rw [ENNReal.toReal_ofReal (mul_nonneg hB (sub_nonneg.mpr hcd))] at he'
    unfold bvCost
    linarith

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.BV

private theorem intervalIntegrable_of_measurable_bounded {f : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hm : Measurable f) (hM : ∀ x ∈ Icc a b, ‖f x‖ ≤ M) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  apply Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hm.aestronglyMeasurable
  rw [ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun t ht => hM t ⟨ht.1.le,ht.2⟩

private theorem measurable_intervalMean {X : Type*} [MeasurableSpace X]
    {G : X → ℝ → ℂ} {g h : ℝ} (hgh : g ≤ h)
    (hG : Measurable (Function.uncurry G)) :
    Measurable (fun x => ∫ t in g..h, G x t) := by
  simpa only [intervalIntegral.integral_of_le hgh] using
    (hG.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioc g h))).measurable

private theorem measurable_tMean {F : ℝ → ℝ → ℝ → ℂ} {g h : ℝ}
    (hgh : g ≤ h) (hF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)) :
    Measurable (Function.uncurry (tMean g h F)) := by
  have hh : Measurable (fun p : (ℝ × ℝ) × ℝ => F p.1.1 p.2 p.1.2) :=
    hF.comp (show Measurable (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2,p.1.2)) by fun_prop)
  exact measurable_intervalMean (g := g) (h := h) (G := fun (p : ℝ × ℝ) t => F p.1 t p.2) hgh hh

variable {q : ℕ} [NeZero q]

set_option maxHeartbeats 2500000 in



theorem normalizedRootSum_euler_of_sectionalBV
    {U V a b g h M B : ℝ} {N W r₁ r₂ : ℕ}
    (hU : 1 ≤ U) (hV : 0 < V) (ha : 1 ≤ a) (hab : a ≤ b) (hgh : g ≤ h)
    (hN : ⌊U*b⌋₊ ≤ N) (hW : 0 < W) (hp : Primitive.PrimitiveMod W r₁ r₂)
    (x y : ZMod q) (F : ℝ → ℝ → ℝ → ℂ)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1, ‖F s t ρ‖ ≤ M)
    (hvt : ∀ s ∈ Icc a b, ∀ ρ ∈ Icc (0:ℝ) 1,
      eVariationOn (fun t => F s t ρ) (Icc g h) ≤ ENNReal.ofReal B)
    (hvρ : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h,
      eVariationOn (fun ρ => F s t ρ) (Icc (0:ℝ) 1) ≤ ENNReal.ofReal B)
    (hvs : ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1,
      eVariationOn (fun s => F s t ρ) (Icc a b) ≤ ENNReal.ofReal B) :
    let D := B+2*M
    let w := h-g
    ‖normalizedRootSum U V a b g h W r₁ r₂ x y F -
      ((q:ℝ)⁻¹*Primitive.eulerDensity W) • (∫ s in a..b, rhoMean (tMean g h F) s)‖ ≤
      D*b^2*U/V + (q:ℝ)⁻¹ *
        (U⁻¹*(D*w*(b-a+1)*((1+Real.log N)/(W:ℝ)) + 2*(D*w)*(N:ℝ)*U⁻¹) +
          (1/((N:ℝ)*(W:ℝ)^2))*((b-a)*(M*w))) := by
  dsimp only
  let L := h-g
  let A := tMean g h F
  have hL : 0 ≤ L := sub_nonneg.mpr hgh
  have hM' := mul_nonneg hM hL
  have hB' := mul_nonneg hB hL
  have hD' := mul_nonneg (by linarith : 0 ≤ B+2*M) hL
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hb0 := ha0.trans hab
  have hS (u : ℕ) (hu : u ∈ Finset.Ioc ⌊U*a⌋₊ ⌊U*b⌋₊) : ((u:ℝ)/U) ∈ Icc a b := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hu
    refine ⟨(le_div_iff₀ hU0).mpr ?_,(div_le_iff₀ hU0).mpr ?_⟩
    · rw [mul_comm a U]
      exact ((Nat.floor_lt (mul_nonneg hU0.le ha0)).mp h₁).le
    · rw [mul_comm b U]
      exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le (mul_nonneg hU0.le hb0))
  have hPS (p : ℕ × ℕ) (hp' : p ∈ upperPairs U a b W r₁ r₂) :
      ((p.1:ℝ)/U) ∈ Icc a b ∧ ((p.2:ℝ)/p.1) ∈ Icc (0:ℝ) 1 := by
    have hm := mem_upperPairs.mp hp'
    have hm₁ : 0 < (p.1:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hm.1
    refine ⟨hS p.1 (Finset.mem_Ioc.mpr ⟨hm.1,hm.2.1⟩), ?_⟩
    exact ⟨by positivity, (div_le_one hm₁).mpr (Nat.cast_le.mpr hm.2.2.1.le)⟩
  have htI (s : ℝ) (hs : s ∈ Icc a b) (ρ : ℝ) (hρ : ρ ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun t => F s t ρ) volume g h :=
    intervalIntegrable_of_measurable_bounded hgh
      (hF.comp (show Measurable (fun t : ℝ => (s,t,ρ)) by fun_prop))
      (fun t ht => hbound s hs t ht ρ hρ)
  have hAρ (s : ℝ) (hs : s ∈ Icc a b) :
      (∀ ρ ∈ Icc (0:ℝ) 1, ‖A s ρ‖ ≤ M*L) ∧
      eVariationOn (A s) (Icc (0:ℝ) 1) ≠ ∞ ∧
      bvCost (A s) 0 1 (M*L) ≤ (B+2*M)*L :=
    bvCost_intervalMean_le (fun ρ t => F s t ρ) hgh hM hB
      (fun ρ hρ => htI s hs ρ hρ) (fun ρ hρ t ht => hbound s hs t ht ρ hρ)
      (fun t ht => hvρ s hs t ht)
  have hAm : Measurable (Function.uncurry A) := measurable_tMean hgh hF
  have hAI (s : ℝ) (hs : s ∈ Icc a b) : IntervalIntegrable (A s) volume 0 1 :=
    intervalIntegrable_of_measurable_bounded (by norm_num)
      (hAm.comp (show Measurable (fun ρ : ℝ => (s,ρ)) by fun_prop))
      (hAρ s hs).1
  have hAs (ρ : ℝ) (hρ : ρ ∈ Icc (0:ℝ) 1) :
      eVariationOn (fun s => A s ρ) (Icc a b) ≤ ENNReal.ofReal (B*L) :=
    variation_intervalMean_le (fun s t => F s t ρ) hgh hB
      (fun s hs => htI s hs ρ hρ) (fun t ht => hvs t ht ρ hρ)
  have hRcost :
      (∀ s ∈ Icc a b, ‖rhoMean A s‖ ≤ M*L) ∧
      eVariationOn (rhoMean A) (Icc a b) ≠ ∞ ∧
      bvCost (rhoMean A) a b (M*L) ≤ (B+2*M)*L := by
    have hh := bvCost_intervalMean_le A (c:=0) (d:=1) (by norm_num) hM' hB'
      hAI (fun s hs => (hAρ s hs).1) hAs
    refine ⟨?_,hh.2.1,?_⟩
    · intro s hs
      change ‖∫ t in (0:ℝ)..1, A s t‖ ≤ _
      simpa only [sub_zero,mul_one] using hh.1 s hs
    · have hh' := hh.2.2
      simp only [sub_zero,mul_one] at hh'
      calc
        _ ≤ B*L+2*(M*L) := hh'
        _ = _ := by ring
  have hRI : IntervalIntegrable (rhoMean A) volume a b :=
    intervalIntegrable_of_measurable_bounded hab (measurable_intervalMean (by norm_num) hAm) hRcost.1
  have htfinite (p : ℕ × ℕ) (hp' : p ∈ upperPairs U a b W r₁ r₂) :
      eVariationOn (tSection U F p) (Icc g h) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvt _ (hPS p hp').1 _ (hPS p hp').2)
  have htc (p : ℕ × ℕ) (hp' : p ∈ upperPairs U a b W r₁ r₂) :
      bvCost (tSection U F p) g h M ≤ B+2*M := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvt _ (hPS p hp').1 _ (hPS p hp').2)
    rw [ENNReal.toReal_ofReal hB] at hh
    unfold bvCost tSection
    exact add_le_add hh le_rfl
  exact normalizedRootSum_euler_error hU hV ha hab hgh hN hW hp x y F hM (by linarith)
    (fun p hp' t ht => hbound _ (hPS p hp').1 t ht _ (hPS p hp').2)
    (fun p hp' => htI _ (hPS p hp').1 _ (hPS p hp').2) htfinite htc
    hM' hM' hD' (fun u hu => (hAρ _ (hS u hu)).1)
    (fun u hu => hAI _ (hS u hu))
    (fun u hu => (hAρ _ (hS u hu)).2.1)
    (fun u hu => (hAρ _ (hS u hu)).2.2)
    hRcost.1 hRI hRcost.2.1 hRcost.2.2

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.BV


def closedUpperPairs (U a b : ℝ) (W r₁ r₂ : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 ⌊U*b⌋₊ ×ˢ Finset.range ⌊U*b⌋₊).filter
    (fun p => U*a ≤ (p.1:ℝ) ∧ p.2 < p.1 ∧
      p.1 ≡ r₁ [MOD W] ∧ p.2 ≡ r₂ [MOD W] ∧ p.1.Coprime p.2)

theorem mem_closedUpperPairs {U a b : ℝ} {W r₁ r₂ : ℕ} {p : ℕ × ℕ} :
    p ∈ closedUpperPairs U a b W r₁ r₂ ↔
      0 < p.1 ∧ p.1 ≤ ⌊U*b⌋₊ ∧ U*a ≤ (p.1:ℝ) ∧ p.2 < p.1 ∧
        p.1 ≡ r₁ [MOD W] ∧ p.2 ≡ r₂ [MOD W] ∧ p.1.Coprime p.2 := by
  simp only [closedUpperPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc,Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨h₁,h₂⟩,_⟩,h₃⟩; exact ⟨h₁,h₂,h₃⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩; exact ⟨⟨⟨h₁,h₂⟩,h₄.trans_le h₂⟩,h₃,h₄,h₅⟩

theorem upperPairs_subset_closed {U a b : ℝ} (hUa : 0 ≤ U*a) (W r₁ r₂ : ℕ) :
    upperPairs U a b W r₁ r₂ ⊆ closedUpperPairs U a b W r₁ r₂ := by
  intro p hp
  have h := mem_upperPairs.mp hp
  exact mem_closedUpperPairs.mpr ⟨(Nat.zero_le _).trans_lt h.1,h.2.1,
    (Nat.floor_lt hUa |>.mp h.1).le,h.2.2⟩

theorem closedUpperPairs_card (U a b : ℝ) (W r₁ r₂ : ℕ) :
    (closedUpperPairs U a b W r₁ r₂).card ≤ ⌊U*b⌋₊^2 := by
  unfold closedUpperPairs
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,Finset.card_range,Nat.card_Icc]
  simp [pow_two]

theorem upper_face_eq {U a b : ℝ} {W r₁ r₂ : ℕ} {p : ℕ × ℕ} (hUa : 0 ≤ U*a)
    (hp : p ∈ closedUpperPairs U a b W r₁ r₂ \ upperPairs U a b W r₁ r₂) :
    (p.1:ℝ) = U*a := by
  obtain ⟨hcl,hop⟩ := Finset.mem_sdiff.mp hp
  have h := mem_closedUpperPairs.mp hcl
  have h₁ : p.1 ≤ ⌊U*a⌋₊ := by
    by_contra! hh
    exact hop (mem_upperPairs.mpr ⟨hh,h.2.1,h.2.2.2⟩)
  exact ((Nat.cast_le.mpr h₁).trans (Nat.floor_le hUa)).antisymm h.2.2.1



theorem upper_face_card {U a b : ℝ} {W r₁ r₂ : ℕ} (hUa : 0 ≤ U*a) :
    (((closedUpperPairs U a b W r₁ r₂ \ upperPairs U a b W r₁ r₂).card : ℕ):ℝ) ≤ U*a := by
  classical
  let T := closedUpperPairs U a b W r₁ r₂ \ upperPairs U a b W r₁ r₂
  by_cases hT : T.Nonempty
  · obtain ⟨p₀,hp₀⟩ := hT
    have hT₀ : ∀ p ∈ T, p.1 = p₀.1 := by
      intro p hp
      have he := (upper_face_eq hUa hp).trans ((upper_face_eq hUa hp₀).symm)
      exact_mod_cast he
    have hine : Set.InjOn (Prod.snd : ℕ × ℕ → ℕ) (T : Set (ℕ × ℕ)) := by
      intro p hp q hq he
      exact Prod.ext ((hT₀ p hp).trans (hT₀ q hq).symm) he
    have hsub : T.image Prod.snd ⊆ Finset.range p₀.1 := by
      intro c hc
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
      have h := mem_closedUpperPairs.mp ((Finset.mem_sdiff.mp hp).1)
      rw [Finset.mem_range,← hT₀ p hp]
      exact h.2.2.2.1
    change (T.card:ℝ) ≤ U*a
    rw [← Finset.card_image_of_injOn hine,← upper_face_eq hUa hp₀]
    exact_mod_cast ((Finset.card_le_card hsub).trans_eq (Finset.card_range p₀.1))
  · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card:ℝ) ≤ U*a
    simp [hz,hUa]

variable {q : ℕ} [NeZero q]




def closedPrescribed (V g h : ℝ) (x y : ZMod q) (u c : ℕ) : Finset (ℤ × ℤ) :=
  Primitive.prescribed (⌈V*g⌉-1) ⌊V*h⌋ x y u c

theorem mem_closedPrescribed {V g h : ℝ} {x y : ZMod q}
    {W r₁ r₂ u c : ℕ} {v d : ℤ} (hV : 0 < V) (hu : 0 < u) (hc : u.Coprime c)
    (hqW : q ∣ W) (hur : u ≡ r₁ [MOD W]) (hcr : c ≡ r₂ [MOD W])
    (hd : (r₁:ZMod q)*y-(r₂:ZMod q)*x=1) :
    (v,d) ∈ closedPrescribed V g h x y u c ↔
      g ≤ (v:ℝ)/V ∧ (v:ℝ)/V ≤ h ∧
      (u:ℤ)*d-(c:ℤ)*v=1 ∧ (v:ZMod q)=x ∧ (d:ZMod q)=y := by
  have hceil : ⌈V*g⌉-1 < v ↔ ⌈V*g⌉ ≤ v := by omega
  rw [closedPrescribed,Primitive.mem_prescribed hu hc hqW hur hcr hd,hceil,
    Int.ceil_le,Int.le_floor,le_div_iff₀ hV,div_le_iff₀ hV,mul_comm V g,mul_comm V h]

private theorem lower_mem_open {V g h : ℝ} {x y : ZMod q}
    {W r₁ r₂ u c : ℕ} {v d : ℤ} (hV : 0 < V) (hu : 0 < u) (hc : u.Coprime c)
    (hqW : q ∣ W) (hur : u ≡ r₁ [MOD W]) (hcr : c ≡ r₂ [MOD W])
    (hd : (r₁:ZMod q)*y-(r₂:ZMod q)*x=1) :
    (v,d) ∈ Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y u c ↔
      g < (v:ℝ)/V ∧ (v:ℝ)/V ≤ h ∧
      (u:ℤ)*d-(c:ℤ)*v=1 ∧ (v:ZMod q)=x ∧ (d:ZMod q)=y := by
  rw [Primitive.mem_prescribed hu hc hqW hur hcr hd,
    Int.floor_lt,Int.le_floor,lt_div_iff₀ hV,div_le_iff₀ hV,mul_comm V g,mul_comm V h]

theorem prescribed_subset_closed {V g h : ℝ} {x y : ZMod q}
    {W r₁ r₂ u c : ℕ} (hV : 0 < V) (hu : 0 < u) (hc : u.Coprime c)
    (hqW : q ∣ W) (hur : u ≡ r₁ [MOD W]) (hcr : c ≡ r₂ [MOD W])
    (hd : (r₁:ZMod q)*y-(r₂:ZMod q)*x=1) :
    Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y u c ⊆ closedPrescribed V g h x y u c := by
  rintro ⟨v,d⟩ hmem
  have h := (lower_mem_open hV hu hc hqW hur hcr hd).mp hmem
  exact (mem_closedPrescribed hV hu hc hqW hur hcr hd).mpr ⟨h.1.le,h.2⟩



theorem lower_face_card_le_one {V g h : ℝ} {x y : ZMod q}
    {W r₁ r₂ u c : ℕ} (hV : 0 < V) (hu : 0 < u) (hc : u.Coprime c)
    (hqW : q ∣ W) (hur : u ≡ r₁ [MOD W]) (hcr : c ≡ r₂ [MOD W])
    (hd : (r₁:ZMod q)*y-(r₂:ZMod q)*x=1) :
    (closedPrescribed V g h x y u c \ Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y u c).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  rintro ⟨v₁,d₁⟩ ⟨v₂,d₂⟩ h₁ h₂
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp h₁
  obtain ⟨hc',hd'⟩ := Finset.mem_sdiff.mp h₂
  have H₁ := (mem_closedPrescribed hV hu hc hqW hur hcr hd).mp ha
  have H₂ := (mem_closedPrescribed hV hu hc hqW hur hcr hd).mp hc'
  have hv₁ : (v₁:ℝ)/V = g := le_antisymm (le_of_not_gt (fun h' =>
    hb ((lower_mem_open hV hu hc hqW hur hcr hd).mpr ⟨h',H₁.2⟩))) H₁.1
  have hv₂ : (v₂:ℝ)/V = g := le_antisymm (le_of_not_gt (fun h' =>
    hd' ((lower_mem_open hV hu hc hqW hur hcr hd).mpr ⟨h',H₂.2⟩))) H₂.1
  have hv : v₁=v₂ := by
    have he := congrArg (fun x : ℝ => x*V) (hv₁.trans hv₂.symm)
    simp only [div_mul_cancel₀ _ hV.ne'] at he
    exact_mod_cast he
  refine Prod.ext hv ?_
  have huZ : (0:ℤ) < u := by exact_mod_cast hu
  apply mul_left_cancel₀ huZ.ne'
  have H₁' := H₁.2.2.1
  rw [hv] at H₁'
  linarith [H₂.2.2.1]


theorem affineGrid_card_le {a b o h : ℝ} (hh : 0 < h) (hab : a ≤ b) :
    ((affineGrid a b o h).card:ℝ) ≤ (b-a)/h+1 := by
  let x := (a-o)/h
  let y := (b-o)/h
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hh.le
  have hfloor := Int.floor_mono hxy
  have he : ((⌊y⌋-⌊x⌋).toNat:ℤ) = ⌊y⌋-⌊x⌋ := Int.toNat_of_nonneg (sub_nonneg.mpr hfloor)
  have her : ((⌊y⌋-⌊x⌋).toNat:ℝ) = (⌊y⌋:ℝ)-(⌊x⌋:ℝ) := by exact_mod_cast he
  change ((Finset.Ioc ⌊x⌋ ⌊y⌋).card:ℝ) ≤ _
  rw [Int.card_Ioc,her]
  have hs : y-x = (b-a)/h := by unfold x y; ring
  rw [← hs]
  linarith [Int.floor_le y,Int.lt_floor_add_one x]


theorem prescribed_scaled_card_le {V g h : ℝ} {x y : ZMod q}
    {u c : ℕ} (hV : 0 < V) (hgh : g ≤ h) (hu : 0 < u) :
    ((Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y u c).card:ℝ) ≤
      V*(h-g)/((q:ℝ)*(u:ℝ))+1 := by
  have huZ : 0 < (u:ℤ) := by exact_mod_cast hu
  have hqZ : 0 < (q:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let v := -(u.gcdB c)
  let d := u.gcdA c
  let r := rowResidue v d x y
  let o : ℝ := ((v+r*(u:ℤ):ℤ):ℝ)/V
  let H : ℝ := (((q:ℤ)*(u:ℤ):ℤ):ℝ)/V
  have Hpos : 0 < H := div_pos (by exact_mod_cast mul_pos hqZ huZ) hV
  have he := lowerRows_sum_on_scaled_grid (a:=g) (b:=h) (c:=(c:ℤ))
    (v:=v) (d:=d) (r:=r) hV huZ hqZ (fun _ => (1:ℂ))
  change (∑ _w ∈ Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y u c, (1:ℂ)) =
    ∑ _j ∈ affineGrid g h o H, (1:ℂ) at he
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at he
  have hcards : (Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y u c).card =
      (affineGrid g h o H).card := by exact_mod_cast he
  rw [hcards]
  apply (affineGrid_card_le Hpos hgh).trans
  apply le_of_eq
  unfold H
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,div_div_eq_mul_div,mul_comm (h-g) V]

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.BV

variable {q : ℕ} [NeZero q]

def closedRootSum (U V a b g h : ℝ) (W r₁ r₂ : ℕ) (x y : ZMod q)
    (F : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  (U*V)⁻¹ • ∑ p ∈ closedUpperPairs U a b W r₁ r₂,
    ∑ z ∈ closedPrescribed V g h x y p.1 p.2, tSection U F p ((z.1:ℝ)/V)

private theorem norm_sum_le_card_mul {α : Type*} (S : Finset α) (f : α → ℂ) (M : ℝ)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ M) : ‖∑ x ∈ S, f x‖ ≤ (S.card:ℝ)*M := by
  calc
    _ ≤ ∑ _x ∈ S, M := (norm_sum_le _ _).trans (Finset.sum_le_sum hf)
    _ = _ := by simp

set_option maxHeartbeats 2500000 in




theorem closedRootSum_sub_normalizedRootSum {U V a b g h M : ℝ} {W r₁ r₂ : ℕ}
    (hU : 0 < U) (hV : 0 < V) (ha : 0 < a) (hab : a ≤ b) (hgh : g ≤ h)
    (hqW : q ∣ W) {x y : ZMod q} (hdet : (r₁:ZMod q)*y-(r₂:ZMod q)*x=1)
    (F : ℝ → ℝ → ℝ → ℂ) (hM : 0 ≤ M)
    (hF : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1, ‖F s t ρ‖ ≤ M) :
    ‖closedRootSum U V a b g h W r₁ r₂ x y F -
      normalizedRootSum U V a b g h W r₁ r₂ x y F‖ ≤
      M*(b^2*U/V)+M*((h-g)/((q:ℝ)*U)+a/V) := by
  classical
  let S := closedUpperPairs U a b W r₁ r₂
  let T := upperPairs U a b W r₁ r₂
  let E := S \ T
  let C (p : ℕ × ℕ) := closedPrescribed V g h x y p.1 p.2
  let O (p : ℕ × ℕ) := Primitive.prescribed ⌊V*g⌋ ⌊V*h⌋ x y p.1 p.2
  let G (p : ℕ × ℕ) (z : ℤ × ℤ) := tSection U F p ((z.1:ℝ)/V)
  let θ := (U*V)⁻¹
  let middle := θ • ∑ p ∈ S, ∑ z ∈ O p, G p z
  have hθ : 0 ≤ θ := inv_nonneg.mpr (mul_nonneg hU.le hV.le)
  have hUa : 0 ≤ U*a := mul_nonneg hU.le ha.le
  have hb : 0 ≤ b := ha.le.trans hab
  have hTS : T ⊆ S := upperPairs_subset_closed hUa W r₁ r₂
  have hOS (p : ℕ × ℕ) (hp : p ∈ S) : O p ⊆ C p := by
    have h := mem_closedUpperPairs.mp hp
    exact prescribed_subset_closed hV h.1 h.2.2.2.2.2.2 hqW h.2.2.2.2.1 h.2.2.2.2.2.1 hdet
  have hnorm (p : ℕ × ℕ) (hp : p ∈ S) (z : ℤ × ℤ) (hz : z ∈ C p) : ‖G p z‖ ≤ M := by
    have hh := mem_closedUpperPairs.mp hp
    have hs : (p.1:ℝ)/U ∈ Icc a b := by
      have h1 : (p.1:ℝ) ≤ U*b := (Nat.cast_le.mpr hh.2.1).trans
        (Nat.floor_le (mul_nonneg hU.le hb))
      refine ⟨(le_div_iff₀ hU).mpr ?_,(div_le_iff₀ hU).mpr ?_⟩
      · simpa only [mul_comm a U] using hh.2.2.1
      · simpa only [mul_comm b U] using h1
    have hr : (p.2:ℝ)/(p.1:ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨by positivity,(div_le_one (Nat.cast_pos.mpr hh.1)).mpr (Nat.cast_le.mpr hh.2.2.2.1.le)⟩
    rcases z with ⟨v,d⟩
    have hw := (mem_closedPrescribed hV hh.1 hh.2.2.2.2.2.2 hqW
      hh.2.2.2.2.1 hh.2.2.2.2.2.1 hdet).mp hz
    exact hF _ hs _ ⟨hw.1,hw.2.1⟩ _ hr
  have ht :
      ‖closedRootSum U V a b g h W r₁ r₂ x y F - middle‖ ≤ M*(b^2*U/V) := by
    change ‖θ • (∑ p ∈ S, ∑ z ∈ C p, G p z) - θ • (∑ p ∈ S, ∑ z ∈ O p, G p z)‖ ≤ _
    rw [← smul_sub, ← Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ]
    have hcardS : (S.card:ℝ) ≤ (U*b)^2 := by
      have hs : (S.card:ℝ) ≤ (⌊U*b⌋₊:ℝ)^2 := by exact_mod_cast closedUpperPairs_card U a b W r₁ r₂
      exact hs.trans (pow_le_pow_left₀ (by positivity)
        (Nat.floor_le (mul_nonneg hU.le hb)) 2)
    calc
      _ ≤ θ*((S.card:ℝ)*M) := by
        apply mul_le_mul_of_nonneg_left _ hθ
        apply norm_sum_le_card_mul
        intro p hp
        rw [← Finset.sum_sdiff_eq_sub (hOS p hp)]
        apply (norm_sum_le_card_mul _ _ M (fun z hz =>
          hnorm p hp z (Finset.mem_sdiff.mp hz).1)).trans
        have H := mem_closedUpperPairs.mp hp
        have hc : ((C p \ O p).card:ℝ) ≤ 1 := by
          exact_mod_cast lower_face_card_le_one hV H.1 H.2.2.2.2.2.2 hqW
            H.2.2.2.2.1 H.2.2.2.2.2.1 hdet
        exact (mul_le_mul_of_nonneg_right hc hM).trans_eq (one_mul _)
      _ ≤ θ*((U*b)^2*M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcardS hM) hθ
      _ = _ := by unfold θ; field_simp [hU.ne',hV.ne']
  have hs :
      ‖middle - normalizedRootSum U V a b g h W r₁ r₂ x y F‖ ≤
        M*((h-g)/((q:ℝ)*U)+a/V) := by
    rw [normalizedRootSum_plain]
    change ‖θ • (∑ p ∈ S, ∑ z ∈ O p, G p z) - θ • (∑ p ∈ T, ∑ z ∈ O p, G p z)‖ ≤ _
    rw [← smul_sub, ← Finset.sum_sdiff_eq_sub hTS,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ]
    let Bound := (V*(h-g)/((q:ℝ)*(U*a))+1)*M
    have hBound : 0 ≤ Bound := by unfold Bound; positivity
    have hsCard : (E.card:ℝ) ≤ U*a := upper_face_card hUa
    have hqR : 0 < (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    calc
      _ ≤ θ*((E.card:ℝ)*Bound) := by
        apply mul_le_mul_of_nonneg_left _ hθ
        apply norm_sum_le_card_mul
        intro p hp
        have he := Finset.mem_sdiff.mp hp
        have hp₁ := (mem_closedUpperPairs.mp he.1).1
        apply (norm_sum_le_card_mul _ _ M (fun z hz =>
          hnorm p he.1 z (hOS p he.1 hz))).trans
        have hh := prescribed_scaled_card_le hV hgh hp₁ (x:=x) (y:=y) (c:=p.2)
        rw [upper_face_eq hUa hp] at hh
        exact mul_le_mul_of_nonneg_right hh hM
      _ ≤ θ*((U*a)*Bound) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsCard hBound) hθ
      _ = _ := by unfold θ Bound; field_simp [hU.ne',hV.ne',ha.ne',hqR.ne']
  have he :
      closedRootSum U V a b g h W r₁ r₂ x y F -
      normalizedRootSum U V a b g h W r₁ r₂ x y F =
      (closedRootSum U V a b g h W r₁ r₂ x y F - middle) +
        (middle - normalizedRootSum U V a b g h W r₁ r₂ x y F) := by abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ht hs)

end SmoothPred.V2.BV
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.BV

variable {q W : ℕ} [NeZero q] [NeZero W]



def compatibleRootSum (U V a b g h : ℝ)
    (R : ZMod q × ZMod q) (Lines : ∀ p : ℕ, Finset (ZMod p × ZMod p))
    (P : Finset ℕ) (x y : ZMod q) (F : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  ∑ t ∈ allowed R Lines P W, closedRootSum U V a b g h W t.1.val t.2.val x y F



def compatibleResidueError (U V a b g h M B : ℝ) (N W q : ℕ) : ℝ :=
  M*(b^2*U/V)+M*((h-g)/((q:ℝ)*U)+a/V) +
    ((B+2*M)*b^2*U/V + (q:ℝ)⁻¹ *
      (U⁻¹*((B+2*M)*(h-g)*(b-a+1)*((1+Real.log N)/(W:ℝ)) +
        2*((B+2*M)*(h-g))*(N:ℝ)*U⁻¹) +
        (1/((N:ℝ)*(W:ℝ)^2))*((b-a)*(M*(h-g)))))

set_option maxHeartbeats 3000000 in




theorem compatibleRootSum_euler_of_sectionalBV
    {U V a b g h M B : ℝ} {N : ℕ}
    (hU : 1 ≤ U) (hV : 0 < V) (ha : 1 ≤ a) (hab : a ≤ b) (hgh : g ≤ h)
    (hN : ⌊U*b⌋₊ ≤ N)
    (R : ZMod q × ZMod q) (Lines : ∀ p : ℕ, Finset (ZMod p × ZMod p))
    (P : Finset ℕ) (x y : ZMod q) (F : ℝ → ℝ → ℝ → ℂ)
    (hW : W = (∏ p ∈ P, p)*q) (hprime : ∀ p ∈ P, p.Prime)
    (hcop : ∀ p ∈ P, p.Coprime q)
    (hline : ∀ p ∈ P, ∃ i j k l : ZMod p, i*l-j*k=1 ∧
      ∀ t : ZMod p × ZMod p, t ∈ Lines p ↔ t ≠ (0,0) ∧ t.1*i+t.2*j=0)
    (hdet : R.1*y-R.2*x=1)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hF : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1, ‖F s t ρ‖ ≤ M)
    (hvt : ∀ s ∈ Icc a b, ∀ ρ ∈ Icc (0:ℝ) 1,
      eVariationOn (fun t => F s t ρ) (Icc g h) ≤ ENNReal.ofReal B)
    (hvρ : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h,
      eVariationOn (fun ρ => F s t ρ) (Icc (0:ℝ) 1) ≤ ENNReal.ofReal B)
    (hvs : ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1,
      eVariationOn (fun s => F s t ρ) (Icc a b) ≤ ENNReal.ofReal B) :
    ‖compatibleRootSum (W:=W) U V a b g h R Lines P x y F -
      (((∏ p ∈ P, (p-1) : ℕ):ℝ)*((q:ℝ)⁻¹*Primitive.eulerDensity W)) •
        (∫ s in a..b, rhoMean (tMean g h F) s)‖ ≤
      (((∏ p ∈ P, (p-1) : ℕ):ℝ)) * compatibleResidueError U V a b g h M B N W q := by
  let T := allowed R Lines P W
  let J := ∫ s in a..b, rhoMean (tMean g h F) s
  let k := (q:ℝ)⁻¹*Primitive.eulerDensity W
  let A (t : ZMod W × ZMod W) := closedRootSum U V a b g h W t.1.val t.2.val x y F
  let E := compatibleResidueError U V a b g h M B N W q
  have hW0 : 0 < W := Nat.pos_of_ne_zero (NeZero.ne W)
  have hqW : q ∣ W := by rw [hW]; exact dvd_mul_left _ _
  have hnz : ∀ p ∈ P, ∀ s ∈ Lines p, s ≠ (0,0) := by
    intro p hp s hs
    obtain ⟨i,j,k,l,hd,he⟩ := hline p hp
    exact ((he s).mp hs).1
  have hEach (t : ZMod W × ZMod W) (ht : t ∈ T) : ‖A t-k • J‖ ≤ E := by
    have hr := ((mem_allowed R Lines t).mp ht).1
    have h1 : (t.1.val:ZMod q)=R.1 := congrArg Prod.fst hr
    have h2 : (t.2.val:ZMod q)=R.2 := congrArg Prod.snd hr
    have hd : (t.1.val:ZMod q)*y-(t.2.val:ZMod q)*x=1 := by rw [h1,h2,hdet]
    have hp := Primitive.allowed_primitive hW hprime hnz hdet t ht
    have h₁ := closedRootSum_sub_normalizedRootSum (r₁:=t.1.val) (r₂:=t.2.val)
      (zero_lt_one.trans_le hU) hV (zero_lt_one.trans_le ha) hab hgh hqW hd F hM hbound
    have h₂ := normalizedRootSum_euler_of_sectionalBV (r₁:=t.1.val) (r₂:=t.2.val)
      hU hV ha hab hgh hN hW0 hp x y F hM hB hF hbound hvt hvρ hvs
    change ‖closedRootSum U V a b g h W t.1.val t.2.val x y F - k • J‖ ≤ _
    rw [show closedRootSum U V a b g h W t.1.val t.2.val x y F - k • J =
      (closedRootSum U V a b g h W t.1.val t.2.val x y F -
        normalizedRootSum U V a b g h W t.1.val t.2.val x y F) +
      (normalizedRootSum U V a b g h W t.1.val t.2.val x y F - k • J) by abel]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have hcard : T.card = ∏ p ∈ P, (p-1) :=
    card_allowed_lines R Lines P hW hprime hcop hline
  have hmain : (∑ _t ∈ T, k • J) = ((T.card:ℝ)*k) • J := by
    rw [Finset.sum_const,nsmul_eq_mul]
    have he : (T.card:ℂ) = ((T.card:ℝ):ℂ) := by simp
    rw [he,← Complex.real_smul,smul_smul]
  change ‖(∑ t ∈ T, A t) - ((((∏ p ∈ P, (p-1) : ℕ):ℝ))*k) • J‖ ≤
    (((∏ p ∈ P, (p-1) : ℕ):ℝ))*E
  rw [← hcard, ← hmain, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hEach).trans_eq (by simp))

end SmoothPred.V2.BV
end

end


section
open Finset
noncomputable section
namespace SmoothPred.V2.Count

variable {R : Type*} [CommRing R]

def CanComplete (p : R × R) : Prop := ∃ z : R × R, p.1*z.2-p.2*z.1=1

def CompleteRows (R : Type*) [CommRing R] := {p : R × R // CanComplete p}

instance [Fintype R] : Fintype (CompleteRows R) := by
  classical
  unfold CompleteRows
  infer_instance



theorem canComplete_natCast {q a b : ℕ} (h : V2.Primitive.PrimitiveMod q a b) :
    CanComplete ((a:ZMod q),(b:ZMod q)) := by
  let g := a.gcd b
  have h1 : g.gcd q=1 := h
  have hab : (a:ℤ)*a.gcdA b+(b:ℤ)*a.gcdB b=(g:ℤ) := by
    rw [← Nat.gcd_eq_gcd_ab]
  have hgq : (g:ℤ)*g.gcdA q+(q:ℤ)*g.gcdB q=(1:ℤ) := by
    rw [← Nat.gcd_eq_gcd_ab,h1,Nat.cast_one]
  have hab' := congrArg (fun k : ℤ => (k:ZMod q)) hab
  have hgq' := congrArg (fun k : ℤ => (k:ZMod q)) hgq
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast] at hab'
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,
    ZMod.natCast_self,zero_mul,add_zero] at hgq'
  let k : ZMod q := g.gcdA q
  let va : ZMod q := a.gcdA b
  let vb : ZMod q := a.gcdB b
  refine ⟨(-vb*k,va*k),?_⟩
  change (a:ZMod q)*(va*k)-(b:ZMod q)*(-vb*k)=1
  calc
    _ = ((a:ZMod q)*va+(b:ZMod q)*vb)*k := by ring
    _ = _ := by
      unfold va vb k
      rw [hab',hgq']


theorem canComplete_iff_primitiveMod {q : ℕ} [NeZero q] (p : ZMod q × ZMod q) :
    CanComplete p ↔ V2.Primitive.PrimitiveMod q p.1.val p.2.val := by
  constructor
  · rintro ⟨⟨x,y⟩,h⟩
    apply V2.Primitive.det_primitive
    simpa only [ZMod.natCast_zmod_val] using h
  · intro h
    simpa only [ZMod.natCast_zmod_val] using canComplete_natCast h



theorem splitRows_canComplete {m n : ℕ} (h : m.Coprime n)
    (p : ZMod (m*n) × ZMod (m*n)) :
    CanComplete p ↔ CanComplete (V2.splitRows h p).1 ∧ CanComplete (V2.splitRows h p).2 := by
  let e := ZMod.chineseRemainder h
  change CanComplete p ↔ CanComplete ((e p.1).1,(e p.2).1) ∧
    CanComplete ((e p.1).2,(e p.2).2)
  constructor
  · rintro ⟨⟨v,d⟩,hd⟩
    have he := congrArg e hd
    simp only [map_sub,map_mul,map_one] at he
    exact ⟨⟨((e v).1,(e d).1),congrArg Prod.fst he⟩,
      ⟨((e v).2,(e d).2),congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨⟨v₁,d₁⟩,h₁⟩,⟨⟨v₂,d₂⟩,h₂⟩⟩
    refine ⟨(e.symm (v₁,v₂),e.symm (d₁,d₂)),?_⟩
    apply e.injective
    simp only [map_sub,map_mul,map_one,RingEquiv.apply_symm_apply]
    exact Prod.ext h₁ h₂

def splitCompleteRows {m n : ℕ} (h : m.Coprime n) :
    CompleteRows (ZMod (m*n)) ≃ CompleteRows (ZMod m) × CompleteRows (ZMod n) where
  toFun p := (⟨(V2.splitRows h p.1).1,((splitRows_canComplete h p.1).mp p.2).1⟩,
    ⟨(V2.splitRows h p.1).2,((splitRows_canComplete h p.1).mp p.2).2⟩)
  invFun p := ⟨(V2.splitRows h).symm (p.1.1,p.2.1), by
    apply (splitRows_canComplete h _).mpr
    simpa only [Equiv.apply_symm_apply] using And.intro p.1.2 p.2.2⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp

theorem completeRows_card_mul {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m*n)]
    (h : m.Coprime n) :
    Fintype.card (CompleteRows (ZMod (m*n))) =
      Fintype.card (CompleteRows (ZMod m))*Fintype.card (CompleteRows (ZMod n)) := by
  rw [Fintype.card_congr (splitCompleteRows h), Fintype.card_prod]


def DetOneRows (R : Type*) [CommRing R] :=
  {g : (R × R) × (R × R) // g.1.1*g.2.2-g.1.2*g.2.1=1}

instance [Fintype R] : Fintype (DetOneRows R) := by
  classical
  unfold DetOneRows
  infer_instance

def detOneRowsSigma :
    DetOneRows R ≃ (p : CompleteRows R) × V2.Completion p.1.1 p.1.2 where
  toFun z := ⟨⟨z.1.1,⟨z.1.2,z.2⟩⟩,⟨z.1.2,z.2⟩⟩
  invFun z := ⟨(z.1.1,z.2.1),z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl



theorem detOneRows_card (q : ℕ) [NeZero q] :
    Fintype.card (DetOneRows (ZMod q)) = Fintype.card (CompleteRows (ZMod q))*q := by
  rw [Fintype.card_congr detOneRowsSigma,Fintype.card_sigma]
  have h (p : CompleteRows (ZMod q)) :
      Fintype.card (V2.Completion p.1.1 p.1.2) = q := by
    obtain ⟨⟨x,y⟩,h⟩ := p.2
    exact V2.completion_count h
  simp_rw [h]
  simp

end SmoothPred.V2.Count
end

end


section
open Finset
noncomputable section
namespace SmoothPred.V2.Count

def badScalar (p k : ℕ) [NeZero (p^(k+1))] : Finset (ZMod (p^(k+1))) :=
  Finset.univ.filter (fun z => p ∣ z.val)

private theorem nat_lt_primePow {p k i : ℕ} (hi : i < p^k) (hp : 0 < p) :
    p*i < p^(k+1) := by
  rw [pow_succ']
  exact Nat.mul_lt_mul_of_pos_left hi hp


theorem card_badScalar {p k : ℕ} [NeZero (p^(k+1))] (hp : 0 < p) :
    (badScalar p k).card = p^k := by
  let f (j : ℕ) := ((p*j:ℕ):ZMod (p^(k+1)))
  have hval {j : ℕ} (hj : j < p^k) : (f j).val = p*j :=
    ZMod.val_natCast_of_lt (nat_lt_primePow hj hp)
  have he : badScalar p k = (Finset.range (p^k)).image f := by
    ext z
    simp only [badScalar,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨j,hj⟩
      have hh : p*j < p*(p^k) := by
        rw [← hj,← pow_succ']
        exact ZMod.val_lt z
      refine ⟨j,(Nat.mul_lt_mul_left hp).mp hh,?_⟩
      change ((p*j:ℕ):ZMod (p^(k+1))) = z
      rw [← hj,ZMod.natCast_zmod_val]
    · rintro ⟨j,hj,rfl⟩
      rw [hval hj]
      exact dvd_mul_right _ _
  have hi : Set.InjOn f (Finset.range (p^k) : Set ℕ) := by
    intro i hi j hj he
    have hh := congrArg ZMod.val he
    rw [hval (Finset.mem_range.mp hi),hval (Finset.mem_range.mp hj)] at hh
    exact mul_left_cancel₀ hp.ne' hh
  rw [he,Finset.card_image_of_injOn hi,Finset.card_range]

theorem canComplete_primePow_iff {p : ℕ} (hp : p.Prime) (k : ℕ)
    [NeZero (p^(k+1))] (r : ZMod (p^(k+1)) × ZMod (p^(k+1))) :
    CanComplete r ↔ ¬ (p ∣ r.1.val ∧ p ∣ r.2.val) := by
  rw [canComplete_iff_primitiveMod]
  unfold V2.Primitive.PrimitiveMod
  rw [Nat.coprime_pow_right_iff (Nat.succ_pos _),Nat.coprime_comm,hp.coprime_iff_not_dvd]
  constructor
  · exact fun h h' => h (Nat.dvd_gcd h'.1 h'.2)
  · exact fun h h' => h ⟨h'.trans (Nat.gcd_dvd_left _ _), h'.trans (Nat.gcd_dvd_right _ _)⟩


theorem completeRows_card_primePow {p : ℕ} (hp : p.Prime) (k : ℕ)
    [NeZero (p^(k+1))] :
    Fintype.card (CompleteRows (ZMod (p^(k+1)))) =
      (p^(k+1))^2-(p^k)^2 := by
  classical
  change Fintype.card {r : ZMod (p^(k+1)) × ZMod (p^(k+1)) // CanComplete r} = _
  rw [Fintype.card_subtype]
  have he : (Finset.univ : Finset (ZMod (p^(k+1)) × ZMod (p^(k+1)))).filter CanComplete =
      Finset.univ \ (badScalar p k ×ˢ badScalar p k) := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
      Finset.mem_product,badScalar]
    exact canComplete_primePow_iff hp k z
  rw [he,Finset.card_sdiff,Finset.inter_univ,Finset.card_univ,Fintype.card_prod,
    Finset.card_product,card_badScalar (hp.pos),ZMod.card,pow_two,pow_two]

end SmoothPred.V2.Count
end

end


section
open Finset
noncomputable section
namespace SmoothPred.V2.Count

theorem completeRows_card_one : Fintype.card (CompleteRows (ZMod 1)) = 1 := by
  letI : Unique (CompleteRows (ZMod 1)) :=
    { default := ⟨(0,0),⟨(0,0),Subsingleton.elim _ _⟩⟩
      uniq := fun p => Subtype.ext (Subsingleton.elim _ _) }
  exact Fintype.card_unique

def completeRowsCount : ArithmeticFunction ℝ where
  toFun q := if h : q = 0 then 0 else by
    letI : NeZero q := ⟨h⟩
    exact (Fintype.card (CompleteRows (ZMod q)) : ℝ)
  map_zero' := by simp

theorem completeRowsCount_apply (q : ℕ) [NeZero q] :
    completeRowsCount q = (Fintype.card (CompleteRows (ZMod q)):ℝ) := by
  simp [completeRowsCount,NeZero.ne q]

theorem completeRowsCount_multiplicative : completeRowsCount.IsMultiplicative := by
  refine ⟨by rw [completeRowsCount_apply,completeRows_card_one,Nat.cast_one],?_⟩
  intro m n h
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  haveI : NeZero m := ⟨hm⟩
  haveI : NeZero n := ⟨hn⟩
  haveI : NeZero (m*n) := ⟨Nat.mul_ne_zero hm hn⟩
  rw [completeRowsCount_apply,completeRowsCount_apply,completeRowsCount_apply,completeRows_card_mul h,Nat.cast_mul]

private theorem prime_power_real {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) :
    completeRowsCount (p^k) = ((p^k:ℕ):ℝ)^2*(1-1/(p:ℝ)^2) := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  subst k
  haveI : NeZero (p^(l+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hle : (p^l)^2 ≤ (p^(l+1))^2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos (Nat.le_succ _)) _
  rw [Nat.succ_eq_add_one,completeRowsCount_apply,completeRows_card_primePow hp l,
    Nat.cast_sub hle]
  push_cast
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [pow_succ]
  field_simp [hp']
  ring


theorem completeRowsCount_euler (q : ℕ) [NeZero q] :
    completeRowsCount q = (q:ℝ)^2*V2.Primitive.localFactor q := by
  classical
  let S := q.primeFactors
  let e (p : S) : ℕ := q.factorization p
  let g (p : S) : ℕ := (p:ℕ)^e p
  have hp (p : S) : (p:ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  have he (p : S) : 0 < e p := (hp p).factorization_pos_of_dvd (NeZero.ne q)
    (Nat.dvd_of_mem_primeFactors p.2)
  have hprod : (∏ p : S, g p) = q := (Nat.prod_primeFactors_coe_pow_factorization (NeZero.ne q)).symm
  calc
    completeRowsCount q = completeRowsCount (∏ p : S, g p) := congrArg completeRowsCount hprod.symm
    _ = ∏ p : S, completeRowsCount (g p) := by
      apply completeRowsCount_multiplicative.map_prod
      intro p₁ hp₁ p₂ hp₂ hne
      exact Nat.pairwise_coprime_pow_primeFactors_factorization hne
    _ = ∏ p : S, (g p:ℝ)^2*(1-1/((p:ℕ):ℝ)^2) := by
      apply Finset.prod_congr rfl
      intro p _
      exact prime_power_real (hp p) (he p)
    _ = (∏ p : S, (g p:ℝ)^2)*(∏ p : S, (1-1/((p:ℕ):ℝ)^2)) :=
      Finset.prod_mul_distrib
    _ = _ := by
      rw [Finset.prod_pow,← Nat.cast_prod,hprod]
      congr 1
      exact Finset.prod_coe_sort S (fun p => 1-1/(p:ℝ)^2)

theorem completeRows_card_euler (q : ℕ) [NeZero q] :
    (Fintype.card (CompleteRows (ZMod q)):ℝ) = (q:ℝ)^2*V2.Primitive.localFactor q := by
  rw [← completeRowsCount_apply,completeRowsCount_euler]


theorem detOneRows_card_euler (q : ℕ) [NeZero q] :
    (Fintype.card (DetOneRows (ZMod q)):ℝ) = (q:ℝ)^3*V2.Primitive.localFactor q := by
  rw [detOneRows_card,Nat.cast_mul,completeRows_card_euler]
  ring

end SmoothPred.V2.Count
end

end


section
open Finset
open scoped Matrix BigOperators

noncomputable section
namespace SmoothPred.V2.Count

def SL2_detOneRows (R : Type*) [CommRing R] :
    Matrix.SpecialLinearGroup (Fin 2) R ≃ DetOneRows R where
  toFun z := ⟨((z.1 0 0,z.1 0 1),(z.1 1 0,z.1 1 1)), by
    simpa only [Matrix.det_fin_two] using z.2⟩
  invFun z := ⟨!![z.1.1.1,z.1.1.2;z.1.2.1,z.1.2.2], by
    rw [Matrix.det_fin_two_of]
    exact z.2⟩
  left_inv z := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv _ := rfl

theorem SL2_card_euler (q : ℕ) [NeZero q] :
    (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod q)):ℝ) =
      (q:ℝ)^3 * V2.Primitive.localFactor q := by
  rw [Nat.card_congr (SL2_detOneRows _),Nat.card_eq_fintype_card,detOneRows_card_euler]

private theorem zetaTwo_pos : 0 < V2.Primitive.zetaTwo := by
  have H := V2.Primitive.euler_identity (W:=1) (by decide)
  have hn : V2.Primitive.zetaTwo ≠ 0 := by
    intro hz
    rw [hz,mul_zero,zero_mul] at H
    exact zero_ne_one H
  have hnn : 0 ≤ V2.Primitive.zetaTwo := tsum_nonneg (by intro n; positivity)
  exact lt_of_le_of_ne hnn hn.symm

private theorem label_factor_identity (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (((∏ p ∈ P, (p-1) : ℕ):ℝ))*(∏ p ∈ P, ((p:ℝ)+1)) =
      (∏ p ∈ P, (p:ℝ))^2*(∏ p ∈ P, (1-1/(p:ℝ)^2)) := by
  rw [Nat.cast_prod,← Finset.prod_mul_distrib,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hpP
  have h₀ : (p:ℝ) ≠ 0 := by exact_mod_cast (hp p hpP).ne_zero
  rw [Nat.cast_sub (hp p hpP).one_lt.le, Nat.cast_one]
  field_simp [h₀]
  ring



theorem compatible_main_coefficient {q W : ℕ} [NeZero q]
    (P : Finset ℕ) (hW : W = (∏ p ∈ P, p)*q)
    (hprime : ∀ p ∈ P, p.Prime) (hcop : ∀ p ∈ P, p.Coprime q) :
    (((∏ p ∈ P, (p-1) : ℕ):ℝ)) * ((q:ℝ)⁻¹*V2.Primitive.eulerDensity W) =
      V2.Primitive.zetaTwo⁻¹ *
        ((Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod q)):ℝ)⁻¹) *
          (∏ p ∈ P, ((p:ℝ)+1)⁻¹) := by
  let G := ∏ p ∈ P, (p:ℝ)
  let A := ((∏ p ∈ P, (p-1) : ℕ):ℝ)
  let B := ∏ p ∈ P, ((p:ℝ)+1)
  let L := ∏ p ∈ P, (1-1/(p:ℝ)^2)
  let C := V2.Primitive.localFactor q
  let Q := (q:ℝ)
  let Z := V2.Primitive.zetaTwo
  have hG : 0 < G := Finset.prod_pos fun p hp => by exact_mod_cast (hprime p hp).pos
  have hP : (∏ p ∈ P, p) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mpr (fun p hp => (hprime p hp).ne_zero))
  have hQ : 0 < Q := by
    change 0 < (q:ℝ)
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hB : 0 < B := Finset.prod_pos fun p hp => by positivity
  have hC : 0 < C := V2.Primitive.localFactor_pos q
  have hZ : 0 < Z := zetaTwo_pos
  have hLF : L = V2.Primitive.localFactor (∏ p ∈ P, p) := by
    unfold L V2.Primitive.localFactor
    rw [Nat.primeFactors_prod hprime]
  have hL : 0 < L := hLF.symm ▸ V2.Primitive.localFactor_pos (∏ p ∈ P, p)
  have hdisj : Disjoint P q.primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact ((hprime p hp).coprime_iff_not_dvd.mp (hcop p hp)) (Nat.dvd_of_mem_primeFactors hq)
  have hsplit : V2.Primitive.localFactor W=L*C := by
    unfold L C V2.Primitive.localFactor
    rw [hW, Nat.primeFactors_mul hP (NeZero.ne q), Nat.primeFactors_prod hprime, Finset.prod_union hdisj]
  have hWreal : (W:ℝ) = G*Q := by rw [hW,Nat.cast_mul,Nat.cast_prod]
  have hAB : A*B=G^2*L := label_factor_identity P hprime
  have hBprob : (∏ p ∈ P, ((p:ℝ)+1)⁻¹) = B⁻¹ := by
    unfold B
    rw [Finset.prod_inv_distrib]
  have hSL2 : (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod q)):ℝ) = Q^3*C :=
    SL2_card_euler q
  have hAB' : A*(L*G^2)⁻¹ = B⁻¹ := by
    field_simp [hB.ne',hL.ne',hG.ne']
    linarith [mul_comm L (G^2)]
  change A*(Q⁻¹*V2.Primitive.eulerDensity W) = Z⁻¹ * _ * _
  rw [V2.Primitive.eulerDensity,hWreal,hsplit,hSL2,hBprob,← hAB']
  change A*(Q⁻¹*(1/(Z*(L*C)*(G*Q)^2))) = Z⁻¹*(Q^3*C)⁻¹*(A*(L*G^2)⁻¹)
  field_simp [hB.ne',hL.ne',hG.ne',hQ.ne',hC.ne',hZ.ne']

end SmoothPred.V2.Count
end

end


section
open Finset Set MeasureTheory
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V2.BV SmoothPred.V2.Count

variable {n R K J P q : ℕ} [NeZero q]



def rootModulus (q : ℕ) (c : (D5.Code n R K (J+1) P)) : ℕ :=
  (∏ p ∈ alphabet c, p)*q

instance rootModulus_neZero (c : (D5.Code n R K (J+1) P)) : NeZero (rootModulus q c) :=
  ⟨Nat.mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp =>
    (alphabet_range c hp).1.ne') (NeZero.ne q)⟩


def arithmeticAtom (U V a b g h : ℝ) (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q)))
    (F : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  compatibleRootSum (W:=rootModulus q c) U V a b g h γ.1.1 (lines c)
    (alphabet c) γ.1.2.1 γ.1.2.2 F

def lineMass (c : (D5.Code n R K (J+1) P)) : ℝ := ∏ p ∈ alphabet c, ((p:ℝ)+1)⁻¹

def modelAtom (a b g h : ℝ) (q : ℕ) [NeZero q] (c : (D5.Code n R K (J+1) P))
    (F : ℝ → ℝ → ℝ → ℂ) : ℂ :=
  (V2.Primitive.zetaTwo⁻¹ * ((Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod q)):ℝ)⁻¹) *
    lineMass c) • (∫ s in a..b, rhoMean (tMean g h F) s)


def codeError (U V a b g h M B : ℝ) (N q : ℕ) (c : (D5.Code n R K (J+1) P)) : ℝ :=
  ((∏ p ∈ alphabet c, (p-1) : ℕ):ℝ) *
    compatibleResidueError U V a b g h M B N (rootModulus q c) q


structure SectionBounds (a b g h M B : ℝ) (F : ℝ → ℝ → ℝ → ℂ) : Prop where
  measurable : Measurable (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
  bounded : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1, ‖F s t ρ‖ ≤ M
  varT : ∀ s ∈ Icc a b, ∀ ρ ∈ Icc (0:ℝ) 1,
    eVariationOn (fun t => F s t ρ) (Icc g h) ≤ ENNReal.ofReal B
  varRho : ∀ s ∈ Icc a b, ∀ t ∈ Icc g h,
    eVariationOn (fun ρ => F s t ρ) (Icc (0:ℝ) 1) ≤ ENNReal.ofReal B
  varS : ∀ t ∈ Icc g h, ∀ ρ ∈ Icc (0:ℝ) 1,
    eVariationOn (fun s => F s t ρ) (Icc a b) ≤ ENNReal.ofReal B

theorem atom_transfer
    {U V a b g h M B : ℝ} {N : ℕ}
    (hU : 1 ≤ U) (hV : 0 < V) (ha : 1 ≤ a) (hab : a ≤ b) (hgh : g ≤ h)
    (hN : ⌊U*b⌋₊ ≤ N) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q)))
    (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hprime : ∀ p ∈ alphabet c, p.Prime) (hcop : ∀ p ∈ alphabet c, p.Coprime q)
    (F : ℝ → ℝ → ℝ → ℂ) (hF : SectionBounds a b g h M B F) :
    ‖arithmeticAtom U V a b g h c γ F - modelAtom a b g h q c F‖ ≤
      codeError U V a b g h M B N q c := by
  unfold arithmeticAtom modelAtom codeError lineMass
  rw [← compatible_main_coefficient (q:=q) (W:=rootModulus q c) (alphabet c) rfl hprime hcop]
  exact compatibleRootSum_euler_of_sectionalBV hU hV ha hab hgh hN γ.1.1
      (lines c) (alphabet c) γ.1.2.1 γ.1.2.2 F rfl hprime hcop
        (lines_spec hprim hprime) γ.2 hM hB hF.measurable hF.bounded hF.varT hF.varRho hF.varS


def compatibleCodes (Bands : Fin K → Set ℕ) (Extra : (D5.Code n R K (J+1) P) → Fin n → Prop) : Finset (D5.Code n R K (J+1) P) := by
  classical
  exact (codes Bands Extra).filter Compatible

theorem mem_compatibleCodes {Bands : Fin K → Set ℕ} {Extra : (D5.Code n R K (J+1) P) → Fin n → Prop} {c : (D5.Code n R K (J+1) P)} :
    c ∈ compatibleCodes Bands Extra ↔ Legal c Bands Extra ∧ Compatible c := by
  classical
  simp [compatibleCodes, mem_codes]



def coefficient (ν : Fin K → ℝ) (d : ℝ) (ξ : ℕ → ℂ)
    (phaseMod discrete : (D5.Code n R K (J+1) P) → (DetOneRows (ZMod q)) → ℂ) (c : (D5.Code n R K (J+1) P)) (γ : (DetOneRows (ZMod q))) : ℂ :=
  pathWeight K (J+1) n ν d (sharedValues c) (labelPhase ξ c) * phaseMod c γ * discrete c γ

set_option maxHeartbeats 3000000 in
theorem finite_code_transfer
    {U V a b g h M B : ℝ} {N : ℕ}
    (hU : 1 ≤ U) (hV : 0 < V) (ha : 1 ≤ a) (hab : a ≤ b) (hgh : g ≤ h)
    (hN : ⌊U*b⌋₊ ≤ N) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hn : 0 < n) (Bands : Fin K → Set ℕ) (Extra : (D5.Code n R K (J+1) P) → Fin n → Prop)
    (hBand : ∀ i p, p ∈ Bands i → p.Prime ∧ p.Coprime q)
    (ν : Fin K → ℝ) (d : ℝ) (ξ : ℕ → ℂ)
    (phaseMod discrete : (D5.Code n R K (J+1) P) → (DetOneRows (ZMod q)) → ℂ)
    (F : (D5.Code n R K (J+1) P) → (DetOneRows (ZMod q)) → ℝ → ℝ → ℝ → ℂ)
    (hF : ∀ c ∈ compatibleCodes Bands Extra, ∀ γ, SectionBounds a b g h M B (F c γ)) :
    ‖(∑ c ∈ compatibleCodes Bands Extra, ∑ γ : (DetOneRows (ZMod q)),
          coefficient ν d ξ phaseMod discrete c γ * arithmeticAtom U V a b g h c γ (F c γ)) -
       (∑ c ∈ compatibleCodes Bands Extra, ∑ γ : (DetOneRows (ZMod q)),
          coefficient ν d ξ phaseMod discrete c γ * modelAtom a b g h q c (F c γ))‖ ≤
      ∑ c ∈ compatibleCodes Bands Extra, ∑ γ : (DetOneRows (ZMod q)),
          ‖coefficient ν d ξ phaseMod discrete c γ‖ * codeError U V a b g h M B N q c := by
  classical
  have hmem {c : (D5.Code n R K (J+1) P)} (hc : c ∈ compatibleCodes Bands Extra) : Legal c Bands Extra :=
    (mem_compatibleCodes.mp hc).1
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
  rw [← mul_sub,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hprime : ∀ p ∈ alphabet c, p.Prime :=
    alphabet_prime hn (fun i p hp => (hBand i p hp).1) (hmem hc).slots
  have hcop : ∀ p ∈ alphabet c, p.Coprime q := by
    intro p hp
    rcases Finset.mem_union.mp hp with h₀|h₁
    · obtain ⟨⟨i,m⟩,_,rfl⟩ := Finset.mem_image.mp h₀
      apply (hBand i _ ?_).2
      rw [← codeOp_src c ⟨0,hn⟩]
      exact (((codeOp c ⟨0,hn⟩).valid_iff_src Bands).mp ((hmem hc).slots ⟨0,hn⟩) i).2.1 m
    · obtain ⟨⟨j,i⟩,_,rfl⟩ := Finset.mem_image.mp h₁
      exact (hBand i _ ((((codeOp c j).valid_iff_src Bands).mp ((hmem hc).slots j) i).2.2.1)).2
  exact atom_transfer hU hV ha hab hgh hN hM hB c γ (hmem hc).primitive hprime hcop (F c γ) (hF c hc γ)

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V2.BV SmoothPred.V2.Count

variable {n R K J P q : ℕ} [NeZero q]



abbrev RootRows := Σ _ : ℕ × ℕ, Point

def start (z : RootRows) : Point := (z.1.1,z.2.1)
def complement (z : RootRows) : Point := (z.1.2,z.2.2)

theorem unitRow_iff_arithmetic (z : RootRows) :
    unitRow (start z) (complement z) ↔
      (z.1.1:ℤ)*z.2.2-(z.1.2:ℤ)*z.2.1=1 := by
  simp only [start,complement,unitRow,mul_comm z.2.1]

def plainRoots (U V a b g h : ℝ) : Finset RootRows :=
  (closedUpperPairs U a b 1 0 0).sigma fun p => closedPrescribed (q:=1) V g h 0 0 p.1 p.2

theorem mem_plainRoots {U V a b g h : ℝ} (hV : 0 < V) (z : RootRows) :
    z ∈ plainRoots U V a b g h ↔
      (0 < z.1.1 ∧ z.1.1 ≤ ⌊U*b⌋₊ ∧ U*a ≤ (z.1.1:ℝ) ∧ z.1.2 < z.1.1 ∧
        z.1.1.Coprime z.1.2) ∧
      (g ≤ (z.2.1:ℝ)/V ∧ (z.2.1:ℝ)/V ≤ h ∧ unitRow (start z) (complement z)) := by
  have hd : ((0:ℕ):ZMod 1)*0-((0:ℕ):ZMod 1)*0=1 := Subsingleton.elim _ _
  rcases z with ⟨⟨u,c⟩,⟨v,d⟩⟩
  rw [plainRoots,Finset.mem_sigma, unitRow_iff_arithmetic]
  constructor
  · intro hh
    have hp := mem_closedUpperPairs.mp hh.1
    have hl := (mem_closedPrescribed hV hp.1 hp.2.2.2.2.2.2 (dvd_refl 1)
      hp.2.2.2.2.1 hp.2.2.2.2.2.1 hd).mp hh.2
    exact ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.2.2⟩,hl.1,hl.2.1,hl.2.2.1⟩
  · rintro ⟨⟨hu,hn,ha,hc,hgcd⟩,hv,hh,huvd⟩
    exact ⟨mem_closedUpperPairs.mpr ⟨hu,hn,ha,hc,Nat.modEq_one,Nat.modEq_one,hgcd⟩,
      (mem_closedPrescribed hV hu hgcd (dvd_refl 1) Nat.modEq_one Nat.modEq_one hd).mpr
        ⟨hv,hh,huvd,Subsingleton.elim _ _,Subsingleton.elim _ _⟩⟩

def physicalRoots (U V a b g h : ℝ) (c : (D5.Code n R K (J+1) P)) : Finset RootRows := by
  classical
  exact (plainRoots U V a b g h).filter fun z => DividesActive c (start z) (complement z)

theorem mem_physicalRoots {U V a b g h : ℝ} {c : (D5.Code n R K (J+1) P)} {z : RootRows} :
    z ∈ physicalRoots U V a b g h c ↔
      z ∈ plainRoots U V a b g h ∧ DividesActive c (start z) (complement z) := by
  classical
  simp [physicalRoots]



theorem physicalRoots_eq_empty_of_conflict
    {U V a b g h : ℝ} (hV : 0 < V) {c : (D5.Code n R K (J+1) P)} (hc : ¬ Compatible c) :
    physicalRoots U V a b g h c = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hp,hd⟩ := mem_physicalRoots.mp hz
  exact hc (compatible_of_dividesActive ((mem_plainRoots hV z).mp hp).2.2.2 hd)

def upperMod (W : ℕ) (z : RootRows) : ZMod W × ZMod W := (z.1.1,z.1.2)

def lowerMod (q : ℕ) (z : RootRows) : ZMod q × ZMod q := (z.2.1,z.2.2)

def castRoot (q : ℕ) (z : RootRows) (hd : unitRow (start z) (complement z)) :
    DetOneRows (ZMod q) :=
  ⟨(upperMod q z,lowerMod q z),by
    have hh := congrArg (fun x : ℤ => (x:ZMod q)) hd
    simpa only [unitRow,start,complement,upperMod,lowerMod,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,Int.cast_one,mul_comm (z.2.1:ZMod q)] using hh⟩

def identityRoot (q : ℕ) : DetOneRows (ZMod q) :=
  ⟨((1,0),(0,1)),by simp⟩


def rootMod (q : ℕ) (z : RootRows) : DetOneRows (ZMod q) := by
  classical
  exact if hd : unitRow (start z) (complement z) then castRoot q z hd else identityRoot q

theorem rootMod_val {z : RootRows} (hd : unitRow (start z) (complement z)) :
    (rootMod q z).val = (upperMod q z,lowerMod q z) := by
  classical
  rw [rootMod, dite_eq_left hd]
  rfl

def rowSlice (U V a b g h : ℝ) (W : ℕ) (γ : (DetOneRows (ZMod q))) (w : ZMod W × ZMod W) :
    Finset RootRows :=
  (closedUpperPairs U a b W w.1.val w.2.val).sigma fun p =>
    closedPrescribed V g h γ.1.2.1 γ.1.2.2 p.1 p.2

private theorem cast_upperMod_val {W : ℕ} [NeZero W] (z : RootRows) :
    ((upperMod W z).1.val:ZMod W) = (z.1.1:ZMod W) ∧
    ((upperMod W z).2.val:ZMod W) = (z.1.2:ZMod W) := by
  exact ⟨ZMod.natCast_zmod_val _,ZMod.natCast_zmod_val _⟩

private theorem upperMod_iff_modEq {W : ℕ} [NeZero W] (z : RootRows) (w : ZMod W × ZMod W) :
    upperMod W z = w ↔ z.1.1 ≡ w.1.val [MOD W] ∧ z.1.2 ≡ w.2.val [MOD W] := by
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩

private theorem rootMod_eq_of_cast {z : RootRows} {γ : (DetOneRows (ZMod q))}
    (hd : unitRow (start z) (complement z)) (h1 : upperMod q z = γ.1.1)
    (h2 : lowerMod q z = γ.1.2) : rootMod q z = γ := by
  apply Subtype.ext
  rw [rootMod_val hd,h1,h2]

theorem mem_rowSlice {U V a b g h : ℝ} (hV : 0 < V)
    {W : ℕ} [NeZero W] (hqW : q ∣ W) (γ : (DetOneRows (ZMod q)))
    (w : ZMod W × ZMod W) (hw : V2.project q w = γ.1.1) (z : RootRows) :
    z ∈ rowSlice U V a b g h W γ w ↔
      z ∈ plainRoots U V a b g h ∧ upperMod W z = w ∧ rootMod q z = γ := by
  have h₁ : (w.1.val:ZMod q) = γ.1.1.1 := congrArg Prod.fst hw
  have h₂ : (w.2.val:ZMod q) = γ.1.1.2 := congrArg Prod.snd hw
  have hdet : (w.1.val:ZMod q)*γ.1.2.2-(w.2.val:ZMod q)*γ.1.2.1=1 := by rw [h₁,h₂]; exact γ.2
  have upper_q {p : ℕ} {r : ZMod W} (hr : p ≡ r.val [MOD W]) : (p:ZMod q)=r.val := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hr
    have he' := congrArg (ZMod.castHom hqW (ZMod q)) he
    simpa only [map_natCast] using he'
  have mp := mem_plainRoots (U:=U) (a:=a) (b:=b) (g:=g) (h:=h) hV z
  rw [rowSlice,Finset.mem_sigma]
  constructor
  · rintro ⟨hu,hz⟩
    have H := mem_closedUpperPairs.mp hu
    have L := (mem_closedPrescribed hV H.1 H.2.2.2.2.2.2 hqW H.2.2.2.2.1 H.2.2.2.2.2.1 hdet).mp hz
    exact ⟨mp.mpr ⟨⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.2.2⟩,L.1,L.2.1,(unitRow_iff_arithmetic z).mpr L.2.2.1⟩,
      (upperMod_iff_modEq z w).mpr ⟨H.2.2.2.2.1,H.2.2.2.2.2.1⟩,
      rootMod_eq_of_cast ((unitRow_iff_arithmetic z).mpr L.2.2.1)
        (Prod.ext ((upper_q H.2.2.2.2.1).trans h₁) ((upper_q H.2.2.2.2.2.1).trans h₂))
        (Prod.ext L.2.2.2.1 L.2.2.2.2)⟩
  · rintro ⟨hp,hu,hz⟩
    obtain ⟨⟨hp₁,hp₂,hp₃,hp₄,hgcd⟩,hv,hh,hD⟩ := mp.mp hp
    obtain ⟨hm₁,hm₂⟩ := (upperMod_iff_modEq z w).mp hu
    have hroot := congrArg Subtype.val hz
    rw [rootMod_val hD] at hroot
    have hL : lowerMod q z = γ.1.2 := congrArg Prod.snd hroot
    exact ⟨mem_closedUpperPairs.mpr ⟨hp₁,hp₂,hp₃,hp₄,hm₁,hm₂,hgcd⟩,
      (mem_closedPrescribed hV hp₁ hgcd hqW hm₁ hm₂ hdet).mpr
        ⟨hv,hh,(unitRow_iff_arithmetic z).mp hD,congrArg Prod.fst hL,congrArg Prod.snd hL⟩⟩

def refinedRoots (U V a b g h : ℝ) (q : ℕ) [NeZero q] (c : (D5.Code n R K (J+1) P)) :
    Finset (Σ _ : DetOneRows (ZMod q), Σ _ : ZMod (rootModulus q c) × ZMod (rootModulus q c), RootRows) :=
  Finset.univ.sigma fun γ =>
    (V2.allowed γ.1.1 (lines c) (alphabet c) (rootModulus q c)).sigma fun w =>
      rowSlice U V a b g h (rootModulus q c) γ w

set_option maxHeartbeats 2500000 in
theorem mem_refinedRoots {U V a b g h : ℝ} (hV : 0 < V)
    {c : (D5.Code n R K (J+1) P)} (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hcomp : Compatible c) (hprime : ∀ p ∈ alphabet c, p.Prime)
    (γ : (DetOneRows (ZMod q))) (w : ZMod (rootModulus q c) × ZMod (rootModulus q c)) (z : RootRows) :
    ⟨γ,⟨w,z⟩⟩ ∈ refinedRoots U V a b g h q c ↔
      z ∈ physicalRoots U V a b g h c ∧ rootMod q z = γ ∧ upperMod (rootModulus q c) z = w := by
  let W := rootModulus q c
  letI : NeZero W := rootModulus_neZero c
  have hqW : q ∣ W := dvd_mul_left _ _
  have conv (m : ℕ) :
      upperMod m z = (((start z).1:ZMod m),((complement z).1:ZMod m)) := by
    simp [upperMod,start,complement]
  simp only [refinedRoots,Finset.mem_sigma,Finset.mem_univ,true_and,mem_physicalRoots]
  constructor
  · rintro ⟨hw,hr⟩
    have hproj := ((V2.mem_allowed γ.1.1 (lines c) w).mp hw).1
    obtain ⟨hp,hW,hq⟩ := (mem_rowSlice hV hqW γ w hproj z).mp hr
    have hD := ((mem_plainRoots hV z).mp hp).2.2.2
    have hw' := hw
    rw [← hW,conv W] at hw'
    exact ⟨⟨hp,((allowed_iff_dividesActive hprim hcomp hprime (W:=W) rfl hD γ.1.1).mp hw').2⟩,hq,hW⟩
  · rintro ⟨⟨hp,hdiv⟩,hq,hw⟩
    have hD := ((mem_plainRoots hV z).mp hp).2.2.2
    have hv := congrArg Subtype.val hq
    rw [rootMod_val hD] at hv
    have htop : upperMod q z = γ.1.1 := congrArg Prod.fst hv
    rw [conv q] at htop
    have hw' := (allowed_iff_dividesActive hprim hcomp hprime (W:=W) rfl hD γ.1.1).mpr ⟨htop,hdiv⟩
    rw [← conv W,hw] at hw'
    have hproj := ((V2.mem_allowed γ.1.1 (lines c) w).mp hw').1
    exact ⟨hw',(mem_rowSlice hV hqW γ w hproj z).mpr ⟨hp,hw,hq⟩⟩

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.V2.BV SmoothPred.V2.Count

variable {n R K J P q : ℕ} [NeZero q]

set_option maxHeartbeats 3000000 in
theorem arithmeticAtom_sum_eq_physicalRoots
    {U V a b g h : ℝ} (hV : 0 < V) {c : (D5.Code n R K (J+1) P)}
    (hprim : ∀ j ≤ n, IsCoprime (vertex c j).1 (vertex c j).2)
    (hcomp : Compatible c) (hprime : ∀ p ∈ alphabet c, p.Prime)
    (f : (DetOneRows (ZMod q)) → ℂ) (F : (DetOneRows (ZMod q)) → ℝ → ℝ → ℝ → ℂ) :
    (∑ γ : (DetOneRows (ZMod q)), f γ * arithmeticAtom U V a b g h c γ (F γ)) =
      (U*V)⁻¹ • ∑ z ∈ physicalRoots U V a b g h c,
        f (rootMod q z) * tSection U (F (rootMod q z)) z.1 ((z.2.1:ℝ)/V) := by
  let W := rootModulus q c
  let physical := physicalRoots U V a b g h c
  let refined := refinedRoots U V a b g h q c
  let G (γ : (DetOneRows (ZMod q))) (z : RootRows) :=
    f γ * tSection U (F γ) z.1 ((z.2.1:ℝ)/V)
  have hreorder : (∑ z ∈ physical, G (rootMod q z) z) =
      ∑ t ∈ refined, G t.1 t.2.2 := by
    refine Finset.sum_bij (fun z _ => ⟨rootMod q z,⟨upperMod W z,z⟩⟩) ?_ ?_ ?_ ?_
    · intro z hz
      exact (mem_refinedRoots hV hprim hcomp hprime _ _ _).mpr ⟨hz,rfl,rfl⟩
    · intro z hz z' hz' he
      exact congrArg (fun t : Σ _ : (DetOneRows (ZMod q)), Σ _ : ZMod W × ZMod W, RootRows => t.2.2) he
    · rintro ⟨γ,⟨w,z⟩⟩ ht
      obtain ⟨hz,hγ,hw⟩ := (mem_refinedRoots hV hprim hcomp hprime γ w z).mp ht
      exact ⟨z,hz,by rw [hγ,hw]⟩
    · intro z hz
      rfl
  change _ = (U*V)⁻¹ • ∑ z ∈ physical, G (rootMod q z) z
  rw [hreorder]
  unfold refined refinedRoots arithmeticAtom compatibleRootSum closedRootSum rowSlice
  simp only [Finset.sum_sigma]
  simp only [Complex.real_smul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro γ hγ
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro z hz
  unfold G
  ring

end SmoothPred.V2.Intrinsic
end

end


section
open Finset Set
open scoped BigOperators Interval ENNReal

noncomputable section
namespace SmoothPred.V2.Intrinsic
open SmoothPred.D5 SmoothPred.D2 SmoothPred.D5.PhysicalWalk

variable {n R K J P : ℕ}



def slotEdge (box shared : ℕ → Prop) (c : (D5.Code n R K (J+1) P)) (j : Fin n) : Prop :=
  let e := codeOp c j
  box e.oldProd ∧ box e.newProd ∧ shared e.sharedProd ∧
    crossV (vertex c j.val) (vertex c (j.val+1)) = (e.srcProd:ℤ)-(e.dstProd:ℤ)

def rootIndex (c : (D5.Code n R K (J+1) P)) (z : RootRows) : PhysicalPath.Index n R K (J+1) P :=
  (c,((z.1.1:ℤ),(z.1.2:ℤ)),z.2)

def rootPath (c : (D5.Code n R K (J+1) P)) (z : RootRows) : (D5.PhysicalPath n K (J+1)) :=
  PhysicalPath.fromIndex (rootIndex c z)

def present (states : Finset (D5.PhysicalState K J)) (c : (D5.Code n R K (J+1) P)) (z : RootRows) : Prop :=
  ∀ j ≤ n, stateAt (rootPath c z) j ∈ states

lemma rootIndex_canonical {U V a b g h : ℝ} (hV : 0 < V) {z : RootRows}
    (hz : z ∈ plainRoots U V a b g h) :
    canonical (start z) (complement z) := by
  have H := (mem_plainRoots hV z).mp hz
  refine ⟨H.2.2.2,Int.natCast_nonneg _,?_⟩
  change (z.1.2:ℤ) < (z.1.1:ℤ)
  exact_mod_cast H.1.2.2.2.1

lemma rootPath_pos (c : (D5.Code n R K (J+1) P)) (z : RootRows) {j : ℕ} (hj : j ≤ n) :
    (rootPath c z).pos j = place (start z) (complement z) (vertex c j) :=
  PhysicalPath.pos_fromIndex _ hj

lemma rootPath_labels (c : (D5.Code n R K (J+1) P)) (z : RootRows) (j : ℕ) :
    (rootPath c z).labels j = listAt c j :=
  PhysicalPath.labels_fromIndex _ _

lemma rootPath_changes (c : (D5.Code n R K (J+1) P)) (z : RootRows) (j : Fin n) (i : Fin K) :
    ((rootPath c z).data.changes j i).1 = (c.2.2 j i).1 ∧
      ((rootPath c z).data.changes j i).2 = (c.2.2 j i).2.val+1 := by
  exact ⟨rfl,rfl⟩

lemma admissible_at_rootPath (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    (c : (D5.Code n R K (J+1) P)) (z : RootRows) (hdet : unitRow (start z) (complement z)) (j : Fin n) :
    (rootPath c z).data.changes j ∈
      admissibleChoices P Bands box shared
        (stateAt (rootPath c z) j.val) (stateAt (rootPath c z) (j.val+1)) ↔
      (codeOp c j).Valid Bands ∧ slotEdge box shared c j := by
  rw [mem_admissibleChoices]
  have hl : ∀ i, 0 < ((rootPath c z).data.changes j i).2 ∧
      ((rootPath c z).data.changes j i).2 ≤ P := by
    intro i
    rw [(rootPath_changes c z j i).2]
    exact ⟨Nat.succ_pos _,(c.2.2 j i).2.isLt⟩
  rw [and_iff_right hl]
  unfold Allowed stateAt
  simp only [rootPath_labels,rootPath_pos _ _ j.isLt.le,rootPath_pos _ _ j.isLt]
  change (codeOp c j).Valid Bands ∧ (codeOp c j).dst = listAt c (j.val+1) ∧
    box (codeOp c j).oldProd ∧ box (codeOp c j).newProd ∧ shared (codeOp c j).sharedProd ∧
    crossV (place (start z) (complement z) (vertex c j.val))
      (place (start z) (complement z) (vertex c (j.val+1))) =
        ((codeOp c j).srcProd:ℤ)-((codeOp c j).dstProd:ℤ) ↔ _
  rw [codeOp_dst,place_cross hdet]
  simp only [slotEdge,true_and]



def liveRoots (states : Finset (D5.PhysicalState K J)) (U V : ℝ) (c : (D5.Code n R K (J+1) P)) : Finset RootRows := by
  classical
  exact (physicalRoots U V 1 16 1 2 c).filter (present states c)

theorem mem_liveRoots {states : Finset (D5.PhysicalState K J)} {U V : ℝ} {c : (D5.Code n R K (J+1) P)} {z : RootRows} :
    z ∈ liveRoots states U V c ↔
      z ∈ plainRoots U V 1 16 1 2 ∧ DividesActive c (start z) (complement z) ∧ present states c z := by
  classical
  simp only [liveRoots,Finset.mem_filter,mem_physicalRoots,and_assoc]



theorem rootPath_mem_iff (states : Finset (D5.PhysicalState K J))
    (Bands : Fin K → Set ℕ) (box shared : ℕ → Prop)
    {U V : ℝ} (hV : 0 < V)
    (hS : ∀ s ∈ states, StateBounds U P s)
    (hdiv : ∀ s ∈ states, ∀ i m, (s.2 i m:ℤ) ∣ s.1.1)
    (c : (D5.Code n R K (J+1) P)) (z : RootRows) (hz : z ∈ plainRoots U V 1 16 1 2) :
    rootPath c z ∈ paths states (admissibleChoices P Bands box shared) n ↔
      Legal c Bands (slotEdge box shared) ∧ DividesActive c (start z) (complement z) ∧ present states c z := by
  rw [mem_paths_iff (admissibleChoices_respectsLists _ _ _ _)]
  have hc := rootIndex_canonical hV hz
  have hcl : (rootPath c z).Closed ↔ vertex c n = (1,0) :=
    PhysicalPath.closed_fromIndex _ hc
  rw [hcl]
  constructor
  · rintro ⟨hclose,hmem,hedge⟩
    have hop j := (admissible_at_rootPath Bands box shared c z hc.1 j).mp (hedge j)
    refine ⟨⟨hclose,?_,fun j => (hop j).1,fun j => (hop j).2⟩,?_,hmem⟩
    · intro j hj
      have he := (hS _ (hmem j hj)).primitive
      change IsCoprime ((rootPath c z).pos j).1 ((rootPath c z).pos j).2 at he
      rw [rootPath_pos c z hj] at he
      exact (place_primitive hc.1 _).mp he
    · intro j hj p hp
      obtain ⟨⟨i,m⟩,_,rfl⟩ := Finset.mem_image.mp hp
      have he := hdiv _ (hmem j hj) i m
      change ( ((rootPath c z).labels j i m : ℕ):ℤ) ∣ ((rootPath c z).pos j).1 at he
      rw [rootPath_labels,rootPath_pos c z hj] at he
      exact he
  · rintro ⟨hlegal,_,hmem⟩
    exact ⟨hlegal.closed,hmem,fun j =>
      (admissible_at_rootPath Bands box shared c z hc.1 j).mpr ⟨hlegal.slots j,hlegal.edge j⟩⟩

end SmoothPred.V2.Intrinsic
end

end
