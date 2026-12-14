import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.FourthMoment

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

noncomputable section

def cubeWronskian {p : ℕ} (f g : (ZMod (p ^ 3))[X]) : (ZMod p)[X] :=
  (criticalWronskian f g).map (lastLayerReduction p 2)

private theorem cube_isUnit_iff {p : ℕ} [Fact p.Prime] (z : ZMod (p ^ 3)) :
    IsUnit z ↔ lastLayerReduction p 2 z ≠ 0 := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.isUnit_iff_coprime]
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    exact hp.coprime_iff_not_dvd.mp (h.coprime_dvd_right (dvd_pow_self p (by omega))).symm
  · intro h
    exact ((hp.coprime_iff_not_dvd.mpr h).symm).pow_right 3

private theorem cube_eval_map {p : ℕ} (F : (ZMod (p ^ 3))[X]) (x : ZMod (p ^ 3)) :
    (F.map (lastLayerReduction p 2)).eval (lastLayerReduction p 2 x) =
      lastLayerReduction p 2 (F.eval x) := by
  exact Polynomial.eval_map_apply _ _

private theorem logarithmicSlope_mul_eval {q : ℕ} (f g : (ZMod q)[X]) {x : ZMod q}
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    logarithmicSlope f g x * (f.eval x * g.eval x) = (criticalWronskian f g).eval x := by
  simp only [logarithmicSlope, criticalWronskian, eval_sub, eval_mul]
  have hf' := ZMod.inv_mul_of_unit _ hf
  have hg' := ZMod.inv_mul_of_unit _ hg
  linear_combination f.derivative.eval x * g.eval x * hf' - g.derivative.eval x * f.eval x * hg'

private def cubeSupport {p : ℕ} (f g : (ZMod (p ^ 3))[X]) (u : ZMod p) : Prop :=
  (f.map (lastLayerReduction p 2)).eval u ≠ 0 ∧
    (g.map (lastLayerReduction p 2)).eval u ≠ 0 ∧ (cubeWronskian f g).eval u = 0

private theorem cube_support_iff {p : ℕ} [Fact p.Prime]
    (f g : (ZMod (p ^ 3))[X]) (x : ZMod (p ^ 3)) :
    cubeSupport f g (lastLayerReduction p 2 x) ↔
      IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ∣ (logarithmicSlope f g x).val := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  unfold cubeSupport cubeWronskian
  rw [cube_eval_map, cube_eval_map, cube_eval_map, ← cube_isUnit_iff, ← cube_isUnit_iff]
  refine and_congr_right fun hf => and_congr_right fun hg => ?_
  rw [← logarithmicSlope_mul_eval f g hf hg, map_mul, mul_eq_zero]
  have hunit : lastLayerReduction p 2 (f.eval x * g.eval x) ≠ 0 :=
    (cube_isUnit_iff _).mp (hf.mul hg)
  rw [or_iff_left hunit]
  exact zmod_castHom_eq_zero_iff_dvd_val _ _

private theorem cube_sum_stationary {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ (p ^ 3))
    (hχ : χ.IsPrimitive) (f g : (ZMod (p ^ 3))[X]) :
    let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    (∑ x : ZMod (p ^ 3), rationalValue χ f g x) = (p : ℂ) * ∑ u : Fin p,
      if cubeSupport f g (u.val : ZMod p) then
        ∑ v : Fin p, rationalValue χ f g ((u.val : ZMod (p ^ 3)) + p * (v.val : ZMod (p ^ 3)))
      else 0 := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  let W (n : ℕ) := if IsUnit (f.eval (n : ZMod (p ^ 3))) ∧
      IsUnit (g.eval (n : ZMod (p ^ 3))) ∧ p ∣ (logarithmicSlope f g (n : ZMod (p ^ 3))).val
    then rationalValue χ f g n else 0
  have h := sum_rationalValue_prime_power_digits (a := 2) (b := 1) hp (by decide) (by decide) χ hχ f g
  have hw : (∑ x : ZMod (p ^ 3), rationalValue χ f g x) = (p : ℂ) * ∑ n : Fin (p ^ 2), W n.val := by
    simpa only [pow_one] using h
  rw [hw, sum_fin_digits_of_eq (pow_two p) W]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have hpoint (v : Fin p) : W (u.val + p * v.val) =
      if cubeSupport f g (u.val : ZMod p) then
        rationalValue χ f g ((u.val : ZMod (p ^ 3)) + p * (v.val : ZMod (p ^ 3))) else 0 := by
    have hred : lastLayerReduction p 2 ((u.val + p * v.val : ℕ) : ZMod (p ^ 3)) =
        (u.val : ZMod p) := by
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    unfold W
    have hiff := cube_support_iff f g ((u.val + p * v.val : ℕ) : ZMod (p ^ 3))
    rw [hred] at hiff
    by_cases hu : cubeSupport f g (u.val : ZMod p)
    · rw [ite_eq_left (hiff.mp hu), ite_eq_left hu, Nat.cast_add, Nat.cast_mul]
    · rw [ite_eq_right (mt hiff.mpr hu), ite_eq_right hu]
  simp_rw [hpoint]
  split <;> simp_all

private theorem norm_rational_prime_cube_le_of_block_bound {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ (p ^ 3)) (hχ : χ.IsPrimitive) (f g : (ZMod (p ^ 3))[X])
    (hP : cubeWronskian f g ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (hblock : ∀ u : Fin p, cubeSupport f g (u.val : ZMod p) →
      ‖∑ v : Fin p, rationalValue χ f g ((u.val : ZMod (p ^ 3)) + p * (v.val : ZMod (p ^ 3)))‖ ≤ C) :
    let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ 3), rationalValue χ f g x‖ ≤ (cubeWronskian f g).natDegree * (p : ℝ) * C := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  let P := cubeWronskian f g
  let s := P.roots.toFinset
  have hroot (u : ZMod p) (hu : cubeSupport f g u) : u ∈ s := by
    simpa [s, Polynomial.mem_roots hP, Polynomial.IsRoot, P] using hu.2.2
  rw [cube_sum_stationary χ hχ f g, norm_mul, Complex.norm_natCast,
    mul_right_comm _ (p : ℝ) C, mul_comm (_ * C) (p : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ u : Fin p, if (u.val : ZMod p) ∈ s then C else 0 := by
      apply Finset.sum_le_sum
      intro u _
      by_cases hu : cubeSupport f g (u.val : ZMod p)
      · simpa only [ite_eq_left hu, ite_eq_left (hroot _ hu)] using hblock u hu
      · rw [ite_eq_right hu, norm_zero]
        split <;> simp_all
    _ = (s.card : ℝ) * C := by
      rw [cube_fin_sum p (fun u : ZMod p => if u ∈ s then C else 0),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast (Multiset.toFinset_card_le P.roots).trans (P.card_roots')

theorem norm_rational_prime_cube_le {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ (p ^ 3)) (hχ : χ.IsPrimitive) (f g : (ZMod (p ^ 3))[X])
    (hP : cubeWronskian f g ≠ 0) :
    let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ 3), rationalValue χ f g x‖ ≤ (cubeWronskian f g).natDegree * (p : ℝ) ^ 2 := by
  have h := norm_rational_prime_cube_le_of_block_bound χ hχ f g hP (Nat.cast_nonneg p) (by
    intro u _
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin p, (1 : ℝ) := Finset.sum_le_sum fun _ _ => norm_rationalValue_le_one χ f g _
      _ = (p : ℝ) := by simp [nsmul_eq_mul])
  simpa only [pow_two, mul_assoc] using h

private theorem eval_add_of_cube_eq_zero {R : Type*} [CommRing R] (F : R[X])
    {x y : R} (hy : y ^ 3 = 0) :
    F.eval (x + y) = F.eval x + F.derivative.eval x * y + (hasseDeriv 2 F).eval x * y ^ 2 := by
  rw [add_comm x y, ← Polynomial.taylor_eval, (taylor x F).eval_eq_sum_range'
    (n := (taylor x F).natDegree + 3) (by omega) y,
    Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
  have htail (j : ℕ) : y ^ (j + 1 + 1 + 1) = 0 := by
    rw [show j + 1 + 1 + 1 = j + 3 by omega, pow_add, hy, mul_zero]
  simp [htail, taylor_coeff]
  ring

def cubeQuadraticCoeff {q : ℕ} (f g : (ZMod q)[X]) (x : ZMod q) : ZMod q :=
  (hasseDeriv 2 f).eval x * (f.eval x)⁻¹ - (hasseDeriv 2 g).eval x * (g.eval x)⁻¹ -
    (g.derivative.eval x * (g.eval x)⁻¹) * logarithmicSlope f g x

theorem rationalValue_general_cubic_shift {q : ℕ} (χ : DirichletCharacter ℂ q)
    (f g : (ZMod q)[X]) {x y : ZMod q} (hy : y ^ 3 = 0)
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    rationalValue χ f g (x + y) =
      χ (1 + y * logarithmicSlope f g x + y ^ 2 * cubeQuadraticCoeff f g x) *
        rationalValue χ f g x := by
  let u := f.derivative.eval x * (f.eval x)⁻¹
  let v := (hasseDeriv 2 f).eval x * (f.eval x)⁻¹
  let s := g.derivative.eval x * (g.eval x)⁻¹
  let t := (hasseDeriv 2 g).eval x * (g.eval x)⁻¹
  have he (F : (ZMod q)[X]) (hF : IsUnit (F.eval x)) :
      F.eval (x + y) = F.eval x *
        (1 + y * (F.derivative.eval x * (F.eval x)⁻¹) + y ^ 2 * ((hasseDeriv 2 F).eval x * (F.eval x)⁻¹)) := by
    rw [eval_add_of_cube_eq_zero F hy]
    have h := ZMod.mul_inv_of_unit _ hF
    linear_combination -(y * F.derivative.eval x + y ^ 2 * (hasseDeriv 2 F).eval x) * h
  have hY : (1 + y * s + y ^ 2 * t) * (1 - y * s + y ^ 2 * (s ^ 2 - t)) = 1 := by
    linear_combination (s ^ 3 - 2 * s * t + y * (t * s ^ 2 - t ^ 2)) * hy
  have hInv : (χ⁻¹) (1 + y * s + y ^ 2 * t) = χ (1 - y * s + y ^ 2 * (s ^ 2 - t)) := by
    rw [MulChar.inv_apply_eq_inv']
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, hY, map_one]
  have hMain : (1 + y * u + y ^ 2 * v) * (1 - y * s + y ^ 2 * (s ^ 2 - t)) =
      1 + y * (u - s) + y ^ 2 * (v - t - s * (u - s)) := by
    linear_combination (u * (s ^ 2 - t) - v * s + y * v * (s ^ 2 - t)) * hy
  change rationalValue χ f g (x + y) =
    χ (1 + y * (u - s) + y ^ 2 * (v - t - s * (u - s))) * rationalValue χ f g x
  unfold rationalValue
  rw [he f hf, he g hg]
  change χ (f.eval x * (1 + y * u + y ^ 2 * v)) * (χ⁻¹) (g.eval x * (1 + y * s + y ^ 2 * t)) = _
  rw [map_mul, map_mul, hInv, ← hMain, map_mul]
  ring

private theorem cubeSecond_derivative {R : Type*} [CommRing R] (F : R[X]) (x : R) :
    2 * (hasseDeriv 2 F).eval x = F.derivative.derivative.eval x := by
  have he := congrFun (factorial_smul_hasseDeriv (R := R) (k := 2)) F
  have h := congrArg (eval x) he
  simpa [Function.iterate_succ_apply, Nat.factorial, two_nsmul, two_mul] using h

theorem cubeQuadraticCoeff_mul_eval {q : ℕ} (f g : (ZMod q)[X]) {x : ZMod q}
    (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    2 * cubeQuadraticCoeff f g x * (f.eval x * g.eval x) =
      (criticalWronskian f g).derivative.eval x -
        2 * (g.derivative.eval x * f.eval x) * logarithmicSlope f g x := by
  simp only [criticalWronskian, derivative_sub, derivative_mul, eval_sub, eval_add, eval_mul,
    cubeQuadraticCoeff]
  have hf' := ZMod.inv_mul_of_unit _ hf
  have hg' := ZMod.inv_mul_of_unit _ hg
  have h2f := cubeSecond_derivative f x
  have h2g := cubeSecond_derivative g x
  linear_combination (2 * (hasseDeriv 2 f).eval x * g.eval x) * hf' -
    (2 * ((hasseDeriv 2 g).eval x + g.derivative.eval x * logarithmicSlope f g x) * f.eval x) * hg' +
    g.eval x * h2f - f.eval x * h2g

set_option maxHeartbeats 800000 in
theorem sum_rationalValue_odd_prime_power_block_general {p k : ℕ} (hp : p.Prime) (hk : 0<k)
    (χ : DirichletCharacter ℂ (p^(k+k+1))) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let R := ZMod (p^(k+k+1)); let t : R := ((p^k:ℕ):R)
    let E := lastLayerReduction p (k+k)
    let ψ := lastLayerChar hp (by omega : 0<k+k) χ
    ∀ (f g : R[X]) (x A : R),
      IsUnit (f.eval x) → IsUnit (g.eval x) →
      logarithmicSlope f g x=t*A →
      (∑ v : Fin p, rationalValue χ f g (x+t*((v:ℕ):R))) =
        rationalValue χ f g x *
          ∑ v : ZMod p, ψ (E A*v + E (cubeQuadraticCoeff f g x)*v^2) := by
  classical
  let _ : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  intro f g x A hF hG hA
  let R := ZMod (p^(k+k+1))
  let t : R := ((p^k:ℕ):R)
  let E := lastLayerReduction p (k+k)
  let ψ := lastLayerChar hp (by omega : 0<k+k) χ
  let B := cubeQuadraticCoeff f g x
  change (∑ v : Fin p,rationalValue χ f g (x+t*((v:ℕ):R))) =
    rationalValue χ f g x * ∑ v : ZMod p, ψ (E A*v+E B*v^2)
  rw [←cube_fin_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  let w : R := ((v:ℕ):R)
  have ht : t^3=0 := by
    dsimp only [t,R]
    rw [←Nat.cast_pow,←pow_mul,ZMod.natCast_eq_zero_iff]
    exact Nat.pow_dvd_pow p (by omega)
  have hw : (t*w)^3=0 := by rw [mul_pow,ht,zero_mul]
  rw [rationalValue_general_cubic_shift χ f g hw hF hG,hA]
  have hq : t^2=((p^(k+k):ℕ):R) := by
    calc
      _ = (((p^k*p^k:ℕ):R)) := by simp only [t,pow_two,Nat.cast_mul]
      _ = _ := congrArg (fun n : ℕ => (n:R)) (pow_add p k k).symm
  have hD : (t*w)*(t*A)+(t*w)^2*B=t^2*(A*w+B*w^2) := by ring
  change χ (1+(t*w)*(t*A)+(t*w)^2*B)*rationalValue χ f g x =
    rationalValue χ f g x*ψ (E A*((v:ℕ):ZMod p)+E B*((v:ℕ):ZMod p)^2)
  rw [show 1+(t*w)*(t*A)+(t*w)^2*B=1+((t*w)*(t*A)+(t*w)^2*B) by ring,
    hD,hq]
  have he : E (A*w+B*w^2)=E A*((v:ℕ):ZMod p)+E B*((v:ℕ):ZMod p)^2 := by
    simp [w]
  rw [←he,lastLayerChar_apply_reduction hp _ χ,mul_comm]


theorem norm_rationalValue_odd_prime_power_block_le {p k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 0 < k) (χ : DirichletCharacter ℂ (p ^ (k + k + 1)))
    (hχ : χ.IsPrimitive) (f g : (ZMod (p ^ (k + k + 1)))[X])
    (x : ZMod (p ^ (k + k + 1))) (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    let _ : NeZero (p ^ (k + k + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let E := lastLayerReduction p (k + k)
    p ^ k ∣ (logarithmicSlope f g x).val →
      ‖∑ v : Fin p, rationalValue χ f g (x + ((p ^ k : ℕ) : ZMod (p ^ (k + k + 1))) *
        (v.val : ZMod (p ^ (k + k + 1))))‖ ≤
        if E ((criticalWronskian f g).derivative.eval x) = 0 then
          (if p ^ (k + 1) ∣ (logarithmicSlope f g x).val then (p : ℝ) else 0)
        else Real.sqrt p := by
  classical
  let hp : p.Prime := Fact.out
  let _ : NeZero (p ^ (k + k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod (p ^ (k + k + 1))
  let E := lastLayerReduction p (k + k)
  let ψ := lastLayerChar hp (by omega : 0 < k + k) χ
  let B := cubeQuadraticCoeff f g x
  dsimp only
  intro hs
  obtain ⟨A, hA⟩ := odd_phase_lift_exists hp _ hs
  have hψ : ψ.IsPrimitive := lastLayerChar_isPrimitive hp _ χ hχ
  have hEslope : E (logarithmicSlope f g x) = 0 := by
    rw [hA, map_mul, map_natCast, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (Nat.ne_of_gt hk), zero_mul]
  have hEwr :
      E ((criticalWronskian f g).derivative.eval x) = 2 * E B * (E (f.eval x) * E (g.eval x)) := by
    have he := congrArg E (cubeQuadraticCoeff_mul_eval f g hf hg)
    change E (2 * B * (f.eval x * g.eval x)) = E _ at he
    simpa only [map_mul, map_sub, map_ofNat, hEslope, mul_zero, sub_zero] using he.symm
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
    exact fun h => h.elim hp.ne_one hp2
  have hEfg : E (f.eval x) * E (g.eval x) ≠ 0 :=
    mul_ne_zero (isUnit_iff_ne_zero.mp (hf.map E)) (isUnit_iff_ne_zero.mp (hg.map E))
  have hWr : E ((criticalWronskian f g).derivative.eval x) = 0 ↔ E B = 0 := by
    rw [hEwr, mul_eq_zero, mul_eq_zero]
    simp [h2, hEfg]
  have hS := sum_rationalValue_odd_prime_power_block_general hp hk χ f g x A hf hg hA
  change _ = rationalValue χ f g x * ∑ v : ZMod p, ψ (E A * v + E B * v ^ 2) at hS
  change _ ≤ if E ((criticalWronskian f g).derivative.eval x) = 0 then _ else _
  rw [hS, norm_mul]
  simp only [hWr]
  refine (mul_le_mul_of_nonneg_right (norm_rationalValue_le_one _ _ _ _) (norm_nonneg _)).trans ?_
  rw [one_mul]
  refine (norm_odd_block_gauss_le p hp2 ψ hψ (E A) (E B)).trans ?_
  split
  · split
    · rename_i hEA
      have hdiv : p ^ (k + 1) ∣ (logarithmicSlope f g x).val := by
        rw [← zmod_castHom_eq_zero_iff_dvd_val (Nat.pow_dvd_pow p (by omega : k + 1 ≤ k + k + 1)), hA]
        exact castHom_odd_phase_eq_zero_of_small_reduction hp A hEA
      rw [ite_eq_left hdiv]
    · split <;> positivity
  · exact le_rfl


theorem wronskian_dvd_iff_slope_dvd {q d : ℕ} [NeZero q] (hd : d ∣ q)
    (f g : (ZMod q)[X]) (x : ZMod q) (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x)) :
    d ∣ ((criticalWronskian f g).eval x).val ↔ d ∣ (logarithmicSlope f g x).val := by
  let E := ZMod.castHom hd (ZMod d)
  rw [← zmod_castHom_eq_zero_iff_dvd_val hd, ← zmod_castHom_eq_zero_iff_dvd_val hd,
    ← slope_mul_eval_eq_critical f g hf hg, map_mul, map_mul]
  change E (logarithmicSlope f g x) * E (f.eval x) * E (g.eval x) = 0 ↔ E (logarithmicSlope f g x) = 0
  rw [mul_assoc]
  exact ⟨fun h => ((hf.map E).mul (hg.map E)).mul_left_inj.mp (by simpa only [zero_mul] using h),
    fun h => by rw [h, zero_mul]⟩

private theorem isUnit_eval_add_iff_of_cube_eq_zero {R : Type*} [CommRing R]
    (F : R[X]) (x y : R) (hy : y ^ 3 = 0) : IsUnit (F.eval (x + y)) ↔ IsUnit (F.eval x) := by
  constructor
  · intro h
    have h' : IsUnit (aeval (x + y) F) := by simpa only [aeval_def, Algebra.algebraMap_self,
      eval₂_id] using h
    have hn : IsNilpotent (x - (x + y)) := by
      rw [show x - (x + y) = -y by ring]
      exact (show IsNilpotent y from ⟨3, hy⟩).neg
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub h' hn
  · intro h
    have h' : IsUnit (aeval x F) := by simpa only [aeval_def, Algebra.algebraMap_self,
      eval₂_id] using h
    have hn : IsNilpotent (x + y - x) := by
      rw [add_sub_cancel_left]
      exact ⟨3, hy⟩
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      isUnit_aeval_of_isUnit_aeval_of_isNilpotent_sub h' hn

private theorem odd_prime_power_increment_cube {p k : ℕ} (hk : 0 < k) (v : ℕ) :
    ((((p ^ k : ℕ) : ZMod (p ^ (k + k + 1)))) * (v : ZMod (p ^ (k + k + 1)))) ^ 3 = 0 := by
  rw [← Nat.cast_mul, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff, mul_pow, ← pow_mul]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _

private theorem wronskian_dvd_odd_prime_power_shift {p k : ℕ} [Fact p.Prime]
    [NeZero (p ^ (k + k + 1))] (W : (ZMod (p ^ (k + k + 1)))[X])
    (x : ZMod (p ^ (k + k + 1))) (v : ℕ) :
    p ^ k ∣ (W.eval (x + ((p ^ k : ℕ) : ZMod (p ^ (k + k + 1))) *
      (v : ZMod (p ^ (k + k + 1))))).val ↔ p ^ k ∣ (W.eval x).val := by
  let hd : p ^ k ∣ p ^ (k + k + 1) := Nat.pow_dvd_pow p (by omega)
  let E := ZMod.castHom hd (ZMod (p ^ k))
  have he : E (x + ((p ^ k : ℕ) : ZMod (p ^ (k + k + 1))) *
      (v : ZMod (p ^ (k + k + 1)))) = E x := by
    rw [map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
  rw [← zmod_castHom_eq_zero_iff_dvd_val hd, ← zmod_castHom_eq_zero_iff_dvd_val hd]
  change E _ = 0 ↔ E _ = 0
  rw [← Polynomial.eval_map_apply, he, Polynomial.eval_map_apply]

theorem norm_rationalValue_odd_prime_power_le_stationary {p k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hk : 0 < k) (χ : DirichletCharacter ℂ (p ^ (k + k + 1)))
    (hχ : χ.IsPrimitive) (f g : (ZMod (p ^ (k + k + 1)))[X]) :
    let q := p ^ (k + k + 1)
    let _ : NeZero q := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let E := lastLayerReduction p (k + k)
    ‖∑ x : ZMod q, rationalValue χ f g x‖ ≤ (p : ℝ) ^ k * ∑ u : Fin (p ^ k),
      let x : ZMod q := u.val
      if IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ k ∣ ((criticalWronskian f g).eval x).val then
        (if E ((criticalWronskian f g).derivative.eval x) = 0 then
          (if p ^ (k + 1) ∣ ((criticalWronskian f g).eval x).val then (p : ℝ) else 0)
        else Real.sqrt p)
      else 0 := by
  classical
  let hp : p.Prime := Fact.out
  let q := p ^ (k + k + 1)
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod q
  let E := lastLayerReduction p (k + k)
  let P (x : R) := IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ k ∣ ((criticalWronskian f g).eval x).val
  let W (u : ℕ) := if P (u : R) then rationalValue χ f g (u : R) else 0
  have hd : p ^ k ∣ q := Nat.pow_dvd_pow p (by omega)
  have hdigits := @sum_rationalValue_prime_power_digits p (k + 1) k
  rw [show k + 1 + k = k + k + 1 by omega] at hdigits
  have hCorr : (∑ x : R, rationalValue χ f g x) = ((p ^ k : ℕ) : ℂ) * ∑ u : Fin (p ^ (k + 1)), W u.val := by
    rw [hdigits hp hk (by omega : k ≤ k + 1) χ hχ f g]
    congr 1
    apply sum_congr rfl
    intro u _
    let x : R := u.val
    change (if IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ k ∣ (logarithmicSlope f g x).val
      then rationalValue χ f g x else 0) = W u.val
    by_cases hf : IsUnit (f.eval x) <;> by_cases hg : IsUnit (g.eval x)
    · simp [W, P, x, hf, hg, wronskian_dvd_iff_slope_dvd hd f g x hf hg]
    all_goals simp [W, P, x, hf, hg]
  rw [sum_fin_digits_of_eq (show p ^ (k + 1) = p * p ^ k by rw [pow_succ, mul_comm]) W] at hCorr
  change ‖∑ x : R, rationalValue χ f g x‖ ≤ (p : ℝ) ^ k * _
  rw [hCorr, norm_mul, Complex.norm_natCast, Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro u _
  let x : R := u.val
  let Y (v : Fin p) : ℕ := u.val + p ^ k * v.val
  have hY (v : Fin p) : P (Y v : R) ↔ P x := by
    simp only [P, Y, Nat.cast_add, Nat.cast_mul, x]
    have hnil := odd_prime_power_increment_cube (p := p) hk v.val
    rw [isUnit_eval_add_iff_of_cube_eq_zero f (u.val : R) _ hnil,
      isUnit_eval_add_iff_of_cube_eq_zero g (u.val : R) _ hnil,
      wronskian_dvd_odd_prime_power_shift (criticalWronskian f g) _ v.val]
  change ‖∑ v : Fin p, W (Y v)‖ ≤ if P x then _ else 0
  by_cases hx : P x
  · rw [ite_eq_left hx]
    have hVal (v : Fin p) : W (Y v) =
        rationalValue χ f g (x + ((p ^ k : ℕ) : R) * (v.val : R)) := by
      dsimp only [W]
      rw [ite_eq_left ((hY v).mpr hx)]
      simp only [Y, Nat.cast_add, Nat.cast_mul, x]
    simp_rw [hVal]
    have hw := norm_rationalValue_odd_prime_power_block_le hp2 hk χ hχ f g x hx.1 hx.2.1
      ((wronskian_dvd_iff_slope_dvd hd f g x hx.1 hx.2.1).mp hx.2.2)
    have hnext : p ^ (k + 1) ∣ (logarithmicSlope f g x).val ↔
        p ^ (k + 1) ∣ ((criticalWronskian f g).eval x).val :=
      (wronskian_dvd_iff_slope_dvd (Nat.pow_dvd_pow p (by omega : k + 1 ≤ k + k + 1))
        f g x hx.1 hx.2.1).symm
    simpa only [hnext] using hw
  · have hVal (v : Fin p) : W (Y v) = 0 := ite_eq_right (mt (hY v).mp hx)
    simp [hVal, hx]


theorem norm_rationalValue_prime_power_le_stationary {p a b : ℕ} (hp : p.Prime)
    (hb : 0 < b) (hab : b ≤ a) (χ : DirichletCharacter ℂ (p ^ (a + b)))
    (hχ : χ.IsPrimitive) (f g : (ZMod (p ^ (a + b)))[X]) :
    let q := p ^ (a + b)
    let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
    ‖∑ x : ZMod q, rationalValue χ f g x‖ ≤ (p : ℝ) ^ b * ∑ u : Fin (p ^ a),
      let x : ZMod q := u.val
      if IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ b ∣ ((criticalWronskian f g).eval x).val then
        (1 : ℝ)
      else 0 := by
  classical
  let q := p ^ (a + b)
  let _ : NeZero q := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hd : p ^ b ∣ q := Nat.pow_dvd_pow p (by omega)
  change ‖∑ x : ZMod q, rationalValue χ f g x‖ ≤ (p : ℝ) ^ b * _
  rw [sum_rationalValue_prime_power_digits hp hb hab χ hχ f g, norm_mul, Complex.norm_natCast, Nat.cast_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro u _
  let x : ZMod q := u.val
  change ‖if IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ b ∣ (logarithmicSlope f g x).val
      then rationalValue χ f g x else 0‖ ≤
    if IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ b ∣ ((criticalWronskian f g).eval x).val
      then (1 : ℝ) else 0
  by_cases hf : IsUnit (f.eval x) <;> by_cases hg : IsUnit (g.eval x)
  · simp only [hf, hg, true_and, wronskian_dvd_iff_slope_dvd hd f g x hf hg]
    split
    · exact norm_rationalValue_le_one χ f g x
    · exact le_of_eq norm_zero
  all_goals simp [hf, hg]

private theorem cubeThird_derivative {R : Type*} [CommRing R] (F : R[X]) (x : R) :
    6 * (hasseDeriv 3 F).eval x = F.derivative.derivative.derivative.eval x := by
  have he := congrFun (factorial_smul_hasseDeriv (R := R) (k := 3)) F
  have h := congrArg (eval x) he
  simpa [Function.iterate_succ_apply, Nat.factorial, nsmul_eq_mul] using h

theorem double_unit_root_hasse_ne_zero {p : ℕ} [Fact p.Prime]
    (hp : 5 < p) (f g : (ZMod p)[X]) (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 3)
    (x : ZMod p) (hgu : g.eval x ≠ 0)
    (hW : criticalWronskian f g ≠ 0)
    (hx : (criticalWronskian f g).eval x = 0)
    (hDx : (criticalWronskian f g).derivative.eval x = 0) :
    (hasseDeriv 2 (criticalWronskian f g)).eval x ≠ 0 := by
  let c := f.eval x / g.eval x
  let h := f - C c * g
  have hnat (n : ℕ) (hn : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
    intro he
    exact (not_le_of_gt hnp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp he))
  have htwo : (2 : ZMod p) ≠ 0 := hnat 2 (by decide) (by omega)
  have hsix : (6 : ZMod p) ≠ 0 := by
    have hthree : (3 : ZMod p) ≠ 0 := hnat 3 (by decide) (by omega)
    simpa only [show (6 : ZMod p) = 2 * 3 by ring] using mul_ne_zero htwo hthree
  have hdeg : h.natDegree ≤ 3 := by
    apply (natDegree_sub_le _ _).trans (max_le hf _)
    exact (natDegree_C_mul_le c g).trans hg
  have heq : criticalWronskian h g = criticalWronskian f g := by
    simp only [criticalWronskian, h, map_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    ring
  have hz : h.eval x = 0 := by
    simp only [h, c, eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hgu, sub_self]
  have h1 : h.derivative.eval x = 0 := by
    have he := hx
    rw [← heq] at he
    simp only [criticalWronskian, eval_sub, eval_mul, hz, mul_zero, sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hgu
  have hW1 : (criticalWronskian h g).derivative =
      h.derivative.derivative * g - g.derivative.derivative * h := by
    simp only [criticalWronskian, map_sub, derivative_mul]
    ring
  have h2 : h.derivative.derivative.eval x = 0 := by
    have he := hDx
    rw [← heq, hW1] at he
    simp only [eval_sub, eval_mul, hz, mul_zero, sub_zero] at he
    exact (mul_eq_zero.mp he).resolve_right hgu
  intro hdouble
  have h3 : h.derivative.derivative.derivative.eval x = 0 := by
    have he := cubeSecond_derivative (criticalWronskian f g) x
    rw [hdouble, mul_zero, ← heq, hW1] at he
    simp only [map_sub, derivative_mul, eval_sub, eval_add, eval_mul, hz, h1, h2,
      zero_mul, mul_zero, add_zero, sub_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hgu
  have hz2 : (hasseDeriv 2 h).eval x = 0 :=
    (mul_eq_zero.mp ((cubeSecond_derivative h x).trans h2)).resolve_left htwo
  have hz3 : (hasseDeriv 3 h).eval x = 0 :=
    (mul_eq_zero.mp ((cubeThird_derivative h x).trans h3)).resolve_left hsix
  have ht : taylor x h = 0 := by
    ext n
    rw [coeff_zero]
    by_cases hn : n ≤ 3
    · interval_cases n
      · rwa [taylor_coeff_zero]
      · rwa [taylor_coeff_one]
      · rwa [taylor_coeff]
      · rwa [taylor_coeff]
    · exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)
  exact hW (heq.symm.trans (by rw [(taylor_eq_zero x h).mp ht]; simp [criticalWronskian]))


theorem prime_cube_mul_sq_eq_zero_iff {p : ℕ} [Fact p.Prime]
    (z : ZMod (p ^ 3)) :
    let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    (p : ZMod (p ^ 3)) ^ 2 * z = 0 ↔ lastLayerReduction p 2 z = 0 := by
  let hp : p.Prime := Fact.out
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  dsimp only
  let hd : p ∣ p ^ 3 := dvd_pow_self p (by decide)
  change _ ↔ (ZMod.castHom hd (ZMod p)) z = 0
  rw [zmod_castHom_eq_zero_iff_dvd_val hd]
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  generalize z.val = n
  rw [pow_succ p 2, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]

theorem card_prime_cube_linear_fibre {p : ℕ} [Fact p.Prime] (W : (ZMod (p ^ 3))[X])
    (x : ZMod (p ^ 3))
    (hH : lastLayerReduction p 2 (W.derivative.eval x) = 0 →
      lastLayerReduction p 2 ((hasseDeriv 2 W).eval x) ≠ 0) :
    let P := fun v : Fin p => W.eval (x + p * (v.val : ZMod (p ^ 3)))
    (univ.filter fun v : Fin p =>
      if lastLayerReduction p 2 (W.derivative.eval x) = 0 then P v = 0 else (p : ZMod (p ^ 3)) * P v = 0).card ≤
      if lastLayerReduction p 2 (W.derivative.eval x) = 0 then 2 else 1 := by
  classical
  let hp : p.Prime := Fact.out
  let R := ZMod (p ^ 3)
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let E := lastLayerReduction p 2
  let P := fun v : Fin p => W.eval (x + p * (v.val : R))
  let S : Finset (Fin p) := univ.filter fun v : Fin p =>
    if E (W.derivative.eval x) = 0 then P v = 0 else (p : R) * P v = 0
  change S.card ≤ if E (W.derivative.eval x) = 0 then 2 else 1
  by_cases hSE : S.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hSE
    let t : R := x + p * (v₀.val : R)
    have hEx : E t = E x := by
      simp only [E, t, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
    have hEmap (F : R[X]) : E (F.eval t) = E (F.eval x) := by
      rw [← Polynomial.eval_map_apply, hEx, Polynomial.eval_map_apply]
    let z (v : Fin p) : ZMod p := (v.val : ZMod p) - (v₀.val : ZMod p)
    have hzinj : Function.Injective z := by
      intro v w h
      apply Fin.ext
      have he : (v.val : ZMod p) = (w.val : ZMod p) := sub_left_injective h
      simpa only [ZMod.val_natCast_of_lt v.isLt, ZMod.val_natCast_of_lt w.isLt] using congrArg ZMod.val he
    have hs (v : Fin p) (hv : v ∈ S) :
        let w : R := (v.val : R) - (v₀.val : R)
        let L := W.derivative.eval t * ((p : R) * w) + (hasseDeriv 2 W).eval t * ((p : R) * w) ^ 2
        if E (W.derivative.eval x) = 0 then L = 0 else (p : R) * L = 0 := by
      dsimp only
      let w : R := (v.val : R) - (v₀.val : R)
      have hp3 : (p : R) ^ 3 = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_self]
      have hnil : ((p : R) * w) ^ 3 = 0 := by rw [mul_pow, hp3, zero_mul]
      have he : t + (p : R) * w = x + p * (v.val : R) := by dsimp only [t, w]; ring
      have hDiff : P v - P v₀ =
          W.derivative.eval t * ((p : R) * w) + (hasseDeriv 2 W).eval t * ((p : R) * w) ^ 2 := by
        have h := eval_add_of_cube_eq_zero W (x := t) hnil
        rw [he] at h
        change P v = P v₀ + _ + _ at h
        rw [h]
        ring
      change (if E (W.derivative.eval x) = 0 then
        W.derivative.eval t * ((p : R) * w) + (hasseDeriv 2 W).eval t * ((p : R) * w) ^ 2 = 0
        else (p : R) *
          (W.derivative.eval t * ((p : R) * w) + (hasseDeriv 2 W).eval t * ((p : R) * w) ^ 2) = 0)
      rw [← hDiff]
      have hv' := (mem_filter.mp hv).2
      have hv₀' := (mem_filter.mp hv₀).2
      by_cases hDer : E (W.derivative.eval x) = 0
      · simp only [ite_eq_left hDer] at hv' hv₀' ⊢
        exact sub_eq_zero.mpr (hv'.trans hv₀'.symm)
      · simp only [ite_eq_right hDer] at hv' hv₀' ⊢
        rw [mul_sub, hv', hv₀', sub_self]
    by_cases hDer : E (W.derivative.eval x) = 0
    · rw [ite_eq_left hDer]
      have hdvd : p ∣ (W.derivative.eval t).val := by
        rw [← zmod_castHom_eq_zero_iff_dvd_val (dvd_pow_self p (by decide : 3 ≠ 0))]
        change E (W.derivative.eval t) = 0
        rw [hEmap, hDer]
      obtain ⟨d, hd⟩ := hdvd
      have hD : W.derivative.eval t = (p : R) * (d : R) := by
        rw [← Nat.cast_mul, ← hd, ZMod.natCast_zmod_val]
      let a := E (d : R)
      let b := E ((hasseDeriv 2 W).eval t)
      have hb : b ≠ 0 := by
        dsimp only [b]
        rw [hEmap]
        exact hH hDer
      have hsubset : S.image z ⊆ {0, -a / b} := by
        intro ζ hζ
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hζ
        let w : R := (v.val : R) - (v₀.val : R)
        have hzero : (p : R) ^ 2 * (w * ((d : R) + (hasseDeriv 2 W).eval t * w)) = 0 := by
          have he := hs v hv
          simp only [ite_eq_left hDer] at he
          change W.derivative.eval t * (p * w) + (hasseDeriv 2 W).eval t * (p * w) ^ 2 = 0 at he
          rw [hD] at he
          linear_combination he
        have ha := (prime_cube_mul_sq_eq_zero_iff _).mp hzero
        have hw : E w = z v := by simp only [w, z, map_sub, map_natCast]
        change E (w * ((d : R) + (hasseDeriv 2 W).eval t * w)) = 0 at ha
        simp only [map_add, map_mul, hw] at ha
        change z v * (a + b * z v) = 0 at ha
        rcases mul_eq_zero.mp ha with hZ | hR
        · exact mem_insert.mpr (Or.inl hZ)
        · have hEq : z v = -a / b := (eq_div_iff hb).mpr (by linear_combination hR)
          exact mem_insert.mpr (Or.inr (mem_singleton.mpr hEq))
      rw [← card_image_of_injective S hzinj]
      exact (card_le_card hsubset).trans (by simpa using card_insert_le (0 : ZMod p) {-a / b})
    · rw [ite_eq_right hDer]
      have hsubset : S.image z ⊆ {0} := by
        intro ζ hζ
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hζ
        let w : R := (v.val : R) - (v₀.val : R)
        have he := hs v hv
        simp only [ite_eq_right hDer] at he
        change (p : R) * (W.derivative.eval t * (p * w) +
          (hasseDeriv 2 W).eval t * (p * w) ^ 2) = 0 at he
        have hzero : (p : R) ^ 2 * (w * (W.derivative.eval t + p * (hasseDeriv 2 W).eval t * w)) = 0 := by
          linear_combination he
        have ha := (prime_cube_mul_sq_eq_zero_iff _).mp hzero
        have hw : E w = z v := by simp only [w, z, map_sub, map_natCast]
        change E (w * (W.derivative.eval t + (p : R) * (hasseDeriv 2 W).eval t * w)) = 0 at ha
        simp only [map_add, map_mul, hw, hEmap, map_natCast, ZMod.natCast_self, zero_mul, add_zero,
          mul_eq_zero, hDer, or_false] at ha
        exact mem_singleton.mpr ha
      rw [← card_image_of_injective S hzinj]
      exact (card_le_card hsubset).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp hSE, card_empty]
    split <;> omega

set_option maxHeartbeats 800000 in
theorem norm_rational_prime_fifth_le {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (χ : DirichletCharacter ℂ (p ^ 5)) (hχ : χ.IsPrimitive)
    (f g : (ZMod (p ^ 5))[X]) (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 3)
    (hW : (criticalWronskian f g).map (lastLayerReduction p 4) ≠ 0)
    {singular : Prop} [Decidable singular]
    (hSing : ∀ x : ZMod p, ((criticalWronskian f g).map (lastLayerReduction p 4)).eval x = 0 →
      (f.map (lastLayerReduction p 4)).eval x ≠ 0 → (g.map (lastLayerReduction p 4)).eval x ≠ 0 →
      ((criticalWronskian f g).map (lastLayerReduction p 4)).derivative.eval x = 0 → singular) :
    let _ : NeZero (p ^ 5) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ 5), rationalValue χ f g x‖ ≤
      ((criticalWronskian f g).map (lastLayerReduction p 4)).natDegree * (p : ℝ) ^ 2 *
        (if singular then 2 * (p : ℝ) else Real.sqrt p) := by
  classical
  let hprime : p.Prime := Fact.out
  let _ : NeZero (p ^ 5) := ⟨pow_ne_zero _ hprime.ne_zero⟩
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hprime.ne_zero⟩
  let R := ZMod (p ^ 5)
  let R₃ := ZMod (p ^ 3)
  let W := criticalWronskian f g
  let hd : p ^ 3 ∣ p ^ 5 := Nat.pow_dvd_pow p (by decide)
  let D := ZMod.castHom hd R₃
  let e := lastLayerReduction p 2
  let E := lastLayerReduction p 4
  let W₃ := W.map D
  let P := W.map E
  let s := P.roots.toFinset
  let C : ℝ := if singular then 2 * (p : ℝ) else Real.sqrt p
  change ‖∑ x : R, rationalValue χ f g x‖ ≤ (P.natDegree : ℝ) * (p : ℝ) ^ 2 * C
  rw [mul_right_comm, mul_comm _ ((p : ℝ) ^ 2)]
  have hEC (z : R) : e (D z) = E z := by
    let he : p ∣ p ^ 3 := dvd_pow_self p (by decide)
    change ((ZMod.castHom he (ZMod p)).comp (ZMod.castHom hd (ZMod (p ^ 3)))) z = _
    rw [ZMod.castHom_comp]
    rfl
  have hpoly (F : R[X]) (x : R) : E (F.eval x) = (F.map E).eval (E x) :=
    (Polynomial.eval_map_apply E x).symm
  let V (n : ℕ) : ℝ :=
    let x : R := n
    if IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ 2 ∣ (W.eval x).val then
      (if E (W.derivative.eval x) = 0 then (if p ^ 3 ∣ (W.eval x).val then (p : ℝ) else 0)
        else Real.sqrt p)
    else 0
  refine (norm_rationalValue_odd_prime_power_le_stationary (k := 2) (by omega) (by decide)
    χ hχ f g).trans ?_
  change (p : ℝ) ^ 2 * (∑ u : Fin (p ^ 2), V u.val) ≤ (p : ℝ) ^ 2 * ((P.natDegree : ℝ) * C)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_fin_digits_of_eq (pow_two p) V]
  have hC : 0 ≤ C := by dsimp only [C]; split <;> positivity
  have hpsqrt : Real.sqrt p ≤ (2 : ℝ) * p := by
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
    exact (Real.sqrt_le_self_iff.mpr (Or.inr hp')).trans (by linarith)
  calc
    _ ≤ ∑ u : Fin p, if (u.val : ZMod p) ∈ s then C else 0 := by
      apply sum_le_sum
      intro u _
      let x : R₃ := u.val
      let Y (v : Fin p) : ℕ := u.val + p * v.val
      let T (v : Fin p) : R := Y v
      let P₃ (v : Fin p) : R₃ := W₃.eval (x + p * (v.val : R₃))
      let Z (v : Fin p) : Prop := if e (W₃.derivative.eval x) = 0 then P₃ v = 0 else (p : R₃) * P₃ v = 0
      have hx : e x = (u.val : ZMod p) := map_natCast e _
      have hT (v : Fin p) : E (T v) = (u.val : ZMod p) := by
        simp only [T, Y, Nat.cast_add, Nat.cast_mul, map_add, map_mul, map_natCast, ZMod.natCast_self, zero_mul, add_zero]
      have hP (v : Fin p) : P₃ v = D (W.eval (T v)) := by
        have hT₃ : D (T v) = x + p * (v.val : R₃) := by simp [T, Y, x]
        change (W.map D).eval (x + p * (v.val : R₃)) = _
        rw [← hT₃, Polynomial.eval_map_apply]
      have hMap (F : R[X]) : (F.map D).map e = F.map E := by
        rw [Polynomial.map_map]
        congr 1
        ext z
        exact hEC z
      have hDer : e (W₃.derivative.eval x) = P.derivative.eval (u.val : ZMod p) := by
        rw [← Polynomial.eval_map_apply, hx, ← derivative_map, hMap]
      have hHasse : e ((hasseDeriv 2 W₃).eval x) =
          (hasseDeriv 2 P).eval (u.val : ZMod p) := by
        rw [← Polynomial.eval_map_apply, hx, ← hasseDeriv_map, hMap]
      have hD (v : Fin p) : E (W.derivative.eval (T v)) = e (W₃.derivative.eval x) := by
        rw [hpoly, hT, hDer]
        simp only [P, derivative_map]
      have hV₀ (v : Fin p) (hn : ¬ (P.eval (u.val : ZMod p) = 0 ∧
          (f.map E).eval (u.val : ZMod p) ≠ 0 ∧ (g.map E).eval (u.val : ZMod p) ≠ 0)) : V (Y v) = 0 := by
        change (if IsUnit (f.eval (T v)) ∧ IsUnit (g.eval (T v)) ∧ p ^ 2 ∣ (W.eval (T v)).val
          then _ else _) = 0
        apply ite_eq_right
        rintro ⟨hfu, hgu, hroot⟩
        apply hn
        have hzero : E (W.eval (T v)) = 0 := by
          apply (zmod_castHom_eq_zero_iff_dvd_val (dvd_pow_self p (by decide : 5 ≠ 0)) _).mpr
          exact dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hroot
        have hf' : E (f.eval (T v)) ≠ 0 := isUnit_iff_ne_zero.mp (hfu.map E)
        have hg' : E (g.eval (T v)) ≠ 0 := isUnit_iff_ne_zero.mp (hgu.map E)
        simpa only [hpoly, hT] using And.intro hzero (And.intro hf' hg')
      by_cases hroot : P.eval (u.val : ZMod p) = 0 ∧
          (f.map E).eval (u.val : ZMod p) ≠ 0 ∧ (g.map E).eval (u.val : ZMod p) ≠ 0
      · have hm : (u.val : ZMod p) ∈ s := by
          dsimp only [s]
          rw [Multiset.mem_toFinset, mem_roots (show P ≠ 0 from hW)]
          exact hroot.1
        rw [ite_eq_left hm]
        have hWmap : criticalWronskian (f.map E) (g.map E) = P := by
          simp only [W, P, criticalWronskian, derivative_map, Polynomial.map_sub, Polynomial.map_mul]
        have hH : e (W₃.derivative.eval x) = 0 → e ((hasseDeriv 2 W₃).eval x) ≠ 0 := by
          rw [hDer, hHasse]
          have h := double_unit_root_hasse_ne_zero hp (f.map E) (g.map E)
            (natDegree_map_le.trans hf) (natDegree_map_le.trans hg) _ hroot.2.2
          rw [hWmap] at h
          exact h hW hroot.1
        have hcount : (univ.filter Z).card ≤ if e (W₃.derivative.eval x) = 0 then 2 else 1 :=
          card_prime_cube_linear_fibre W₃ x hH
        let M := if e (W₃.derivative.eval x) = 0 then (p : ℝ) else Real.sqrt p
        have hM : 0 ≤ M := by dsimp only [M]; split <;> positivity
        have hbound (v : Fin p) : V (Y v) ≤ if Z v then M else 0 := by
          change (if IsUnit (f.eval (T v)) ∧ IsUnit (g.eval (T v)) ∧ p ^ 2 ∣ (W.eval (T v)).val
            then (if E (W.derivative.eval (T v)) = 0 then (if p ^ 3 ∣ (W.eval (T v)).val then (p : ℝ) else 0)
              else Real.sqrt p) else 0) ≤ _
          by_cases hs : IsUnit (f.eval (T v)) ∧ IsUnit (g.eval (T v)) ∧ p ^ 2 ∣ (W.eval (T v)).val
          · rw [ite_eq_left hs, hD]
            by_cases hDeriv : e (W₃.derivative.eval x) = 0
            · rw [ite_eq_left hDeriv]
              unfold Z M
              have he : D (W.eval (T v)) = 0 ↔ p ^ 3 ∣ (W.eval (T v)).val :=
                zmod_castHom_eq_zero_iff_dvd_val hd _
              simp only [ite_eq_left hDeriv, hP, he, le_refl]
            · have hkill : (p : R₃) * P₃ v = 0 := by
                rw [hP]
                have he := hs.2.2
                obtain ⟨j, hj⟩ := he
                conv_lhs => rw [← ZMod.natCast_zmod_val (W.eval (T v)), map_natCast, hj, ← Nat.cast_mul]
                rw [ZMod.natCast_eq_zero_iff]
                convert dvd_mul_right (p ^ 3) j using 1
                ring
              simp only [Z, M, ite_eq_right hDeriv, ite_eq_left hkill]
              exact le_rfl
          · rw [ite_eq_right hs]
            split <;> positivity
        refine (sum_le_sum (fun v _ => hbound v)).trans ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have hcount' : ((univ.filter Z).card : ℝ) ≤
            (if e (W₃.derivative.eval x) = 0 then 2 else 1) := by exact_mod_cast hcount
        refine (mul_le_mul_of_nonneg_right hcount' hM).trans ?_
        by_cases hDeriv : e (W₃.derivative.eval x) = 0
        · have hsing := hSing _ hroot.1 hroot.2.1 hroot.2.2 (hDer ▸ hDeriv)
          simp only [C, M, ite_eq_left hDeriv, ite_eq_left hsing, le_refl]
        · simp only [C, M, ite_eq_right hDeriv, one_mul]
          split
          · exact hpsqrt
          · exact le_rfl
      · change (∑ v : Fin p, V (Y v)) ≤ _
        simp only [hV₀ _ hroot, sum_const_zero]
        split <;> positivity
    _ = (s.card : ℝ) * C := by
      rw [cube_fin_sum p (fun u : ZMod p => if u ∈ s then C else 0),
        ← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact_mod_cast (Multiset.toFinset_card_le P.roots).trans (P.card_roots')

private theorem cube_gauss_block {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ (p ^ 3)) (hχ : χ.IsPrimitive) (f g : (ZMod (p ^ 3))[X])
    (u : Fin p) (hu : cubeSupport f g (u.val : ZMod p))
    (hsimple : (cubeWronskian f g).derivative.eval (u.val : ZMod p) ≠ 0) :
    ‖∑ v : Fin p, rationalValue χ f g ((u.val : ZMod (p ^ 3)) + p * (v.val : ZMod (p ^ 3)))‖ ≤
      Real.sqrt p := by
  have hp : p.Prime := Fact.out
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let R := ZMod (p ^ 3)
  let x : R := u.val
  let E := lastLayerReduction p 2
  let ψ := lastLayerChar hp (by decide : 0 < 2) χ
  have hψ : ψ.IsPrimitive := lastLayerChar_isPrimitive hp _ χ hχ
  have hred : E x = (u.val : ZMod p) := map_natCast E _
  have hsupport := (cube_support_iff f g x).mp (hred ▸ hu)
  obtain ⟨A, hA⟩ := odd_phase_lift_exists (k := 1) hp (logarithmicSlope f g x) (by
    simpa only [pow_one] using hsupport.2.2)
  rw [pow_one] at hA
  let B := cubeQuadraticCoeff f g x
  have hEslope : E (logarithmicSlope f g x) = 0 := by rw [hA, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hEB : E B ≠ 0 := by
    intro hB
    have he := congrArg E (cubeQuadraticCoeff_mul_eval f g hsupport.1 hsupport.2.1)
    change E (2 * B * (f.eval x * g.eval x)) = E _ at he
    simp only [map_mul, map_sub, hB, hEslope, mul_zero, zero_mul, sub_zero] at he
    exact hsimple (by
      rw [← hred, cubeWronskian, derivative_map, cube_eval_map]
      exact he.symm)
  have ht : (p : R) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hSum : (∑ v : Fin p, rationalValue χ f g (x + p * (v.val : R))) =
      rationalValue χ f g x * ∑ v : ZMod p, ψ (E B * v ^ 2 + E A * v) := by
    rw [← cube_fin_sum, mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    let z : R := v.val
    have hz : (((p : R) * z) ^ 3) = 0 := by rw [mul_pow, ht, zero_mul]
    rw [rationalValue_general_cubic_shift χ f g hz hsupport.1 hsupport.2.1, hA]
    change χ (1 + (p * z) * (p * A) + (p * z) ^ 2 * B) * rationalValue χ f g x =
      rationalValue χ f g x * ψ (E B * (v.val : ZMod p) ^ 2 + E A * (v.val : ZMod p))
    have he : 1 + ((p : R) * z) * (p * A) + (p * z) ^ 2 * B =
        1 + (↑(p ^ 2 : ℕ) : R) * (B * z ^ 2 + A * z) := by rw [Nat.cast_pow]; ring
    have hzmap : E z = (v.val : ZMod p) := map_natCast E _
    have hmap : E (B * z ^ 2 + A * z) = E B * (v.val : ZMod p) ^ 2 + E A * (v.val : ZMod p) := by
      rw [map_add, map_mul, map_mul, map_pow, hzmap]
    have hphase : ψ (E (B * z ^ 2 + A * z)) =
        χ (1 + (↑(p ^ 2 : ℕ) : R) * (B * z ^ 2 + A * z)) :=
      lastLayerChar_apply_reduction hp _ χ _
    rw [he, ← hmap, hphase, mul_comm]
  change ‖∑ v : Fin p, rationalValue χ f g (x + p * (v.val : R))‖ ≤ _
  rw [hSum, norm_mul, quadratic_gauss_norm p ψ hψ hp2 (E B) (E A) hEB]
  exact (mul_le_mul_of_nonneg_right (norm_rationalValue_le_one χ f g x) (Real.sqrt_nonneg _)).trans_eq
    (one_mul _)

theorem norm_rational_prime_cube_le_of_simple {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (χ : DirichletCharacter ℂ (p ^ 3)) (hχ : χ.IsPrimitive) (f g : (ZMod (p ^ 3))[X])
    (hP : cubeWronskian f g ≠ 0)
    (hSimple : ∀ u : ZMod p, (cubeWronskian f g).eval u = 0 →
      (f.map (lastLayerReduction p 2)).eval u ≠ 0 →
      (g.map (lastLayerReduction p 2)).eval u ≠ 0 → (cubeWronskian f g).derivative.eval u ≠ 0) :
    let _ : NeZero (p ^ 3) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ 3), rationalValue χ f g x‖ ≤ (cubeWronskian f g).natDegree * (p : ℝ) * Real.sqrt p :=
  norm_rational_prime_cube_le_of_block_bound χ hχ f g hP (Real.sqrt_nonneg _) fun u hu =>
    cube_gauss_block hp2 χ hχ f g u hu (hSimple _ hu.2.2 hu.1 hu.2.1)

end

end GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open GoldbachBurgessPrimePower

private lemma root_of_wronskian_eq_zero {p : ℕ} [Fact p.Prime]
    {A P : (ZMod p)[X]} {u : ZMod p} (hdeg : P.natDegree < p)
    (hP : P.IsRoot u) (hA : ¬ A.IsRoot u) (hw : wronskian A P = 0) : P = 0 := by
  by_contra hne
  have hm : 0 < P.rootMultiplicity u := (rootMultiplicity_pos hne).mpr hP
  have hu : A.rootMultiplicity u = 0 := by
    by_contra h
    exact hA (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero h)).2
  have hd : P.natDegree ≠ 0 := by
    intro hz
    rw [eq_C_of_natDegree_eq_zero hz, IsRoot, eval_C] at hP
    exact hne (by rw [eq_C_of_natDegree_eq_zero hz, hP, map_zero])
  have hc {n : ℕ} (hn : 0 < n) (hp : n < p) : (n : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have hPd : P.derivative ≠ 0 := by
    intro hz
    have h := congrArg (fun Q : (ZMod p)[X] => Q.coeff (P.natDegree - 1)) hz
    have he := Nat.sub_add_cancel (n := P.natDegree) (m := 1) (Nat.pos_of_ne_zero hd)
    have he' : ((P.natDegree - 1 : ℕ) : ZMod p) + 1 = (P.natDegree : ZMod p) := by
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, he]
    rw [coeff_derivative, he, he', coeff_zero] at h
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hne) (hc (Nat.pos_of_ne_zero hd) hdeg) h
  have hmdeg : P.rootMultiplicity u ≤ P.natDegree := by
    simpa using natDegree_le_of_dvd (P.pow_rootMultiplicity_dvd u) hne
  have hmult := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hP
    (mem_nonZeroDivisors_of_ne_zero (hc hm (hmdeg.trans_lt hdeg)))
  have hEq : A * P.derivative = A.derivative * P := sub_eq_zero.mp hw
  have hleft : A * P.derivative ≠ 0 := mul_ne_zero (fun h => hA (by simp [h, IsRoot])) hPd
  have hright : A.derivative * P ≠ 0 := hEq ▸ hleft
  have h := congrArg (fun Q : (ZMod p)[X] => Q.rootMultiplicity u) hEq
  rw [rootMultiplicity_mul hleft, rootMultiplicity_mul hright, hu, zero_add, hmult] at h
  omega

private noncomputable def stationaryParameterPolynomial {p : ℕ} (A K : (ZMod p)[X]) (b : ZMod p) :
    (ZMod p)[X] := A * (X + C b) - K

theorem card_singular_stationary_parameters {p n : ℕ} [Fact p.Prime] {B : Finset (ZMod p)}
    (A K : (ZMod p)[X]) (hd : ∀ b ∈ B, (stationaryParameterPolynomial A K b).natDegree < p)
    (hn : (wronskian K A + A ^ 2).natDegree ≤ n) :
    (B.filter fun b =>
      stationaryParameterPolynomial A K b ≠ 0 ∧
        ∃ u : ZMod p, A.eval u ≠ 0 ∧
          (stationaryParameterPolynomial A K b).IsRoot u ∧
          (stationaryParameterPolynomial A K b).derivative.IsRoot u).card ≤ n := by
  classical
  let W := wronskian K A + A ^ 2
  have hW (b : ZMod p) : wronskian A (stationaryParameterPolynomial A K b) = W := by
    simp only [stationaryParameterPolynomial, W, wronskian, map_sub,
      derivative_mul, map_add, derivative_X, derivative_C, add_zero, mul_one]
    ring
  by_cases hz : W = 0
  · have hempty : (B.filter fun b =>
        stationaryParameterPolynomial A K b ≠ 0 ∧
          ∃ u : ZMod p, A.eval u ≠ 0 ∧
            (stationaryParameterPolynomial A K b).IsRoot u ∧
            (stationaryParameterPolynomial A K b).derivative.IsRoot u) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨hb, hp, u, ha, hr, _⟩ := mem_filter.mp hb
      exact hp (root_of_wronskian_eq_zero (hd b hb) hr ha ((hW b).trans hz))
    rw [hempty, card_empty]
    exact Nat.zero_le n
  · let value : ZMod p → ZMod p := fun u => K.eval u / A.eval u - u
    have hsub : (B.filter fun b =>
        stationaryParameterPolynomial A K b ≠ 0 ∧
          ∃ u : ZMod p, A.eval u ≠ 0 ∧
            (stationaryParameterPolynomial A K b).IsRoot u ∧
            (stationaryParameterPolynomial A K b).derivative.IsRoot u) ⊆
        W.roots.toFinset.image value := by
      intro b hb
      obtain ⟨_, _, u, hA, hu, hdu⟩ := mem_filter.mp hb
      have hroot : W.IsRoot u := by
        rw [← hW b]
        simp only [IsRoot] at hu hdu ⊢
        simp [wronskian, hu, hdu]
      have hval : A.eval u * (u + b) = K.eval u := by
        simpa [IsRoot, stationaryParameterPolynomial, sub_eq_zero] using hu
      refine mem_image.mpr ⟨u, by simpa [mem_roots hz] using hroot, ?_⟩
      dsimp [value]
      rw [← hval, mul_comm, mul_div_cancel_right₀ _ hA, add_sub_cancel_left]
    exact (card_le_card hsub).trans (card_image_le.trans
      ((Multiset.toFinset_card_le _).trans (W.card_roots'.trans hn)))

def hasSingularUnitRoot {p : ℕ} (f g : (ZMod p)[X]) : Prop :=
  ∃ u : ZMod p, f.eval u ≠ 0 ∧ g.eval u ≠ 0 ∧
    (wronskian g f).IsRoot u ∧ (wronskian g f).derivative.IsRoot u

/-- At most eight final shifts yield a nonzero Wronskian with a multiple unit root. -/
theorem card_singular_cubic_shifts {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    (f g : (ZMod p)[X]) (hf : f.natDegree ≤ 3) (hg : g.natDegree ≤ 2)
    (s : Finset (ZMod p)) :
    (s.filter fun t => wronskian ((X + C t) * g) f ≠ 0 ∧
      hasSingularUnitRoot f ((X + C t) * g)).card ≤ 8 := by
  classical
  let A := wronskian g f
  let K := f * g
  have hA : A.natDegree ≤ 4 := by
    by_cases hz : A = 0
    · simp [hz]
    · have h := natDegree_wronskian_lt_add hz
      change A.natDegree < g.natDegree + f.natDegree at h
      omega
  have hK : K.natDegree ≤ 5 := natDegree_mul_le.trans (Nat.add_le_add hf hg)
  have hP (t : ZMod p) : wronskian ((X + C t) * g) f = stationaryParameterPolynomial A K t := by
    simp only [stationaryParameterPolynomial, A, K, wronskian, derivative_mul,
      map_add, derivative_X, derivative_C, add_zero, one_mul]
    ring
  have hd (t : ZMod p) : (stationaryParameterPolynomial A K t).natDegree < p := by
    have ht : (A * (X + C t)).natDegree ≤ 5 :=
      natDegree_mul_le.trans (by rw [natDegree_X_add_C]; omega)
    exact ((natDegree_sub_le _ _).trans (max_le ht hK)).trans_lt hp
  have hn : (wronskian K A + A ^ 2).natDegree ≤ 8 := by
    have hw : (wronskian K A).natDegree ≤ 8 := by
      by_cases hz : wronskian K A = 0
      · simp [hz]
      · have h := natDegree_wronskian_lt_add hz
        omega
    exact (natDegree_add_le _ _).trans (max_le hw (by
      rw [natDegree_pow]
      omega))
  refine (card_le_card ?_).trans
    (card_singular_stationary_parameters (B := s) A K (fun t _ => hd t) hn)
  intro t ht
  obtain ⟨ht, hz, u, hfu, hgu, hu, hdu⟩ := mem_filter.mp ht
  rw [hP] at hz hu hdu
  have hau : A.eval u ≠ 0 := by
    intro ha
    have hg' : g.eval u ≠ 0 := by
      intro hg'
      simp [hg'] at hgu
    have he : K.eval u = 0 := by
      simpa [IsRoot, stationaryParameterPolynomial, ha] using hu
    exact mul_ne_zero hfu hg' (by simpa [K] using he)
  exact mem_filter.mpr ⟨ht, hz, u, hau, hu, hdu⟩

noncomputable def splitCubic {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  (X + C a) * (X + C b) * (X + C c)

private lemma monic_splitCubic {R : Type*} [CommRing R] (a b c : R) :
    (splitCubic a b c).Monic :=
  ((monic_X_add_C a).mul (monic_X_add_C b)).mul (monic_X_add_C c)

lemma natDegree_splitCubic {R : Type*} [CommRing R] [Nontrivial R] (a b c : R) :
    (splitCubic a b c).natDegree = 3 := by
  rw [splitCubic, ((monic_X_add_C a).mul (monic_X_add_C b)).natDegree_mul (monic_X_add_C c),
    (monic_X_add_C a).natDegree_mul (monic_X_add_C b)]
  simp

private lemma splitCubic_isRoot {R : Type*} [CommRing R] [NoZeroDivisors R]
    (a b c v : R) : (splitCubic a b c).IsRoot (-v) ↔ a = v ∨ b = v ∨ c = v := by
  simp [IsRoot, splitCubic, neg_add_eq_sub, sub_eq_zero, or_assoc]

lemma wronskian_splitCubic_ne_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (a : Fin 6 → ZMod p) {i : Fin 6} (hi : ∀ j, j ≠ i → a j ≠ a i) :
    wronskian (splitCubic (a 3) (a 4) (a 5)) (splitCubic (a 0) (a 1) (a 2)) ≠ 0 := by
  intro hz
  have hrev := hz
  rw [← wronskian_neg_eq, neg_eq_zero] at hrev
  have hequiv (v : ZMod p) :
      (splitCubic (a 0) (a 1) (a 2)).IsRoot (-v) ↔
        (splitCubic (a 3) (a 4) (a 5)).IsRoot (-v) := by
    constructor
    · intro hl
      by_contra hr
      exact (monic_splitCubic _ _ _).ne_zero
        (root_of_wronskian_eq_zero (by rwa [natDegree_splitCubic]) hl hr hz)
    · intro hr
      by_contra hl
      exact (monic_splitCubic _ _ _).ne_zero
        (root_of_wronskian_eq_zero (by rwa [natDegree_splitCubic]) hr hl hrev)
  let v := a i
  have he := hequiv v
  have hdiff (j : Fin 6) (hj : j ≠ i) : a j ≠ a i := hi j hj
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have h0 := hdiff 0
    have h1 := hdiff 1
    have h2 := hdiff 2
    have h3 := hdiff 3
    have h4 := hdiff 4
    have h5 := hdiff 5
    norm_num at h0 h1 h2 h3 h4 h5
  all_goals
    simp only [v, splitCubic_isRoot] at he
    simp [h0, h1, h2, h3, h4, h5] at he

lemma natDegree_cubic_wronskian_le {R : Type*} [CommRing R] [Nontrivial R]
    (a : Fin 6 → R) :
    (wronskian (splitCubic (a 3) (a 4) (a 5))
      (splitCubic (a 0) (a 1) (a 2))).natDegree ≤ 5 := by
  by_cases hz : wronskian (splitCubic (a 3) (a 4) (a 5))
      (splitCubic (a 0) (a 1) (a 2)) = 0
  · simp [hz]
  · have h := natDegree_wronskian_lt_add hz
    rw [natDegree_splitCubic, natDegree_splitCubic] at h
    omega

lemma shift_cast_injective {p B : ℕ} (hB : B ≤ p) :
    Function.Injective fun b : Fin B => (shift B b : ZMod p) := by
  intro b c h
  change (shift B b : ZMod p) = (shift B c : ZMod p) at h
  simp only [shift, Nat.cast_add, Nat.cast_one] at h
  have h' := congrArg ZMod.val (add_right_cancel h)
  have hb : b.val < p := b.isLt.trans_le hB
  have hc : c.val < p := c.isLt.trans_le hB
  rw [ZMod.val_natCast_of_lt hb, ZMod.val_natCast_of_lt hc] at h'
  exact Fin.ext h'

def cubeTupleSingular (p B : ℕ) (w : Fin 6 → Fin B) : Prop :=
  let a := fun j => (shift B (w j) : ZMod p)
  let f := splitCubic (a 0) (a 1) (a 2)
  let g := splitCubic (a 3) (a 4) (a 5)
  wronskian g f ≠ 0 ∧ hasSingularUnitRoot f g

lemma card_cubeTupleSingular_le {p B : ℕ} [Fact p.Prime]
    (hp : 5 < p) (hB : B ≤ p) :
    (univ.filter (cubeTupleSingular p B)).card ≤ 8 * B ^ 5 := by
  let t := univ.filter (cubeTupleSingular p B)
  have hcard := sum_card_fiberwise_eq_card_filter t (univ : Finset (Fin 5 → Fin B)) Fin.init
  simp only [mem_univ, filter_true] at hcard
  change t.card ≤ _
  rw [← hcard]
  calc
    _ ≤ ∑ _w : Fin 5 → Fin B, 8 := sum_le_sum fun u _ => by
      let a := fun j => (shift B (u j) : ZMod p)
      let f := splitCubic (a 0) (a 1) (a 2)
      let g := (X + C (a 3)) * (X + C (a 4))
      have hf : f.natDegree ≤ 3 := by simp [f, natDegree_splitCubic]
      have hg : g.natDegree ≤ 2 := by
        dsimp [g]
        rw [(monic_X_add_C _).natDegree_mul (monic_X_add_C _),
          natDegree_X_add_C, natDegree_X_add_C]
      have hcount := card_singular_cubic_shifts hp f g hf hg univ
      refine (card_le_card_of_injOn (fun w => (shift B (w 5) : ZMod p)) ?_ ?_).trans hcount
      · intro w hw
        obtain ⟨hw, hwu⟩ := mem_filter.mp hw
        have h := (mem_filter.mp hw).2
        have hpre (j : Fin 5) : w j.castSucc = u j := congrFun hwu j
        have e0 : w 0 = u 0 := hpre 0
        have e1 : w 1 = u 1 := hpre 1
        have e2 : w 2 = u 2 := hpre 2
        have e3 : w 3 = u 3 := hpre 3
        have e4 : w 4 = u 4 := hpre 4
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        simpa [cubeTupleSingular, e0, e1, e2, e3, e4, f, g, a, splitCubic, mul_left_comm,
          mul_comm, mul_assoc] using h
      · intro v hv w hw he
        have hlast : v 5 = w 5 := shift_cast_injective hB he
        have hinit : Fin.init v = Fin.init w := ((mem_filter.mp hv).2).trans (mem_filter.mp hw).2.symm
        calc
          v = Fin.snoc (Fin.init v) (v 5) := (Fin.snoc_init_self v).symm
          _ = Fin.snoc (Fin.init w) (w 5) := by rw [hinit, hlast]
          _ = w := Fin.snoc_init_self w
    _ = 8 * B ^ 5 := by simp [mul_comm]

theorem sum_sixth_correlation_norm_of_tuple_bound {p q B : ℕ}
    [Fact p.Prime] [NeZero q] (hp : 5 < p) (hB : B ≤ p)
    (χ : DirichletCharacter ℂ q) {S A C D : ℝ} (hS : 0 ≤ S) (_hA : 0 ≤ A)
    (hSq : S * (B : ℝ) ^ 2 ≤ C * (q : ℝ))
    (hAq : A * (B : ℝ) ^ 3 ≤ D * (q : ℝ))
    (hbound : ∀ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) χ w‖ ≤
      (if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (q : ℝ) else 0) +
      (if cubeTupleSingular p B w then S else 0) + A) :
    ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) χ w‖ ≤
      (729 + 8 * C + D) * (q : ℝ) * (B : ℝ) ^ 3 := by
  have hdiag : (∑ w : Fin 6 → Fin B,
      if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (q : ℝ) else 0) ≤
      729 * (q : ℝ) * (B : ℝ) ^ 3 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    calc
      _ ≤ (729 * (B : ℝ) ^ 3) * (q : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast card_no_singleton_le 3 B (by decide)
      _ = _ := by ring
  have hsing : (∑ w : Fin 6 → Fin B, if cubeTupleSingular p B w then S else 0) ≤
      (8 * C) * (q : ℝ) * (B : ℝ) ^ 3 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hc : ((univ.filter (cubeTupleSingular p B)).card : ℝ) ≤ 8 * (B : ℝ) ^ 5 := by
      exact_mod_cast card_cubeTupleSingular_le hp hB
    calc
      _ ≤ (8 * (B : ℝ) ^ 5) * S := mul_le_mul_of_nonneg_right hc hS
      _ = (8 * (B : ℝ) ^ 3) * (S * (B : ℝ) ^ 2) := by ring
      _ ≤ (8 * (B : ℝ) ^ 3) * (C * (q : ℝ)) := mul_le_mul_of_nonneg_left hSq (by positivity)
      _ = _ := by ring
  have hmain : (∑ _ : Fin 6 → Fin B, A) ≤ D * (q : ℝ) * (B : ℝ) ^ 3 := by
    calc
      _ = (B : ℝ) ^ 6 * A := by simp
      _ = (A * (B : ℝ) ^ 3) * (B : ℝ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAq (by positivity)
  refine (sum_le_sum (fun w _ => hbound w)).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  calc
    _ ≤ 729 * (q : ℝ) * (B : ℝ) ^ 3 + (8 * C) * (q : ℝ) * (B : ℝ) ^ 3 +
        D * (q : ℝ) * (B : ℝ) ^ 3 := add_le_add (add_le_add hdiag hsing) hmain
    _ = _ := by ring

lemma tupleCorrelation_eq_cube_rational {q B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (w : Fin 6 → Fin B) :
    let a := fun j => (shift B (w j) : ZMod q)
    tupleCorrelation (r := 3) χ w = ∑ x : ZMod q,
      rationalValue χ (splitCubic (a 0) (a 1) (a 2)) (splitCubic (a 3) (a 4) (a 5)) x := by
  intro a
  unfold tupleCorrelation complete_correlation
  apply sum_congr rfl
  intro x _
  have hs (z : ZMod q) : starRingEnd ℂ (χ z) = (χ⁻¹) z := MulChar.star_apply' χ z
  norm_num [Fin.prod_univ_succ, rationalValue, splitCubic, a, hs, mul_assoc]

private lemma cubeWronskian_splitCubic {p B : ℕ} (w : Fin 6 → Fin B) :
    let a := fun j => (shift B (w j) : ZMod (p ^ 3))
    let b := fun j => (shift B (w j) : ZMod p)
    cubeWronskian (splitCubic (a 0) (a 1) (a 2)) (splitCubic (a 3) (a 4) (a 5)) =
      wronskian (splitCubic (b 3) (b 4) (b 5)) (splitCubic (b 0) (b 1) (b 2)) := by
  simp [cubeWronskian, criticalWronskian, wronskian, splitCubic]
  ring

private lemma cube_tuple_bound {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 3)]
    (hp : 5 < p) (hB : B < p) (χ : DirichletCharacter ℂ (p ^ 3)) (hχ : χ.IsPrimitive)
    (w : Fin 6 → Fin B) :
    ‖tupleCorrelation (r := 3) χ w‖ ≤
      (if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (p : ℝ) ^ 3 else 0) +
      (if cubeTupleSingular p B w then 5 * (p : ℝ) ^ 2 else 0) + 5 * (p : ℝ) * Real.sqrt p := by
  let a := fun j => (shift B (w j) : ZMod (p ^ 3))
  let b := fun j => (shift B (w j) : ZMod p)
  let f := splitCubic (a 0) (a 1) (a 2)
  let g := splitCubic (a 3) (a 4) (a 5)
  let f₀ := splitCubic (b 0) (b 1) (b 2)
  let g₀ := splitCubic (b 3) (b 4) (b 5)
  have he : cubeWronskian f g = wronskian g₀ f₀ := cubeWronskian_splitCubic w
  have hdegree : (cubeWronskian f g).natDegree ≤ 5 := by
    rw [he]
    exact natDegree_cubic_wronskian_le b
  by_cases hsingle : ∃ i, ∀ j, j ≠ i → w j ≠ w i
  · have hnz : cubeWronskian f g ≠ 0 := by
      rw [he]
      obtain ⟨i, hi⟩ := hsingle
      exact wronskian_splitCubic_ne_zero (by omega) b (i := i)
        (fun j hj => fun h => hi j hj (shift_cast_injective hB.le h))
    rw [ite_eq_right (not_not_intro hsingle), zero_add, tupleCorrelation_eq_cube_rational]
    change ‖∑ x : ZMod (p ^ 3), rationalValue χ f g x‖ ≤ _
    by_cases hsing : cubeTupleSingular p B w
    · rw [ite_eq_left hsing]
      refine (norm_rational_prime_cube_le χ hχ f g hnz).trans ?_
      have hd : ((cubeWronskian f g).natDegree : ℝ) ≤ 5 := by exact_mod_cast hdegree
      exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hsing, zero_add]
      have hmap_f : f.map (lastLayerReduction p 2) = f₀ := by simp [f, f₀, a, b, splitCubic]
      have hmap_g : g.map (lastLayerReduction p 2) = g₀ := by simp [g, g₀, a, b, splitCubic]
      have hsimple (u : ZMod p) (hW : (cubeWronskian f g).eval u = 0)
          (hf : (f.map (lastLayerReduction p 2)).eval u ≠ 0)
          (hg : (g.map (lastLayerReduction p 2)).eval u ≠ 0) :
          (cubeWronskian f g).derivative.eval u ≠ 0 := by
        intro hD
        rw [he] at hW hD hnz
        rw [hmap_f] at hf
        rw [hmap_g] at hg
        exact hsing ⟨hnz, u, hf, hg, hW, hD⟩
      refine (norm_rational_prime_cube_le_of_simple (by omega) χ hχ f g hnz hsimple).trans ?_
      have hd : ((cubeWronskian f g).natDegree : ℝ) ≤ 5 := by exact_mod_cast hdegree
      gcongr
  · rw [ite_eq_left hsingle]
    exact (by simpa using tupleCorrelation_norm_le_q (r := 3) χ w :
      ‖tupleCorrelation (r := 3) χ w‖ ≤ (p : ℝ) ^ 3).trans (by
        have hnonneg : 0 ≤ if cubeTupleSingular p B w then 5 * (p : ℝ) ^ 2 else 0 := by
          split_ifs <;> positivity
        exact (le_add_of_nonneg_right hnonneg).trans (le_add_of_nonneg_right (by positivity)))

/-- The sum of the absolute sixth-order correlations at prime-cube conductor. -/
theorem sum_sixth_correlation_norm_prime_cube {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 3)]
    (χ : DirichletCharacter ℂ (p ^ 3)) (hχ : χ.IsPrimitive) (hB : B ^ 6 ≤ p ^ 3) :
    ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) χ w‖ ≤
      800 * (p : ℝ) ^ 3 * (B : ℝ) ^ 3 := by
  have hB2 : B ^ 2 ≤ p := by
    by_contra! h
    apply (not_lt_of_ge hB)
    simpa only [← pow_mul] using Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hp : 5 < p
  · have hBp : B < p := by
      by_contra! h
      have hpp := Nat.pow_le_pow_left h 2
      nlinarith
    have hdiag :
        (∑ w : Fin 6 → Fin B,
          if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (p : ℝ) ^ 3 else 0) ≤
          729 * (B : ℝ) ^ 3 * (p : ℝ) ^ 3 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_no_singleton_le 3 B (by decide)
    have hsing :
        (∑ w : Fin 6 → Fin B, if cubeTupleSingular p B w then 5 * (p : ℝ) ^ 2 else 0) ≤
          40 * (p : ℝ) ^ 3 * (B : ℝ) ^ 3 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : ((univ.filter (cubeTupleSingular p B)).card : ℝ) ≤ 8 * (B : ℝ) ^ 5 := by
        exact_mod_cast card_cubeTupleSingular_le hp hBp.le
      calc
        _ ≤ (8 * (B : ℝ) ^ 5) * (5 * (p : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (40 * (p : ℝ) ^ 2 * (B : ℝ) ^ 3) * (B : ℝ) ^ 2 := by ring
        _ ≤ (40 * (p : ℝ) ^ 2 * (B : ℝ) ^ 3) * (p : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB2) (by positivity)
        _ = _ := by ring
    have hmain :
        (∑ _w : Fin 6 → Fin B, 5 * (p : ℝ) * Real.sqrt p) ≤
          5 * (p : ℝ) ^ 3 * (B : ℝ) ^ 3 := by
      have hsq : (B : ℝ) ^ 2 ≤ (Real.sqrt p) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg p)]
        exact_mod_cast hB2
      have hb : (B : ℝ) ≤ Real.sqrt p :=
        (sq_le_sq₀ (Nat.cast_nonneg B) (Real.sqrt_nonneg _)).mp hsq
      have hb3 : (B : ℝ) ^ 3 ≤ (p : ℝ) * Real.sqrt p := by
        rw [pow_succ]
        exact mul_le_mul (by exact_mod_cast hB2) hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      calc
        _ = (B : ℝ) ^ 6 * (5 * (p : ℝ) * Real.sqrt p) := by simp
        _ = (5 * (p : ℝ) * Real.sqrt p * (B : ℝ) ^ 3) * (B : ℝ) ^ 3 := by ring
        _ ≤ (5 * (p : ℝ) * Real.sqrt p * (B : ℝ) ^ 3) * ((p : ℝ) * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left hb3 (by positivity)
        _ = _ := by
          have h := Real.sq_sqrt (Nat.cast_nonneg p)
          linear_combination (5 * (p : ℝ) ^ 2 * (B : ℝ) ^ 3) * h
    refine (sum_le_sum (fun w _ => cube_tuple_bound hp hBp χ hχ w)).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    linarith only [hdiag, hsing, hmain, show 0 ≤ (p : ℝ) ^ 3 * (B : ℝ) ^ 3 by positivity]
  · have hb : B ≤ 2 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 3 ≤ B by omega) 2
      norm_num at this
      omega
    calc
      _ ≤ ∑ _w : Fin 6 → Fin B, ((p ^ 3 : ℕ) : ℝ) :=
        sum_le_sum fun w _ => tupleCorrelation_norm_le_q (r := 3) χ w
      _ = (B : ℝ) ^ 6 * (p : ℝ) ^ 3 := by simp
      _ = (B : ℝ) ^ 3 * ((B : ℝ) ^ 3 * (p : ℝ) ^ 3) := by ring
      _ ≤ (B : ℝ) ^ 3 * ((2 : ℝ) ^ 3 * (p : ℝ) ^ 3) := by
        gcongr
        exact_mod_cast hb
      _ ≤ _ := by nlinarith only [show 0 ≤ (p : ℝ) ^ 3 * (B : ℝ) ^ 3 by positivity]

/-- The short sixth moment for a primitive character of prime-cube conductor. -/
theorem primitive_sixth_moment_prime_cube {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 3)]
    (χ : DirichletCharacter ℂ (p ^ 3)) (hχ : χ.IsPrimitive) (hB : B ^ 6 ≤ p ^ 3) :
    ∑ x : ZMod (p ^ 3), ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod (p ^ 3)))‖ ^ 6 ≤
      800 * (p : ℝ) ^ 3 * (B : ℝ) ^ 3 := by
  exact (moment_le_sum_correlation_norm (r := 3) χ).trans (sum_sixth_correlation_norm_prime_cube χ hχ hB)

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace GoldbachBurgessPrimePower

open Finset Polynomial

private theorem primePowerReduction_isUnit {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (z : ZMod (p ^ n)) (hz : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) z ≠ 0) :
    IsUnit z := by
  let _ : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out hn]
  rw [← ZMod.natCast_zmod_val z, map_natCast] at hz
  rw [ne_eq, ZMod.natCast_eq_zero_iff] at hz
  exact hz

/-- Two roots in the same residue class coincide when their reduction is simple. -/
theorem primePower_simpleRoot_unique {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (P : (ZMod (p ^ n))[X]) {x y : ZMod (p ^ n)}
    (hx : P.IsRoot x) (hy : P.IsRoot y)
    (hxy : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) x =
      ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) y)
    (hd : ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p) (P.derivative.eval y) ≠ 0) :
    x = y := by
  let E := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr hy : X - C y ∣ P)
  have he : P.derivative.eval y = Q.eval y := by
    simp [hQ, derivative_mul]
  have hQE : E (Q.eval x) ≠ 0 := by
    change E x = E y at hxy
    intro hz
    apply hd
    change E (P.derivative.eval y) = 0
    rw [he, ← eval_map_apply, ← hxy, eval_map_apply]
    exact hz
  have hunit := primePowerReduction_isUnit hn (Q.eval x) hQE
  have hz : (x - y) * Q.eval x = 0 := by
    simpa only [IsRoot, hQ, eval_mul, eval_sub, eval_X, eval_C] using hx
  apply sub_eq_zero.mp
  apply hunit.mul_left_inj.mp
  simpa only [zero_mul] using hz

private theorem primePower_wronskian_support {p a b : ℕ} [Fact p.Prime]
    (f g : (ZMod (p ^ (a + b)))[X]) (u : ZMod (p ^ (a + b)))
    (h : IsUnit (f.eval u) ∧ IsUnit (g.eval u) ∧ p ^ b ∣ (logarithmicSlope f g u).val) :
    let E := ZMod.castHom (Nat.pow_dvd_pow p (by omega : b ≤ a + b)) (ZMod (p ^ b))
    ((criticalWronskian f g).map E).IsRoot (E u) := by
  let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  intro E
  have hz : E (logarithmicSlope f g u) = 0 :=
    (zmod_castHom_eq_zero_iff_dvd_val (Nat.pow_dvd_pow p (by omega : b ≤ a + b)) _).mpr h.2.2
  rw [IsRoot, eval_map_apply, ← slope_mul_eval_eq_critical f g h.1 h.2.1, map_mul, map_mul,
    hz, zero_mul, zero_mul]

theorem sum_fiber_natCast {q m n : ℕ} [NeZero m] (hq : q = m * n)
    (S : Finset (ZMod m)) :
    (∑ i : Fin q, if ((i.val : ℕ) : ZMod m) ∈ S then (1 : ℝ) else 0) =
      (n : ℝ) * S.card := by
  classical
  have hcast (u : Fin m) (v : Fin n) : ((u.val + m * v.val : ℕ) : ZMod m) = u.val := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [sum_fin_digits_of_eq (hq.trans (mul_comm m n)) (fun i : ℕ => if (i : ZMod m) ∈ S then (1 : ℝ) else 0)]
  simp_rw [hcast, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  congr 1
  rw [cube_fin_sum m (fun i => if i ∈ S then (1 : ℝ) else 0), ← Finset.sum_filter]
  simp

theorem norm_rational_prime_power_le_of_cover {p a b m n : ℕ} [Fact p.Prime] [NeZero m]
    (hb : 0 < b) (hba : b ≤ a) (hq : p ^ a = m * n)
    (χ : DirichletCharacter ℂ (p ^ (a + b))) (hχ : χ.IsPrimitive)
    (f g : (ZMod (p ^ (a + b)))[X]) (S : Finset (ZMod m))
    (hcover : ∀ u : Fin (p ^ a), let x := (u.val : ZMod (p ^ (a + b)))
      IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ p ^ b ∣ (logarithmicSlope f g x).val →
        (u.val : ZMod m) ∈ S) :
    let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ (a + b)), rationalValue χ f g x‖ ≤
      (p : ℝ) ^ b * ((n : ℝ) * S.card) := by
  classical
  let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  dsimp only
  rw [sum_rationalValue_prime_power_digits Fact.out hb hba χ hχ,
    norm_mul, Complex.norm_natCast, Nat.cast_pow, ← sum_fiber_natCast hq S]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  split
  · rename_i h
    rw [ite_eq_left (hcover u h)]
    exact norm_rationalValue_le_one χ f g _
  · rw [norm_zero]
    split <;> norm_num

/-- A stationary residue must reduce to a root modulo the underlying prime. -/
theorem norm_rational_prime_power_le_roots {p a b : ℕ} [Fact p.Prime]
    (hb : 0 < b) (hba : b ≤ a)
    (χ : DirichletCharacter ℂ (p ^ (a + b))) (hχ : χ.IsPrimitive)
    (f g : (ZMod (p ^ (a + b)))[X])
    (E : ZMod (p ^ (a + b)) →+* ZMod p)
    (hP : (criticalWronskian f g).map E ≠ 0) :
    let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ (a + b)), rationalValue χ f g x‖ ≤
      ((criticalWronskian f g).map E).natDegree * (p : ℝ) ^ (a + b - 1) := by
  classical
  let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  dsimp only
  let P := (criticalWronskian f g).map E
  let hq : p ^ a = p * p ^ (a - 1) := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hbound := norm_rational_prime_power_le_of_cover hb hba hq χ hχ f g P.roots.toFinset
    (fun u h => by
      let F := ZMod.castHom (Nat.pow_dvd_pow p (by omega : b ≤ a + b)) (ZMod (p ^ b))
      let G := ZMod.castHom (dvd_pow_self p hb.ne') (ZMod p)
      have he : G.comp F = E := Subsingleton.elim _ _
      have hr := primePower_wronskian_support f g (u.val : ZMod (p ^ (a + b))) h
      change ((criticalWronskian f g).map F).eval (F (u.val : ZMod (p ^ (a + b)))) = 0 at hr
      have hz := congrArg G hr
      rw [← eval_map_apply, Polynomial.map_map, he, ← RingHom.comp_apply, he, map_natCast, map_zero] at hz
      exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hz))
  have hc : (P.roots.toFinset.card : ℝ) ≤ P.natDegree := by
    exact_mod_cast (Multiset.toFinset_card_le P.roots).trans P.card_roots'
  refine hbound.trans ?_
  rw [Nat.cast_pow]
  calc
    _ ≤ (p : ℝ) ^ b * ((p : ℝ) ^ (a - 1) * P.natDegree) := by gcongr
    _ = _ := by rw [← mul_assoc, ← pow_add, show b + (a - 1) = a + b - 1 by omega, mul_comm]

/-- A simple stationary residue has at most one lift to the stationary modulus. -/
theorem norm_rational_prime_power_le_simple_roots {p a b : ℕ} [Fact p.Prime]
    (hb : 0 < b) (hba : b ≤ a)
    (χ : DirichletCharacter ℂ (p ^ (a + b))) (hχ : χ.IsPrimitive)
    (f g : (ZMod (p ^ (a + b)))[X])
    (E : ZMod (p ^ (a + b)) →+* ZMod p)
    (hP : (criticalWronskian f g).map E ≠ 0)
    (hsimple : ∀ u : ZMod p, (f.map E).eval u ≠ 0 → (g.map E).eval u ≠ 0 →
      ((criticalWronskian f g).map E).IsRoot u →
      ¬ ((criticalWronskian f g).map E).derivative.IsRoot u) :
    let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ‖∑ x : ZMod (p ^ (a + b)), rationalValue χ f g x‖ ≤
      ((criticalWronskian f g).map E).natDegree * (p : ℝ) ^ a := by
  classical
  let _ : NeZero (p ^ (a + b)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ b) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  dsimp only
  let F := ZMod.castHom (Nat.pow_dvd_pow p (by omega : b ≤ a + b)) (ZMod (p ^ b))
  let G := ZMod.castHom (dvd_pow_self p hb.ne') (ZMod p)
  have he : G.comp F = E := Subsingleton.elim _ _
  let P := (criticalWronskian f g).map E
  let Q := (criticalWronskian f g).map F
  have hQP : Q.map G = P := by
    change ((criticalWronskian f g).map F).map G = _
    rw [Polynomial.map_map, he]
  let S := (univ : Finset (ZMod (p ^ b))).filter
    (fun u => Q.IsRoot u ∧ (f.map E).eval (G u) ≠ 0 ∧ (g.map E).eval (G u) ≠ 0)
  have hroot {u : ZMod (p ^ b)} (hu : Q.IsRoot u) : P.IsRoot (G u) := by
    rw [← hQP, IsRoot, eval_map_apply, show Q.eval u = 0 from hu, map_zero]
  have hc : S.card ≤ P.natDegree := by
    refine (card_le_card_of_injOn G (t := P.roots.toFinset) ?_ ?_).trans
      ((Multiset.toFinset_card_le P.roots).trans P.card_roots')
    · intro u hu
      exact Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (hroot (mem_filter.mp hu).2.1))
    · intro u hu v hv huv
      obtain ⟨_, hU, _, _⟩ := mem_filter.mp hu
      obtain ⟨_, hV, hf, hg⟩ := mem_filter.mp hv
      refine primePower_simpleRoot_unique hb Q hU hV huv ?_
      change G (Q.derivative.eval v) ≠ 0
      rw [← eval_map_apply, ← derivative_map, hQP]
      exact hsimple _ hf hg (hroot hV)
  have hq : p ^ a = p ^ b * p ^ (a - b) := by rw [← pow_add, show b + (a - b) = a by omega]
  have hbound := norm_rational_prime_power_le_of_cover hb hba hq χ hχ f g S
    (fun u h => by
      have huF : F (u.val : ZMod (p ^ (a + b))) = (u.val : ZMod (p ^ b)) := map_natCast _ _
      have hgF : G (u.val : ZMod (p ^ b)) = E (u.val : ZMod (p ^ (a + b))) := by
        rw [← huF, ← RingHom.comp_apply, he]
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · rw [← huF]
        exact primePower_wronskian_support f g (u.val : ZMod (p ^ (a + b))) h
      · rw [hgF, eval_map_apply, eval_map_apply]
        exact ⟨(h.1.map E).ne_zero, (h.2.1.map E).ne_zero⟩)
  refine hbound.trans ?_
  rw [Nat.cast_pow]
  have hc' : (S.card : ℝ) ≤ P.natDegree := by exact_mod_cast hc
  calc
    _ ≤ (p : ℝ) ^ b * ((p : ℝ) ^ (a - b) * P.natDegree) := by gcongr
    _ = _ := by rw [← mul_assoc, ← pow_add, show b + (a - b) = a by omega, mul_comm]

end GoldbachBurgessPrimePower

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower
open scoped Classical

noncomputable section

private theorem prime_power_tuple_bound_short {p a b B : ℕ} [Fact p.Prime]
    [NeZero (p ^ (a + b))] (hp : 5 < p) (hb : 0 < b) (hba : b ≤ a) (hB : B < p)
    (χ : DirichletCharacter ℂ (p ^ (a + b))) (hχ : χ.IsPrimitive) (w : Fin 6 → Fin B) :
    ‖tupleCorrelation (r := 3) χ w‖ ≤
      (if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (p : ℝ) ^ (a + b) else 0) +
      (if cubeTupleSingular p B w then 5 * (p : ℝ) ^ (a + b - 1) else 0) +
      5 * (p : ℝ) ^ a := by
  let E := ZMod.castHom (dvd_pow_self p (by omega : a + b ≠ 0)) (ZMod p)
  let c := fun j => (shift B (w j) : ZMod (p ^ (a + b)))
  let d := fun j => (shift B (w j) : ZMod p)
  let f := splitCubic (c 0) (c 1) (c 2)
  let g := splitCubic (c 3) (c 4) (c 5)
  let f₀ := splitCubic (d 0) (d 1) (d 2)
  let g₀ := splitCubic (d 3) (d 4) (d 5)
  have hmap_f : f.map E = f₀ := by simp [f, f₀, c, d, splitCubic]
  have hmap_g : g.map E = g₀ := by simp [g, g₀, c, d, splitCubic]
  have he : (criticalWronskian f g).map E = wronskian g₀ f₀ := by
    simp [criticalWronskian, wronskian, ← derivative_map, hmap_f, hmap_g, mul_comm]
  have hdegree : (((criticalWronskian f g).map E).natDegree : ℝ) ≤ 5 := by
    rw [he]
    exact_mod_cast natDegree_cubic_wronskian_le d
  by_cases hsingle : ∃ i, ∀ j, j ≠ i → w j ≠ w i
  · have hnz : (criticalWronskian f g).map E ≠ 0 := by
      rw [he]
      obtain ⟨i, hi⟩ := hsingle
      exact wronskian_splitCubic_ne_zero (by omega) d (i := i)
        (fun j hj h => hi j hj (shift_cast_injective hB.le h))
    rw [ite_eq_right (not_not_intro hsingle), zero_add, tupleCorrelation_eq_cube_rational]
    change ‖∑ x : ZMod (p ^ (a + b)), rationalValue χ f g x‖ ≤ _
    by_cases hsing : cubeTupleSingular p B w
    · rw [ite_eq_left hsing]
      exact (norm_rational_prime_power_le_roots hb hba χ hχ f g E hnz).trans
        ((mul_le_mul_of_nonneg_right hdegree (by positivity)).trans
          (le_add_of_nonneg_right (by positivity)))
    · rw [ite_eq_right hsing, zero_add]
      have hsimple (u : ZMod p) (hf : (f.map E).eval u ≠ 0)
          (hg : (g.map E).eval u ≠ 0) (hW : ((criticalWronskian f g).map E).IsRoot u) :
          ¬ ((criticalWronskian f g).map E).derivative.IsRoot u := by
        intro hD
        rw [he] at hW hD hnz
        rw [hmap_f] at hf
        rw [hmap_g] at hg
        exact hsing ⟨hnz, u, hf, hg, hW, hD⟩
      exact (norm_rational_prime_power_le_simple_roots hb hba χ hχ f g E hnz hsimple).trans
        (mul_le_mul_of_nonneg_right hdegree (by positivity))
  · rw [ite_eq_left hsingle]
    exact (by simpa using tupleCorrelation_norm_le_q (r := 3) χ w :
      ‖tupleCorrelation (r := 3) χ w‖ ≤ (p : ℝ) ^ (a + b)).trans (by
        have hnonneg : 0 ≤ if cubeTupleSingular p B w then 5 * (p : ℝ) ^ (a + b - 1) else 0 := by
          split_ifs <;> positivity
        exact (le_add_of_nonneg_right hnonneg).trans (le_add_of_nonneg_right (by positivity)))

/-- The absolute sixth-order correlation sum for a primitive character of conductor `p ^ (a + b)`
when the length is at most the square root of the underlying prime. -/
private theorem sum_sixth_correlation_norm_prime_power_short {p a b B : ℕ} [Fact p.Prime]
    [NeZero (p ^ (a + b))] (hb : 2 ≤ b) (hba : b ≤ a)
    (χ : DirichletCharacter ℂ (p ^ (a + b))) (hχ : χ.IsPrimitive) (hB : B ^ 2 ≤ p) :
    ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) χ w‖ ≤
      800 * (p : ℝ) ^ (a + b) * (B : ℝ) ^ 3 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hp : 5 < p
  · have hBp : B < p := by
      by_contra! h
      have hpp := Nat.pow_le_pow_left h 2
      nlinarith
    have hdiag :
        (∑ w : Fin 6 → Fin B,
          if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (p : ℝ) ^ (a + b) else 0) ≤
          729 * (B : ℝ) ^ 3 * (p : ℝ) ^ (a + b) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast card_no_singleton_le 3 B (by decide)
    have hsing :
        (∑ w : Fin 6 → Fin B, if cubeTupleSingular p B w then 5 * (p : ℝ) ^ (a + b - 1) else 0) ≤
          40 * (p : ℝ) ^ (a + b) * (B : ℝ) ^ 3 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have hc : ((univ.filter (cubeTupleSingular p B)).card : ℝ) ≤ 8 * (B : ℝ) ^ 5 := by
        exact_mod_cast card_cubeTupleSingular_le hp hBp.le
      have hpow : (p : ℝ) ^ (a + b - 1) * p = (p : ℝ) ^ (a + b) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a + b)]
      calc
        _ ≤ (8 * (B : ℝ) ^ 5) * (5 * (p : ℝ) ^ (a + b - 1)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = (40 * (p : ℝ) ^ (a + b - 1) * (B : ℝ) ^ 3) * (B : ℝ) ^ 2 := by ring
        _ ≤ (40 * (p : ℝ) ^ (a + b - 1) * (B : ℝ) ^ 3) * (p : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (by positivity)
        _ = _ := by rw [← hpow]; ring
    have hmain :
        (∑ _w : Fin 6 → Fin B, 5 * (p : ℝ) ^ a) ≤
          5 * (p : ℝ) ^ (a + b) * (B : ℝ) ^ 3 := by
      have hb3 : (B : ℝ) ^ 3 ≤ (p : ℝ) ^ b := by
        have hB2 : (B : ℝ) ^ 2 ≤ p := by exact_mod_cast hB
        have hBp' : (B : ℝ) ≤ p := by exact_mod_cast hBp.le
        calc
          _ ≤ (p : ℝ) * (p : ℝ) := by
            rw [pow_succ]
            exact mul_le_mul hB2 hBp' (by positivity) (by positivity)
          _ = (p : ℝ) ^ 2 := (pow_two _).symm
          _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ p by omega)) hb
      calc
        _ = (B : ℝ) ^ 6 * (5 * (p : ℝ) ^ a) := by simp
        _ = (5 * (p : ℝ) ^ a * (B : ℝ) ^ 3) * (B : ℝ) ^ 3 := by ring
        _ ≤ (5 * (p : ℝ) ^ a * (B : ℝ) ^ 3) * (p : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left hb3 (by positivity)
        _ = _ := by rw [pow_add]; ring
    refine (sum_le_sum (fun w _ => prime_power_tuple_bound_short hp (by omega) hba hBp χ hχ w)).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    nlinarith only [hdiag, hsing, hmain, show 0 ≤ (p : ℝ) ^ (a + b) * (B : ℝ) ^ 3 by positivity]
  · have hBsmall : B ≤ 2 := by
      by_contra! h
      have := Nat.pow_le_pow_left (show 3 ≤ B by omega) 2
      norm_num at this
      omega
    calc
      _ ≤ ∑ _w : Fin 6 → Fin B, ((p ^ (a + b) : ℕ) : ℝ) :=
        sum_le_sum fun w _ => tupleCorrelation_norm_le_q (r := 3) χ w
      _ = (B : ℝ) ^ 6 * (p : ℝ) ^ (a + b) := by simp
      _ = (B : ℝ) ^ 3 * ((B : ℝ) ^ 3 * (p : ℝ) ^ (a + b)) := by ring
      _ ≤ (B : ℝ) ^ 3 * ((2 : ℝ) ^ 3 * (p : ℝ) ^ (a + b)) := by
        gcongr
        exact_mod_cast hBsmall
      _ ≤ _ := by nlinarith only [show 0 ≤ (p : ℝ) ^ (a + b) * (B : ℝ) ^ 3 by positivity]

/-- The sum of absolute sixth-order correlations at a higher prime power for lengths `B ^ 2 ≤ p`. -/
theorem sum_sixth_correlation_norm_prime_power_of_sq_le {p n B : ℕ} [Fact p.Prime]
    [NeZero (p ^ n)] (hn : 4 ≤ n) (χ : DirichletCharacter ℂ (p ^ n))
    (hχ : χ.IsPrimitive) (hB : B ^ 2 ≤ p) :
    ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) χ w‖ ≤
      800 * (p : ℝ) ^ n * (B : ℝ) ^ 3 := by
  obtain ⟨a, b, hab, hb, hba⟩ : ∃ a b : ℕ, n = a + b ∧ 2 ≤ b ∧ b ≤ a := by
    exact ⟨n - n / 2, n / 2, by omega, by omega, by omega⟩
  subst n
  exact sum_sixth_correlation_norm_prime_power_short hb hba χ hχ hB


/-- The sixth moment at a higher prime power for lengths `B ^ 2 ≤ p`. -/
theorem primitive_sixth_moment_prime_power_of_sq_le {p n B : ℕ} [Fact p.Prime]
    [NeZero (p ^ n)] (hn : 4 ≤ n) (χ : DirichletCharacter ℂ (p ^ n))
    (hχ : χ.IsPrimitive) (hB : B ^ 2 ≤ p) :
    ∑ x : ZMod (p ^ n), ‖∑ v ∈ Icc 1 B, χ (x + (v : ZMod (p ^ n)))‖ ^ 6 ≤
      800 * (p : ℝ) ^ n * (B : ℝ) ^ 3 := by
  exact (moment_le_sum_correlation_norm (r := 3) χ).trans
    (sum_sixth_correlation_norm_prime_power_of_sq_le hn χ hχ hB)

end

noncomputable section

private lemma fifth_tuple_bound {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 5)]
    (hp : 5 < p) (hB : B < p) (χ : DirichletCharacter ℂ (p ^ 5)) (hχ : χ.IsPrimitive)
    (w : Fin 6 → Fin B) :
    ‖tupleCorrelation (r := 3) χ w‖ ≤
      (if ¬∃ i, ∀ j, j ≠ i → w j ≠ w i then (p : ℝ) ^ 5 else 0) +
      (if cubeTupleSingular p B w then 10 * (p : ℝ) ^ 3 else 0) + 5 * (p : ℝ) ^ 2 * Real.sqrt p := by
  let a := fun j => (shift B (w j) : ZMod (p ^ 5))
  let b := fun j => (shift B (w j) : ZMod p)
  let f := splitCubic (a 0) (a 1) (a 2)
  let g := splitCubic (a 3) (a 4) (a 5)
  let f₀ := splitCubic (b 0) (b 1) (b 2)
  let g₀ := splitCubic (b 3) (b 4) (b 5)
  let E := lastLayerReduction p 4
  let P := (criticalWronskian f g).map E
  have hmap_f : f.map E = f₀ := by simp [f, f₀, a, b, splitCubic, E]
  have hmap_g : g.map E = g₀ := by simp [g, g₀, a, b, splitCubic, E]
  have he : P = wronskian g₀ f₀ := by
    simp only [P, criticalWronskian, wronskian, Polynomial.map_sub, Polynomial.map_mul,
      ← derivative_map, hmap_f, hmap_g]
    ring
  have hdegree : (P.natDegree : ℝ) ≤ 5 := by
    rw [he]
    exact_mod_cast natDegree_cubic_wronskian_le b
  by_cases hsingle : ∃ i, ∀ j, j ≠ i → w j ≠ w i
  · have hnz : P ≠ 0 := by
      rw [he]
      obtain ⟨i, hi⟩ := hsingle
      exact wronskian_splitCubic_ne_zero (by omega) b (i := i)
        (fun j hj => fun h => hi j hj (shift_cast_injective hB.le h))
    have hSing (x : ZMod p) (hx : P.eval x = 0) (hf : (f.map E).eval x ≠ 0)
        (hg : (g.map E).eval x ≠ 0) (hd : P.derivative.eval x = 0) : cubeTupleSingular p B w := by
      rw [he] at hx hd hnz
      rw [hmap_f] at hf
      rw [hmap_g] at hg
      exact ⟨hnz, x, hf, hg, hx, hd⟩
    let _ : Fact (1 < p ^ 5) := ⟨by
      simpa only [one_pow] using Nat.pow_lt_pow_left (show 1 < p by omega) (by decide : 5 ≠ 0)⟩
    have hf : f.natDegree ≤ 3 := by dsimp only [f]; rw [natDegree_splitCubic]
    have hg : g.natDegree ≤ 3 := by dsimp only [g]; rw [natDegree_splitCubic]
    rw [ite_eq_right (not_not_intro hsingle), zero_add, tupleCorrelation_eq_cube_rational]
    change ‖∑ x : ZMod (p ^ 5), rationalValue χ f g x‖ ≤ _
    have hlocal := norm_rational_prime_fifth_le hp χ hχ f g hf hg hnz hSing
    change _ ≤ (P.natDegree : ℝ) * (p : ℝ) ^ 2 *
      (if cubeTupleSingular p B w then 2 * (p : ℝ) else Real.sqrt p) at hlocal
    refine hlocal.trans ?_
    by_cases hsing : cubeTupleSingular p B w
    · simp only [ite_eq_left hsing]
      calc
        _ ≤ 5 * (p : ℝ) ^ 2 * (2 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdegree (by positivity)) (by positivity)
        _ = 10 * (p : ℝ) ^ 3 := by ring
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · simp only [ite_eq_right hsing, zero_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdegree (by positivity)) (by positivity)
  · rw [ite_eq_left hsingle]
    exact (by simpa using tupleCorrelation_norm_le_q (r := 3) χ w :
      ‖tupleCorrelation (r := 3) χ w‖ ≤ (p : ℝ) ^ 5).trans (by
        have hnonneg : 0 ≤ if cubeTupleSingular p B w then 10 * (p : ℝ) ^ 3 else 0 := by
          split_ifs <;> positivity
        exact (le_add_of_nonneg_right hnonneg).trans (le_add_of_nonneg_right (by positivity)))

theorem sum_sixth_correlation_norm_prime_fifth {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 5)]
    (χ : DirichletCharacter ℂ (p ^ 5)) (hχ : χ.IsPrimitive) (hB : B ^ 6 ≤ p ^ 5) :
    ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) χ w‖ ≤
      900 * (p : ℝ) ^ 5 * (B : ℝ) ^ 3 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hBp : B < p := by
    by_contra! h
    exact (not_lt_of_ge (hB.trans' (Nat.pow_le_pow_left h 6)))
      (Nat.pow_lt_pow_right hp1 (by decide : 5 < 6))
  by_cases hp : 5 < p
  · have hsing : 10 * (p : ℝ) ^ 3 * (B : ℝ) ^ 2 ≤ 10 * (p : ℝ) ^ 5 := by
      have hB2 : (B : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hBp.le) 2
      calc
        _ ≤ 10 * (p : ℝ) ^ 3 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hB2 (by positivity)
        _ = _ := by ring
    have hsq := Real.sq_sqrt (Nat.cast_nonneg p)
    have hb3 : (B : ℝ) ^ 3 ≤ (p : ℝ) ^ 2 * Real.sqrt p := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      calc
        ((B : ℝ) ^ 3) ^ 2 = (B : ℝ) ^ 6 := by ring
        _ ≤ (p : ℝ) ^ 5 := by exact_mod_cast hB
        _ = ((p : ℝ) ^ 2 * Real.sqrt p) ^ 2 := by
          linear_combination -(p : ℝ) ^ 4 * hsq
    have hmain : 5 * (p : ℝ) ^ 2 * Real.sqrt p * (B : ℝ) ^ 3 ≤ 5 * (p : ℝ) ^ 5 := by
      calc
        _ ≤ 5 * (p : ℝ) ^ 2 * Real.sqrt p * ((p : ℝ) ^ 2 * Real.sqrt p) :=
          mul_le_mul_of_nonneg_left hb3 (by positivity)
        _ = _ := by linear_combination (5 * (p : ℝ) ^ 4) * hsq
    have hsum := sum_sixth_correlation_norm_of_tuple_bound hp hBp.le χ (C := 10) (D := 5)
      (S := 10 * (p : ℝ) ^ 3) (A := 5 * (p : ℝ) ^ 2 * Real.sqrt p)
      (by positivity) (by positivity)
      (by simpa only [Nat.cast_pow] using hsing) (by simpa only [Nat.cast_pow] using hmain)
      (fun w => by simpa only [Nat.cast_pow] using fifth_tuple_bound hp hBp χ hχ w)
    refine hsum.trans ?_
    norm_num [Nat.cast_pow]
    gcongr
    norm_num
  · have hb : B ≤ 5 := by omega
    calc
      _ ≤ ∑ _w : Fin 6 → Fin B, ((p ^ 5 : ℕ) : ℝ) :=
        sum_le_sum fun w _ => tupleCorrelation_norm_le_q (r := 3) χ w
      _ = (B : ℝ) ^ 6 * (p : ℝ) ^ 5 := by simp
      _ = (B : ℝ) ^ 3 * ((B : ℝ) ^ 3 * (p : ℝ) ^ 5) := by ring
      _ ≤ (B : ℝ) ^ 3 * ((5 : ℝ) ^ 3 * (p : ℝ) ^ 5) := by
        gcongr
        exact_mod_cast hb
      _ ≤ _ := by nlinarith only [show 0 ≤ (p : ℝ) ^ 5 * (B : ℝ) ^ 3 by positivity]

/-- The sixth moment at prime-fifth-power conductor throughout the Burgess range. -/
theorem primitive_sixth_moment_prime_fifth {p B : ℕ} [Fact p.Prime] [NeZero (p ^ 5)]
    (χ : DirichletCharacter ℂ (p ^ 5)) (hχ : χ.IsPrimitive) (hB : B ^ 6 ≤ p ^ 5) :
    ∑ x : ZMod (p ^ 5), ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod (p ^ 5)))‖ ^ 6 ≤
      900 * (p : ℝ) ^ 5 * (B : ℝ) ^ 3 :=
  (moment_le_sum_correlation_norm (r := 3) χ).trans (sum_sixth_correlation_norm_prime_fifth χ hχ hB)

end

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset

/-- A sixth-correlation bound at one coprime factor transfers to the full
modulus, with the other factor contributing its trivial bound. -/
theorem sixth_moment_le_of_coprime_factor {m n B : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (χ : DirichletCharacter ℂ (m * n)) (hχ : χ.IsPrimitive)
    (K : ℝ) (hlocal : ∀ ψ : DirichletCharacter ℂ m, ψ.IsPrimitive →
      ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) ψ w‖ ≤ K) :
    ∑ x : ZMod (m * n), ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod (m * n)))‖ ^ 6 ≤ K * n := by
  obtain ⟨hl, _⟩ := crt_factors_primitive hcop hχ
  refine (moment_le_sum_correlation_norm (r := 3) χ).trans ?_
  calc
    _ ≤ ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) (crtLeft hcop χ) w‖ * n := by
      apply sum_le_sum
      intro w _
      have he : ‖tupleCorrelation (r := 3) χ w‖ =
          ‖tupleCorrelation (r := 3) (crtLeft hcop χ) w‖ *
          ‖tupleCorrelation (r := 3) (crtRight hcop χ) w‖ :=
        complete_correlation_crt hcop χ (fun j => shift B (w j)) (fun j => decide (3 ≤ j.val))
      rw [he]
      exact mul_le_mul_of_nonneg_left (tupleCorrelation_norm_le_q _ _) (norm_nonneg _)
    _ = (∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) (crtLeft hcop χ) w‖) * n :=
      (sum_mul _ _ _).symm
    _ ≤ K * n := mul_le_mul_of_nonneg_right (hlocal _ hl) (Nat.cast_nonneg _)

/-- A prime-power factor of exponent at least three controls the sixth moment
when the interval length is at most the square root of that prime. -/
theorem primitive_sixth_moment_of_short_coprime_prime_power {p k n B : ℕ}
    [Fact p.Prime] [NeZero n] (hk : 3 ≤ k) (hcop : (p ^ k).Coprime n)
    (χ : DirichletCharacter ℂ (p ^ k * n)) (hχ : χ.IsPrimitive) (hB : B ^ 2 ≤ p) :
    ∑ x : ZMod (p ^ k * n), ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod (p ^ k * n)))‖ ^ 6 ≤
      800 * ((p ^ k * n : ℕ) : ℝ) * (B : ℝ) ^ 3 := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hlocal (ψ : DirichletCharacter ℂ (p ^ k)) (hψ : ψ.IsPrimitive) :
      ∑ w : Fin 6 → Fin B, ‖tupleCorrelation (r := 3) ψ w‖ ≤
        800 * (p : ℝ) ^ k * (B : ℝ) ^ 3 := by
    by_cases h : k = 3
    · subst k
      exact sum_sixth_correlation_norm_prime_cube ψ hψ
        (by simpa only [← pow_mul] using Nat.pow_le_pow_left hB 3)
    · exact sum_sixth_correlation_norm_prime_power_of_sq_le (by omega) ψ hψ hB
  exact (sixth_moment_le_of_coprime_factor hcop χ hχ _ hlocal).trans (by
    rw [Nat.cast_mul, Nat.cast_pow]
    ring_nf
    rfl)

end Conjectures.Goldbach.PetrowYoungBurgessAux
