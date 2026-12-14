import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Bilinear
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticRationalMean
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.SieveLibrary01

section
namespace KawadaWooley.QuinticFengLiu
open Finset QuinticRootFiber
noncomputable section
open scoped Classical

/-- A multiplicatively twisted complete fifth-power sum on units. -/
def twisted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) :=
  ∑ u : (ZMod q)ˣ,χ (u:ZMod q)*ZMod.stdAddChar (a*(u:ZMod q)^5)

private theorem orbit_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) (v : (ZMod q)ˣ) :
    ‖twisted χ (a*(v:ZMod q)^5)‖=‖twisted χ a‖ := by
  have he : χ (v:ZMod q)*twisted χ (a*(v:ZMod q)^5)=twisted χ a := by
    unfold twisted
    rw [mul_sum]
    calc _ = ∑ u : (ZMod q)ˣ, χ ((v*u:(ZMod q)ˣ):ZMod q)*ZMod.stdAddChar (a*((v*u:(ZMod q)ˣ):ZMod q)^5) := by
               apply sum_congr rfl fun u _ => ?_
               simp only [Units.val_mul,map_mul,mul_pow,mul_assoc]
         _ = _ := Equiv.sum_comp (Equiv.mulLeft v) (fun u : (ZMod q)ˣ => χ (u:ZMod q)*ZMod.stdAddChar (a*(u:ZMod q)^5))
  simpa only [norm_mul,DirichletCharacter.unit_norm_eq_one,one_mul] using congrArg norm he

private theorem orbit_fiber {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (b : ZMod q) :
    (univ.filter (fun x : (ZMod q)ˣ => (a:ZMod q)*(x:ZMod q)^5=b)).card≤(fifthRoots (ZMod q)ˣ).card := by
  by_cases hb : ∃ y : (ZMod q)ˣ, (a:ZMod q)*(y:ZMod q)^5=b
  · obtain ⟨y,rfl⟩ := hb
    calc _ ≤ (univ.filter (fun x : (ZMod q)ˣ => x^5=y^5)).card := ?_
         _ ≤ _ := by convert fiber_card_le_fifth_roots y using 2; ext x; simp
    apply card_le_card
    intro x hx
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    apply Units.ext
    exact a.isUnit.mul_right_injective (mem_filter.mp hx).2
  · have he : univ.filter (fun x : (ZMod q)ˣ => (a:ZMod q)*(x:ZMod q)^5=b)=∅ :=
      eq_empty_iff_forall_notMem.mpr fun x h => hb ⟨x,(mem_filter.mp h).2⟩
    rw [he,card_empty]
    exact Nat.zero_le _

/-- At every unit frequency the complete twisted coefficient is at most
the fifth-power kernel size times the square root of the modulus. -/
theorem twisted_gauss {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    ‖twisted χ (a:ZMod q)‖≤((fifthRoots (ZMod q)ˣ).card:ℝ)*Real.sqrt q := by
  let R : ℝ := (fifthRoots (ZMod q)ˣ).card
  let G : ℝ := Fintype.card (ZMod q)ˣ
  let π (u : (ZMod q)ˣ) := (a:ZMod q)*(u:ZMod q)^5
  have hR : 0≤R := Nat.cast_nonneg _
  have hG : 0<G := Nat.cast_pos.mpr Fintype.card_pos
  have he := QuarticRationalMean.orthogonality_bound (q:=q) (univ : Finset (ZMod q)ˣ)
    (fun u => (u:ZMod q)^5) (fun u => χ (u:ZMod q)) (fun u _ => (χ.unit_norm_eq_one u).le)
  have htotal : (∑ b : ZMod q,‖twisted χ b‖^2)≤(q:ℝ)*(G*R) := by
    apply he.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    calc _ ≤ ∑ _u : (ZMod q)ˣ,R := by
              apply sum_le_sum fun u _ => ?_
              unfold R
              apply Nat.cast_le.mpr
              simpa only [Units.val_one,one_mul] using orbit_fiber (1:(ZMod q)ˣ) ((u:ZMod q)^5)
         _ = _ := by simp [G]
  have hfib : (∑ u : (ZMod q)ˣ,‖twisted χ (π u)‖^2) ≤ R*∑ b : ZMod q,‖twisted χ b‖^2 := by
    rw [mul_sum]
    calc _ = ∑ b : ZMod q, ∑ u ∈ univ.filter (fun x => π x=b),‖twisted χ (π u)‖^2 :=
              (sum_fiberwise_of_maps_to (fun u _ => mem_univ (π u)) _).symm
         _ ≤ _ := by
           apply sum_le_sum fun b _ => ?_
           calc _ = ∑ _u ∈ univ.filter (fun x => π x=b),‖twisted χ b‖^2 :=
                     sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2]
                _ = ((univ.filter (fun x => π x=b)).card:ℝ)*‖twisted χ b‖^2 := by simp
                _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold R;apply Nat.cast_le.mpr;exact orbit_fiber a b) (sq_nonneg _)
  have horbit (u : (ZMod q)ˣ) : ‖twisted χ (π u)‖=‖twisted χ (a:ZMod q)‖ := orbit_norm χ a u
  simp only [horbit,sum_const,card_univ,nsmul_eq_mul] at hfib
  have hs := hfib.trans (mul_le_mul_of_nonneg_left htotal hR)
  have hs' : ‖twisted χ (a:ZMod q)‖^2≤(R*Real.sqrt (q:ℝ))^2 := by
    apply le_of_mul_le_mul_left (a:=G) _ hG
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    change G*‖twisted χ (a:ZMod q)‖^2 ≤ _ at hs
    nlinarith only [hs]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (Real.sqrt_nonneg _))).mp hs'

/-- The divisor form of the complete coefficient estimate in Ren's (3.8). -/
theorem twisted_gauss_divisor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : (ZMod q)ˣ) :
    ‖twisted χ (a:ZMod q)‖≤((q.divisors.card:ℝ)^5)*Real.sqrt q := by
  exact (twisted_gauss χ a).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast fifth_roots_le_divisors q)
    (Real.sqrt_nonneg _))

end
end KawadaWooley.QuinticFengLiu
end

section
namespace KawadaWooley.QuinticFengLiu
open Finset
noncomputable section
open scoped Classical

private theorem inverse_at_unit {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    χ⁻¹ (u:ZMod q)=χ ((u:ZMod q)⁻¹) := by
  rw [MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]

/-- Exact multiplicative Fourier expansion of the quintic phase on every
reduced residue, allowing all imprimitive characters of the same modulus. -/
theorem quintic_character_expansion {q : ℕ} [NeZero q] (a : ZMod q) (x : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q,twisted χ⁻¹ a*χ (x:ZMod q)) =
      (q.totient:ℂ)*ZMod.stdAddChar (a*(x:ZMod q)^5) := by
  unfold twisted
  simp_rw [sum_mul,inverse_at_unit]
  rw [sum_comm]
  calc _ = ∑ u : (ZMod q)ˣ,(∑ χ : DirichletCharacter ℂ q,χ ((u:ZMod q)⁻¹)*χ (x:ZMod q))*ZMod.stdAddChar (a*(u:ZMod q)^5) := by
             refine sum_congr rfl fun u _ => ?_
             rw [sum_mul]
             exact sum_congr rfl fun _ _ => by ring
       _ = _ := by
         simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq (R:=ℂ) (Units.isUnit _) _,Units.val_inj]
         simp [ite_mul]

/-- Multiplicative transfer of a weighted, unit-supported additive sum to
the first moment of the Dirichlet twists. -/
theorem quintic_character_transfer {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (x : ι → (ZMod q)ˣ) :
    (q.totient:ℝ)*‖∑ i∈s,c i*ZMod.stdAddChar ((a:ZMod q)*(x i:ZMod q)^5)‖ ≤
      (q.divisors.card:ℝ)^5*Real.sqrt q*(∑ χ : DirichletCharacter ℂ q,‖∑ i∈s,c i*χ (x i:ZMod q)‖) := by
  have he : (q.totient:ℂ)*(∑ i∈s,c i*ZMod.stdAddChar ((a:ZMod q)*(x i:ZMod q)^5)) =
      ∑ χ : DirichletCharacter ℂ q,twisted χ⁻¹ (a:ZMod q)*(∑ i∈s,c i*χ (x i:ZMod q)) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    calc _ = c i*((q.totient:ℂ)*ZMod.stdAddChar ((a:ZMod q)*(x i:ZMod q)^5)) := by ring
         _ = _ := by
           rw [←quintic_character_expansion (a:ZMod q) (x i),mul_sum]
           exact sum_congr rfl fun _ _ => by ring
  rw [←Complex.norm_natCast q.totient,←norm_mul,he,mul_sum]
  apply (norm_sum_le ..).trans
  apply sum_le_sum fun χ _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (twisted_gauss_divisor χ⁻¹ a) (norm_nonneg _)

/-- The inverse totient introduces at most one further divisor factor in
the usual square-root normalization of the completed multiplicative sum. -/
theorem character_normalization {q : ℕ} [NeZero q] :
    ((q.divisors.card:ℝ)^5*Real.sqrt q)/(q.totient:ℝ) ≤ (q.divisors.card:ℝ)^6/Real.sqrt q := by
  have hq := Nat.pos_of_ne_zero (NeZero.ne q)
  have hr : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0<(q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hh := MathlibNt.SieveTheory.LiLiuPrereqWF.PrimeSquareMass.inv_totient_le_divisor_sum q hq
  simp only [sum_const,nsmul_eq_mul] at hh
  rw [←div_eq_mul_inv,←one_div] at hh
  have hh' := (div_le_div_iff₀ hφ hr).mp hh
  apply (div_le_div_iff₀ hφ (Real.sqrt_pos.mpr hr)).mpr
  calc _ = (q.divisors.card:ℝ)^5*q := by rw [mul_assoc,Real.mul_self_sqrt hr.le]
       _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hh' (show 0≤(q.divisors.card:ℝ)^5 by positivity)]

end
end KawadaWooley.QuinticFengLiu
end
