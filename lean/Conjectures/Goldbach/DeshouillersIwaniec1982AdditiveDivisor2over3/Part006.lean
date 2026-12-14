import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part005
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part001

section
namespace DiAdditiveResearch
open Set MeasureTheory Complex HeathBrown1979
noncomputable section

set_option maxHeartbeats 700000 in
theorem weighted_linear_boundary {a b q : ℝ} (hq : 0 < q) (k : ℤ) (U : ℝ → ℂ)
    (hs : ContDiff ℝ 1 U) (ha : U a = 0) (hb : U b = 0) :
    ((2*(Real.pi:ℂ)*Complex.I*k)/(q:ℂ))*
        (∫ x in a..b, U x*eC (-((k:ℝ)*x/q))) =
    ∫ x in a..b, deriv U x*eC (-((k:ℝ)*x/q)) := by
  let L : ℂ := (2*(Real.pi:ℂ)*Complex.I*k)/(q:ℂ)
  let E (x : ℝ) : ℂ := eC (-((k:ℝ)*x/q))
  have heq : E = fun x : ℝ => Complex.exp (-L*(x:ℂ)) := by
    funext x; dsimp [L,E,eC]; congr 1; push_cast; ring
  have hder (x : ℝ) : HasDerivAt E ((-L)*E x) x := by
    rw [heq]
    convert ((Complex.ofRealCLM.hasDerivAt.const_mul (-L)).cexp) using 1 <;> simp <;> ring
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun x => (hder x).continuousAt
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x (_ : x ∈ uIcc a b) => ((hs.differentiable (by norm_num) x).hasDerivAt).hasDerivWithinAt)
    (fun x (_ : x ∈ uIcc a b) => (hder x).hasDerivWithinAt)
    ((hs.continuous_deriv (by norm_num)).intervalIntegrable a b)
    ((continuous_const.mul hEc).intervalIntegrable a b)
  rw [ha,hb,zero_mul,zero_mul,sub_zero,zero_sub] at hparts
  have he : (∫ x in a..b,U x*(-L*E x)) = -L*(∫ x in a..b,U x*E x) := by
    rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
    intro x _; ring
  rw [he] at hparts
  change L*(∫ x in a..b,U x*E x) = ∫ x in a..b,deriv U x*E x
  linear_combination -hparts

open private HeathBrown1979.wmKernel_smooth from Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorWeilMain in
set_option maxHeartbeats 700000 in
/-- For any fixed shift and every primitive divisor pair the modulus density
cancels on differentiating the longitudinal weight. No comparison of a and r
or numerical approximation is required. -/
theorem nonzero_progression_boundary {h g a r : ℕ} (hg : g ∣ h) (hc : r.Coprime a)
    (hg0 : 0 < g) (ha : 0 < a) (hr : 0 < r) {M : ℝ} (hM : 0 < M) (γ : ℝ)
    (W : ℝ → ℂ) (hW : ContDiff ℝ 2 W) (hs : ∀ x, x ∉ Icc (M/2) (4*M) → W x = 0)
    (hWL : W (M/2) = 0) (hWR : W (4*M) = 0) (k : ℤ) (hk : k ≠ 0) :
    ((weilAPModulus g a r:ℕ):ℂ)⁻¹ * weilAPFourierTerm h g a r M γ W k =
    (eC (-(k:ℝ)*((h/g:ℕ):ℝ)*((r:ZMod a)⁻¹).val/a) / (2*(Real.pi:ℂ)*Complex.I*k))*
    ∫ x in (M/2)..(4*M), deriv (weilAPKernel W γ h g a r) x * eC (-((k:ℝ)*x/weilAPModulus g a r)) := by
  have hq : 0 < ((weilAPModulus g a r:ℕ):ℝ) := by unfold weilAPModulus; positivity
  have he := weighted_linear_boundary (a:=M/2) (b:=4*M) hq k (weilAPKernel W γ h g a r)
    ((HeathBrown1979.wmKernel_smooth hM hg0 ha hr hW hs).of_le (by norm_num))
    (by simp [weilAPKernel,hWL]) (by simp [weilAPKernel,hWR])
  rw [weilAPFourierTerm_left_invVal hg hc hg0 ha hr,← he]
  push_cast
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp [hπ,hk',Complex.I_ne_zero]
  <;> ring
end
end DiAdditiveResearch
end

section
namespace DiAdditiveResearch.Arithmetic
open Set HeathBrown1979 Complex
noncomputable section
-- The multiple-counting argument is adapted from HeathBrown1979.sum_sqrt_gcd_le (Apache-2.0).
lemma sum_gcd_le (q L : ℕ) (hq : 1 ≤ q) :
    ∑ l ∈ Finset.Icc 1 L, (Nat.gcd l q : ℝ) ≤
      (L : ℝ) * ((Nat.divisors q).card : ℝ) := by
  have hpt : ∀ l ∈ Finset.Icc 1 L,
      (Nat.gcd l q : ℝ) ≤ ∑ d ∈ q.divisors, if d ∣ l then (d : ℝ) else 0 := by
    intro l _
    have hmem : Nat.gcd l q ∈ q.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right l q, by omega⟩
    have hdvd : Nat.gcd l q ∣ l := Nat.gcd_dvd_left l q
    have hle := Finset.single_le_sum (f := fun d => if d ∣ l then (d : ℝ) else 0)
      (fun d _ => by split_ifs <;> positivity) hmem
    simpa [hdvd] using hle
  calc ∑ l ∈ Finset.Icc 1 L, (Nat.gcd l q : ℝ)
      ≤ ∑ l ∈ Finset.Icc 1 L, ∑ d ∈ q.divisors, if d ∣ l then (d : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ = ∑ d ∈ q.divisors, ∑ l ∈ Finset.Icc 1 L, if d ∣ l then (d : ℝ) else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _d ∈ q.divisors, (L : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.Icc 1 L).filter (fun l => d ∣ l)).card ≤ L / d := by
          have hsub : ((Finset.Icc 1 L).filter (fun l => d ∣ l)) ⊆
              (Finset.Icc 1 (L / d)).image (fun k => k * d) := by
            intro l hl
            rw [Finset.mem_filter, Finset.mem_Icc] at hl
            rw [Finset.mem_image]
            refine ⟨l / d, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hl.1.2⟩, Nat.div_mul_cancel hl.2⟩
            exact Nat.div_pos (Nat.le_of_dvd (by omega) hl.2) hd_pos
          calc ((Finset.Icc 1 L).filter (fun l => d ∣ l)).card
              ≤ ((Finset.Icc 1 (L / d)).image (fun k => k * d)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (L / d)).card := Finset.card_image_le
            _ = L / d := by simp
        have hcardR : (((Finset.Icc 1 L).filter (fun l => d ∣ l)).card : ℝ) ≤ (L : ℝ) / (d : ℝ) := by
          calc (((Finset.Icc 1 L).filter (fun l => d ∣ l)).card : ℝ)
              ≤ ((L / d : ℕ) : ℝ) := by exact_mod_cast hcard
            _ ≤ (L : ℝ) / (d : ℝ) := Nat.cast_div_le
        have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        calc (((Finset.Icc 1 L).filter (fun l => d ∣ l)).card : ℝ) * (d : ℝ)
            ≤ ((L : ℝ) / (d : ℝ)) * (d : ℝ) :=
              mul_le_mul_of_nonneg_right hcardR (Nat.cast_nonneg _)
          _ = (L : ℝ) := div_mul_cancel₀ _ hdR_pos.ne'
    _ = (L : ℝ) * ((Nat.divisors q).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]


def transverseTrace (q : ℕ) (z : ℤ) : ℂ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    HeathBrown1979.kloostermanSum q 0 z

theorem transverse_trace_eq (q : ℕ) [NeZero q] (z : ℤ) :
    transverseTrace q z = HeathBrown1979.kloostermanSum q 0 z := by simp [transverseTrace,NeZero.ne q]

theorem ramanujan_row {ε D : ℝ} (he : 0 < ε) (hD : 0 < D)
    (hdiv : ∀ q : ℕ, 1 ≤ q → (q.divisors.card:ℝ) ≤ D*(q:ℝ)^ε)
    (A : ℕ) (hA : 1 ≤ A) (z : ℤ) (hz : z ≠ 0) (S : Finset ℕ)
    (hS : ∀ a ∈ S, A ≤ a ∧ a ≤ 2*A) :
    ∑ a ∈ S, ‖transverseTrace a z‖/(a:ℝ) ≤ 2*(D*(2*(A:ℝ))^ε)*z.natAbs.divisors.card := by
  have hA0 : (0:ℝ) < A := by exact_mod_cast hA
  let L := D*(2*(A:ℝ))^ε
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hrow (a : ℕ) (ha : a ∈ S) :
      ‖transverseTrace a z‖/(a:ℝ) ≤ (L/(A:ℝ))*(Nat.gcd a z.natAbs:ℝ) := by
    have hh := hS a ha
    have ha' : 1 ≤ a := hA.trans hh.1
    letI : NeZero a := ⟨by omega⟩
    have ha0 : 0 < (a:ℝ) := by exact_mod_cast ha'
    have heq := norm_kloostermanSum_zero_left_le a z
    rw [Nat.gcd_comm] at heq
    rw [transverse_trace_eq]
    have hD' : (a.divisors.card:ℝ) ≤ L := by
      refine (hdiv _ ha').trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ he.le) hD.le)
      exact_mod_cast hh.2
    calc _ ≤ ((a.divisors.card:ℝ)*(Nat.gcd a z.natAbs:ℝ))/(A:ℝ) :=
          div_le_div₀ (by positivity) heq hA0 (by exact_mod_cast hh.1)
         _ ≤ (L*(Nat.gcd a z.natAbs:ℝ))/(A:ℝ) := by gcongr
         _ = _ := by ring
  have hx : 1 ≤ z.natAbs := by omega
  have hsum : (∑ a ∈ S, (Nat.gcd a z.natAbs:ℝ)) ≤ ((2*A:ℕ):ℝ)*z.natAbs.divisors.card := by
    apply le_trans _ (sum_gcd_le z.natAbs (2*A) hx)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => Finset.mem_Icc.mpr ⟨hA.trans (hS _ ha).1,(hS _ ha).2⟩)
      (fun a _ _ => by positivity)
  calc _ ≤ ∑ a ∈ S, (L/(A:ℝ))*(Nat.gcd a z.natAbs:ℝ) := Finset.sum_le_sum hrow
       _ = _ := (Finset.mul_sum ..).symm
       _ ≤ (L/(A:ℝ))*(((2*A:ℕ):ℝ)*z.natAbs.divisors.card) :=
         mul_le_mul_of_nonneg_left hsum (div_nonneg hL hA0.le)
       _ = _ := by push_cast; dsimp [L]; field_simp <;> ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Complex HeathBrown1979
noncomputable section
/-- The transverse-zero part after longitudinal integration by parts, on
an arbitrary pair of dyadic blocks. The test may depend jointly on h and a. -/
theorem transverse_zero_block {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H A d : ℕ), 1 ≤ H → 1 ≤ A → 1 ≤ d →
    ∀ (K S : Finset ℕ), (∀ h ∈ K, H ≤ h ∧ h ≤ 2*H) → (∀ a ∈ S, A ≤ a ∧ a ≤ 2*A) →
    ∀ (z : ℕ → ℤ), (∀ h ∈ K, (z h).natAbs = h*d) →
    ∀ (W : ℕ → ℕ → ℂ) (B : ℝ), 0 ≤ B → (∀ h ∈ K, ∀ a ∈ S, ‖W h a‖ ≤ B) →
    ‖∑ h ∈ K, (∑ a ∈ S, W h a * transverseTrace a (z h) / (a:ℂ))/(h:ℂ)‖ ≤
      C*B*(2*(A:ℝ))^ε*(2*(H:ℝ)*d)^ε := by
  obtain ⟨D,hD,hdiv⟩ := divisor_card_le_rpow he
  refine ⟨4*D^2,by positivity,?_⟩
  intro H A d hH hA hd K S hK hS z hz W B hB hw
  have hH0 : (0:ℝ) < H := by exact_mod_cast hH
  let L := 2*(D*(2*(A:ℝ))^ε)*(D*(2*(H:ℝ)*d)^ε)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hrow (h : ℕ) (hk : h ∈ K) : (∑ a ∈ S, ‖transverseTrace a (z h)‖/(a:ℝ)) ≤ L := by
    have hp : 0 < h*d := Nat.mul_pos (hH.trans (hK _ hk).1) hd
    have hab := hz _ hk
    have habpos : 0 < (z h).natAbs := by rwa [hab]
    have hzpos : z h ≠ 0 := Int.natAbs_pos.mp habpos
    have hsize : (z h).natAbs ≤ 2*H*d := by rw [hab]; exact Nat.mul_le_mul_right d (hK _ hk).2
    have hD' : ((z h).natAbs.divisors.card:ℝ) ≤ D*(2*(H:ℝ)*d)^ε := by
      apply (hdiv _ (by omega)).trans
      apply mul_le_mul_of_nonneg_left _ hD.le
      apply Real.rpow_le_rpow (by positivity) _ he.le
      exact_mod_cast hsize
    exact (ramanujan_row he hD hdiv A hA _ hzpos S hS).trans
      (mul_le_mul_of_nonneg_left hD' (by positivity))
  have hInner (h : ℕ) (hk : h ∈ K) :
      ‖∑ a ∈ S, W h a * transverseTrace a (z h)/(a:ℂ)‖ ≤ B*L := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ a ∈ S, B*(‖transverseTrace a (z h)‖/(a:ℝ)) := by
           apply Finset.sum_le_sum
           intro a ha
           rw [norm_div,norm_mul,Complex.norm_natCast,← mul_div_assoc]
           gcongr
           exact hw h hk a ha
         _ = _ := (Finset.mul_sum ..).symm
         _ ≤ _ := mul_le_mul_of_nonneg_left (hrow h hk) hB
  have hcard : K.card ≤ 2*H := by
    apply le_trans (Finset.card_le_card (t:=Finset.Icc 1 (2*H))
      (fun h hk => Finset.mem_Icc.mpr ⟨hH.trans (hK _ hk).1,(hK _ hk).2⟩))
    simp
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _h ∈ K, (B*L)/(H:ℝ) := by
         refine Finset.sum_le_sum fun h hk => ?_
         rw [norm_div,Complex.norm_natCast]
         exact div_le_div₀ (mul_nonneg hB hL) (hInner h hk) hH0 (by exact_mod_cast (hK _ hk).1)
       _ ≤ (2*(H:ℝ))*((B*L)/(H:ℝ)) := by
         rw [Finset.sum_const,nsmul_eq_mul]
         apply mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
       _ = _ := by dsimp [L]; field_simp; ring
end
end DiAdditiveResearch.Arithmetic
end
