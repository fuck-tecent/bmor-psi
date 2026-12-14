import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part025
import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part023

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex HeathBrown1979
open scoped ContDiff
noncomputable section

set_option maxHeartbeats 600000 in
theorem longitudinal_deriv_formula (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g a : ℕ)
    (hg : 0 < g) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    let y := Real.log (((g:ℝ)*a)^2/(x+h))
    deriv (longitudinal W h g a) x =
      deriv W x*(w0 y:ℂ) - (W x/((x+h:ℝ):ℂ))*((deriv w0 y:ℝ):ℂ) := by
  let D := ((g:ℝ)*a)^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hx' : 0 < x+h := by positivity
  have hd := (((hasDerivAt_const x D).div ((hasDerivAt_id x).add_const (h:ℝ)) hx'.ne').log (div_pos hD hx').ne')
  have hlog : HasDerivAt (fun t : ℝ => Real.log (D/(t+h))) (-(1/(x+h))) x := by
    convert hd using 1 <;> simp [id_eq] <;> field_simp <;> ring
  have hw := (w0_contDiff.differentiable (by decide) _).hasDerivAt.comp x hlog
  have he := ((hW.differentiable (by decide) x).hasDerivAt.mul hw.ofReal_comp).deriv
  change deriv (longitudinal W h g a) x = _ at he
  rw [he]
  simp only [Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_one,D]
  ring

set_option maxHeartbeats 600000 in
theorem longitudinal_size_uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W) (h g a : ℕ), 0 < g → 0 < a →
      ∀ {x M Δ B : ℝ}, 0 < Δ → Δ ≤ M → M/2 ≤ x → ‖W x‖ ≤ B → Δ*‖deriv W x‖ ≤ B →
        longitudinalSize W h g a x ≤ D*B/Δ := by
  obtain ⟨K,hK,hbd⟩ := w0_iteratedDeriv_bound 1
  refine ⟨3+2*K,by positivity,?_⟩
  intro W hW h g a hg ha x M Δ B hΔ hM hx hsize hder
  have hx0 : 0 < x := by linarith
  have hx' : 0 < x+h := by positivity
  have hB := (norm_nonneg _).trans hsize
  let y := Real.log (((g:ℝ)*a)^2/(x+h))
  have hw : ‖(w0 y:ℂ)‖ ≤ 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg (w0_nonneg y)] using w0_le_one y
  have hd : ‖((deriv w0 y:ℝ):ℂ)‖ ≤ K := by simpa [Real.norm_eq_abs,iteratedDeriv_one] using hbd y
  have he₁ : Δ*‖W x/(x:ℂ)‖ ≤ 2*B := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0,← mul_div_assoc,div_le_iff₀ hx0]
    calc _ ≤ Δ*B := mul_le_mul_of_nonneg_left hsize hΔ.le
         _ ≤ _ := by nlinarith [mul_nonneg hB (show 0 ≤ 2*x-Δ by linarith)]
  have he₂ : Δ*‖W x/((x+h:ℝ):ℂ)‖ ≤ 2*B := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx',← mul_div_assoc,div_le_iff₀ hx']
    calc _ ≤ Δ*B := mul_le_mul_of_nonneg_left hsize hΔ.le
         _ ≤ _ := by nlinarith [mul_nonneg hB (show 0 ≤ 2*(x+h)-Δ by linarith [Nat.cast_nonneg (α:=ℝ) h])]
  apply (le_div_iff₀ hΔ).mpr
  rw [mul_comm, longitudinalSize,longitudinal_deriv_formula W hW h g a hg ha hx0]
  change Δ*(‖_ - _‖+‖W x*(w0 y:ℂ)/(x:ℂ)‖) ≤ _
  rw [show W x*(w0 y:ℂ)/(x:ℂ)=(W x/(x:ℂ))*(w0 y:ℂ) by ring,norm_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (norm_sub_le ..) le_rfl) hΔ.le)
  simp only [norm_mul,mul_add,← mul_assoc]
  calc _ ≤ B*1+(2*B)*K+2*B*1 := by gcongr
       _ = _ := by ring
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Real Complex Set MeasureTheory HeathBrown1979 DiAdditiveResearch.Stationary DiAdditiveResearch.Signed
open scoped ComplexConjugate
noncomputable section

theorem weak_profile_sieve {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p q : ℤ), p ≠ 0 → q ≠ 0 → ∀ (A N : ℕ), 1 ≤ A → 1 ≤ N →
      ∀ (f : ℝ → ℝ), f ∈ ({w0,deriv w0} : Set (ℝ → ℝ)) → ∀ L v : ℝ,
      ‖∑ a ∈ Finset.Icc 1 N, conj (klDensity p q a) * modulusProfile f L v ((a:ℝ)/A)‖ ≤
       C*((p.natAbs:ℝ)*q.natAbs)^3*(N:ℝ)^(1/6+ε)*(1+|v|) := by
  obtain ⟨C,hC,H⟩ := signed_modulus_abel hε
  obtain ⟨D,hD,T⟩ := modulus_profile_variation
  refine ⟨C*D,by positivity,?_⟩
  intro p q hp hq A N hA hN f hf L v
  exact (H p q hp hq N (fun a => modulusProfile f L v ((a:ℝ)/A)) hN).trans
    ((mul_le_mul_of_nonneg_left (T f hf L v A N hA) (by positivity)).trans_eq (by ring))

def weakPhase (g A : ℕ) (k l : ℤ) (x r : ℝ) := (-(k:ℝ)*x/((g:ℝ)*r)+(l:ℝ)*r)/(A:ℝ)
def modulusShift (g A h : ℕ) (x : ℝ) := Real.log (((g:ℝ)*A)^2/(x+h))
def radialSlice (f : ℝ → ℝ) (g : ℕ) (R x r : ℝ) :=
  logWindow radialTest f (Real.log (((g:ℝ)*R)^2/x)) (r/R)
def sliceCoeff (W : ℝ → ℂ) (g : ℕ) (R x r : ℝ) :=
  deriv W x * radialSlice w0 g R x r - W x/(x:ℂ)*radialSlice (deriv w0) g R x r
def sliceCoeffDeriv (W : ℝ → ℂ) (h g : ℕ) (R x r : ℝ) :=
  -(W x/((x+h:ℝ):ℂ))*radialSlice w0 g R x r

theorem modulus_phase_identity (g a A : ℕ) (k l : ℤ) (x r : ℝ)
    (hg : 0 < g) (ha : 0 < a) (hA : 0 < A) (hr : 0 < r) :
    weakPhase g A k l x r / ((a:ℝ)/A) = (-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ) := by
  dsimp only [weakPhase]
  field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg),Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA),
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha),hr.ne'] <;> ring

theorem modulus_shift_identity (g a A h : ℕ) {x : ℝ} (hx : 0 < x)
    (hg : 0 < g) (ha : 0 < a) (hA : 0 < A) :
    modulusShift g A h x + 2*Real.log ((a:ℝ)/A) = Real.log (((g:ℝ)*a)^2/(x+h)) := by
  have H : ((g:ℝ)*A)^2/(x+h)*((a:ℝ)/A)^2 = ((g:ℝ)*a)^2/(x+h) := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hA)] <;> ring
  rw [modulusShift,← H,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num

theorem boundary_modulus_weights (W : ℝ → ℂ) (hW : ContDiff ℝ 1 W)
    (h g a i : ℕ) (k l : ℤ) {R x r : ℝ} (hg : 0 < g) (ha : 0 < a) (hx : 0 < x) (hr : 0 < r) :
    let A := (2:ℕ)^i
    let L := modulusShift g A h x
    let v := weakPhase g A k l x r
    (radialWeight i a:ℂ) * radialBoundary W h g a R x r *
      eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ)) =
    sliceCoeff W g R x r * modulusProfile w0 L v ((a:ℝ)/A) +
      sliceCoeffDeriv W h g R x r * modulusProfile (deriv w0) L v ((a:ℝ)/A) := by
  dsimp only
  simp only [modulusProfile,logWindow,radialTest,modulus_phase_identity g a (2^i) k l x r hg ha (by positivity) hr,
    modulus_shift_identity g a (2^i) h hx hg ha (by positivity)]
  rw [radialBoundary,longitudinal_deriv_formula W hW h g a hg ha hx]
  simp only [sliceCoeff,sliceCoeffDeriv,radialSlice,logWindow,longitudinal,radialWeight,radialTest,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem boundary_modulus_sieve {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ), ContDiff ℝ 1 W → ∀ (h g i N : ℕ) (k l : ℤ) (R x r : ℝ),
      0 < g → 1 ≤ N → 0 < x → 0 < r → k*((h/g:ℕ):ℤ) ≠ 0 → l ≠ 0 →
      let p := k*((h/g:ℕ):ℤ)
      let v := weakPhase g (2^i) k l x r
      ‖∑ a ∈ Finset.Icc 1 N, conj (klDensity p l a) * ((radialWeight i a:ℂ) * radialBoundary W h g a R x r *
        eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ)))‖ ≤
      (‖sliceCoeff W g R x r‖+‖sliceCoeffDeriv W h g R x r‖)*
        (C*((p.natAbs:ℝ)*l.natAbs)^3*(N:ℝ)^(1/6+ε)*(1+|v|)) := by
  obtain ⟨C,hC,H⟩ := weak_profile_sieve hε
  refine ⟨C,hC,?_⟩
  intro W hW h g i N k l R x r hg hN hx hr hp hl
  let p := k*((h/g:ℕ):ℤ)
  let F (f : ℝ → ℝ) (a : ℕ) := conj (klDensity p l a) *
    modulusProfile f (modulusShift g (2^i) h x) (weakPhase g (2^i) k l x r) ((a:ℝ)/((2^i:ℕ):ℝ))
  let U := sliceCoeff W g R x r
  let V := sliceCoeffDeriv W h g R x r
  have he (a : ℕ) (ha : a ∈ Finset.Icc 1 N) := boundary_modulus_weights W hW h g a i k l (R:=R) hg
    (Finset.mem_Icc.mp ha).1 hx hr
  have ident : (∑ a ∈ Finset.Icc 1 N, conj (klDensity p l a) * ((radialWeight i a:ℂ) * radialBoundary W h g a R x r *
        eC ((-(k:ℝ)*x/((g:ℝ)*a))/r+(l:ℝ)*r/(a:ℝ)))) =
      U*(∑ a ∈ Finset.Icc 1 N, F w0 a) + V*(∑ a ∈ Finset.Icc 1 N, F (deriv w0) a) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro a ha
    rw [he a ha]
    dsimp only [F,U,V,p]; ring
  dsimp only
  rw [ident,add_mul]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (H p l hp hl (2^i) N (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero i (by decide))) hN w0 (by simp) _ _) (norm_nonneg U))
    (mul_le_mul_of_nonneg_left (H p l hp hl (2^i) N (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero i (by decide))) hN (deriv w0) (by simp) _ _) (norm_nonneg V))
end
end DiAdditiveResearch.Arithmetic
end

section
namespace DiAdditiveResearch.Arithmetic
open Set Real Complex MeasureTheory HeathBrown1979 DiAdditiveResearch.Signed
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 600000 in
def finiteRadialDual (W : ℝ → ℂ) (h g a : ℕ) (k : ℤ) (R x K : ℝ) : ℂ :=
  if ha : a = 0 then 0 else
  letI : NeZero a := ⟨ha⟩
  ∑ l ∈ Finset.Icc (-⌊K⌋) ⌊K⌋, dualMode W h g a k l R x

set_option maxHeartbeats 600000 in
theorem radialDual_truncation (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : ℝ → ℂ) (h g a : ℕ) (k : ℤ) (R x K : ℝ),
      0 < g → 0 < a → 0 < R → 0 < K → 16*|(k:ℝ)*x|/((g:ℝ)*R^2) ≤ K →
      let T := (a:ℝ)/(2*Real.pi*R)
      ‖radialDual W h g a k R x - finiteRadialDual W h g a k R x K‖ ≤
        (longitudinalSize W h g a x*(R*C)*T^2*(T/K)^N)*reciprocalSquareMass := by
  obtain ⟨C,hC,H⟩ := high_transverse_mode (N+2)
  refine ⟨C,hC,?_⟩
  intro W h g a k R x K hg ha hR hK hcut
  letI : NeZero a := ⟨ha.ne'⟩
  let T := (a:ℝ)/(2*Real.pi*R)
  let G (l : ℤ) := dualMode W h g a k l R x
  let S := Finset.Icc (-⌊K⌋) ⌊K⌋
  have hA : 0 ≤ longitudinalSize W h g a x*(R*C) := by unfold longitudinalSize; positivity
  obtain ⟨hs,hb⟩ := absolute_frequency_tail (F:=G) hA (by positivity : 0 ≤ T) hK N
    (fun l hl => H W h g a k l R x hg hR (hK.trans hl) (hcut.trans hl.le))
  let short (l : ℤ) := if l ∈ S then G l else 0
  let tail (l : ℤ) := if K < |(l:ℝ)| then G l else 0
  have hi (l : ℤ) : l ∈ S ↔ |(l:ℝ)| ≤ K := by
    simp only [S,Finset.mem_Icc]
    rw [← Int.cast_abs,← Int.le_floor,abs_le]
  have hsum : Summable short := summable_of_ne_finset_zero (s:=S) fun l hl => by simp [short,hl]
  have he (l : ℤ) : G l = short l+tail l := by
    by_cases h : l ∈ S
    · simp [short,tail,h,not_lt.mpr ((hi l).mp h)]
    · simp [short,tail,h,lt_of_not_ge (fun hh => h ((hi l).mpr hh))]
  have he' : ∑' l, short l = ∑ l ∈ S,G l := by
    rw [tsum_eq_sum (s:=S) (fun l hl => by simp [short,hl])]
    exact Finset.sum_congr rfl fun l hl => if_pos hl
  have hid : radialDual W h g a k R x = ∑' l, G l := by
    unfold radialDual
    rw [dif_neg ha.ne',← tsum_mul_left]
    apply tsum_congr
    intro l
    dsimp only [G,dualMode]
    push_cast
    ring
  rw [hid]
  simp only [finiteRadialDual,dif_neg ha.ne']
  change ‖(∑' l, G l) - (∑ l ∈ S, G l)‖ ≤ _
  have hgt : (∑' l, G l) = ∑' l, (short l+tail l) := tsum_congr he
  rw [hgt]
  rw [hsum.tsum_add (show Summable tail from hs),he',add_sub_cancel_left]
  exact hb
end
end DiAdditiveResearch.Arithmetic
end
