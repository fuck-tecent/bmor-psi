import Mathlib

/-!
# Transport between the two parity profiles

After normalizing the Mellin power, both parities have the same radial
factor and the same subtraction at the anchor. Pair the finite phases
before estimating them. The difference of the remaining two geometric
terms loses its singularity at zero, leaving a half-integer Gamma moment.

The radial integral and its recurrence are adapted from fboostr,
AlpogeRouteRatiosSqrtConcentratedAnchoredProfileFourierDecay/Moment
(675feb22f). The difference of two phases uses the calculation of
yaxin-lin in AlpogeRouteRatiosSqrtConcentratedZeroHeightIntervalStability,
abstract_bound (fb2e3948a). Both are Goldbach project files, Apache-2.0.
-/

open MeasureTheory Set
namespace ParityMomentTransport
noncomputable section

def X (N u : ℝ) := Real.exp u/N
def E (N p u : ℝ) := (X N u)^p * Real.exp (-(84*X N u))
def mass (p : ℝ) := Real.Gamma p / (84:ℝ)^p
theorem x_pos {N : ℝ} (hN : 0<N) (u : ℝ) : 0<X N u := div_pos (Real.exp_pos _) hN

theorem moment {N p : ℝ} (hN : 0<N) (hp : 0<p) :
    IntegrableOn (E N p) (Ioi 0) ∧ (∫ u in Ioi (0:ℝ), E N p u) ≤ mass p := by
  let g := fun x : ℝ => x^(p-1)*Real.exp (-(84*x))
  have hI : IntegrableOn g (Ioi 0) := by
    simpa [g,neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (p:=(1:ℝ)) (s:=p-1) (b:=84) (by linarith) one_pos (by norm_num)
  let f := fun v : ℝ => Real.exp v • g (Real.exp v)
  have hF : Integrable f := (integrable_comp_exp g).mpr hI
  have he : E N p = fun u => f (u-Real.log N) := by
    funext u
    have hr : X N u = Real.exp (u-Real.log N) := by rw [Real.exp_sub,Real.exp_log hN];rfl
    simp only [E,hr,f,g,smul_eq_mul]
    have h := Real.rpow_add_one (Real.exp_pos (u-Real.log N)).ne' (p-1)
    rw [sub_add_cancel] at h
    rw [h];ring
  have hfull : Integrable (E N p) := he ▸ hF.comp_sub_right _
  refine ⟨hfull.integrableOn,?_⟩
  calc
    _ ≤ ∫ u, E N p u := setIntegral_le_integral hfull (.of_forall fun u => by unfold E; positivity [x_pos hN u])
    _ = ∫ u, f u := by rw [he,integral_sub_right_eq_self]
    _ = ∫ x in Ioi 0,g x := integral_comp_exp g
    _ = _ := by rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp (by norm_num : (0:ℝ)<84)]; simp [mass,Real.inv_rpow (by norm_num : (0:ℝ)≤84),div_eq_mul_inv,mul_comm]

theorem step {p : ℝ} (hp : 0<p) : mass (p+1) = mass p*p/84 := by
  unfold mass
  rw [Real.Gamma_add_one hp.ne', Real.rpow_add_one (by norm_num : (84:ℝ) ≠ 0)]
  ring
theorem E_step {N : ℝ} (hN : 0<N) (p u : ℝ) : E N (p+1) u = E N p u*X N u := by
  unfold E
  rw [Real.rpow_add_one (x_pos hN u).ne'];ring

def delta (η u : ℝ) := 1 - Real.exp (-(5/2-η)*u)
def tail (a u : ℝ) := Real.exp (-(1/2+a)*u)/(1-Real.exp (-2*u))
def radial (N p θ u : ℝ) : ℂ :=
  ((X N u ^ p : ℝ) : ℂ) *
    Complex.exp ((-84 + 2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I) * (X N u : ℂ))
def profile (N p η θ a : ℝ) (Z : ℝ → ℂ) (u : ℝ) : ℂ :=
  (delta η u : ℂ) * (Z u + (tail a u : ℂ)) * radial N p θ u

def J (N j η θ a : ℝ) (Z : ℝ → ℂ) : ℂ :=
  ((N^η : ℝ) : ℂ) * ∫ u : ℝ in Ioi (0:ℝ),
    (((Real.exp (-η*u)-Real.exp (-(5/2)*u) : ℝ) : ℂ)*Z u+
      (((Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u)) : ℝ) : ℂ)) *
    ((X N u ^ (1+η+j) : ℝ) : ℂ) *
    Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(X N u : ℂ))

theorem norm_radial {N : ℝ} (hN : 0 < N) (p θ u : ℝ) :
    ‖radial N p θ u‖ = E N p u := by
  rw [radial, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.rpow_nonneg (x_pos hN u).le _), Complex.norm_exp]
  simp [E, Complex.mul_re, Complex.mul_im, neg_mul]

theorem scale_cancel {N : ℝ} (hN : 0 < N) (η j u : ℝ) :
    N^η * Real.exp (-η*u) * X N u ^ (1+η+j) = X N u ^ (j+1) := by
  have hh : X N u = Real.exp (u-Real.log N) := by
    rw [Real.exp_sub, Real.exp_log hN]; rfl
  rw [hh, Real.rpow_def_of_pos hN, ← Real.exp_add,
    ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

theorem normalize {N : ℝ} (hN : 0 < N) (j η θ a : ℝ) (Z : ℝ → ℂ) :
    J N j η θ a Z = ∫ u : ℝ in Ioi (0:ℝ), profile N (j+1) η θ a Z u := by
  rw [J, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  have h₁ : Real.exp (-η*u) - Real.exp (-(5/2)*u) = Real.exp (-η*u) * delta η u := by
    rw [delta, mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  have h₂ : (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u)) =
      Real.exp (-η*u) * delta η u * tail a u := by
    rw [← h₁, tail, ← mul_div_assoc, sub_mul, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  dsimp only [profile, radial]
  rw [h₁, h₂, ← scale_cancel hN η j u]
  push_cast
  ring

theorem delta_bounds {η u : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16) (hu : 0 < u) :
    0 ≤ delta η u ∧ delta η u ≤ 1 ∧ delta η u ≤ 2 * (1 - Real.exp (-2*u)) := by
  have h : Real.exp (-(5/2-η)*u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
  have h' : Real.exp (-2*u)^2 ≤ Real.exp (-(5/2-η)*u) := by
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  unfold delta
  exact ⟨sub_nonneg.mpr h, sub_le_self _ (Real.exp_pos _).le,
    by nlinarith [sq_nonneg (1 - Real.exp (-2*u))]⟩

theorem den_pos {u : ℝ} (hu : 0 < u) : 0 < 1 - Real.exp (-2*u) := by
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))

theorem tail_bound {η u a : ℝ} (hη : 0 < η) (hη' : η ≤ 1/16) (hu : 0 < u)
    (ha : 0 ≤ a) : delta η u * |tail a u| ≤ 2 := by
  have hd := den_pos hu
  have he : Real.exp (-(1/2+a)*u) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.le)
  rw [tail, abs_of_pos (by positivity), ← mul_div_assoc, div_le_iff₀ hd]
  exact (mul_le_of_le_one_right (delta_bounds hη hη' hu).1 he).trans
    (delta_bounds hη hη' hu).2.2

theorem parity_tail {u : ℝ} (hu : 0 < u) :
    |tail 0 u - tail 1 u| ≤ Real.exp (-u/2) := by
  have e : Real.exp (-2*u) = Real.exp (-u)^2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h : tail 0 u - tail 1 u = Real.exp (-u/2)/(1+Real.exp (-u)) := by
    have hden := (den_pos hu).ne'
    unfold tail
    rw [show -(1/2+(0:ℝ))*u = -u/2 by ring,
        show -(1/2+(1:ℝ))*u = -u/2 + -u by ring, Real.exp_add, ← sub_div]
    rw [div_eq_div_iff hden (by positivity), e]
    ring
  rw [h, abs_of_pos (by positivity)]
  exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-u)])


def phase (γ u : ℝ) := Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
def waves {n : ℕ} (g : Fin n → ℝ) (u : ℝ) : ℂ := ∑ i, phase (g i) u
def full {n a : ℕ} (g : Fin n → ℝ) (e : Fin a → ℝ) (u : ℝ) : ℂ :=
  waves g u + waves e u

theorem wave_norm {n : ℕ} (g : Fin n → ℝ) (u : ℝ) :
    ‖waves g u‖ ≤ (n : ℝ) := by
  unfold waves
  refine (norm_sum_le _ _).trans ?_
  simp only [phase, Complex.norm_exp_ofReal_mul_I]
  simp

theorem phase_gap (γ γ' : ℝ) {u : ℝ} (hu : 0 < u) :
    ‖phase γ u - phase γ' u‖ ≤ |γ - γ'| * u := by
  have h : phase γ u - phase γ' u =
      phase γ' u * (Complex.exp (Complex.I * ((γ * u - γ' * u : ℝ) : ℂ)) - 1) := by
    unfold phase
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos hu]

theorem full_gap {n a b : ℕ} (g h : Fin n → ℝ) (e : Fin a → ℝ) (o : Fin b → ℝ)
    {u : ℝ} (hu : 0 < u) :
    ‖full g e u - full h o u‖ ≤ (a : ℝ) + b + u * (∑ i, |g i - h i|) := by
  have hw : ‖waves g u - waves h u‖ ≤ (∑ i, |g i - h i|) * u := by
    rw [waves, waves, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => phase_gap (g i) (h i) hu)
  rw [full, full, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by
    linarith [(norm_sub_le (waves e u) (waves o u)).trans
      (add_le_add (wave_norm e u) (wave_norm o u))])

theorem E_nonneg {N : ℝ} (hN : 0 < N) (p u : ℝ) : 0 ≤ E N p u := by
  unfold E
  positivity [x_pos hN u]

theorem profile_int {N p η a : ℝ} (hN : 0 < N) (hp : 0 < p)
    (he : 0 < η) (he' : η ≤ 1/16) (ha : 0 ≤ a) (θ : ℝ)
    {n k : ℕ} (g : Fin n → ℝ) (e : Fin k → ℝ) :
    IntegrableOn (profile N p η θ a (full g e)) (Ioi 0) := by
  have hm : Measurable (profile N p η θ a (full g e)) := by
    unfold profile full waves phase delta tail radial X
    fun_prop
  refine ((moment hN hp).1.const_mul ((n : ℝ) + k + 2)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨hd, hd', _⟩ := delta_bounds he he' hu
  rw [profile, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd,
    norm_radial hN]
  apply mul_le_mul_of_nonneg_right _ (E_nonneg hN p u)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd).trans ?_
  rw [mul_add, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hd').trans
    ((norm_add_le _ _).trans (add_le_add (wave_norm g u) (wave_norm e u))))
    (tail_bound he he' hu ha)

theorem half_shift {N : ℝ} (hN : 0 < N) (p u : ℝ) :
    Real.exp (-u/2) * E N p u = N^(-1/2 : ℝ) * E N (p-1/2) u := by
  have hx : X N u = Real.exp (u-Real.log N) := by
    rw [Real.exp_sub, Real.exp_log hN]; rfl
  unfold E
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  rw [hx, Real.rpow_def_of_pos hN, ← Real.exp_mul,
    ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

theorem log_major {N : ℝ} (hN : 0 < N) (u : ℝ) : u ≤ Real.log N + X N u := by
  have hx : X N u = Real.exp (u-Real.log N) := by
    rw [Real.exp_sub, Real.exp_log hN]; rfl
  rw [hx]
  linarith [Real.add_one_le_exp (u-Real.log N)]


def major (N p L r u : ℝ) :=
  (L + Real.log N * r) * E N p u + r * E N (p+1) u + N^(-1/2 : ℝ) * E N (p-1/2) u

theorem pointwise {N η : ℝ} (hN : 0 < N) (he : 0 < η) (he' : η ≤ 1/16)
    (p θ : ℝ) {n a b : ℕ} (g h : Fin n → ℝ) (e : Fin a → ℝ) (o : Fin b → ℝ)
    {u : ℝ} (hu : 0 < u) :
    ‖profile N p η θ 0 (full g e) u - profile N p η θ 1 (full h o) u‖ ≤
      major N p ((a : ℝ)+b) (∑ i, |g i-h i|) u := by
  have hd := delta_bounds he he' hu
  have hr : 0 ≤ ∑ i, |g i-h i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgap := (full_gap g h e o hu).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (log_major hN u) hr))
  rw [profile, profile, ← sub_mul, ← mul_sub, add_sub_add_comm,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.1, norm_radial hN]
  refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hd.2.1)
    (E_nonneg hN p u)).trans ?_
  have ht : ‖(tail 0 u : ℂ) - (tail 1 u : ℂ)‖ ≤ Real.exp (-u/2) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact parity_tail hu
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add hgap ht))
    (E_nonneg hN p u)).trans_eq ?_
  rw [major, E_step hN, ← half_shift hN]
  ring

theorem major_integral {N p : ℝ} (hN : 1 ≤ N) (hp : 1/2 < p) {L r : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) :
    IntegrableOn (major N p L r) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), major N p L r u) ≤
      mass p * (L + (Real.log N + p/84)*r) + N^(-1/2 : ℝ)*mass (p-1/2) := by
  have hN' : 0 < N := by linarith
  have hp' : 0 < p := by linarith
  obtain ⟨hi, hm⟩ := moment hN' hp'
  obtain ⟨hi₁, hm₁⟩ := moment hN' (show 0 < p+1 by linarith)
  obtain ⟨hi₂, hm₂⟩ := moment hN' (sub_pos.mpr hp)
  have hlog := Real.log_nonneg hN
  have ha := hi.const_mul (L + Real.log N * r)
  have hb := hi₁.const_mul r
  have hc := hi₂.const_mul (N^(-1/2 : ℝ))
  refine ⟨(ha.add hb).add hc, ?_⟩
  have hab : IntegrableOn (fun u => (L + Real.log N * r) * E N p u +
      r * E N (p+1) u) (Ioi 0) := ha.add hb
  unfold major
  rw [integral_add hab hc, integral_add ha hb, integral_const_mul,
    integral_const_mul, integral_const_mul]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
    (mul_le_mul_of_nonneg_left hm₁ hr)) (mul_le_mul_of_nonneg_left hm₂
      (Real.rpow_nonneg hN'.le _))).trans_eq ?_
  rw [step hp']
  ring


theorem transport {N η : ℝ} (hN : 1 ≤ N) (he : 0 < η) (he' : η ≤ 1/16)
    (j : ℕ) (θ : ℝ) {n a b : ℕ} (g h : Fin n → ℝ) (e : Fin a → ℝ) (o : Fin b → ℝ) :
    ‖J N j η θ 0 (full g e) - J N j η θ 1 (full h o)‖ ≤
        (j.factorial : ℝ)/(84 : ℝ)^(j+1)*
          ((a : ℝ)+(b : ℝ)+(Real.log N+((j : ℝ)+1)/84)*(∑ i, |g i-h i|)) +
        N^(-1/2 : ℝ)*Real.Gamma ((j : ℝ)+1/2)/(84 : ℝ)^((j : ℝ)+1/2) := by
  have hN' : 0 < N := by linarith
  have hp : 1/2 < (j : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have h₁ := profile_int hN' (show 0 < (j : ℝ)+1 by positivity) he he'
    (show (0:ℝ) ≤ 0 from le_rfl) θ g e
  have h₂ := profile_int hN' (show 0 < (j : ℝ)+1 by positivity) he he'
    (show (0:ℝ) ≤ 1 from zero_le_one) θ h o
  obtain ⟨hi, hb⟩ := major_integral hN hp (show 0 ≤ (a : ℝ)+b by positivity)
    (show 0 ≤ ∑ i, |g i-h i| from Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [normalize hN', normalize hN', ← integral_sub h₁ h₂]
  refine (norm_integral_le_of_norm_le hi ?_).trans (hb.trans_eq ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact pointwise hN' he he' ((j : ℝ)+1) θ g h e o hu
  · unfold mass
    rw [show (j : ℝ)+1-1/2 = (j : ℝ)+1/2 by ring, Real.Gamma_nat_eq_factorial,
      ← Nat.cast_add_one, Real.rpow_natCast]
    ring


end
end ParityMomentTransport

open ParityMomentTransport

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEvenOddMomentTransport : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let Jn := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      (((N : ℝ)^η : ℝ) : ℂ)*J q N χ j R η θ
    let phase := fun (γ u : ℝ) => Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    ∀ (q N j n a b : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ ψ : DirichletCharacter ℂ q), χ (-1 : ZMod q) = 1 → ψ (-1 : ZMod q) = -1 →
      ∀ (R η θ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
      ∀ (g h : Fin n → ℝ) (extraEven : Fin a → ℝ) (extraOdd : Fin b → ℝ),
        (∀ u : ℝ, Z q χ R u = (∑ i, phase (g i) u)+(∑ i, phase (extraEven i) u)) →
        (∀ u : ℝ, Z q ψ R u = (∑ i, phase (h i) u)+(∑ i, phase (extraOdd i) u)) →
        ‖Jn q N χ j R η θ-Jn q N ψ j R η θ‖ ≤
          (j.factorial : ℝ)/(84 : ℝ)^(j+1)*
            ((a : ℝ)+(b : ℝ)+(Real.log (N : ℝ)+((j : ℝ)+1)/84)*
              (∑ i, |g i-h i|)) +
          (N : ℝ)^(-1/2 : ℝ)*Real.Gamma ((j : ℝ)+1/2)/(84 : ℝ)^((j : ℝ)+1/2)) := by
  dsimp only
  intro q N j n a b _ _ hN χ ψ hχ hψ R η θ _ hη hη' g h e o hg hh
  have hψ' : ψ (-1 : ZMod q) ≠ 1 := by rw [hψ]; norm_num
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  simp only [hχ, hψ', ite_true, ite_false, Complex.zero_re, Complex.one_re, hg, hh]
  exact transport hn hη hη' j θ g h e o
