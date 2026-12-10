import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedEvenOddMomentTransport

open MeasureTheory Set Filter ParityMomentTransport

/-!
# Damped transport of the finite zero contribution

Use the derivative estimates of qubyyang in
`AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative.lean` (5c89ef2a0)
on each segment. For the parity correction we specialize the transport
estimate of `AlpogeRouteRatiosSqrtConcentratedEvenOddMomentTransport.lean`
(2d37c4fcf) to empty zero lists, after separating the finite sums.
-/

namespace DampedTransport
noncomputable section

def rate (A C t : ℝ) := if t = 0 then A else min A (C/t^2)

lemma on_segment {x y z : ℝ} (h : 0 < x*y) (hz : z ∈ uIcc y x) :
    0 < min |x| |y| ∧ min |x| |y| ≤ |z| := by
  rcases mul_pos_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [abs_of_pos hx, abs_of_pos hy]
    refine ⟨lt_min hx hy, ?_⟩
    rcases mem_uIcc.mp hz with hz | hz
    · exact (min_le_right _ _).trans (hz.1.trans (le_abs_self _))
    · exact (min_le_left _ _).trans (hz.1.trans (le_abs_self _))
  · rw [abs_of_neg hx, abs_of_neg hy]
    refine ⟨lt_min (neg_pos.mpr hx) (neg_pos.mpr hy), ?_⟩
    rcases mem_uIcc.mp hz with hz | hz
    · exact (min_le_left _ _).trans ((neg_le_neg hz.2).trans (neg_le_abs _))
    · exact (min_le_right _ _).trans ((neg_le_neg hz.2).trans (neg_le_abs _))

lemma gap {H : ℝ → ℂ} {A C : ℝ} (hd : ContDiff ℝ 1 H)
    (hr : ∀ t, ‖deriv H t‖ ≤ rate A C t) (x y : ℝ) :
    ‖H x - H y‖ ≤ |x-y| * (if 0 < x*y then rate A C (min |x| |y|) else A) := by
  rw [mul_comm, ← Real.norm_eq_abs (x-y)]
  refine (convex_uIcc (𝕜 := ℝ) y x).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hd.differentiable one_ne_zero t) ?_ left_mem_uIcc right_mem_uIcc
  intro z hz
  apply (hr z).trans
  split
  · rename_i hxy
    obtain ⟨hp,hle⟩ := on_segment hxy hz
    have hne := abs_pos.mp (hp.trans_le hle)
    have hc : 0 ≤ C := by
      have h := (norm_nonneg _).trans (hr 1)
      rw [rate, ite_eq_right one_ne_zero, one_pow, div_one] at h
      exact h.trans (min_le_right _ _)
    rw [rate, rate, ite_eq_right hne, ite_eq_right hp.ne']
    apply min_le_min_left
    apply div_le_div_of_nonneg_left hc (by positivity)
    simpa only [sq_abs] using pow_le_pow_left₀ hp.le hle 2
  · unfold rate
    split
    · exact le_rfl
    · exact min_le_left _ _

def atom (N η θ : ℝ) (j : ℕ) (γ u : ℝ) : ℂ :=
  (delta η u : ℂ) * radial N ((j:ℝ)+1) θ u * phase γ u

def kernel (N η θ : ℝ) (j : ℕ) (γ : ℝ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), atom N η θ j γ u

lemma atom_int {N η : ℝ} (hn : 0 < N) (he : 0 < η) (he' : η ≤ 1/16)
    (j : ℕ) (θ γ : ℝ) : IntegrableOn (atom N η θ j γ) (Ioi 0) := by
  have hm : Measurable (atom N η θ j γ) := by
    unfold atom delta radial X phase
    fun_prop
  apply (moment hn (show 0 < (j:ℝ)+1 by positivity)).1.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨hd,h1,_⟩ := delta_bounds he he' hu
  rw [atom, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul,
    norm_radial hn, Complex.norm_real, Real.norm_of_nonneg hd]
  exact mul_le_of_le_one_left (E_nonneg hn _ _) h1

def emptyList : Fin 0 → ℝ := fun _ => 0

lemma split_J {N η a : ℝ} (hn : 0 < N) (he : 0 < η) (he' : η ≤ 1/16)
    (ha : 0 ≤ a) (j : ℕ) (θ : ℝ) {n k : ℕ} (g : Fin n → ℝ) (e : Fin k → ℝ) :
    J N j η θ a (full g e) = (∑ i, kernel N η θ j (g i)) +
      (∑ i, kernel N η θ j (e i)) + J N j η θ a (full emptyList emptyList) := by
  let f := atom N η θ j
  have hi : ∀ γ, IntegrableOn (f γ) (Ioi 0) := atom_int hn he he' j θ
  have hg := integrable_finsetSum Finset.univ (fun i _ => hi (g i))
  have hv := integrable_finsetSum Finset.univ (fun i _ => hi (e i))
  have ht := profile_int hn (show 0 < (j:ℝ)+1 by positivity) he he' ha θ emptyList emptyList
  rw [normalize hn, normalize hn]
  have hsum := integral_add (hg.add hv) ht
  simp only [Pi.add_apply] at hsum
  unfold kernel
  rw [← integral_finsetSum _ (fun i _ => hi (g i)), ← integral_finsetSum _ (fun i _ => hi (e i)),
    ← integral_add hg hv, ← hsum]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  simp [profile, full, waves, f, atom, ← Finset.mul_sum]
  ring

lemma assemble {N η : ℝ} (hn : 1 ≤ N) (he : 0 < η) (he' : η ≤ 1/16)
    (j : ℕ) (θ : ℝ) {n a b : ℕ} (g h : Fin n → ℝ) (e : Fin a → ℝ) (o : Fin b → ℝ)
    (cap : ℝ → ℝ) (cost : ℝ → ℝ → ℝ)
    (hab : ∀ γ, ‖kernel N η θ j γ‖ ≤ cap γ)
    (hd : ∀ x y, ‖kernel N η θ j x - kernel N η θ j y‖ ≤ cost x y) :
    ‖J N j η θ 0 (full g e) - J N j η θ 1 (full h o)‖ ≤
      (∑ i, cost (g i) (h i)) + (∑ i, cap (e i)) + (∑ i, cap (o i)) +
      N^(-1/2 : ℝ)*Real.Gamma ((j : ℝ)+1/2)/(84 : ℝ)^((j : ℝ)+1/2) := by
  have hpos : 0 < N := by linarith
  let H := kernel N η θ j
  let L := fun c => J N j η θ c (full emptyList emptyList)
  have htail : ‖L 0 - L 1‖ ≤ N^(-1/2 : ℝ)*Real.Gamma ((j : ℝ)+1/2)/(84 : ℝ)^((j : ℝ)+1/2) := by
    simpa only [Nat.cast_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero,
      zero_add] using transport hn he he' j θ emptyList emptyList emptyList emptyList
  rw [split_J hpos he he' le_rfl, split_J hpos he he' zero_le_one]
  have hid : (∑ i, H (g i)) + (∑ i, H (e i)) + L 0 -
      ((∑ i, H (h i)) + (∑ i, H (o i)) + L 1) =
      ((∑ i, (H (g i) - H (h i))) + (∑ i, H (e i)) - (∑ i, H (o i))) + (L 0 - L 1) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hid]
  refine (norm_add_le _ _).trans (add_le_add ?_ htail)
  refine (norm_sub_le _ _).trans (add_le_add ?_
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hab (o i))))
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hd (g i) (h i)))
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hab (e i))))

end
end DampedTransport

open DampedTransport

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDampedZeroTransport : (by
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
    let M := fun j : ℕ => (j.factorial : ℝ)/(84 : ℝ)^(j+1)
    let A := fun j : ℕ => (j : ℝ)+1+5/2
    let Q := fun j k : ℕ =>
      (A j)^2*M (j+k)+(2*A j+1)*91*M (j+k+1)+91^2*M (j+k+2)
    let simple := fun (N j : ℕ) => Real.log (N : ℝ)*M j+M (j+1)
    let B := fun (N j : ℕ) =>
      (5/2 : ℝ)*(1/(N : ℝ))^(j+1)*Real.exp (-84/(N : ℝ))+2*Q j 0
    let C := fun (N j : ℕ) =>
      2*(Real.log (N : ℝ)*Q j 0+Q j 1+2*(A j*M j+91*M (j+1)))
    let H := fun (N j : ℕ) (η θ γ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        (((1-Real.exp (-(5/2-η)*u))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let cap := fun (N j : ℕ) (γ : ℝ) =>
      if γ = 0 then M j else min (M j) (B N j/γ^2)
    let rateCap := fun (N j : ℕ) (γ : ℝ) =>
      if γ = 0 then simple N j else min (simple N j) (C N j/γ^2)
    let phase := fun (γ u : ℝ) => Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let cost := fun (N j : ℕ) (g h : ℝ) =>
      min (cap N j g+cap N j h)
        (abs (g-h)*(if 0 < g*h then rateCap N j (min (abs g) (abs h)) else simple N j))
    ∀ (q N j n a b : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ ψ : DirichletCharacter ℂ q), χ (-1 : ZMod q) = 1 → ψ (-1 : ZMod q) = -1 →
      ∀ (R η θ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 → |θ| ≤ 1 →
      ∀ (g h : Fin n → ℝ) (extraEven : Fin a → ℝ) (extraOdd : Fin b → ℝ),
        (∀ u : ℝ, Z q χ R u = (∑ i, phase (g i) u)+(∑ i, phase (extraEven i) u)) →
        (∀ u : ℝ, Z q ψ R u = (∑ i, phase (h i) u)+(∑ i, phase (extraOdd i) u)) →
        ‖Jn q N χ j R η θ-Jn q N ψ j R η θ‖ ≤
          (∑ i, cost N j (g i) (h i))+
          (∑ i, cap N j (extraEven i))+(∑ i, cap N j (extraOdd i))+
          (N : ℝ)^(-1/2 : ℝ)*Real.Gamma ((j : ℝ)+1/2)/(84 : ℝ)^((j : ℝ)+1/2)) := by
  classical
  intro GRH point G P mult D K m Z density T sinc w W momentJ Jn M A Q simple B C H cap
    rateCap phase₀ cost q N j n a b _ _ hN χ ψ hχ hψ R η θ _ he he' hθ g h e o hg hh
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hk : H N j η θ = kernel N η θ j := by
    funext γ
    unfold H kernel
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only [atom, delta, radial, X, ParityMomentTransport.phase]
    rw [← Nat.cast_add_one, Real.rpow_natCast]
    push_cast
    ring_nf
  have hbound : ContDiff ℝ 1 (H N j η θ) ∧ ∀ γ, ‖H N j η θ γ‖ ≤ cap N j γ ∧
      ‖deriv (H N j η θ) γ‖ ≤ rate (simple N j) (C N j) γ :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroKernelDerivative
      N j η θ hN he he' hθ
  rw [hk] at hbound
  have hd (x y : ℝ) : ‖kernel N η θ j x - kernel N η θ j y‖ ≤ cost N j x y := by
    apply le_min
    · exact (norm_sub_le _ _).trans (add_le_add (hbound.2 x).1 (hbound.2 y).1)
    · exact gap hbound.1 (fun t => (hbound.2 t).2) x y
  have hψ' : ψ (-1 : ZMod q) ≠ 1 := by rw [hψ]; norm_num
  simp only [Jn, momentJ, density, P, hχ, hψ', ite_true, ite_false,
    Complex.zero_re, Complex.one_re, hg, hh]
  exact assemble hn he he' j θ g h e o (cap N j) (cost N j) (fun t => (hbound.2 t).1) hd
