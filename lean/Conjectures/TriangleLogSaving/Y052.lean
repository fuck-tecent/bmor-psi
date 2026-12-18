import Mathlib
import Conjectures.Goldbach.HardyLittlewood1918RiemannZetaSecondMoment.AnalyticTools.GammaLaplace

section
namespace WaveY
noncomputable section

def z (T : ℝ) : ℂ := 1-Complex.I*(T:ℂ)

def osc (u t : ℝ) := Complex.exp (-Complex.I*((u*Real.log t:ℝ):ℂ))

def pulse (T s t : ℝ) : ℂ := Complex.exp (-z T*t) * osc s t

def total (T s : ℝ) : ℂ := ∫ t in Set.Ioi (0:ℝ), pulse T s t

def quotient (u v : ℝ) : ℂ :=
  let ρ := (1 / 2 : ℂ) + Complex.I * (u:ℂ)
  let ρ' := (1 / 2 : ℂ) + Complex.I * (v:ℂ)
  Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)

def cost (N : ℕ) (u v : ℝ) : ℂ :=
  let U := (N : ℝ) ^ 4
  let wdiff := Real.exp (-(u+v)/U) - (if u+v ≤ U then (1:ℝ) else 0)
  (wdiff:ℂ) * quotient u v *
    Complex.exp (Complex.I * ((u + v : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))

def block {n : ℕ} (N : ℕ) (γ : Fin n → ℝ) (a b : ℝ) : ℂ :=
  ∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
    a < γ p.1+γ p.2 ∧ γ p.1+γ p.2 ≤ b), cost N (γ p.1) (γ p.2)

def PieceEstimate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (n : ℕ) (γ : Fin n → ℝ), 16 ≤ N →
    (∀ j, 0 < γ j) →
    (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
    let U := (N : ℝ)^4
    ∀ (T a b : ℝ), 1 ≤ T → T ≤ a → a ≤ b → b ≤ 2*T → T ≤ 2*U*(Real.log U)^2 →
      (b ≤ U → ‖block N γ a b‖ ≤ C*(T/U)*(Real.log N)^2) ∧
      (U ≤ a → ‖block N γ a b‖ ≤ C*(U/T)*(Real.log N)^2)

def Target : Prop :=
RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ N →
      (∀ j : Fin n, 0 < γ j ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (N : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      |2 * (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n =>
            Real.rpow U (2 / 3 : ℝ) < (γ p.1 + γ p.2) / 2 ∧
            (γ p.1 + γ p.2) / 2 ≤ U * (Real.log U) ^ 2),
        let wdiff : ℝ := Real.exp (-(γ p.1 + γ p.2) / U) - (if γ p.1 + γ p.2 ≤ U then (1 : ℝ) else 0)
        let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.1 : ℂ)
        let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.2 : ℂ)
        (wdiff : ℂ) * G ρ ρ' *
          Complex.exp (Complex.I * ((γ p.1 + γ p.2 : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))).re|
        ≤ C * (Real.log (N : ℝ)) ^ 2

end
end WaveY
end

section
namespace WaveY
noncomputable section

def Fits {ι : Type*} (A B : Finset ι) (K : ι → ι → ℂ) (M : ℝ) : Prop :=
  ∀ a b : ι → ℂ, (∀ i ∈ A, ‖a i‖ ≤ 1) → (∀ i ∈ B, ‖b i‖ ≤ 1) →
    ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*K i j‖ ≤ M

def band (T l r s : ℝ) : ℂ := if l < s ∧ s ≤ r then total T s else 0

def discount (U : ℝ) (d : ℝ) (s : ℝ) : ℂ :=
  ((Real.exp (-s/U) - d : ℝ) : ℂ) / ((s:ℂ)*(1+Complex.I*(s:ℂ)))

def edgebound : Prop :=
  ∀ T c s : ℝ, 1 ≤ T → (1 ≤ c ∧ c ≤ 2) → 0 < s → s ≤ 4*T →
    ‖(if s ≤ T*c then total T s else 0) -
      ((∫ t in (0:ℝ)..c, pulse T s t) -
      (c:ℂ)*pulse T s c/(((1+10*Real.sqrt T-c:ℝ):ℂ)+Complex.I*((T*c-s:ℝ):ℂ)))‖ ≤
      10^9*Real.sqrt T/(Real.sqrt T+|T*c-s|)^2

def maskbound : Prop :=
  ∀ {n : ℕ} (A B : Finset (Fin n)) (u : Fin n → ℝ) (T L l r : ℝ),
    1 ≤ T → 0 < L → T ≤ l → l ≤ r → r ≤ 2*T →
    ((A.card:ℝ) ≤ 10*T*L) → ((B.card:ℝ) ≤ 10*T*L) →
    (∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ i ∈ A, 0 < u i ∧ u i ≤ 2*T) → (∀ i ∈ B, 0 < u i ∧ u i ≤ 2*T) →
    Fits A B (fun i j => band T l r (u i+u j)) (10^25*T*L^2)

def contractbound : Prop :=
  ∀ {n : ℕ} (A B : Finset (Fin n)) (u : Fin n → ℝ) (T U M : ℝ) (K : Fin n → Fin n → ℂ),
    1 ≤ T → 0 < U → 0 < M →
    (∀ i ∈ A, 0 < u i ∧ u i ≤ 2*T) → (∀ i ∈ B, 0 < u i ∧ u i ≤ 2*T) →
    ((∀ i ∈ A, T/2 ≤ u i) ∨ (∀ j ∈ B, T/2 ≤ u j)) →
    Fits A B K M →
    Fits A B (fun i j => discount U 1 (u i+u j) * K i j) (10*M/(T*U)) ∧
    Fits A B (fun i j => discount U 0 (u i+u j) * K i j) (10*M*U/T^3)

def rectbound : Prop :=
  ∀ {n : ℕ} (A B : Finset (Fin n)) (u : Fin n → ℝ) (N : ℕ) (T L l r : ℝ),
    0 < N → 1 ≤ T → 0 < L → T ≤ l → l ≤ r → r ≤ 2*T →
    ((A.card:ℝ) ≤ 10*T*L) → ((B.card:ℝ) ≤ 10*T*L) →
    (∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L) →
    (∀ i ∈ A, 0 < u i ∧ u i ≤ 2*T) → (∀ i ∈ B, 0 < u i ∧ u i ≤ 2*T) →
    ((∀ i ∈ A, T/2 ≤ u i) ∨ (∀ j ∈ B, T/2 ≤ u j)) →
    let U := (N : ℝ)^4
    let Z := ∑ i ∈ A, ∑ j ∈ B, if l < u i + u j ∧ u i + u j ≤ r then cost N (u i) (u j) else 0
    (r ≤ U → ‖Z‖ ≤ 10^40*(T/U)*L^2) ∧ (U ≤ l → ‖Z‖ ≤ 10^40*(U/T)*L^2)

end
end WaveY
end

section
namespace WaveY.Taper
open MeasureTheory Set
noncomputable section

def R (T : ℝ) : ℂ := (10 * Real.sqrt T : ℝ)
def D (T s t : ℝ) : ℂ := 1 - Complex.I*(s:ℂ) + (-z T) * (t:ℂ) + R T
def G (T s t : ℝ) : ℂ := (t:ℂ) * pulse T s t
def Q (T t : ℝ) : ℂ := (R T)^2 + (t:ℂ) * (-z T)

def P (T s t : ℝ) : ℂ :=
  G T s t / D T s t + R T * G T s t / D T s t ^ 2 +
    G T s t * Q T t / D T s t ^ 3

def E (T s t : ℝ) : ℂ :=
  (G T s t*(-z T)*(1-3*R T) - pulse T s t * R T^3) / D T s t ^ 3 -
    3*(G T s t * Q T t)*(-z T) / D T s t ^ 4

theorem G_deriv {T s t : ℝ} (ht : 0 < t) :
    HasDerivAt (G T s) (pulse T s t * (D T s t - R T)) t := by
  have hc : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have he := (hc.const_mul (-z T)).cexp
  have ho := (((Real.hasDerivAt_log ht.ne').const_mul s).ofReal_comp.const_mul
    (-Complex.I)).cexp
  convert hc.mul (he.mul ho) using 1
  all_goals try rfl
  simp only [pulse, osc, D, Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_inv]
  have hne := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp
  ring

private theorem alg (k d w r t : ℂ) (h : d ≠ 0) :
    (k*(d-r)*d-(t*k)*w)/d^2 +
      (r*(k*(d-r))*d^2-r*(t*k)*(2*d^(2-1)*w))/(d^2)^2 +
      ((k*(d-r)*(r^2+t*w) + (t*k)*w)*d^3-(t*k)*(r^2+t*w)*(3*d^(3-1)*w))/(d^3)^2 =
    k + (((t*k)*w*(1-3*r) - k*r^3) / d^3 - 3*((t*k)*(r^2+t*w))*w/d^4) := by
  norm_num
  field_simp
  ring

theorem P_deriv {T s t : ℝ} (ht : 0 < t) (hd : D T s t ≠ 0) :
    HasDerivAt (P T s) (pulse T s t + E T s t) t := by
  have hc : HasDerivAt (fun x : ℝ => (x:ℂ)) (1:ℂ) t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have e : HasDerivAt (D T s) (-z T) t := by
    unfold D
    simpa only [mul_one] using
      (((hc.const_mul (-z T)).const_add (1 - Complex.I*(s:ℂ))).add_const (R T))
  have q : HasDerivAt (Q T) (-z T) t := by
    unfold Q
    simpa only [one_mul] using (hc.mul_const (-z T)).const_add ((R T)^2)
  have g := G_deriv (T := T) (s := s) ht
  have hp := ((g.div e hd).add ((g.const_mul (R T)).div (e.pow 2) (pow_ne_zero 2 hd))).add
    ((g.mul q).div (e.pow 3) (pow_ne_zero 3 hd))
  have ha := alg (pulse T s t) (D T s t) (-z T) (R T) t hd
  simp only [Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply, Q, G] at hp
  rw [ha] at hp
  exact hp

theorem pulse_norm (T s t : ℝ) : ‖pulse T s t‖ = Real.exp (-t) := by
  simp [pulse, osc, z, Complex.norm_exp, Complex.mul_re]

theorem R_norm (T : ℝ) : ‖R T‖ = 10 * Real.sqrt T := by
  exact (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))

theorem z_norm {T : ℝ} (hT : 1 ≤ T) : ‖-z T‖ ≤ 2*T := by
  rw [norm_neg, z]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_one, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ T)]
  linarith

theorem D_size {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T) (t : ℝ) :
    Real.sqrt T ≤ ‖D T s t‖ ∧ Real.sqrt T + |T*t-s| ≤ 2*‖D T s t‖ := by
  have him : |T*t-s| ≤ ‖D T s t‖ := by
    convert Complex.abs_im_le_norm (D T s t) using 2
    simp [D,R,z,Complex.mul_im]
    ring
  suffices h : Real.sqrt T ≤ ‖D T s t‖ from ⟨h, by linarith⟩
  rcases le_or_gt t 6 with ht | ht
  · have hre := Complex.re_le_norm (D T s t)
    have re : (D T s t).re = 1-t+10*Real.sqrt T := by
      simp [D, R, z, Complex.mul_re]
      ring
    rw [re] at hre
    linarith [Real.one_le_sqrt.mpr hT]
  · exact le_trans (show Real.sqrt T ≤ T*t-s by
      nlinarith [Real.sq_sqrt (show 0 ≤ T by linarith), Real.one_le_sqrt.mpr hT]) ((le_abs_self _).trans him)

theorem D_ne {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T) (t : ℝ) : D T s t ≠ 0 :=
  norm_pos_iff.mp ((Real.sqrt_pos.2 (by linarith)).trans_le (D_size hT hs t).1)

theorem G_norm {T s t : ℝ} (ht : 0 ≤ t) : ‖G T s t‖ ≤ 1 ∧ ‖G T s t‖*t ≤ 4 := by
  rw [G, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht, pulse_norm, Real.exp_neg]
  constructor
  · rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp t]
  · rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp (t/2)
    rw [show t = t/2+t/2 by ring, Real.exp_add]
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ t/2+1) h 2]

theorem GQ_norm {T s t : ℝ} (hT : 1 ≤ T) (ht : 0 ≤ t) :
    ‖G T s t*Q T t‖ ≤ 108*T := by
  have h := G_norm (T := T) (s := s) ht
  rw [norm_mul, Q]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_pow, R_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht,
    mul_pow, Real.sq_sqrt (by linarith : 0 ≤ T), mul_add, ← mul_assoc _ t]
  nlinarith only [mul_le_mul_of_nonneg_right h.1 (by linarith : 0 ≤ T),
    mul_le_mul h.2 (z_norm hT) (norm_nonneg _) (by norm_num)]
end
end WaveY.Taper
end

section
namespace WaveY.Taper
noncomputable section

private theorem cubic {r q d : ℝ} (hr : 0 < r) (hq : 0 < q) (hd : r ≤ d)
    (he : q ≤ 2*d) :
    1062*r^3/d^3 + 648*r^4/d^4 ≤ 10^6*r^3/q^3 := by
  have hd0 := hr.trans_le hd
  calc
    _ ≤ 1062*r^3/d^3 + 648*r^3/d^3 := by
      apply add_le_add le_rfl
      rw [show 648*r^4/d^4 = (648*r^3/d^3)*(r/d) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hd0).mpr hd)
    _ = 1710*r^3/d^3 := by ring
    _ = 13680*r^3/(2*d)^3 := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem quadratic {r q d : ℝ} (hr : 0 < r) (hq : 0 < q) (hd : r ≤ d)
    (he : q ≤ 2*d) :
    10*r/d^2 + 108*r^2/d^3 ≤ 10^5*r/q^2 := by
  have hd0 := hr.trans_le hd
  calc
    _ ≤ 10*r/d^2 + 108*r/d^2 := by
      apply add_le_add le_rfl
      rw [show 108*r^2/d^3 = (108*r/d^2)*(r/d) by field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hd0).mpr hd)
    _ = 118*r/d^2 := by ring
    _ = 472*r/(2*d)^2 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem E_le {T s t : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T) (ht : 0 ≤ t) :
    ‖E T s t‖ ≤ 10^6*Real.sqrt T^3/(Real.sqrt T + |T*t-s|)^3 := by
  have h0 : 0 < T := by linarith
  have hr := Real.sqrt_pos.mpr h0
  have hr2 := Real.sq_sqrt h0.le
  have ha : ‖G T s t*(-z T)*(1-3*R T) - pulse T s t * R T^3‖ ≤ 1062 * Real.sqrt T^3 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_pow, R_norm]
    have hb : ‖1-3*R T‖ ≤ 31 * Real.sqrt T := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_one, R_norm]
      norm_num
      linarith [Real.one_le_sqrt.mpr hT]
    have hk : ‖pulse T s t‖ ≤ 1 := by rw [pulse_norm]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hw : ‖-z T‖ ≤ 2*Real.sqrt T^2 := by rw [hr2]; exact z_norm hT
    calc
      _ ≤ 1*(2*Real.sqrt T^2)*(31*Real.sqrt T)+1*(10*Real.sqrt T)^3 :=
        (add_le_add (mul_le_mul (mul_le_mul (G_norm ht).1 hw (norm_nonneg _) (by norm_num))
          hb (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hk (by positivity)))
      _ = _ := by ring
  have hb : ‖3*(G T s t * Q T t)*(-z T)‖ ≤ 648*Real.sqrt T^4 := by
    rw [norm_mul,norm_mul]
    rw [show ‖(3:ℂ)‖ = 3 by norm_num]
    calc
      _ ≤ 3*(108*T)*(2*T) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (GQ_norm hT ht) (by norm_num)) (z_norm hT)
          (norm_nonneg _) (by positivity)
      _ = _ := by rw [show Real.sqrt T^4 = T^2 by rw [show Real.sqrt T^4 = (Real.sqrt T^2)^2 by ring, hr2]]; ring
  obtain ⟨hd,he⟩ := D_size hT hs t
  unfold E
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow, norm_pow]
  exact le_trans (add_le_add (div_le_div_of_nonneg_right ha (by positivity))
    (div_le_div_of_nonneg_right hb (by positivity))) (cubic hr (by positivity) hd he)

theorem P_le {T s t : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T) (ht : 0 ≤ t) :
    ‖P T s t - G T s t / D T s t‖ ≤ 10^5*Real.sqrt T/(Real.sqrt T + |T*t-s|)^2 := by
  have h0 : 0 < T := by linarith
  have hr := Real.sqrt_pos.mpr h0
  obtain ⟨hd,he⟩ := D_size hT hs t
  rw [P, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, R_norm, norm_pow, norm_pow]
  have ha : 10*Real.sqrt T*‖G T s t‖ ≤ 10*Real.sqrt T :=
    mul_le_of_le_one_right (by positivity) (G_norm ht).1
  have hb : ‖G T s t * Q T t‖ ≤ 108*Real.sqrt T^2 := by
    rw [Real.sq_sqrt h0.le]
    exact GQ_norm hT ht
  exact le_trans (add_le_add (div_le_div_of_nonneg_right ha (by positivity))
    (div_le_div_of_nonneg_right hb (by positivity))) (quadratic hr (by positivity) hd he)

end
end WaveY.Taper
end

section
namespace WaveY.Taper
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

private theorem pulse_meas (T s : ℝ) : Measurable (pulse T s) := by
  unfold pulse osc
  fun_prop

theorem pulse_Ioi (T s a : ℝ) : IntegrableOn (pulse T s) (Ioi a) := by
  refine (integrableOn_exp_neg_Ioi a).mono' (pulse_meas T s).aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => (pulse_norm _ _ _).le

private theorem G_cont (T s : ℝ) : ContinuousOn (G T s) (Ici 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rcases (show 0 ≤ x from hx).eq_or_lt with rfl | h
  · rw [ContinuousAt, show G T s 0 = 0 by simp [G], tendsto_zero_iff_norm_tendsto_zero]
    have h : ContinuousAt (fun t : ℝ => |t| * Real.exp (-t)) 0 := by fun_prop
    simpa only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, pulse_norm,
      abs_zero, zero_mul, Function.comp_def] using h.tendsto
  exact (G_deriv h).continuousAt

private theorem P_cont {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T) : ContinuousOn (P T s) (Ici 0) := by
  have h := G_cont T s
  have hg : ContinuousOn (D T s) (Ici 0) := by unfold D; fun_prop
  have hq : ContinuousOn (Q T) (Ici 0) := by unfold Q; fun_prop
  have hd := D_ne hT hs
  exact ((h.div hg (fun t _ => hd t)).add
    ((continuousOn_const.mul h).div (hg.pow 2) (fun t _ => pow_ne_zero _ (hd t)))).add
    ((h.mul hq).div (hg.pow 3) (fun t _ => pow_ne_zero _ (hd t)))

private theorem E_meas (T s : ℝ) : Measurable (E T s) := by
  have h := pulse_meas T s
  unfold E G Q D
  fun_prop

theorem subtract_bound {T s a b : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖(∫ t in a..b, pulse T s t) - (P T s b - P T s a)‖ ≤
    ∫ t in a..b, 10^6*Real.sqrt T^3/(Real.sqrt T + |T*t-s|)^3 := by
  have hr := Real.sqrt_pos.mpr (show 0 < T by linarith)
  let H (t : ℝ) := 10^6*Real.sqrt T^3/(Real.sqrt T + |T*t-s|)^3
  have hb : IntervalIntegrable H volume a b := by
    have hc : Continuous H := by
      unfold H
      have hd : Continuous (fun t : ℝ => (Real.sqrt T + |T*t-s|)^3) := by fun_prop
      exact continuous_const.div hd (fun t => pow_ne_zero 3 ((add_pos_of_pos_of_nonneg hr (abs_nonneg (T*t-s))).ne'))
    exact hc.intervalIntegrable _ _
  have hk : IntervalIntegrable (pulse T s) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (pulse_Ioi T s a).mono_set Ioc_subset_Ioi_self
  have hg : IntervalIntegrable (E T s) volume a b := by
    apply hb.mono_fun' (E_meas T s).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_uIoc (a := a) (b := b))] with t ht
    rw [uIoc_of_le hab] at ht
    exact E_le hT hs (ha.trans ht.1.le)
  have hf : (∫ t in a..b, pulse T s t + E T s t) = P T s b - P T s a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      ((P_cont hT hs).mono (fun t ht => ha.trans ht.1))
      (fun t ht => P_deriv (ha.trans_lt ht.1) (D_ne hT hs _)) (hk.add hg)
  rw [intervalIntegral.integral_add hk hg] at hf
  rw [← hf, sub_add_cancel_left, norm_neg]
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hb
  exact Eventually.of_forall (fun t ht => E_le hT hs (ha.trans ht.1.le))

theorem tends_GD {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T) :
    Tendsto (fun t => G T s t / D T s t) atTop (𝓝 0) := by
  have hD : Tendsto (fun t => ‖D T s t‖) atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [eventually_ge_atTop (max 0 (2*y+s))] with t ht
    have hm := (D_size hT hs t).2
    nlinarith [le_abs_self (T*t-s), Real.sqrt_nonneg T, le_trans (le_max_left 0 (2*y+s)) ht,
      le_trans (le_max_right 0 (2*y+s)) ht]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ (tendsto_inv_atTop_zero.comp hD)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [norm_div, div_eq_mul_inv]
  exact mul_le_of_le_one_left (by positivity) (G_norm ht).1

end
end WaveY.Taper
end

section
namespace WaveY.Taper

theorem side {T s a b q : ℝ} (hT : 1 ≤ T) (hab : a ≤ b)
    (h : (s ≤ T*a ∧ q = T*a-s) ∨ (T*b ≤ s ∧ q = s-T*b)) :
    (∫ t in a..b, 10^6*Real.sqrt T^3/(Real.sqrt T + |T*t-s|)^3) ≤
      10^6*Real.sqrt T/(Real.sqrt T + q)^2 := by
  have htp : 0 < T := by linarith
  have hp : 0 < Real.sqrt T := Real.sqrt_pos.mpr htp
  have ht : Real.sqrt T^3 = T * Real.sqrt T := by rw [pow_succ, Real.sq_sqrt htp.le]
  let D := (10^6/2:ℝ) * Real.sqrt T
  let g := fun t : ℝ => 10^6*Real.sqrt T^3/(Real.sqrt T + |T*t-s|)^3
  have hc : Continuous g := by
    unfold g
    have hden : Continuous (fun t : ℝ => (Real.sqrt T + |T*t-s|)^3) := by fun_prop
    exact continuous_const.div hden (fun t => pow_ne_zero 3 (ne_of_gt (add_pos_of_pos_of_nonneg hp (abs_nonneg (T*t-s)))))
  have hi : IntervalIntegrable g MeasureTheory.volume a b := hc.intervalIntegrable a b
  have hl (v : ℝ) : 0 ≤ D / v^2 := by unfold D; positivity
  rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · let F := fun t : ℝ => -D/(Real.sqrt T + (T*t-s))^2
    have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) : HasDerivAt F (g x) x := by
      rw [Set.uIcc_of_le hab] at hx
      have he : 0 ≤ T*x-s := sub_nonneg.mpr (hs.trans
        (mul_le_mul_of_nonneg_left hx.1 htp.le))
      have hn : 0 < Real.sqrt T + (T*x-s) := by positivity
      have h' : HasDerivAt (fun t : ℝ => Real.sqrt T + (T*t-s)) T x :=
        (((hasDerivAt_id' x).const_mul T).sub_const s).const_add _ |>.congr_deriv (by simp)
      unfold F g
      rw [abs_of_nonneg he]
      convert (hasDerivAt_const x (-D)).div (h'.pow 2)
        (pow_ne_zero 2 hn.ne') using 1
      unfold D
      simp only [Pi.pow_apply]
      field_simp
      rw [ht]
      norm_num
      ring
    change (∫ t in a..b, g t) ≤ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    unfold F
    rw [neg_div, neg_div]
    have he : 10^6*Real.sqrt T = 2*D := by dsimp [D]; ring
    rw [he, mul_div_assoc 2 D]
    linarith [hl (Real.sqrt T + (T*b-s)), hl (Real.sqrt T + (T*a-s))]
  · let F := fun t : ℝ => D/(Real.sqrt T + (s-T*t))^2
    have hd (x : ℝ) (hx : x ∈ Set.uIcc a b) : HasDerivAt F (g x) x := by
      rw [Set.uIcc_of_le hab] at hx
      have he : T*x ≤ s := (mul_le_mul_of_nonneg_left hx.2 htp.le).trans hs
      have hn : 0 < Real.sqrt T + (s-T*x) := add_pos_of_pos_of_nonneg hp (sub_nonneg.mpr he)
      have h' : HasDerivAt (fun t : ℝ => Real.sqrt T + (s-T*t)) (-T) x :=
        (((hasDerivAt_id' x).const_mul T).const_sub s).const_add _ |>.congr_deriv (by simp)
      unfold F g
      rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub]
      convert (hasDerivAt_const x D).div (h'.pow 2)
        (pow_ne_zero 2 hn.ne') using 1
      unfold D
      simp only [Pi.pow_apply]
      field_simp
      rw [ht]
      norm_num
      ring
    change (∫ t in a..b, g t) ≤ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
    unfold F
    have he : 10^6*Real.sqrt T = 2*D := by dsimp [D]; ring
    rw [he, mul_div_assoc 2 D]
    linarith [hl (Real.sqrt T + (s-T*b)), hl (Real.sqrt T + (s-T*a))]

end WaveY.Taper
end

section
namespace WaveY.Taper
noncomputable section
open Set MeasureTheory Filter
open scoped Topology

theorem enclosure {T s a b q : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h : (s ≤ T*a ∧ q = T*a-s) ∨ (T*b ≤ s ∧ q = s-T*b)) :
    ‖(∫ t in a..b, pulse T s t) - (G T s b / D T s b - G T s a / D T s a)‖ ≤
      10^9*Real.sqrt T/(Real.sqrt T+q)^2 := by
  have ht : 0 < T := by linarith
  have hq : 0 ≤ q := by rcases h with h|h <;> linarith [h.1,h.2]
  have hp (t : ℝ) (hm : t ∈ Icc a b) :
      ‖P T s t - G T s t / D T s t‖ ≤ 10^5*Real.sqrt T/(Real.sqrt T+q)^2 := by
    have hqt : q ≤ |T*t-s| := by
      rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
      · exact le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hm.1 ht.le) s) (le_abs_self _)
      · refine le_trans ?_ (neg_le_abs (T*t-s))
        linarith [mul_le_mul_of_nonneg_left hm.2 ht.le]
    refine (P_le hT hs (ha.trans hm.1)).trans ?_
    have hr := Real.sqrt_pos.mpr ht
    gcongr
  have hb := (subtract_bound hT hs ha hab).trans (side hT hab h)
  rw [show (∫ t in a..b, pulse T s t) - (G T s b / D T s b - G T s a / D T s a) =
    ((∫ t in a..b, pulse T s t) - (P T s b - P T s a)) +
      ((P T s b - G T s b / D T s b) - (P T s a - G T s a / D T s a)) by abel]
  refine (norm_add_le _ _).trans
    ((add_le_add hb ((norm_sub_le _ _).trans
      (add_le_add (hp b (right_mem_Icc.mpr hab)) (hp a (left_mem_Icc.mpr hab))))).trans ?_)
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [Real.sqrt_nonneg T]

private theorem tail {T s c : ℝ} (hT : 1 ≤ T) (hs : s ≤ 4*T)
    (hc : 0 ≤ c) (h : s ≤ T*c) :
    ‖(∫ t in Ioi c, pulse T s t) - (0 - G T s c / D T s c)‖ ≤
      10^9*Real.sqrt T/(Real.sqrt T+(T*c-s))^2 := by
  have hi := intervalIntegral_tendsto_integral_Ioi c (pulse_Ioi T s c) tendsto_id
  refine le_of_tendsto (hi.sub ((tends_GD hT hs).sub_const (G T s c / D T s c))).norm ?_
  filter_upwards [eventually_ge_atTop c] with b hb
  exact enclosure hT hs hc hb (.inl ⟨h,rfl⟩)

theorem edge : edgebound := by
  intro T c s hT hc _ hs
  have hd : D T s c = ((1+10*Real.sqrt T-c:ℝ):ℂ) + Complex.I*((T*c-s:ℝ):ℂ) := by
    simp only [D, z, R, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one]
    ring
  have hc' : 0 ≤ c := by linarith [hc.1]
  rw [← hd, ← G]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), total, ← intervalIntegral.integral_Ioi_sub_Ioi
        (pulse_Ioi T s 0) hc']
    convert tail hT hs hc' h using 2
    abel
  · have h' := enclosure hT hs (le_refl (0:ℝ)) hc' (q := s-T*c) (Or.inr ⟨(not_le.mp h).le,rfl⟩)
    rw [zero_sub, norm_neg, abs_of_nonpos (sub_nonpos.mpr (not_le.mp h).le), neg_sub]
    rwa [show G T s 0 = 0 by simp [G], zero_div, sub_zero] at h'

end
end WaveY.Taper
end

section
namespace WaveY
open Finset
noncomputable section

private lemma unit_annulus {ι : Type*} (L : ℝ) (A : Finset ι) (u : ι → ℝ)
    (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (y : ℝ) (n : ℕ) :
    ((A.filter fun i => ⌊|u i-y|⌋₊ = n).card : ℝ) ≤ 3*L := by
  classical
  let D := fun x : ℝ => A.filter fun i => x ≤ u i ∧ u i < x+1
  let B := D (y+n)
  let C := D (y-n-1)
  let E := D (y-n)
  have hs : (A.filter fun i => ⌊|u i-y|⌋₊ = n) ⊆ (B ∪ C) ∪ E := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have h1 := Nat.floor_le (abs_nonneg (u i-y))
    have h2 := Nat.lt_floor_add_one |u i-y|
    rw [he] at h1 h2
    simp only [B,C,E,D,mem_union,mem_filter,hi,true_and]
    rcases le_total y (u i) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h1 h2
      exact Or.inl (Or.inl ⟨by linarith,by linarith⟩)
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at h1 h2
      by_cases heq : u i = y-n
      · exact Or.inr ⟨heq.ge,by linarith⟩
      · exact Or.inl (Or.inr ⟨by linarith,by linarith [lt_of_le_of_ne (show u i ≤ y-n by linarith) heq]⟩)
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le B C) E.card))
  calc
    _ ≤ (B.card:ℝ)+C.card+E.card := by exact_mod_cast hh
    _ ≤ L+L+L := add_le_add (add_le_add (dens _) (dens _)) (dens _)
    _ = _ := by ring

private lemma unit_decay (R d : ℝ) (hR : 1 ≤ R) (hd : 0 ≤ d) :
    R / (R+d)^2 ≤ 2*(R/(R+⌊d⌋₊)-R/(R+↑(⌊d⌋₊+1))) := by
  have hpos : 0 < R := by linarith
  have h₀ : 0 ≤ (⌊d⌋₊:ℝ) := by positivity
  calc
    _ ≤ R / (R+⌊d⌋₊)^2 := by
      gcongr
      exact Nat.floor_le hd
    _ ≤ _ := by
      push_cast
      rw [div_sub_div _ _ (by positivity : R + (⌊d⌋₊:ℝ) ≠ 0)
        (by positivity : R + ((⌊d⌋₊:ℝ) + 1) ≠ 0)]
      field_simp
      nlinarith [mul_nonneg hpos.le (show 0 ≤ R+⌊d⌋₊-1 by linarith)]

lemma poisson_core {ι : Type*} (L : ℝ) (A : Finset ι) (u : ι → ℝ)
    (hL : 0 < L) (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (R y : ℝ) (hR : 1 ≤ R) : (∑ i∈A, R / (R + |u i-y|)^2) ≤ 6 * L := by
  let f : ι → ℕ := fun i => ⌊|u i-y|⌋₊
  let N := A.sup f + 1
  let g : ℕ → ℝ := fun n => R/(R+(n:ℝ))
  have hR' : 0 < R := by linarith
  have hmap : ∀ i ∈ A, f i ∈ range N := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  calc
    _ ≤ ∑ i∈A, 2*(g (f i) - g (f i+1)) :=
      sum_le_sum fun i _ => unit_decay R _ hR (abs_nonneg _)
    _ = ∑ n ∈ range N, ∑ i ∈ A with f i = n, 2*(g (f i)-g (f i+1)) :=
      (sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ n ∈ range N, 6*L*(g n - g (n+1)) := by
      refine sum_le_sum fun n _ => ?_
      have hg : 0 ≤ g n - g (n+1) := by
        apply sub_nonneg.mpr
        unfold g
        gcongr
        omega
      calc
        _ = ((A.filter fun i => f i=n).card:ℝ) * (2*(g n-g (n+1))) := by
          rw [← nsmul_eq_mul,← sum_const]
          exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
        _ ≤ 3*L*(2*(g n-g (n+1))) :=
          mul_le_mul_of_nonneg_right (unit_annulus L A u dens y n) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_range_sub']
      have hg : 0 ≤ g N := by unfold g; positivity
      rw [show g 0 = 1 by simp [g,hR'.ne']]
      nlinarith [mul_nonneg hL.le hg]

theorem poisson_bound {ι : Type*} (L : ℝ) (A : Finset ι) (u : ι → ℝ)
    (hL : 0 < L) (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (R y : ℝ) (hR : 1 ≤ R) : (∑ i∈A, R / (R + |u i-y|)^2) ≤ 10^6 * L :=
  (poisson_core L A u hL dens R y hR).trans (by norm_num; linarith)
end
end WaveY
end

section
namespace WaveY
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

def kd (R d t : ℝ) : ℂ := (Real.exp (-R*|t|):ℂ) *
  Complex.exp (Complex.I*((d*t:ℝ):ℂ))

theorem kd_integral (R d : ℝ) (h : 0 < R) :
    Integrable (kd R d) ∧
    (∫ t : ℝ, kd R d t) = ((2 * R / (R^2 + d^2) : ℝ) : ℂ) := by
  let v : ℂ := (R:ℂ)+Complex.I*(d:ℂ)
  let w : ℂ := -(R:ℂ)+Complex.I*(d:ℂ)
  have hv : 0 < v.re := by simpa [v]
  have hw : w.re < 0 := by simpa [w]
  have e1 : Set.EqOn (kd R d) (fun t : ℝ => Complex.exp (v*t)) (Set.Iic 0) := by
    intro t ht
    simp only [kd,v,abs_of_nonpos (Set.mem_Iic.mp ht),Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast;ring
  have e2 : Set.EqOn (kd R d) (fun t : ℝ => Complex.exp (w*t)) (Set.Ioi 0) := by
    intro t ht
    simp only [kd,w,abs_of_pos (Set.mem_Ioi.mp ht),Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast;ring
  have h1 := (integrableOn_exp_mul_complex_Iic hv 0).congr_fun e1.symm measurableSet_Iic
  have h2 := (integrableOn_exp_mul_complex_Ioi hw 0).congr_fun e2.symm measurableSet_Ioi
  refine ⟨by simpa [Set.Iic_union_Ioi] using integrableOn_union.mpr ⟨h1,h2⟩, ?_⟩
  rw [← intervalIntegral.integral_Iic_add_Ioi h1 h2,
      setIntegral_congr_fun measurableSet_Iic e1, setIntegral_congr_fun measurableSet_Ioi e2,
      integral_exp_mul_complex_Iic hv,integral_exp_mul_complex_Ioi hw]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_div,neg_div]
  apply Complex.ext
  all_goals first | rw [Complex.ofReal_re] | rw [Complex.ofReal_im]
  · simp [Complex.inv_re,Complex.normSq_apply,v,w]
    ring
  · simp [Complex.inv_im,Complex.normSq_apply,v,w]

theorem kd_bound (R d : ℝ) (h : 0 < R) :
    ‖∫ t : ℝ, kd R d t‖ ≤ 4 * (R/(R+|d|)^2) := by
  rw [(kd_integral R d h).2,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  field_simp
  nlinarith [sq_nonneg (R-|d|),sq_abs d]

end
end WaveY
end

section
namespace WaveY
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*}

def harmonic (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ A, a i * Complex.exp (Complex.I*((u i*t:ℝ):ℂ))

private theorem harmonic_square (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ) (R t : ℝ) :
    ((Real.exp (-R*|t|)*‖harmonic A u a t‖^2:ℝ):ℂ) =
    ∑ i ∈ A, ∑ j ∈ A, (a i*conj (a j))*kd R (u i-u j) t := by
  rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
      harmonic,map_sum,sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [kd,map_mul,← Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal]
  rw [show Complex.I*(((u i-u j)*t:ℝ):ℂ) =
      Complex.I*((u i*t:ℝ):ℂ)+ -Complex.I*((u j*t:ℝ):ℂ) by push_cast;ring,
    Complex.exp_add]
  ring

lemma res_core (L : ℝ) (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ)
    (hL : 0 < L) (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (R : ℝ) (hR : 1 ≤ R) :
    Integrable (fun t : ℝ => Real.exp (-R*|t|)*‖harmonic A u a t‖^2) ∧
    (∫ t : ℝ, Real.exp (-R*|t|)*‖harmonic A u a t‖^2) ≤ 24*(A.card:ℝ)*L := by
  have hR' : 0 < R := by linarith
  let ff (i j : ι) (t : ℝ) := a i * conj (a j) * kd R (u i-u j) t
  have h1 (i j : ι) : Integrable (ff i j) :=
    ((kd_integral _ _ hR').1.const_mul _)
  have h2 (i : ι) : Integrable (fun t => ∑ j ∈ A, ff i j t) :=
    integrable_finsetSum A fun j _ => h1 i j
  have h3 : Integrable (fun t => ∑ i ∈ A, ∑ j ∈ A, ff i j t) :=
    integrable_finsetSum A fun i _ => h2 i
  have eq : (fun t : ℝ => ((Real.exp (-R*|t|)*‖harmonic A u a t‖^2:ℝ):ℂ)) =
      fun t => ∑ i ∈ A, ∑ j ∈ A, ff i j t := funext (harmonic_square A u a R)
  constructor
  · rw [← eq] at h3
    refine h3.norm.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Complex.norm_real,Real.norm_eq_abs]
    exact abs_of_nonneg (by positivity)
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,← integral_complex_ofReal,eq,
      integral_finsetSum A (f:=fun i t => ∑ j ∈ A, ff i j t) (fun i _ => h2 i)]
  apply le_trans (norm_sum_le _ _)
  have row (i : ι) (hi : i ∈ A) : ‖∫ t, ∑ j ∈ A, ff i j t‖ ≤ 24*L := by
    rw [integral_finsetSum A (f:=ff i) (fun j _ => h1 i j)]
    apply le_trans (norm_sum_le _ _)
    calc
      _ ≤ ∑ j ∈ A, 4*(R/(R+|u j-u i|)^2) := by
        refine sum_le_sum fun j hj => ?_
        unfold ff
        rw [integral_const_mul,norm_mul,norm_mul,Complex.norm_conj,abs_sub_comm (u j)]
        apply le_trans _ (kd_bound R (u i-u j) hR')
        exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) (ha i hi)).trans (ha j hj))
      _ ≤ 24*L := by
        rw [← mul_sum]
        linarith [poisson_core L A u hL dens R (u i) hR]
  refine (sum_le_sum row).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem res_sieve (L : ℝ) (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ)
    (hL : 0 < L) (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (R : ℝ) (hR : 1 ≤ R) :
    (∫ t : ℝ, Real.exp (-R*|t|) *
    ‖∑ i∈A, a i * Complex.exp (Complex.I*((u i*t:ℝ):ℂ))‖^2) ≤ 10^6 * A.card * L := by
  apply (res_core L A u a hL dens ha R hR).2.trans
  gcongr
  norm_num
end
end WaveY
end

section
namespace WaveY
open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section

variable {ι : Type*}

def signal (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ A, a i * osc (u i) t

theorem osc_norm (u t : ℝ) : ‖osc u t‖ = 1 := by
  simp [osc,Complex.norm_exp]

lemma signal_integrable (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * ‖signal A u a t‖^2) (Set.Ioi 0) := by
  have h := (integrableOn_exp_neg_Ioi (0:ℝ)).mul_const ((A.card:ℝ)^2)
  refine h.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · unfold signal osc
    fun_prop
  · rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hb : ‖signal A u a t‖ ≤ (A.card:ℝ) := by
      apply le_trans (norm_sum_le _ _)
      calc
        _ ≤ ∑ _i ∈ A, (1:ℝ) := sum_le_sum fun i hi => by
          rw [norm_mul,osc_norm,mul_one]
          exact ha i hi
        _ = _ := by simp
    exact pow_le_pow_left₀ (norm_nonneg _) hb _

private lemma log_weight (x : ℝ) :
    Real.exp x * Real.exp (-Real.exp x) ≤ 2 * Real.exp (-1*|x|) := by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,neg_one_mul,neg_neg,mul_comm (Real.exp x)]
    have hh := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_pos x).le)
    exact mul_le_mul_of_nonneg_right (hh.trans (by norm_num)) (Real.exp_pos _).le
  · rw [abs_of_nonneg h,neg_one_mul,Real.exp_neg,Real.exp_neg]
    have hh := Real.pow_div_factorial_le_exp _ (Real.exp_pos x).le 2
    norm_num at hh
    field_simp
    linarith

private lemma signal_harmonic (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ) (x : ℝ) :
    ‖signal A u a (Real.exp x)‖ = ‖harmonic A u (fun i => conj (a i)) x‖ := by
  rw [← Complex.norm_conj]
  unfold signal harmonic osc
  simp only [Real.log_exp,map_sum,map_mul,← Complex.exp_conj,map_neg,Complex.conj_I,
    Complex.conj_ofReal,neg_neg]

theorem large_sieve (L : ℝ) (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ)
    (hL : 0 < L) (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) :
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-t)*‖∑ i∈A, a i * osc (u i) t‖^2) ≤
      10^6 * A.card * L := by
  let b : ι → ℂ := fun i => conj (a i)
  have hb : ∀ i ∈ A, ‖b i‖ ≤ 1 := fun i hi => by
    unfold b; rw [Complex.norm_conj]
    exact ha i hi
  obtain ⟨hi,hu⟩ := res_core L A u b hL dens hb 1 le_rfl
  change (∫ t in Set.Ioi (0:ℝ), Real.exp (-t)*‖signal A u a t‖^2) ≤ _
  rw [← integral_comp_exp]
  refine (integral_mono_of_nonneg ?_ (hi.const_mul 2) ?_).trans ?_
  · exact Filter.Eventually.of_forall fun x => by
      simp only [Pi.zero_apply,smul_eq_mul]
      positivity
  · refine Filter.Eventually.of_forall fun x => ?_
    simp only [smul_eq_mul,signal_harmonic,b,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (log_weight x) (sq_nonneg _)
  · rw [integral_const_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) A.card) hL.le]
end
end WaveY
end

section
namespace WaveY
open Finset MeasureTheory
noncomputable section

variable {ι : Type*}

lemma rectangle_integral (A B : Finset ι) (a b : ι → ℂ) (g : ℝ → ℂ)
    (f : ι → ℝ → ℂ) (μ : Measure ℝ)
    (h : ∀ i j : ι, Integrable (fun t => g t*(f i t*f j t)) μ) :
    (∑ i∈A, ∑ j∈B, a i*b j*(∫ t, g t*(f i t*f j t) ∂μ)) =
      ∫ t, g t*((∑ i ∈ A, a i*f i t)*(∑ j ∈ B, b j*f j t)) ∂μ := by
  let W (i j : ι) (t : ℝ) := a i*b j*(g t*(f i t*f j t))
  have hi (i j : ι) : Integrable (W i j) μ := (h i j).const_mul _
  have hi' (i : ι) : Integrable (fun t => ∑ j∈B, W i j t) μ :=
    integrable_finsetSum B fun j _ => hi i j
  have he (t : ℝ) : g t*((∑ i ∈ A, a i*f i t)*(∑ j ∈ B, b j*f j t)) =
      ∑ i∈A, ∑ j∈B, W i j t := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by unfold W;ring
  simp_rw [he]
  rw [integral_finsetSum A (f:=fun i t => ∑ j ∈ B, W i j t) (fun i _ => hi' i)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum B (f:=W i) (fun j _ => hi i j)]
  exact sum_congr rfl fun j _ => (integral_const_mul _ _).symm

lemma rectangle_cost (μ : Measure ℝ) (w : ℝ → ℝ) (g F G : ℝ → ℂ)
    (hw : ∀ t, 0 ≤ w t) (hg : ∀ᵐ t ∂μ, ‖g t‖ ≤ 2*w t)
    (hf : Integrable (fun t => w t * ‖F t‖^2) μ)
    (hj : Integrable (fun t => w t * ‖G t‖^2) μ) :
    ‖∫ t, g t * (F t * G t) ∂μ‖ ≤
      (∫ t, w t * ‖F t‖^2 ∂μ) + ∫ t, w t * ‖G t‖^2 ∂μ := by
  rw [← integral_add hf hj]
  apply norm_integral_le_of_norm_le (hf.add hj)
  filter_upwards [hg] with t ht
  simp only [Pi.add_apply,norm_mul]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ ‖F t‖ * ‖G t‖)).trans ?_
  linarith [mul_nonneg (hw t) (sq_nonneg (‖F t‖ - ‖G t‖))]

lemma osc_add (u v t : ℝ) : osc (u+v) t = osc u t * osc v t := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast;ring

lemma md_norm (T t : ℝ) : ‖Complex.exp (-z T*(t:ℂ))‖ = Real.exp (-t) := by
  simp [z,Complex.norm_exp]

lemma pulse_integrable (T s : ℝ) :
    IntegrableOn (pulse T s) (Set.Ioi 0) := by
  refine (integrableOn_exp_neg_Ioi (0:ℝ)).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · unfold pulse osc
    fun_prop
  · rw [pulse,norm_mul,osc_norm,md_norm,mul_one]

lemma signal_restrict (L c : ℝ) (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ)
    (hl : 0 < L) (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) :
    (∫ t in Set.Ioc 0 c, Real.exp (-t) * ‖signal A u a t‖^2) ≤ 10^6 * A.card * L := by
  apply le_trans _ (large_sieve L A u a hl dens ha)
  refine setIntegral_mono_set (signal_integrable A u a ha) ?_ ?_
  · exact Filter.Eventually.of_forall fun t => by simp only [Pi.zero_apply];positivity
  · exact Filter.Eventually.of_forall fun _ ht => ht.1

theorem main_block (T L c : ℝ) (A B : Finset ι) (u : ι → ℝ) (a b : ι → ℂ)
    (ht : 1 ≤ T) (hl : 0 < L) (hc : 1 ≤ c ∧ c ≤ 2)
    (hA : (A.card:ℝ) ≤ 10*T*L) (hB : (B.card:ℝ) ≤ 10*T*L)
    (dA : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (dB : ∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (hb : ∀ i ∈ B, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*(∫ t in (0:ℝ)..c, pulse T (u i+u j) t)‖ ≤
      10^8*T*L^2 := by
  let μ := volume.restrict (Set.Ioc 0 c)
  let g (t : ℝ) := Complex.exp (-z T*(t:ℂ))
  have hi (i j : ι) : Integrable (fun t => g t*(osc (u i) t * osc (u j) t)) μ := by
    simp_rw [← osc_add]
    exact (pulse_integrable T _).mono_set Set.Ioc_subset_Ioi_self
  simp_rw [intervalIntegral.integral_of_le (by linarith [hc.1] : 0 ≤ c), pulse, osc_add]
  rw [rectangle_integral A B a b g (fun i => osc (u i)) μ hi]
  refine (rectangle_cost μ (fun t => Real.exp (-t)) g (signal A u a) (signal B u b)
    (fun t => (Real.exp_pos _).le) ?_
    ((signal_integrable A u a ha).mono_set Set.Ioc_subset_Ioi_self)
    ((signal_integrable B u b hb).mono_set Set.Ioc_subset_Ioi_self)).trans ?_
  · refine Filter.Eventually.of_forall fun t => ?_
    unfold g
    rw [md_norm]
    linarith [Real.exp_pos (-t)]
  · apply le_trans (add_le_add (signal_restrict L c A u a hl dA ha)
      (signal_restrict L c B u b hl dB hb))
    nlinarith [mul_le_mul_of_nonneg_right hA hl.le,mul_le_mul_of_nonneg_right hB hl.le,
      mul_nonneg (by linarith : 0 ≤ T) (sq_nonneg L)]
end
end WaveY
end

section
namespace WaveY
open Finset MeasureTheory
noncomputable section

variable {ι : Type*}

private def ret (T c R t : ℝ) : ℂ :=
  ((c:ℂ)*Complex.exp (-z T*(c:ℂ))) *
    Complex.exp ((-(R:ℂ)-Complex.I*((T*c:ℝ):ℂ))*(t:ℂ))

private def ph (u t : ℝ) : ℂ := Complex.exp (Complex.I*((u*t:ℝ):ℂ))

private lemma ret_eq (T c R u v t : ℝ) : ret T c R t*(ph u t*ph v t) =
    ((c:ℂ)*Complex.exp (-z T*(c:ℂ))) *
      Complex.exp ((-((R:ℂ)+Complex.I*((T*c-(u+v):ℝ):ℂ)))*(t:ℂ)) := by
  unfold ret ph
  rw [mul_assoc,← Complex.exp_add,← Complex.exp_add]
  congr 2
  push_cast;ring

private lemma ret_int (T c R u v : ℝ) (hR : 1 ≤ R) :
    IntegrableOn (fun t => ret T c R t*(ph u t*ph v t)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi 0, ret T c R t*(ph u t*ph v t)) =
      ((c:ℂ)*Complex.exp (-z T*(c:ℂ))) /
      ((R:ℂ)+Complex.I*((T*c-(u+v):ℝ):ℂ)) := by
  have hr : (-((R:ℂ)+Complex.I*((T*c-(u+v):ℝ):ℂ))).re < 0 := by
    simp
    linarith
  simp_rw [ret_eq]
  constructor
  · exact (integrableOn_exp_mul_complex_Ioi hr 0).const_mul _
  · rw [integral_const_mul,integral_exp_mul_complex_Ioi hr,Complex.ofReal_zero,
      mul_zero,Complex.exp_zero,neg_div_neg_eq,← mul_div_assoc,mul_one]

private lemma ret_norm (T c R t : ℝ) (hc : 1 ≤ c ∧ c ≤ 2) (ht : 0 < t) :
    ‖ret T c R t‖ ≤ 2 * Real.exp (-R*|t|) := by
  have he : ‖Complex.exp ((-(R:ℂ)-Complex.I*((T*c:ℝ):ℂ))*(t:ℂ))‖ =
      Real.exp (-R*t) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re]
  rw [ret,norm_mul,norm_mul,md_norm,Complex.norm_real,Real.norm_of_nonneg (by linarith [hc.1]),
      he,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by linarith [hc.1])
    (Real.exp_le_one_iff.mpr (by linarith [hc.1]))).trans hc.2) (Real.exp_pos _).le

lemma res_restrict (L : ℝ) (A : Finset ι) (u : ι → ℝ) (a : ι → ℂ)
    (hl : 0 < L) (dens : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (R : ℝ) (hR : 1 ≤ R) :
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-R*|t|) * ‖harmonic A u a t‖^2) ≤ 24 * A.card * L := by
  obtain ⟨hi,hu⟩ := res_core L A u a hl dens ha R hR
  exact (setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by
    simp only [Pi.zero_apply];positivity)).trans hu

theorem edge_block (T L c : ℝ) (A B : Finset ι) (u : ι → ℝ) (a b : ι → ℂ)
    (ht : 1 ≤ T) (hl : 0 < L) (hc : 1 ≤ c ∧ c ≤ 2)
    (hA : (A.card:ℝ) ≤ 10*T*L) (hB : (B.card:ℝ) ≤ 10*T*L)
    (dA : ∀ x : ℝ, ((A.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (dB : ∀ x : ℝ, ((B.filter fun i => x ≤ u i ∧ u i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (hb : ∀ i ∈ B, ‖b i‖ ≤ 1) (R : ℝ) (hR : 1 ≤ R) :
    ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*((c:ℂ)*pulse T (u i+u j) c /
      ((R:ℂ)+Complex.I*((T*c-(u i+u j):ℝ):ℂ)))‖ ≤ 10^8*T*L^2 := by
  let μ := volume.restrict (Set.Ioi (0:ℝ))
  let a' (i : ι) := a i * osc (u i) c
  let b' (i : ι) := b i * osc (u i) c
  have ha' (i) (h : i ∈ A) : ‖a' i‖ ≤ 1 := by
    unfold a'; rw [norm_mul,osc_norm,mul_one]; exact ha i h
  have hb' (i) (h : i ∈ B) : ‖b' i‖ ≤ 1 := by
    unfold b'; rw [norm_mul,osc_norm,mul_one]; exact hb i h
  have hi (i j : ι) := (ret_int T c R (u i) (u j) hR).1
  have e (i j : ι) :
      a i*b j*((c:ℂ)*pulse T (u i+u j) c / ((R:ℂ)+Complex.I*((T*c-(u i+u j):ℝ):ℂ))) =
      a' i*b' j*(∫ t, ret T c R t*(ph (u i) t*ph (u j) t) ∂μ) := by
    unfold μ a' b'
    rw [(ret_int T c R (u i) (u j) hR).2,pulse,osc_add]
    ring
  simp_rw [e]
  rw [rectangle_integral A B a' b' (ret T c R) (fun i => ph (u i)) μ hi]
  refine (rectangle_cost μ (fun t => Real.exp (-R*|t|)) (ret T c R)
    (harmonic A u a') (harmonic B u b') (fun t => (Real.exp_pos _).le) ?_
    (res_core L A u a' hl dA ha' R hR).1.integrableOn
    (res_core L B u b' hl dB hb' R hR).1.integrableOn).trans ?_
  · unfold μ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact ret_norm T c R t hc ht'
  · apply le_trans (add_le_add (res_restrict L A u a' hl dA ha' R hR)
      (res_restrict L B u b' hl dB hb' R hR))
    nlinarith [mul_le_mul_of_nonneg_right hA hl.le,mul_le_mul_of_nonneg_right hB hl.le,
      mul_nonneg (by linarith : 0 ≤ T) (sq_nonneg L)]

end
end WaveY
end

section
namespace WaveY
open Finset
noncomputable section

variable {ι : Type*}

private def loss (T c s : ℝ) : ℂ :=
  (if s ≤ T*c then total T s else 0) -
    ((∫ t in (0:ℝ)..c, pulse T s t) -
      (c:ℂ)*pulse T s c/(((1+10*Real.sqrt T-c:ℝ):ℂ)+Complex.I*((T*c-s:ℝ):ℂ)))

theorem one_gate (he : edgebound) (T L x : ℝ) (A B : Finset ι) (u : ι → ℝ)
    (a b : ι → ℂ) (ht : 1 ≤ T) (hl : 0 < L) (hx : T ≤ x ∧ x ≤ 2*T)
    (hA : (A.card:ℝ) ≤ 10*T*L) (hB : (B.card:ℝ) ≤ 10*T*L)
    (dA : ∀ w : ℝ, ((A.filter fun i => w ≤ u i ∧ u i < w+1).card:ℝ) ≤ L)
    (dB : ∀ w : ℝ, ((B.filter fun i => w ≤ u i ∧ u i < w+1).card:ℝ) ≤ L)
    (hu : ∀ i ∈ A, 0 < u i ∧ u i ≤ 2*T) (hv : ∀ i ∈ B, 0 < u i ∧ u i ≤ 2*T)
    (ha : ∀ i ∈ A, ‖a i‖ ≤ 1) (hb : ∀ i ∈ B, ‖b i‖ ≤ 1) :
    ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*(if u i+u j ≤ x then total T (u i+u j) else 0)‖ ≤
      10^13*T*L^2 := by
  have ht' : 0 < T := by linarith
  let c := x/T
  have hc : 1 ≤ c ∧ c ≤ 2 := ⟨(one_le_div ht').mpr hx.1,(div_le_iff₀ ht').mpr hx.2⟩
  have hcx : T*c=x := by unfold c;field_simp
  have hs : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr ht
  let R := 1+10*Real.sqrt T-c
  have hR : 1 ≤ R := by unfold R; linarith [hc.2]
  have row (i : ι) (hi : i ∈ A) :
      ‖∑ j ∈ B, a i*b j*loss T c (u i+u j)‖ ≤ 10^9*(6*L) := by
    apply le_trans (norm_sum_le _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (poisson_core L B u hl dB (Real.sqrt T) (T*c-u i) hs) (by norm_num : (0:ℝ) ≤ 10^9))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [norm_mul,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_left
      (norm_nonneg _) (ha i hi)).trans (hb j hj))).trans ?_
    have herr := he T c (u i+u j) ht hc (add_pos (hu i hi).1 (hv j hj).1)
      (by linarith [(hu i hi).2,(hv j hj).2])
    rw [show u j-(T*c-u i) = -(T*c-(u i+u j)) by ring,abs_neg,← mul_div_assoc]
    exact herr
  have err : ‖∑ i ∈ A, ∑ j ∈ B, a i*b j*loss T c (u i+u j)‖ ≤
      10^9*(6*L)*(10*T*L) := by
    apply le_trans (norm_sum_le _ _)
    refine (sum_le_sum row).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left hA (by positivity)
  have hmain := main_block T L c A B u a b ht hl hc hA hB dA dB ha hb
  have hres := edge_block T L c A B u a b ht hl hc hA hB dA dB ha hb R hR
  have split (s : ℝ) : (if s ≤ x then total T s else 0) =
      loss T c s + ((∫ t in (0:ℝ)..c, pulse T s t) -
       (c:ℂ)*pulse T s c/((R:ℂ)+Complex.I*((T*c-s:ℝ):ℂ))) := by
    unfold loss R
    rw [sub_add_cancel,hcx]
  simp_rw [split,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add err
    ((norm_sub_le _ _).trans (add_le_add hmain hres))).trans ?_)
  nlinarith [mul_nonneg ht'.le (sq_nonneg L)]

theorem mask (he : edgebound) : maskbound := by
  intro n A B u T L l r ht hl htl hlr hr hA hB dA dB hu hv a b ha hb
  have split (s : ℝ) : band T l r s =
      (if s ≤ r then total T s else 0) - (if s ≤ l then total T s else 0) := by
    unfold band
    split_ifs <;> simp_all only [sub_zero,sub_self] <;> grind
  simp_rw [split,mul_sub,sum_sub_distrib]
  refine (norm_sub_le _ _).trans ((add_le_add
    (one_gate he T L r A B u a b ht hl ⟨htl.trans hlr,hr⟩ hA hB dA dB hu hv ha hb)
    (one_gate he T L l A B u a b ht hl ⟨htl,hlr.trans hr⟩ hA hB dA dB hu hv ha hb)).trans ?_)
  nlinarith [mul_nonneg (by linarith : 0 ≤ T) (sq_nonneg L)]

end
end WaveY
end

section
namespace WaveY

open Complex
open scoped ComplexConjugate
open AnalyticNumberTheory.AnalyticTools

noncomputable section

private def half (u : ℝ) : ℂ := 1/2 + I*(u:ℂ)

private theorem half_norm_sq (u : ℝ) : ‖Gamma (half u)‖^2 =
    Real.pi/Real.cosh (Real.pi*u) := by
  have hc : conj (half u) = 1-half u := by simp [half,map_ofNat]; ring
  have hs : Complex.sin (Real.pi*half u) = (Real.cosh (Real.pi*u):ℂ) := by
    rw [show (Real.pi:ℂ)*half u = Real.pi/2 + ((Real.pi*u:ℝ):ℂ)*I by unfold half; push_cast; ring,
      Complex.sin_add,Complex.sin_pi_div_two,Complex.cos_pi_div_two,Complex.cos_mul_I,Complex.ofReal_cosh]
    ring
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,← Complex.Gamma_conj,hc,
    Complex.Gamma_mul_Gamma_one_sub,hs,Complex.ofReal_div]

private theorem gamma_pair {s : ℝ} (hs : 0 < s) :
    Gamma (1+I*(s:ℂ))*Gamma (1-I*(s:ℂ)) =
      (Real.pi:ℂ)*(s:ℂ)/(Real.sinh (Real.pi*s):ℂ) := by
  have hr : I*(s:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hs.ne')
  have ht : Complex.sin (Real.pi*(I*(s:ℂ))) = (Real.sinh (Real.pi*s):ℂ)*I := by
    rw [show (Real.pi:ℂ)*(I*(s:ℂ)) = ((Real.pi*s:ℝ):ℂ)*I by push_cast; ring,
      Complex.sin_mul_I,Complex.ofReal_sinh]
  rw [add_comm (1:ℂ),Complex.Gamma_add_one _ hr,mul_assoc,Complex.Gamma_mul_Gamma_one_sub,ht]
  have hn : (Real.sinh (Real.pi*s):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((Real.sinh_pos_iff.mpr (by positivity : 0 < Real.pi*s)).ne')
  field_simp [I_ne_zero,hn]

private theorem gamma_inverse {s : ℝ} (hs : 0 < s) :
    (Gamma (2+I*(s:ℂ)))⁻¹ =
      (Real.sinh (Real.pi*s):ℂ)*Gamma (1-I*(s:ℂ)) /
        ((Real.pi:ℂ)*(s:ℂ)*(1+I*(s:ℂ))) := by
  let a : ℂ := 1+I*(s:ℂ)
  let b : ℂ := 1-I*(s:ℂ)
  have ha : a ≠ 0 := by intro he; have := congrArg Complex.re he; simp [a] at this
  have hg : Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [a])
  have hp : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs0 : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsinh : (Real.sinh (Real.pi*s):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((Real.sinh_pos_iff.mpr (by positivity : 0 < Real.pi*s)).ne')
  have he : 2+I*(s:ℂ)=a+1 := by unfold a; ring
  rw [he,Complex.Gamma_add_one _ ha]
  change (a*Gamma a)⁻¹ = _*Gamma b/((Real.pi:ℂ)*(s:ℂ)*a)
  have h := gamma_pair hs
  change Gamma a*Gamma b = _ at h
  field_simp [ha,hg,hp,hs0,hsinh] at h ⊢
  linear_combination -h

private theorem z_geo {T : ℝ} (hT : 1 ≤ T) :
    (z T).re=1 ∧ (z T).im= -T ∧ z T ≠ 0 ∧ ‖z T‖ ≤ 2*T ∧
      0 ≤ (z T).arg+Real.pi/2 ∧ (z T).arg+Real.pi/2 ≤ 2/T := by
  have hr : (z T).re=1 := by simp [z]
  have hi : (z T).im= -T := by simp [z]
  have hz : z T ≠ 0 := by intro he; rw [he] at hr; norm_num at hr
  have hT0 : 0 < T := by linarith
  have hno : ‖z T‖ ≤ 2*T := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [hr,hi,abs_one,abs_neg,abs_of_pos hT0]
    linarith
  have hnT : T ≤ ‖z T‖ := by
    simpa only [hi,abs_neg,abs_of_pos hT0] using Complex.abs_im_le_norm (z T)
  have harg0 : -(Real.pi/2) ≤ (z T).arg :=
    Complex.neg_pi_div_two_le_arg_iff.mpr (Or.inl (by rw [hr]; norm_num))
  have harg1 : (z T).arg ≤ 0 :=
    (Complex.arg_neg_iff.mpr (by rw [hi]; linarith)).le
  have hcos : Real.cos (z T).arg ≤ 1/T := by
    rw [Complex.cos_arg hz,hr]
    exact one_div_le_one_div_of_le hT0 hnT
  have hsin := Real.mul_le_sin (show 0 ≤ (z T).arg+Real.pi/2 by linarith)
    (show (z T).arg+Real.pi/2 ≤ Real.pi/2 by linarith)
  rw [show (z T).arg+Real.pi/2 = Real.pi/2 - (-(z T).arg) by ring,
    Real.sin_pi_div_two_sub,Real.cos_neg] at hsin
  rw [sub_neg_eq_add,add_comm (Real.pi/2)] at hsin
  have hscale := mul_le_mul_of_nonneg_left (hsin.trans hcos) (show 0 ≤ Real.pi/2 by positivity)
  have he : Real.pi/2*(2/Real.pi*((z T).arg+Real.pi/2))=(z T).arg+Real.pi/2 := by
    field_simp [Real.pi_ne_zero]
  rw [he] at hscale
  refine ⟨hr,hi,hz,hno,by linarith,hscale.trans ?_⟩
  have hp : Real.pi/2 ≤ (2:ℝ) := by linarith [Real.pi_lt_four]
  simpa only [div_eq_mul_inv,one_mul] using
    mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr hT0.le)

private theorem scaled_norm (u : ℝ) :
    ‖Gamma (half u)‖ * Real.exp (Real.pi*u/2) ≤ 3 := by
  have hcos : Real.exp (Real.pi*u) ≤ 2*Real.cosh (Real.pi*u) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi*u))]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,half_norm_sq,pow_two,← Real.exp_add,
    show Real.pi*u/2+Real.pi*u/2=Real.pi*u by ring,div_mul_eq_mul_div]
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  have hd := mul_le_mul_of_nonneg_left hcos Real.pi_pos.le
  have hq := mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 9 by linarith [Real.pi_lt_four])
    (Real.cosh_pos (Real.pi*u)).le
  nlinarith only [hd,hq]

private def twist (T u : ℝ) : ℂ := Gamma (half u) * z T ^ (-(I*(u:ℂ)))

private theorem norm_twist {T u : ℝ} (hz : z T ≠ 0) :
    ‖twist T u‖ = ‖Gamma (half u)‖*Real.exp (u*(z T).arg) := by
  rw [twist,norm_mul,Complex.cpow_def_of_ne_zero hz,Complex.norm_exp]
  congr 2
  simp [Complex.mul_re,Complex.mul_im,Complex.log_im]
  ring

private theorem gammaLaplaceFormula {T s : ℝ} (hT : 1 ≤ T) :
    Gamma (1-I*(s:ℂ)) = z T * z T ^ (-(I*(s:ℂ))) * total T s := by
  obtain ⟨hr,_,hz,_,_,_⟩ := z_geo hT
  have hp (t : ℝ) (ht : t ∈ Set.Ioi (0:ℝ)) :
      (t:ℂ)^((1-I*(s:ℂ))-1) = osc s t := by
    have h0 : 0 < t := ht
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne'),
      ← Complex.ofReal_log h0.le]
    unfold osc
    congr 1
    push_cast
    ring
  have h := integral_gammaLaplaceKernel_rightHalfPlane
    (s:=1-I*(s:ℂ)) (by simp [Complex.mul_re]) (z:=z T) (by rw [hr]; norm_num)
  have htotal : total T s = z T^(-(1-I*(s:ℂ)))*Gamma (1-I*(s:ℂ)) := by
    refine (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)).trans h
    unfold pulse
    rw [hp t ht]
  have hc : z T*z T^(-(I*(s:ℂ))) = z T^(1-I*(s:ℂ)) := by
    rw [sub_eq_add_neg,Complex.cpow_add _ _ hz,Complex.cpow_one]
  rw [htotal,hc,← mul_assoc,← Complex.cpow_add _ _ hz,add_neg_cancel,Complex.cpow_zero,one_mul]

theorem reflect (T : ℝ) (ht : 1 ≤ T) :
    ∃ (A B : ℝ → ℂ) (D : ℂ), ‖D‖ ≤ 10*T ∧
      (∀ u, 0 < u → u ≤ 2*T → ‖A u‖ ≤ 10000 ∧ ‖B u‖ ≤ 10000) ∧
      ∀ u v : ℝ, 0 < u → 0 < v →
        quotient u v = (A u*A v-B u*B v)*
          (D/(((u+v:ℝ):ℂ)*(1+I*((u+v:ℝ):ℂ))))*total T (u+v) := by
  let A (u : ℝ) := twist T u * (Real.exp (Real.pi*u):ℂ)
  let B (u : ℝ) := twist T u * (Real.exp (-(Real.pi*u)):ℂ)
  let D : ℂ := z T/(2*Real.pi)
  have ht0 : 0 < T := by linarith
  obtain ⟨hr,_,hz,hn,hg0,hg⟩ := z_geo ht
  refine ⟨A,B,D,?_,?_,?_⟩
  · unfold D
    rw [norm_div,norm_mul]
    norm_num [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    apply (div_le_iff₀ (by positivity)).mpr
    have hπ := mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht0.le
    nlinarith only [hn,hπ,ht]
  · intro u hu huT
    have hs : u*((z T).arg+Real.pi/2) ≤ 4 := by
      refine (mul_le_mul huT hg hg0 (by positivity)).trans ?_
      field_simp; norm_num
    have h4 : Real.exp 4 ≤ 81 := by
      have h := pow_le_pow_left₀ (Real.exp_pos 1).le
        (show Real.exp 1 ≤ (3:ℝ) by linarith [Real.exp_one_lt_d9]) 4
      rw [← Real.exp_nat_mul] at h
      norm_num at h
      exact h
    have hA : ‖A u‖ ≤ 10000 := by
      unfold A
      rw [norm_mul,norm_twist hz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      rw [show ‖Gamma (half u)‖*Real.exp (u*(z T).arg)*Real.exp (Real.pi*u) =
          (‖Gamma (half u)‖*Real.exp (Real.pi*u/2))*Real.exp (u*((z T).arg+Real.pi/2)) by
        rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]; congr 2; ring]
      refine (mul_le_mul (scaled_norm u) ((Real.exp_le_exp.mpr hs).trans h4)
        (Real.exp_pos _).le (by norm_num)).trans ?_
      norm_num
    have hB : ‖B u‖ ≤ ‖A u‖ := by
      unfold B A
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _),abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [mul_pos Real.pi_pos hu])) (norm_nonneg _)
    exact ⟨hA,hB.trans hA⟩
  · intro u v hu hv
    let s := u+v
    have hs : 0 < s := by dsimp [s]; positivity
    let g (u : ℝ) := Gamma (half u)
    have harg : half u+half v+1=2+I*(s:ℂ) := by unfold half s; push_cast; ring
    have hpow : z T^(-(I*(u:ℂ)))*z T^(-(I*(v:ℂ)))=z T^(-(I*(s:ℂ))) := by
      rw [← Complex.cpow_add _ _ hz]
      congr 1
      unfold s
      push_cast
      ring
    have hAB : A u*A v-B u*B v =
        g u*g v*z T^(-(I*(s:ℂ))) *
        ((Real.exp (Real.pi*s):ℂ)-(Real.exp (-(Real.pi*s)):ℂ)) := by
      unfold A B twist
      change g u * _ * _ * (g v * _ * _) - g u * _ * _ * (g v * _ * _) = _
      have ha : (Real.exp (Real.pi*u):ℂ)*(Real.exp (Real.pi*v):ℂ) =
          (Real.exp (Real.pi*s):ℂ) := by
        rw [← Complex.ofReal_mul,← Real.exp_add]
        congr 2
        unfold s
        ring
      have hb : (Real.exp (-(Real.pi*u)):ℂ)*(Real.exp (-(Real.pi*v)):ℂ) =
          (Real.exp (-(Real.pi*s)):ℂ) := by
        rw [← Complex.ofReal_mul,← Real.exp_add]
        congr 2
        unfold s
        ring
      rw [← hpow,← ha,← hb]
      ring
    have hexp :
        (Real.exp (Real.pi*s):ℂ)-(Real.exp (-(Real.pi*s)):ℂ) =
          2*(Real.sinh (Real.pi*s):ℂ) := by
      rw [← Complex.ofReal_sub,← Complex.ofReal_ofNat (n:=2),← Complex.ofReal_mul,
        Real.sinh_eq]
      congr 1
      ring
    unfold quotient
    change g u*g v/Gamma (half u+half v+1)=_
    rw [harg,div_eq_mul_inv,gamma_inverse hs,gammaLaplaceFormula ht,hAB,hexp]
    simp only [D,div_eq_mul_inv,mul_inv_rev]
    ring

end
end WaveY
end

section
open Set Finset MeasureTheory
open scoped Topology

namespace WaveY
noncomputable section

theorem fits_congr {ι : Type*} {A B : Finset ι} {K L : ι → ι → ℂ} {M : ℝ}
    (h : Fits A B K M) (he : ∀ i ∈ A, ∀ j ∈ B, L i j = K i j) :
    Fits A B L M := by
  intro a b ha hb
  convert h a b ha hb using 2
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
    congrArg (a i * b j * ·) (he i hi j hj)

theorem fits_scalar {ι : Type*} {A B : Finset ι} {K : ι → ι → ℂ} {M : ℝ}
    (h : Fits A B K M) (c : ℂ) : Fits A B (fun i j => c * K i j) (‖c‖ * M) := by
  intro a b ha hb
  have he : (∑ i ∈ A, ∑ j ∈ B, a i * b j * (c * K i j)) =
      c * ∑ i ∈ A, ∑ j ∈ B, a i * b j * K i j := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he,norm_mul]
  exact mul_le_mul_of_nonneg_left (h a b ha hb) (norm_nonneg _)

theorem fits_weaken {ι : Type*} {A B : Finset ι} {K : ι → ι → ℂ} {M R : ℝ}
    (h : Fits A B K M) (hR : M ≤ R) : Fits A B K R :=
  fun a b ha hb => (h a b ha hb).trans hR

theorem fits_integrate {ι : Type*} {A B : Finset ι} {K : ι → ι → ℂ}
    {μ : Measure ℝ} {F : ι → ι → ℝ → ℂ} {g : ℝ → ℝ}
    (hf : ∀ i ∈ A, ∀ j ∈ B, Integrable (F i j) μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, Fits A B (fun i j => F i j x * K i j) (g x)) :
    Fits A B (fun i j => (∫ x, F i j x ∂μ) * K i j) (∫ x, g x ∂μ) := by
  intro a b ha hb
  let f (i j : ι) (x : ℝ) : ℂ := a i * b j * (F i j x * K i j)
  have hp (i : ι) (hi : i ∈ A) (j : ι) (hj : j ∈ B) :
      Integrable (f i j) μ := (hf i hi j hj).mul_const _ |>.const_mul _
  have hs (i : ι) (hi : i ∈ A) :
      Integrable (fun x => ∑ j ∈ B, f i j x) μ :=
    integrable_finsetSum B fun j hj => hp i hi j hj
  have eqI (i : ι) (j : ι) :
      (∫ x, f i j x ∂μ) = a i * b j * ((∫ x, F i j x ∂μ) * K i j) := by
    simp only [f, integral_const_mul, integral_mul_const]
  have eqS : (∫ x, ∑ i ∈ A, ∑ j ∈ B, f i j x ∂μ) =
      ∑ i ∈ A, ∑ j ∈ B, a i * b j * ((∫ x, F i j x ∂μ) * K i j) := by
    rw [integral_finsetSum A hs]
    apply sum_congr rfl
    intro i hi
    rw [integral_finsetSum B (hp i hi)]
    exact sum_congr rfl fun j _ => eqI i j
  rw [← eqS]
  apply norm_integral_le_of_norm_le hg
  filter_upwards [h] with x hx
  exact hx a b ha hb

private def laplace (s ω x : ℝ) : ℂ :=
  Complex.exp ((-(s:ℂ) + Complex.I*(ω:ℂ))*(x:ℂ))

theorem fits_decay_of_slack {ι : Type*} (A B : Finset ι)
    (u : ι → ℝ) (K : ι → ι → ℂ) {M a0 b0 x : ℝ}
    (h : Fits A B K M) (ha0 : ∀ i ∈ A, a0 ≤ u i) (hb0 : ∀ i ∈ B, b0 ≤ u i)
    (hx : 0 ≤ x) (ω : ℝ) :
    Fits A B (fun i j => laplace (u i + u j) ω x * K i j)
      (M * Real.exp (-(a0+b0)*x)) := by
  intro a b ha hb
  let d (v : ℝ) := Real.exp (-v*x)
  let p : ℂ := Complex.exp (Complex.I*((ω*x:ℝ):ℂ))
  let a' (i : ι) := a i * (d (u i-a0):ℂ)
  let b' (i : ι) := b i * (d (u i-b0):ℂ)*p
  have hp : ‖p‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hd {v : ℝ} (hv : 0 ≤ v) : ‖(d v:ℂ)‖ ≤ 1 := by
    simp only [Complex.norm_real,Real.norm_eq_abs,d,abs_of_pos (Real.exp_pos _),
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hv) hx
  have ha' (i : ι) (hi : i ∈ A) : ‖a' i‖ ≤ 1 := by
    rw [show ‖a' i‖ = ‖a i‖ * ‖(d (u i-a0):ℂ)‖ from norm_mul ..]
    exact (mul_le_mul (ha i hi) (hd (sub_nonneg.mpr (ha0 i hi))) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hb' (i : ι) (hi : i ∈ B) : ‖b' i‖ ≤ 1 := by
    simp only [b',norm_mul,hp,mul_one]
    simpa using mul_le_mul (hb i hi) (hd (sub_nonneg.mpr (hb0 i hi))) (norm_nonneg _) zero_le_one
  have hf (i j : ι) :
      laplace (u i + u j) ω x = (d (a0+b0):ℂ)*(d (u i-a0):ℂ)*(d (u j-b0):ℂ)*p := by
    simp only [laplace,d,p,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he : (∑ i ∈ A, ∑ j ∈ B, a i * b j * (laplace (u i+u j) ω x * K i j)) =
      (d (a0+b0):ℂ) * ∑ i ∈ A, ∑ j ∈ B, a' i * b' j * K i j := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [hf,a',b']; ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm M]
  exact mul_le_mul_of_nonneg_left (h a' b' ha' hb') (Real.exp_pos _).le

theorem fits_decay {ι : Type*} {A B : Finset ι} {u : ι → ℝ} {K : ι → ι → ℂ}
    {T M : ℝ} (h : Fits A B K M) (ha : ∀ i ∈ A, 0 ≤ u i) (hb : ∀ i ∈ B, 0 ≤ u i)
    (hside : (∀ i ∈ A, T/2 ≤ u i) ∨ (∀ j ∈ B, T/2 ≤ u j))
    {x : ℝ} (hx : 0 ≤ x) (ω : ℝ) :
    Fits A B (fun i j => laplace (u i + u j) ω x * K i j) (M * Real.exp (-(T/2)*x)) := by
  rcases hside with hs | hs
  · simpa only [add_zero] using fits_decay_of_slack A B u K h hs hb hx ω
  · simpa only [zero_add] using fits_decay_of_slack A B u K h ha hs hx ω

theorem fits_infinite {ι : Type*} {A B : Finset ι} {u : ι → ℝ} {K : ι → ι → ℂ}
    {T M : ℝ} (h : Fits A B K M) (hT : 0 < T) (ha : ∀ i ∈ A, 0 < u i)
    (hb : ∀ i ∈ B, 0 < u i)
    (hside : (∀ i ∈ A, T/2 ≤ u i) ∨ (∀ j ∈ B, T/2 ≤ u j)) (ω : ℝ) :
    Fits A B (fun i j => (∫ x in Ioi (0:ℝ), laplace (u i+u j) ω x) * K i j)
      (2*M/T) := by
  have hα : -(T/2) < 0 := by linarith
  have hi : IntegrableOn (fun x => M * Real.exp (-(T/2)*x)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi hα 0).const_mul M
  have hg : (∫ x in Ioi (0:ℝ), M * Real.exp (-(T/2)*x)) = 2*M/T := by
    rw [integral_const_mul,integral_exp_mul_Ioi hα]
    simp only [mul_zero,Real.exp_zero]
    ring
  rw [← hg]
  refine fits_integrate ?_ hi ?_
  · intro i hi j hj
    apply integrableOn_exp_mul_complex_Ioi
    simp only [Complex.add_re,Complex.neg_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,sub_zero,zero_mul,add_zero]
    linarith [ha i hi,hb j hj]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact fits_decay h (fun i hi => (ha i hi).le) (fun j hj => (hb j hj).le) hside hx.le ω

theorem fits_divide {ι : Type*} {A B : Finset ι} {u : ι → ℝ} {K : ι → ι → ℂ}
    {T M : ℝ} (h : Fits A B K M) (hT : 0 < T) (ha : ∀ i ∈ A, 0 < u i)
    (hb : ∀ i ∈ B, 0 < u i)
    (hside : (∀ i ∈ A, T/2 ≤ u i) ∨ (∀ j ∈ B, T/2 ≤ u j)) :
    Fits A B (fun i j => (1/((u i+u j:ℝ):ℂ))*K i j) (2*M/T) ∧
    Fits A B (fun i j => (1/(1+Complex.I*((u i+u j:ℝ):ℂ)))*K i j) (2*M/T) := by
  constructor
  · apply fits_congr (fits_infinite h hT ha hb hside 0)
    intro i hi j hj
    have hs : 0 < u i + u j := add_pos (ha i hi) (hb j hj)
    have hh : (-(↑(u i + u j) : ℂ)).re < 0 := by simpa using neg_neg_of_pos hs
    simp only [laplace,Complex.ofReal_zero,mul_zero,add_zero]
    rw [integral_exp_mul_complex_Ioi hh,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
      neg_div_neg_eq]
  · have hh := fits_scalar (fits_infinite h hT ha hb hside 1) (-Complex.I)
    rw [norm_neg,Complex.norm_I,one_mul] at hh
    apply fits_congr hh
    intro i hi j hj
    have hs : 0 < u i + u j := add_pos (ha i hi) (hb j hj)
    let s : ℂ := ↑(u i+u j:ℝ)
    have hn : (-s+Complex.I).re < 0 := by simpa [s] using neg_neg_of_pos hs
    have hs1 : (1+Complex.I*s).re = 1 := by simp [s,Complex.mul_re]
    have hz : (1+Complex.I*s) ≠ 0 := by
      intro hz
      rw [hz,Complex.zero_re] at hs1
      norm_num at hs1
    have hz' : -s+Complex.I ≠ 0 := by
      intro hz'
      rw [hz',Complex.zero_re] at hn
      exact lt_irrefl _ hn
    have he : 1/(1+Complex.I*s) = -Complex.I * (-1/(-s+Complex.I)) := by
      field_simp
      rw [mul_add,mul_one,show Complex.I * (Complex.I * s) = -s by
        rw [← mul_assoc,Complex.I_mul_I,neg_one_mul]]
      ring
    simp only [laplace,Complex.ofReal_one,mul_one]
    change (1/(1+Complex.I*s))*K i j =
      -Complex.I * ((∫ x in Ioi (0:ℝ), Complex.exp ((-s+Complex.I)*(x:ℂ))) * K i j)
    rw [integral_exp_mul_complex_Ioi hn,Complex.ofReal_zero,mul_zero,Complex.exp_zero,he,mul_assoc]

theorem fits_difference {ι : Type*} {A B : Finset ι} {u : ι → ℝ} {K : ι → ι → ℂ}
    {T M U : ℝ} (h : Fits A B K M) (hT : 0 ≤ T) (hM : 0 ≤ M) (hU : 0 < U)
    (ha : ∀ i ∈ A, 0 < u i) (hb : ∀ i ∈ B, 0 < u i)
    (hside : (∀ i ∈ A, T/2 ≤ u i) ∨ (∀ j ∈ B, T/2 ≤ u j)) :
    Fits A B (fun i j => ((Real.exp (-(u i+u j)/U)-1:ℝ):ℂ) /
      ((u i+u j:ℝ):ℂ) * K i j) (M/U) := by
  have hd : 0 ≤ 1/U := by positivity
  have hg : (∫ _x in Ioc (0:ℝ) (1/U), M) = M/U := by
    rw [← intervalIntegral.integral_of_le hd]
    simp [div_eq_mul_inv,mul_comm]
  have hint :
      Fits A B (fun i j => (∫ x in Ioc (0:ℝ) (1/U), laplace (u i+u j) 0 x) * K i j)
        (M/U) := by
    rw [← hg]
    refine fits_integrate ?_ (integrableOn_const measure_Ioc_lt_top.ne) ?_
    · intro i hi j hj
      have hs : (-(↑(u i + u j) : ℂ) + Complex.I*(↑(0:ℝ):ℂ)).re < 0 := by
        simpa using neg_neg_of_pos (add_pos (ha i hi) (hb j hj))
      exact (integrableOn_exp_mul_complex_Ioi hs 0).mono_set (fun _ hx => hx.1)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply fits_weaken
        (fits_decay h (fun i hi => (ha i hi).le) (fun j hj => (hb j hj).le) hside hx.1.le 0)
      exact mul_le_of_le_one_right hM
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.1.le))
  have hf := fits_scalar hint (-1)
  rw [norm_neg,norm_one,one_mul] at hf
  apply fits_congr hf
  intro i hi j hj
  let s : ℝ := u i+u j
  have hs : 0 < s := add_pos (ha i hi) (hb j hj)
  have hsn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hx : (-(s:ℂ)) * ((1/U:ℝ):ℂ) = ((-s/U:ℝ):ℂ) := by push_cast; ring
  change ((Real.exp (-s/U)-1:ℝ):ℂ)/(s:ℂ)*K i j =
    (-1) * ((∫ x in Ioc (0:ℝ) (1/U),laplace s 0 x)*K i j)
  rw [← intervalIntegral.integral_of_le hd]
  simp only [laplace,Complex.ofReal_zero,mul_zero,add_zero]
  rw [integral_exp_mul_complex (neg_ne_zero.mpr hsn),hx]
  rw [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,← Complex.ofReal_exp,
    ← Complex.ofReal_one,← Complex.ofReal_sub]
  ring_nf
  simp only [Complex.ofReal_one,mul_one]

theorem contract : contractbound := by
  intro n A B u T U M K hT hU hM hAu hBu hside hK
  have hT0 : 0 < T := by linarith
  have ha (i : Fin n) (hi : i ∈ A) := (hAu i hi).1
  have hb (i : Fin n) (hi : i ∈ B) := (hBu i hi).1
  have hlo := fits_difference hK hT0.le hM.le hU ha hb hside
  have hlo' := (fits_divide hlo hT0 ha hb hside).2
  refine ⟨fits_weaken (fits_congr hlo' ?_) ?_,?_⟩
  · intro i hi j hj
    simp only [discount,div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  · calc 2*(M/U)/T = 2*M/(T*U) := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h1 := (fits_divide hK hT0 ha hb hside).1
  have h2 := (fits_divide h1 hT0 ha hb hside).2
  have h3 := fits_decay h2 (fun i hi => (ha i hi).le) (fun j hj => (hb j hj).le)
    hside (by positivity : 0 ≤ 1/U) 0
  refine fits_weaken (fits_congr h3 ?_) ?_
  · intro i hi j hj
    have hh : (-(↑(u i+u j) : ℂ)) * ((1/U:ℝ):ℂ) = ((-(u i+u j)/U:ℝ):ℂ) := by
      push_cast
      ring
    simp only [discount,sub_zero,laplace,Complex.ofReal_zero,mul_zero,add_zero]
    rw [hh,← Complex.ofReal_exp]
    simp only [div_eq_mul_inv,mul_inv_rev,one_mul]
    ring
  · have hE : Real.exp (-(T/2)*(1/U)) ≤ 2*U/T := by
      let v := T/2/U
      have hv : 0 < v := by dsimp [v]; positivity
      have hEq : -(T/2)*(1/U) = -v := by dsimp [v]; ring
      have hEq' : v⁻¹ = 2*U/T := by dsimp [v]; rw [inv_div]; ring
      rw [hEq,Real.exp_neg,← hEq']
      exact inv_le_inv₀ (Real.exp_pos _) hv |>.mpr ((by linarith : v ≤ v+1).trans (Real.add_one_le_exp v))
    calc 2*(2*M/T)/T * Real.exp (-(T/2)*(1/U)) ≤ 2*(2*M/T)/T * (2*U/T) :=
           mul_le_mul_of_nonneg_left hE (by positivity)
         _ = 8*M*U/T^3 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)

end
end WaveY
end

section
namespace WaveY
open Finset

noncomputable section

theorem fits_scale {n : ℕ} {A B : Finset (Fin n)} {K : Fin n → Fin n → ℂ}
    {M : ℝ} (hK : Fits A B K M) (f : Fin n → ℂ)
    (hfA : ∀ i ∈ A, ‖f i‖ ≤ 10000) (hfB : ∀ i ∈ B, ‖f i‖ ≤ 10000) :
    ‖∑ i ∈ A, ∑ j ∈ B, f i*f j*K i j‖ ≤ 10^8*M := by
  let p (i : Fin n) := f i/(10000:ℂ)
  have hp (i : Fin n) : ‖p i‖=‖f i‖/10000 := by simp [p]
  have h := hK p p
    (fun i hi => by rw [hp,div_le_one (by norm_num)]; exact hfA i hi)
    (fun i hi => by rw [hp,div_le_one (by norm_num)]; exact hfB i hi)
  have he : (∑ i ∈ A, ∑ j ∈ B, p i*p j*K i j) =
      (∑ i ∈ A, ∑ j ∈ B, f i*f j*K i j)/(10^8:ℂ) := by
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    rw [sum_div]
    apply sum_congr rfl
    intro j _
    dsimp [p]
    ring
  rw [he,norm_div] at h
  have hn : ‖(10^8:ℂ)‖ = (10^8:ℝ) := by rw [norm_pow]; norm_num
  rw [hn] at h
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<10^8)).mp h |>.trans_eq (mul_comm _ _)

theorem rect (hM : maskbound) (hC : contractbound) : rectbound := by
  intro n A B u N T L l r hN hT hL hTl hlr hr hA hB hAd hBd hAu hBu hside
  let U := (N:ℝ)^4
  let Z := ∑ i ∈ A, ∑ j ∈ B,
    if l < u i+u j ∧ u i+u j ≤ r then cost N (u i) (u j) else 0
  change (r ≤ U → ‖Z‖ ≤ 10^40*(T/U)*L^2) ∧ (U ≤ l → ‖Z‖ ≤ 10^40*(U/T)*L^2)
  have hU : 0 < U := by dsimp [U]; positivity
  have hT0 : 0 < T := by linarith
  let key (i j : Fin n) := band T l r (u i+u j)
  let M := 10^25*T*L^2
  have hM0 : 0 < M := by dsimp [M]; positivity
  have hK : Fits A B key M := hM A B u T L l r hT hL hTl hlr hr hA hB hAd hBd hAu hBu
  obtain ⟨hLow,hHigh⟩ := hC A B u T U M key hT hU hM0 hAu hBu hside hK
  obtain ⟨a,b,D,hD,hf,hreflect⟩ := reflect T hT
  let p (s : ℝ) := Complex.exp (Complex.I*(s:ℂ)*(Real.log (N:ℝ):ℂ))
  let f (i : Fin n) := a (u i)*p (u i)
  let g (i : Fin n) := b (u i)*p (u i)
  have hp (s : ℝ) : ‖p s‖=1 := by
    unfold p
    rw [mul_assoc,← Complex.ofReal_mul,Complex.norm_exp_I_mul_ofReal]
  have hpadd (s v : ℝ) : p (s+v)=p s*p v := by
    unfold p
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfa (i : Fin n) (hi : i ∈ A) : ‖f i‖ ≤ 10000 := by
    simpa only [f,norm_mul,hp,mul_one] using (hf _ (hAu _ hi).1 (hAu _ hi).2).1
  have hfb (i : Fin n) (hi : i ∈ B) : ‖f i‖ ≤ 10000 := by
    simpa only [f,norm_mul,hp,mul_one] using (hf _ (hBu _ hi).1 (hBu _ hi).2).1
  have hga (i : Fin n) (hi : i ∈ A) : ‖g i‖ ≤ 10000 := by
    simpa only [g,norm_mul,hp,mul_one] using (hf _ (hAu _ hi).1 (hAu _ hi).2).2
  have hgb (i : Fin n) (hi : i ∈ B) : ‖g i‖ ≤ 10000 := by
    simpa only [g,norm_mul,hp,mul_one] using (hf _ (hBu _ hi).1 (hBu _ hi).2).2
  let kd (d : ℝ) (i j : Fin n) := discount U d (u i+u j)*key i j
  let S (v : Fin n → ℂ) (d : ℝ) := ∑ i ∈ A, ∑ j ∈ B, v i*v j*kd d i j
  have hexpr (d : ℝ) (hd : ∀ s : ℝ, l<s → s≤r → (if s≤U then (1:ℝ) else 0)=d) :
      Z = D*(S f d-S g d) := by
    unfold Z S
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro j hj
    by_cases hv : l < u i+u j ∧ u i+u j ≤ r
    · simp only [kd,key,band,if_pos hv,cost]
      rw [show (if u i+u j ≤ (N:ℝ)^4 then (1:ℝ) else 0)=d from hd _ hv.1 hv.2,
        hreflect _ _ (hAu i hi).1 (hBu j hj).1]
      change (_:ℂ) * _ * p (u i+u j) = _
      rw [hpadd]
      dsimp only [f,g,discount,U,div_eq_mul_inv]
      ring
    · simp [hv,kd,key,band]
  have hpass (d m : ℝ) (h : Fits A B (kd d) m)
      (hh : ∀ s : ℝ, l<s → s≤r → (if s≤U then (1:ℝ) else 0)=d) :
      ‖Z‖ ≤ 10*T*(2*10^8*m) := by
    rw [hexpr d hh,norm_mul]
    have hf' : ‖S f d‖ ≤ 10^8*m := fits_scale h f hfa hfb
    have hg' : ‖S g d‖ ≤ 10^8*m := fits_scale h g hga hgb
    refine mul_le_mul hD ((norm_sub_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    linarith only [hf',hg']
  constructor
  · intro hlU
    refine (hpass 1 _ hLow (fun s _ hs => ite_eq_left (hs.trans hlU))).trans ?_
    dsimp [M]
    calc
      _ = (2*10^35)*(T/U)*L^2 := by field_simp <;> ring
      _ ≤ _ := by gcongr <;> norm_num
  · intro hlU
    refine (hpass 0 _ hHigh (fun s hs _ => ite_eq_right (not_le.mpr (hlU.trans_lt hs)))).trans ?_
    dsimp [M]
    calc
      _ = (2*10^35)*(U/T)*L^2 := by field_simp <;> ring
      _ ≤ _ := by gcongr <;> norm_num

end
end WaveY
end

section
namespace WaveY

theorem log_control {N : ℕ} {x T : ℝ} (hN : 16 ≤ N) (ht : 1 ≤ T)
    (hu : T ≤ 2*(N:ℝ)^4*(Real.log ((N:ℝ)^4))^2)
    (hx : -1 < x) (hx' : x ≤ 2*T) :
    10*Real.log (|x|+3) ≤ 10^4*Real.log (N:ℝ) := by
  let U := (N:ℝ)^4
  have hn : 16 ≤ (N:ℝ) := by exact_mod_cast hN
  have hU : 16 ≤ U := by
    dsimp [U]
    calc (16:ℝ) ≤ 16^4 := by norm_num
         _ ≤ _ := by gcongr
  have hu' : (Real.log U)^2 ≤ U^2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ U))
      ((Real.log_le_sub_one_of_pos (by linarith : 0 < U)).trans (by linarith)) _
  have hxt : |x| ≤ 2*T := abs_le.mpr ⟨by linarith, hx'⟩
  have hxr : |x|+3 ≤ U^4 := by
    calc |x|+3 ≤ 2*(2*U*U^2)+3 := by
           have hm : T ≤ 2*U*U^2 := hu.trans (by gcongr)
           linarith
         _ ≤ U^4 := by
           have hp : (1:ℝ) ≤ U^3 := one_le_pow₀ (by linarith)
           linarith [mul_le_mul_of_nonneg_right hU (by linarith : 0 ≤ U^3)]
  have hl := Real.log_le_log (by positivity) hxr
  dsimp [U] at hl
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_nonneg (by linarith : 1 ≤ (N:ℝ))]

theorem count_points {n : ℕ} {T L : ℝ} (γ : Fin n → ℝ) (A : Finset (Fin n))
    (ht : 1 ≤ T) (hl : 0 ≤ L)
    (hc : ∀ x : ℝ, ((A.filter fun i => x ≤ γ i ∧ γ i < x+1).card:ℝ) ≤ L)
    (ha : ∀ i ∈ A, 0 < γ i ∧ γ i ≤ 2*T) :
    (A.card:ℝ) ≤ 10*T*L := by
  let S := Finset.range (⌊2*T⌋₊+1)
  let F := fun j : ℕ => A.filter (fun i => (j:ℝ) ≤ γ i ∧ γ i < (j:ℝ)+1)
  have hs : A ⊆ S.biUnion F := by
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := ha i hi
    refine Finset.mem_biUnion.mpr ⟨⌊γ i⌋₊, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.floor_mono hi₂)), Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    exact ⟨Nat.floor_le hi₁.le, Nat.lt_floor_add_one _⟩
  have hcard : A.card ≤ ∑ j ∈ S, (F j).card :=
    (Finset.card_le_card hs).trans Finset.card_biUnion_le
  calc (A.card:ℝ) ≤ ∑ j ∈ S, ((F j).card:ℝ) := by exact_mod_cast hcard
       _ ≤ ∑ _j ∈ S, L := Finset.sum_le_sum (fun j _ => hc j)
       _ = (S.card:ℝ)*L := by simp
       _ ≤ 10*T*L := by
         apply mul_le_mul_of_nonneg_right _ hl
         simp only [S, Finset.card_range, Nat.cast_add, Nat.cast_one]
         linarith [Nat.floor_le (by linarith : 0 ≤ 2*T)]

private theorem split_rect {n N : ℕ} {T a b : ℝ} (γ : Fin n → ℝ)
    (hg : ∀ i, 0 < γ i) (ha : T ≤ a) (hb : b ≤ 2*T) :
    let F := Finset.univ.filter (fun i => γ i ≤ 2*T)
    let H := F.filter (fun i => T/2 ≤ γ i)
    let D := F.filter (fun i => ¬ T/2 ≤ γ i)
    let f := fun i j => if a < γ i+γ j ∧ γ i+γ j ≤ b then cost N (γ i) (γ j) else 0
    block N γ a b = (∑ i ∈ H, ∑ j ∈ F, f i j) + (∑ i ∈ D, ∑ j ∈ H, f i j) := by
  intro F H D f
  have e : block N γ a b = ∑ i ∈ F, ∑ j ∈ F, f i j := by
    rw [block, Finset.sum_filter, Finset.sum_product]
    refine (Finset.sum_subset (Finset.subset_univ F) ?_).symm.trans ?_
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      have ht : ¬ γ i ≤ 2*T := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      exact ite_eq_right (fun h => by linarith [h.2, hg j])
    · apply Finset.sum_congr rfl
      intro i _
      symm
      apply Finset.sum_subset (Finset.subset_univ F)
      intro j _ hj
      have ht : ¬ γ j ≤ 2*T := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      exact ite_eq_right (fun h => by linarith [h.2, hg i])
  rw [e, ← Finset.sum_filter_add_sum_filter_not F (fun i => T/2 ≤ γ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (Finset.mem_filter.mp hi).2
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro j hj hj'
  have ht : ¬ T/2 ≤ γ j := fun h => hj' (Finset.mem_filter.mpr ⟨hj, h⟩)
  exact ite_eq_right (fun h => by linarith [h.1])

theorem pieces (hr : rectbound) : PieceEstimate := by
  refine ⟨2 * 10^40 * (10^4)^2, by positivity, ?_⟩
  intro N n γ hN hg hd U T a b ht ha hab hb hu
  let L := 10^4 * Real.log N
  have hl : 0 < L := mul_pos (by norm_num)
    (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  let F := Finset.univ.filter (fun i => γ i ≤ 2*T)
  let H := F.filter (fun i => T/2 ≤ γ i)
  let D := F.filter (fun i => ¬ T/2 ≤ γ i)
  have hv (A : Finset (Fin n)) (hA : A ⊆ F) : ∀ i ∈ A, 0 < γ i ∧ γ i ≤ 2*T :=
    fun i hi => ⟨hg i, (Finset.mem_filter.mp (hA hi)).2⟩
  have hx (A : Finset (Fin n)) (hA : A ⊆ F) (x : ℝ) :
      ((A.filter fun i => x ≤ γ i ∧ γ i < x+1).card:ℝ) ≤ L := by
    by_cases hh : (A.filter fun i => x ≤ γ i ∧ γ i < x+1).Nonempty
    · obtain ⟨i, hi⟩ := hh
      obtain ⟨hi', h₁, h₂⟩ := Finset.mem_filter.mp hi
      have h' := log_control hN ht hu (show -1 < x by linarith [hg i])
        (h₁.trans (hv A hA i hi').2)
      refine le_trans ?_ ((hd x).trans h')
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter (fun i => x ≤ γ i ∧ γ i < x+1) (Finset.subset_univ A))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh, Finset.card_empty, Nat.cast_zero]
      exact hl.le
  have hc (A : Finset (Fin n)) (hA : A ⊆ F) : (A.card:ℝ) ≤ 10*T*L :=
    count_points γ A ht hl.le (hx A hA) (hv A hA)
  have hs : H ⊆ F := Finset.filter_subset _ _
  have hds : D ⊆ F := Finset.filter_subset _ _
  have hm : ∀ i ∈ H, T/2 ≤ γ i := fun _ hi => (Finset.mem_filter.mp hi).2
  have hh := hr H F γ N T L a b (by omega) ht hl ha hab hb
    (hc H hs) (hc F (by exact Finset.Subset.refl _)) (hx H hs) (hx F (by exact Finset.Subset.refl _))
    (hv H hs) (hv F (by exact Finset.Subset.refl _)) (.inl hm)
  have hh' := hr D H γ N T L a b (by omega) ht hl ha hab hb
    (hc D hds) (hc H hs) (hx D hds) (hx H hs) (hv D hds) (hv H hs) (.inr hm)
  rw [split_rect γ hg ha hb]
  constructor
  · intro h
    refine (norm_add_le _ _).trans ((add_le_add (hh.1 h) (hh'.1 h)).trans ?_)
    exact le_of_eq (by dsimp [L, U]; ring)
  · intro h
    refine (norm_add_le _ _).trans ((add_le_add (hh.2 h) (hh'.2 h)).trans ?_)
    exact le_of_eq (by dsimp [L, U]; ring)

end WaveY
end

section
namespace WaveY

private theorem block_split {n N : ℕ} (γ : Fin n → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    block N γ a c = block N γ a b + block N γ b c := by
  simp only [block, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : γ i.1 + γ i.2 ≤ b
  · simp [h, h.trans hbc, not_lt.mpr h]
  · simp [h, lt_of_not_ge h, hab.trans_lt (lt_of_not_ge h)]

private theorem block_empty {n N : ℕ} (γ : Fin n → ℝ) {a b : ℝ} (hab : b ≤ a) :
    block N γ a b = 0 := by
  unfold block
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨_, h, h'⟩ := Finset.mem_filter.mp hi
  exact False.elim ((not_lt.mpr (h'.trans hab)) h)

private theorem low_sum {a b c : ℝ} {n N : ℕ} (γ : Fin n → ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (h : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → v ≤ 2 * u → ‖block N γ u v‖ ≤ c*u) :
    ‖block N γ a b‖ ≤ c*b := by
  have ha' : 0 < a := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ) < 2)
  have hs (j : ℕ) (t : ℝ) (ha₁ : a ≤ t) (hb₁ : t ≤ b) (ht : t ≤ 2^j * a) :
      ‖block N γ a t‖ ≤ c*t := by
    induction j generalizing t with
    | zero =>
      have h' : t ≤ 2*a := by norm_num at ht; linarith
      exact (h a t le_rfl ha₁ hb₁ h').trans (mul_le_mul_of_nonneg_left ha₁ hc)
    | succ j ih =>
      by_cases h' : t ≤ 2*a
      · exact (h a t le_rfl ha₁ hb₁ h').trans (mul_le_mul_of_nonneg_left ha₁ hc)
      have hs : a ≤ t/2 := by linarith
      have ht' : t/2 ≤ t := by linarith
      rw [pow_succ] at ht
      rw [block_split γ hs ht']
      have h₁ := ih (t/2) hs (by linarith) (by linarith)
      have h₂ := h (t/2) t hs ht' hb₁ (by linarith)
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by linarith))
  exact hs k b hab le_rfl ((div_lt_iff₀ ha').mp hk).le

private theorem high_sum {a b c : ℝ} {n N : ℕ} (γ : Fin n → ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c)
    (h : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → v ≤ 2*u → ‖block N γ u v‖ ≤ c/u) :
    ‖block N γ a b‖ ≤ 2 * (c/a) := by
  have ha' : 0 < a := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ) < 2)
  have hs (j : ℕ) (t : ℝ) (ha₁ : a ≤ t) (hb₁ : t ≤ b) (ht : b ≤ 2^j * t) :
      ‖block N γ t b‖ ≤ 2*(c/t) := by
    have ht₀ := ha'.trans_le ha₁
    have hct : 0 ≤ c/t := by positivity
    induction j generalizing t with
    | zero =>
      norm_num at ht
      exact (h t b ha₁ hb₁ le_rfl (by linarith)).trans (by linarith)
    | succ j ih =>
      by_cases h' : b ≤ 2*t
      · exact (h t b ha₁ hb₁ le_rfl h').trans (by linarith)
      have hs : t ≤ 2*t := by linarith
      have ht' : 2*t ≤ b := by linarith
      rw [pow_succ, mul_assoc] at ht
      rw [block_split γ hs ht']
      have h₁ := h t (2*t) ha₁ hs ht' le_rfl
      have h₂ := ih (2*t) (by linarith) ht' ht (by positivity) (by positivity)
      exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (by
        rw [show 2*(c/(2*t)) = c/t by ring]
        linarith))
  exact hs k a le_rfl hab ((div_lt_iff₀ ha').mp hk).le


private theorem full_sum {a b U C : ℝ} {n N : ℕ} (γ : Fin n → ℝ)
    (ha : 1 ≤ a) (hU : 0 < U) (hC : 0 ≤ C)
    (h : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b → v ≤ 2*u →
      (v ≤ U → ‖block N γ u v‖ ≤ (C/U)*u) ∧
      (U ≤ u → ‖block N γ u v‖ ≤ (C*U)/u)) :
    ‖block N γ a b‖ ≤ 3*C := by
  by_cases hba : b ≤ a
  · rw [block_empty γ hba, norm_zero]
    positivity
  have hab : a ≤ b := by linarith
  have hlo (s : ℝ) (has : a ≤ s) (hsb : s ≤ b) (hsu : s ≤ U) :
      ‖block N γ a s‖ ≤ C := by
    refine (low_sum γ ha has (div_nonneg hC hU.le)
      (fun u v hu huv hv h₂ => (h u v hu huv (hv.trans hsb) h₂).1 (hv.trans hsu))).trans ?_
    calc (C/U)*s ≤ (C/U)*U := by gcongr
         _ = C := div_mul_cancel₀ _ hU.ne'
  have hhi (s : ℝ) (has : a ≤ s) (hsb : s ≤ b) (hus : U ≤ s) :
      ‖block N γ s b‖ ≤ 2*C := by
    refine (high_sum γ (ha.trans has) hsb (mul_nonneg hC hU.le)
      (fun u v hu huv hv h₂ => (h u v (has.trans hu) huv hv h₂).2 (hus.trans hu))).trans ?_
    have he : C*U/s ≤ C := (div_le_iff₀ (hU.trans_le hus)).mpr
      (mul_le_mul_of_nonneg_left hus hC)
    linarith
  rcases le_total b U with hbu | hub
  · exact (hlo b hab le_rfl hbu).trans (by linarith)
  rcases le_total U a with hua | hau
  · exact (hhi a le_rfl hab hua).trans (by linarith)
  rw [block_split γ hau hub]
  exact (norm_add_le _ _).trans ((add_le_add (hlo U hau hub le_rfl)
    (hhi U hau hub le_rfl)).trans (by linarith))

theorem dyadic (h : PieceEstimate) : Target := by
  obtain ⟨C, hC, h⟩ := h
  intro _
  refine ⟨6*C, by positivity, ?_⟩
  intro N n γ hN hγ hd
  let U := (N:ℝ)^4
  let a := 2*Real.rpow U (2/3:ℝ)
  let b := 2*U*(Real.log U)^2
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hU' : 1 ≤ U := one_le_pow₀ hN'
  have hU : 0 < U := zero_lt_one.trans_le hU'
  have ha : 1 ≤ a := by
    have he := Real.one_le_rpow hU' (show (0:ℝ) ≤ 2/3 by norm_num)
    dsimp [a]
    linarith
  have hw : ‖block N γ a b‖ ≤ 3*(C*(Real.log N)^2) := by
    refine full_sum γ ha hU (by positivity) ?_
    intro u v hu huv hv h₂
    have hx := h N n γ hN (fun i => (hγ i).1) hd u u v (ha.trans hu) le_rfl huv h₂ (huv.trans hv)
    constructor
    · intro h₁
      exact (hx.1 h₁).trans (le_of_eq (by dsimp [U]; ring))
    · intro h₁
      exact (hx.2 h₁).trans (le_of_eq (by dsimp [U]; ring))
  let s := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
    Real.rpow U (2/3:ℝ) < (γ p.1 + γ p.2)/2 ∧
    (γ p.1 + γ p.2)/2 ≤ U*(Real.log U)^2)
  have hs : s = (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n =>
      a < γ p.1+γ p.2 ∧ γ p.1+γ p.2 ≤ b) := by
    ext p
    simp only [s, Finset.mem_filter, a, b]
    constructor
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, by linarith, by linarith⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨h₁, by linarith, by linarith⟩
  change |2*(∑ p ∈ s, cost N (γ p.1) (γ p.2)).re| ≤ 6*C*(Real.log N)^2
  rw [hs]
  change |2*(block N γ a b).re| ≤ 6*C*(Real.log N)^2
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [Complex.abs_re_le_norm (block N γ a b)]

end WaveY
end

theorem Conjectures.TriangleLogSaving.Y052 : (RiemannHypothesis →
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (n : ℕ) (γ : Fin n → ℝ),
      16 ≤ N →
      (∀ j : Fin n, 0 < γ j ∧
        riemannZeta ((1 / 2 : ℂ) + Complex.I * (γ j : ℂ)) = 0) →
      (∀ s0 : ℝ, ((Finset.univ.filter (fun j : Fin n => s0 ≤ γ j ∧ γ j < s0 + 1)).card : ℝ) ≤ 10 * Real.log (|s0| + 3)) →
      let U : ℝ := (N : ℝ) ^ 4
      let G : ℂ → ℂ → ℂ := fun ρ ρ' =>
        Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)
      |2 * (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n =>
            Real.rpow U (2 / 3 : ℝ) < (γ p.1 + γ p.2) / 2 ∧
            (γ p.1 + γ p.2) / 2 ≤ U * (Real.log U) ^ 2),
        let wdiff : ℝ := Real.exp (-(γ p.1 + γ p.2) / U) - (if γ p.1 + γ p.2 ≤ U then (1 : ℝ) else 0)
        let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.1 : ℂ)
        let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ p.2 : ℂ)
        (wdiff : ℂ) * G ρ ρ' *
          Complex.exp (Complex.I * ((γ p.1 + γ p.2 : ℝ) : ℂ) * (Real.log (N : ℝ) : ℂ))).re|
        ≤ C * (Real.log (N : ℝ)) ^ 2) := by
  exact WaveY.dyadic (WaveY.pieces (WaveY.rect (WaveY.mask WaveY.Taper.edge) WaveY.contract))
