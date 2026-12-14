import Conjectures.PlanarJacobian.BlueWindowInverseBound.GeneralChainGeometry
import Conjectures.PlanarJacobian.DegreeWindowReduction

noncomputable section
namespace BlueWindowClass

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section VerticalHelpers

/-- If both polynomials in a Jacobian pair satisfy `i ≤ 2 * j` on their support,
then `pderiv 0 P` and `pderiv 0 Q` both vanish along `Y = 0`, contradicting unit Jacobian. -/
theorem contradict_capped_one_neg_two {P Q : Plane k}
    (hj : IsUnit (bracket P Q))
    (hp : capped 1 (-2) 0 (embed P)) (hq : capped 1 (-2) 0 (embed Q)) : False := by
  have eval_pderiv0_zero : ∀ F : Plane k, capped 1 (-2) 0 (embed F) →
      MvPolynomial.eval ![1, (0 : k)] (MvPolynomial.pderiv 0 F) = 0 := by
    intro F hF
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_eq_zero fun e he => ?_
    have hcoeff : (MvPolynomial.pderiv 0 F).coeff e ≠ 0 :=
      MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_pderiv] at hcoeff
    let e' : Exp := e + Finsupp.single 0 1
    have hmem : e' ∈ F.support := by
      rw [MvPolynomial.mem_support_iff]
      intro hz
      apply hcoeff
      change F.coeff e' * _ = 0
      rw [hz, zero_mul]
    have hmemE : ((e' 0 : ℤ), e' 1) ∈ (embed F).coeff.support := by
      rw [support_embed_eq]
      exact Finset.mem_image_of_mem _ hmem
    have hcap := hF _ hmemE
    simp only [wt, e', Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at hcap
    have he1 : 0 < e 1 := by omega
    have hprod : (∏ i : Fin 2, (![1, (0 : k)] i) ^ e i) = 0 := by
      rw [Fin.prod_univ_two]
      simp [zero_pow he1.ne']
    rw [hprod, mul_zero]
  obtain ⟨u, hu⟩ := hj
  have h0 : MvPolynomial.eval ![1, (0 : k)] (bracket P Q) = 0 := by
    unfold bracket
    simp only [map_sub, map_mul, eval_pderiv0_zero P hp, eval_pderiv0_zero Q hq,
      zero_mul, mul_zero, sub_self]
  have hunit : IsUnit (MvPolynomial.eval ![1, (0 : k)] (bracket P Q)) := by
    rw [← hu]
    exact (MvPolynomial.eval ![1, (0 : k)]).isUnit_map u.isUnit
  rw [h0] at hunit
  exact not_isUnit_zero hunit

private theorem sum_nonzero_roots_eq [DecidableEq k] {f : k[X]} (hf : f ≠ 0) :
    (∑ x ∈ f.roots.toFinset.erase 0, f.rootMultiplicity x) + f.rootMultiplicity 0 = f.natDegree := by
  have hcard : f.roots.card = f.natDegree := (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hsum : ∑ x ∈ f.roots.toFinset, f.rootMultiplicity x = f.roots.card := by
    calc ∑ x ∈ f.roots.toFinset, f.rootMultiplicity x
        = ∑ x ∈ f.roots.toFinset, Multiset.count x f.roots := by
            refine Finset.sum_congr rfl fun x _ => (count_roots f).symm
      _ = f.roots.card := Multiset.toFinset_sum_count_eq f.roots
  by_cases h0 : (0 : k) ∈ f.roots.toFinset
  · have := Finset.sum_erase_add f.roots.toFinset (fun x => f.rootMultiplicity x) h0
    omega
  · have hrm0 : f.rootMultiplicity 0 = 0 := by
      rw [Multiset.mem_toFinset, mem_roots hf] at h0
      exact rootMultiplicity_eq_zero h0
    rw [Finset.erase_eq_of_notMem h0, hrm0, add_zero, hsum, hcard]

private theorem two_roots_of_lt_deg {f : k[X]} {u : k} (hf : f ≠ 0)
    (hpos : 0 < f.rootMultiplicity u) (hlt : f.rootMultiplicity u < f.natDegree) :
    ∃ x y : k, f.IsRoot x ∧ f.IsRoot y ∧ x ≠ y := by
  by_contra one
  obtain ⟨α, hα⟩ := single_order hf rfl one
  by_cases h : α = u
  · rw [h] at hα; omega
  · exact one ⟨α, u, (rootMultiplicity_pos hf).mp (by omega),
      (rootMultiplicity_pos hf).mp hpos, h⟩

private theorem step_translate_lt {p q : ℕ} {s : State} {x y g : ℕ}
    (h : StepPQ p q s x y g) (hg : 0 < g) : g < s.b := by
  cases h with
  | descend => omega
  | translate _ _ _ _ _ _ hlt _ _ _ => exact hlt

/-- Given a vertical first step and an unpacked non-vertical second step with `g2 > 0`,
transfers the reduced denominator of the second step to every root multiplicity of `f`,
along with the companion ODE and nonresonance for `f`. -/
theorem vertical_next_divisor {P Q : Plane k} {p q a b dy0 dx2 dy2 g2 : ℕ}
    {u v a2 b2 : k} {f f2 : k[X]}
    (s : StandardPQ P Q p q a b)
    (l : LatticePQ p q (start a b) (embed P) (embed Q) 0 dy0 u v f)
    (site : SitePQ p q (next (start a b) 0 dy0) (embed P) (embed Q))
    (l2 : LatticePQ p q (next (start a b) 0 dy0) (embed P) (embed Q) dx2 dy2 a2 b2 f2)
    (step2 : StepPQ p q (next (start a b) 0 dy0) (a - dx2) ((b - dy0) - dy2) g2)
    (hg2_root : g2 = 0 ∨ ∃ u2 : k, u2 ≠ 0 ∧ f2.rootMultiplicity u2 = g2)
    (hdx2 : 0 < dx2) (hg2 : 0 < g2) :
    let d2 := a * dy2 - (b - dy0) * dx2
    let D2 := dy2 - dx2
    (∀ z : k, d2 / Nat.gcd d2 D2 ∣ f.rootMultiplicity z) ∧
    (∀ z : k, f.IsRoot z → f.rootMultiplicity z ≠ a) ∧
    (∃ w : k[X], C (a : k) * f * w.derivative - f.derivative * w = f) := by
  have hp_pos : 0 < p := by have := s.p_ge; omega
  obtain ⟨c, hc, hj⟩ := jac_embed_unit (P := P) (Q := Q) s.jacobian
  have hrow1 : RowAt 1 0 (embed P) (p * a) (C u * f ^ p) := by
    refine reweight (r := 1) (t := 0) (e := p * a) (by have := l.height; omega) (by decide)
      (by simp [start]) ?_ l.face.left
    simp only [start, Nat.mul_zero, Nat.sub_zero, one_mul, Nat.cast_mul]
    ring
  obtain ⟨nf, w, hw_ode, _⟩ := power_companion hp_pos (by decide : (1 : ℤ) ≠ 0)
    (by decide : (1 : ℤ) + 0 = (1 : ℕ)) s.positive hrow1 hc hj
  have hw_clean : C (a : k) * f * w.derivative - f.derivative * w = f := by
    simpa only [Nat.cast_one, Int.cast_one, map_one, one_mul] using hw_ode
  have hnonres : ∀ z : k, f.IsRoot z → f.rootMultiplicity z ≠ a := by
    intro z hz
    have hne := companion_nonresonance nf (by decide : 0 < 1) (by simp) hz hw_ode
    simpa only [one_mul] using hne.symm
  have hrow2 : RowAt (dy2 : ℤ) (-(dx2 : ℤ)) (embed P) (p * (a * dy2 - (b - dy0) * dx2))
      (C a2 * f2 ^ p) := by
    simpa [next, start] using l2.face.left
  have hd2_pos : 0 < a * dy2 - (b - dy0) * dx2 := by
    simpa [next, start] using l2.face.pos
  have htot2 : dx2 < dy2 := by
    simpa [next, start] using l2.total
  have hab2 : a < b - dy0 := by
    simpa [next, start] using site.above
  have hdeg_f2 : f2.natDegree = b - dy0 := by
    simpa [next, start] using l2.face.degree
  have hmult_f2_lt : g2 < b - dy0 := by
    simpa [next, start] using step_translate_lt step2 hg2
  obtain ⟨u2, _, hu2_rm⟩ := hg2_root.resolve_left hg2.ne'
  obtain ⟨x2, y2, hx2_r, hy2_r, hxy2⟩ := two_roots_of_lt_deg l2.face.root
    (by rw [hu2_rm]; exact hg2) (by rw [hu2_rm, hdeg_f2]; exact hmult_f2_lt)
  have hdeg_eq : (C u * f ^ p).rootMultiplicity 0 = (C a2 * f2 ^ p).natDegree := by
    rw [natDegree_C_mul l2.face.scaleP, natDegree_pow, hdeg_f2,
      direct_order l.face.scaleP l.face.root l.bottom p]
    rfl
  have hratio : (p * (a * dy2 - (b - dy0) * dx2)) * 1 < (p * a) * (dy2 - dx2) := by
    rw [mul_one, Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_left _ hp_pos
    have h1 : a * dx2 < (b - dy0) * dx2 := Nat.mul_lt_mul_of_pos_right hab2 hdx2
    have h2 : a * (dy2 - dx2) = a * dy2 - a * dx2 := Nat.mul_sub a dy2 dx2
    omega
  have adj : Adjacent (dy2 : ℤ) (-(dx2 : ℤ)) 1 0 (embed P)
      (p * (a * dy2 - (b - dy0) * dx2)) (p * a) (dy2 - dx2) 1 (C a2 * f2 ^ p) (C u * f ^ p) := by
    refine ⟨hrow2, hrow1, by have := l2.height; omega, by decide,
      Nat.mul_pos hp_pos hd2_pos, Nat.mul_pos hp_pos s.positive,
      by rw [Nat.cast_sub htot2.le]; ring, by decide, hdeg_eq, hratio⟩
  have hdiv_all := adj.root_divisor c hc hj
    (by simp [IsRoot, show f2.eval x2 = 0 from hx2_r, zero_pow hp_pos.ne'])
    (by simp [IsRoot, show f2.eval y2 = 0 from hy2_r, zero_pow hp_pos.ne']) hxy2
  refine ⟨?_, hnonres, w, hw_clean⟩
  intro z
  have hz := hdiv_all z
  have hrm_pow : (C u * f ^ p).rootMultiplicity z = p * f.rootMultiplicity z := by
    rw [rootMultiplicity_C_mul l.face.scaleP]
    have hp_aux : ∀ m : ℕ, (f ^ m).rootMultiplicity z = m * f.rootMultiplicity z := by
      intro m
      induction m with
      | zero => simp [rootMultiplicity_eq_zero, IsRoot]
      | succ m ihm =>
        rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ nf) nf), ihm, Nat.succ_mul]
    exact hp_aux p
  rw [hrm_pow, Nat.mul_left_comm (dy2 - dx2) p] at hz
  have hdvd : a * dy2 - (b - dy0) * dx2 ∣ (dy2 - dx2) * f.rootMultiplicity z :=
    Nat.dvd_of_mul_dvd_mul_left hp_pos hz
  exact reduced_denominator hd2_pos hdvd

/-- Vertical Kill A: when `q2 = dy0 = a`, every nonzero root has multiplicity divisible by `a`
and summing to `a`, so some nonzero root has multiplicity `a`, contradicting nonresonance. -/
theorem vertical_kill_single_block {f : k[X]} {a b : ℕ}
    (hf : f ≠ 0) (ha : 0 < a) (hdeg : f.natDegree = b)
    (h0 : f.rootMultiplicity 0 = b - a) (hab : a ≤ b)
    (hdiv : ∀ z : k, a ∣ f.rootMultiplicity z)
    (hnonres : ∀ z : k, f.IsRoot z → f.rootMultiplicity z ≠ a) : False := by
  classical
  have hsum := sum_nonzero_roots_eq hf
  rw [h0, hdeg] at hsum
  have hsum_eq : ∑ x ∈ f.roots.toFinset.erase 0, f.rootMultiplicity x = a := by omega
  have hne : (f.roots.toFinset.erase 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_eq
    omega
  obtain ⟨z, hz⟩ := hne
  have hz_mem : z ∈ f.roots.toFinset := Finset.mem_of_mem_erase hz
  have hz_root : f.IsRoot z := (mem_roots hf).mp (Multiset.mem_toFinset.mp hz_mem)
  have hrm_pos : 0 < f.rootMultiplicity z := (rootMultiplicity_pos hf).mpr hz_root
  have hrm_ge : a ≤ f.rootMultiplicity z := Nat.le_of_dvd hrm_pos (hdiv z)
  have hrm_le : f.rootMultiplicity z ≤ a := by
    rw [← hsum_eq]
    exact Finset.single_le_sum (f := fun x => f.rootMultiplicity x) (fun _ _ => Nat.zero_le _) hz
  exact hnonres z hz_root (by omega)

/-- Pure polynomial coefficient recurrence killing `a * f * w' - f' * w = f` when
`f = C c0 * (X^r * (X - C u)^m)^a` with `r ≥ 2`, `m ≥ 1`, `a ≥ 1`, `u ≠ 0`. -/
theorem companion_two_root_power_impossible {c0 u : k} {r m a : ℕ} {w : k[X]}
    (hc0 : c0 ≠ 0) (hu : u ≠ 0) (hr : 2 ≤ r) (hm : 1 ≤ m) (ha : 1 ≤ a)
    (hode : C (a : k) * (C c0 * (X ^ r * (X - C u) ^ m) ^ a) * w.derivative -
      (C c0 * (X ^ r * (X - C u) ^ m) ^ a).derivative * w =
      C c0 * (X ^ r * (X - C u) ^ m) ^ a) : False := by
  let g : k[X] := X ^ r * (X - C u) ^ m
  have hg_ne : g ≠ 0 := mul_ne_zero (pow_ne_zero r X_ne_zero) (pow_ne_zero m (X_sub_C_ne_zero u))
  have hcancel1 : C c0 * g ^ (a - 1) ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hc0) (pow_ne_zero _ hg_ne)
  have hg_pow : g ^ a = g ^ (a - 1) * g := by
    conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ]
  have hg_der : (C c0 * g ^ a).derivative = C c0 * C (a : k) * g ^ (a - 1) * g.derivative := by
    rw [derivative_C_mul, derivative_pow, C_eq_natCast]
    ring
  have hode1 : C (a : k) * (g * w.derivative - g.derivative * w) = g := by
    apply mul_left_cancel₀ hcancel1
    change C (a : k) * (C c0 * g ^ a) * w.derivative -
      (C c0 * g ^ a).derivative * w = C c0 * g ^ a at hode
    rw [hg_der, hg_pow] at hode
    linear_combination hode
  have hg_split : g = X ^ (r - 1) * (X - C u) ^ (m - 1) * (X * (X - C u)) := by
    dsimp only [g]
    have hr1 : (X : k[X]) ^ r = X ^ (r - 1) * X := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ]
    have hm1 : (X - C u) ^ m = (X - C u) ^ (m - 1) * (X - C u) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hr1, hm1]
    ring
  have hg_der2 : g.derivative =
      X ^ (r - 1) * (X - C u) ^ (m - 1) * (C ((r + m : ℕ) : k) * X - C ((r : k) * u)) := by
    dsimp only [g]
    rw [derivative_mul, derivative_X_pow, derivative_pow, derivative_X_sub_C, mul_one,
      C_eq_natCast, C_eq_natCast]
    have hr1 : (X : k[X]) ^ r = X ^ (r - 1) * X := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ]
    have hm1 : (X - C u) ^ m = (X - C u) ^ (m - 1) * (X - C u) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hr1, hm1, Nat.cast_add, map_add, map_mul, C_eq_natCast, C_eq_natCast]
    ring
  have hcancel2 : X ^ (r - 1) * (X - C u) ^ (m - 1) ≠ (0 : k[X]) :=
    mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero u))
  have hode2 : C (a : k) * (X ^ 2 * w.derivative - C u * X * w.derivative -
      C ((r + m : ℕ) : k) * X * w + C ((r : k) * u) * w) = X ^ 2 - C u * X := by
    apply mul_left_cancel₀ hcancel2
    rw [hg_der2, hg_split] at hode1
    linear_combination hode1
  have hcoeff : ∀ j : ℕ, 1 ≤ j →
      (a : k) * ((if j = 1 then (0 : k) else ((j - 1 : ℕ) : k) * w.coeff (j - 1)) -
        u * ((j : k) * w.coeff j) - ((r + m : ℕ) : k) * w.coeff (j - 1) +
        (r : k) * u * w.coeff j) = (X ^ 2 - C u * X : k[X]).coeff j := by
    intro j hj
    have h := congrArg (fun p : k[X] => p.coeff j) hode2
    rw [coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub] at h
    have h1 : (X ^ 2 * w.derivative).coeff j =
        if j = 1 then 0 else ((j - 1 : ℕ) : k) * w.coeff (j - 1) := by
      split_ifs with h1
      · subst h1
        rw [mul_comm, coeff_mul_X_pow']
        simp
      · obtain ⟨t, rfl⟩ : ∃ t, j = t + 2 := ⟨j - 2, by omega⟩
        rw [mul_comm, coeff_mul_X_pow, coeff_derivative]
        have : t + 2 - 1 = t + 1 := by omega
        rw [this]
        push_cast; ring
    have h2 : (C u * X * w.derivative).coeff j = u * ((j : k) * w.coeff j) := by
      obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
      rw [mul_assoc, coeff_C_mul, coeff_X_mul, coeff_derivative]
      push_cast; ring
    have h3 : (C ((r + m : ℕ) : k) * X * w).coeff j = ((r + m : ℕ) : k) * w.coeff (j - 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
      rw [mul_assoc, coeff_C_mul, coeff_X_mul]
      simp
    have h4 : (C ((r : k) * u) * w).coeff j = (r : k) * u * w.coeff j := by
      rw [coeff_C_mul]
    rw [h1, h2, h3, h4] at h
    exact h
  have h1 := hcoeff 1 (by omega)
  simp only [ite_true, Nat.sub_self, Nat.cast_one, one_mul, zero_sub] at h1
  have hrhs1 : (X ^ 2 - C u * X : k[X]).coeff 1 = -u := by
    rw [Polynomial.coeff_sub, coeff_X_pow, coeff_C_mul_X]
    norm_num
  rw [hrhs1] at h1
  have h0_eq : w.coeff 0 = 0 := by
    have h0 := congrArg (fun p : k[X] => p.coeff 0) hode2
    rw [coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_sub,
      Polynomial.coeff_sub, coeff_X_pow, coeff_C_mul_X] at h0
    have hX2 : (X ^ 2 * w.derivative).coeff 0 = 0 := by
      rw [pow_two, mul_assoc, coeff_X_mul_zero]
    have hX1 : (C u * X * w.derivative).coeff 0 = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
    have hX3 : (C ((r + m : ℕ) : k) * X * w).coeff 0 = 0 := by
      rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
    rw [hX2, hX1, hX3, coeff_C_mul] at h0
    simp only [show ¬ (0 : ℕ) = 2 by decide, show ¬ (0 : ℕ) = 1 by decide, ite_false,
      sub_zero, zero_add] at h0
    have ha_ne : (a : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hr_ne : (r : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfac : (a : k) * ((r : k) * u) ≠ 0 := mul_ne_zero ha_ne (mul_ne_zero hr_ne hu)
    apply (mul_eq_zero.mp (show (a : k) * ((r : k) * u) * w.coeff 0 = 0 by
      linear_combination h0)).resolve_left hfac
  rw [h0_eq, mul_zero, sub_zero] at h1
  have hw1 : (a : k) * ((r : k) - 1) * w.coeff 1 = -1 := by
    apply mul_right_cancel₀ hu
    linear_combination h1
  have h2 := hcoeff 2 (by omega)
  simp only [show (2 : ℕ) ≠ 1 by decide, ite_false, show (2 : ℕ) - 1 = 1 by decide,
    Nat.cast_one, one_mul, Nat.cast_ofNat] at h2
  have hrhs2 : (X ^ 2 - C u * X : k[X]).coeff 2 = 1 := by
    rw [Polynomial.coeff_sub, coeff_X_pow, coeff_C_mul_X]
    norm_num
  rw [hrhs2] at h2
  have hw2_eq : (a : k) * ((r : k) - 1) * ((r : k) - 2) * u * w.coeff 2 = -(m : k) := by
    push_cast at h2
    linear_combination ((r : k) - 1) * h2 + ((r : k) + (m : k) - 1) * hw1
  have hm_ne : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hr2 : r = 2
  · subst hr2
    norm_num at hw2_eq
    omega
  have hw2_ne : w.coeff 2 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hw2_eq
    exact hm_ne (by linear_combination hw2_eq)
  have hstep : ∀ j : ℕ, 3 ≤ j → j ≤ r →
      ((r : k) - (j : k)) * u * w.coeff j = ((r + m + 1 - j : ℕ) : k) * w.coeff (j - 1) := by
    intro j hj3 hjr
    have hj := hcoeff j (by omega)
    have hne1 : j ≠ 1 := by omega
    simp only [hne1, ite_false] at hj
    have hrhsj : (X ^ 2 - C u * X : k[X]).coeff j = 0 := by
      rw [Polynomial.coeff_sub, coeff_X_pow, coeff_C_mul_X]
      have hne2 : j ≠ 2 := by omega
      simp [hne2, hne1]
    rw [hrhsj] at hj
    have ha_ne : (a : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hj0 := (mul_eq_zero.mp hj).resolve_left ha_ne
    have hsub1 : ((j - 1 : ℕ) : k) = (j : k) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have hsub2 : ((r + m + 1 - j : ℕ) : k) = (r : k) + (m : k) + 1 - (j : k) := by
      rw [Nat.cast_sub (by omega : j ≤ r + m + 1)]
      push_cast; ring
    rw [hsub1] at hj0
    rw [hsub2]
    push_cast at hj0
    linear_combination hj0
  have hind : ∀ j : ℕ, 2 ≤ j → j < r → w.coeff j ≠ 0 := by
    intro j hj2 hjr
    induction j with
    | zero => omega
    | succ n ih =>
      by_cases hn2 : n + 1 = 2
      · rw [hn2]; exact hw2_ne
      · have hne_prev : w.coeff n ≠ 0 := ih (by omega) (by omega)
        have heq := hstep (n + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at heq
        intro hz
        rw [hz, mul_zero] at heq
        have hpos_coeff : ((r + m + 1 - (n + 1) : ℕ) : k) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero hpos_coeff hne_prev heq.symm
  have hlast := hstep r (by omega) (le_refl r)
  simp only [sub_self, zero_mul] at hlast
  have hprev_ne : w.coeff (r - 1) ≠ 0 := hind (r - 1) (by omega) (by omega)
  have hcoeff_ne : ((r + m + 1 - r : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero hcoeff_ne hprev_ne hlast.symm

/-- Vertical Kill B: when `q2 = a`, `b - dy0 = r * a` (`r ≥ 2`), `dy0 = m * a` (`m ∈ {2, 3}`),
nonresonance forces a unique nonzero root of multiplicity `m * a`, contradicting the companion ODE. -/
theorem vertical_kill_multi_block {f w : k[X]} {a r m : ℕ}
    (hf : f ≠ 0) (ha : 1 ≤ a) (hr : 2 ≤ r) (hm_lo : 2 ≤ m) (hm_hi : m ≤ 3)
    (hdeg : f.natDegree = (r + m) * a)
    (h0 : f.rootMultiplicity 0 = r * a)
    (hdiv : ∀ z : k, a ∣ f.rootMultiplicity z)
    (hnonres : ∀ z : k, f.IsRoot z → f.rootMultiplicity z ≠ a)
    (hode : C (a : k) * f * w.derivative - f.derivative * w = f) : False := by
  classical
  have hsum := sum_nonzero_roots_eq hf
  rw [h0, hdeg] at hsum
  have hsum_eq : ∑ x ∈ f.roots.toFinset.erase 0, f.rootMultiplicity x = m * a := by
    have : (r + m) * a = r * a + m * a := Nat.add_mul r m a
    omega
  have hne : (f.roots.toFinset.erase 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_eq
    have : 0 < m * a := Nat.mul_pos (by omega) ha
    omega
  obtain ⟨u, hu_mem⟩ := hne
  have hu_ne : u ≠ 0 := (Finset.mem_erase.mp hu_mem).1
  have hge2a : ∀ z ∈ f.roots.toFinset.erase 0, 2 * a ≤ f.rootMultiplicity z := by
    intro z hz
    have hz_r : f.IsRoot z := (mem_roots hf).mp (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz))
    have hpos : 0 < f.rootMultiplicity z := (rootMultiplicity_pos hf).mpr hz_r
    obtain ⟨t, ht⟩ := hdiv z
    have hne1 : t ≠ 1 := by
      intro h1; subst h1; exact hnonres z hz_r (by omega)
    have hne0 : t ≠ 0 := by intro h0; subst h0; omega
    have h2 : 2 ≤ t := by omega
    calc 2 * a ≤ t * a := Nat.mul_le_mul_right a h2
      _ = a * t := Nat.mul_comm t a
      _ = f.rootMultiplicity z := ht.symm
  have honly : f.roots.toFinset.erase 0 = {u} := by
    ext z
    simp only [Finset.mem_singleton]
    constructor
    · intro hz
      by_contra hzu
      have hpair : ({z, u} : Finset k) ⊆ f.roots.toFinset.erase 0 := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun t => f.rootMultiplicity t) hpair
      rw [Finset.sum_pair hzu, hsum_eq] at hle
      have h1 := hge2a z hz
      have h2 := hge2a u hu_mem
      have h3 : m * a ≤ 3 * a := Nat.mul_le_mul_right a hm_hi
      omega
    · rintro rfl; exact hu_mem
  have hu_rm : f.rootMultiplicity u = m * a := by
    rw [honly, Finset.sum_singleton] at hsum_eq
    exact hsum_eq
  let g : k[X] := (X ^ r * (X - C u) ^ m) ^ a
  have hg_monic : g.Monic :=
    ((monic_X_pow r).mul ((monic_X_sub_C u).pow m)).pow a
  have hg_rm : ∀ x : k, g.rootMultiplicity x = f.rootMultiplicity x := by
    intro x
    have hpow : ∀ (p : k[X]) (hp : p ≠ 0) (n : ℕ), (p ^ n).rootMultiplicity x = n * p.rootMultiplicity x := by
      intro p hp n
      induction n with
      | zero => simp [rootMultiplicity_eq_zero, IsRoot]
      | succ n ih =>
        rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]
    have hX_rm : (X : k[X]).rootMultiplicity x = if x = 0 then 1 else 0 := by
      simpa using rootMultiplicity_X_sub_C (x := x) (y := (0 : k))
    have hXu_rm : (X - C u : k[X]).rootMultiplicity x = if x = u then 1 else 0 :=
      rootMultiplicity_X_sub_C
    dsimp only [g]
    rw [hpow _ (mul_ne_zero (pow_ne_zero r X_ne_zero) (pow_ne_zero m (X_sub_C_ne_zero u))) a,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero r X_ne_zero) (pow_ne_zero m (X_sub_C_ne_zero u))),
      hpow X X_ne_zero r, hpow (X - C u) (X_sub_C_ne_zero u) m, hX_rm, hXu_rm]
    by_cases hx0 : x = 0
    · subst hx0
      simp [hu_ne.symm, h0, Nat.mul_comm]
    · by_cases hxu : x = u
      · subst hxu
        simp [hx0, hu_rm, Nat.mul_comm]
      · simp only [hx0, hxu, ite_false, mul_zero, add_zero]
        symm
        have hnotmem : x ∉ f.roots.toFinset.erase 0 := by
          rw [honly, Finset.mem_singleton]; exact hxu
        have hnotroot : ¬ f.IsRoot x := by
          intro hr'
          apply hnotmem
          exact Finset.mem_erase.mpr ⟨hx0, Multiset.mem_toFinset.mpr ((mem_roots hf).mpr hr')⟩
        exact rootMultiplicity_eq_zero hnotroot
  have hroots_eq : f.roots = g.roots := by
    ext x
    rw [count_roots, count_roots, hg_rm]
  have hfeq : f = C f.leadingCoeff * g := by
    have h1 := (IsAlgClosed.splits f).eq_prod_roots
    have h2 := (IsAlgClosed.splits g).eq_prod_roots
    rw [← hroots_eq, hg_monic.leadingCoeff, map_one, one_mul] at h2
    conv_lhs => rw [h1, ← h2]
  rw [hfeq] at hode
  exact companion_two_root_power_impossible (leadingCoeff_ne_zero.mpr hf) hu_ne hr (by omega) ha hode

end VerticalHelpers

section Kill832Branch28

private theorem cap_first_general {F G : L k} {x b : ℕ} {c : k}
    (h : AtCorner F x b 0) (hb : 0 < b) (lt : b < x)
    (hc : c ≠ 0) (hj : jac F G = single (0, 0) c) :
    capped 1 (-1) ((x : ℤ) - b) F := by
  rcases h.touch (R := 1) (T := -1) (by decide) (by decide) with
      done | ⟨r, t, hr, neg, ab, cap, deg, low⟩
  · simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using done
  let D := (r + t).toNat
  let d := (r * (x : ℤ) + t * (b : ℤ)).toNat
  have sum : r + t = (D : ℤ) := by unfold D; omega
  have pos : 0 < D := by omega
  have diff := mul_pos hr (show (0 : ℤ) < (x : ℤ) - b by omega)
  have big : (b : ℤ) * D < r * x + t * b := by
    rw [← sum]; linear_combination diff
  have hnonneg : 0 ≤ (b : ℤ) * D := by positivity
  have wt : r * x + t * b = d := by
    unfold d
    rw [Int.toNat_of_nonneg (le_trans hnonneg big.le)]
  rw [wt] at cap deg low big
  have hd_pos : 0 < d := by
    have : (0 : ℤ) < d := lt_of_le_of_lt hnonneg big
    omega
  have row : RowAt r t F d (topRow r t d F) :=
    ⟨cap, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have one : ¬ ∃ u v : k, (topRow r t d F).IsRoot u ∧ (topRow r t d F).IsRoot v ∧ u ≠ v := by
    classical
    rintro ⟨u, v, hu, hv, hne⟩
    obtain ⟨w, ode, _⟩ := exists_companion hr.ne' sum hd_pos
      row.cap (row.row.symm ▸ row.nz) c hc hj
    rw [row.row] at ode
    obtain ⟨z, _, zbig⟩ := companion_large_root row.nz pos (Int.cast_ne_zero.mpr hr.ne') hu hv hne ode
    have ord : (topRow r t d F).rootMultiplicity z ≤ (topRow r t d F).natDegree := by
      rw [← count_roots]
      exact (Multiset.count_le_card _ _).trans (card_roots' _)
    rw [Nat.mul_comm] at zbig
    have hbigN : b * D < d := by exact_mod_cast big
    rw [← deg] at hbigN
    exact hbigN.not_ge (le_trans zbig.le (Nat.mul_le_mul_right D ord))
  have m : b - 1 ∈ (topRow r t d F).support :=
    mem_support_iff.mpr fun z => one (two_roots_of_gap deg low z)
  obtain ⟨i, hi⟩ := topRow_grid r t d F _ m
  rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hi
  have key : r * (i - x) = t := by linear_combination hi - wt
  have l : -1 < i - x := lt_of_mul_lt_mul_left (by rw [key]; omega : r * (-1) < r * (i - x)) hr.le
  have u : i - x < 0 := lt_of_mul_lt_mul_left (by rw [key]; omega : r * (i - x) < r * 0) hr.le
  omega

private theorem kill_8_32_face {P' Q' : L k} {r s E : ℕ} {b : k[X]} {c : k}
    (hr_pos : 0 < r) (hs_eq : s = r + E) (hE_pos : 0 < E) (hE_lt : E < r)
    (hcop_rE : Nat.Coprime r E)
    (hb_row : RowAt (r : ℤ) (-(s : ℤ)) P' (8 * (r - E)) b)
    (hb_deg : b.natDegree = 8) (hb_low_ex : ∃ j ∈ b.support, j < 8)
    (hb_even : ∀ z : k, 2 ∣ b.rootMultiplicity z)
    (hc : c ≠ 0) (hj : jac P' Q' = single (0, 0) c) : False := by
  classical
  have hb_low : b.rootMultiplicity 0 < 8 := by
    obtain ⟨j, hj, hlt⟩ := hb_low_ex
    rw [rootMultiplicity_eq_natTrailingDegree']
    exact (natTrailingDegree_le_of_mem_supp j hj).trans_lt hlt
  have hb_two : ∃ x y : k, b.IsRoot x ∧ b.IsRoot y ∧ x ≠ y := by
    by_contra one
    have hline : (r : ℤ) * 16 + (-(s : ℤ)) * (8 : ℕ) = ((8 * (r - E) : ℕ) : ℤ) := by omega
    obtain ⟨m, hm⟩ := single_angle hb_row hline hb_deg hb_low_ex one
    have hrsZ : (r : ℤ) < s := by omega
    have hs2rZ : (s : ℤ) < 2 * r := by omega
    have hms : (s : ℤ) = m * r := by linear_combination -hm
    have h1 : 1 * (r : ℤ) < m * r := by omega
    have h2 : m * (r : ℤ) < 2 * r := by omega
    have hm1 : 1 < m := lt_of_mul_lt_mul_right h1 (by omega)
    have hm2 : m < 2 := lt_of_mul_lt_mul_right h2 (by omega)
    omega
  obtain ⟨x1, y1, hx1, hy1, hxy1⟩ := hb_two
  have hsum_rs : (r : ℤ) + -(s : ℤ) = -(E : ℤ) := by omega
  obtain ⟨z_res, hz_root, hz_dvd⟩ :=
    negative_resonance (by omega) hsum_rs (by omega) hE_pos hb_row hc hj hx1 hy1 hxy1
  have hmz_pos : 0 < b.rootMultiplicity z_res := (rootMultiplicity_pos hb_row.nz).mpr hz_root
  have hmz_lt : b.rootMultiplicity z_res < 8 := by
    have := root_lt_of_two hb_row.nz hx1 hy1 hxy1 z_res
    omega
  obtain ⟨kz, hkz⟩ := hb_even z_res
  have hkz_range : kz = 1 ∨ kz = 2 ∨ kz = 3 := by omega
  have hj0_mem : b.rootMultiplicity 0 ∈ (topRow (r : ℤ) (-(s : ℤ)) ((8 * (r - E) : ℕ) : ℤ) P').support := by
    rw [hb_row.row]; exact row_ord_mem hb_row.nz
  obtain ⟨i0, hi0⟩ := topRow_grid (r : ℤ) (-(s : ℤ)) ((8 * (r - E) : ℕ) : ℤ) P' _ hj0_mem
  have hj0_dvd_r : r ∣ (8 - b.rootMultiplicity 0) := by
    have hsub_s : (s : ℤ) = (r : ℤ) + E := by omega
    have hsub_d : ((8 * (r - E) : ℕ) : ℤ) = 8 * ((r : ℤ) - E) := by omega
    rw [hsub_s, hsub_d] at hi0
    have hdvdZ : (r : ℤ) ∣ (E : ℤ) * ((8 - b.rootMultiplicity 0 : ℕ) : ℤ) := by
      refine ⟨8 + (b.rootMultiplicity 0 : ℤ) - i0, ?_⟩
      rw [Nat.cast_sub hb_low.le]
      linear_combination hi0
    have hdvdN : r ∣ E * (8 - b.rootMultiplicity 0) := by exact_mod_cast hdvdZ
    exact hcop_rE.dvd_of_dvd_mul_left hdvdN
  obtain ⟨kj0, hkj0⟩ := hb_even 0
  have h8mj0 : 8 - b.rootMultiplicity 0 = 2 ∨ 8 - b.rootMultiplicity 0 = 4 ∨
      8 - b.rootMultiplicity 0 = 6 ∨ 8 - b.rootMultiplicity 0 = 8 := by omega
  have hforced : r = 3 ∧ E = 2 ∧ b.rootMultiplicity 0 = 2 ∧ b.rootMultiplicity z_res = 4 := by
    have h8_dvd : 8 * (r - E) ∣ E * (2 * kz) := by rwa [hkz] at hz_dvd
    have h4_dvd : 4 * (r - E) ∣ E * kz := by
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      have h1 : 2 * (4 * (r - E)) = 8 * (r - E) := by ring
      have h2 : 2 * (E * kz) = E * (2 * kz) := by ring
      rwa [h1, h2]
    have h4_dvd_Ekz : 4 ∣ E * kz := (Nat.dvd_mul_right 4 (r - E)).trans h4_dvd
    have hE_even : 2 ∣ E := by
      rcases hkz_range with rfl | rfl | rfl
      · have : 4 ∣ E := by simpa using h4_dvd_Ekz
        omega
      · apply Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2)
        simpa [Nat.mul_comm] using h4_dvd_Ekz
      · have : 4 ∣ E := (by decide : Nat.Coprime 4 3).dvd_of_dvd_mul_right h4_dvd_Ekz
        omega
    have hr_odd : ¬ (2 ∣ r) := by
      intro hr2
      have hg : 2 ∣ Nat.gcd r E := Nat.dvd_gcd hr2 hE_even
      rw [hcop_rE.gcd_eq_one] at hg
      omega
    have hr_eq3 : r = 3 := by
      rcases h8mj0 with h | h | h | h
      · have := Nat.le_of_dvd (by omega) (h ▸ hj0_dvd_r); omega
      · have hd := h ▸ hj0_dvd_r
        have := Nat.le_of_dvd (by omega) hd
        interval_cases r <;> omega
      · have hd := h ▸ hj0_dvd_r
        have := Nat.le_of_dvd (by omega) hd
        interval_cases r <;> omega
      · have hd := h ▸ hj0_dvd_r
        have := Nat.le_of_dvd (by omega) hd
        interval_cases r <;> omega
    have hE_eq2 : E = 2 := by
      obtain ⟨kE, hkE⟩ := hE_even
      omega
    have hkz_eq2 : kz = 2 := by
      rw [hE_eq2] at h4_dvd_Ekz
      rcases hkz_range with rfl | rfl | rfl <;> omega
    have hj0_eq2 : b.rootMultiplicity 0 = 2 := by
      rw [hr_eq3] at hj0_dvd_r
      omega
    exact ⟨hr_eq3, hE_eq2, hj0_eq2, by omega⟩
  obtain ⟨hr3, hE2, hj0_2, hmz_4⟩ := hforced
  have hs5 : s = 5 := by omega
  have hmod3 : ∀ j ∈ b.support, j = 2 ∨ j = 5 ∨ j = 8 := by
    intro j hj_supp
    have hj_le : j ≤ 8 := hb_deg ▸ le_natDegree_of_mem_supp j hj_supp
    have hj_ge : 2 ≤ j := by
      rw [← hj0_2, rootMultiplicity_eq_natTrailingDegree']
      exact natTrailingDegree_le_of_mem_supp j hj_supp
    have hj_top : j ∈ (topRow (r : ℤ) (-(s : ℤ)) ((8 * (r - E) : ℕ) : ℤ) P').support := by
      rwa [hb_row.row]
    obtain ⟨ij, hij⟩ := topRow_grid (r : ℤ) (-(s : ℤ)) ((8 * (r - E) : ℕ) : ℤ) P' j hj_top
    rw [hr3, hs5, hE2] at hij
    omega
  let R : k[X] := C (b.coeff 2) + C (b.coeff 5) * X + C (b.coeff 8) * X ^ 2
  have hb_comp : b = X ^ 2 * R.comp (X ^ 3) := by
    ext j
    rw [coeff_X_pow_mul']
    by_cases hj2 : j < 2
    · simp only [not_le.mpr hj2, ite_false]
      by_contra hne
      have := hmod3 j (mem_support_iff.mpr hne)
      omega
    · simp only [not_lt.mp hj2, ite_true]
      have hRc : R.comp (X ^ 3) = C (b.coeff 2) + C (b.coeff 5) * X ^ 3 + C (b.coeff 8) * X ^ 6 := by
        dsimp only [R]
        simp only [add_comp, mul_comp, C_comp, X_comp, pow_comp]
        ring
      rw [hRc]
      by_cases hj_in : j = 2 ∨ j = 5 ∨ j = 8
      · rcases hj_in with rfl | rfl | rfl <;> simp [coeff_X_pow]
      · have hb0 : b.coeff j = 0 := by
          by_contra hne
          exact hj_in (hmod3 j (mem_support_iff.mpr hne))
        rw [hb0]
        simp only [Polynomial.coeff_add, coeff_C, coeff_C_mul_X_pow]
        have h1 : j - 2 ≠ 0 := by omega
        have h2 : j - 2 ≠ 3 := by omega
        have h3 : j - 2 ≠ 6 := by omega
        simp [h1, h2, h3]
  have hR_deg : R.natDegree ≤ 2 := by
    dsimp only [R]
    compute_degree!
  have hR_ne : R ≠ 0 := by
    intro hRz
    apply hb_row.nz
    rw [hb_comp, hRz, zero_comp, mul_zero]
  have hz_ne0 : z_res ≠ 0 := by
    intro hz0; rw [hz0] at hmz_4; omega
  have hrm_eq : b.rootMultiplicity z_res = R.rootMultiplicity (z_res ^ 3) := by
    have hRc_ne : R.comp (X ^ 3) ≠ 0 := by
      intro hz
      apply hb_row.nz
      rw [hb_comp, hz, mul_zero]
    have hX2_ne : (X ^ 2 : k[X]) ≠ 0 := pow_ne_zero 2 X_ne_zero
    rw [hb_comp, rootMultiplicity_mul (mul_ne_zero hX2_ne hRc_ne)]
    have hX2_rm : (X ^ 2 : k[X]).rootMultiplicity z_res = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot, hz_ne0])
    rw [hX2_rm, zero_add, pullback_order hR_ne hz_ne0 (by decide : 0 < 3)]
  have hrm_le : R.rootMultiplicity (z_res ^ 3) ≤ R.natDegree := by
    rw [← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' R)
  omega

/-- Kill C: `(2, 3), (8, 32)` with vertical descent `dy0 = 4` (`(8, 32) -> (8, 28)`) is impossible. -/
theorem vertical_kill_8_32_28 {P Q : Plane k} {u v : k} {f : k[X]}
    (s : StandardPQ P Q 2 3 8 32)
    (l : LatticePQ 2 3 (start 8 32) (embed P) (embed Q) 0 4 u v f)
    (hdiv4 : ∀ z : k, 4 ∣ f.rootMultiplicity z) : False := by
  classical
  have hf_ne : f ≠ 0 := l.face.root
  have hdeg_f : f.natDegree = 32 := l.face.degree
  have h0_f : f.rootMultiplicity 0 = 28 := l.bottom
  have hsum := sum_nonzero_roots_eq hf_ne
  rw [h0_f, hdeg_f] at hsum
  have hsum4 : ∑ x ∈ f.roots.toFinset.erase 0, f.rootMultiplicity x = 4 := by omega
  have hne_nz : (f.roots.toFinset.erase 0).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum4
    omega
  obtain ⟨z0, hz0_mem⟩ := hne_nz
  have hz0_root : f.IsRoot z0 :=
    (mem_roots hf_ne).mp (Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hz0_mem))
  have hz0_rm : f.rootMultiplicity z0 = 4 := by
    have hge : 4 ≤ f.rootMultiplicity z0 :=
      Nat.le_of_dvd ((rootMultiplicity_pos hf_ne).mpr hz0_root) (hdiv4 z0)
    have hle : f.rootMultiplicity z0 ≤ 4 := by
      rw [← hsum4]
      exact Finset.single_le_sum (f := fun x => f.rootMultiplicity x) (fun _ _ => Nat.zero_le _) hz0_mem
    omega
  let P' : Plane k := MvPolynomial.bind₁ (translateY z0) P
  let Q' : Plane k := MvPolynomial.bind₁ (translateY z0) Q
  have hboxP' : Box P' 16 64 := (show Box P 16 64 from ⟨s.left, s.leftTop⟩).translate z0
  have hboxQ' : Box Q' 24 96 := (show Box Q 24 96 from ⟨s.right, s.rightTop⟩).translate z0
  have hj_unit : IsUnit (bracket P' Q') :=
    unit_after_substitution (translateY_mutual z0).1 s.jacobian
  obtain ⟨c, hc, hj⟩ := jac_embed_unit (P := P') (Q := Q') hj_unit
  have hshP : embed P' = shiftMap 0 z0 (embed P) :=
    Shift.unique (translateY_shift z0 P) (shiftMap_spec z0 (embed P))
  have hshQ : embed Q' = shiftMap 0 z0 (embed Q) :=
    Shift.unique (translateY_shift z0 Q) (shiftMap_spec z0 (embed Q))
  have hrowP_old : RowAt 1 0 (embed P) 16 (C u * f ^ 2) :=
    reweight (r := 1) (t := 0) (e := 16) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.left
  have hrowQ_old : RowAt 1 0 (embed Q) 24 (C v * f ^ 3) :=
    reweight (r := 1) (t := 0) (e := 24) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.right
  have hordP_z0 : (C u * f ^ 2).rootMultiplicity z0 = 8 := by
    rw [rootMultiplicity_C_mul l.face.scaleP, pow_two,
      rootMultiplicity_mul (mul_ne_zero hf_ne hf_ne), hz0_rm]
  have hordQ_z0 : (C v * f ^ 3).rootMultiplicity z0 = 12 := by
    rw [rootMultiplicity_C_mul l.face.scaleQ, pow_succ, pow_two,
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hf_ne hf_ne) hf_ne),
      rootMultiplicity_mul (mul_ne_zero hf_ne hf_ne), hz0_rm]
  have hcornerP0 : AtCorner (embed P') 16 8 0 := by
    rw [hshP]
    exact AtCorner.shift (x := 16) (n := 0) (by simpa using hrowP_old) (by decide) hordP_z0
  have hcornerQ0 : AtCorner (embed Q') 24 12 0 := by
    rw [hshQ]
    exact AtCorner.shift (x := 24) (n := 0) (by simpa using hrowQ_old) (by decide) hordQ_z0
  have hcapP1 : capped 1 (-1) 8 (embed P') :=
    cap_first_general hcornerP0 (by decide) (by decide) hc hj
  have hdegP1 : (topRow 1 (-1) 8 (embed P')).natDegree = 8 := by
    have := cut_degree (x := 16) (b := 8) (r := 1) (t := 0) (ρ := 1) (σ := -1)
      (by decide) (by decide) (by simpa using hcornerP0.cap) (Or.inl (by decide)) hcornerP0.nz
    simpa using this
  have hordP1 : (topRow 1 (-1) 8 (embed P')).rootMultiplicity 0 = 8 :=
    (diagonal_monomial P' Q' (by decide) hcapP1 hc hj).trans hdegP1
  have hrowP1 : RowAt 1 (-1) (embed P') 8 (topRow 1 (-1) 8 (embed P')) :=
    ⟨hcapP1, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
  have hlowP1 := hrowP1.low_endpoint (i := 16) (by decide) hordP1 (by decide)
  have hcornerP1 : AtCorner (embed P') 16 8 1 := by
    refine ⟨hlowP1.1, ?_, ?_⟩
    · simpa using hcapP1
    · simpa using hlowP1.2
  have hcapQ1 : capped 1 (-1) 12 (embed Q') := by
    obtain ⟨n, g, hn, hg⟩ := rowAt_of_vertex (ρ := 1) (σ := -1) (d := 12) (i := 24) (j := 12)
      (by decide) (by decide) hcornerQ0.nz
    have hpar := parallel_above (by omega) hrowP1 hg hj
    have hbal := homogeneous_degree hrowP1.nz hg.nz hpar
    rw [hdegP1] at hbal
    have hg_deg : g.natDegree = n := by omega
    have htop_mem : g.natDegree ∈ g.support := natDegree_mem_support_of_ne_zero hg.nz
    have hsupp : ((n : ℤ) + g.natDegree, g.natDegree) ∈ (embed Q').coeff.support := by
      apply Finsupp.mem_support_iff.mpr
      rw [← topRow_coeff (show (1 : ℤ) ≠ 0 by decide)
        (show wt 1 (-1) ((n : ℤ) + g.natDegree, g.natDegree) = (n : ℤ) by dsimp only [wt]; omega),
        hg.row]
      exact mem_support_iff.mp htop_mem
    have hbox_le := (box_iff_embed.mp hboxQ').1 _ _ hsupp
    have hn_le : n ≤ 12 := by omega
    have hn_eq : n = 12 := by omega
    subst hn_eq
    exact hg.cap
  have hcapP2 : capped 1 (-2) 0 (embed P') := by
    rcases hcornerP1.touch (R := 1) (T := -2) (by decide) (by decide) with
      done | ⟨r0, t0, hr0, hlt1, hgt2, hcap0, hdeg0, hlow0⟩
    · have h0eq : (1 : ℤ) * 16 + -2 * ((8 : ℕ) : ℤ) = 0 := by decide
      rwa [h0eq] at done
    exfalso
    have ht0_neg : t0 < 0 := by omega
    let g0 : ℕ := Nat.gcd r0.toNat (-t0).toNat
    have hg0_pos : 0 < g0 := Nat.gcd_pos_of_pos_left _ (by omega)
    let r : ℕ := r0.toNat / g0
    let s : ℕ := (-t0).toNat / g0
    have hcop_rs : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hg0_pos
    have hr_eq : (r0 : ℤ) = (g0 : ℤ) * r := by
      have : r0.toNat = g0 * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      omega
    have ht_eq : (t0 : ℤ) = -((g0 : ℤ) * s) := by
      have : (-t0).toNat = g0 * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      omega
    have hr_lt_s : r < s := by
      have : (g0 : ℤ) * r < (g0 : ℤ) * s := by omega
      nlinarith
    have hs_lt_2r : s < 2 * r := by
      have : (g0 : ℤ) * s < 2 * ((g0 : ℤ) * r) := by omega
      nlinarith
    have hr_pos : 0 < r := by omega
    let E : ℕ := s - r
    have hE_pos : 0 < E := by omega
    have hE_lt_r : E < r := by omega
    have hcop_rE : Nat.Coprime r E := by
      have h1 : s = r + E := by omega
      rw [h1, Nat.coprime_self_add_right] at hcop_rs
      exact hcop_rs
    let d : ℕ := 8 * (r - E)
    have hwt0 : r0 * 16 + t0 * (8 : ℕ) = ((g0 * d : ℕ) : ℤ) := by
      rw [hr_eq, ht_eq]
      have hsub : ((r - E : ℕ) : ℤ) = 2 * (r : ℤ) - s := by omega
      dsimp only [d]
      rw [Nat.cast_mul, Nat.cast_mul, hsub]
      push_cast; ring
    rw [hwt0] at hcap0 hdeg0 hlow0
    have hrow_old : RowAt r0 t0 (embed P') (g0 * d) (topRow r0 t0 ((g0 * d : ℕ) : ℤ) (embed P')) :=
      ⟨hcap0, rfl, ne_zero_of_natDegree_gt (n := 0) (by omega)⟩
    have hrowP_rs : RowAt (r : ℤ) (-(s : ℤ)) (embed P') d (topRow r0 t0 ((g0 * d : ℕ) : ℤ) (embed P')) := by
      refine reweight (r := (r : ℤ)) (t := -(s : ℤ)) (e := d) hr0 (by omega) ?_ ?_ hrow_old
      · rw [hr_eq, ht_eq]; ring
      · rw [hr_eq]; push_cast; ring
    let b : k[X] := topRow r0 t0 ((g0 * d : ℕ) : ℤ) (embed P')
    have hb_row : RowAt (r : ℤ) (-(s : ℤ)) (embed P') (8 * (r - E)) b := hrowP_rs
    have hb_deg : b.natDegree = 8 := hdeg0
    have hwtQ_v : ((12 * (r - E) : ℕ) : ℤ) ≤ wt (r : ℤ) (-(s : ℤ)) (24, 12) := by
      simp only [wt]
      have : ((r - E : ℕ) : ℤ) = 2 * (r : ℤ) - s := by omega
      rw [Nat.cast_mul, this]
      push_cast; linarith
    obtain ⟨M, gQ, hM_ge, hgQ⟩ := rowAt_of_vertex (ρ := (r : ℤ)) (σ := -(s : ℤ))
      (d := 12 * (r - E)) (i := 24) (j := 12) (by omega) hwtQ_v hcornerQ0.nz
    have hpar_rs := parallel_above (by omega) hb_row hgQ hj
    have hbal_rs := homogeneous_degree hb_row.nz hgQ.nz hpar_rs
    rw [hb_deg] at hbal_rs
    have hM_eq_deg : (r - E) * gQ.natDegree = M := by
      have hmul : 8 * ((r - E) * gQ.natDegree) = 8 * M := by linear_combination hbal_rs
      exact Nat.eq_of_mul_eq_mul_left (by decide) hmul
    have hgQ_top_mem : gQ.natDegree ∈ gQ.support := natDegree_mem_support_of_ne_zero hgQ.nz
    have hgQ_top_supp : wt (r : ℤ) (-(s : ℤ)) (((2 * gQ.natDegree : ℕ) : ℤ), gQ.natDegree) = M := by
      simp only [wt]
      have hsub : 2 * (r : ℤ) - s = ((r - E : ℕ) : ℤ) := by omega
      have hMeqZ : ((r - E : ℕ) : ℤ) * (gQ.natDegree : ℤ) = M := by exact_mod_cast hM_eq_deg
      push_cast
      linear_combination (gQ.natDegree : ℤ) * hsub + hMeqZ
    have hsupp_Q : (((2 * gQ.natDegree : ℕ) : ℤ), gQ.natDegree) ∈ (embed Q').coeff.support := by
      apply Finsupp.mem_support_iff.mpr
      rw [← topRow_coeff (show (r : ℤ) ≠ 0 by omega) hgQ_top_supp, hgQ.row]
      exact mem_support_iff.mp hgQ_top_mem
    have hcapQ1_top := hcapQ1 _ hsupp_Q
    simp only [wt] at hcapQ1_top
    have hgQ_deg_le : gQ.natDegree ≤ 12 := by omega
    have hM_eq : M = 12 * (r - E) := by
      have h1 : M ≤ 12 * (r - E) := by
        rw [← hM_eq_deg, Nat.mul_comm]
        exact Nat.mul_le_mul_right (r - E) hgQ_deg_le
      omega
    have hgQ_deg : gQ.natDegree = 12 := by
      rw [hM_eq] at hM_eq_deg
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r - E) (by omega)
    have hcomm : C (2 : k) * b * gQ.derivative = C (3 : k) * b.derivative * gQ := by
      have hpar' : C ((8 * (r - E) : ℕ) : k) * b * gQ.derivative - C ((M : ℕ) : k) * b.derivative * gQ = 0 := hpar_rs
      have h4re_ne : ((4 * (r - E) : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac : C ((4 * (r - E) : ℕ) : k) *
          (C (2 : k) * b * gQ.derivative - C (3 : k) * b.derivative * gQ) = 0 := by
        have hd_cast : ((8 * (r - E) : ℕ) : k) = ((4 * (r - E) : ℕ) : k) * 2 := by
          push_cast; ring
        have hM_cast : ((M : ℕ) : k) = ((4 * (r - E) : ℕ) : k) * 3 := by
          rw [hM_eq]; push_cast; ring
        rw [hd_cast, hM_cast, map_mul, map_mul] at hpar'
        linear_combination hpar'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (C_ne_zero.mpr h4re_ne))
    obtain ⟨hroot, ca, cb, hh_deg, hca, hcb, hb_sq, _⟩ :=
      face_root_pq (by decide : 0 < 2) (by decide : 0 < 3) (by decide) (by decide : 0 < 4)
        hb_deg hgQ_deg hcomm
    have hb_even : ∀ z : k, 2 ∣ b.rootMultiplicity z := by
      intro z
      have hh_ne : hroot ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
      rw [hb_sq, rootMultiplicity_C_mul hca, pow_two,
        rootMultiplicity_mul (mul_ne_zero hh_ne hh_ne)]
      exact ⟨hroot.rootMultiplicity z, by omega⟩
    exact kill_8_32_face hr_pos (by omega) hE_pos hE_lt_r hcop_rE hb_row hb_deg hlow0 hb_even hc hj
  have hcapQ2 : capped 1 (-2) 0 (embed Q') :=
    right_zero (i := 16) (j := 8) (by decide) (by decide) hcapP2 (by decide) hcornerP1.nz
      (by decide) hj
  exact contradict_capped_one_neg_two hj_unit hcapP2 hcapQ2

end Kill832Branch28

section ExcludeVerticalCases

theorem exclude_4_16_34 {P Q : Plane k} (s : StandardPQ P Q 3 4 4 16) : False := by
  obtain ⟨dx, dy, g, u, v, f, l, step, _, hsite⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_4_16_34 step
  change 4 - dx = 4 at hx; change 16 - dy = 12 at hy
  have hdx : dx = 0 := by omega
  have hdy : dy = 4 := by omega
  subst hdx; subst hdy; subst hg
  have site := hsite rfl
  obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
    (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
  obtain ⟨hx2, hy2, hg2⟩ := step_4_16_34_second step2
  change 4 - dx2 = 1 at hx2; change 12 - dy2 = 0 at hy2
  have hdy2_le : dy2 ≤ 12 := l2.bound
  have hdx2 : dx2 = 3 := by omega
  have hdy2 : dy2 = 12 := by omega
  subst hdx2; subst hdy2; subst hg2
  obtain ⟨hdiv, hnonres, _⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
  exact vertical_kill_single_block l.face.root (by decide) l.face.degree l.bottom (by decide)
    hdiv hnonres

theorem exclude_5_25_23 {P Q : Plane k} (s : StandardPQ P Q 2 3 5 25) : False := by
  obtain ⟨dx, dy, g, u, v, f, l, step, _, hsite⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_5_25 step
  change 5 - dx = 5 at hx; change 25 - dy = 20 at hy
  have hdx : dx = 0 := by omega
  have hdy : dy = 5 := by omega
  subst hdx; subst hdy; subst hg
  have site := hsite rfl
  obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
    (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
  have hdy2_le : dy2 ≤ 20 := l2.bound
  rcases step_5_25_second step2 with ⟨hx2, hy2, hg2⟩ | ⟨hx2, hy2, hg2⟩
  · change 5 - dx2 = 1 at hx2; change 20 - dy2 = 0 at hy2
    have hdx2 : dx2 = 4 := by omega
    have hdy2 : dy2 = 20 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, _⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_single_block l.face.root (by decide) l.face.degree l.bottom (by decide)
      hdiv hnonres
  · change 5 - dx2 = 1 at hx2; change 20 - dy2 = 0 at hy2
    have hdx2 : dx2 = 4 := by omega
    have hdy2 : dy2 = 20 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, _⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_single_block l.face.root (by decide) l.face.degree l.bottom (by decide)
      hdiv hnonres

theorem exclude_7_28_23 {P Q : Plane k} (s : StandardPQ P Q 2 3 7 28) : False := by
  obtain ⟨dx, dy, g, u, v, f, l, step, _, hsite⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_7_28 step
  change 7 - dx = 7 at hx; change 28 - dy = 21 at hy
  have hdx : dx = 0 := by omega
  have hdy : dy = 7 := by omega
  subst hdx; subst hdy; subst hg
  have site := hsite rfl
  obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
    (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
  have hdy2_le : dy2 ≤ 21 := l2.bound
  rcases step_7_28_second step2 with ⟨hx2, hy2, hg2⟩ | ⟨hx2, hy2, hg2⟩
  · change 7 - dx2 = 2 at hx2; change 21 - dy2 = 1 at hy2
    have hdx2 : dx2 = 5 := by omega
    have hdy2 : dy2 = 20 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, _⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_single_block l.face.root (by decide) l.face.degree l.bottom (by decide)
      hdiv hnonres
  · change 7 - dx2 = 1 at hx2; change 21 - dy2 = 0 at hy2
    have hdx2 : dx2 = 6 := by omega
    have hdy2 : dy2 = 21 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, _⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_single_block l.face.root (by decide) l.face.degree l.bottom (by decide)
      hdiv hnonres

theorem exclude_4_20_34 {P Q : Plane k} (s : StandardPQ P Q 3 4 4 20) : False := by
  obtain ⟨dx, dy, g, u, v, f, l, step, _, hsite⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_4_20_34 step
  change 4 - dx = 4 at hx; change 20 - dy = 12 at hy
  have hdx : dx = 0 := by omega
  have hdy : dy = 8 := by omega
  subst hdx; subst hdy; subst hg
  have site := hsite rfl
  obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
    (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
  obtain ⟨hx2, hy2, hg2⟩ := step_4_20_34_second step2
  change 4 - dx2 = 1 at hx2; change 12 - dy2 = 0 at hy2
  have hdy2_le : dy2 ≤ 12 := l2.bound
  have hdx2 : dx2 = 3 := by omega
  have hdy2 : dy2 = 12 := by omega
  subst hdx2; subst hdy2; subst hg2
  obtain ⟨hdiv, hnonres, w, hw⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
  exact vertical_kill_multi_block (a := 4) (r := 3) (m := 2) l.face.root
    (by decide) (by decide) (by decide) (by decide) l.face.degree l.bottom hdiv hnonres hw

theorem exclude_4_24_34 {P Q : Plane k} (s : StandardPQ P Q 3 4 4 24) : False := by
  obtain ⟨dx, dy, g, u, v, f, l, step, _, hsite⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_4_24_34 step
  change 4 - dx = 4 at hx; change 24 - dy = 12 at hy
  have hdx : dx = 0 := by omega
  have hdy : dy = 12 := by omega
  subst hdx; subst hdy; subst hg
  have site := hsite rfl
  obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
    (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
  obtain ⟨hx2, hy2, hg2⟩ := step_4_24_34_second step2
  change 4 - dx2 = 1 at hx2; change 12 - dy2 = 0 at hy2
  have hdy2_le : dy2 ≤ 12 := l2.bound
  have hdx2 : dx2 = 3 := by omega
  have hdy2 : dy2 = 12 := by omega
  subst hdx2; subst hdy2; subst hg2
  obtain ⟨hdiv, hnonres, w, hw⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
  exact vertical_kill_multi_block (a := 4) (r := 3) (m := 3) l.face.root
    (by decide) (by decide) (by decide) (by decide) l.face.degree l.bottom hdiv hnonres hw

theorem exclude_5_30_23 {P Q : Plane k} (s : StandardPQ P Q 2 3 5 30) : False := by
  obtain ⟨dx, dy, g, u, v, f, l, step, _, hsite⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_5_30 step
  change 5 - dx = 5 at hx; change 30 - dy = 20 at hy
  have hdx : dx = 0 := by omega
  have hdy : dy = 10 := by omega
  subst hdx; subst hdy; subst hg
  have site := hsite rfl
  obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
    (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
  have hdy2_le : dy2 ≤ 20 := l2.bound
  rcases step_5_30_second step2 with ⟨hx2, hy2, hg2⟩ | ⟨hx2, hy2, hg2⟩
  · change 5 - dx2 = 1 at hx2; change 20 - dy2 = 0 at hy2
    have hdx2 : dx2 = 4 := by omega
    have hdy2 : dy2 = 20 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, w, hw⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_multi_block (a := 5) (r := 4) (m := 2) l.face.root
      (by decide) (by decide) (by decide) (by decide) l.face.degree l.bottom hdiv hnonres hw
  · change 5 - dx2 = 1 at hx2; change 20 - dy2 = 0 at hy2
    have hdx2 : dx2 = 4 := by omega
    have hdy2 : dy2 = 20 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, w, hw⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_multi_block (a := 5) (r := 4) (m := 2) l.face.root
      (by decide) (by decide) (by decide) (by decide) l.face.degree l.bottom hdiv hnonres hw

theorem exclude_5_35_23 {P Q : Plane k} (s : StandardPQ P Q 2 3 5 35) : False := by
  obtain ⟨dx, dy, g, u, v, f, l, step, _, hsite⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_5_35 step
  change 5 - dx = 5 at hx; change 35 - dy = 20 at hy
  have hdx : dx = 0 := by omega
  have hdy : dy = 15 := by omega
  subst hdx; subst hdy; subst hg
  have site := hsite rfl
  obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
    (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
  have hdy2_le : dy2 ≤ 20 := l2.bound
  rcases step_5_35_second step2 with ⟨hx2, hy2, hg2⟩ | ⟨hx2, hy2, hg2⟩
  · change 5 - dx2 = 1 at hx2; change 20 - dy2 = 0 at hy2
    have hdx2 : dx2 = 4 := by omega
    have hdy2 : dy2 = 20 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, w, hw⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_multi_block (a := 5) (r := 4) (m := 3) l.face.root
      (by decide) (by decide) (by decide) (by decide) l.face.degree l.bottom hdiv hnonres hw
  · change 5 - dx2 = 1 at hx2; change 20 - dy2 = 0 at hy2
    have hdx2 : dx2 = 4 := by omega
    have hdy2 : dy2 = 20 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, w, hw⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_multi_block (a := 5) (r := 4) (m := 3) l.face.root
      (by decide) (by decide) (by decide) (by decide) l.face.degree l.bottom hdiv hnonres hw

theorem exclude_8_32_23 {P Q : Plane k} (s : StandardPQ P Q 2 3 8 32) : False := by
  obtain ⟨dx, dy, g, u, v, f, l, step, _, hsite⟩ := s.record
  rcases step_8_32 step with ⟨hx, hy, hg⟩ | ⟨hx, hy, hg⟩
  · change 8 - dx = 8 at hx; change 32 - dy = 28 at hy
    have hdx : dx = 0 := by omega
    have hdy : dy = 4 := by omega
    subst hdx; subst hdy; subst hg
    have site := hsite rfl
    obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
      (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
    obtain ⟨hx2, hy2, hg2⟩ := step_8_32_second_28 step2
    change 8 - dx2 = 1 at hx2; change 28 - dy2 = 0 at hy2
    have hdy2_le : dy2 ≤ 28 := l2.bound
    have hdx2 : dx2 = 7 := by omega
    have hdy2 : dy2 = 28 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, _, _⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_8_32_28 s l hdiv
  · change 8 - dx = 8 at hx; change 32 - dy = 24 at hy
    have hdx : dx = 0 := by omega
    have hdy : dy = 8 := by omega
    subst hdx; subst hdy; subst hg
    have site := hsite rfl
    obtain ⟨dx2, dy2, g2, a2, b2, f2, l2, step2, hg2_r, _⟩ :=
      (site.resolve s.p_ge s.pq_lt s.coprime).2 rfl
    obtain ⟨hx2, hy2, hg2⟩ := step_8_32_second_24 step2
    change 8 - dx2 = 2 at hx2; change 24 - dy2 = 0 at hy2
    have hdy2_le : dy2 ≤ 24 := l2.bound
    have hdx2 : dx2 = 6 := by omega
    have hdy2 : dy2 = 24 := by omega
    subst hdx2; subst hdy2; subst hg2
    obtain ⟨hdiv, hnonres, _⟩ := vertical_next_divisor s l site l2 step2 hg2_r (by decide) (by decide)
    exact vertical_kill_single_block l.face.root (by decide) l.face.degree l.bottom (by decide)
      hdiv hnonres

end ExcludeVerticalCases

end BlueWindowClass
