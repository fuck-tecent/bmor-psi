import Mathlib

/-! Grace-Walsh-Szego coincidence theorem for closed disks.
Route: induction on the number of variables. Fix the first variable z 0 = zeta; the restricted
polynomial in the other variables is symmetric and multiaffine, so by induction it takes its value at a
diagonal point u. The merge identity writes P(zeta, u, ..., u) through the diagonal polynomial
Q(w) = P(w, ..., w) and its derivative, and a Laguerre-type lemma (convexity after inversion at u)
produces a point w of the disk with Q(w) = P(z). -/

namespace GWS

open MvPolynomial Metric

noncomputable section

/-! ### Region LAG -/

theorem lag_point (s : ℝ) (hs : 0 ≤ s) (a p y : ℂ) :
    s * Complex.normSq p - 2 * (a * p).re - 1 +
      (2 * s * (p.re * (y - p).re + p.im * (y - p).im) - 2 * (a * (y - p)).re) ≤
      s * Complex.normSq y - 2 * (a * y).re - 1 := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  nlinarith [mul_nonneg hs (sq_nonneg (y.re - p.re)), mul_nonneg hs (sq_nonneg (y.im - p.im))]

theorem lag_jensen (s : ℝ) (hs : 0 ≤ s) (a p : ℂ) (Y : Multiset ℂ) :
    (Multiset.card Y : ℝ) * (s * Complex.normSq p - 2 * (a * p).re - 1) +
      (2 * s * (p.re * Y.sum.re + p.im * Y.sum.im) - 2 * (a * Y.sum).re) -
      (Multiset.card Y : ℝ) * (2 * s * Complex.normSq p - 2 * (a * p).re) ≤
      (Y.map (fun y => s * Complex.normSq y - 2 * (a * y).re - 1)).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons y Y ih =>
    have hp := lag_point s hs a p y
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons, Nat.cast_add,
      Nat.cast_one, Complex.add_re, Complex.add_im, mul_add, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.normSq_apply] at *
    linarith

theorem lag_sign (a d : ℂ) (r : ℝ) (hd : d ≠ 0) :
    (r ^ 2 - Complex.normSq a) * Complex.normSq d⁻¹ - 2 * (a * d⁻¹).re - 1 =
      Complex.normSq d⁻¹ * (r ^ 2 - Complex.normSq (a + d)) := by
  have h1 : Complex.normSq d⁻¹ * Complex.normSq (a + d) = Complex.normSq (a * d⁻¹ + 1) := by
    rw [← Complex.normSq_mul]
    congr 1
    rw [mul_add, inv_mul_cancel₀ hd, mul_comm]
  rw [mul_sub, h1]
  generalize d⁻¹ = q
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im]
  ring

theorem lag_ball (c x : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    x ∈ closedBall c r ↔ Complex.normSq (x - c) ≤ r ^ 2 := by
  rw [mem_closedBall, Complex.dist_eq, Complex.normSq_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) hr]
/-- Laguerre-type lemma for a closed disk. -/
theorem laguerre (n : ℕ) (hn : 1 ≤ n) (R : Polynomial ℂ) (hR : R ≠ 0) (hdeg : R.natDegree ≤ n)
    (c : ℂ) (r : ℝ) (u ζ : ℂ) (hu : u ∈ closedBall c r) (hζ : ζ ∈ closedBall c r)
    (h : (n : ℂ) * R.eval u + (ζ - u) * (Polynomial.derivative R).eval u = 0) :
    ∃ w ∈ closedBall c r, R.eval w = 0 := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hr : 0 ≤ r := le_trans dist_nonneg (mem_closedBall.1 hu)
  have hRu : R.eval u ≠ 0 := hcon u hu
  have hsplit := (IsAlgClosed.splits R).eval_derivative_div_eval_of_ne_zero hRu
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hS : (n : ℂ) + (ζ - u) * (R.roots.map fun z => 1 / (u - z)).sum = 0 := by
    rw [← hsplit]
    have e : (n : ℂ) + (ζ - u) * ((Polynomial.derivative R).eval u / R.eval u) =
        ((n : ℂ) * R.eval u + (ζ - u) * (Polynomial.derivative R).eval u) / R.eval u := by
      field_simp
    rw [e, h, zero_div]
  have hζu : ζ ≠ u := by
    intro e
    rw [e, sub_self, zero_mul, add_zero] at hS
    exact hn0 hS
  have hd : ζ - u ≠ 0 := sub_ne_zero.2 hζu
  have hYS : (R.roots.map fun x => (x - u)⁻¹).sum = -(R.roots.map fun z => 1 / (u - z)).sum := by
    rw [← Multiset.sum_map_neg]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    rw [one_div, neg_inv, neg_sub]
  have hYp : (R.roots.map fun x => (x - u)⁻¹).sum = (n : ℂ) * (ζ - u)⁻¹ := by
    rw [hYS, eq_mul_inv_iff_mul_eq₀ hd]
    linear_combination -hS
  have hs : 0 ≤ r ^ 2 - Complex.normSq (u - c) := by
    have := (lag_ball c u r hr).1 hu
    linarith
  have hφp : 0 ≤ (r ^ 2 - Complex.normSq (u - c)) * Complex.normSq (ζ - u)⁻¹ -
      2 * ((u - c) * (ζ - u)⁻¹).re - 1 := by
    have e := lag_sign (u - c) (ζ - u) r hd
    have hb := (lag_ball c ζ r hr).1 hζ
    have e2 : u - c + (ζ - u) = ζ - c := by ring
    rw [e2] at e
    rw [e]
    exact mul_nonneg (Complex.normSq_nonneg _) (sub_nonneg.2 hb)
  have hφY : ∀ y ∈ R.roots.map (fun x => (x - u)⁻¹),
      (r ^ 2 - Complex.normSq (u - c)) * Complex.normSq y - 2 * ((u - c) * y).re - 1 < 0 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have hxroot : R.eval x = 0 := (Polynomial.mem_roots hR).1 hx
    have hxu : x - u ≠ 0 := by
      intro e
      rw [sub_eq_zero] at e
      exact hRu (e ▸ hxroot)
    have hxb : ¬ (Complex.normSq (x - c) ≤ r ^ 2) := fun hb => hcon x ((lag_ball c x r hr).2 hb) hxroot
    have e := lag_sign (u - c) (x - u) r hxu
    have e2 : u - c + (x - u) = x - c := by ring
    rw [e2] at e
    rw [e]
    have hxb' := lt_of_not_ge hxb
    exact mul_neg_of_pos_of_neg (Complex.normSq_pos.2 (inv_ne_zero hxu)) (by linarith)
  have hY0 : R.roots.map (fun x => (x - u)⁻¹) ≠ 0 := by
    intro e
    rw [e, Multiset.sum_zero] at hYp
    exact mul_ne_zero hn0 (inv_ne_zero hd) hYp.symm
  have hneg := Multiset.sum_lt_sum_of_nonempty (g := fun _ => (0 : ℝ)) hY0 hφY
  simp only [Multiset.map_const', Multiset.sum_replicate, smul_zero] at hneg
  have hcard : (Multiset.card (R.roots.map fun x => (x - u)⁻¹) : ℝ) ≤ n := by
    rw [Multiset.card_map]
    exact_mod_cast (Polynomial.card_roots' R).trans hdeg
  have hJ := lag_jensen _ hs (u - c) (ζ - u)⁻¹ (R.roots.map fun x => (x - u)⁻¹)
  rw [hYp] at hJ
  have h0 := lag_point _ hs (u - c) (ζ - u)⁻¹ 0
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  generalize (Multiset.card (R.roots.map fun x => (x - u)⁻¹) : ℝ) = m at hJ hcard
  generalize ((R.roots.map fun x => (x - u)⁻¹).map (fun y => (r ^ 2 - Complex.normSq (u - c)) *
    Complex.normSq y - 2 * ((u - c) * y).re - 1)).sum = T at hJ hneg
  generalize (ζ - u)⁻¹ = p at hJ h0 hφp
  generalize u - c = a at hJ h0 hφp hs
  generalize r ^ 2 - Complex.normSq a = s at hJ h0 hφp hs
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im] at hJ h0 hφp
  nlinarith [mul_nonneg (sub_nonneg.2 hcard) (sub_nonneg.2 h0), mul_nonneg (by linarith : (0:ℝ) ≤ n) hφp]

/-! ### Region DIAG -/

/-- The diagonal polynomial. -/
def diagPoly {N : ℕ} (P : MvPolynomial (Fin N) ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun _ : Fin N => (Polynomial.X : Polynomial ℂ)) P

theorem diagPoly_eval {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (w : ℂ) :
    (diagPoly P).eval w = MvPolynomial.eval (fun _ : Fin N => w) P := by
  unfold diagPoly
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem dg_monomial_natDegree {N : ℕ} (s : Fin N →₀ ℕ) (c : ℂ) :
    (MvPolynomial.aeval (fun _ : Fin N => (Polynomial.X : Polynomial ℂ))
      (MvPolynomial.monomial s c)).natDegree ≤ ∑ i, s i := by
  rw [MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℂ (Polynomial ℂ) c).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; simp
  rw [h1, zero_add]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  refine Polynomial.natDegree_pow_le.trans ?_
  have := (Polynomial.natDegree_X_le (R := ℂ))
  nlinarith

theorem diagPoly_natDegree {N : ℕ} (P : MvPolynomial (Fin N) ℂ)
    (hdeg : ∀ i : Fin N, MvPolynomial.degreeOf i P ≤ 1) :
    (diagPoly P).natDegree ≤ N := by
  unfold diagPoly
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun s hs => ?_)
  refine (dg_monomial_natDegree s _).trans ?_
  calc ∑ i, s i ≤ ∑ _i : Fin N, 1 :=
        Finset.sum_le_sum (fun i _ => (MvPolynomial.monomial_le_degreeOf i hs).trans (hdeg i))
    _ = N := by simp

/-! ### Region MERGE -/

theorem mg_chain {N : ℕ} (f : Fin N → Polynomial ℂ) (P : MvPolynomial (Fin N) ℂ) :
    Polynomial.derivative (MvPolynomial.aeval f P) =
      ∑ i : Fin N, MvPolynomial.aeval f (MvPolynomial.pderiv i P) * Polynomial.derivative (f i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Polynomial.derivative_mul, hp, Derivation.leibniz,
      MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, apply_ite (MvPolynomial.aeval f), map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

theorem mg_eval_aeval {N : ℕ} (f : Fin N → Polynomial ℂ) (q : MvPolynomial (Fin N) ℂ) (y : ℂ) :
    (MvPolynomial.aeval f q).eval y = MvPolynomial.eval (fun i => (f i).eval y) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem mg_diag_deriv {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (u : ℂ) :
    (Polynomial.derivative (diagPoly P)).eval u =
      ∑ i : Fin N, MvPolynomial.eval (fun _ : Fin N => u) (MvPolynomial.pderiv i P) := by
  unfold diagPoly
  rw [mg_chain, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.derivative_X, mul_one, mg_eval_aeval]
  simp

theorem mg_diag_eval {N : ℕ} (P : MvPolynomial (Fin N) ℂ) (u : ℂ) :
    (diagPoly P).eval u = MvPolynomial.eval (fun _ : Fin N => u) P := by
  unfold diagPoly
  rw [mg_eval_aeval]
  simp

theorem mg_sym (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hsym : ∀ σ : Equiv.Perm (Fin (n + 1)), MvPolynomial.rename σ P = P) (u : ℂ)
    (i : Fin (n + 1)) :
    MvPolynomial.eval (fun _ => u) (MvPolynomial.pderiv i P) =
      MvPolynomial.eval (fun _ => u) (MvPolynomial.pderiv 0 P) := by
  have h := MvPolynomial.pderiv_rename (R := ℂ) (Equiv.swap (0 : Fin (n + 1)) i).injective 0 P
  rw [hsym, Equiv.swap_apply_left] at h
  rw [h, MvPolynomial.eval_rename]
  rfl

theorem mg_cons_const (n : ℕ) (u : ℂ) :
    (Fin.cons u (fun _ : Fin n => u) : Fin (n + 1) → ℂ) = fun _ => u := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem mg_taylor (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hdeg : MvPolynomial.degreeOf 0 P ≤ 1) (u ζ : ℂ) :
    MvPolynomial.eval (Fin.cons ζ (fun _ : Fin n => u)) P =
      MvPolynomial.eval (fun _ => u) P +
        (ζ - u) * MvPolynomial.eval (fun _ => u) (MvPolynomial.pderiv 0 P) := by
  let f : Fin (n + 1) → Polynomial ℂ := Fin.cons Polynomial.X (fun _ : Fin n => Polynomial.C u)
  have hfe : ∀ y : ℂ, (fun i => (f i).eval y) = (Fin.cons y (fun _ : Fin n => u) : Fin (n + 1) → ℂ) := by
    intro y
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [f]
  have hg : ∀ y : ℂ, (MvPolynomial.aeval f P).eval y =
      MvPolynomial.eval (Fin.cons y (fun _ : Fin n => u)) P := by
    intro y
    rw [mg_eval_aeval, hfe]
  have hgeq : MvPolynomial.aeval f P = Polynomial.map (MvPolynomial.eval (fun _ : Fin n => u))
      (MvPolynomial.finSuccEquiv ℂ n P) := by
    apply Polynomial.funext
    intro y
    rw [hg, MvPolynomial.eval_eq_eval_mv_eval']
  have hnd : (MvPolynomial.aeval f P).natDegree ≤ 1 := by
    rw [hgeq]
    exact Polynomial.natDegree_map_le.trans ((MvPolynomial.natDegree_finSuccEquiv P).le.trans hdeg)
  have hder : (Polynomial.derivative (MvPolynomial.aeval f P)).eval u =
      MvPolynomial.eval (fun _ => u) (MvPolynomial.pderiv 0 P) := by
    rw [mg_chain, Polynomial.eval_finsetSum, Fin.sum_univ_succ]
    simp [f]
    have hc : (fun i => Polynomial.eval u ((Fin.cons Polynomial.X (fun _ : Fin n => Polynomial.C u) :
        Fin (n + 1) → Polynomial ℂ) i)) = fun _ => u := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [mg_eval_aeval, hc]
  have hlin : ∀ g : Polynomial ℂ, g.natDegree ≤ 1 →
      g.eval ζ = g.eval u + (ζ - u) * (Polynomial.derivative g).eval u := by
    intro g hg1
    obtain ⟨a, b, rfl⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hg1
    simp
    ring
  rw [← hg, hlin _ hnd, hder, hg, mg_cons_const]

/-- Merge identity: P(zeta, u, ..., u) through the diagonal polynomial and its derivative. -/
theorem merge (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hsym : ∀ σ : Equiv.Perm (Fin (n + 1)), MvPolynomial.rename σ P = P)
    (hdeg : ∀ i : Fin (n + 1), MvPolynomial.degreeOf i P ≤ 1) (u ζ : ℂ) :
    ((n + 1 : ℕ) : ℂ) * MvPolynomial.eval (Fin.cons ζ (fun _ : Fin n => u)) P =
      ((n + 1 : ℕ) : ℂ) * (diagPoly P).eval u + (ζ - u) * (Polynomial.derivative (diagPoly P)).eval u := by
  rw [mg_taylor n P (hdeg 0) u ζ, mg_diag_eval, mg_diag_deriv,
    Finset.sum_congr rfl (fun i _ => mg_sym n P hsym u i)]
  simp
  ring

/-! ### Region RESTR -/

/-- Fixing the first variable. -/
def restr (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) (ζ : ℂ) : MvPolynomial (Fin n) ℂ :=
  Polynomial.eval (MvPolynomial.C ζ) (MvPolynomial.finSuccEquiv ℂ n P)

theorem restr_eval (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ) (ζ : ℂ) (v : Fin n → ℂ) :
    MvPolynomial.eval v (restr n P ζ) = MvPolynomial.eval (Fin.cons ζ v) P := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map, restr, ← MvPolynomial.eval_C (f := v) ζ,
    Polynomial.eval₂_hom, MvPolynomial.eval_C]

theorem restr_symm (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hsym : ∀ σ : Equiv.Perm (Fin (n + 1)), MvPolynomial.rename σ P = P) (ζ : ℂ) :
    ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ (restr n P ζ) = restr n P ζ := by
  intro σ
  apply MvPolynomial.funext
  intro v
  rw [MvPolynomial.eval_rename, restr_eval, restr_eval]
  have h := hsym (Equiv.Perm.decomposeFin.symm (0, σ))
  conv_rhs => rw [← h]
  rw [MvPolynomial.eval_rename]
  congr 2
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp
  · simp

theorem restr_deg (n : ℕ) (P : MvPolynomial (Fin (n + 1)) ℂ)
    (hdeg : ∀ i : Fin (n + 1), MvPolynomial.degreeOf i P ≤ 1) (ζ : ℂ) :
    ∀ i : Fin n, MvPolynomial.degreeOf i (restr n P ζ) ≤ 1 := by
  intro i
  unfold restr
  rw [Polynomial.eval_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans ?_
  refine Finset.sup_le fun j _ => ?_
  rw [← MvPolynomial.C_pow]
  exact (MvPolynomial.degreeOf_mul_C_le _ _ _).trans
    ((MvPolynomial.degreeOf_coeff_finSuccEquiv P i j).trans (hdeg _))

/-! ### Region MAIN -/

theorem gws_main : ∀ (n : ℕ), 1 ≤ n → ∀ (P : MvPolynomial (Fin n) ℂ),
    (∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ P = P) →
    (∀ i : Fin n, MvPolynomial.degreeOf i P ≤ 1) → ∀ (c : ℂ) (r : ℝ), 0 ≤ r →
    ∀ (z : Fin n → ℂ), (∀ i : Fin n, z i ∈ Metric.closedBall c r) →
    ∃ w : ℂ, w ∈ Metric.closedBall c r ∧
      MvPolynomial.eval z P = MvPolynomial.eval (fun _ : Fin n => w) P := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro P _ _ c r _ z hz
    refine ⟨z 0, hz 0, ?_⟩
    exact congrArg (fun v : Fin 1 → ℂ => MvPolynomial.eval v P)
      (funext fun i => congrArg z (Subsingleton.elim i 0))
  | succ n hn ih =>
    intro P hsym hdeg c r hr z hz
    obtain ⟨u, hu, hu_eq⟩ := ih (restr n P (z 0)) (restr_symm n P hsym (z 0))
      (restr_deg n P hdeg (z 0)) c r hr (Fin.tail z) (fun i => hz i.succ)
    have hval : MvPolynomial.eval z P =
        MvPolynomial.eval (Fin.cons (z 0) (fun _ : Fin n => u)) P := by
      calc MvPolynomial.eval z P
          = MvPolynomial.eval (Fin.cons (z 0) (Fin.tail z)) P := by
            rw [Fin.cons_self_tail]
        _ = MvPolynomial.eval (Fin.tail z) (restr n P (z 0)) := (restr_eval n P (z 0) _).symm
        _ = MvPolynomial.eval (fun _ : Fin n => u) (restr n P (z 0)) := hu_eq
        _ = MvPolynomial.eval (Fin.cons (z 0) (fun _ : Fin n => u)) P := restr_eval n P (z 0) _
    by_cases hR : diagPoly P - Polynomial.C (MvPolynomial.eval z P) = 0
    · refine ⟨c, Metric.mem_closedBall_self hr, ?_⟩
      rw [← diagPoly_eval, sub_eq_zero.mp hR, Polynomial.eval_C]
    · have hD := diagPoly_natDegree P hdeg
      have hdegR : (diagPoly P - Polynomial.C (MvPolynomial.eval z P)).natDegree ≤ n + 1 := by
        rw [Polynomial.natDegree_sub_C]
        exact hD
      have hm := merge n P hsym hdeg u (z 0)
      have hlag : ((n + 1 : ℕ) : ℂ) * (diagPoly P - Polynomial.C (MvPolynomial.eval z P)).eval u +
          (z 0 - u) * (Polynomial.derivative
            (diagPoly P - Polynomial.C (MvPolynomial.eval z P))).eval u = 0 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.derivative_sub,
          Polynomial.derivative_C, sub_zero]
        linear_combination -hm - ((n + 1 : ℕ) : ℂ) * hval
      obtain ⟨w, hw, hwR⟩ := laguerre (n + 1) (by omega) _ hR hdegR c r u (z 0) hu (hz 0) hlag
      refine ⟨w, hw, ?_⟩
      rw [← diagPoly_eval]
      rw [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] at hwR
      exact hwR.symm

end

end GWS


theorem enum_ms (Z : Multiset ℂ) : ∃ z : Fin (Multiset.card Z) → ℂ, Multiset.map z Finset.univ.val = Z := by
  have hL : Z.toList.length = Multiset.card Z := Multiset.length_toList Z
  refine ⟨fun i => Z.toList.get (Fin.cast hL.symm i), ?_⟩
  rw [Fin.univ_val_map]
  have : List.ofFn (fun i : Fin (Multiset.card Z) => Z.toList.get (Fin.cast hL.symm i)) = Z.toList := by
    rw [List.ofFn_congr hL.symm]
    exact List.ofFn_get _
  rw [this, Multiset.coe_toList]

theorem esymm_const (n j : ℕ) (w : ℂ) :
    MvPolynomial.eval (fun _ : Fin n => w) (MvPolynomial.esymm (Fin n) ℂ j) = (n.choose j : ℂ) * w ^ j := by
  rw [MvPolynomial.esymm, map_sum]
  simp only [map_prod, MvPolynomial.eval_X, Finset.prod_const]
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_powersetCard.1 ht).2])]
  simp [Finset.card_powersetCard]

theorem esymm_degreeOf (n j : ℕ) (i : Fin n) :
    MvPolynomial.degreeOf i (MvPolynomial.esymm (Fin n) ℂ j) ≤ 1 := by
  classical
  rw [MvPolynomial.esymm]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ => ?_)
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  simp only [MvPolynomial.degreeOf_X]
  rw [Finset.sum_ite_eq]
  split_ifs <;> simp

namespace SCH
open Polynomial Metric

/-- coefficients of the binomial-form polynomial -/
theorem bf_coeff (n : ℕ) (a : Fin (n + 1) → ℂ) (j : ℕ) :
    (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1)).coeff j =
      if h : j < n + 1 then (Nat.choose n j : ℂ) * a ⟨j, h⟩ else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro e; apply hb; ext; exact e.symm
    · simp
  · apply Finset.sum_eq_zero
    intro k _
    rw [if_neg]
    intro e; apply h; rw [e]; exact k.2

theorem bf_eval (n : ℕ) (a : Fin (n + 1) → ℂ) (w : ℂ) :
    (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1)).eval w =
      ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℂ) * a k * w ^ k.1 := by
  rw [eval_finsetSum]
  simp

theorem bf_natDegree (n : ℕ) (a : Fin (n + 1) → ℂ) (ha : a ⟨n, Nat.lt_succ_self n⟩ ≠ 0) :
    (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1)).natDegree = n ∧
    (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1)).leadingCoeff =
      a ⟨n, Nat.lt_succ_self n⟩ := by
  set f := (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1))
  have hcn : f.coeff n = a ⟨n, Nat.lt_succ_self n⟩ := by
    rw [bf_coeff, dif_pos (Nat.lt_succ_self n)]; simp
  have hdeg : f.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [hcn]; exact ha)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [bf_coeff, dif_neg]
    have : n < j := by exact_mod_cast hj
    omega
  refine ⟨hdeg, ?_⟩
  rw [leadingCoeff, hdeg, hcn]

theorem grace_disk (n : ℕ) (a b : Fin (n + 1) → ℂ) (hn : 1 ≤ n)
    (ha : a ⟨n, Nat.lt_succ_self n⟩ ≠ 0)
    (hapol : Finset.sum Finset.univ (fun k : Fin (n + 1) => ((-1 : ℂ) ^ k.1) * (Nat.choose n k.1 : ℂ) * a k *
      b ⟨n - k.1, Nat.lt_succ_of_le (Nat.sub_le n k.1)⟩) = 0)
    (c : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hroots : ∀ z : ℂ, (Finset.sum Finset.univ (fun k : Fin (n + 1) =>
      C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1)).eval z = 0 → z ∈ closedBall c r) :
    ∃ w ∈ closedBall c r, (Finset.sum Finset.univ (fun k : Fin (n + 1) =>
      C ((Nat.choose n k.1 : ℂ) * b k) * X ^ k.1)).eval w = 0 := by
  obtain ⟨hfdeg, hflc⟩ := bf_natDegree n a ha
  have hfc := bf_coeff n a
  set f := (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1)) with hf
  have hf0 : f ≠ 0 := by intro e; rw [e] at hfdeg; simp at hfdeg; omega
  have hcard : Multiset.card f.roots = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hfdeg]
  obtain ⟨z0, hz0⟩ := enum_ms f.roots
  let z : Fin n → ℂ := fun i => z0 (Fin.cast hcard.symm i)
  have hz : Multiset.map z Finset.univ.val = f.roots := by
    rw [← hz0]
    have := (Fin.castOrderIso hcard.symm).toEquiv
    rw [← Multiset.map_univ_val_equiv (Fin.castOrderIso hcard).toEquiv]
    rw [Multiset.map_map]
    congr 1
  -- the polarization
  let G : MvPolynomial (Fin n) ℂ := ∑ j : Fin (n + 1), MvPolynomial.C (b j) * MvPolynomial.esymm (Fin n) ℂ j.1
  have hsym : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ G = G := by
    intro σ
    simp only [G, map_sum, map_mul, MvPolynomial.rename_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.esymm_isSymmetric (Fin n) ℂ j.1 σ]
  have hdeg : ∀ i : Fin n, MvPolynomial.degreeOf i G ≤ 1 := by
    intro i
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun j _ => ?_)
    exact (MvPolynomial.degreeOf_C_mul_le _ _ _).trans (esymm_degreeOf n j.1 i)
  have hdiag : ∀ w : ℂ, MvPolynomial.eval (fun _ : Fin n => w) G =
      (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * b k) * X ^ k.1)).eval w := by
    intro w
    rw [bf_eval]
    simp only [G, map_sum, map_mul, MvPolynomial.eval_C, esymm_const]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hGz : MvPolynomial.eval z G = 0 := by
    have hes : ∀ j : ℕ, MvPolynomial.eval z (MvPolynomial.esymm (Fin n) ℂ j) = f.roots.esymm j := by
      intro j
      rw [← hz, ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) ℂ j z]
      rfl
    simp only [G, map_sum, map_mul, MvPolynomial.eval_C, hes]
    -- Vieta
    have hv : ∀ j : ℕ, j ≤ n → f.roots.esymm j =
        (-1) ^ j * f.coeff (n - j) / a ⟨n, Nat.lt_succ_self n⟩ := by
      intro j hj
      rw [coeff_eq_esymm_roots_of_card (by rw [hcard, hfdeg]) (by rw [hfdeg]; omega), hflc, hfdeg]
      have e1 : n - (n - j) = j := by omega
      rw [e1]
      field_simp
      have : ((-1 : ℂ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      rw [this, mul_one]
    rw [Finset.sum_congr rfl (fun j _ => by rw [hv j.1 (Nat.lt_succ_iff.1 j.2)])]
    have key : ∀ j : Fin (n + 1), b j * ((-1) ^ j.1 * f.coeff (n - j.1) / a ⟨n, Nat.lt_succ_self n⟩) =
        (-1) ^ n / a ⟨n, Nat.lt_succ_self n⟩ * ((-1 : ℂ) ^ (Fin.rev j).1 * (Nat.choose n (Fin.rev j).1 : ℂ) *
          a (Fin.rev j) * b ⟨n - (Fin.rev j).1, Nat.lt_succ_of_le (Nat.sub_le n _)⟩) := by
      intro j
      have hj : j.1 ≤ n := Nat.lt_succ_iff.1 j.2
      have hr : (Fin.rev j).1 = n - j.1 := by rw [Fin.val_rev]; omega
      have hb : (⟨n - (Fin.rev j).1, Nat.lt_succ_of_le (Nat.sub_le n _)⟩ : Fin (n + 1)) = j :=
        Fin.ext (by simp only [hr]; omega)
      rw [hb, hfc, dif_pos (by omega)]
      have ha' : (⟨n - j.1, by omega⟩ : Fin (n + 1)) = Fin.rev j := Fin.ext (by rw [hr])
      rw [ha', hr]
      have hpow : (-1 : ℂ) ^ j.1 = (-1) ^ n * (-1) ^ (n - j.1) := by
        have e : (-1 : ℂ) ^ n = (-1) ^ (n - j.1) * (-1) ^ j.1 := by
          rw [← pow_add, Nat.sub_add_cancel hj]
        rw [e, mul_comm ((-1 : ℂ) ^ (n - j.1)), mul_assoc, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [hpow]
      ring
    rw [Finset.sum_congr rfl (fun j _ => key j), ← Finset.mul_sum]
    have hrev := Equiv.sum_comp Fin.revPerm (fun k : Fin (n + 1) => (-1 : ℂ) ^ k.1 * (Nat.choose n k.1 : ℂ) *
          a k * b ⟨n - k.1, Nat.lt_succ_of_le (Nat.sub_le n _)⟩)
    simp only [Fin.revPerm_apply] at hrev
    rw [hrev, hapol, mul_zero]
  obtain ⟨w, hw, hweq⟩ := GWS.gws_main n hn G hsym hdeg c r hr z (fun i => hroots _ ((mem_roots hf0).1 (by
      rw [← hz]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))))
  exact ⟨w, hw, by rw [← hdiag, ← hweq, hGz]⟩


theorem ball_scale (α z : ℂ) (hα : α ≠ 0) (s R : ℝ) (hR : 0 ≤ R) (h : ‖α * z - (s + R : ℝ)‖ ≤ R) :
    z ∈ closedBall (((s + R : ℝ) : ℂ) / α) (R / ‖α‖) := by
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (norm_pos_iff.2 hα), mul_comm, ← norm_mul, mul_sub,
    mul_div_cancel₀ _ hα]
  exact h

theorem ball_unscale (α w : ℂ) (hα : α ≠ 0) (s R : ℝ)
    (h : w ∈ closedBall (((s + R : ℝ) : ℂ) / α) (R / ‖α‖)) : s ≤ (α * w).re := by
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ (norm_pos_iff.2 hα), mul_comm, ← norm_mul, mul_sub,
    mul_div_cancel₀ _ hα] at h
  have := Complex.abs_re_le_norm (α * w - ((s + R : ℝ) : ℂ))
  rw [Complex.sub_re, Complex.ofReal_re] at this
  have := (abs_le.1 (this.trans h)).1
  linarith

theorem grace_half (n : ℕ) (a b : Fin (n + 1) → ℂ) (hn : 1 ≤ n)
    (ha : a ⟨n, Nat.lt_succ_self n⟩ ≠ 0) (hb : b ⟨n, Nat.lt_succ_self n⟩ ≠ 0)
    (hapol : Finset.sum Finset.univ (fun k : Fin (n + 1) => ((-1 : ℂ) ^ k.1) * (Nat.choose n k.1 : ℂ) * a k *
      b ⟨n - k.1, Nat.lt_succ_of_le (Nat.sub_le n k.1)⟩) = 0)
    (α : ℂ) (t : ℝ) (hα : α ≠ 0)
    (hroots : ∀ z : ℂ, (Finset.sum Finset.univ (fun k : Fin (n + 1) =>
      C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1)).eval z = 0 → t ≤ (α * z).re) :
    ∃ w : ℂ, t ≤ (α * w).re ∧ (Finset.sum Finset.univ (fun k : Fin (n + 1) =>
      C ((Nat.choose n k.1 : ℂ) * b k) * X ^ k.1)).eval w = 0 := by
  obtain ⟨hgdeg, _⟩ := bf_natDegree n b hb
  set g := (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * b k) * X ^ k.1)) with hg
  set f := (Finset.sum Finset.univ (fun k : Fin (n + 1) => C ((Nat.choose n k.1 : ℂ) * a k) * X ^ k.1)) with hf
  have hg0 : g ≠ 0 := by intro e; rw [e] at hgdeg; simp at hgdeg; omega
  have hf0 : f ≠ 0 := by
    obtain ⟨hfdeg, _⟩ := bf_natDegree n a ha
    intro e; rw [← hf, e] at hfdeg; simp at hfdeg; omega
  by_contra H
  push_neg at H
  have Hlt : ∀ w, g.eval w = 0 → (α * w).re < t := fun w hw => by
    by_contra h; exact H w (le_of_not_gt h) hw
  obtain ⟨ε, hε, hεw⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ w, g.eval w = 0 → (α * w).re < t - ε := by
    by_cases hS : g.roots.toFinset.Nonempty
    · obtain ⟨m, hm, hmax⟩ := g.roots.toFinset.exists_max_image (fun w => (α * w).re) hS
      have hmroot : g.eval m = 0 := (mem_roots hg0).1 (Multiset.mem_toFinset.1 hm)
      have hmt := Hlt m hmroot
      refine ⟨(t - (α * m).re) / 2, by linarith, fun w hw => ?_⟩
      have := hmax w (Multiset.mem_toFinset.2 ((mem_roots hg0).2 hw))
      linarith
    · refine ⟨1, one_pos, fun w hw => ?_⟩
      exact absurd ⟨w, Multiset.mem_toFinset.2 ((mem_roots hg0).2 hw)⟩ hS
  set K : ℝ := (f.roots.map (fun z => ‖α * z - ((t - ε : ℝ) : ℂ)‖ ^ 2)).sum with hK
  have hK0 : 0 ≤ K := Multiset.sum_nonneg (fun x hx => by
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx; positivity)
  set R : ℝ := K / (2 * ε) + 1 with hR
  have hR0 : 0 ≤ R := by positivity
  have hdisk := grace_disk n a b hn ha hapol (((t - ε + R : ℝ) : ℂ) / α) (R / ‖α‖) (by positivity) (by
    intro z hz
    apply ball_scale α z hα (t - ε) R hR0
    have hzK : ‖α * z - ((t - ε : ℝ) : ℂ)‖ ^ 2 ≤ K :=
      Multiset.single_le_sum (fun x hx => by
        obtain ⟨y, _, rfl⟩ := Multiset.mem_map.1 hx; positivity) _
        (Multiset.mem_map_of_mem (fun z => ‖α * z - ((t - ε : ℝ) : ℂ)‖ ^ 2) ((mem_roots hf0).2 hz))
    have hzt := hroots z hz
    set u := α * z - ((t - ε : ℝ) : ℂ) with hu
    have hure : ε ≤ u.re := by
      rw [hu, Complex.sub_re, Complex.ofReal_re]; linarith
    have e : α * z - ((t - ε + R : ℝ) : ℂ) = u - (R : ℂ) := by
      rw [hu]; push_cast; ring
    rw [e]
    have hsq : ‖u - (R : ℂ)‖ ^ 2 ≤ R ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq] at hzK ⊢
      rw [Complex.normSq_apply] at hzK ⊢
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      have h2 : K ≤ 2 * ε * R := by
        rw [hR, mul_add, mul_div_cancel₀ _ (by positivity : (2 * ε) ≠ 0)]; linarith
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) hR0).1 hsq)
  obtain ⟨w, hw, hgw⟩ := hdisk
  have := ball_unscale α w hα (t - ε) R hw
  have := hεw w hgw
  linarith

end SCH

namespace SCH
open Polynomial Metric
theorem lag_point (s : ℝ) (hs : 0 ≤ s) (a p y : ℂ) :
    s * Complex.normSq p - 2 * (a * p).re - 1 +
      (2 * s * (p.re * (y - p).re + p.im * (y - p).im) - 2 * (a * (y - p)).re) ≤
      s * Complex.normSq y - 2 * (a * y).re - 1 := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  nlinarith [mul_nonneg hs (sq_nonneg (y.re - p.re)), mul_nonneg hs (sq_nonneg (y.im - p.im))]

theorem lag_jensen (s : ℝ) (hs : 0 ≤ s) (a p : ℂ) (Y : Multiset ℂ) :
    (Multiset.card Y : ℝ) * (s * Complex.normSq p - 2 * (a * p).re - 1) +
      (2 * s * (p.re * Y.sum.re + p.im * Y.sum.im) - 2 * (a * Y.sum).re) -
      (Multiset.card Y : ℝ) * (2 * s * Complex.normSq p - 2 * (a * p).re) ≤
      (Y.map (fun y => s * Complex.normSq y - 2 * (a * y).re - 1)).sum := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons y Y ih =>
    have hp := lag_point s hs a p y
    simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.map_cons, Nat.cast_add,
      Nat.cast_one, Complex.add_re, Complex.add_im, mul_add, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.normSq_apply] at *
    linarith

theorem lag_sign (a d : ℂ) (r : ℝ) (hd : d ≠ 0) :
    (r ^ 2 - Complex.normSq a) * Complex.normSq d⁻¹ - 2 * (a * d⁻¹).re - 1 =
      Complex.normSq d⁻¹ * (r ^ 2 - Complex.normSq (a + d)) := by
  have h1 : Complex.normSq d⁻¹ * Complex.normSq (a + d) = Complex.normSq (a * d⁻¹ + 1) := by
    rw [← Complex.normSq_mul]
    congr 1
    rw [mul_add, inv_mul_cancel₀ hd, mul_comm]
  rw [mul_sub, h1]
  generalize d⁻¹ = q
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.one_re, Complex.one_im]
  ring

theorem lag_ball (c x : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    x ∈ closedBall c r ↔ Complex.normSq (x - c) ≤ r ^ 2 := by
  rw [mem_closedBall, Complex.dist_eq, Complex.normSq_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) hr]

theorem laguerre_ext : ∀ (P : Polynomial ℂ) (c ζ : ℂ) (r : ℝ), 1 ≤ P.natDegree → 0 ≤ r → (∀ z : ℂ, P.eval z = 0 → z ∈ Metric.closedBall c r) → ζ ∉ Metric.closedBall c r → let Dζ : Polynomial ℂ := Polynomial.C (P.natDegree : ℂ) * P + (Polynomial.C ζ - Polynomial.X) * Polynomial.derivative P; ∀ w : ℂ, Dζ.eval w = 0 → w ∈ Metric.closedBall c r := by
  intro P c ζ r hP hr hroots hζ Dζ w hw
  by_contra hwC
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  set n := P.natDegree with hn_def
  have hPw : P.eval w ≠ 0 := fun e => hwC (hroots w e)
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hw' : (n : ℂ) * P.eval w + (ζ - w) * (derivative P).eval w = 0 := by
    simpa [Dζ] using hw
  have hsplit := (IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hPw
  have hS : (n : ℂ) + (ζ - w) * (P.roots.map fun z => 1 / (w - z)).sum = 0 := by
    rw [← hsplit]
    have e : (n : ℂ) + (ζ - w) * ((derivative P).eval w / P.eval w) =
        ((n : ℂ) * P.eval w + (ζ - w) * (derivative P).eval w) / P.eval w := by
      field_simp
    rw [e, hw', zero_div]
  have hζw : ζ ≠ w := by
    intro e
    rw [e, sub_self, zero_mul, add_zero] at hS
    exact hn0 hS
  have hd : ζ - w ≠ 0 := sub_ne_zero.2 hζw
  have hYS : (P.roots.map fun x => (x - w)⁻¹).sum = -(P.roots.map fun z => 1 / (w - z)).sum := by
    rw [← Multiset.sum_map_neg]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    rw [one_div, neg_inv, neg_sub]
  have hYp : (P.roots.map fun x => (x - w)⁻¹).sum = (n : ℂ) * (ζ - w)⁻¹ := by
    rw [hYS, eq_mul_inv_iff_mul_eq₀ hd]
    linear_combination -hS
  -- s' = |w - c|^2 - r^2 > 0
  have hwb : ¬ Complex.normSq (w - c) ≤ r ^ 2 := fun h => hwC ((lag_ball c w r hr).2 h)
  have hs : 0 ≤ Complex.normSq (w - c) - r ^ 2 := by linarith [lt_of_not_ge hwb]
  -- psi(y) := s'|y|^2 + 2 Re((w-c) y) + 1 ; psi(q_j) ≤ 0, psi(p) > 0
  have hψY : ∀ y ∈ P.roots.map (fun x => (x - w)⁻¹),
      (Complex.normSq (w - c) - r ^ 2) * Complex.normSq y - 2 * ((-(w - c)) * y).re - 1 ≤ -2 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have hxroot : P.eval x = 0 := (mem_roots hP0).1 hx
    have hxw : x - w ≠ 0 := by
      intro e; rw [sub_eq_zero] at e; exact hPw (e ▸ hxroot)
    have hxb : Complex.normSq (x - c) ≤ r ^ 2 := (lag_ball c x r hr).1 (hroots x hxroot)
    have e := lag_sign (w - c) (x - w) r hxw
    have e2 : w - c + (x - w) = x - c := by ring
    rw [e2] at e
    have hnn : 0 ≤ Complex.normSq (x - w)⁻¹ * (r ^ 2 - Complex.normSq (x - c)) :=
      mul_nonneg (Complex.normSq_nonneg _) (by linarith)
    have : (-(w - c) * (x - w)⁻¹).re = -((w - c) * (x - w)⁻¹).re := by rw [neg_mul, Complex.neg_re]
    rw [this]
    nlinarith
  have hψp : -2 < (Complex.normSq (w - c) - r ^ 2) * Complex.normSq (ζ - w)⁻¹ -
      2 * ((-(w - c)) * (ζ - w)⁻¹).re - 1 := by
    have e := lag_sign (w - c) (ζ - w) r hd
    have e2 : w - c + (ζ - w) = ζ - c := by ring
    rw [e2] at e
    have hζb : ¬ Complex.normSq (ζ - c) ≤ r ^ 2 := fun h => hζ ((lag_ball c ζ r hr).2 h)
    have hneg : Complex.normSq (ζ - w)⁻¹ * (r ^ 2 - Complex.normSq (ζ - c)) < 0 :=
      mul_neg_of_pos_of_neg (Complex.normSq_pos.2 (inv_ne_zero hd)) (by linarith [lt_of_not_ge hζb])
    have : (-(w - c) * (ζ - w)⁻¹).re = -((w - c) * (ζ - w)⁻¹).re := by rw [neg_mul, Complex.neg_re]
    rw [this]
    nlinarith
  have hcard : (Multiset.card (P.roots.map fun x => (x - w)⁻¹) : ℝ) = n := by
    rw [Multiset.card_map]
    exact_mod_cast IsAlgClosed.card_roots_eq_natDegree
  have hsum := Multiset.sum_le_card_nsmul
    ((P.roots.map fun x => (x - w)⁻¹).map (fun y => (Complex.normSq (w - c) - r ^ 2) *
      Complex.normSq y - 2 * ((-(w - c)) * y).re - 1)) (-2) (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
        exact hψY y hy)
  rw [Multiset.card_map, nsmul_eq_mul, hcard] at hsum
  have hJ := lag_jensen _ hs (-(w - c)) (ζ - w)⁻¹ (P.roots.map fun x => (x - w)⁻¹)
  rw [hYp, hcard] at hJ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hP
  generalize ((P.roots.map fun x => (x - w)⁻¹).map (fun y => (Complex.normSq (w - c) - r ^ 2) *
    Complex.normSq y - 2 * ((-(w - c)) * y).re - 1)).sum = T at hJ hsum
  generalize (ζ - w)⁻¹ = p at hJ hψp
  generalize -(w - c) = a at hJ hψp
  generalize Complex.normSq (w - c) - r ^ 2 = s at hJ hψp hs
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im] at hJ hψp
  nlinarith

theorem gl_sub (P : ℂ[X]) (hP : 1 ≤ P.natDegree) (S : Set ℂ) (hS : Convex ℝ S)
    (hroots : ∀ z : ℂ, P.eval z = 0 → z ∈ S) (w : ℂ) (hw : (derivative P).eval w = 0) : w ∈ S := by
  have hdeg : 0 < P.degree := natDegree_pos_iff_degree_pos.1 hP
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hd0 : derivative P ≠ 0 := by
    intro e
    have := natDegree_eq_zero_of_derivative_eq_zero e
    omega
  have hw' : w ∈ (derivative P).rootSet ℂ := by
    rw [mem_rootSet]; exact ⟨hd0, by simpa using hw⟩
  have := rootSet_derivative_subset_convexHull_rootSet hdeg hw'
  refine convexHull_min ?_ hS this
  intro z hz
  rw [mem_rootSet] at hz
  exact hroots z (by simpa using hz.2)

theorem gauss_lucas : ∀ (P : Polynomial ℂ), 1 ≤ P.natDegree → (∀ (c : ℂ) (r : ℝ), 0 ≤ r → (∀ z : ℂ, P.eval z = 0 → z ∈ Metric.closedBall c r) → ∀ w : ℂ, (Polynomial.derivative P).eval w = 0 → w ∈ Metric.closedBall c r) ∧ (∀ (α : ℂ) (t : ℝ), α ≠ 0 → (∀ z : ℂ, P.eval z = 0 → t ≤ (α * z).re) → ∀ w : ℂ, (Polynomial.derivative P).eval w = 0 → t ≤ (α * w).re) := by
  intro P hP
  refine ⟨fun c r _ h w hw => gl_sub P hP _ (convex_closedBall c r) h w hw, ?_⟩
  intro α t _ h w hw
  have hlin : IsLinearMap ℝ (fun z : ℂ => (α * z).re) :=
    ⟨fun x y => by simp [mul_add], fun a x => by simp [Complex.mul_re]; ring⟩
  exact gl_sub P hP {z | t ≤ (α * z).re} (convex_halfSpace_ge hlin t) h w hw

end SCH

namespace SCH
open Polynomial Complex Metric
theorem circ_int_single (w : ℂ) (hw : ‖w‖ ≠ 1) :
    (∮ z in C(0, 1), 1 / (z - w)) = if ‖w‖ < 1 then 2 * Real.pi * I else 0 := by
  split_ifs with h
  · simp only [one_div]
    exact circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h)
  · have h' : 1 < ‖w‖ := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hw)
    apply DiffContOnCl.circleIntegral_eq_zero zero_le_one
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    intro z hz
    have hz' : z - w ≠ 0 := by
      intro e; rw [sub_eq_zero] at e; subst e
      simp at hz; linarith
    exact ((differentiableAt_id.sub_const w).inv hz' |>.const_mul 1 |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => by simp [one_div])).differentiableWithinAt

theorem cont_single (w : ℂ) (hw : ‖w‖ ≠ 1) :
    ContinuousOn (fun z : ℂ => 1 / (z - w)) (sphere (0:ℂ) 1) := by
  apply ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
  intro z hz e
  have e' : z - w = 0 := e
  rw [sub_eq_zero] at e'; subst e'
  simp at hz; exact hw hz

theorem cont_sum (S : Multiset ℂ) (hS : ∀ w ∈ S, ‖w‖ ≠ 1) :
    ContinuousOn (fun z : ℂ => (S.map (fun w => 1 / (z - w))).sum) (sphere (0:ℂ) 1) := by
  induction S using Multiset.induction_on with
  | empty => simpa using continuousOn_const
  | cons w S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (cont_single w (hS w (Multiset.mem_cons_self _ _))).add
      (ih fun v hv => hS v (Multiset.mem_cons_of_mem hv))

theorem circ_int_sum (S : Multiset ℂ) (hS : ∀ w ∈ S, ‖w‖ ≠ 1) :
    (∮ z in C(0, 1), (S.map (fun w => 1 / (z - w))).sum) =
      2 * Real.pi * I * ((S.filter (fun w => ‖w‖ < 1)).card : ℂ) := by
  induction S using Multiset.induction_on with
  | empty => simp [circleIntegral]
  | cons w S ih =>
    have hw := hS w (Multiset.mem_cons_self _ _)
    have hS' : ∀ v ∈ S, ‖v‖ ≠ 1 := fun v hv => hS v (Multiset.mem_cons_of_mem hv)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have i1 : CircleIntegrable (fun z : ℂ => 1 / (z - w)) 0 1 :=
      (cont_single w hw).circleIntegrable zero_le_one
    have i2 : CircleIntegrable (fun z : ℂ => (S.map (fun w => 1 / (z - w))).sum) 0 1 :=
      (cont_sum S hS').circleIntegrable zero_le_one
    rw [circleIntegral.integral_add i1 i2]
    rw [circ_int_single w hw, ih hS', Multiset.filter_cons]
    split_ifs with h <;> simp <;> ring

theorem count_roots (Q : ℂ[X]) (hQ : ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0) :
    (∮ z in C(0, 1), (derivative Q).eval z / Q.eval z) =
      2 * Real.pi * I * ((Q.roots.filter (fun w => ‖w‖ < 1)).card : ℂ) := by
  have hQ0 : Q ≠ 0 := by
    intro e; exact hQ 1 (by simp) (by simp [e])
  rw [circleIntegral.integral_congr zero_le_one (g := fun z => (Q.roots.map (fun w => 1 / (z - w))).sum)]
  · apply circ_int_sum
    intro w hw e
    exact hQ w e ((mem_roots hQ0).1 hw)
  · intro z hz
    have : ‖z‖ = 1 := by simpa using hz
    exact (IsAlgClosed.splits Q).eval_derivative_div_eval_of_ne_zero (hQ z this)


theorem star_eval (P : ℂ[X]) (n : ℕ) (hn : P.natDegree = n) (z : ℂ) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ z) ^ n *
      (∑ k ∈ Finset.range (n + 1), C (star (P.coeff (n - k))) * X ^ k).eval z =
      starRingEnd ℂ (P.eval z) := by
  have hzc : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  conv_rhs => rw [eval_eq_sum_range, hn, map_sum]
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
  have hnk : n - (n - k) = k := Nat.sub_sub_self hk'
  have e1 : n + 1 - 1 - k = n - k := by omega
  rw [e1, hnk]
  have : (starRingEnd ℂ z) ^ n = (starRingEnd ℂ z) ^ k * (starRingEnd ℂ z) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [this]
  have h2 : (starRingEnd ℂ z) ^ (n - k) * z ^ (n - k) = 1 := by rw [← mul_pow, hzc, one_pow]
  calc (starRingEnd ℂ z) ^ k * (starRingEnd ℂ z) ^ (n - k) * (star (P.coeff k) * z ^ (n - k))
      = (starRingEnd ℂ z) ^ k * star (P.coeff k) * ((starRingEnd ℂ z) ^ (n - k) * z ^ (n - k)) := by ring
    _ = _ := by rw [h2, mul_one, mul_comm]; rfl

theorem schur_cohn (P : ℂ[X]) (hP : 1 ≤ P.natDegree) :
    let n : ℕ := P.natDegree
    let Pstar : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun k => C (star (P.coeff (n - k))) * X ^ k)
    let TP : Polynomial ℂ := C (star (P.coeff 0)) * P - C (P.coeff n) * Pstar
    ‖P.coeff n‖ < ‖P.coeff 0‖ → (∀ z : ℂ, ‖z‖ = 1 → P.eval z ≠ 0) →
    (P.roots.filter (fun z => ‖z‖ < 1)).card = (TP.roots.filter (fun z => ‖z‖ < 1)).card := by
  intro n Pstar TP hlt hcirc
  set a0 := P.coeff 0
  set an := P.coeff n
  have ha0 : a0 ≠ 0 := by
    intro e; rw [e, norm_zero] at hlt; exact (norm_nonneg _).not_gt hlt
  have hca0 : star a0 ≠ 0 := by simpa using ha0
  have hnorm : ∀ z : ℂ, ‖z‖ = 1 → ‖Pstar.eval z‖ = ‖P.eval z‖ := by
    intro z hz
    have h := star_eval P n rfl z hz
    have := congrArg norm h
    rw [norm_mul, norm_pow, Complex.norm_conj, hz, one_pow, one_mul, Complex.norm_conj] at this
    exact this
  have hTPeval : ∀ z, TP.eval z = star a0 * P.eval z - an * Pstar.eval z := by
    intro z; simp only [TP, eval_sub, eval_mul, eval_C]; rfl
  -- the ratio g = TP / (conj a0 * P) has positive real part on the circle
  have hre : ∀ z : ℂ, ‖z‖ = 1 → 0 < (TP.eval z / (star a0 * P.eval z)).re := by
    intro z hz
    have hPz := hcirc z hz
    have e : TP.eval z / (star a0 * P.eval z) = 1 - an * Pstar.eval z / (star a0 * P.eval z) := by
      rw [hTPeval]; field_simp
    have hn : ‖an * Pstar.eval z / (star a0 * P.eval z)‖ < 1 := by
      rw [norm_div, norm_mul, norm_mul, hnorm z hz, norm_star, div_lt_one (by positivity)]
      exact mul_lt_mul_of_pos_right hlt (norm_pos_iff.2 hPz)
    rw [e, Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (an * Pstar.eval z / (star a0 * P.eval z))]
  have hTPc : ∀ z : ℂ, ‖z‖ = 1 → TP.eval z ≠ 0 := by
    intro z hz e
    have := hre z hz
    rw [e, zero_div, Complex.zero_re] at this
    exact lt_irrefl _ this
  -- integrals
  have hI : (∮ z in C(0, 1), (derivative TP).eval z / TP.eval z - (derivative P).eval z / P.eval z) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt'
      (f := fun z => Complex.log (TP.eval z / (star a0 * P.eval z)))
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hPz := hcirc z hz1
    have hTz := hTPc z hz1
    have hd := ((Polynomial.hasDerivAt TP z).div ((Polynomial.hasDerivAt P z).const_mul (star a0))
      (mul_ne_zero hca0 hPz)).clog (Or.inl ?_)
    · refine (hd.congr_deriv ?_).hasDerivWithinAt
      simp only [Pi.div_apply]
      field_simp
    · exact hre z hz1
  have hcont : ∀ Q : ℂ[X], (∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0) →
      CircleIntegrable (fun z => (derivative Q).eval z / Q.eval z) 0 1 := by
    intro Q hQ
    apply ContinuousOn.circleIntegrable zero_le_one
    apply ContinuousOn.div (Polynomial.continuous _).continuousOn (Polynomial.continuous _).continuousOn
    intro z hz; exact hQ z (by simpa using hz)
  rw [circleIntegral.integral_sub (hcont TP hTPc) (hcont P hcirc), sub_eq_zero,
    count_roots TP hTPc, count_roots P hcirc] at hI
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  exact_mod_cast (mul_left_cancel₀ h2 hI).symm

end SCH

theorem Conjectures.Goldbach.DualsmaleSchurCohnGraceApolarity : (by
  classical
  exact (∀ (n : ℕ) (a b : Fin (n + 1) → ℂ), 1 ≤ n → a ⟨n, Nat.lt_succ_self n⟩ ≠ 0 → b ⟨n, Nat.lt_succ_self n⟩ ≠ 0 → let f : Polynomial ℂ := Finset.sum Finset.univ (fun k : Fin (n + 1) => Polynomial.C ((Nat.choose n k.1 : ℂ) * a k) * Polynomial.X ^ k.1); let g : Polynomial ℂ := Finset.sum Finset.univ (fun k : Fin (n + 1) => Polynomial.C ((Nat.choose n k.1 : ℂ) * b k) * Polynomial.X ^ k.1); Finset.sum Finset.univ (fun k : Fin (n + 1) => ((-1 : ℂ) ^ k.1) * (Nat.choose n k.1 : ℂ) * a k * b ⟨n - k.1, Nat.lt_succ_of_le (Nat.sub_le n k.1)⟩) = 0 → (∀ (c : ℂ) (r : ℝ), 0 ≤ r → (∀ z : ℂ, f.eval z = 0 → z ∈ Metric.closedBall c r) → ∃ w ∈ Metric.closedBall c r, g.eval w = 0) ∧ (∀ (α : ℂ) (t : ℝ), α ≠ 0 → (∀ z : ℂ, f.eval z = 0 → t ≤ (α * z).re) → ∃ w : ℂ, t ≤ (α * w).re ∧ g.eval w = 0)) ∧ (∀ (P : Polynomial ℂ) (c ζ : ℂ) (r : ℝ), 1 ≤ P.natDegree → 0 ≤ r → (∀ z : ℂ, P.eval z = 0 → z ∈ Metric.closedBall c r) → ζ ∉ Metric.closedBall c r → let Dζ : Polynomial ℂ := Polynomial.C (P.natDegree : ℂ) * P + (Polynomial.C ζ - Polynomial.X) * Polynomial.derivative P; ∀ w : ℂ, Dζ.eval w = 0 → w ∈ Metric.closedBall c r) ∧ (∀ (P : Polynomial ℂ), 1 ≤ P.natDegree → (∀ (c : ℂ) (r : ℝ), 0 ≤ r → (∀ z : ℂ, P.eval z = 0 → z ∈ Metric.closedBall c r) → ∀ w : ℂ, (Polynomial.derivative P).eval w = 0 → w ∈ Metric.closedBall c r) ∧ (∀ (α : ℂ) (t : ℝ), α ≠ 0 → (∀ z : ℂ, P.eval z = 0 → t ≤ (α * z).re) → ∀ w : ℂ, (Polynomial.derivative P).eval w = 0 → t ≤ (α * w).re)) ∧ (∀ (P : Polynomial ℂ), 1 ≤ P.natDegree → let n : ℕ := P.natDegree; let Pstar : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun k => Polynomial.C (star (P.coeff (n - k))) * Polynomial.X ^ k); let TP : Polynomial ℂ := Polynomial.C (star (P.coeff 0)) * P - Polynomial.C (P.coeff n) * Pstar; ‖P.coeff n‖ < ‖P.coeff 0‖ → (∀ z : ℂ, ‖z‖ = 1 → P.eval z ≠ 0) → (P.roots.filter (fun z => ‖z‖ < 1)).card = (TP.roots.filter (fun z => ‖z‖ < 1)).card)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b hn ha hb f g hapol
    exact ⟨fun c r hr hroots => SCH.grace_disk n a b hn ha hapol c r hr hroots,
      fun α t hα hroots => SCH.grace_half n a b hn ha hb hapol α t hα hroots⟩
  · exact SCH.laguerre_ext
  · exact SCH.gauss_lucas
  · intro P hP
    have := SCH.schur_cohn P hP
    intro n Pstar TP h1 h2
    convert this h1 h2

