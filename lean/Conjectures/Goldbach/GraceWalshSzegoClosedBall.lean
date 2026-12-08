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

/-! ### Region FINAL -/

theorem Conjectures.Goldbach.GraceWalshSzegoClosedBall : (∀ (n : ℕ), 1 ≤ n → ∀ (P : MvPolynomial (Fin n) ℂ), (∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ P = P) → (∀ i : Fin n, MvPolynomial.degreeOf i P ≤ 1) → ∀ (c : ℂ) (r : ℝ), 0 ≤ r → ∀ (z : Fin n → ℂ), (∀ i : Fin n, z i ∈ Metric.closedBall c r) → ∃ w : ℂ, w ∈ Metric.closedBall c r ∧ MvPolynomial.eval z P = MvPolynomial.eval (fun _ : Fin n => w) P) := by
  exact GWS.gws_main
