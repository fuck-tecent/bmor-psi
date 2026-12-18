import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
open MeasureTheory
open scoped ComplexConjugate
noncomputable section

private def E (x : ℝ) := Complex.exp (Complex.I * (x : ℂ))
private lemma en (x : ℝ) : ‖E x‖ = 1 := by simp [E]
private lemma ea (x y : ℝ) : E (x+y) = E x * E y := by
  simp [E, mul_add, Complex.exp_add]

private lemma ec (x : ℝ) : conj (E x) = E (-x) := by
  simp [E, ← Complex.exp_conj]
private def T (w : ℝ → ℝ) (f : ℝ → ℂ) := ∫ u, (w u : ℂ)*f u
private def b (j : ℕ) (u : ℝ) := E (u*Real.log j)

variable {w : ℝ → ℝ}
private lemma ti (hw : Continuous w) (hs : HasCompactSupport w)
    {f : ℝ → ℂ} (hf : Continuous f) : Integrable (fun u => (w u : ℂ)*f u) :=
  (by fun_prop : Continuous (fun u => (w u : ℂ)*f u)).integrable_of_hasCompactSupport
    ((hs.comp_left (show (↑(0:ℝ):ℂ) = 0 by simp)).mul_right)

private lemma ts (hw : Continuous w) (hs : HasCompactSupport w)
    (s : Finset ℕ) (c : ℕ → ℂ) (f : ℕ → ℝ → ℂ) (hf : ∀ j ∈ s, Continuous (f j)) :
    T w (fun u => ∑ j ∈ s, c j * f j u) = ∑ j ∈ s, c j * T w (f j) := by
  unfold T
  simp_rw [Finset.mul_sum, mul_left_comm (↑(w _) : ℂ) (c _)]
  exact (integral_finsetSum s (fun j hj => (ti hw hs (hf j hj)).const_mul (c j))).trans
    (Finset.sum_congr rfl fun _ _ => integral_const_mul _ _)

private lemma ir {f : ℝ → ℂ} (h : Integrable f) :
    (∫ u, f u).re = ∫ u, (f u).re := (integral_re h).symm

private lemma energy (hw : Continuous w) (hs : HasCompactSupport w) (hn : ∀ u, 0 ≤ w u)
    {D G : ℝ → ℂ} (hd : Continuous D) (hg : Continuous G) {c : ℝ} (hc : 0 < c) :
    2*c*(T w (fun u => D u*G u)).re ≤
    c^2*(∫ u, w u*‖D u‖^2) + (T w (fun u => G u*conj (G u))).re := by
  have i := ti hw hs (f := fun u => D u * G u) (by fun_prop)
  have k := ti hw hs (f := fun u => G u * conj (G u)) (by fun_prop)
  have l : Integrable (fun u => w u*‖D u‖^2) :=
    (by fun_prop : Continuous (fun u => w u*‖D u‖^2)).integrable_of_hasCompactSupport hs.mul_right
  unfold T
  have kr : Integrable (fun u => ((w u : ℂ)*(G u*conj (G u))).re) := k.re
  rw [ir i, ir k, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (l.const_mul (c^2)) kr]
  apply integral_mono (i.re.const_mul _) ((l.const_mul (c^2)).add kr)
  intro u
  dsimp
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h := Complex.re_le_norm (D u*G u)
  rw [norm_mul] at h
  have h' : 0 ≤ c^2*‖D u‖^2 + ‖G u‖^2 - 2*c*(D u*G u).re := by
    nlinarith [sq_nonneg (c*‖D u‖ - ‖G u‖), mul_le_mul_of_nonneg_left h hc.le]
  linarith only [mul_nonneg (hn u) h']

private lemma gram (hw : Continuous w) (hs : HasCompactSupport w)
    (J : Finset ℕ) (p : ℕ → ℂ) (c : ℝ)
    (row : ∀ j ∈ J, ∑ m ∈ J, ‖T w (fun u => b j u * conj (b m u))‖ ≤ c) :
    let G := fun u => ∑ j ∈ J, conj (p j)*b j u
    (T w (fun u => G u*conj (G u))).re ≤ c * ∑ j ∈ J, ‖p j‖^2 := by
  intro G
  let q := fun j m => T w (fun u => b j u * conj (b m u))
  have sym (j m) : ‖q j m‖ = ‖q m j‖ := by
    have e : q j m = conj (q m j) := by
      unfold q T
      rw [← integral_conj]
      simp [mul_comm]
    rw [e, RCLike.norm_conj]
  have cg : Continuous G := by unfold G b E; fun_prop
  have eq : T w (fun u => G u*conj (G u)) =
      ∑ j ∈ J, conj (p j)*T w (fun u => b j u*conj (G u)) := by
    rw [← ts hw hs J (fun j => conj (p j)) (fun j u => b j u*conj (G u))
      (by intros; unfold b E; fun_prop)]
    simp [G, Finset.sum_mul, mul_assoc]
  have e2 (j) : T w (fun u => b j u*conj (G u)) = ∑ m ∈ J, p m*q j m := by
    unfold q
    rw [← ts hw hs J p (fun m u => b j u*conj (b m u)) (by intros; unfold b E; fun_prop)]
    simp [G, Finset.mul_sum, mul_left_comm]
  let r := fun j m => ‖p j‖^2*‖q j m‖
  have bd : (∑ j ∈ J, ∑ m ∈ J, r j m) ≤ c * ∑ j ∈ J, ‖p j‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    unfold r
    rw [← Finset.mul_sum, mul_comm c]
    exact mul_le_mul_of_nonneg_left (row j hj) (sq_nonneg _)
  rw [eq]
  simp_rw [e2, Finset.mul_sum, Complex.re_sum]
  apply le_trans (b := ∑ j ∈ J, ∑ m ∈ J, (r j m + r m j)/2)
  · refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ => ?_
    apply (Complex.re_le_norm _).trans
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    unfold r
    rw [sym m j]
    linarith only [mul_nonneg (sq_nonneg (‖p j‖ - ‖p m‖)) (norm_nonneg (q j m))]
  · simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j m => r m j)]
    rw [Finset.mul_sum] at bd
    linarith


private lemma bessel (hw : Continuous w) (hs : HasCompactSupport w) (hn : ∀ u, 0 ≤ w u)
    {D : ℝ → ℂ} (hd : Continuous D) (J : Finset ℕ) (p : ℕ → ℂ)
    (hp : ∀ j, T w (fun u => D u*b j u) = p j)
    {c : ℝ} (hc : 0 < c)
    (row : ∀ j ∈ J, ∑ m ∈ J, ‖T w (fun u => b j u * conj (b m u))‖ ≤ c) :
    ∑ j ∈ J, ‖p j‖^2 ≤ c*(∫ u, w u*‖D u‖^2) := by
  let G := fun u => ∑ j ∈ J, conj (p j)*b j u
  have cg : Continuous G := by unfold G b E; fun_prop
  have eq : T w (fun u => D u*G u) = ∑ j ∈ J, conj (p j)*T w (fun u => D u*b j u) := by
    rw [← ts hw hs J (fun j => conj (p j)) (fun j u => D u*b j u)
      (by intros; unfold b E; fun_prop)]
    simp [G, Finset.mul_sum, mul_left_comm]
  have h := energy hw hs hn hd cg hc
  rw [eq, Complex.re_sum] at h
  simp_rw [hp, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] at h
  have g : (T w (fun u => G u*conj (G u))).re ≤ c * ∑ j ∈ J, ‖p j‖^2 :=
    gram hw hs J p c row
  apply le_of_mul_le_mul_left _ hc
  linarith only [g,h]

private lemma phase (z a : ℂ) (ha : ‖a‖ = 1) :
    ‖z‖ * ‖a - E z.arg‖^2 = 2*(‖z‖ - (conj a*z).re) := by
  have e : (↑‖z‖ : ℂ)*E z.arg = z := by
    unfold E
    rw [mul_comm Complex.I]
    exact Complex.norm_mul_exp_arg_mul_I _
  have f : (conj a*z).re = ‖z‖*(a*conj (E z.arg)).re := by
    rw [← Complex.re_ofReal_mul, ← Complex.conj_re (conj a*z), map_mul,
      starRingEnd_self_apply]
    have h := congrArg (⇑(conj : ℂ →+* ℂ)) e
    rw [map_mul, Complex.conj_ofReal] at h
    rw [← h, mul_left_comm]
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, ha, en, f]
  ring1


private lemma err (J : Finset ℕ) (p l : ℕ → ℂ) {A η V : ℝ} (ha : 0 < A)
    (hp : ∑ j ∈ J, ‖p j‖^2 ≤ A*(1+η)*V) :
    ∑ j ∈ J, (1/Real.sqrt j)*((‖p j‖+‖l j‖)/A) ≤
    Real.sqrt ((∑ j ∈ J, 1/(j:ℝ))*(2*(1+η)*V/A+2*(∑ j ∈ J, ‖l j‖^2)/A^2)) := by
  apply Real.le_sqrt_of_sq_le
  apply (Finset.sum_mul_sq_le_sq_mul_sq J (fun j => 1/Real.sqrt j)
    (fun j => (‖p j‖+‖l j‖)/A)).trans
  simp_rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_pow, ← Finset.sum_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ∑ j ∈ J, (‖p j‖+‖l j‖)^2 ≤ 2*(∑ j ∈ J, ‖p j‖^2)+2*(∑ j ∈ J, ‖l j‖^2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg (‖p j‖-‖l j‖)]
  field_simp
  linarith

private lemma splitP (hw : Continuous w) (hs : HasCompactSupport w)
    (R : Finset ℕ) (a : ℕ → ℂ) (B : ℝ → ℝ) (hb : Continuous B)
    (j : ℕ) (hj : 1 ≤ j) (hr : ∀ m ∈ R, 1 ≤ m) :
    let F := fun u => ∑ n ∈ R, a n*E (-(Real.log n)*u)/(Real.sqrt n:ℂ)
    T w (fun u => (F u-E (B u)*star (F u))*b j u) =
      (∑ m ∈ R, a m*T w (fun u => b j u * conj (b m u))/(Real.sqrt m:ℂ)) -
      ∑ m ∈ R, conj (a m)*T w (fun u => E (B u+u*Real.log ((j*m:ℕ):ℝ)))/(Real.sqrt m:ℂ) := by
  intro F
  let f := fun m u => b j u * conj (b m u)
  let g := fun (m : ℕ) (u : ℝ) => E (B u+u*Real.log ((j*m:ℕ):ℝ))
  have cf (m) : Continuous (f m) := by unfold f b E; fun_prop
  have cg (m) : Continuous (g m) := by unfold g E; fun_prop
  let c := fun m => a m/(Real.sqrt m:ℂ)
  have eq (u) : F u = ∑ m ∈ R, c m*conj (b m u) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold c b
    rw [ec, neg_mul, mul_comm (Real.log _)]
    ring1
  have e1 (u) : F u*b j u = ∑ m ∈ R, c m*f m u := by
    rw [eq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => by unfold f; ring1
  have e2 (u) : E (B u)*star (F u)*b j u = ∑ m ∈ R, conj (c m)*g m u := by
    rw [eq, Complex.star_def, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h := hr m hm
    unfold g b
    rw [map_mul, starRingEnd_self_apply, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      mul_add, ea, ea]
    ring1
  have i := ti hw hs (f := fun u => ∑ m ∈ R, c m*f m u) (by fun_prop)
  have k := ti hw hs (f := fun u => ∑ m ∈ R, conj (c m)*g m u) (by fun_prop)
  simp_rw [sub_mul, e1, e2]
  rw [show T w (fun u => (∑ m ∈ R, c m*f m u) - ∑ m ∈ R, conj (c m)*g m u) =
      T w (fun u => ∑ m ∈ R, c m*f m u) - T w (fun u => ∑ m ∈ R, conj (c m)*g m u) by
        unfold T; simp_rw [mul_sub]; exact integral_sub i k,
    ts hw hs R c f (fun m _ => cf m), ts hw hs R (fun m => conj (c m)) g (fun m _ => cg m)]
  simp [c, f, g, div_mul_eq_mul_div]


private lemma align (R : Finset ℕ) (j : ℕ) (a I : ℕ → ℂ) (A : ℝ)
    (ha : ∀ m ∈ R, ‖a (j*m)‖ = 1) (hm : ∀ m ∈ R, a (j*m) = a j*a m) :
    let ρ := fun k : ℕ => ‖I k‖/(A*Real.sqrt k)
    let Z := ∑ m ∈ R, conj (a m)*I (j*m)/(Real.sqrt m:ℂ)
    (∑ m ∈ R, ρ (j*m)*‖a (j*m)-E (I (j*m)).arg‖^2) =
      2*((∑ m ∈ R, ρ (j*m)) - (conj (a j)*Z).re/(A*Real.sqrt j)) := by
  intro ρ Z
  unfold Z
  rw [Finset.mul_sum, Complex.re_sum, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m h => ?_
  unfold ρ
  rw [div_mul_eq_mul_div, phase _ _ (ha m h), hm m h, map_mul, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _), ← mul_div_assoc, ← mul_assoc, Complex.div_ofReal_re]
  simp only [mul_assoc]
  ring1!

private lemma diag (z p l a : ℂ) (A x : ℝ) (ha : ‖a‖ = 1)
    (h : p = l + a*(A:ℂ)/(x:ℂ) - z) (hA : 0 < A) (hx : 0 < x) :
    1/x^2 - 1/x*((‖p‖+‖l‖)/A) ≤ (conj a*z).re/(A*x) := by
  have hd : (conj a*(a*(A:ℂ)/(x:ℂ))).re = A/x := by
    rw [← mul_div_assoc, ← mul_assoc, Complex.conj_mul', ha]
    simp
  have e : conj a*z = conj a*(a*(A:ℂ)/(x:ℂ)) - conj a*(p-l) := by rw [h]; ring1
  have k := Complex.re_le_norm (conj a*(p-l))
  rw [norm_mul, RCLike.norm_conj, ha, one_mul] at k
  rw [e, Complex.sub_re, hd]
  have r := k.trans (norm_sub_le p l)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right r hx.le]


theorem Conjectures.TriangleLogSaving.SI9 :
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (K N : ℕ) (B W : ℝ → ℝ), 1 ≤ N → N ≤ K → Continuous B → Continuous W →
 HasCompactSupport W → (∀ u, 0 ≤ W u) →
∀ a : ℕ → ℂ, (∀ n : ℕ, 1 ≤ n → ‖a n‖ = 1) →
 (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a (m*n) = a m*a n) →
let F : ℝ → ℂ := fun u => ∑ n ∈ Finset.Icc 1 K, a n*e (-(Real.log n)*u)/(Real.sqrt n:ℂ)
let A : ℝ := ∫ u : ℝ, W u
let I : ℕ → ℂ := fun k => ∫ u : ℝ, (W u:ℂ)*e (B u+u*Real.log k)
let ρ : ℕ → ℝ := fun k => ‖I k‖/(A*Real.sqrt k)
0 < A →
let J := Finset.Icc 1 N
let R := Finset.Icc 1 K
let D : ℝ → ℂ := fun u => F u-e (B u)*star (F u)
let V : ℝ := ∫ u : ℝ, W u*‖D u‖^2
let Q : ℕ → ℕ → ℂ := fun j m => ∫ u : ℝ, (W u:ℂ)*e (u*Real.log ((j:ℝ)/(m:ℝ)))
let P : ℕ → ℂ := fun j => ∫ u : ℝ, (W u:ℂ)*D u*e (u*Real.log j)
let L : ℕ → ℂ := fun j => ∑ m ∈ R.erase j, a m*Q j m/(Real.sqrt m:ℂ)
let H := ∑ j ∈ J, 1/(j:ℝ)
let S := ∑ j ∈ J, ∑ m ∈ R, ρ (j*m)
∀ η : ℝ, 0 ≤ η → (∀ j ∈ J, (∑ m ∈ J.erase j, ‖Q j m‖) ≤ η*A) →
let U := Real.sqrt (H*(2*(1+η)*V/A+2*(∑ j ∈ J, ‖L j‖^2)/A^2))
(∑ j ∈ J, ‖P j‖^2) ≤ A*(1+η)*V ∧ H-U ≤ S ∧
 (∑ j ∈ J, ∑ m ∈ R, ρ (j*m)*‖a (j*m)-e (Complex.arg (I (j*m)))‖^2) ≤ 2*(S-H+U) := by
  intro e K N B W hN hK hb hw hs hn a ha hm F A I ρ hA J R D V Q P L H S η hη row U
  have jr (j) (hj : j ∈ J) : j ∈ R := by
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2.trans hK⟩
  have rp (j) (hj : j ∈ R) : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have jp (j) (hj : j ∈ J) := rp j (jr j hj)
  have qe (j m) (hj : 1 ≤ j) (hm' : 1 ≤ m) :
      T W (fun u => b j u * conj (b m u)) = Q j m := by
    unfold T Q
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun u => ?_
    dsimp only [b]
    rw [ec, ← ea, Real.log_div (by positivity) (by positivity), mul_sub, sub_eq_add_neg]
    rfl
  have qd (j) (hj : 1 ≤ j) : Q j j = (A:ℂ) := by
    unfold Q A e
    simp [div_self (show (j:ℝ) ≠ 0 by positivity)]
    exact integral_ofReal
  have proj : ∑ j ∈ J, ‖P j‖^2 ≤ A*(1+η)*V := by
    have hd : Continuous D := by unfold D F e; fun_prop
    apply bessel hw hs hn hd J P _ (show 0 < A*(1+η) by positivity)
    · intro j hj
      rw [Finset.sum_congr (s₂ := J) (g := fun m => ‖Q j m‖) rfl
        (fun m h => congrArg norm (qe j m (jp j hj) (jp m h))),
        ← Finset.sum_erase_add _ _ hj, qd j (jp j hj), Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hA]
      linarith only [row j hj]
    · intro j
      unfold T P b
      simp only [mul_assoc, E, e]
  refine ⟨proj, ?_⟩
  let Z := fun j : ℕ => ∑ m ∈ R, conj (a m)*I (j*m)/(Real.sqrt m:ℂ)
  have pe (j) (hj : j ∈ J) :
      P j = L j + a j*(A:ℂ)/(Real.sqrt j:ℂ) - Z j := by
    have h := splitP hw hs R a B hb j (jp j hj) rp
    dsimp only at h
    have eq : P j = T W (fun u => D u*b j u) := by
      unfold P T b
      simp only [mul_assoc, E, e]
    rw [eq]
    refine h.trans ?_
    rw [Finset.sum_congr (s₂ := R) (g := fun m => a m*Q j m/(Real.sqrt m:ℂ)) rfl
      (fun m h' => by rw [qe j m (jp j hj) (rp m h')]),
      ← Finset.sum_erase_add _ _ (jr j hj), qd j (jp j hj)]
    rfl
  let X := fun j : ℕ => (conj (a j)*Z j).re/(A*Real.sqrt j)
  have low : H-U ≤ ∑ j ∈ J, X j := by
    apply le_trans (sub_le_sub_left (err J P L hA proj) H)
    unfold H
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := jp j hj
    have h := diag (Z j) (P j) (L j) (a j) A (Real.sqrt j) (ha _ hj') (pe j hj) hA
      (by positivity)
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h
    exact h
  let Y := fun j : ℕ => ∑ m ∈ R, ρ (j*m)*‖a (j*m)-e (Complex.arg (I (j*m)))‖^2
  have ey : ∑ j ∈ J, Y j = 2*(S - ∑ j ∈ J, X j) := by
    unfold S
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact align R j a I A (fun m h => ha _ (Nat.mul_pos (jp j hj) (rp m h)))
      (fun m h => hm j m (jp j hj) (rp m h))
  have ny : 0 ≤ ∑ j ∈ J, Y j := by
    unfold Y ρ
    positivity
  change H-U ≤ S ∧ ∑ j ∈ J, Y j ≤ 2*(S-H+U)
  constructor <;> linarith only [ny, ey, low]
