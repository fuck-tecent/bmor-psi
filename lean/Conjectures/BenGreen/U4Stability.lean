import Mathlib

namespace U4StabilityAux

noncomputable section

open scoped BigOperators

section BasicSetup

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev V (p n : ℕ) := Fin n → ZMod p

def e (p : ℕ) [Fact p.Prime] (z : ZMod p) : ℂ :=
  ZMod.stdAddChar z

lemma p_pos : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

lemma p_ne_zero_C : (p : ℂ) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma p_pow_pos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos p_pos n

lemma p_pow_ne_zero_C : ((p : ℂ) ^ n) ≠ 0 := pow_ne_zero n p_ne_zero_C

lemma card_V : Fintype.card (V p n) = p ^ n := by
  simp [V, ZMod.card]

lemma card_V_real : (Fintype.card (V p n) : ℝ) = (p : ℝ) ^ n := by
  exact_mod_cast card_V (p := p) (n := n)

lemma card_V_complex : (Fintype.card (V p n) : ℂ) = (p : ℂ) ^ n := by
  exact_mod_cast card_V (p := p) (n := n)

@[simp] lemma e_zero : e p 0 = 1 :=
  AddChar.map_zero_eq_one _

lemma e_add (a b : ZMod p) : e p (a + b) = e p a * e p b :=
  AddChar.map_add_eq_mul _ a b

lemma e_neg (a : ZMod p) : e p (-a) = star (e p a) := by
  change (ZMod.toCircle (-a) : ℂ) = star (ZMod.toCircle a : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj (ZMod.toCircle a)

lemma e_sub (a b : ZMod p) : e p (a - b) = e p a * star (e p b) := by
  rw [sub_eq_add_neg, e_add, e_neg]

@[simp] lemma norm_e (a : ZMod p) : ‖e p a‖ = 1 := by
  change ‖(ZMod.toCircle a : ℂ)‖ = 1
  exact Circle.norm_coe _

lemma e_mul_star_self (a : ZMod p) : e p a * star (e p a) = 1 := by
  rw [← e_neg, ← e_add, add_neg_cancel, e_zero]

lemma star_e_mul_self (a : ZMod p) : star (e p a) * e p a = 1 := by
  rw [mul_comm, e_mul_star_self]

lemma e_ne_one_of_ne_zero {a : ZMod p} (ha : a ≠ 0) : e p a ≠ 1 := by
  intro h
  apply ha
  apply ZMod.injective_stdAddChar (N := p)
  simpa [e] using h

lemma sum_e_addHom {L : V p n →+ ZMod p} (hL : L ≠ 0) :
    ∑ x : V p n, e p (L x) = 0 := by
  have hex : ∃ x₀ : V p n, L x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hL
    exact AddMonoidHom.ext fun x => hall x
  rcases hex with ⟨x₀, hx₀⟩
  set c : ℂ := e p (L x₀)
  have hc : c ≠ 1 := e_ne_one_of_ne_zero hx₀
  set S : ℂ := ∑ x : V p n, e p (L x)
  have hmul : c * S = S := by
    calc
      c * S = ∑ x : V p n, c * e p (L x) := by rw [Finset.mul_sum]
      _ = ∑ x : V p n, e p (L (x₀ + x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_add, e_add]
      _ = S := by
        exact Fintype.sum_equiv (Equiv.addLeft x₀) _ _ (fun _ => rfl)
  have hsub : (c - 1) * S = 0 := by
    calc
      (c - 1) * S = c * S - S := by ring
      _ = 0 := sub_eq_zero.mpr hmul
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hc)

def dot (a x : V p n) : ZMod p :=
  ∑ i : Fin n, a i * x i

lemma dot_add_right (a x y : V p n) : dot a (x + y) = dot a x + dot a y := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dot_neg_right (a x : V p n) : dot a (-x) = -dot a x := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma dot_sub_right (a x y : V p n) : dot a (x - y) = dot a x - dot a y := by
  rw [sub_eq_add_neg, dot_add_right, dot_neg_right, ← sub_eq_add_neg]

lemma dot_comm (a x : V p n) : dot a x = dot x a := by
  simp only [dot, mul_comm]

lemma dot_add_left (a b x : V p n) : dot (a + b) x = dot a x + dot b x := by
  rw [dot_comm, dot_add_right, dot_comm a, dot_comm b]

lemma dot_sub_left (a b x : V p n) : dot (a - b) x = dot a x - dot b x := by
  rw [dot_comm, dot_sub_right, dot_comm a, dot_comm b]

lemma sum_e_dot (ξ : V p n) :
    ∑ x : V p n, e p (dot ξ x) = if ξ = 0 then (p : ℂ) ^ n else 0 := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [dot]
  · simp only [hξ, ite_false]
    let L : V p n →+ ZMod p :=
      { toFun := fun x => dot ξ x
        map_zero' := by simp [dot]
        map_add' := fun x y => dot_add_right ξ x y }
    have hL : L ≠ 0 := by
      intro h0
      apply hξ
      ext i
      have hi : L (Pi.single i 1) = 0 := by rw [h0]; rfl
      simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dot, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
      exact hi
    change ∑ x : V p n, e p (L x) = 0
    exact sum_e_addHom hL

def avgC (f : V p n → ℂ) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x

def avgR (f : V p n → ℝ) : ℝ :=
  ((p : ℝ) ^ n)⁻¹ * ∑ x : V p n, f x

lemma avgC_re (f : V p n → ℂ) : (avgC f).re = avgR (fun x => (f x).re) := by
  simp only [avgC, avgR]
  have hcast : ((p : ℂ) ^ n)⁻¹ = ((((p : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]

lemma avgR_nonneg {f : V p n → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ avgR f := by
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt (p_pow_pos (p := p) (n := n))))
    (Finset.sum_nonneg fun x _ => hf x)

lemma avgR_mono {f g : V p n → ℝ} (h : ∀ x, f x ≤ g x) : avgR f ≤ avgR g := by
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (inv_nonneg.mpr (le_of_lt (p_pow_pos (p := p) (n := n))))

lemma avgR_const (c : ℝ) : avgR (p := p) (n := n) (fun _ => c) = c := by
  simp only [avgR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_V_real]
  field_simp [ne_of_gt (p_pow_pos (p := p) (n := n))]

lemma avgR_add (f g : V p n → ℝ) : avgR (fun x => f x + g x) = avgR f + avgR g := by
  simp only [avgR, Finset.sum_add_distrib, mul_add]

lemma avgR_sub (f g : V p n → ℝ) : avgR (fun x => f x - g x) = avgR f - avgR g := by
  simp only [avgR, Finset.sum_sub_distrib, mul_sub]

lemma avgR_mul_left (c : ℝ) (f : V p n → ℝ) : avgR (fun x => c * f x) = c * avgR f := by
  simp only [avgR, ← Finset.mul_sum]
  ring

lemma avgC_mul_left (c : ℂ) (f : V p n → ℂ) : avgC (fun x => c * f x) = c * avgC f := by
  simp only [avgC, ← Finset.mul_sum]
  ring

lemma avgR_translate (a : V p n) (f : V p n → ℝ) : avgR (fun x => f (x + a)) = avgR f := by
  simp only [avgR]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma avgC_translate (a : V p n) (f : V p n → ℂ) : avgC (fun x => f (x + a)) = avgC f := by
  simp only [avgC]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

lemma norm_avgC_le (f : V p n → ℂ) : ‖avgC f‖ ≤ avgR (fun x => ‖f x‖) := by
  simp only [avgC, avgR, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _)
    (inv_nonneg.mpr (le_of_lt (p_pow_pos (p := p) (n := n))))

lemma sq_avgR_le_avgR_sq (f : V p n → ℝ) : (avgR f) ^ 2 ≤ avgR (fun x => (f x) ^ 2) := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (V p n))) (f := f)
  rw [Finset.card_univ, card_V_real] at hcs
  simp only [avgR]
  rw [mul_pow, inv_pow]
  have hN2 : (0 : ℝ) < ((p : ℝ) ^ n) ^ 2 := sq_pos_of_pos hN
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_le_div_iff₀ hN2 hN]
  nlinarith

lemma norm_sq_avgC_le_avgR_norm_sq (f : V p n → ℂ) :
    ‖avgC f‖ ^ 2 ≤ avgR (fun x => ‖f x‖ ^ 2) := by
  calc
    ‖avgC f‖ ^ 2 ≤ (avgR (fun x => ‖f x‖)) ^ 2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_avgC_le f) 2
    _ ≤ avgR (fun x => ‖f x‖ ^ 2) := sq_avgR_le_avgR_sq (fun x => ‖f x‖)

lemma avgR_sq_le_one {f : V p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    avgR (fun x => ‖f x‖ ^ 2) ≤ 1 := by
  calc
    avgR (fun x => ‖f x‖ ^ 2) ≤ avgR (p := p) (n := n) (fun _ => (1 : ℝ)) := by
      refine avgR_mono fun x => ?_
      have h0 : 0 ≤ ‖f x‖ := norm_nonneg _
      have h1 : ‖f x‖ ≤ 1 := hf x
      nlinarith
    _ = 1 := avgR_const 1

lemma complex_norm_sub_sq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z * star w).re := by
  have h := Complex.normSq_sub z w
  simp only [Complex.normSq_eq_norm_sq] at h
  have hre : (z * star w).re = (z * (starRingEnd ℂ) w).re := rfl
  linarith [h, hre]

lemma sum4_sq_le (a b c d : ℝ) :
    (a + b + c + d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
    sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]

lemma addHom_smul (L : V p n →+ ZMod p) (c : ZMod p) (v : V p n) :
    L (c • v) = c * L v := by
  have h2 : c • v = c.val • v := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [h2, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

lemma vec_eq_sum_single (x : V p n) :
    x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod p) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

end BasicSetup

section GowersNorms

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def deriv (u : V p n) (g : V p n → ℂ) : V p n → ℂ :=
  fun x => g x * star (g (x + u))

lemma norm_deriv_le_one {g : V p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) (u x : V p n) :
    ‖deriv u g x‖ ≤ 1 := by
  simp only [deriv, norm_mul, norm_star]
  calc
    ‖g x‖ * ‖g (x + u)‖ ≤ 1 * 1 := mul_le_mul (hg x) (hg (x + u)) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma deriv_comm (u v : V p n) (g : V p n → ℂ) :
    deriv u (deriv v g) = deriv v (deriv u g) := by
  ext x
  simp only [deriv, star_mul', star_star]
  have hxy : x + u + v = x + v + u := by abel
  rw [hxy]
  ring

lemma foldr_deriv_comm (u : V p n) (L : List (V p n)) (f : V p n → ℂ) :
    deriv u (L.foldr deriv f) = L.foldr deriv (deriv u f) := by
  induction L with
  | nil => rfl
  | cons v L' ih =>
    simp only [List.foldr_cons]
    rw [deriv_comm u v, ih]

def gowersD (k : ℕ) (f : V p n → ℂ) (h : Fin k → V p n) : V p n → ℂ :=
  (List.ofFn h).foldr deriv f

lemma gowersD_cons (k : ℕ) (f : V p n → ℂ) (u : V p n) (h : Fin k → V p n) :
    gowersD (k + 1) f (Fin.cons u h) = gowersD k (deriv u f) h := by
  simp only [gowersD, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldr_cons]
  exact foldr_deriv_comm u (List.ofFn h) f

def gowersU (k : ℕ) (f : V p n → ℂ) : ℝ :=
  ((((p : ℂ) ^ n) ^ (k + 1))⁻¹ * ∑ x : V p n, ∑ h : Fin k → V p n, gowersD k f h x).re

lemma gowersU_one (f : V p n → ℂ) : gowersU 1 f = ‖avgC f‖ ^ 2 := by
  have hsum :
      ∑ x : V p n, ∑ h : Fin 1 → V p n, gowersD 1 f h x =
        (∑ x : V p n, f x) * star (∑ y : V p n, f y) := by
    calc
      ∑ x : V p n, ∑ h : Fin 1 → V p n, gowersD 1 f h x
          = ∑ x : V p n, ∑ u : V p n, f x * star (f (x + u)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (V p n)) _ _ fun h => by
              simp [gowersD, deriv, List.ofFn_succ]
      _ = ∑ x : V p n, f x * ∑ u : V p n, star (f (x + u)) := by
            refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      _ = ∑ x : V p n, f x * ∑ y : V p n, star (f y) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1
            exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
      _ = (∑ x : V p n, f x) * star (∑ y : V p n, f y) := by
            rw [← Finset.sum_mul, star_sum]
  simp only [gowersU, hsum, avgC]
  have hmul :
      (((p : ℂ) ^ n) ^ (1 + 1))⁻¹ * ((∑ x : V p n, f x) * star (∑ y : V p n, f y)) =
        (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x) * star (((p : ℂ) ^ n)⁻¹ * ∑ y : V p n, f y) := by
    have hstar : star (((p : ℂ) ^ n)⁻¹) = ((p : ℂ) ^ n)⁻¹ := by simp
    rw [star_mul', hstar]
    ring
  rw [hmul]
  have hnorm : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [show star z = (starRingEnd ℂ) z from rfl, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  exact hnorm _

lemma gowersU_succ (k : ℕ) (f : V p n → ℂ) :
    gowersU (k + 1) f = avgR (fun u => gowersU k (deriv u f)) := by
  have hsum :
      ∑ x : V p n, ∑ h : Fin (k + 1) → V p n, gowersD (k + 1) f h x =
        ∑ u : V p n, ∑ x : V p n, ∑ h' : Fin k → V p n, gowersD k (deriv u f) h' x := by
    calc
      ∑ x : V p n, ∑ h : Fin (k + 1) → V p n, gowersD (k + 1) f h x
          = ∑ x : V p n, ∑ p' : V p n × (Fin k → V p n),
              gowersD (k + 1) f (Fin.cons p'.1 p'.2) x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => V p n)) _ _
              (fun _ => rfl)).symm
      _ = ∑ x : V p n, ∑ u : V p n, ∑ h' : Fin k → V p n, gowersD k (deriv u f) h' x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun h' _ => ?_
            rw [gowersD_cons]
      _ = ∑ u : V p n, ∑ x : V p n, ∑ h' : Fin k → V p n, gowersD k (deriv u f) h' x :=
            Finset.sum_comm
  simp only [gowersU, hsum, avgR]
  have hpow : (((p : ℂ) ^ n) ^ (k + 1 + 1))⁻¹ =
      ((p : ℂ) ^ n)⁻¹ * (((p : ℂ) ^ n) ^ (k + 1))⁻¹ := by
    rw [pow_succ', mul_inv]
  rw [hpow, mul_assoc, Finset.mul_sum]
  have hcast : ((p : ℂ) ^ n)⁻¹ = ((((p : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]

lemma gowersU_two (f : V p n → ℂ) :
    gowersU 2 f = avgR (fun u => ‖avgC (deriv u f)‖ ^ 2) := by
  rw [gowersU_succ 1 f]
  simp only [gowersU_one]

lemma gowersU_nonneg : ∀ k : ℕ, 1 ≤ k → ∀ f : V p n → ℂ, 0 ≤ gowersU k f
  | 0, hk, _ => by omega
  | 1, _, f => by rw [gowersU_one]; exact sq_nonneg _
  | k + 2, _, f => by
    rw [gowersU_succ (k + 1) f]
    exact avgR_nonneg fun u => gowersU_nonneg (k + 1) (by omega) (deriv u f)

lemma gowersU_le_avgR_sq :
    ∀ k : ℕ, 1 ≤ k → ∀ f : V p n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      gowersU k f ≤ avgR (fun x => ‖f x‖ ^ 2)
  | 0, hk, _, _ => by omega
  | 1, _, f, _ => by
    rw [gowersU_one]
    exact norm_sq_avgC_le_avgR_norm_sq f
  | k + 2, _, f, hf => by
    rw [gowersU_succ (k + 1) f]
    have hstep : avgR (fun u => gowersU (k + 1) (deriv u f)) ≤
        avgR (fun u => avgR (fun x => ‖deriv u f x‖ ^ 2)) :=
      avgR_mono fun u => gowersU_le_avgR_sq (k + 1) (by omega) (deriv u f) (norm_deriv_le_one hf u)
    have hprod : avgR (fun u => avgR (fun x => ‖deriv u f x‖ ^ 2)) =
        (avgR (fun x => ‖f x‖ ^ 2)) ^ 2 := by
      simp only [deriv, norm_mul, norm_star, mul_pow, avgR]
      calc
        ((p : ℝ) ^ n)⁻¹ * ∑ u : V p n, ((p : ℝ) ^ n)⁻¹ * ∑ x : V p n, ‖f x‖ ^ 2 * ‖f (x + u)‖ ^ 2
            = ((p : ℝ) ^ n)⁻¹ * (((p : ℝ) ^ n)⁻¹ *
                ∑ u : V p n, ∑ x : V p n, ‖f x‖ ^ 2 * ‖f (x + u)‖ ^ 2) := by
              rw [← Finset.mul_sum]
        _ = ((p : ℝ) ^ n)⁻¹ * (((p : ℝ) ^ n)⁻¹ *
                ∑ x : V p n, ∑ u : V p n, ‖f x‖ ^ 2 * ‖f (x + u)‖ ^ 2) := by
              rw [Finset.sum_comm]
        _ = ((p : ℝ) ^ n)⁻¹ * (((p : ℝ) ^ n)⁻¹ *
                ∑ x : V p n, ‖f x‖ ^ 2 * ∑ y : V p n, ‖f y‖ ^ 2) := by
              congr 2
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [← Finset.mul_sum]
              congr 1
              exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
        _ = (((p : ℝ) ^ n)⁻¹ * ∑ x : V p n, ‖f x‖ ^ 2) ^ 2 := by
              rw [← Finset.sum_mul]
              ring
      simp only [mul_pow]
    have h0 : 0 ≤ avgR (fun x => ‖f x‖ ^ 2) := avgR_nonneg fun x => sq_nonneg _
    have h1 : avgR (fun x => ‖f x‖ ^ 2) ≤ 1 := avgR_sq_le_one hf
    have hsq : (avgR (fun x => ‖f x‖ ^ 2)) ^ 2 ≤ avgR (fun x => ‖f x‖ ^ 2) := by nlinarith
    exact le_trans hstep (hprod ▸ hsq)

lemma gowersU_le_one (k : ℕ) (hk : 1 ≤ k) (f : V p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    gowersU k f ≤ 1 :=
  le_trans (gowersU_le_avgR_sq k hk f hf) (avgR_sq_le_one hf)

end GowersNorms

section FourierAndDeg1

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def fhat (f : V p n → ℂ) (ξ : V p n) : ℂ :=
  avgC (fun x => f x * e p (-dot ξ x))

lemma parseval (f : V p n → ℂ) :
    ∑ ξ : V p n, ‖fhat f ξ‖ ^ 2 = avgR (fun x => ‖f x‖ ^ 2) := by
  have hcomplex :
      (∑ ξ : V p n, fhat f ξ * star (fhat f ξ)) =
        ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * star (f x) := by
    simp only [fhat, avgC]
    have hstar_inv : star (((p : ℂ) ^ n)⁻¹) = ((p : ℂ) ^ n)⁻¹ := by simp
    calc
      ∑ ξ : V p n, (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * e p (-dot ξ x)) *
          star (((p : ℂ) ^ n)⁻¹ * ∑ y : V p n, f y * e p (-dot ξ y))
          = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
              ∑ ξ : V p n, ∑ x : V p n, ∑ y : V p n,
                f x * star (f y) * e p (dot ξ (y - x)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [star_mul', hstar_inv, star_sum]
            calc
              (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * e p (-dot ξ x)) *
                  (((p : ℂ) ^ n)⁻¹ * ∑ y : V p n, star (f y * e p (-dot ξ y)))
                  = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
                      ((∑ x : V p n, f x * e p (-dot ξ x)) *
                       (∑ y : V p n, star (f y) * e p (dot ξ y))) := by
                    have hinner : ∑ y : V p n, star (f y * e p (-dot ξ y)) =
                        ∑ y : V p n, star (f y) * e p (dot ξ y) := by
                      refine Finset.sum_congr rfl fun y _ => ?_
                      rw [star_mul', ← e_neg, neg_neg]
                    rw [hinner]; ring
              _ = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
                    ∑ x : V p n, ∑ y : V p n, f x * star (f y) * e p (dot ξ (y - x)) := by
                    congr 1
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun y _ => ?_
                    rw [dot_sub_right, sub_eq_add_neg, e_add]
                    ring
      _ = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
            ∑ x : V p n, ∑ y : V p n, f x * star (f y) * ∑ ξ : V p n, e p (dot (y - x) ξ) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => by rw [dot_comm]
      _ = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
            ∑ x : V p n, f x * star (f x) * (p : ℂ) ^ n := by
            congr 1
            refine Finset.sum_congr rfl fun x _ => ?_
            have hy : ∑ y : V p n, f x * star (f y) * (if y - x = 0 then (p : ℂ) ^ n else 0) =
                f x * star (f x) * (p : ℂ) ^ n := by
              have hcongr :
                  ∑ y : V p n, f x * star (f y) * (if y - x = 0 then (p : ℂ) ^ n else 0) =
                    ∑ y : V p n, if y = x then f x * star (f y) * (p : ℂ) ^ n else 0 := by
                refine Finset.sum_congr rfl fun y _ => ?_
                by_cases hyx : y = x
                · subst hyx; simp
                · have hne : y - x ≠ 0 := sub_ne_zero.mpr hyx
                  simp [hyx, hne]
              rw [hcongr, Finset.sum_ite_eq']
              simp
            simpa only [sum_e_dot] using hy
      _ = ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * star (f x) := by
            rw [← Finset.sum_mul]
            have hp0 : ((p : ℂ) ^ n) ≠ 0 := p_pow_ne_zero_C
            field_simp [hp0]
  have hre := congrArg Complex.re hcomplex
  rw [Complex.re_sum] at hre
  have hlhs : ∑ ξ : V p n, (fhat f ξ * star (fhat f ξ)).re = ∑ ξ : V p n, ‖fhat f ξ‖ ^ 2 := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [show star (fhat f ξ) = (starRingEnd ℂ) (fhat f ξ) from rfl,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hrhs : (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * star (f x)).re =
      avgR (fun x => ‖f x‖ ^ 2) := by
    have hcast : ((p : ℂ) ^ n)⁻¹ = ((((p : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum, avgR]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show star (f x) = (starRingEnd ℂ) (f x) from rfl,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith

lemma avgC_deriv_eq_sum_fhat (f : V p n → ℂ) (u : V p n) :
    avgC (deriv u f) = ∑ ξ : V p n, ((‖fhat f ξ‖ ^ 2 : ℝ) : ℂ) * e p (-dot ξ u) := by
  have hterm : ∀ ξ : V p n, ((‖fhat f ξ‖ ^ 2 : ℝ) : ℂ) = fhat f ξ * star (fhat f ξ) := fun ξ => by
    rw [show star (fhat f ξ) = (starRingEnd ℂ) (fhat f ξ) from rfl,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [hterm]
  simp only [fhat, avgC, deriv]
  have hstar_inv : star (((p : ℂ) ^ n)⁻¹) = ((p : ℂ) ^ n)⁻¹ := by simp
  calc
    ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * star (f (x + u))
        = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
            ∑ x : V p n, f x * star (f (x + u)) * (p : ℂ) ^ n := by
          rw [← Finset.sum_mul]
          have hp0 : ((p : ℂ) ^ n) ≠ 0 := p_pow_ne_zero_C
          field_simp [hp0]
    _ = (((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹) *
          ∑ x : V p n, ∑ y : V p n,
            f x * star (f y) * ∑ ξ : V p n, e p (dot (y - x - u) ξ) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => ?_
          have hy : ∑ y : V p n, f x * star (f y) * (if y - x - u = 0 then (p : ℂ) ^ n else 0) =
              f x * star (f (x + u)) * (p : ℂ) ^ n := by
            have hcongr :
                ∑ y : V p n, f x * star (f y) * (if y - x - u = 0 then (p : ℂ) ^ n else 0) =
                  ∑ y : V p n, if y = x + u then f x * star (f y) * (p : ℂ) ^ n else 0 := by
              refine Finset.sum_congr rfl fun y _ => ?_
              by_cases hyx : y = x + u
              · subst hyx
                simp
              · have hne : y - x - u ≠ 0 := by
                  intro h0
                  apply hyx
                  calc
                    y = (y - x - u) + (x + u) := by abel
                    _ = x + u := by rw [h0, zero_add]
                simp [hyx, hne]
            rw [hcongr, Finset.sum_ite_eq']
            simp
          simpa only [sum_e_dot] using hy.symm
    _ = ∑ ξ : V p n,
          (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, f x * e p (-dot ξ x)) *
          star (((p : ℂ) ^ n)⁻¹ * ∑ y : V p n, f y * e p (-dot ξ y)) *
          e p (-dot ξ u) := by
          have hswap :
              ∑ x : V p n, ∑ y : V p n,
                f x * star (f y) * ∑ ξ : V p n, e p (dot (y - x - u) ξ) =
              ∑ ξ : V p n, ∑ x : V p n, ∑ y : V p n,
                f x * star (f y) * e p (dot (y - x - u) ξ) := by
            calc
              ∑ x : V p n, ∑ y : V p n,
                  f x * star (f y) * ∑ ξ : V p n, e p (dot (y - x - u) ξ)
                  = ∑ x : V p n, ∑ y : V p n, ∑ ξ : V p n,
                      f x * star (f y) * e p (dot (y - x - u) ξ) := by
                    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                    rw [Finset.mul_sum]
              _ = ∑ x : V p n, ∑ ξ : V p n, ∑ y : V p n,
                    f x * star (f y) * e p (dot (y - x - u) ξ) := by
                    refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = ∑ ξ : V p n, ∑ x : V p n, ∑ y : V p n,
                    f x * star (f y) * e p (dot (y - x - u) ξ) := Finset.sum_comm
          rw [hswap, Finset.mul_sum]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [star_mul', hstar_inv, star_sum]
          have hinner : ∑ y : V p n, star (f y * e p (-dot ξ y)) =
              ∑ y : V p n, star (f y) * e p (dot ξ y) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [star_mul', ← e_neg, neg_neg]
          rw [hinner]
          have hprod :
              ∑ x : V p n, ∑ y : V p n, f x * star (f y) * e p (dot (y - x - u) ξ) =
                (∑ x : V p n, f x * e p (-dot ξ x)) *
                (∑ y : V p n, star (f y) * e p (dot ξ y)) *
                e p (-dot ξ u) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hd : dot (y - x - u) ξ = dot ξ y + (-dot ξ x) + (-dot ξ u) := by
              rw [dot_comm, dot_sub_right, dot_sub_right]
              ring
            rw [hd, e_add, e_add]
            ring
          rw [hprod]
          ring

lemma avgR_norm_sq_trigPoly (c : V p n → ℝ) :
    avgR (fun u => ‖∑ ξ : V p n, (c ξ : ℂ) * e p (-dot ξ u)‖ ^ 2) =
      ∑ ξ : V p n, (c ξ) ^ 2 := by
  have hcomplex :
      avgC (fun u =>
        (∑ ξ : V p n, (c ξ : ℂ) * e p (-dot ξ u)) *
        star (∑ η : V p n, (c η : ℂ) * e p (-dot η u))) =
      ∑ ξ : V p n, ((c ξ : ℂ) * (c ξ : ℂ)) := by
    simp only [avgC]
    calc
      ((p : ℂ) ^ n)⁻¹ * ∑ u : V p n,
          (∑ ξ : V p n, (c ξ : ℂ) * e p (-dot ξ u)) *
          star (∑ η : V p n, (c η : ℂ) * e p (-dot η u))
          = ((p : ℂ) ^ n)⁻¹ * ∑ u : V p n, ∑ ξ : V p n, ∑ η : V p n,
              (c ξ : ℂ) * (c η : ℂ) * e p (dot (η - ξ) u) := by
            congr 1
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun η _ => ?_
            rw [star_mul', ← e_neg, neg_neg, Complex.star_def, Complex.conj_ofReal]
            have hd : dot (η - ξ) u = dot η u + (-dot ξ u) := by
              rw [dot_sub_left]; ring
            rw [hd, e_add]
            ring
      _ = ((p : ℂ) ^ n)⁻¹ * ∑ ξ : V p n, ∑ η : V p n,
            (c ξ : ℂ) * (c η : ℂ) * ∑ u : V p n, e p (dot (η - ξ) u) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun η _ => ?_
            rw [Finset.mul_sum]
      _ = ((p : ℂ) ^ n)⁻¹ * ∑ ξ : V p n, (c ξ : ℂ) * (c ξ : ℂ) * (p : ℂ) ^ n := by
            congr 1
            refine Finset.sum_congr rfl fun ξ _ => ?_
            have hη :
                ∑ η : V p n, (c ξ : ℂ) * (c η : ℂ) * (if η - ξ = 0 then (p : ℂ) ^ n else 0) =
                  (c ξ : ℂ) * (c ξ : ℂ) * (p : ℂ) ^ n := by
              have hcongr :
                  ∑ η : V p n, (c ξ : ℂ) * (c η : ℂ) * (if η - ξ = 0 then (p : ℂ) ^ n else 0) =
                    ∑ η : V p n, if η = ξ then (c ξ : ℂ) * (c η : ℂ) * (p : ℂ) ^ n else 0 := by
                refine Finset.sum_congr rfl fun η _ => ?_
                by_cases hηξ : η = ξ
                · subst hηξ; simp
                · have hne : η - ξ ≠ 0 := sub_ne_zero.mpr hηξ
                  simp [hηξ, hne]
              rw [hcongr, Finset.sum_ite_eq']
              simp
            simpa only [sum_e_dot] using hη
      _ = ∑ ξ : V p n, (c ξ : ℂ) * (c ξ : ℂ) := by
            rw [← Finset.sum_mul]
            have hp0 : ((p : ℂ) ^ n) ≠ 0 := p_pow_ne_zero_C
            field_simp [hp0]
  have hre := congrArg Complex.re hcomplex
  rw [avgC_re, Complex.re_sum] at hre
  have hlhs :
      avgR (fun u =>
        ((∑ ξ : V p n, (c ξ : ℂ) * e p (-dot ξ u)) *
         star (∑ η : V p n, (c η : ℂ) * e p (-dot η u))).re) =
      avgR (fun u => ‖∑ ξ : V p n, (c ξ : ℂ) * e p (-dot ξ u)‖ ^ 2) := by
    congr 1
    ext u
    rw [show star (∑ η : V p n, (c η : ℂ) * e p (-dot η u)) =
        (starRingEnd ℂ) (∑ η : V p n, (c η : ℂ) * e p (-dot η u)) from rfl,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hrhs : ∑ ξ : V p n, ((c ξ : ℂ) * (c ξ : ℂ)).re = ∑ ξ : V p n, (c ξ) ^ 2 := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp [sq]
  linarith

lemma gowersU_two_eq_sum_fhat_pow4 (f : V p n → ℂ) :
    gowersU 2 f = ∑ ξ : V p n, ‖fhat f ξ‖ ^ 4 := by
  rw [gowersU_two]
  simp_rw [avgC_deriv_eq_sum_fhat]
  rw [avgR_norm_sq_trigPoly]
  refine Finset.sum_congr rfl fun ξ _ => by ring

lemma totalDegree_sum_le {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) (ZMod p)) (d : ℕ)
    (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact hg a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hg i (Finset.mem_insert_of_mem hi)

lemma totalDegree_prod_le {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) (ZMod p)) :
    (∏ i ∈ s, g i).totalDegree ≤ ∑ i ∈ s, (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ih _)

def linearPoly (ξ : V p n) : MvPolynomial (Fin n) (ZMod p) :=
  ∑ i : Fin n, MvPolynomial.C (ξ i) * MvPolynomial.X i

lemma eval_linearPoly (ξ x : V p n) :
    MvPolynomial.eval x (linearPoly ξ) = dot ξ x := by
  simp [linearPoly, dot, map_sum]

lemma totalDegree_linearPoly_le (ξ : V p n) :
    (linearPoly ξ).totalDegree ≤ 1 := by
  refine totalDegree_sum_le _ _ 1 fun i _ => ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

lemma stability_deg1 (f : V p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ε : ℝ) (hU : 1 - ε ≤ gowersU 2 f) :
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 1 ∧
      1 - ε ≤ ‖avgC (fun x => f x * e p (-MvPolynomial.eval x ψ))‖ := by
  by_cases hε : 1 ≤ ε
  · refine ⟨0, by simp, ?_⟩
    have hnonneg : 0 ≤ ‖avgC (fun x => f x * e p (-MvPolynomial.eval x (0 : MvPolynomial (Fin n) (ZMod p))))‖ :=
      norm_nonneg _
    linarith
  · push Not at hε
    obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V p n))
      (fun ξ => ‖fhat f ξ‖) Finset.univ_nonempty
    have hsum4 : ∑ ξ : V p n, ‖fhat f ξ‖ ^ 4 ≤ ‖fhat f ξ₀‖ ^ 2 * ∑ ξ : V p n, ‖fhat f ξ‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ξ _ => ?_
      have hle : ‖fhat f ξ‖ ^ 2 ≤ ‖fhat f ξ₀‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hmax ξ (Finset.mem_univ _)) 2
      have hsq : 0 ≤ ‖fhat f ξ‖ ^ 2 := sq_nonneg _
      nlinarith
    have hparseval : ∑ ξ : V p n, ‖fhat f ξ‖ ^ 2 ≤ 1 := by
      rw [parseval]
      exact avgR_sq_le_one hf
    have hU2 : 1 - ε ≤ ‖fhat f ξ₀‖ ^ 2 := by
      rw [gowersU_two_eq_sum_fhat_pow4] at hU
      have h0 : 0 ≤ ‖fhat f ξ₀‖ ^ 2 := sq_nonneg _
      nlinarith
    have hle1 : ‖fhat f ξ₀‖ ≤ 1 := by
      calc
        ‖fhat f ξ₀‖ ≤ avgR (fun x => ‖f x * e p (-dot ξ₀ x)‖) := norm_avgC_le _
        _ ≤ avgR (p := p) (n := n) (fun _ => (1 : ℝ)) := by
          refine avgR_mono fun x => ?_
          simp only [norm_mul, norm_e, mul_one]
          exact hf x
        _ = 1 := avgR_const 1
    have hge : 1 - ε ≤ ‖fhat f ξ₀‖ := by
      have h0 : 0 ≤ ‖fhat f ξ₀‖ := norm_nonneg _
      nlinarith
    refine ⟨linearPoly ξ₀, totalDegree_linearPoly_le ξ₀, ?_⟩
    simpa only [fhat, eval_linearPoly] using hge

end FourierAndDeg1

section PolyAndSeparation

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def IsPolyDeg (d : ℕ) (φ : V p n → ZMod p) : Prop :=
  ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ d ∧ ∀ x, φ x = MvPolynomial.eval x P

lemma isPolyDeg_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {φ : V p n → ZMod p} (h : IsPolyDeg d₁ φ) :
    IsPolyDeg d₂ φ := by
  rcases h with ⟨P, hP, hev⟩
  exact ⟨P, le_trans hP hd, hev⟩

lemma isPolyDeg_const (d : ℕ) (c : ZMod p) : IsPolyDeg d (fun _ : V p n => c) :=
  ⟨MvPolynomial.C c, by simp, fun _ => by simp⟩

lemma isPolyDeg_add {d : ℕ} {φ₁ φ₂ : V p n → ZMod p}
    (h₁ : IsPolyDeg d φ₁) (h₂ : IsPolyDeg d φ₂) :
    IsPolyDeg d (fun x => φ₁ x + φ₂ x) := by
  rcases h₁ with ⟨P₁, hP₁, he₁⟩
  rcases h₂ with ⟨P₂, hP₂, he₂⟩
  refine ⟨P₁ + P₂, le_trans (MvPolynomial.totalDegree_add P₁ P₂) (max_le hP₁ hP₂), fun x => ?_⟩
  simp [he₁, he₂]

lemma isPolyDeg_sub {d : ℕ} {φ₁ φ₂ : V p n → ZMod p}
    (h₁ : IsPolyDeg d φ₁) (h₂ : IsPolyDeg d φ₂) :
    IsPolyDeg d (fun x => φ₁ x - φ₂ x) := by
  rcases h₁ with ⟨P₁, hP₁, he₁⟩
  rcases h₂ with ⟨P₂, hP₂, he₂⟩
  refine ⟨P₁ - P₂, le_trans (MvPolynomial.totalDegree_sub P₁ P₂) (max_le hP₁ hP₂), fun x => ?_⟩
  simp [he₁, he₂]

lemma finsupp_sum_le_one (m : Fin n →₀ ℕ) (hm : m.sum (fun _ k => k) ≤ 1) :
    m = 0 ∨ ∃ i : Fin n, m = Finsupp.single i 1 := by
  by_cases h0 : m = 0
  · exact Or.inl h0
  · right
    have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    rcases hne with ⟨i, hi⟩
    have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : m i ≤ m.sum (fun _ k => k) :=
      Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
    have hmi_eq : m i = 1 := le_antisymm (le_trans hle hm) hmi_pos
    refine ⟨i, ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; rw [Finsupp.single_eq_same, hmi_eq]
    · rw [Finsupp.single_eq_of_ne hji]
      by_contra hmj
      have hj : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
      have hpair : m i + m j ≤ m.sum (fun _ k => k) := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ m.support := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> assumption
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => m k) hsub
          (fun _ _ _ => Nat.zero_le _)
        rw [Finset.sum_pair (Ne.symm hji)] at h2
        exact h2
      have hmj_pos : 1 ≤ m j := Nat.pos_of_ne_zero hmj
      omega

lemma finsupp_sum_le_two (m : Fin n →₀ ℕ) (hm : m.sum (fun _ k => k) ≤ 2) :
    m = 0 ∨ (∃ i : Fin n, m = Finsupp.single i 1) ∨
      ∃ i k : Fin n, m = Finsupp.single i 1 + Finsupp.single k 1 := by
  by_cases h0 : m = 0
  · exact Or.inl h0
  · have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr h0
    rcases hne with ⟨i, hi⟩
    have hmi_pos : 1 ≤ m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let m' : Fin n →₀ ℕ := m - Finsupp.single i 1
    have hdecomp : m = Finsupp.single i 1 + m' := by
      ext j
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hji
      · subst hji; omega
      · simp
    have hsum_eq : m.sum (fun _ k => k) = 1 + m'.sum (fun _ k => k) := by
      conv_lhs => rw [hdecomp]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl]
    have hm'_le : m'.sum (fun _ k => k) ≤ 1 := by omega
    rcases finsupp_sum_le_one m' hm'_le with h0' | ⟨k, hk⟩
    · right; left; exact ⟨i, by rw [hdecomp, h0', add_zero]⟩
    · right; right; exact ⟨i, k, by rw [hdecomp, hk]⟩

lemma totalDegree_translate_le {d : ℕ} (P : MvPolynomial (Fin n) (ZMod p)) (hP : P.totalDegree ≤ d)
    (h : V p n) :
    (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X i + MvPolynomial.C (h i)) P).totalDegree ≤ d := by
  rw [MvPolynomial.as_sum P, map_sum]
  refine totalDegree_sum_le _ _ d fun m hm => ?_
  have hm_deg : m.sum (fun _ k => k) ≤ d :=
    le_trans (MvPolynomial.le_totalDegree hm) hP
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  have hC : (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X i + MvPolynomial.C (h i))
      (MvPolynomial.C (P.coeff m))).totalDegree = 0 := by
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
  rw [hC, zero_add]
  refine le_trans (totalDegree_prod_le _ _) ?_
  have hprod : ∑ i ∈ m.support,
      (MvPolynomial.aeval (fun j : Fin n => MvPolynomial.X j + MvPolynomial.C (h j))
        ((MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p)) ^ m i)).totalDegree ≤ m.sum (fun _ k => k) := by
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_pow, MvPolynomial.aeval_X]
    refine le_trans (MvPolynomial.totalDegree_pow _ _) ?_
    have hlin : (MvPolynomial.X i + MvPolynomial.C (h i) : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by
      refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
      simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C]
    calc
      m i * (MvPolynomial.X i + MvPolynomial.C (h i)).totalDegree ≤ m i * 1 :=
        Nat.mul_le_mul_left _ hlin
      _ = m i := mul_one _
  exact le_trans hprod hm_deg

lemma eval_aeval_translate (P : MvPolynomial (Fin n) (ZMod p)) (h x : V p n) :
    MvPolynomial.eval x
      (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X i + MvPolynomial.C (h i)) P) =
    MvPolynomial.eval (x + h) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  | add f g ihf ihg =>
    rw [map_add, map_add, map_add, ihf, ihg]
  | mul_X f i ihf =>
    rw [map_mul, map_mul, map_mul, ihf, MvPolynomial.aeval_X, map_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X, Pi.add_apply]

lemma isPolyDeg_translate {d : ℕ} {φ : V p n → ZMod p} (hφ : IsPolyDeg d φ) (h : V p n) :
    IsPolyDeg d (fun x => φ (x + h)) := by
  rcases hφ with ⟨P, hP, hev⟩
  refine ⟨MvPolynomial.aeval (fun i : Fin n => MvPolynomial.X i + MvPolynomial.C (h i)) P,
    totalDegree_translate_le P hP h, fun x => ?_⟩
  dsimp only
  rw [hev, eval_aeval_translate]

lemma eval_monomial_single_add (i k : Fin n) (x : V p n) :
    MvPolynomial.eval x
      (MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single k 1) (1 : ZMod p)) =
    x i * x k := by
  have hm : MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single k 1) (1 : ZMod p) =
      MvPolynomial.X i * MvPolynomial.X k := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hm]
  simp

lemma isPolyDeg_one_diff2 {φ : V p n → ZMod p} (hφ : IsPolyDeg 1 φ) (x y : V p n) :
    φ (x + y) - φ x - φ y + φ 0 = 0 := by
  rcases hφ with ⟨P, hP, hev⟩
  simp_rw [hev]
  rw [MvPolynomial.as_sum P]
  simp only [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_deg : m.sum (fun _ k => k) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hm) hP
  have hcm : MvPolynomial.monomial m (P.coeff m) =
      MvPolynomial.C (P.coeff m) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hcm]
  simp only [map_mul, MvPolynomial.eval_C]
  rcases finsupp_sum_le_one m hm_deg with rfl | ⟨i, rfl⟩
  · simp [MvPolynomial.monomial_zero']
  · have hX : MvPolynomial.monomial (Finsupp.single i 1) (1 : ZMod p) = MvPolynomial.X i := rfl
    rw [hX]
    simp only [MvPolynomial.eval_X, Pi.add_apply, Pi.zero_apply]
    ring

lemma isPolyDeg_two_diff3 {φ : V p n → ZMod p} (hφ : IsPolyDeg 2 φ) (x y z : V p n) :
    φ (x + y + z) - φ (x + y) - φ (x + z) - φ (y + z) + φ x + φ y + φ z - φ 0 = 0 := by
  rcases hφ with ⟨P, hP, hev⟩
  simp_rw [hev]
  rw [MvPolynomial.as_sum P]
  simp only [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hm_deg : m.sum (fun _ k => k) ≤ 2 := le_trans (MvPolynomial.le_totalDegree hm) hP
  have hcm : MvPolynomial.monomial m (P.coeff m) =
      MvPolynomial.C (P.coeff m) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hcm]
  simp only [map_mul, MvPolynomial.eval_C]
  rcases finsupp_sum_le_two m hm_deg with rfl | ⟨i, rfl⟩ | ⟨i, k, rfl⟩
  · simp only [MvPolynomial.monomial_zero', MvPolynomial.eval_C]
    ring
  · have hX : MvPolynomial.monomial (Finsupp.single i 1) (1 : ZMod p) = MvPolynomial.X i := rfl
    rw [hX]
    simp only [MvPolynomial.eval_X, Pi.add_apply, Pi.zero_apply]
    ring
  · simp only [eval_monomial_single_add, Pi.add_apply, Pi.zero_apply]
    ring

lemma norm_sq_avgC_e_eq (P : V p n → ZMod p) :
    ‖avgC (fun x => e p (P x))‖ ^ 2 =
      avgR (fun y => (e p (P y - P 0) * avgC (fun x => e p (P (x + y) - P x - P y + P 0))).re) := by
  have hcomplex :
      avgC (fun x => e p (P x)) * star (avgC (fun x => e p (P x))) =
        avgC (fun y => e p (P y - P 0) * avgC (fun x => e p (P (x + y) - P x - P y + P 0))) := by
    simp only [avgC]
    have hstar_inv : star (((p : ℂ) ^ n)⁻¹) = ((p : ℂ) ^ n)⁻¹ := by simp
    rw [star_mul', hstar_inv, star_sum]
    have hmul_sum :
        (∑ z : V p n, e p (P z)) * (∑ x : V p n, star (e p (P x))) =
          ∑ x : V p n, ∑ z : V p n, e p (P z - P x) := by
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by rw [e_sub]
    have hstep1 :
        (((p : ℂ) ^ n)⁻¹ * ∑ z : V p n, e p (P z)) *
            (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, star (e p (P x))) =
          ((p : ℂ) ^ n)⁻¹ * (((p : ℂ) ^ n)⁻¹ *
            ∑ x : V p n, ∑ z : V p n, e p (P z - P x)) := by
      rw [← hmul_sum]
      ring
    have hstep2 :
        ∑ x : V p n, ∑ z : V p n, e p (P z - P x) =
          ∑ x : V p n, ∑ y : V p n, e p (P (x + y) - P x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm
    have hstep3 :
        ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, ∑ y : V p n, e p (P (x + y) - P x) =
          ∑ y : V p n, e p (P y - P 0) *
            (((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, e p (P (x + y) - P x - P y + P 0)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hinner :
          ∑ x : V p n, e p (P (x + y) - P x) =
            e p (P y - P 0) * ∑ x : V p n, e p (P (x + y) - P x - P y + P 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← e_add]
        congr 1
        ring
      rw [hinner]
      ring
    rw [hstep1, hstep2, hstep3]
  have hre := congrArg Complex.re hcomplex
  rw [avgC_re] at hre
  have hlhs : (avgC (fun x => e p (P x)) * star (avgC (fun x => e p (P x)))).re =
      ‖avgC (fun x => e p (P x))‖ ^ 2 := by
    rw [show star (avgC (fun x => e p (P x))) =
        (starRingEnd ℂ) (avgC (fun x => e p (P x))) from rfl,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  linarith

lemma norm_sq_avgC_e_poly2_le {P : V p n → ZMod p} (hP : IsPolyDeg 2 P)
    (hnc : ¬ ∀ x, P x = P 0) :
    ‖avgC (fun x => e p (P x))‖ ^ 2 ≤ (p : ℝ)⁻¹ := by
  let B : V p n → V p n → ZMod p := fun x y => P (x + y) - P x - P y + P 0
  have hB_add_left : ∀ x z y, B (x + z) y = B x y + B z y := fun x z y => by
    have h3 := isPolyDeg_two_diff3 hP x z y
    simp only [B]
    linear_combination h3
  have hB_zero_left : ∀ y, B 0 y = 0 := fun y => by
    simp [B]
  have hB_add_right : ∀ x y z, B x (y + z) = B x y + B x z := fun x y z => by
    have h3 := isPolyDeg_two_diff3 hP x y z
    have hcomm : x + (y + z) = x + y + z := by abel
    simp only [B, hcomm]
    linear_combination h3
  have hB_zero_right : ∀ x, B x 0 = 0 := fun x => by
    simp [B]
  by_cases hB0 : ∀ x y, B x y = 0
  · let L : V p n →+ ZMod p :=
      { toFun := fun x => P x - P 0
        map_zero' := by simp
        map_add' := fun x y => by
          have h0 := hB0 x y
          simp only [B] at h0
          linear_combination h0 }
    have hL : L ≠ 0 := by
      intro h0
      apply hnc
      intro x
      have hx : L x = 0 := by rw [h0]; rfl
      exact sub_eq_zero.mp hx
    have havg0 : avgC (fun x => e p (P x)) = 0 := by
      have hrew : (fun x => e p (P x)) = fun x => e p (P 0) * e p (L x) := by
        ext x
        simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← e_add, add_sub_cancel]
      rw [hrew, avgC_mul_left, avgC, sum_e_addHom hL, mul_zero, mul_zero]
    rw [havg0, norm_zero, zero_pow two_ne_zero]
    exact inv_nonneg.mpr (le_of_lt (p_pos (p := p)))
  · push Not at hB0
    rcases hB0 with ⟨x₀, y₀, hxy₀⟩
    rw [norm_sq_avgC_e_eq P]
    change avgR (fun y => (e p (P y - P 0) * avgC (fun x => e p (B x y))).re) ≤ (p : ℝ)⁻¹
    let K : Finset (V p n) := Finset.univ.filter (fun y => ∀ x, B x y = 0)
    have hterm_le : ∀ y : V p n,
        (e p (P y - P 0) * avgC (fun x => e p (B x y))).re ≤ if y ∈ K then (1 : ℝ) else 0 := by
      intro y
      by_cases hy : y ∈ K
      · simp only [hy, ite_true]
        calc
          (e p (P y - P 0) * avgC (fun x => e p (B x y))).re
              ≤ ‖e p (P y - P 0) * avgC (fun x => e p (B x y))‖ := Complex.re_le_norm _
          _ = ‖avgC (fun x => e p (B x y))‖ := by rw [norm_mul, norm_e, one_mul]
          _ ≤ avgR (fun x => ‖e p (B x y)‖) := norm_avgC_le _
          _ = 1 := by simp only [norm_e, avgR_const]
      · simp only [hy, ite_false]
        have hnotall : ¬ ∀ x, B x y = 0 := by
          simpa [K] using hy
        let Ly : V p n →+ ZMod p :=
          { toFun := fun x => B x y
            map_zero' := hB_zero_left y
            map_add' := fun x z => hB_add_left x z y }
        have hLy : Ly ≠ 0 := by
          intro h0
          apply hnotall
          intro x
          have hx : Ly x = 0 := by rw [h0]; rfl
          exact hx
        have h0 : avgC (fun x => e p (B x y)) = 0 := by
          change ((p : ℂ) ^ n)⁻¹ * ∑ x : V p n, e p (Ly x) = 0
          rw [sum_e_addHom hLy, mul_zero]
        rw [h0, mul_zero, Complex.zero_re]
    have hcard_le : p * K.card ≤ p ^ n := by
      let φmap : ZMod p × {y : V p n // y ∈ K} → V p n := fun q => q.1 • y₀ + q.2.1
      have hinj : Function.Injective φmap := by
        intro q₁ q₂ hq
        let Lx₀ : V p n →+ ZMod p :=
          { toFun := fun y => B x₀ y
            map_zero' := hB_zero_right x₀
            map_add' := fun y z => hB_add_right x₀ y z }
        have hB1 : Lx₀ q₁.2.1 = 0 := (Finset.mem_filter.mp q₁.2.2).2 x₀
        have hB2 : Lx₀ q₂.2.1 = 0 := (Finset.mem_filter.mp q₂.2.2).2 x₀
        have happ : Lx₀ (q₁.1 • y₀ + q₁.2.1) = Lx₀ (q₂.1 • y₀ + q₂.2.1) := congrArg Lx₀ hq
        rw [map_add, map_add, addHom_smul, addHom_smul, hB1, hB2, add_zero, add_zero] at happ
        have hq1 : q₁.1 = q₂.1 := mul_right_cancel₀ hxy₀ happ
        have hq2 : q₁.2.1 = q₂.2.1 := by
          have hq' : q₁.1 • y₀ + q₁.2.1 = q₁.1 • y₀ + q₂.2.1 := by
            simpa [φmap, hq1] using hq
          exact add_left_cancel hq'
        exact Prod.ext hq1 (Subtype.ext hq2)
      have hcard := Fintype.card_le_of_injective φmap hinj
      simpa [Fintype.card_prod, ZMod.card, card_V] using hcard
    calc
      avgR (fun y => (e p (P y - P 0) * avgC (fun x => e p (B x y))).re)
          ≤ avgR (fun y => if y ∈ K then (1 : ℝ) else 0) := avgR_mono hterm_le
      _ = ((p : ℝ) ^ n)⁻¹ * (K.card : ℝ) := by
            simp [avgR]
      _ ≤ (p : ℝ)⁻¹ := by
            have hN : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos
            have hp : (0 : ℝ) < (p : ℝ) := p_pos
            have hcardR : (p : ℝ) * (K.card : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast hcard_le
            rw [← div_eq_inv_mul, div_le_iff₀ hN]
            have hmul : (p : ℝ) * (K.card : ℝ) ≤ (p : ℝ) * ((p : ℝ)⁻¹ * (p : ℝ) ^ n) := by
              rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp), one_mul]
              exact hcardR
            exact le_of_mul_le_mul_left hmul hp

lemma phase_separation (hp5 : 5 ≤ p) {P : V p n → ZMod p} (hP : IsPolyDeg 2 P)
    (hnc : ¬ ∀ x, P x = P 0) {μ : ℂ} (hμ : ‖μ‖ = 1) :
    1 < avgR (fun x => ‖e p (P x) - μ‖ ^ 2) := by
  have hsq : ‖avgC (fun x => e p (P x))‖ ^ 2 ≤ (p : ℝ)⁻¹ :=
    norm_sq_avgC_e_poly2_le hP hnc
  have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hinv : (p : ℝ)⁻¹ ≤ (1 / 5 : ℝ) := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hp5R
  have hlt : ‖avgC (fun x => e p (P x))‖ < (1 / 2 : ℝ) := by
    have h0 : 0 ≤ ‖avgC (fun x => e p (P x))‖ := norm_nonneg _
    nlinarith
  have hexp :
      avgR (fun x => ‖e p (P x) - μ‖ ^ 2) =
        2 - 2 * (avgC (fun x => e p (P x)) * star μ).re := by
    have hpt : ∀ x, ‖e p (P x) - μ‖ ^ 2 = 2 - 2 * (e p (P x) * star μ).re := fun x => by
      rw [complex_norm_sub_sq, norm_e, hμ]
      ring
    simp_rw [hpt]
    rw [avgR_sub, avgR_const, avgR_mul_left]
    congr 2
    rw [← avgC_re]
    congr 1
    simp only [avgC, ← Finset.sum_mul]
    ring
  have hre : (avgC (fun x => e p (P x)) * star μ).re ≤ ‖avgC (fun x => e p (P x))‖ := by
    calc
      (avgC (fun x => e p (P x)) * star μ).re
          ≤ ‖avgC (fun x => e p (P x)) * star μ‖ := Complex.re_le_norm _
      _ = ‖avgC (fun x => e p (P x))‖ := by rw [norm_mul, norm_star, hμ, mul_one]
  linarith

end PolyAndSeparation

section CocycleAndIntegration

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def shift0 (h : V p n) (φ : V p n → ZMod p) : V p n → ZMod p :=
  fun x => φ (x + h) - φ h

lemma shift0_zero_eval (h : V p n) (φ : V p n → ZMod p) : shift0 h φ 0 = 0 := by
  simp [shift0]

lemma shift0_add_fn (h : V p n) (φ₁ φ₂ : V p n → ZMod p) (x : V p n) :
    shift0 h (fun y => φ₁ y + φ₂ y) x = shift0 h φ₁ x + shift0 h φ₂ x := by
  simp only [shift0]
  ring

lemma shift0_shift0 (h₁ h₂ : V p n) (φ : V p n → ZMod p) (x : V p n) :
    shift0 h₁ (shift0 h₂ φ) x = shift0 (h₁ + h₂) φ x := by
  simp only [shift0]
  have h1 : x + h₁ + h₂ = x + (h₁ + h₂) := by abel
  rw [h1]
  ring

lemma shift0_isPolyDeg {d : ℕ} (h : V p n) {φ : V p n → ZMod p} (hφ : IsPolyDeg d φ) :
    IsPolyDeg d (shift0 h φ) :=
  isPolyDeg_sub (isPolyDeg_translate hφ h) (isPolyDeg_const d (φ h))

lemma exists_mem_four_shifts {A : Finset (V p n)}
    (hA : 4 * Aᶜ.card < Fintype.card (V p n))
    (e₁ e₂ e₃ e₄ : V p n ≃ V p n) :
    ∃ v : V p n, e₁ v ∈ A ∧ e₂ v ∈ A ∧ e₃ v ∈ A ∧ e₄ v ∈ A := by
  let B₁ := Aᶜ.map e₁.symm.toEmbedding
  let B₂ := Aᶜ.map e₂.symm.toEmbedding
  let B₃ := Aᶜ.map e₃.symm.toEmbedding
  let B₄ := Aᶜ.map e₄.symm.toEmbedding
  let U := ((B₁ ∪ B₂) ∪ B₃) ∪ B₄
  have hU_lt : U.card < (Finset.univ : Finset (V p n)).card := by
    have h1 : U.card ≤ B₁.card + B₂.card + B₃.card + B₄.card := by
      dsimp only [U]
      have hu1 := Finset.card_union_le ((B₁ ∪ B₂) ∪ B₃) B₄
      have hu2 := Finset.card_union_le (B₁ ∪ B₂) B₃
      have hu3 := Finset.card_union_le B₁ B₂
      omega
    have hc1 : B₁.card = Aᶜ.card := Finset.card_map _
    have hc2 : B₂.card = Aᶜ.card := Finset.card_map _
    have hc3 : B₃.card = Aᶜ.card := Finset.card_map _
    have hc4 : B₄.card = Aᶜ.card := Finset.card_map _
    rw [Finset.card_univ]
    omega
  have hne : (Finset.univ \ U).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (V p n)) ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  rcases hne with ⟨v, hv⟩
  have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
  have hmem : ∀ (eqv : V p n ≃ V p n), v ∉ Aᶜ.map eqv.symm.toEmbedding → eqv v ∈ A := by
    intro eqv hnot
    by_contra hnotin
    apply hnot
    rw [Finset.mem_map]
    refine ⟨eqv v, Finset.mem_compl.mpr hnotin, ?_⟩
    simp
  refine ⟨v,
    hmem e₁ (fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))),
    hmem e₂ (fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))),
    hmem e₃ (fun h => hvU (Finset.mem_union_left _ (Finset.mem_union_right _ h))),
    hmem e₄ (fun h => hvU (Finset.mem_union_right _ h))⟩

lemma cocycle_extension {d : ℕ} {A : Finset (V p n)}
    (hA : 4 * Aᶜ.card < Fintype.card (V p n))
    (φ : V p n → V p n → ZMod p)
    (hφ0 : ∀ h ∈ A, φ h 0 = 0)
    (hφdeg : ∀ h ∈ A, IsPolyDeg d (φ h))
    (hcoc : ∀ h k, h ∈ A → k ∈ A → h + k ∈ A → ∀ x, φ h x + shift0 h (φ k) x = φ (h + k) x) :
    ∃ Φ : V p n → V p n → ZMod p,
      (∀ h ∈ A, Φ h = φ h) ∧
      (∀ h, Φ h 0 = 0) ∧
      (∀ h, IsPolyDeg d (Φ h)) ∧
      (∀ h₁ h₂ x, Φ h₁ x + shift0 h₁ (Φ h₂) x = Φ (h₁ + h₂) x) := by
  have hex_split : ∀ h : V p n, ∃ a : V p n, a ∈ A ∧ h - a ∈ A := fun h => by
    obtain ⟨v, hv1, hv2, _, _⟩ := exists_mem_four_shifts hA
      (Equiv.refl _) (Equiv.subLeft h) (Equiv.refl _) (Equiv.refl _)
    exact ⟨v, hv1, hv2⟩
  have hwell : ∀ (h a₁ a₂ : V p n), a₁ ∈ A → h - a₁ ∈ A → a₂ ∈ A → h - a₂ ∈ A →
      ∀ x, φ a₁ x + shift0 a₁ (φ (h - a₁)) x = φ a₂ x + shift0 a₂ (φ (h - a₂)) x := by
    intro h a₁ a₂ ha₁ hb₁ ha₂ hb₂ x
    obtain ⟨v, hv, hhv, hd₁, hd₂⟩ := exists_mem_four_shifts hA
      (Equiv.refl _) (Equiv.subLeft h) (Equiv.subLeft a₁) (Equiv.subLeft a₂)
    have hbridge : ∀ (a : V p n), a ∈ A → h - a ∈ A → a - v ∈ A →
        φ a x + shift0 a (φ (h - a)) x = φ v x + shift0 v (φ (h - v)) x := by
      intro a ha hb hd
      have h1 : v + (a - v) = a := by abel
      have h2 : (a - v) + (h - a) = h - v := by abel
      have heq1 : ∀ y, φ v y + shift0 v (φ (a - v)) y = φ a y := fun y => by
        simpa [h1] using hcoc v (a - v) hv hd (by rwa [h1]) y
      have heq2 : ∀ y, φ (a - v) y + shift0 (a - v) (φ (h - a)) y = φ (h - v) y := fun y => by
        simpa [h2] using hcoc (a - v) (h - a) hd hb (by rwa [h2]) y
      have hshift : shift0 v (φ (h - v)) x =
          shift0 v (φ (a - v)) x + shift0 a (φ (h - a)) x := by
        have hfun : φ (h - v) = fun y => φ (a - v) y + shift0 (a - v) (φ (h - a)) y := by
          ext y; exact (heq2 y).symm
        rw [hfun, shift0_add_fn, shift0_shift0, h1]
      rw [hshift, ← add_assoc, heq1 x]
    rw [hbridge a₁ ha₁ hb₁ hd₁, hbridge a₂ ha₂ hb₂ hd₂]
  let pick : V p n → V p n := fun h => Classical.choose (hex_split h)
  have hpick1 : ∀ h, pick h ∈ A := fun h => (Classical.choose_spec (hex_split h)).1
  have hpick2 : ∀ h, h - pick h ∈ A := fun h => (Classical.choose_spec (hex_split h)).2
  let Φ : V p n → V p n → ZMod p := fun h x => φ (pick h) x + shift0 (pick h) (φ (h - pick h)) x
  have hΦ_eq : ∀ h a, a ∈ A → h - a ∈ A → ∀ x, Φ h x = φ a x + shift0 a (φ (h - a)) x :=
    fun h a ha hb x => hwell h (pick h) a (hpick1 h) (hpick2 h) ha hb x
  have hΦ_A : ∀ h ∈ A, Φ h = φ h := by
    intro h hh
    ext x
    have hsum : pick h + (h - pick h) = h := by abel
    simpa [Φ, hsum] using hcoc (pick h) (h - pick h) (hpick1 h) (hpick2 h) (by rwa [hsum]) x
  have hΦ0 : ∀ h, Φ h 0 = 0 := fun h => by
    simp [Φ, hφ0 (pick h) (hpick1 h), shift0_zero_eval]
  have hΦdeg : ∀ h, IsPolyDeg d (Φ h) := fun h =>
    isPolyDeg_add (hφdeg (pick h) (hpick1 h))
      (shift0_isPolyDeg (pick h) (hφdeg (h - pick h) (hpick2 h)))
  have hΦ_A_coc : ∀ a ∈ A, ∀ h x, Φ a x + shift0 a (Φ h) x = Φ (a + h) x := by
    intro a ha h x
    obtain ⟨v, hv, hhv, hav, _⟩ := exists_mem_four_shifts hA
      (Equiv.refl _) (Equiv.subLeft h) (Equiv.addLeft a) (Equiv.refl _)
    have hsub : a + h - (a + v) = h - v := by abel
    have hΦh : Φ h = fun y => φ v y + shift0 v (φ (h - v)) y := by
      ext y; exact hΦ_eq h v hv hhv y
    have hΦah : Φ (a + h) x = φ (a + v) x + shift0 (a + v) (φ (h - v)) x := by
      simpa [hsub] using hΦ_eq (a + h) (a + v) hav (by rwa [hsub]) x
    rw [hΦ_A a ha, hΦh, shift0_add_fn, shift0_shift0, ← add_assoc, hcoc a v ha hv hav x, hΦah]
  have hΦ_coc : ∀ h₁ h₂ x, Φ h₁ x + shift0 h₁ (Φ h₂) x = Φ (h₁ + h₂) x := by
    intro h₁ h₂ x
    obtain ⟨a, ha, hb⟩ := hex_split h₁
    set b := h₁ - a
    have hab : a + b = h₁ := by simp [b]
    have h1 : Φ (a + (b + h₂)) x = Φ a x + shift0 a (Φ (b + h₂)) x :=
      (hΦ_A_coc a ha (b + h₂) x).symm
    have h2 : Φ (b + h₂) = fun y => Φ b y + shift0 b (Φ h₂) y := by
      ext y; exact (hΦ_A_coc b hb h₂ y).symm
    have h3 : Φ h₁ x = Φ a x + shift0 a (Φ b) x := by
      rw [← hab]; exact (hΦ_A_coc a ha b x).symm
    calc
      Φ h₁ x + shift0 h₁ (Φ h₂) x
          = (Φ a x + shift0 a (Φ b) x) + shift0 (a + b) (Φ h₂) x := by rw [h3, hab]
      _ = Φ a x + (shift0 a (Φ b) x + shift0 a (shift0 b (Φ h₂)) x) := by
            rw [shift0_shift0]; ring
      _ = Φ a x + shift0 a (Φ (b + h₂)) x := by
            rw [h2]
            congr 1
            exact (shift0_add_fn a (Φ b) (shift0 b (Φ h₂)) x).symm
      _ = Φ (a + (b + h₂)) x := h1.symm
      _ = Φ (h₁ + h₂) x := by rw [← add_assoc, hab]
  exact ⟨Φ, hΦ_A, hΦ0, hΦdeg, hΦ_coc⟩

lemma two_ne_zero_zmod (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

lemma six_ne_zero_zmod (hp5 : 5 ≤ p) : (6 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using h)
  have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have hprime : p.Prime := Fact.out
  have hcases : p = 5 ∨ p = 6 := by omega
  rcases hcases with rfl | rfl
  · exact absurd hdvd (by decide)
  · exact absurd hprime (by decide)

lemma biadditive_to_poly2 (B : V p n → V p n → ZMod p)
    (hBl : ∀ x y z, B (x + y) z = B x z + B y z)
    (hBr : ∀ x y z, B x (y + z) = B x y + B x z) (c : ZMod p) :
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 2 ∧
      ∀ x, MvPolynomial.eval x P = c * B x x := by
  let P : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, ∑ j : Fin n,
      MvPolynomial.C (c * B (Pi.single i 1) (Pi.single j 1)) *
        (MvPolynomial.X i * MvPolynomial.X j)
  refine ⟨P, ?_, ?_⟩
  · refine totalDegree_sum_le _ _ 2 fun i _ => ?_
    refine totalDegree_sum_le _ _ 2 fun j _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    refine le_trans (Nat.add_le_add (le_of_eq (MvPolynomial.totalDegree_C _))
      (MvPolynomial.totalDegree_mul _ _)) ?_
    simp [MvPolynomial.totalDegree_X]
  · intro x
    have hBl0 : ∀ z, B 0 z = 0 := fun z => by
      have h := hBl 0 0 z; rw [zero_add] at h
      exact (add_left_cancel (a := B 0 z) (by simpa using h.symm)).symm
    have hBr0 : ∀ z, B z 0 = 0 := fun z => by
      have h := hBr z 0 0; rw [zero_add] at h
      exact (add_left_cancel (a := B z 0) (by simpa using h.symm)).symm
    let Bleft : V p n → (V p n →+ ZMod p) := fun z =>
      { toFun := fun y => B y z, map_zero' := hBl0 z, map_add' := fun a b => hBl a b z }
    let Bright : V p n → (V p n →+ ZMod p) := fun z =>
      { toFun := fun y => B z y, map_zero' := hBr0 z, map_add' := fun a b => hBr z a b }
    have hexpand : B x x =
        ∑ i : Fin n, ∑ j : Fin n, x i * x j * B (Pi.single i 1) (Pi.single j 1) := by
      conv_lhs => rw [vec_eq_sum_single x]
      change Bleft (∑ j : Fin n, x j • Pi.single j 1) (∑ i : Fin n, x i • Pi.single i 1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [addHom_smul]
      change x i * Bright (Pi.single i 1) (∑ j : Fin n, x j • Pi.single j 1) = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [addHom_smul]
      change x i * (x j * B (Pi.single i 1) (Pi.single j 1)) = _
      ring
    rw [hexpand, Finset.mul_sum]
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

lemma triadditive_to_poly3 (Q : V p n → V p n → V p n → ZMod p)
    (hQ1 : ∀ a b y z, Q (a + b) y z = Q a y z + Q b y z)
    (hQ2 : ∀ x a b z, Q x (a + b) z = Q x a z + Q x b z)
    (hQ3 : ∀ x y a b, Q x y (a + b) = Q x y a + Q x y b) (c : ZMod p) :
    ∃ P : MvPolynomial (Fin n) (ZMod p), P.totalDegree ≤ 3 ∧
      ∀ x, MvPolynomial.eval x P = c * Q x x x := by
  let P : MvPolynomial (Fin n) (ZMod p) :=
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      MvPolynomial.C (c * Q (Pi.single i 1) (Pi.single j 1) (Pi.single k 1)) *
        (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k)
  refine ⟨P, ?_, ?_⟩
  · refine totalDegree_sum_le _ _ 3 fun i _ => ?_
    refine totalDegree_sum_le _ _ 3 fun j _ => ?_
    refine totalDegree_sum_le _ _ 3 fun k _ => ?_
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    refine le_trans (Nat.add_le_add (le_of_eq (MvPolynomial.totalDegree_C _))
      (MvPolynomial.totalDegree_mul _ _)) ?_
    refine le_trans (Nat.add_le_add_left (Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) le_rfl) _) ?_
    simp [MvPolynomial.totalDegree_X]
  · intro x
    have hQ10 : ∀ y z, Q 0 y z = 0 := fun y z => by
      have h := hQ1 0 0 y z; rw [zero_add] at h
      exact (add_left_cancel (a := Q 0 y z) (by simpa using h.symm)).symm
    have hQ20 : ∀ x z, Q x 0 z = 0 := fun x z => by
      have h := hQ2 x 0 0 z; rw [zero_add] at h
      exact (add_left_cancel (a := Q x 0 z) (by simpa using h.symm)).symm
    have hQ30 : ∀ x y, Q x y 0 = 0 := fun x y => by
      have h := hQ3 x y 0 0; rw [zero_add] at h
      exact (add_left_cancel (a := Q x y 0) (by simpa using h.symm)).symm
    let Q1 : V p n → V p n → (V p n →+ ZMod p) := fun y z =>
      { toFun := fun a => Q a y z, map_zero' := hQ10 y z, map_add' := fun a b => hQ1 a b y z }
    let Q2 : V p n → V p n → (V p n →+ ZMod p) := fun a z =>
      { toFun := fun b => Q a b z, map_zero' := hQ20 a z, map_add' := fun b₁ b₂ => hQ2 a b₁ b₂ z }
    let Q3 : V p n → V p n → (V p n →+ ZMod p) := fun a b =>
      { toFun := fun z => Q a b z, map_zero' := hQ30 a b, map_add' := fun z₁ z₂ => hQ3 a b z₁ z₂ }
    have hexpand : Q x x x =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          x i * x j * x k * Q (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) := by
      conv_lhs => rw [vec_eq_sum_single x]
      change Q1 (∑ j : Fin n, x j • Pi.single j 1) (∑ k : Fin n, x k • Pi.single k 1)
        (∑ i : Fin n, x i • Pi.single i 1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [addHom_smul]
      change x i * Q2 (Pi.single i 1) (∑ k : Fin n, x k • Pi.single k 1)
        (∑ j : Fin n, x j • Pi.single j 1) = _
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [addHom_smul]
      change x i * (x j * Q3 (Pi.single i 1) (Pi.single j 1) (∑ k : Fin n, x k • Pi.single k 1)) = _
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [addHom_smul]
      change x i * (x j * (x k * Q (Pi.single i 1) (Pi.single j 1) (Pi.single k 1))) = _
      ring
    rw [hexpand, Finset.mul_sum]
    simp only [P, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

lemma cocycle_structure (hp5 : 5 ≤ p) (j : ℕ) (hj2 : 2 ≤ j) (hj3 : j ≤ 3)
    (Φ : V p n → V p n → ZMod p)
    (hΦ0 : ∀ h, Φ h 0 = 0)
    (hΦdeg : ∀ h, IsPolyDeg (j - 1) (Φ h))
    (hΦcoc : ∀ h₁ h₂ x, Φ h₁ x + shift0 h₁ (Φ h₂) x = Φ (h₁ + h₂) x) :
    ∃ (Q : V p n → V p n → V p n → ZMod p) (B : V p n → V p n → ZMod p),
      (j = 2 → ∀ h x y, Q h x y = 0) ∧
      (∀ a b x y, Q (a + b) x y = Q a x y + Q b x y) ∧
      (∀ h a b y, Q h (a + b) y = Q h a y + Q h b y) ∧
      (∀ h x a b, Q h x (a + b) = Q h x a + Q h x b) ∧
      (∀ h x y, Q h x y = Q h y x) ∧
      (∀ h x y, Q h x y = Q y x h) ∧
      (∀ a b x, B (a + b) x = B a x + B b x) ∧
      (∀ h a b, B h (a + b) = B h a + B h b) ∧
      (∀ h x, Φ h x = (2 : ZMod p)⁻¹ * Q h x x + (2 : ZMod p)⁻¹ * Q h h x + B h x) ∧
      (∀ h k x, (Φ h x - Φ h (x + k)) - (Φ k x - Φ k (x + h)) = B k h - B h k) := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  have hΦdeg2 : ∀ h, IsPolyDeg 2 (Φ h) := fun h => isPolyDeg_mono (by omega) (hΦdeg h)
  let Q : V p n → V p n → V p n → ZMod p := fun h x y => Φ h (x + y) - Φ h x - Φ h y
  let L : V p n → V p n → ZMod p := fun h x => Φ h x - (2 : ZMod p)⁻¹ * Q h x x
  let B : V p n → V p n → ZMod p := fun h x => L h x - (2 : ZMod p)⁻¹ * Q h h x
  have hQj2 : j = 2 → ∀ h x y, Q h x y = 0 := by
    intro hj h x y
    have h1 : IsPolyDeg 1 (Φ h) := by simpa [hj] using hΦdeg h
    have hd := isPolyDeg_one_diff2 h1 x y
    rw [hΦ0 h, add_zero] at hd
    exact hd
  have hQ_sym23 : ∀ h x y, Q h x y = Q h y x := fun h x y => by
    simp only [Q, add_comm x y]; ring
  have hQ_add2 : ∀ h a b y, Q h (a + b) y = Q h a y + Q h b y := fun h a b y => by
    have h3 := isPolyDeg_two_diff3 (hΦdeg2 h) a b y
    rw [hΦ0 h, sub_zero] at h3
    simp only [Q]
    linear_combination h3
  have hQ_add3 : ∀ h x a b, Q h x (a + b) = Q h x a + Q h x b := fun h x a b => by
    rw [hQ_sym23 h x (a + b), hQ_add2 h a b x, hQ_sym23 h a x, hQ_sym23 h b x]
  have hL_add2 : ∀ h a b, L h (a + b) = L h a + L h b := fun h a b => by
    have hQab : Q h (a + b) (a + b) = Q h a a + 2 * Q h a b + Q h b b := by
      rw [hQ_add2, hQ_add3, hQ_add3, hQ_sym23 h b a]
      ring
    simp only [L, hQab]
    have hdef : Φ h (a + b) = Φ h a + Φ h b + Q h a b := by simp only [Q]; ring
    rw [hdef]
    linear_combination -(Q h a b) * h2mul
  have hshift_eq : ∀ h₁ h₂ x,
      shift0 h₁ (Φ h₂) x = (2 : ZMod p)⁻¹ * Q h₂ x x + Q h₂ x h₁ + L h₂ x := by
    intro h₁ h₂ x
    have hΦ2 : ∀ y, Φ h₂ y = (2 : ZMod p)⁻¹ * Q h₂ y y + L h₂ y := fun y => by simp only [L]; ring
    have hQxh : Q h₂ (x + h₁) (x + h₁) = Q h₂ x x + 2 * Q h₂ x h₁ + Q h₂ h₁ h₁ := by
      rw [hQ_add2, hQ_add3, hQ_add3, hQ_sym23 h₂ h₁ x]
      ring
    simp only [shift0, hΦ2 (x + h₁), hΦ2 h₁, hQxh, hL_add2 h₂ x h₁]
    linear_combination (Q h₂ x h₁) * h2mul
  have hQ_add1 : ∀ h₁ h₂ x y, Q (h₁ + h₂) x y = Q h₁ x y + Q h₂ x y := by
    intro h₁ h₂ x y
    have hc1 := hΦcoc h₁ h₂ (x + y)
    have hc2 := hΦcoc h₁ h₂ x
    have hc3 := hΦcoc h₁ h₂ y
    rw [hshift_eq] at hc1 hc2 hc3
    have hQxy : Q h₂ (x + y) (x + y) = Q h₂ x x + 2 * Q h₂ x y + Q h₂ y y := by
      rw [hQ_add2, hQ_add3, hQ_add3, hQ_sym23 h₂ y x]
      ring
    simp only [Q, ← hc1, ← hc2, ← hc3, hQxy, hQ_add2 h₂ x y h₁, hL_add2 h₂ x y]
    linear_combination (Q h₂ x y) * h2mul
  have hL_coc : ∀ h₁ h₂ x, L (h₁ + h₂) x = L h₁ x + L h₂ x + Q h₂ x h₁ := by
    intro h₁ h₂ x
    have hc := hΦcoc h₁ h₂ x
    rw [hshift_eq] at hc
    simp only [L, ← hc, hQ_add1 h₁ h₂ x x]
    ring
  have hQ_sym13 : ∀ h x y, Q h x y = Q y x h := by
    intro h x y
    have h1 := hL_coc h y x
    have h2 := hL_coc y h x
    rw [add_comm y h] at h2
    have hdiff : L h x + L y x + Q y x h = L h x + L y x + Q h x y := by
      rw [← h1, h2, add_comm (L y x) (L h x)]
    exact (add_left_cancel hdiff).symm
  have hB_add1 : ∀ a b x, B (a + b) x = B a x + B b x := by
    intro a b x
    have hQab : Q (a + b) (a + b) x = Q a a x + 2 * Q a b x + Q b b x := by
      rw [hQ_add1, hQ_add2, hQ_add2]
      have hsym : Q b a x = Q a b x := by
        rw [hQ_sym13 b a x, hQ_sym23 x a b, ← hQ_sym13 a b x]
      rw [hsym]
      ring
    have hsym2 : Q b x a = Q a b x := by
      rw [hQ_sym13 b x a, hQ_sym23 a x b]
    simp only [B, hL_coc a b x, hQab, hsym2]
    linear_combination -(Q a b x) * h2mul
  have hB_add2 : ∀ h a b, B h (a + b) = B h a + B h b := fun h a b => by
    simp only [B, hL_add2 h a b, hQ_add3 h h a b]
    ring
  have hΦ_form : ∀ h x, Φ h x = (2 : ZMod p)⁻¹ * Q h x x + (2 : ZMod p)⁻¹ * Q h h x + B h x :=
    fun h x => by simp only [B, L]; ring
  have hcomm : ∀ h k x, (Φ h x - Φ h (x + k)) - (Φ k x - Φ k (x + h)) = B k h - B h k := by
    intro h k x
    have hQhxk : Q h (x + k) (x + k) = Q h x x + 2 * Q h x k + Q h k k := by
      rw [hQ_add2, hQ_add3, hQ_add3, hQ_sym23 h k x]; ring
    have hQkxh : Q k (x + h) (x + h) = Q k x x + 2 * Q k x h + Q k h h := by
      rw [hQ_add2, hQ_add3, hQ_add3, hQ_sym23 k h x]; ring
    have hs1 : Q h x k = Q k x h := hQ_sym13 h x k
    have hs2 : Q h k k = Q k k h := hQ_sym13 h k k
    have hs3 : Q h h k = Q k h h := hQ_sym13 h h k
    have hs4 : Q k h h = Q k h h := rfl
    simp only [hΦ_form, hQhxk, hQkxh, hQ_add3, hB_add2, hs1, hs2, hs3]
    ring
  exact ⟨Q, B, hQj2, hQ_add1, hQ_add2, hQ_add3, hQ_sym23, hQ_sym13, hB_add1, hB_add2, hΦ_form, hcomm⟩

lemma cocycle_integrate (hp5 : 5 ≤ p) (j : ℕ) (hj2 : 2 ≤ j) (hj3 : j ≤ 3)
    (Φ : V p n → V p n → ZMod p)
    (Q : V p n → V p n → V p n → ZMod p)
    (B : V p n → V p n → ZMod p)
    (hQj2 : j = 2 → ∀ h x y, Q h x y = 0)
    (hQ1 : ∀ a b x y, Q (a + b) x y = Q a x y + Q b x y)
    (hQ2 : ∀ h a b y, Q h (a + b) y = Q h a y + Q h b y)
    (hQ3 : ∀ h x a b, Q h x (a + b) = Q h x a + Q h x b)
    (hQsym23 : ∀ h x y, Q h x y = Q h y x)
    (hQsym13 : ∀ h x y, Q h x y = Q y x h)
    (hB1 : ∀ a b x, B (a + b) x = B a x + B b x)
    (hB2 : ∀ h a b, B h (a + b) = B h a + B h b)
    (hBsym : ∀ h k, B h k = B k h)
    (hΦform : ∀ h x, Φ h x = (2 : ZMod p)⁻¹ * Q h x x + (2 : ZMod p)⁻¹ * Q h h x + B h x) :
    ∃ P₀ : MvPolynomial (Fin n) (ZMod p), P₀.totalDegree ≤ j ∧
      ∀ h x, MvPolynomial.eval x P₀ - MvPolynomial.eval (x + h) P₀ + MvPolynomial.eval h P₀ =
        Φ h x := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h6 : (6 : ZMod p) ≠ 0 := six_ne_zero_zmod hp5
  have h2mul : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
  have h6mul : (6 : ZMod p) * (6 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h6
  have h6_to_2 : (3 : ZMod p) * (6 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ h2
    calc
      (2 : ZMod p) * ((3 : ZMod p) * (6 : ZMod p)⁻¹) = (6 : ZMod p) * (6 : ZMod p)⁻¹ := by ring
      _ = 1 := h6mul
      _ = (2 : ZMod p) * (2 : ZMod p)⁻¹ := h2mul.symm
  obtain ⟨PB, hPBdeg, hPBev⟩ := biadditive_to_poly2 B hB1 hB2 (-(2 : ZMod p)⁻¹)
  have hBdiff : ∀ h x,
      (-(2 : ZMod p)⁻¹ * B x x) - (-(2 : ZMod p)⁻¹ * B (x + h) (x + h)) +
        (-(2 : ZMod p)⁻¹ * B h h) = B h x := by
    intro h x
    rw [hB1, hB2, hB2, hBsym x h]
    linear_combination (B h x) * h2mul
  by_cases hj : j = 2
  · refine ⟨PB, by omega, fun h x => ?_⟩
    rw [hPBev, hPBev, hPBev, hBdiff, hΦform, hQj2 hj, hQj2 hj]
    ring
  · have hj3eq : j = 3 := by omega
    obtain ⟨PQ, hPQdeg, hPQev⟩ := triadditive_to_poly3 Q hQ1 hQ2 hQ3 (-(6 : ZMod p)⁻¹)
    refine ⟨PQ + PB, by
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · omega
      · omega, fun h x => ?_⟩
    simp only [map_add, hPQev, hPBev]
    have hQdiff :
        (-(6 : ZMod p)⁻¹ * Q x x x) - (-(6 : ZMod p)⁻¹ * Q (x + h) (x + h) (x + h)) +
          (-(6 : ZMod p)⁻¹ * Q h h h) =
        (2 : ZMod p)⁻¹ * Q h x x + (2 : ZMod p)⁻¹ * Q h h x := by
      have hexp : Q (x + h) (x + h) (x + h) =
          Q x x x + 3 * Q h x x + 3 * Q h h x + Q h h h := by
        rw [hQ1, hQ2, hQ2, hQ3, hQ3, hQ3, hQ3]
        have hs1 : Q x x h = Q h x x := hQsym13 x x h
        have hs2 : Q x h x = Q h x x := by rw [hQsym23 x h x, hs1]
        have hs3 : Q x h h = Q h h x := hQsym13 x h h
        have hs4 : Q h x h = Q h h x := hQsym23 h x h
        rw [hs1, hs2, hs3, hs4]
        ring
      rw [hexp]
      linear_combination (Q h x x + Q h h x) * h6_to_2
    rw [hΦform]
    linear_combination hQdiff + hBdiff h x

end CocycleAndIntegration

section MainInduction

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma cocycle_L2_bound (f : V p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (g : V p n → V p n → ℂ) (hg_norm : ∀ h x, ‖g h x‖ = 1)
    (d : V p n → ℝ) (hL2 : ∀ h, avgR (fun x => ‖deriv h f x - g h x‖ ^ 2) ≤ 2 * d h)
    (ε : ℝ) (hf_sq_err : avgR (fun x => 1 - ‖f x‖ ^ 2) ≤ ε) (h k : V p n) :
    avgR (fun x => ‖g h x * g k (x + h) - g (h + k) x‖ ^ 2) ≤
      8 * d h + 8 * d k + 8 * d (h + k) + 4 * ε := by
  have hpt : ∀ x,
      ‖g h x * g k (x + h) - g (h + k) x‖ ^ 2 ≤
        4 * (‖deriv h f x - g h x‖ ^ 2 +
             ‖deriv k f (x + h) - g k (x + h)‖ ^ 2 +
             (1 - ‖f (x + h)‖ ^ 2) +
             ‖deriv (h + k) f x - g (h + k) x‖ ^ 2) := by
    intro x
    have htri : ‖g h x * g k (x + h) - g (h + k) x‖ ≤
        ‖deriv h f x - g h x‖ + ‖deriv k f (x + h) - g k (x + h)‖ +
          (1 - ‖f (x + h)‖ ^ 2) + ‖deriv (h + k) f x - g (h + k) x‖ := by
      have hid : g h x * g k (x + h) - g (h + k) x =
          (g h x - deriv h f x) * g k (x + h) +
          deriv h f x * (g k (x + h) - deriv k f (x + h)) +
          (deriv h f x * deriv k f (x + h) - deriv (h + k) f x) +
          (deriv (h + k) f x - g (h + k) x) := by ring
      rw [hid]
      have ht1 : ‖(g h x - deriv h f x) * g k (x + h)‖ = ‖deriv h f x - g h x‖ := by
        rw [norm_mul, hg_norm, mul_one, norm_sub_rev]
      have ht2 : ‖deriv h f x * (g k (x + h) - deriv k f (x + h))‖ ≤
          ‖deriv k f (x + h) - g k (x + h)‖ := by
        rw [norm_mul, norm_sub_rev]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_deriv_le_one hf h x)
      have ht3 : ‖deriv h f x * deriv k f (x + h) - deriv (h + k) f x‖ ≤
          1 - ‖f (x + h)‖ ^ 2 := by
        have hmid : deriv h f x * deriv k f (x + h) - deriv (h + k) f x =
            (((‖f (x + h)‖ ^ 2 - 1 : ℝ) : ℂ)) * (f x * star (f (x + h + k))) := by
          simp only [deriv]
          have hxhk : x + (h + k) = x + h + k := by abel
          rw [hxhk]
          have hconj : f (x + h) * star (f (x + h)) = ((‖f (x + h)‖ : ℂ) ^ 2) := by
            rw [show star (f (x + h)) = (starRingEnd ℂ) (f (x + h)) from rfl,
              Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast
            rfl
          push_cast
          linear_combination (f x * star (f (x + h + k))) * hconj
        rw [hmid, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hf1 : ‖f (x + h)‖ ^ 2 ≤ 1 := by
          have h0 := norm_nonneg (f (x + h))
          have h1 := hf (x + h)
          nlinarith
        rw [abs_of_nonpos (by linarith), neg_sub]
        have hfxk : ‖f x * star (f (x + h + k))‖ ≤ 1 := by
          rw [norm_mul, norm_star]
          calc
            ‖f x‖ * ‖f (x + h + k)‖ ≤ 1 * 1 :=
              mul_le_mul (hf x) (hf (x + h + k)) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        exact mul_le_of_le_one_right (by linarith) hfxk
      have hn1 := norm_add_le
        ((g h x - deriv h f x) * g k (x + h) +
          deriv h f x * (g k (x + h) - deriv k f (x + h)) +
          (deriv h f x * deriv k f (x + h) - deriv (h + k) f x))
        (deriv (h + k) f x - g (h + k) x)
      have hn2 := norm_add_le
        ((g h x - deriv h f x) * g k (x + h) +
          deriv h f x * (g k (x + h) - deriv k f (x + h)))
        (deriv h f x * deriv k f (x + h) - deriv (h + k) f x)
      have hn3 := norm_add_le
        ((g h x - deriv h f x) * g k (x + h))
        (deriv h f x * (g k (x + h) - deriv k f (x + h)))
      linarith
    have hsq1 : ‖g h x * g k (x + h) - g (h + k) x‖ ^ 2 ≤
        (‖deriv h f x - g h x‖ + ‖deriv k f (x + h) - g k (x + h)‖ +
          (1 - ‖f (x + h)‖ ^ 2) + ‖deriv (h + k) f x - g (h + k) x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := sum4_sq_le ‖deriv h f x - g h x‖ ‖deriv k f (x + h) - g k (x + h)‖
      (1 - ‖f (x + h)‖ ^ 2) ‖deriv (h + k) f x - g (h + k) x‖
    have h1f_le : (1 - ‖f (x + h)‖ ^ 2) ^ 2 ≤ 1 - ‖f (x + h)‖ ^ 2 := by
      have h0 : 0 ≤ ‖f (x + h)‖ ^ 2 := sq_nonneg _
      have h1 : ‖f (x + h)‖ ^ 2 ≤ 1 := by
        have h' := hf (x + h); have h'' := norm_nonneg (f (x + h)); nlinarith
      nlinarith
    linarith
  calc
    avgR (fun x => ‖g h x * g k (x + h) - g (h + k) x‖ ^ 2)
        ≤ avgR (fun x => 4 * (‖deriv h f x - g h x‖ ^ 2 +
            ‖deriv k f (x + h) - g k (x + h)‖ ^ 2 +
            (1 - ‖f (x + h)‖ ^ 2) +
            ‖deriv (h + k) f x - g (h + k) x‖ ^ 2)) := avgR_mono hpt
    _ = 4 * (avgR (fun x => ‖deriv h f x - g h x‖ ^ 2) +
             avgR (fun x => ‖deriv k f (x + h) - g k (x + h)‖ ^ 2) +
             avgR (fun x => 1 - ‖f (x + h)‖ ^ 2) +
             avgR (fun x => ‖deriv (h + k) f x - g (h + k) x‖ ^ 2)) := by
          rw [avgR_mul_left, avgR_add, avgR_add, avgR_add]
    _ = 4 * (avgR (fun x => ‖deriv h f x - g h x‖ ^ 2) +
             avgR (fun x => ‖deriv k f x - g k x‖ ^ 2) +
             avgR (fun x => 1 - ‖f x‖ ^ 2) +
             avgR (fun x => ‖deriv (h + k) f x - g (h + k) x‖ ^ 2)) := by
          rw [avgR_translate h (fun x => ‖deriv k f x - g k x‖ ^ 2),
              avgR_translate h (fun x => 1 - ‖f x‖ ^ 2)]
    _ ≤ 4 * (2 * d h + 2 * d k + ε + 2 * d (h + k)) := by
          linarith [hL2 h, hL2 k, hL2 (h + k), hf_sq_err]
    _ = 8 * d h + 8 * d k + 8 * d (h + k) + 4 * ε := by ring

lemma comm_L2_bound (f : V p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (φ : V p n → V p n → ZMod p) (μ : V p n → ℂ) (hμ_norm : ∀ h, ‖μ h‖ = 1)
    (d : V p n → ℝ)
    (hL2 : ∀ h, avgR (fun x => ‖deriv h f x - μ h * e p (φ h x)‖ ^ 2) ≤ 2 * d h)
    (h k : V p n) (c : ZMod p)
    (halg : ∀ x, (φ h x - φ h (x + k)) - (φ k x - φ k (x + h)) = c) :
    ‖e p c - 1‖ ^ 2 ≤ 16 * d h + 16 * d k := by
  let g : V p n → V p n → ℂ := fun u x => μ u * e p (φ u x)
  have hg_norm : ∀ u x, ‖g u x‖ = 1 := fun u x => by simp [g, hμ_norm u, norm_e]
  have hpt : ∀ x, ‖e p c - 1‖ ^ 2 ≤
      4 * (‖deriv h f x - g h x‖ ^ 2 + ‖deriv h f (x + k) - g h (x + k)‖ ^ 2 +
           ‖deriv k f x - g k x‖ ^ 2 + ‖deriv k f (x + h) - g k (x + h)‖ ^ 2) := by
    intro x
    have hnorm_eq : ‖e p c - 1‖ = ‖deriv k (g h) x - deriv h (g k) x‖ := by
      have hdg : ∀ u v y, deriv v (g u) y = e p (φ u y - φ u (y + v)) := fun u v y => by
        simp only [deriv, g, star_mul', ← e_neg]
        have hμu : μ u * star (μ u) = 1 := by
          rw [show star (μ u) = (starRingEnd ℂ) (μ u) from rfl,
            Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm u]
          norm_num
        calc
          μ u * e p (φ u y) * (star (μ u) * e p (-φ u (y + v)))
              = (μ u * star (μ u)) * (e p (φ u y) * e p (-φ u (y + v))) := by ring
          _ = e p (φ u y - φ u (y + v)) := by rw [hμu, one_mul, ← e_add, sub_eq_add_neg]
      rw [hdg h k x, hdg k h x]
      have hfac : e p (φ h x - φ h (x + k)) - e p (φ k x - φ k (x + h)) =
          e p (φ k x - φ k (x + h)) * (e p c - 1) := by
        rw [mul_sub, mul_one, ← e_add, ← halg x]
        congr 1; ring
      rw [hfac, norm_mul, norm_e, one_mul]
    rw [hnorm_eq]
    have htri : ‖deriv k (g h) x - deriv h (g k) x‖ ≤
        ‖deriv h f x - g h x‖ + ‖deriv h f (x + k) - g h (x + k)‖ +
        ‖deriv k f x - g k x‖ + ‖deriv k f (x + h) - g k (x + h)‖ := by
      have hcomm_f : deriv k (deriv h f) x = deriv h (deriv k f) x := by rw [deriv_comm]
      have hstep : ∀ (u : V p n) (a b : V p n → ℂ),
          (∀ y, ‖a y‖ ≤ 1) → (∀ y, ‖b y‖ ≤ 1) →
          ‖deriv u a x - deriv u b x‖ ≤ ‖a x - b x‖ + ‖a (x + u) - b (x + u)‖ := by
        intro u a b ha hb
        have hid : deriv u a x - deriv u b x =
            (a x - b x) * star (a (x + u)) + b x * star (a (x + u) - b (x + u)) := by
          simp only [deriv, star_sub]; ring
        rw [hid]
        have h1 := norm_add_le ((a x - b x) * star (a (x + u)))
          (b x * star (a (x + u) - b (x + u)))
        have h2 : ‖(a x - b x) * star (a (x + u))‖ ≤ ‖a x - b x‖ := by
          rw [norm_mul, norm_star]
          exact mul_le_of_le_one_right (norm_nonneg _) (ha (x + u))
        have h3 : ‖b x * star (a (x + u) - b (x + u))‖ ≤ ‖a (x + u) - b (x + u)‖ := by
          rw [norm_mul, norm_star]
          exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
        linarith
      have hs1 := hstep k (g h) (deriv h f) (fun y => le_of_eq (hg_norm h y))
        (norm_deriv_le_one hf h)
      have hs2 := hstep h (deriv k f) (g k) (norm_deriv_le_one hf k)
        (fun y => le_of_eq (hg_norm k y))
      have hcomb : deriv k (g h) x - deriv h (g k) x =
          (deriv k (g h) x - deriv k (deriv h f) x) +
          (deriv h (deriv k f) x - deriv h (g k) x) := by rw [hcomm_f]; ring
      rw [hcomb]
      have hn := norm_add_le (deriv k (g h) x - deriv k (deriv h f) x)
        (deriv h (deriv k f) x - deriv h (g k) x)
      rw [norm_sub_rev (g h x), norm_sub_rev (g h (x + k))] at hs1
      linarith
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := sum4_sq_le ‖deriv h f x - g h x‖ ‖deriv h f (x + k) - g h (x + k)‖
      ‖deriv k f x - g k x‖ ‖deriv k f (x + h) - g k (x + h)‖
    linarith
  calc
    ‖e p c - 1‖ ^ 2
        = avgR (p := p) (n := n) (fun _ => ‖e p c - 1‖ ^ 2) := (avgR_const _).symm
    _ ≤ avgR (fun x => 4 * (‖deriv h f x - g h x‖ ^ 2 +
          ‖deriv h f (x + k) - g h (x + k)‖ ^ 2 +
          ‖deriv k f x - g k x‖ ^ 2 + ‖deriv k f (x + h) - g k (x + h)‖ ^ 2)) :=
        avgR_mono hpt
    _ = 4 * (avgR (fun x => ‖deriv h f x - g h x‖ ^ 2) +
             avgR (fun x => ‖deriv h f (x + k) - g h (x + k)‖ ^ 2) +
             avgR (fun x => ‖deriv k f x - g k x‖ ^ 2) +
             avgR (fun x => ‖deriv k f (x + h) - g k (x + h)‖ ^ 2)) := by
        rw [avgR_mul_left, avgR_add, avgR_add, avgR_add]
    _ = 4 * (avgR (fun x => ‖deriv h f x - g h x‖ ^ 2) +
             avgR (fun x => ‖deriv h f x - g h x‖ ^ 2) +
             avgR (fun x => ‖deriv k f x - g k x‖ ^ 2) +
             avgR (fun x => ‖deriv k f x - g k x‖ ^ 2)) := by
        rw [avgR_translate k (fun x => ‖deriv h f x - g h x‖ ^ 2),
            avgR_translate h (fun x => ‖deriv k f x - g k x‖ ^ 2)]
    _ ≤ 16 * d h + 16 * d k := by linarith [hL2 h, hL2 k]

lemma twist_U2_bound (f : V p n → ℂ) (P₀ : MvPolynomial (Fin n) (ZMod p))
    (φ : V p n → V p n → ZMod p) (d : V p n → ℝ) (hd_nonneg : ∀ h, 0 ≤ d h)
    (A : Finset (V p n)) (hA_def : ∀ h, h ∈ A ↔ d h ≤ 1 / 40)
    (hdiffA : ∀ h ∈ A, ∀ x, MvPolynomial.eval x P₀ - MvPolynomial.eval (x + h) P₀ +
      MvPolynomial.eval h P₀ = φ h x)
    (hcor : ∀ h, 1 - d h ≤ ‖avgC (fun x => deriv h f x * e p (-φ h x))‖)
    (C ε : ℝ) (hd_avg : avgR d ≤ C * ε) :
    1 - 40 * C * ε ≤ gowersU 2 (fun x => f x * e p (-MvPolynomial.eval x P₀)) := by
  let F : V p n → ℂ := fun x => f x * e p (-MvPolynomial.eval x P₀)
  rw [gowersU_two]
  have hpt : ∀ h : V p n, 1 - 40 * d h ≤ ‖avgC (deriv h F)‖ ^ 2 := by
    intro h
    by_cases hh : h ∈ A
    · have hdh : d h ≤ 1 / 40 := (hA_def h).mp hh
      have hderiv_F : ∀ x, deriv h F x =
          e p (MvPolynomial.eval h P₀) * (deriv h f x * e p (-φ h x)) := fun x => by
        simp only [deriv, F, star_mul', ← e_neg, neg_neg]
        have hdiff := hdiffA h hh x
        have hexp :
            -MvPolynomial.eval x P₀ + MvPolynomial.eval (x + h) P₀ =
              MvPolynomial.eval h P₀ + (-φ h x) := by
          linear_combination -hdiff
        calc
          f x * e p (-MvPolynomial.eval x P₀) *
              (star (f (x + h)) * e p (MvPolynomial.eval (x + h) P₀))
              = f x * star (f (x + h)) *
                  (e p (-MvPolynomial.eval x P₀) * e p (MvPolynomial.eval (x + h) P₀)) := by ring
          _ = f x * star (f (x + h)) *
                  (e p (MvPolynomial.eval h P₀) * e p (-φ h x)) := by
              rw [← e_add, ← e_add, hexp]
          _ = e p (MvPolynomial.eval h P₀) * (f x * star (f (x + h)) * e p (-φ h x)) := by ring
      have hnorm_F : ‖avgC (deriv h F)‖ = ‖avgC (fun x => deriv h f x * e p (-φ h x))‖ := by
        have heq : avgC (deriv h F) =
            e p (MvPolynomial.eval h P₀) * avgC (fun x => deriv h f x * e p (-φ h x)) := by
          rw [← avgC_mul_left]
          exact congrArg avgC (funext fun x => hderiv_F x)
        rw [heq, norm_mul, norm_e, one_mul]
      rw [hnorm_F]
      have hcorh := hcor h
      have hpos : 0 ≤ 1 - d h := by linarith
      have hsq : (1 - d h) ^ 2 ≤ ‖avgC (fun x => deriv h f x * e p (-φ h x))‖ ^ 2 :=
        pow_le_pow_left₀ hpos hcorh 2
      nlinarith [hd_nonneg h]
    · have hgt : 1 / 40 < d h := by
        have hnot : ¬ d h ≤ 1 / 40 := fun hle => hh ((hA_def h).mpr hle)
        linarith
      have h0 : 0 ≤ ‖avgC (deriv h F)‖ ^ 2 := sq_nonneg _
      nlinarith
  calc
    1 - 40 * C * ε ≤ 1 - 40 * avgR d := by linarith
    _ = avgR (fun h => 1 - 40 * d h) := by rw [avgR_sub, avgR_const, avgR_mul_left]
    _ ≤ avgR (fun h => ‖avgC (deriv h F)‖ ^ 2) := avgR_mono hpt

lemma stability_step (hp5 : 5 ≤ p) (j : ℕ) (hj2 : 2 ≤ j) (hj3 : j ≤ 3)
    (C : ℝ) (hC : 1 ≤ C)
    (hIH : ∀ (g : V p n → ℂ), (∀ x, ‖g x‖ ≤ 1) → ∀ η : ℝ, 0 ≤ η →
      1 - η ≤ gowersU j g →
      ∃ φ : MvPolynomial (Fin n) (ZMod p), φ.totalDegree ≤ j - 1 ∧
        1 - C * η ≤ ‖avgC (fun x => g x * e p (-MvPolynomial.eval x φ))‖)
    (f : V p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hU : 1 - ε ≤ gowersU (j + 1) f) :
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ j ∧
      1 - 512 * C * ε ≤ ‖avgC (fun x => f x * e p (-MvPolynomial.eval x ψ))‖ := by
  by_cases hbig : 1 ≤ 512 * C * ε
  · refine ⟨0, by simp, ?_⟩
    have h0 : 0 ≤ ‖avgC (fun x => f x * e p (-MvPolynomial.eval x (0 : MvPolynomial (Fin n) (ZMod p))))‖ :=
      norm_nonneg _
    linarith
  · push Not at hbig
    have hCε_lt : C * ε < 1 / 512 := by linarith
    have hε_lt : ε < 1 / 512 := by nlinarith
    -- Define per-shift error η(h) = 1 - U_j(Δ_h f) and d(h) = C * η(h)
    let η : V p n → ℝ := fun h => 1 - gowersU j (deriv h f)
    have hη_nonneg : ∀ h, 0 ≤ η h := fun h => by
      simp only [η]
      linarith [gowersU_le_one j (by omega) (deriv h f) (norm_deriv_le_one hf h)]
    have hη_avg : avgR η ≤ ε := by
      have h1 : avgR η = 1 - gowersU (j + 1) f := by
        simp only [η, avgR_sub, avgR_const, gowersU_succ]
      linarith
    let d : V p n → ℝ := fun h => C * η h
    have hd_nonneg : ∀ h, 0 ≤ d h := fun h => mul_nonneg (by linarith) (hη_nonneg h)
    have hd_avg : avgR d ≤ C * ε := by
      simp only [d, avgR_mul_left]
      exact mul_le_mul_of_nonneg_left hη_avg (by linarith)
    -- Also 1 - 𝔼 |f|^2 ≤ ε
    have hf_sq_err : avgR (fun x => 1 - ‖f x‖ ^ 2) ≤ ε := by
      rw [avgR_sub, avgR_const]
      linarith [gowersU_le_avgR_sq (j + 1) (by omega) f hf]
    -- Choose optimal phase φ_h (normalized at 0) and unit scalar μ_h for each h
    have hex_phase : ∀ h : V p n,
        ∃ (φ : V p n → ZMod p) (μ : ℂ),
          φ 0 = 0 ∧ IsPolyDeg (j - 1) φ ∧ ‖μ‖ = 1 ∧
          1 - d h ≤ ‖avgC (fun x => deriv h f x * e p (-φ x))‖ ∧
          avgR (fun x => ‖deriv h f x - μ * e p (φ x)‖ ^ 2) ≤ 2 * d h := by
      intro h
      have hUh : 1 - η h ≤ gowersU j (deriv h f) := by simp [η]
      obtain ⟨P, hPdeg, hPcor⟩ := hIH (deriv h f) (norm_deriv_le_one hf h) (η h) (hη_nonneg h) hUh
      let φ : V p n → ZMod p := fun x => MvPolynomial.eval x P - MvPolynomial.eval 0 P
      have hφ0 : φ 0 = 0 := sub_self _
      have hφdeg : IsPolyDeg (j - 1) φ :=
        isPolyDeg_sub ⟨P, hPdeg, fun _ => rfl⟩ (isPolyDeg_const (j - 1) (MvPolynomial.eval 0 P))
      set S : ℂ := avgC (fun x => deriv h f x * e p (-φ x))
      have hS_norm : ‖S‖ = ‖avgC (fun x => deriv h f x * e p (-MvPolynomial.eval x P))‖ := by
        have hSeq : S = e p (MvPolynomial.eval 0 P) *
            avgC (fun x => deriv h f x * e p (-MvPolynomial.eval x P)) := by
          dsimp only [S]
          rw [← avgC_mul_left]
          congr 1; ext x
          simp only [φ]
          have hsub : -(MvPolynomial.eval x P - MvPolynomial.eval 0 P) =
              MvPolynomial.eval 0 P + -MvPolynomial.eval x P := by ring
          rw [hsub, e_add]
          ring
        rw [hSeq, norm_mul, norm_e, one_mul]
      have hScor : 1 - d h ≤ ‖S‖ := by rw [hS_norm]; exact hPcor
      let μ : ℂ := if S = 0 then 1 else S / (‖S‖ : ℂ)
      have hμ_norm : ‖μ‖ = 1 := by
        by_cases hS0 : S = 0
        · simp [μ, hS0]
        · simp only [μ, hS0, ite_false, norm_div, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg S)]
          exact div_self (norm_ne_zero_iff.mpr hS0)
      have hμS_re : (S * star μ).re = ‖S‖ := by
        by_cases hS0 : S = 0
        · simp [μ, hS0]
        · simp only [μ, hS0, ite_false]
          have hstar : star (S / (‖S‖ : ℂ)) = star S / (‖S‖ : ℂ) := by
            rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
          rw [hstar, mul_div_assoc', show star S = (starRingEnd ℂ) S from rfl,
            Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hne : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hS0)
          have hdiv : ((‖S‖ ^ 2 : ℝ) : ℂ) / (‖S‖ : ℂ) = (‖S‖ : ℂ) := by
            push_cast
            field_simp [hne]
          rw [hdiv, Complex.ofReal_re]
      have hL2 : avgR (fun x => ‖deriv h f x - μ * e p (φ x)‖ ^ 2) ≤ 2 * d h := by
        have hpt : ∀ x, ‖deriv h f x - μ * e p (φ x)‖ ^ 2 ≤
            2 - 2 * (deriv h f x * e p (-φ x) * star μ).re := fun x => by
          rw [complex_norm_sub_sq, norm_mul, hμ_norm, norm_e, mul_one, one_pow]
          have hd1 : ‖deriv h f x‖ ^ 2 ≤ 1 := by
            have h0 : 0 ≤ ‖deriv h f x‖ := norm_nonneg _
            have h1 := norm_deriv_le_one hf h x
            nlinarith
          have hstar : deriv h f x * star (μ * e p (φ x)) =
              deriv h f x * e p (-φ x) * star μ := by
            rw [star_mul', ← e_neg]
            ring
          rw [hstar]
          linarith
        calc
          avgR (fun x => ‖deriv h f x - μ * e p (φ x)‖ ^ 2)
              ≤ avgR (fun x => 2 - 2 * (deriv h f x * e p (-φ x) * star μ).re) := avgR_mono hpt
          _ = 2 - 2 * (S * star μ).re := by
                rw [avgR_sub, avgR_const, avgR_mul_left, ← avgC_re]
                congr 2
                simp only [S, avgC, ← Finset.sum_mul]
                ring
          _ = 2 - 2 * ‖S‖ := by rw [hμS_re]
          _ ≤ 2 * d h := by linarith
      exact ⟨φ, μ, hφ0, hφdeg, hμ_norm, hScor, hL2⟩
    choose φ μ hφ0 hφdeg hμ_norm hcor hL2 using hex_phase
    let g : V p n → V p n → ℂ := fun h x => μ h * e p (φ h x)
    have hg_norm : ∀ h x, ‖g h x‖ = 1 := fun h x => by
      simp [g, hμ_norm h, norm_e]
    have hcoc_L2 : ∀ h k : V p n,
        avgR (fun x => ‖g h x * g k (x + h) - g (h + k) x‖ ^ 2) ≤
          8 * d h + 8 * d k + 8 * d (h + k) + 4 * ε := fun h k =>
      cocycle_L2_bound f hf g hg_norm d hL2 ε hf_sq_err h k
    -- Good set A = {h | d h ≤ 1 / 40}
    let A : Finset (V p n) := Finset.univ.filter (fun h => d h ≤ 1 / 40)
    have hAc_bound : (Aᶜ.card : ℝ) / (p : ℝ) ^ n < 40 / 512 := by
      have hmarkov : (1 / 40 : ℝ) * ((Aᶜ.card : ℝ) / (p : ℝ) ^ n) ≤ avgR d := by
        have hpt : ∀ h : V p n, (if h ∈ Aᶜ then (1 / 40 : ℝ) else 0) ≤ d h := fun h => by
          by_cases hh : h ∈ Aᶜ
          · simp only [hh, ite_true]
            have hnot : ¬ d h ≤ 1 / 40 := by
              simpa [A] using Finset.mem_compl.mp hh
            linarith
          · simp only [hh, ite_false]; exact hd_nonneg h
        have havg := avgR_mono hpt
        have hlhs : avgR (fun h => if h ∈ Aᶜ then (1 / 40 : ℝ) else 0) =
            (1 / 40 : ℝ) * ((Aᶜ.card : ℝ) / (p : ℝ) ^ n) := by
          simp only [avgR, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          ring
        linarith
      linarith
    have hA_card : 4 * Aᶜ.card < Fintype.card (V p n) := by
      have hN : (0 : ℝ) < (p : ℝ) ^ n := p_pow_pos
      have hR : (4 : ℝ) * (Aᶜ.card : ℝ) < (p : ℝ) ^ n := by
        have h1 : (Aᶜ.card : ℝ) < (40 / 512 : ℝ) * (p : ℝ) ^ n := (div_lt_iff₀ hN).mp hAc_bound
        nlinarith
      rw [card_V]
      exact_mod_cast hR
    -- Cocycle identity on A
    have hcoc_A : ∀ h k, h ∈ A → k ∈ A → h + k ∈ A →
        ∀ x, φ h x + shift0 h (φ k) x = φ (h + k) x := by
      intro h k hh hk hhk
      have hdh : d h ≤ 1 / 40 := (Finset.mem_filter.mp hh).2
      have hdk : d k ≤ 1 / 40 := (Finset.mem_filter.mp hk).2
      have hdhk : d (h + k) ≤ 1 / 40 := (Finset.mem_filter.mp hhk).2
      let P : V p n → ZMod p := fun x => φ h x + φ k (x + h) - φ (h + k) x
      have hPdeg : IsPolyDeg 2 P :=
        isPolyDeg_mono (by omega)
          (isPolyDeg_sub (isPolyDeg_add (hφdeg h) (isPolyDeg_translate (hφdeg k) h)) (hφdeg (h + k)))
      let μhk : ℂ := μ (h + k) * star (μ h) * star (μ k)
      have hμhk : ‖μhk‖ = 1 := by
        simp [μhk, hμ_norm]
      have hnorm_eq : ∀ x, ‖e p (P x) - μhk‖ = ‖g h x * g k (x + h) - g (h + k) x‖ := by
        intro x
        have hfac : g h x * g k (x + h) - g (h + k) x =
            (μ h * μ k * e p (φ (h + k) x)) * (e p (P x) - μhk) := by
          have hμ1 : μ h * star (μ h) = 1 := by
            rw [show star (μ h) = (starRingEnd ℂ) (μ h) from rfl,
              Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm h]
            norm_num
          have hμ2 : μ k * star (μ k) = 1 := by
            rw [show star (μ k) = (starRingEnd ℂ) (μ k) from rfl,
              Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ_norm k]
            norm_num
          have heP : e p (φ (h + k) x) * e p (P x) = e p (φ h x) * e p (φ k (x + h)) := by
            rw [← e_add, ← e_add]
            congr 1; simp only [P]; ring
          simp only [g, μhk]
          calc
            μ h * e p (φ h x) * (μ k * e p (φ k (x + h))) - μ (h + k) * e p (φ (h + k) x)
                = μ h * μ k * (e p (φ h x) * e p (φ k (x + h))) -
                  (μ h * star (μ h)) * (μ k * star (μ k)) * μ (h + k) * e p (φ (h + k) x) := by
                  rw [hμ1, hμ2]; ring
            _ = μ h * μ k * (e p (φ (h + k) x) * e p (P x)) -
                  (μ h * star (μ h)) * (μ k * star (μ k)) * μ (h + k) * e p (φ (h + k) x) := by
                  rw [← heP]
            _ = μ h * μ k * e p (φ (h + k) x) * (e p (P x) - μ (h + k) * star (μ h) * star (μ k)) := by
                  ring
        rw [hfac, norm_mul, norm_mul, norm_mul, hμ_norm h, hμ_norm k, norm_e]
        simp
      have hle1 : avgR (fun x => ‖e p (P x) - μhk‖ ^ 2) ≤ 1 := by
        simp_rw [hnorm_eq]
        linarith [hcoc_L2 h k]
      have hconst : ∀ x, P x = P 0 := by
        by_contra hnc
        linarith [phase_separation hp5 hPdeg hnc hμhk]
      intro x
      have hx := hconst x
      simp only [P, zero_add, hφ0 h, hφ0 (h + k), zero_add, sub_zero] at hx
      simp only [shift0]
      linear_combination hx
    -- Extend to global exact 1-cocycle Φ
    obtain ⟨Φ, hΦ_A, hΦ0, hΦdeg, hΦcoc⟩ :=
      cocycle_extension hA_card φ (fun h _ => hφ0 h) (fun h _ => hφdeg h) hcoc_A
    -- Extract Q and B structure
    obtain ⟨Q, B, hQj2, hQ1, hQ2, hQ3, hQsym23, hQsym13, hB1, hB2, hΦform, hcomm_alg⟩ :=
      cocycle_structure hp5 j hj2 hj3 Φ hΦ0 hΦdeg hΦcoc
    have hcomm_L2 : ∀ h ∈ A, ∀ k ∈ A,
        ‖e p (B k h - B h k) - 1‖ ^ 2 ≤ 16 * d h + 16 * d k := by
      intro h hh k hk
      refine comm_L2_bound f hf φ μ hμ_norm d hL2 h k (B k h - B h k) fun x => ?_
      rw [← hΦ_A h hh, ← hΦ_A k hk]
      exact hcomm_alg h k x
    -- Deduce B h k = B k h for all h ∈ A, k ∈ V, then all h, k ∈ V
    have hB_sym_A : ∀ h ∈ A, ∀ k : V p n, B h k = B k h := by
      intro h hh
      have hdh : d h ≤ 1 / 40 := (Finset.mem_filter.mp hh).2
      have havg_lt : avgR (fun k => ‖e p (B k h - B h k) - 1‖ ^ 2) < 2 := by
        have hpt : ∀ k : V p n, ‖e p (B k h - B h k) - 1‖ ^ 2 ≤
            16 * d h + 16 * d k + (if k ∈ Aᶜ then (4 : ℝ) else 0) := fun k => by
          by_cases hk : k ∈ A
          · have hk' : k ∉ Aᶜ := by simp [hk]
            simp only [hk', ite_false, add_zero]
            exact hcomm_L2 h hh k hk
          · have hk' : k ∈ Aᶜ := Finset.mem_compl.mpr hk
            simp only [hk', ite_true]
            have hle2 : ‖e p (B k h - B h k) - 1‖ ≤ 2 := by
              calc
                ‖e p (B k h - B h k) - 1‖ ≤ ‖e p (B k h - B h k)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
                _ = 2 := by rw [norm_e, norm_one]; norm_num
            have hle4 : ‖e p (B k h - B h k) - 1‖ ^ 2 ≤ 4 := by
              have h0 := norm_nonneg (e p (B k h - B h k) - 1)
              nlinarith
            linarith [hd_nonneg h, hd_nonneg k]
        have havg_le := avgR_mono hpt
        have hrhs : avgR (fun k => 16 * d h + 16 * d k + (if k ∈ Aᶜ then (4 : ℝ) else 0)) =
            16 * d h + 16 * avgR d + 4 * ((Aᶜ.card : ℝ) / (p : ℝ) ^ n) := by
          rw [avgR_add, avgR_add, avgR_const, avgR_mul_left]
          congr 1
          simp only [avgR, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          ring
        linarith
      have hB0_left : ∀ x, B 0 x = 0 := fun x => by
        have h0 := hB1 0 0 x; rw [zero_add] at h0
        exact (add_left_cancel (a := B 0 x) (by simpa using h0.symm)).symm
      have hB0_right : ∀ x, B x 0 = 0 := fun x => by
        have h0 := hB2 x 0 0; rw [zero_add] at h0
        exact (add_left_cancel (a := B x 0) (by simpa using h0.symm)).symm
      let Lh : V p n →+ ZMod p :=
        { toFun := fun k => B k h - B h k
          map_zero' := by rw [hB0_left, hB0_right, sub_self]
          map_add' := fun a b => by rw [hB1, hB2]; ring }
      have hLh0 : Lh = 0 := by
        by_contra hne
        have hsum0 : avgC (fun k => e p (Lh k)) = 0 := by
          simp only [avgC, sum_e_addHom hne, mul_zero]
        have heq2 : avgR (fun k => ‖e p (B k h - B h k) - 1‖ ^ 2) = 2 := by
          have hpt : ∀ k, ‖e p (B k h - B h k) - 1‖ ^ 2 = 2 - 2 * (e p (Lh k)).re := fun k => by
            rw [complex_norm_sub_sq, norm_e, norm_one]
            simp [Lh]
            ring
          simp_rw [hpt]
          rw [avgR_sub, avgR_const, avgR_mul_left, ← avgC_re, hsum0, Complex.zero_re]
          ring
        linarith
      intro k
      have hk : Lh k = 0 := by rw [hLh0]; rfl
      exact (sub_eq_zero.mp hk).symm
    have hBsym : ∀ h k : V p n, B h k = B k h := by
      intro h k
      obtain ⟨v, hv1, hv2, _, _⟩ := exists_mem_four_shifts hA_card
        (Equiv.refl _) (Equiv.subLeft h) (Equiv.refl _) (Equiv.refl _)
      have hsplit : v + (h - v) = h := by abel
      rw [← hsplit, hB1, hB2, hB_sym_A v hv1 k, hB_sym_A (h - v) hv2 k]
    -- Integrate Φ into polynomial P₀ of degree ≤ j
    obtain ⟨P₀, hP₀deg, hP₀diff⟩ :=
      cocycle_integrate hp5 j hj2 hj3 Φ Q B hQj2 hQ1 hQ2 hQ3 hQsym23 hQsym13 hB1 hB2 hBsym hΦform
    -- Twist f by e(-P₀) and apply degree-1 Parseval
    let F : V p n → ℂ := fun x => f x * e p (-MvPolynomial.eval x P₀)
    have hF_norm : ∀ x, ‖F x‖ ≤ 1 := fun x => by
      simp only [F, norm_mul, norm_e, mul_one]
      exact hf x
    have hU2_F : 1 - 40 * C * ε ≤ gowersU 2 F :=
      twist_U2_bound f P₀ φ d hd_nonneg A (fun h => by simp [A])
        (fun h hh x => by rw [← hΦ_A h hh]; exact hP₀diff h x) hcor C ε hd_avg
    obtain ⟨ℓ, hℓdeg, hℓcor⟩ := stability_deg1 F hF_norm (40 * C * ε) hU2_F
    refine ⟨P₀ + ℓ, le_trans (MvPolynomial.totalDegree_add _ _) (max_le hP₀deg (by omega)), ?_⟩
    have heq : avgC (fun x => F x * e p (-MvPolynomial.eval x ℓ)) =
        avgC (fun x => f x * e p (-MvPolynomial.eval x (P₀ + ℓ))) := by
      refine congrArg avgC (funext fun x => ?_)
      simp only [F, map_add, neg_add, e_add]
      ring
    rw [← heq]
    have hCε0 : 0 ≤ C * ε := mul_nonneg (by linarith) hε
    linarith

lemma stability_all (hp5 : 5 ≤ p) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (f : V p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) (hU : 1 - ε ≤ gowersU (j + 1) f) :
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ j ∧
      1 - (512 : ℝ) ^ (j - 1) * ε ≤
        ‖avgC (fun x => f x * e p (-MvPolynomial.eval x ψ))‖ := by
  have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj_cases with rfl | rfl | rfl
  · simpa using stability_deg1 f hf ε hU
  · have hIH1 : ∀ (g : V p n → ℂ), (∀ x, ‖g x‖ ≤ 1) → ∀ η : ℝ, 0 ≤ η →
        1 - η ≤ gowersU 2 g →
        ∃ φ : MvPolynomial (Fin n) (ZMod p), φ.totalDegree ≤ 1 ∧
          1 - (1 : ℝ) * η ≤ ‖avgC (fun x => g x * e p (-MvPolynomial.eval x φ))‖ := by
      intro g hg η _ hUg
      simpa using stability_deg1 g hg η hUg
    simpa using stability_step hp5 2 (by norm_num) (by norm_num) 1 le_rfl hIH1 f hf ε hε hU
  · have hIH1 : ∀ (g : V p n → ℂ), (∀ x, ‖g x‖ ≤ 1) → ∀ η : ℝ, 0 ≤ η →
        1 - η ≤ gowersU 2 g →
        ∃ φ : MvPolynomial (Fin n) (ZMod p), φ.totalDegree ≤ 1 ∧
          1 - (1 : ℝ) * η ≤ ‖avgC (fun x => g x * e p (-MvPolynomial.eval x φ))‖ := by
      intro g hg η _ hUg
      simpa using stability_deg1 g hg η hUg
    have hIH2 : ∀ (g : V p n → ℂ), (∀ x, ‖g x‖ ≤ 1) → ∀ η : ℝ, 0 ≤ η →
        1 - η ≤ gowersU 3 g →
        ∃ φ : MvPolynomial (Fin n) (ZMod p), φ.totalDegree ≤ 2 ∧
          1 - (512 : ℝ) * η ≤ ‖avgC (fun x => g x * e p (-MvPolynomial.eval x φ))‖ := by
      intro g hg η hη hUg
      simpa using stability_step hp5 2 (by norm_num) (by norm_num) 1 le_rfl hIH1 g hg η hη hUg
    have hres := stability_step hp5 3 (by norm_num) (by norm_num) 512 (by norm_num) hIH2 f hf ε hε hU
    simpa [pow_two] using hres

end MainInduction

end

end U4StabilityAux

theorem Conjectures.BenGreen.U4Stability : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let _N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (j+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(j+1) : ℕ) ≤ ((((p : ℂ)^(n))^(j+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (j+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ j ∧
    1 - (512 : ℝ)^(j-1) * (1 - δ^(2^(j+1) : ℕ)) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  classical
  intro p _ hp5 j hj1 hj3 n V N f hf δ hδ0 hδ1 D hU
  set ε : ℝ := 1 - δ ^ (2 ^ (j + 1) : ℕ)
  have hε0 : 0 ≤ ε := by
    simp only [ε]
    have hpow : δ ^ (2 ^ (j + 1) : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hδ0) hδ1
    linarith
  have hU' : 1 - ε ≤ U4StabilityAux.gowersU (j + 1) f := by
    have h1 : 1 - ε = δ ^ (2 ^ (j + 1) : ℕ) := by simp [ε]
    rw [h1]
    exact hU
  exact U4StabilityAux.stability_all hp5 j hj1 hj3 f hf ε hε0 hU'
