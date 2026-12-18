import Mathlib

open scoped BigOperators
open Finset

namespace BenGreenU4Five

noncomputable section

section Helpers

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

private abbrev Vec (p n : ℕ) := Fin n → ZMod p

private def dot (a x : Vec p n) : ZMod p :=
  ∑ i, a i * x i

private def e (z : ZMod p) : ℂ :=
  (ZMod.stdAddChar z : ℂ)

private def W (f : Vec p n → ℂ) (m ξ : Vec p n) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : Vec p n, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))

private def F (f : Vec p n → ℂ) (ξ : Vec p n) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : Vec p n, f x * e (-dot ξ x)

private lemma ite_true_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private lemma ite_false_of {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ : ℂ) ^ 2) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma mul_star_re (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private lemma star_sum_C {ι : Type*} (s : Finset ι) (g : ι → ℂ) :
    star (∑ i ∈ s, g i) = ∑ i ∈ s, star (g i) := by
  simpa only [Complex.star_def] using map_sum (starRingEnd ℂ) g s

omit [Fact p.Prime] in
private lemma star_inv_p_pow : star (((p : ℂ) ^ n)⁻¹) = ((p : ℂ) ^ n)⁻¹ := by
  rw [star_inv₀, star_pow, Complex.star_def, Complex.conj_natCast]

private lemma p_pos : (0 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).pos

private lemma p_ne_zero_C : (p : ℂ) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

private lemma N_pos (p n : ℕ) [Fact p.Prime] : (0 : ℝ) < (p : ℝ) ^ n :=
  pow_pos (p_pos (p := p)) n

private lemma N_ne_zero_C (p n : ℕ) [Fact p.Prime] : ((p : ℂ) ^ n) ≠ 0 :=
  pow_ne_zero n (p_ne_zero_C (p := p))

private lemma two_ne_zero_zmod (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma four_ne_zero_zmod (hp : 5 ≤ p) : (4 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h)
  have hle : p ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma two_nsmul_apply (m : Vec p n) (i : Fin n) : (2 • m) i = 2 * m i := by
  simp [two_mul]

private lemma e_zero : e (p := p) 0 = 1 := by
  simp [e]

private lemma e_add (a b : ZMod p) : e (a + b) = e a * e b := by
  simp [e, AddChar.map_add_eq_mul]

private lemma e_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod p) :
    e (∑ i ∈ s, g i) = ∏ i ∈ s, e (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero]
  | @insert a s ha ih => rw [sum_insert ha, prod_insert ha, e_add, ih]

private lemma norm_e (z : ZMod p) : ‖e z‖ = 1 := by
  rw [e, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

private lemma star_e (z : ZMod p) : star (e z) = e (-z) := by
  rw [e, e, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply]
  rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

private lemma e_one_ne_one : e (p := p) (1 : ZMod p) ≠ 1 := by
  intro h
  have h1 : (1 : ZMod p) = 0 := by
    apply ZMod.injective_stdAddChar
    simpa [e] using h
  exact one_ne_zero h1

private lemma sum_e_mul_zmod (c : ZMod p) :
    ∑ x : ZMod p, e (c * x) = if c = 0 then (p : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp [e_zero, ZMod.card]
  · have hshift : ∑ x : ZMod p, e (c * x) = e (1 : ZMod p) * ∑ x : ZMod p, e (c * x) := by
      rw [mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (-c⁻¹)) _ _ ?_
      intro x
      change e (c * x) = e (1 : ZMod p) * e (c * (x + -c⁻¹))
      rw [← e_add]
      congr 1
      rw [mul_add, mul_neg, mul_inv_cancel₀ hc]
      ring
    have hmul : (1 - e (p := p) (1 : ZMod p)) * ∑ x : ZMod p, e (c * x) = 0 := by
      rw [sub_mul, one_mul, ← hshift, sub_self]
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (sub_eq_zero.mp h1).symm (e_one_ne_one (p := p))
    · exact h2

private lemma dot_comm (a x : Vec p n) : dot a x = dot x a := by
  simp only [dot, mul_comm]

private lemma dot_add_right (a x y : Vec p n) : dot a (x + y) = dot a x + dot a y := by
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

private lemma dot_add_left (a b x : Vec p n) : dot (a + b) x = dot a x + dot b x := by
  rw [dot_comm, dot_add_right, dot_comm, dot_comm x b]

private lemma dot_sub_right (a x y : Vec p n) : dot a (x - y) = dot a x - dot a y := by
  simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib]

private lemma dot_sub_left (a b x : Vec p n) : dot (a - b) x = dot a x - dot b x := by
  rw [dot_comm, dot_sub_right, dot_comm, dot_comm x b]

private lemma dot_neg_right (a x : Vec p n) : dot a (-x) = -dot a x := by
  simp only [dot, Pi.neg_apply, mul_neg, sum_neg_distrib]

private lemma dot_smul_right (c : ZMod p) (a x : Vec p n) : dot a (c • x) = c * dot a x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => by ring

private lemma dot_smul_left (c : ZMod p) (a x : Vec p n) : dot (c • a) x = c * dot a x := by
  rw [dot_comm, dot_smul_right, dot_comm]

private lemma dot_nsmul_right (k : ℕ) (a x : Vec p n) : dot a (k • x) = (k : ZMod p) * dot a x := by
  simp only [dot, Pi.smul_apply, nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => by ring

private lemma dot_nsmul_left (k : ℕ) (a x : Vec p n) : dot (k • a) x = (k : ZMod p) * dot a x := by
  rw [dot_comm, dot_nsmul_right, dot_comm]

private lemma sum_e_dot (a : Vec p n) :
    ∑ x : Vec p n, e (dot a x) = if a = 0 then (p : ℂ) ^ n else 0 := by
  have hprod : ∑ x : Vec p n, e (dot a x) = ∏ i : Fin n, ∑ y : ZMod p, e (a i * y) := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun x _ => e_sum univ (fun i => a i * x i)
  rw [hprod]
  split_ifs with ha
  · subst ha
    simp [e_zero, ZMod.card]
  · have hex : ∃ i : Fin n, a i ≠ 0 := by
      by_contra h
      push Not at h
      exact ha (funext h)
    rcases hex with ⟨i, hi⟩
    refine prod_eq_zero (mem_univ i) ?_
    rw [sum_e_mul_zmod, ite_false_of hi]

private lemma sum_e_two_dot (hp : 5 ≤ p) (a : Vec p n) :
    ∑ x : Vec p n, e (2 * dot a x) = if a = 0 then (p : ℂ) ^ n else 0 := by
  have h1 : ∀ x : Vec p n, 2 * dot a x = dot ((2 : ZMod p) • a) x := fun x =>
    (dot_smul_left (2 : ZMod p) a x).symm
  simp_rw [h1, sum_e_dot]
  have h2 : ((2 : ZMod p) • a = 0) ↔ (a = 0) := by
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      exact (mul_eq_zero.mp hi).resolve_left (two_ne_zero_zmod hp)
    · rintro rfl; simp
  simp only [h2]

private def symp (a b : Vec p n × Vec p n) : ZMod p :=
  dot a.2 b.1 - dot b.2 a.1

private lemma symp_self (a : Vec p n × Vec p n) : symp a a = 0 := by
  simp [symp]

private lemma symp_sub_left (a b c : Vec p n × Vec p n) :
    symp (a - b) c = symp a c - symp b c := by
  simp only [symp, Prod.fst_sub, Prod.snd_sub, dot_sub_left, dot_sub_right]
  ring

private lemma symp_sub_right (a b c : Vec p n × Vec p n) :
    symp a (b - c) = symp a b - symp a c := by
  simp only [symp, Prod.fst_sub, Prod.snd_sub, dot_sub_left, dot_sub_right]
  ring

private lemma sum_e_neg_four_symp (hp : 5 ≤ p) (z₁ z₂ : Vec p n × Vec p n) :
    ∑ w : Vec p n × Vec p n, e (-4 * symp (z₁ - z₂) w) =
      if z₁ = z₂ then ((p : ℂ) ^ n) ^ 2 else 0 := by
  have hsplit : ∀ w : Vec p n × Vec p n,
      e (-4 * symp (z₁ - z₂) w) =
        e (dot ((-4 : ZMod p) • (z₁.2 - z₂.2)) w.1) *
        e (dot ((4 : ZMod p) • (z₁.1 - z₂.1)) w.2) := by
    intro w
    rw [← e_add]
    congr 1
    simp only [symp, Prod.fst_sub, Prod.snd_sub, dot_smul_left]
    rw [dot_comm w.2 (z₁.1 - z₂.1)]
    ring
  simp_rw [hsplit]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum]
  simp_rw [sum_e_dot]
  have h4 : (4 : ZMod p) ≠ 0 := four_ne_zero_zmod hp
  have hn4 : (-4 : ZMod p) ≠ 0 := neg_ne_zero.mpr h4
  have hcond1 : ((-4 : ZMod p) • (z₁.2 - z₂.2) = 0) ↔ z₁.2 = z₂.2 := by
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hn4)
    · intro h; simp [h]
  have hcond2 : ((4 : ZMod p) • (z₁.1 - z₂.1) = 0) ↔ z₁.1 = z₂.1 := by
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi
      exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left h4)
    · intro h; simp [h]
  simp only [hcond1, hcond2]
  by_cases h : z₁ = z₂
  · subst h; simp [sq]
  · rw [ite_false_of h]
    by_cases h1 : z₁.1 = z₂.1
    · have h2 : z₁.2 ≠ z₂.2 := fun h2 => h (Prod.ext h1 h2)
      rw [ite_false_of h2, zero_mul]
    · rw [ite_false_of h1, mul_zero]

/-! ### Inner product, `L^2` norm, Fourier Parseval, and Wigner properties -/

private def innerV (g h : Vec p n → ℂ) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ * ∑ x : Vec p n, g x * star (h x)

private def l2Sq (g : Vec p n → ℂ) : ℝ :=
  ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖g x‖ ^ 2

private lemma l2Sq_nonneg (g : Vec p n → ℂ) : 0 ≤ l2Sq g := by
  unfold l2Sq; positivity

private lemma l2Sq_le_one {g : Vec p n → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) : l2Sq g ≤ 1 := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  unfold l2Sq
  have hsum : ∑ x : Vec p n, ‖g x‖ ^ 2 ≤ (p : ℝ) ^ n := by
    calc ∑ x : Vec p n, ‖g x‖ ^ 2
        ≤ ∑ _x : Vec p n, (1 : ℝ) :=
          sum_le_sum fun x _ => by nlinarith [hg x, norm_nonneg (g x)]
      _ = (p : ℝ) ^ n := by simp [Fintype.card_pi, ZMod.card]
  calc ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖g x‖ ^ 2
      ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hN.ne'

private lemma innerV_self (g : Vec p n → ℂ) : innerV g g = (l2Sq g : ℂ) := by
  unfold innerV l2Sq
  push_cast
  congr 1
  exact sum_congr rfl fun x _ => mul_star_eq_norm_sq (g x)

private lemma innerV_sub_right (g h₁ h₂ : Vec p n → ℂ) :
    innerV g (fun x => h₁ x - h₂ x) = innerV g h₁ - innerV g h₂ := by
  unfold innerV
  simp only [star_sub, mul_sub, sum_sub_distrib, mul_sub]

private lemma star_innerV (g h : Vec p n → ℂ) : star (innerV g h) = innerV h g := by
  unfold innerV
  rw [star_mul', star_inv_p_pow, star_sum_C]
  congr 1
  exact sum_congr rfl fun x _ => by rw [star_mul', star_star, mul_comm]

private lemma norm_innerV_le (g h : Vec p n → ℂ) :
    ‖innerV g h‖ ≤ Real.sqrt (l2Sq g) * Real.sqrt (l2Sq h) := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  have h1 : ‖innerV g h‖ ≤ ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖g x‖ * ‖h x‖ := by
    unfold innerV
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∑ x : Vec p n, g x * star (h x)‖
        ≤ ∑ x : Vec p n, ‖g x * star (h x)‖ := norm_sum_le _ _
      _ = ∑ x : Vec p n, ‖g x‖ * ‖h x‖ :=
          sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
  have hcs : (∑ x : Vec p n, ‖g x‖ * ‖h x‖) ^ 2 ≤
      (∑ x : Vec p n, ‖g x‖ ^ 2) * (∑ x : Vec p n, ‖h x‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq univ (fun x => ‖g x‖) (fun x => ‖h x‖)
  have hcs' : ∑ x : Vec p n, ‖g x‖ * ‖h x‖ ≤
      Real.sqrt (∑ x : Vec p n, ‖g x‖ ^ 2) * Real.sqrt (∑ x : Vec p n, ‖h x‖ ^ 2) := by
    rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  have hsq : Real.sqrt ((p : ℝ) ^ n)⁻¹ * Real.sqrt ((p : ℝ) ^ n)⁻¹ = ((p : ℝ) ^ n)⁻¹ :=
    Real.mul_self_sqrt (by positivity)
  calc ‖innerV g h‖
      ≤ ((p : ℝ) ^ n)⁻¹ * (Real.sqrt (∑ x, ‖g x‖ ^ 2) * Real.sqrt (∑ x, ‖h x‖ ^ 2)) :=
        h1.trans (mul_le_mul_of_nonneg_left hcs' (by positivity))
    _ = (Real.sqrt ((p : ℝ) ^ n)⁻¹ * Real.sqrt (∑ x, ‖g x‖ ^ 2)) *
        (Real.sqrt ((p : ℝ) ^ n)⁻¹ * Real.sqrt (∑ x, ‖h x‖ ^ 2)) := by
        calc ((p : ℝ) ^ n)⁻¹ * (Real.sqrt (∑ x, ‖g x‖ ^ 2) * Real.sqrt (∑ x, ‖h x‖ ^ 2))
            = (Real.sqrt ((p : ℝ) ^ n)⁻¹ * Real.sqrt ((p : ℝ) ^ n)⁻¹) *
              (Real.sqrt (∑ x, ‖g x‖ ^ 2) * Real.sqrt (∑ x, ‖h x‖ ^ 2)) := by rw [hsq]
          _ = _ := by ring
    _ = Real.sqrt (l2Sq g) * Real.sqrt (l2Sq h) := by
        unfold l2Sq
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]

private lemma sqrt_l2Sq_add_le (g h : Vec p n → ℂ) :
    Real.sqrt (l2Sq (fun x => g x + h x)) ≤ Real.sqrt (l2Sq g) + Real.sqrt (l2Sq h) := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsum : l2Sq (fun x => g x + h x) ≤
      l2Sq g + l2Sq h + 2 * (((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖g x‖ * ‖h x‖) := by
    unfold l2Sq
    have hpt : ∑ x : Vec p n, ‖g x + h x‖ ^ 2 ≤
        ∑ x : Vec p n, (‖g x‖ ^ 2 + ‖h x‖ ^ 2 + 2 * (‖g x‖ * ‖h x‖)) := by
      refine sum_le_sum fun x _ => ?_
      have htri := norm_add_le (g x) (h x)
      nlinarith [norm_nonneg (g x), norm_nonneg (h x), norm_nonneg (g x + h x)]
    have hmul := mul_le_mul_of_nonneg_left hpt (show 0 ≤ ((p : ℝ) ^ n)⁻¹ by positivity)
    simp only [sum_add_distrib, ← mul_sum] at hmul
    linarith
  have hcs : ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖g x‖ * ‖h x‖ ≤
      Real.sqrt (l2Sq g) * Real.sqrt (l2Sq h) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Vec p n))
      (fun x => ‖g x‖) (fun x => ‖h x‖)
    have h2 : ∑ x : Vec p n, ‖g x‖ * ‖h x‖ ≤
        Real.sqrt (∑ x : Vec p n, ‖g x‖ ^ 2) * Real.sqrt (∑ x : Vec p n, ‖h x‖ ^ 2) := by
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le h1
    have hsq : Real.sqrt ((p : ℝ) ^ n)⁻¹ * Real.sqrt ((p : ℝ) ^ n)⁻¹ = ((p : ℝ) ^ n)⁻¹ :=
      Real.mul_self_sqrt (by positivity)
    calc ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖g x‖ * ‖h x‖
        ≤ ((p : ℝ) ^ n)⁻¹ * (Real.sqrt (∑ x, ‖g x‖ ^ 2) * Real.sqrt (∑ x, ‖h x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (Real.sqrt ((p : ℝ) ^ n)⁻¹ * Real.sqrt (∑ x, ‖g x‖ ^ 2)) *
          (Real.sqrt ((p : ℝ) ^ n)⁻¹ * Real.sqrt (∑ x, ‖h x‖ ^ 2)) := by
          calc ((p : ℝ) ^ n)⁻¹ * (Real.sqrt (∑ x, ‖g x‖ ^ 2) * Real.sqrt (∑ x, ‖h x‖ ^ 2))
              = (Real.sqrt ((p : ℝ) ^ n)⁻¹ * Real.sqrt ((p : ℝ) ^ n)⁻¹) *
                (Real.sqrt (∑ x, ‖g x‖ ^ 2) * Real.sqrt (∑ x, ‖h x‖ ^ 2)) := by rw [hsq]
            _ = _ := by ring
      _ = Real.sqrt (l2Sq g) * Real.sqrt (l2Sq h) := by
          unfold l2Sq
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  have hg : Real.sqrt (l2Sq g) ^ 2 = l2Sq g := Real.sq_sqrt (l2Sq_nonneg g)
  have hh : Real.sqrt (l2Sq h) ^ 2 = l2Sq h := Real.sq_sqrt (l2Sq_nonneg h)
  nlinarith

private lemma sqrt_l2Sq_sum_le {ι : Type*} (s : Finset ι) (g : ι → Vec p n → ℂ) :
    Real.sqrt (l2Sq (fun x => ∑ i ∈ s, g i x)) ≤ ∑ i ∈ s, Real.sqrt (l2Sq (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, l2Sq, norm_zero, zero_pow two_ne_zero, sum_const_zero, mul_zero,
      Real.sqrt_zero, le_refl]
  | @insert a s ha ih =>
    simp_rw [sum_insert ha]
    have hadd := sqrt_l2Sq_add_le (g a) (fun x => ∑ i ∈ s, g i x)
    linarith

private lemma sum_F_mul_star_F (g h : Vec p n → ℂ) :
    ∑ ξ : Vec p n, F g ξ * star (F h ξ) = innerV g h := by
  have hN : ((p : ℂ) ^ n) ≠ 0 := N_ne_zero_C p n
  unfold F innerV
  have hterm : ∀ ξ : Vec p n,
      (((p : ℂ) ^ n)⁻¹ * ∑ x, g x * e (-dot ξ x)) *
        star (((p : ℂ) ^ n)⁻¹ * ∑ y, h y * e (-dot ξ y)) =
      ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
        ∑ x, ∑ y, g x * star (h y) * e (dot (y - x) ξ) := by
    intro ξ
    rw [star_mul', star_inv_p_pow, star_sum_C]
    have hmul : (∑ x, g x * e (-dot ξ x)) * (∑ y, star (h y * e (-dot ξ y))) =
        ∑ x, ∑ y, g x * star (h y) * e (dot (y - x) ξ) := by
      rw [sum_mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      rw [star_mul', star_e, neg_neg]
      have hphase : e (-dot ξ x) * e (dot ξ y) = e (dot (y - x) ξ) := by
        rw [← e_add]
        congr 1
        rw [dot_sub_left, dot_comm y ξ, dot_comm x ξ]
        ring
      calc g x * e (-dot ξ x) * (star (h y) * e (dot ξ y))
          = g x * star (h y) * (e (-dot ξ x) * e (dot ξ y)) := by ring
        _ = g x * star (h y) * e (dot (y - x) ξ) := by rw [hphase]
    calc (((p : ℂ) ^ n)⁻¹ * ∑ x, g x * e (-dot ξ x)) *
          (((p : ℂ) ^ n)⁻¹ * ∑ y, star (h y * e (-dot ξ y)))
        = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ((∑ x, g x * e (-dot ξ x)) * (∑ y, star (h y * e (-dot ξ y)))) := by ring
      _ = _ := by rw [hmul]
  simp_rw [hterm, ← mul_sum]
  rw [sum_comm]
  have hswap : ∑ x : Vec p n, ∑ ξ : Vec p n, ∑ y : Vec p n,
        g x * star (h y) * e (dot (y - x) ξ) =
      ∑ x : Vec p n, ∑ y : Vec p n, g x * star (h y) *
        ∑ ξ : Vec p n, e (dot (y - x) ξ) := by
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [mul_sum]
  rw [hswap]
  have hinner : ∑ x : Vec p n, ∑ y : Vec p n, g x * star (h y) *
        ∑ ξ : Vec p n, e (dot (y - x) ξ) =
      (p : ℂ) ^ n * ∑ x : Vec p n, g x * star (h x) := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [sum_e_dot, sub_eq_zero, mul_ite, mul_zero]
    rw [sum_ite_eq' univ x, ite_true_of (mem_univ x), mul_comm]
  rw [hinner]
  field_simp [hN]

private lemma sum_norm_sq_F (g : Vec p n → ℂ) :
    ∑ ξ : Vec p n, ‖F g ξ‖ ^ 2 = l2Sq g := by
  have h := sum_F_mul_star_F g g
  rw [innerV_self] at h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  rw [← hre, Complex.re_sum]
  exact sum_congr rfl fun ξ _ => (mul_star_re (F g ξ)).symm

private lemma sum_norm_sq_W (hp : 5 ≤ p) (f : Vec p n → ℂ) (m : Vec p n) :
    ∑ ξ : Vec p n, ‖W f m ξ‖ ^ 2 =
      ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖f (2 • m - x) * star (f x)‖ ^ 2 := by
  have hN : ((p : ℂ) ^ n) ≠ 0 := N_ne_zero_C p n
  have hC : ∑ ξ : Vec p n, W f m ξ * star (W f m ξ) =
      ((p : ℂ) ^ n)⁻¹ * ∑ x : Vec p n,
        (f (2 • m - x) * star (f x)) * star (f (2 • m - x) * star (f x)) := by
    unfold W
    have hterm : ∀ ξ : Vec p n,
        (((p : ℂ) ^ n)⁻¹ * ∑ x, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))) *
          star (((p : ℂ) ^ n)⁻¹ * ∑ y, f (2 • m - y) * star (f y) * e (2 * dot ξ (y - m))) =
        ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ∑ x, ∑ y, (f (2 • m - x) * star (f x)) * star (f (2 • m - y) * star (f y)) *
            e (2 * dot (x - y) ξ) := by
      intro ξ
      rw [star_mul', star_inv_p_pow, star_sum_C]
      have hmul : (∑ x, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))) *
            (∑ y, star (f (2 • m - y) * star (f y) * e (2 * dot ξ (y - m)))) =
          ∑ x, ∑ y, (f (2 • m - x) * star (f x)) * star (f (2 • m - y) * star (f y)) *
            e (2 * dot (x - y) ξ) := by
        rw [sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [star_mul', star_e]
        have hphase : e (2 * dot ξ (x - m)) * e (-(2 * dot ξ (y - m))) =
            e (2 * dot (x - y) ξ) := by
          rw [← e_add]
          congr 1
          rw [dot_sub_right, dot_sub_right, dot_sub_left, dot_comm x ξ, dot_comm y ξ]
          ring
        calc f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m)) *
              (star (f (2 • m - y) * star (f y)) * e (-(2 * dot ξ (y - m))))
            = (f (2 • m - x) * star (f x)) * star (f (2 • m - y) * star (f y)) *
              (e (2 * dot ξ (x - m)) * e (-(2 * dot ξ (y - m)))) := by ring
          _ = _ := by rw [hphase]
      calc (((p : ℂ) ^ n)⁻¹ * ∑ x, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))) *
            (((p : ℂ) ^ n)⁻¹ * ∑ y, star (f (2 • m - y) * star (f y) * e (2 * dot ξ (y - m))))
          = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
            ((∑ x, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))) *
              (∑ y, star (f (2 • m - y) * star (f y) * e (2 * dot ξ (y - m))))) := by ring
        _ = _ := by rw [hmul]
    simp_rw [hterm, ← mul_sum]
    rw [sum_comm]
    have hswap : ∑ x : Vec p n, ∑ ξ : Vec p n, ∑ y : Vec p n,
          (f (2 • m - x) * star (f x)) * star (f (2 • m - y) * star (f y)) *
            e (2 * dot (x - y) ξ) =
        ∑ x : Vec p n, ∑ y : Vec p n,
          (f (2 • m - x) * star (f x)) * star (f (2 • m - y) * star (f y)) *
            ∑ ξ : Vec p n, e (2 * dot (x - y) ξ) := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun y _ => by rw [mul_sum]
    rw [hswap]
    have hinner : ∑ x : Vec p n, ∑ y : Vec p n,
          (f (2 • m - x) * star (f x)) * star (f (2 • m - y) * star (f y)) *
            ∑ ξ : Vec p n, e (2 * dot (x - y) ξ) =
        (p : ℂ) ^ n * ∑ x : Vec p n,
          (f (2 • m - x) * star (f x)) * star (f (2 • m - x) * star (f x)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp_rw [sum_e_two_dot hp, sub_eq_zero, mul_ite, mul_zero]
      rw [sum_ite_eq univ x, ite_true_of (mem_univ x), mul_comm]
    rw [hinner]
    field_simp [hN]
  have hre := congrArg Complex.re hC
  have hlhs : (∑ ξ : Vec p n, W f m ξ * star (W f m ξ)).re = ∑ ξ : Vec p n, ‖W f m ξ‖ ^ 2 := by
    rw [Complex.re_sum]
    exact sum_congr rfl fun ξ _ => mul_star_re (W f m ξ)
  have hrhs : (((p : ℂ) ^ n)⁻¹ * ∑ x : Vec p n,
        (f (2 • m - x) * star (f x)) * star (f (2 • m - x) * star (f x))).re =
      ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖f (2 • m - x) * star (f x)‖ ^ 2 := by
    have hcast : ((p : ℂ) ^ n)⁻¹ * ∑ x : Vec p n,
          (f (2 • m - x) * star (f x)) * star (f (2 • m - x) * star (f x)) =
        ((((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖f (2 • m - x) * star (f x)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      congr 1
      exact sum_congr rfl fun x _ => mul_star_eq_norm_sq _
    rw [hcast, Complex.ofReal_re]
  linarith

private lemma sum_norm_sq_W_le_one (hp : 5 ≤ p) {f : Vec p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (m : Vec p n) : ∑ ξ : Vec p n, ‖W f m ξ‖ ^ 2 ≤ 1 := by
  rw [sum_norm_sq_W hp]
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  have hsum : ∑ x : Vec p n, ‖f (2 • m - x) * star (f x)‖ ^ 2 ≤ (p : ℝ) ^ n := by
    calc ∑ x : Vec p n, ‖f (2 • m - x) * star (f x)‖ ^ 2
        ≤ ∑ _x : Vec p n, (1 : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          rw [norm_mul, norm_star]
          have h0 : 0 ≤ ‖f (2 • m - x)‖ * ‖f x‖ := by positivity
          have h1 : ‖f (2 • m - x)‖ * ‖f x‖ ≤ 1 := by
            nlinarith [hf (2 • m - x), hf x, norm_nonneg (f (2 • m - x)), norm_nonneg (f x)]
          nlinarith
      _ = (p : ℝ) ^ n := by simp [Fintype.card_pi, ZMod.card]
  calc ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖f (2 • m - x) * star (f x)‖ ^ 2
      ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hN.ne'

private lemma norm_W_le_one {f : Vec p n → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (m ξ : Vec p n) :
    ‖W f m ξ‖ ≤ 1 := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  unfold W
  rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  have hsum : ‖∑ x : Vec p n, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))‖ ≤
      (p : ℝ) ^ n := by
    calc ‖∑ x : Vec p n, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))‖
        ≤ ∑ x : Vec p n, ‖f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))‖ := norm_sum_le _ _
      _ ≤ ∑ _x : Vec p n, (1 : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          rw [norm_mul, norm_mul, norm_star, norm_e, mul_one]
          nlinarith [hf (2 • m - x), hf x, norm_nonneg (f (2 • m - x)), norm_nonneg (f x)]
      _ = (p : ℝ) ^ n := by simp [Fintype.card_pi, ZMod.card]
  calc ((p : ℝ) ^ n)⁻¹ * ‖∑ x : Vec p n, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))‖
      ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := inv_mul_cancel₀ hN.ne'

private lemma star_W (f : Vec p n → ℂ) (m ξ : Vec p n) :
    star (W f m ξ) = W f m ξ := by
  unfold W
  rw [star_mul', star_inv_p_pow, star_sum_C]
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft (2 • m)) _ _ ?_
  intro x
  simp only [Equiv.subLeft_apply, star_mul', star_star, star_e]
  have hsub : 2 • m - (2 • m - x) = x := sub_sub_cancel (2 • m) x
  have harg : -(2 * dot ξ (x - m)) = 2 * dot ξ ((2 • m - x) - m) := by
    have hxm : (2 • m - x) - m = -(x - m) := by
      ext i; simp only [Pi.sub_apply, Pi.neg_apply, two_nsmul_apply]; ring
    rw [hxm, dot_neg_right]; ring
  rw [hsub, harg]
  ring

private lemma W_eq_re (f : Vec p n → ℂ) (m ξ : Vec p n) :
    W f m ξ = ((W f m ξ).re : ℂ) := by
  have h := star_W f m ξ
  rw [Complex.star_def, Complex.conj_eq_iff_re] at h
  exact h.symm

/-! ### Matrix kernel algebra on `V` -/

private abbrev Mat (p n : ℕ) := Vec p n → Vec p n → ℂ

private def mulM (X Y : Mat p n) : Mat p n :=
  fun x z => ∑ y : Vec p n, X x y * Y y z

private def trM (X : Mat p n) : ℂ :=
  ∑ x : Vec p n, X x x

private def applyM (X : Mat p n) (g : Vec p n → ℂ) : Vec p n → ℂ :=
  fun x => ∑ y : Vec p n, X x y * g y

private def adjM (X : Mat p n) : Mat p n :=
  fun x y => star (X y x)

private def hsSq (X : Mat p n) : ℝ :=
  ∑ x : Vec p n, ∑ y : Vec p n, ‖X x y‖ ^ 2

private lemma hsSq_nonneg (X : Mat p n) : 0 ≤ hsSq X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private lemma mulM_assoc (X Y Z : Mat p n) :
    mulM (mulM X Y) Z = mulM X (mulM Y Z) := by
  funext x w
  unfold mulM
  simp_rw [sum_mul, mul_sum, mul_assoc]
  exact sum_comm

private lemma trM_comm (X Y : Mat p n) :
    trM (mulM X Y) = trM (mulM Y X) := by
  unfold trM mulM
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

private lemma trM_add (X Y : Mat p n) :
    trM (fun x y => X x y + Y x y) = trM X + trM Y :=
  sum_add_distrib

private lemma trM_smul (c : ℂ) (X : Mat p n) :
    trM (fun x y => c * X x y) = c * trM X := by
  unfold trM; rw [mul_sum]

private lemma trM_sum {ι : Type*} (s : Finset ι) (X : ι → Mat p n) :
    trM (fun x y => ∑ i ∈ s, X i x y) = ∑ i ∈ s, trM (X i) := by
  unfold trM; exact sum_comm

private lemma mulM_add_right (X Y Z : Mat p n) :
    mulM X (fun x y => Y x y + Z x y) = fun x y => mulM X Y x y + mulM X Z x y := by
  funext x z; unfold mulM; simp only [mul_add, sum_add_distrib]

private lemma mulM_add_left (X Y Z : Mat p n) :
    mulM (fun x y => X x y + Y x y) Z = fun x y => mulM X Z x y + mulM Y Z x y := by
  funext x z; unfold mulM; simp only [add_mul, sum_add_distrib]

private lemma mulM_smul_left (c : ℂ) (X Y : Mat p n) :
    mulM (fun x y => c * X x y) Y = fun x y => c * mulM X Y x y := by
  funext x z; unfold mulM; rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma mulM_smul_right (c : ℂ) (X Y : Mat p n) :
    mulM X (fun x y => c * Y x y) = fun x y => c * mulM X Y x y := by
  funext x z; unfold mulM; rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma mulM_sum_left {ι : Type*} (s : Finset ι) (X : ι → Mat p n) (Y : Mat p n) :
    mulM (fun x y => ∑ i ∈ s, X i x y) Y = fun x y => ∑ i ∈ s, mulM (X i) Y x y := by
  funext x z; unfold mulM; simp_rw [sum_mul]; exact sum_comm

private lemma mulM_sum_right {ι : Type*} (s : Finset ι) (X : Mat p n) (Y : ι → Mat p n) :
    mulM X (fun x y => ∑ i ∈ s, Y i x y) = fun x y => ∑ i ∈ s, mulM X (Y i) x y := by
  funext x z; unfold mulM; simp_rw [mul_sum]; exact sum_comm

private lemma applyM_mulM (X Y : Mat p n) (g : Vec p n → ℂ) :
    applyM (mulM X Y) g = applyM X (applyM Y g) := by
  funext x; unfold applyM mulM; simp_rw [sum_mul, mul_sum, mul_assoc]; exact sum_comm

private lemma innerV_applyM (X : Mat p n) (g h : Vec p n → ℂ) :
    innerV (applyM X g) h = innerV g (applyM (adjM X) h) := by
  unfold innerV applyM adjM
  congr 1
  simp_rw [sum_mul, star_sum_C, mul_sum, star_mul', star_star]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma adjM_mulM_self {X : Mat p n} (hX : adjM X = X) :
    adjM (mulM X X) = mulM X X := by
  funext x y
  unfold adjM mulM
  rw [star_sum_C]
  refine sum_congr rfl fun z _ => ?_
  rw [star_mul']
  have h1 : star (X z y) = X y z := congrFun (congrFun hX y) z
  have h2 : star (X x z) = X z x := congrFun (congrFun hX z) x
  have h1' : star (X y z) = X z y := by rw [← h1, star_star]
  have h2' : star (X z x) = X x z := by rw [← h2, star_star]
  rw [h1', h2', mul_comm]

private lemma innerV_A2_Pf_split (A Pmat : Mat p n) (hA : adjM A = A) (f : Vec p n → ℂ) :
    innerV (applyM (mulM A A) f) (applyM Pmat f) =
      (l2Sq (applyM A f) : ℂ) -
        star (innerV (applyM A (fun x => f x - applyM Pmat f x)) (applyM A f)) := by
  have h1 : innerV (applyM (mulM A A) f) f = (l2Sq (applyM A f) : ℂ) := by
    rw [← innerV_self, applyM_mulM, innerV_applyM, hA]
  have h2 : innerV (applyM (mulM A A) f) (fun x => f x - applyM Pmat f x) =
      star (innerV (applyM A (fun x => f x - applyM Pmat f x)) (applyM A f)) := by
    rw [applyM_mulM, innerV_applyM, hA, star_innerV]
  have h3 : innerV (applyM (mulM A A) f) (fun x => f x - applyM Pmat f x) =
      innerV (applyM (mulM A A) f) f - innerV (applyM (mulM A A) f) (applyM Pmat f) :=
    innerV_sub_right _ _ _
  linear_combination h1 - h2 + h3

private lemma norm_trM_mulM_le (X Y : Mat p n) :
    ‖trM (mulM X Y)‖ ≤ Real.sqrt (hsSq X) * Real.sqrt (hsSq Y) := by
  have htr : trM (mulM X Y) = ∑ z : Vec p n × Vec p n, X z.1 z.2 * Y z.2 z.1 := by
    rw [Fintype.sum_prod_type]; rfl
  have h1 : ‖trM (mulM X Y)‖ ≤ ∑ z : Vec p n × Vec p n, ‖X z.1 z.2‖ * ‖Y z.2 z.1‖ := by
    rw [htr]
    calc ‖∑ z : Vec p n × Vec p n, X z.1 z.2 * Y z.2 z.1‖
        ≤ ∑ z : Vec p n × Vec p n, ‖X z.1 z.2 * Y z.2 z.1‖ := norm_sum_le _ _
      _ = ∑ z : Vec p n × Vec p n, ‖X z.1 z.2‖ * ‖Y z.2 z.1‖ :=
          sum_congr rfl fun _ _ => norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Vec p n × Vec p n))
    (fun z => ‖X z.1 z.2‖) (fun z => ‖Y z.2 z.1‖)
  have hX : ∑ z : Vec p n × Vec p n, ‖X z.1 z.2‖ ^ 2 = hsSq X := Fintype.sum_prod_type _
  have hY : ∑ z : Vec p n × Vec p n, ‖Y z.2 z.1‖ ^ 2 = hsSq Y := by
    rw [Fintype.sum_prod_type, sum_comm]; rfl
  rw [hX, hY] at hcs
  have h2 : ∑ z : Vec p n × Vec p n, ‖X z.1 z.2‖ * ‖Y z.2 z.1‖ ≤
      Real.sqrt (hsSq X) * Real.sqrt (hsSq Y) := by
    rw [← Real.sqrt_mul (hsSq_nonneg X)]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

private lemma hsSq_mulM_le {X Y : Mat p n} {C : ℝ}
    (hX : ∀ g : Vec p n → ℂ, l2Sq (applyM X g) ≤ C * l2Sq g) :
    hsSq (mulM X Y) ≤ C * hsSq Y := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  have hcol : ∀ z : Vec p n,
      ∑ x : Vec p n, ‖mulM X Y x z‖ ^ 2 ≤ C * ∑ y : Vec p n, ‖Y y z‖ ^ 2 := by
    intro z
    have h := hX (fun y => Y y z)
    unfold l2Sq applyM at h
    have h' : ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖mulM X Y x z‖ ^ 2 ≤
        ((p : ℝ) ^ n)⁻¹ * (C * ∑ y : Vec p n, ‖Y y z‖ ^ 2) := by
      calc ((p : ℝ) ^ n)⁻¹ * ∑ x : Vec p n, ‖mulM X Y x z‖ ^ 2
          ≤ C * (((p : ℝ) ^ n)⁻¹ * ∑ y : Vec p n, ‖Y y z‖ ^ 2) := h
        _ = ((p : ℝ) ^ n)⁻¹ * (C * ∑ y : Vec p n, ‖Y y z‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left h' (by positivity)
  unfold hsSq
  rw [sum_comm, show ∑ x : Vec p n, ∑ y : Vec p n, ‖Y x y‖ ^ 2 =
      ∑ z : Vec p n, ∑ y : Vec p n, ‖Y y z‖ ^ 2 from sum_comm, mul_sum]
  exact sum_le_sum fun z _ => hcol z

/-! ### Reflection operators `R`, Wigner Parseval, `Op`, `ρ`, and `P` -/

private def R (m ξ : Vec p n) : Mat p n :=
  fun x y => if y = 2 • m - x then e (2 * dot ξ (x - m)) else 0

private lemma adjM_R (m ξ : Vec p n) : adjM (R m ξ) = R m ξ := by
  funext x y
  unfold adjM R
  have hiff : (x = 2 • m - y) ↔ (y = 2 • m - x) :=
    ⟨fun h => by rw [h]; exact (sub_sub_cancel (2 • m) y).symm,
     fun h => by rw [h]; exact (sub_sub_cancel (2 • m) x).symm⟩
  by_cases hy : y = 2 • m - x
  · have hx : x = 2 • m - y := hiff.mpr hy
    rw [ite_true_of hx, ite_true_of hy, star_e]
    congr 1
    have hsub : y - m = -(x - m) := by
      ext i; rw [hy]; simp only [Pi.sub_apply, Pi.neg_apply, two_nsmul_apply]; ring
    rw [hsub, dot_neg_right]; ring
  · have hx : x ≠ 2 • m - y := mt hiff.mp hy
    rw [ite_false_of hx, ite_false_of hy, star_zero]

private lemma applyM_R (m ξ : Vec p n) (g : Vec p n → ℂ) (x : Vec p n) :
    applyM (R m ξ) g x = e (2 * dot ξ (x - m)) * g (2 • m - x) := by
  unfold applyM R
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

private lemma l2Sq_applyM_R (m ξ : Vec p n) (g : Vec p n → ℂ) :
    l2Sq (applyM (R m ξ) g) = l2Sq g := by
  unfold l2Sq
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft (2 • m))
    (fun x => ‖applyM (R m ξ) g x‖ ^ 2) (fun y => ‖g y‖ ^ 2) ?_
  intro x
  rw [applyM_R, norm_mul, norm_e, one_mul]
  rfl

private lemma F_applyM_R (m ξ : Vec p n) (g : Vec p n → ℂ) (ζ : Vec p n) :
    F (applyM (R m ξ) g) ζ = e (2 * dot (ξ - ζ) m) * F g (2 • ξ - ζ) := by
  unfold F
  rw [← mul_assoc, mul_comm (e (2 * dot (ξ - ζ) m)), mul_assoc]
  refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subLeft (2 • m))
    (fun x => applyM (R m ξ) g x * e (-dot ζ x))
    (fun y => e (2 * dot (ξ - ζ) m) * (g y * e (-dot (2 • ξ - ζ) y))) ?_
  intro x
  simp only [Equiv.subLeft_apply, applyM_R]
  have harg : 2 * dot ξ (x - m) + -dot ζ x =
      2 * dot (ξ - ζ) m + -dot (2 • ξ - ζ) (2 • m - x) := by
    simp only [dot, Pi.sub_apply, two_nsmul_apply, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hphase : e (2 * dot ξ (x - m)) * e (-dot ζ x) =
      e (2 * dot (ξ - ζ) m) * e (-dot (2 • ξ - ζ) (2 • m - x)) := by
    rw [← e_add, ← e_add, harg]
  calc e (2 * dot ξ (x - m)) * g (2 • m - x) * e (-dot ζ x)
      = g (2 • m - x) * (e (2 * dot ξ (x - m)) * e (-dot ζ x)) := by ring
    _ = g (2 • m - x) * (e (2 * dot (ξ - ζ) m) * e (-dot (2 • ξ - ζ) (2 • m - x))) := by
        rw [hphase]
    _ = e (2 * dot (ξ - ζ) m) * (g (2 • m - x) * e (-dot (2 • ξ - ζ) (2 • m - x))) := by ring

private lemma trM_R_mul_R (hp : 5 ≤ p) (z₁ z₂ : Vec p n × Vec p n) :
    trM (mulM (R z₁.1 z₁.2) (R z₂.1 z₂.2)) =
      if z₁ = z₂ then (p : ℂ) ^ n else 0 := by
  unfold trM mulM R
  have h1 : ∀ x : Vec p n,
      (∑ y : Vec p n, (if y = 2 • z₁.1 - x then e (2 * dot z₁.2 (x - z₁.1)) else 0) *
        (if x = 2 • z₂.1 - y then e (2 * dot z₂.2 (y - z₂.1)) else 0)) =
      if z₁.1 = z₂.1 then e (2 * dot (z₁.2 - z₂.2) (x - z₁.1)) else 0 := by
    intro x
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    have hiff : (x = 2 • z₂.1 - (2 • z₁.1 - x)) ↔ z₁.1 = z₂.1 := by
      constructor
      · intro h
        ext i
        have hi := congr_fun h i
        simp only [Pi.sub_apply, two_nsmul_apply] at hi
        have h2 : (2 : ZMod p) * (z₁.1 i - z₂.1 i) = 0 := by linear_combination hi
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (two_ne_zero_zmod hp))
      · intro h; rw [h]; exact (sub_sub_cancel (2 • z₂.1) x).symm
    by_cases hm : z₁.1 = z₂.1
    · have hx : x = 2 • z₂.1 - (2 • z₁.1 - x) := hiff.mpr hm
      rw [ite_true_of hm, ite_true_of hx, ← e_add]
      congr 1
      have hsub : (2 • z₁.1 - x) - z₁.1 = -(x - z₁.1) := by
        ext i; simp only [Pi.sub_apply, Pi.neg_apply, two_nsmul_apply]; ring
      rw [← hm, hsub, dot_neg_right, dot_sub_left]
      ring
    · have hx : x ≠ 2 • z₂.1 - (2 • z₁.1 - x) := mt hiff.mp hm
      rw [ite_false_of hm, ite_false_of hx, mul_zero]
  simp_rw [h1]
  by_cases hm : z₁.1 = z₂.1
  · simp_rw [ite_true_of hm]
    have hsum : ∑ x : Vec p n, e (2 * dot (z₁.2 - z₂.2) (x - z₁.1)) =
        ∑ y : Vec p n, e (2 * dot (z₁.2 - z₂.2) y) :=
      Fintype.sum_equiv (Equiv.subRight z₁.1) _ _ fun _ => rfl
    rw [hsum, sum_e_two_dot hp]
    by_cases hξ : z₁.2 = z₂.2
    · have hz : z₁ = z₂ := Prod.ext hm hξ
      have h0 : z₁.2 - z₂.2 = 0 := sub_eq_zero.mpr hξ
      rw [ite_true_of h0, ite_true_of hz]
    · have hsub : z₁.2 - z₂.2 ≠ 0 := sub_ne_zero.mpr hξ
      have hz : z₁ ≠ z₂ := fun h => hξ (congrArg Prod.snd h)
      rw [ite_false_of hsub, ite_false_of hz]
  · simp_rw [ite_false_of hm, sum_const_zero]
    rw [ite_false_of (show z₁ ≠ z₂ from fun h => hm (congrArg Prod.fst h))]

private lemma mulM_R_three (z₁ z z₂ : Vec p n × Vec p n) :
    mulM (mulM (R z₁.1 z₁.2) (R z.1 z.2)) (R z₂.1 z₂.2) =
      fun x y => e (2 * symp (z₁ - z) (z₂ - z)) *
        R (z₁.1 + z₂.1 - z.1) (z₁.2 + z₂.2 - z.2) x y := by
  funext x y
  unfold mulM R
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  simp only [mul_ite, mul_zero]
  have h1 : ∀ u : Vec p n,
      (if y = 2 • z₂.1 - u then
        (if u = 2 • z.1 - (2 • z₁.1 - x) then
          e (2 * dot z₁.2 (x - z₁.1)) * e (2 * dot z.2 (2 • z₁.1 - x - z.1)) else 0) *
          e (2 * dot z₂.2 (u - z₂.1)) else 0) =
      if u = 2 • z.1 - (2 • z₁.1 - x) then
        if y = 2 • z₂.1 - u then
          e (2 * dot z₁.2 (x - z₁.1)) * e (2 * dot z.2 (2 • z₁.1 - x - z.1)) *
            e (2 * dot z₂.2 (u - z₂.1)) else 0
      else 0 := by
    intro u; split_ifs <;> simp
  simp_rw [h1, sum_ite_eq', mem_univ, ite_true]
  have heq : 2 • z₂.1 - (2 • z.1 - (2 • z₁.1 - x)) = 2 • (z₁.1 + z₂.1 - z.1) - x := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, two_nsmul_apply]; ring
  rw [heq]
  by_cases hy : y = 2 • (z₁.1 + z₂.1 - z.1) - x
  · rw [ite_true_of hy, ite_true_of hy, ← e_add, ← e_add, ← e_add]
    congr 1
    simp only [symp, Prod.fst_sub, Prod.snd_sub, dot_add_left, dot_sub_left,
      dot_add_right, dot_sub_right, dot_nsmul_right]
    simp only [Nat.cast_ofNat]
    ring
  · rw [ite_false_of hy, ite_false_of hy]

private lemma wigner_parseval (hp : 5 ≤ p) (X : Mat p n) :
    ∑ w : Vec p n × Vec p n, ‖trM (mulM X (R w.1 w.2))‖ ^ 2 = (p : ℝ) ^ n * hsSq X := by
  have htr : ∀ (m ξ : Vec p n),
      trM (mulM X (R m ξ)) = ∑ x : Vec p n, X x (2 • m - x) * e (-2 * dot ξ (x - m)) := by
    intro m ξ
    unfold trM mulM R
    refine sum_congr rfl fun x _ => ?_
    have hiff : ∀ y : Vec p n, (x = 2 • m - y) ↔ (y = 2 • m - x) := fun y =>
      ⟨fun h => by rw [h]; exact (sub_sub_cancel (2 • m) y).symm,
       fun h => by rw [h]; exact (sub_sub_cancel (2 • m) x).symm⟩
    have hpt : ∀ y : Vec p n,
        X x y * (if x = 2 • m - y then e (2 * dot ξ (y - m)) else 0) =
        if y = 2 • m - x then X x y * e (2 * dot ξ (y - m)) else 0 := by
      intro y
      by_cases hy : y = 2 • m - x
      · rw [ite_true_of hy, ite_true_of ((hiff y).mpr hy)]
      · rw [ite_false_of hy, ite_false_of (mt (hiff y).mp hy), mul_zero]
    simp_rw [hpt, sum_ite_eq', mem_univ, ite_true]
    congr 2
    have hsub : (2 • m - x) - m = -(x - m) := by
      ext i; simp only [Pi.sub_apply, Pi.neg_apply, two_nsmul_apply]; ring
    rw [hsub, dot_neg_right]; ring
  have hrow : ∀ m : Vec p n,
      ∑ ξ : Vec p n, ‖trM (mulM X (R m ξ))‖ ^ 2 =
        (p : ℝ) ^ n * ∑ x : Vec p n, ‖X x (2 • m - x)‖ ^ 2 := by
    intro m
    have hC : ∑ ξ : Vec p n, trM (mulM X (R m ξ)) * star (trM (mulM X (R m ξ))) =
        (p : ℂ) ^ n * ∑ x : Vec p n, X x (2 • m - x) * star (X x (2 • m - x)) := by
      simp_rw [htr]
      have hterm : ∀ ξ : Vec p n,
          (∑ x, X x (2 • m - x) * e (-2 * dot ξ (x - m))) *
            star (∑ y, X y (2 • m - y) * e (-2 * dot ξ (y - m))) =
          ∑ x, ∑ y, X x (2 • m - x) * star (X y (2 • m - y)) * e (2 * dot (y - x) ξ) := by
        intro ξ
        rw [star_sum_C, sum_mul_sum]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [star_mul', star_e]
        have hphase : e (-2 * dot ξ (x - m)) * e (-(-2 * dot ξ (y - m))) =
            e (2 * dot (y - x) ξ) := by
          rw [← e_add]
          congr 1
          rw [dot_sub_right, dot_sub_right, dot_sub_left, dot_comm y ξ, dot_comm x ξ]
          ring
        calc X x (2 • m - x) * e (-2 * dot ξ (x - m)) *
              (star (X y (2 • m - y)) * e (-(-2 * dot ξ (y - m))))
            = X x (2 • m - x) * star (X y (2 • m - y)) *
              (e (-2 * dot ξ (x - m)) * e (-(-2 * dot ξ (y - m)))) := by ring
          _ = _ := by rw [hphase]
      simp_rw [hterm]
      rw [sum_comm]
      have hswap : ∑ x : Vec p n, ∑ ξ : Vec p n, ∑ y : Vec p n,
            X x (2 • m - x) * star (X y (2 • m - y)) * e (2 * dot (y - x) ξ) =
          ∑ x : Vec p n, ∑ y : Vec p n,
            X x (2 • m - x) * star (X y (2 • m - y)) * ∑ ξ : Vec p n, e (2 * dot (y - x) ξ) := by
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun y _ => by rw [mul_sum]
      rw [hswap, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp_rw [sum_e_two_dot hp, sub_eq_zero, mul_ite, mul_zero]
      rw [sum_ite_eq' univ x, ite_true_of (mem_univ x), mul_comm]
    have hre := congrArg Complex.re hC
    have hlhs : (∑ ξ : Vec p n, trM (mulM X (R m ξ)) * star (trM (mulM X (R m ξ)))).re =
        ∑ ξ : Vec p n, ‖trM (mulM X (R m ξ))‖ ^ 2 := by
      rw [Complex.re_sum]
      exact sum_congr rfl fun ξ _ => mul_star_re _
    have hrhs : ((p : ℂ) ^ n * ∑ x : Vec p n, X x (2 • m - x) * star (X x (2 • m - x))).re =
        (p : ℝ) ^ n * ∑ x : Vec p n, ‖X x (2 • m - x)‖ ^ 2 := by
      have hcast : (p : ℂ) ^ n * ∑ x : Vec p n, X x (2 • m - x) * star (X x (2 • m - x)) =
          (((p : ℝ) ^ n * ∑ x : Vec p n, ‖X x (2 • m - x)‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        congr 1
        exact sum_congr rfl fun x _ => mul_star_eq_norm_sq _
      rw [hcast, Complex.ofReal_re]
    linarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow, ← mul_sum]
  congr 1
  have hl : ∑ m : Vec p n, ∑ x : Vec p n, ‖X x (2 • m - x)‖ ^ 2 =
      ∑ z : Vec p n × Vec p n, ‖X z.2 (2 • z.1 - z.2)‖ ^ 2 :=
    (Fintype.sum_prod_type (fun z : Vec p n × Vec p n => ‖X z.2 (2 • z.1 - z.2)‖ ^ 2)).symm
  have hr : hsSq X = ∑ z : Vec p n × Vec p n, ‖X z.1 z.2‖ ^ 2 :=
    (Fintype.sum_prod_type (fun z : Vec p n × Vec p n => ‖X z.1 z.2‖ ^ 2)).symm
  rw [hl, hr]
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  let eqv : (Vec p n × Vec p n) ≃ (Vec p n × Vec p n) :=
    { toFun := fun z => (z.2, 2 • z.1 - z.2)
      invFun := fun z => ((2 : ZMod p)⁻¹ • (z.1 + z.2), z.1)
      left_inv := fun z => by
        ext i
        · dsimp only
          rw [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, two_nsmul_apply, smul_eq_mul]
          have : z.2 i + (2 * z.1 i - z.2 i) = 2 * z.1 i := by ring
          rw [this, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
        · rfl
      right_inv := fun z => by
        ext i
        · rfl
        · dsimp only
          rw [Pi.sub_apply, two_nsmul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
          ring }
  exact Fintype.sum_equiv eqv _ _ fun _ => rfl

private def Op (c : Vec p n × Vec p n → ℂ) : Mat p n :=
  fun x y => ((p : ℂ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n, c w * R w.1 w.2 x y

private lemma adjM_Op {c : Vec p n × Vec p n → ℂ} (hc : ∀ w, star (c w) = c w) :
    adjM (Op c) = Op c := by
  funext x y
  unfold adjM Op
  rw [star_mul', star_inv_p_pow, star_sum_C]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [star_mul', hc w]
  have hR := congrFun (congrFun (adjM_R w.1 w.2) x) y
  unfold adjM at hR
  rw [hR]

private lemma mulM_Op_left (c : Vec p n × Vec p n → ℂ) (Y : Mat p n) :
    mulM (Op c) Y =
      fun x y => ((p : ℂ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n, c w * mulM (R w.1 w.2) Y x y := by
  unfold Op
  rw [mulM_smul_left, mulM_sum_left]
  funext x y
  congr 1
  exact sum_congr rfl fun w _ => by rw [mulM_smul_left]

private lemma mulM_Op_right (X : Mat p n) (c : Vec p n × Vec p n → ℂ) :
    mulM X (Op c) =
      fun x y => ((p : ℂ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n, c w * mulM X (R w.1 w.2) x y := by
  unfold Op
  rw [mulM_smul_right, mulM_sum_right]
  funext x y
  congr 1
  exact sum_congr rfl fun w _ => by rw [mulM_smul_right]

private lemma trM_mulM_Op (c : Vec p n × Vec p n → ℂ) (Y : Mat p n) :
    trM (mulM (Op c) Y) =
      ((p : ℂ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n, c w * trM (mulM (R w.1 w.2) Y) := by
  rw [mulM_Op_left, trM_smul, trM_sum]
  congr 1
  exact sum_congr rfl fun w _ => trM_smul _ _

private lemma trM_mulM_Op_R (hp : 5 ≤ p) (c : Vec p n × Vec p n → ℂ) (w : Vec p n × Vec p n) :
    trM (mulM (Op c) (R w.1 w.2)) = c w := by
  have hN : ((p : ℂ) ^ n) ≠ 0 := N_ne_zero_C p n
  rw [trM_mulM_Op]
  simp_rw [trM_R_mul_R hp, mul_ite, mul_zero]
  rw [sum_ite_eq' univ w, ite_true_of (mem_univ w)]
  field_simp [hN]

private lemma hsSq_Op (hp : 5 ≤ p) (c : Vec p n × Vec p n → ℂ) :
    hsSq (Op c) = ((p : ℝ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n, ‖c w‖ ^ 2 := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  have h := wigner_parseval hp (Op c)
  simp_rw [trM_mulM_Op_R hp] at h
  calc hsSq (Op c) = ((p : ℝ) ^ n)⁻¹ * ((p : ℝ) ^ n * hsSq (Op c)) :=
        (inv_mul_cancel_left₀ hN.ne' _).symm
    _ = ((p : ℝ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n, ‖c w‖ ^ 2 := by rw [← h]

private def ρ (f : Vec p n → ℂ) : Mat p n :=
  fun x y => ((p : ℂ) ^ n)⁻¹ * (f x * star (f y))

private lemma trM_mulM_ρ (X : Mat p n) (f : Vec p n → ℂ) :
    trM (mulM X (ρ f)) = innerV (applyM X f) f := by
  unfold trM mulM ρ innerV applyM
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private lemma ρ_eq_Op_W (hp : 5 ≤ p) (f : Vec p n → ℂ) :
    ρ f = Op (fun w => W f w.1 w.2) := by
  have hN : ((p : ℂ) ^ n) ≠ 0 := N_ne_zero_C p n
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  funext x y
  unfold ρ Op R
  rw [Fintype.sum_prod_type]
  let m₀ : Vec p n := (2 : ZMod p)⁻¹ • (x + y)
  have h2m₀ : 2 • m₀ = x + y := by
    ext i
    rw [two_nsmul_apply]
    simp only [m₀, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  have hm_iff : ∀ m : Vec p n, (y = 2 • m - x) ↔ m = m₀ := by
    intro m
    constructor
    · intro h
      ext i
      have hi := congr_fun h i
      simp only [Pi.sub_apply, two_nsmul_apply] at hi
      simp only [m₀, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hsum : x i + y i = 2 * m i := by linear_combination hi
      rw [hsum, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    · rintro rfl
      rw [h2m₀]; abel
  have hsum_m : ∑ m : Vec p n, ∑ ξ : Vec p n,
        W f m ξ * (if y = 2 • m - x then e (2 * dot ξ (x - m)) else 0) =
      ∑ ξ : Vec p n, W f m₀ ξ * e (2 * dot ξ (x - m₀)) := by
    have hrow : ∀ m : Vec p n,
        ∑ ξ : Vec p n, W f m ξ * (if y = 2 • m - x then e (2 * dot ξ (x - m)) else 0) =
        if m = m₀ then ∑ ξ : Vec p n, W f m ξ * e (2 * dot ξ (x - m)) else 0 := by
      intro m
      by_cases hm : m = m₀
      · have hy : y = 2 • m - x := (hm_iff m).mpr hm
        simp_rw [ite_true_of hy, ite_true_of hm]
      · have hy : y ≠ 2 • m - x := mt (hm_iff m).mp hm
        simp_rw [ite_false_of hy, ite_false_of hm, mul_zero, sum_const_zero]
    simp_rw [hrow]
    rw [sum_ite_eq' univ m₀, ite_true_of (mem_univ m₀)]
  rw [hsum_m]
  have hadd : ∀ x' : Vec p n, (x' - m₀) + (x - m₀) = x' - y := by
    intro x'
    ext i
    have hi := congr_fun h2m₀ i
    simp only [two_nsmul_apply, Pi.add_apply] at hi
    simp only [Pi.add_apply, Pi.sub_apply]
    linear_combination -hi
  have hWsum : ∑ ξ : Vec p n, W f m₀ ξ * e (2 * dot ξ (x - m₀)) =
      ((p : ℂ) ^ n)⁻¹ * ∑ x' : Vec p n,
        f (2 • m₀ - x') * star (f x') * ∑ ξ : Vec p n, e (2 * dot (x' - y) ξ) := by
    have hstep : ∀ ξ : Vec p n,
        W f m₀ ξ * e (2 * dot ξ (x - m₀)) =
        ((p : ℂ) ^ n)⁻¹ * ∑ x' : Vec p n,
          f (2 • m₀ - x') * star (f x') * e (2 * dot (x' - y) ξ) := by
      intro ξ
      unfold W
      rw [mul_assoc, sum_mul]
      refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) (sum_congr rfl fun x' _ => ?_)
      rw [mul_assoc, ← e_add]
      congr 2
      rw [← mul_add, ← dot_add_right, hadd x', dot_comm]
    have h1 : ∑ ξ : Vec p n, W f m₀ ξ * e (2 * dot ξ (x - m₀)) =
        ∑ ξ : Vec p n, ((p : ℂ) ^ n)⁻¹ * ∑ x' : Vec p n,
          f (2 • m₀ - x') * star (f x') * e (2 * dot (x' - y) ξ) :=
      sum_congr rfl fun ξ _ => hstep ξ
    rw [h1, ← mul_sum]
    refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) ?_
    rw [sum_comm]
    exact sum_congr rfl fun x' _ => (mul_sum _ _ _).symm
  rw [hWsum]
  have hcoll : ∑ x' : Vec p n,
        f (2 • m₀ - x') * star (f x') * ∑ ξ : Vec p n, e (2 * dot (x' - y) ξ) =
      f (2 • m₀ - y) * star (f y) * (p : ℂ) ^ n := by
    simp_rw [sum_e_two_dot hp, sub_eq_zero, mul_ite, mul_zero]
    rw [sum_ite_eq' univ y, ite_true_of (mem_univ y)]
  rw [hcoll]
  have hsub : 2 • m₀ - y = x := by rw [h2m₀]; abel
  rw [hsub]
  field_simp [hN]

private def P (Λ : Finset (Vec p n)) : Mat p n :=
  fun x y => ((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, e (dot η (x - y))

private lemma adjM_P (Λ : Finset (Vec p n)) : adjM (P Λ) = P Λ := by
  funext x y
  unfold adjM P
  rw [star_mul', star_inv_p_pow, star_sum_C]
  congr 1
  refine sum_congr rfl fun η _ => ?_
  rw [star_e, ← dot_neg_right, neg_sub]

private lemma mulM_P_P (Λ : Finset (Vec p n)) : mulM (P Λ) (P Λ) = P Λ := by
  have hN : ((p : ℂ) ^ n) ≠ 0 := N_ne_zero_C p n
  funext x z
  unfold mulM P
  have h1 : ∑ y : Vec p n,
        (((p : ℂ) ^ n)⁻¹ * ∑ η₁ ∈ Λ, e (dot η₁ (x - y))) *
        (((p : ℂ) ^ n)⁻¹ * ∑ η₂ ∈ Λ, e (dot η₂ (y - z))) =
      ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
        ∑ η₁ ∈ Λ, ∑ η₂ ∈ Λ, e (dot η₁ x - dot η₂ z) * ∑ y : Vec p n, e (dot (η₂ - η₁) y) := by
    have hterm : ∀ y : Vec p n,
        (((p : ℂ) ^ n)⁻¹ * ∑ η₁ ∈ Λ, e (dot η₁ (x - y))) *
        (((p : ℂ) ^ n)⁻¹ * ∑ η₂ ∈ Λ, e (dot η₂ (y - z))) =
        ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
          ∑ η₁ ∈ Λ, ∑ η₂ ∈ Λ, e (dot η₁ x - dot η₂ z) * e (dot (η₂ - η₁) y) := by
      intro y
      calc (((p : ℂ) ^ n)⁻¹ * ∑ η₁ ∈ Λ, e (dot η₁ (x - y))) *
            (((p : ℂ) ^ n)⁻¹ * ∑ η₂ ∈ Λ, e (dot η₂ (y - z)))
          = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
            ((∑ η₁ ∈ Λ, e (dot η₁ (x - y))) * (∑ η₂ ∈ Λ, e (dot η₂ (y - z)))) := by ring
        _ = _ := by
            congr 1
            rw [sum_mul_sum]
            refine sum_congr rfl fun η₁ _ => sum_congr rfl fun η₂ _ => ?_
            rw [← e_add, ← e_add]
            congr 1
            rw [dot_sub_right, dot_sub_right, dot_sub_left]
            ring
    simp_rw [hterm, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun η₁ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun η₂ _ => by rw [mul_sum]
  rw [h1]
  have h2 : ∑ η₁ ∈ Λ, ∑ η₂ ∈ Λ, e (dot η₁ x - dot η₂ z) * ∑ y : Vec p n, e (dot (η₂ - η₁) y) =
      (p : ℂ) ^ n * ∑ η₁ ∈ Λ, e (dot η₁ (x - z)) := by
    rw [mul_sum]
    refine sum_congr rfl fun η₁ hη₁ => ?_
    simp_rw [sum_e_dot, sub_eq_zero, mul_ite, mul_zero]
    rw [sum_ite_eq' Λ η₁, ite_true_of hη₁, ← dot_sub_right, mul_comm]
  rw [h2]
  field_simp [hN]

private lemma F_applyM_P (Λ : Finset (Vec p n)) (g : Vec p n → ℂ) (ζ : Vec p n) :
    F (applyM (P Λ) g) ζ = if ζ ∈ Λ then F g ζ else 0 := by
  have hN : ((p : ℂ) ^ n) ≠ 0 := N_ne_zero_C p n
  unfold F applyM P
  have h1 : ∑ x : Vec p n,
        (∑ y : Vec p n, (((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, e (dot η (x - y))) * g y) * e (-dot ζ x) =
      ((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, (∑ y : Vec p n, g y * e (-dot η y)) *
        ∑ x : Vec p n, e (dot (η - ζ) x) := by
    have hterm : ∀ x : Vec p n,
        (∑ y : Vec p n, (((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, e (dot η (x - y))) * g y) * e (-dot ζ x) =
        ((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, ∑ y : Vec p n, g y * e (-dot η y) * e (dot (η - ζ) x) := by
      intro x
      have hpull : (∑ y : Vec p n, (((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, e (dot η (x - y))) * g y) *
            e (-dot ζ x) =
          ((p : ℂ) ^ n)⁻¹ * ∑ y : Vec p n, ∑ η ∈ Λ,
            g y * e (-dot η y) * e (dot (η - ζ) x) := by
        rw [sum_mul, mul_sum]
        refine sum_congr rfl fun y _ => ?_
        rw [mul_assoc, mul_assoc, sum_mul]
        refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) (sum_congr rfl fun η _ => ?_)
        have hphase : e (dot η (x - y)) * e (-dot ζ x) = e (-dot η y) * e (dot (η - ζ) x) := by
          rw [← e_add, ← e_add]
          congr 1
          rw [dot_sub_right, dot_sub_left]
          ring
        calc e (dot η (x - y)) * (g y * e (-dot ζ x))
            = g y * (e (dot η (x - y)) * e (-dot ζ x)) := by ring
          _ = g y * (e (-dot η y) * e (dot (η - ζ) x)) := by rw [hphase]
          _ = _ := by ring
      rw [hpull, sum_comm]
    simp_rw [hterm, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun η _ => ?_
    rw [sum_comm]
    have hpull2 : ∑ y : Vec p n, ∑ x : Vec p n, g y * e (-dot η y) * e (dot (η - ζ) x) =
        ∑ y : Vec p n, (g y * e (-dot η y)) * ∑ x : Vec p n, e (dot (η - ζ) x) :=
      sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
    rw [hpull2, ← sum_mul]
  rw [h1]
  have hcoll : ∑ η ∈ Λ, (∑ y : Vec p n, g y * e (-dot η y)) *
        ∑ x : Vec p n, e (dot (η - ζ) x) =
      if ζ ∈ Λ then (∑ y : Vec p n, g y * e (-dot ζ y)) * (p : ℂ) ^ n else 0 := by
    simp_rw [sum_e_dot, sub_eq_zero, mul_ite, mul_zero]
    exact sum_ite_eq' Λ ζ _
  rw [hcoll]
  split_ifs with hζ
  · field_simp [hN]
  · simp

private lemma l2Sq_applyM_P_le (Λ : Finset (Vec p n)) (g : Vec p n → ℂ) :
    l2Sq (applyM (P Λ) g) ≤ l2Sq g := by
  rw [← sum_norm_sq_F, ← sum_norm_sq_F]
  refine sum_le_sum fun ζ _ => ?_
  rw [F_applyM_P]
  split_ifs
  · exact le_rfl
  · simp

private lemma trM_P_R (hp : 5 ≤ p) (Λ : Finset (Vec p n)) (m ξ : Vec p n) :
    trM (mulM (P Λ) (R m ξ)) = if ξ ∈ Λ then 1 else 0 := by
  have hN : ((p : ℂ) ^ n) ≠ 0 := N_ne_zero_C p n
  unfold trM mulM P R
  have h1 : ∀ x : Vec p n,
      ∑ y : Vec p n, (((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, e (dot η (x - y))) *
        (if x = 2 • m - y then e (2 * dot ξ (y - m)) else 0) =
      ((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, e (2 * dot (ξ - η) (m - x)) := by
    intro x
    have hiff : ∀ y : Vec p n, (x = 2 • m - y) ↔ (y = 2 • m - x) := fun y =>
      ⟨fun h => by rw [h]; exact (sub_sub_cancel (2 • m) y).symm,
       fun h => by rw [h]; exact (sub_sub_cancel (2 • m) x).symm⟩
    have hpt : ∀ y : Vec p n,
        (((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, e (dot η (x - y))) *
          (if x = 2 • m - y then e (2 * dot ξ (y - m)) else 0) =
        if y = 2 • m - x then
          (((p : ℂ) ^ n)⁻¹ * ∑ η ∈ Λ, e (dot η (x - y))) * e (2 * dot ξ (y - m))
        else 0 := by
      intro y
      by_cases hy : y = 2 • m - x
      · rw [ite_true_of hy, ite_true_of ((hiff y).mpr hy)]
      · rw [ite_false_of hy, ite_false_of (mt (hiff y).mp hy), mul_zero]
    simp_rw [hpt, sum_ite_eq', mem_univ, ite_true]
    rw [mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun η _ => ?_
    rw [← e_add]
    congr 1
    have hxy : x - (2 • m - x) = -(2 • (m - x)) := by
      ext i; simp only [Pi.sub_apply, Pi.neg_apply, two_nsmul_apply]; ring
    have hym : (2 • m - x) - m = m - x := by
      ext i; simp only [Pi.sub_apply, two_nsmul_apply]; ring
    rw [hxy, hym, dot_neg_right, dot_nsmul_right, dot_sub_left]
    simp only [Nat.cast_ofNat]
    ring
  simp_rw [h1, ← mul_sum]
  rw [sum_comm]
  have hinner : ∀ η : Vec p n,
      ∑ x : Vec p n, e (2 * dot (ξ - η) (m - x)) =
        if η = ξ then (p : ℂ) ^ n else 0 := by
    intro η
    have hsum := Fintype.sum_equiv (Equiv.subLeft m)
      (fun x => e (2 * dot (ξ - η) (m - x)))
      (fun y => e (2 * dot (ξ - η) y))
      (fun _ => rfl)
    rw [hsum, sum_e_two_dot hp]
    by_cases hη : η = ξ
    · have h0 : ξ - η = 0 := sub_eq_zero.mpr hη.symm
      rw [ite_true_of h0, ite_true_of hη]
    · have hne : ξ - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
      rw [ite_false_of hne, ite_false_of hη]
  simp_rw [hinner]
  rw [sum_ite_eq' Λ ξ]
  by_cases hξ : ξ ∈ Λ
  · rw [ite_true_of hξ, ite_true_of hξ]
    exact inv_mul_cancel₀ hN
  · rw [ite_false_of hξ, ite_false_of hξ, mul_zero]

private lemma norm_trM_P_R_five (hp : 5 ≤ p) (Λ : Finset (Vec p n))
    (z ξ : Fin 5 → Vec p n) :
    ‖trM (mulM (P Λ)
      (mulM (mulM (R (z 0) (ξ 0)) (R (z 1) (ξ 1)))
        (mulM (R (z 2) (ξ 2)) (mulM (R (z 3) (ξ 3)) (R (z 4) (ξ 4))))))‖ =
      if ξ 0 - ξ 1 + ξ 2 - ξ 3 + ξ 4 ∈ Λ then 1 else 0 := by
  have h1 := mulM_R_three (z 0, ξ 0) (z 1, ξ 1) (z 2, ξ 2)
  have h2 := mulM_R_three
    (z 0 + z 2 - z 1, ξ 0 + ξ 2 - ξ 1) (z 3, ξ 3) (z 4, ξ 4)
  have hassoc :
      mulM (mulM (R (z 0) (ξ 0)) (R (z 1) (ξ 1)))
        (mulM (R (z 2) (ξ 2)) (mulM (R (z 3) (ξ 3)) (R (z 4) (ξ 4)))) =
      mulM (mulM (mulM (mulM (R (z 0) (ξ 0)) (R (z 1) (ξ 1))) (R (z 2) (ξ 2)))
        (R (z 3) (ξ 3))) (R (z 4) (ξ 4)) := by
    simp only [mulM_assoc]
  rw [hassoc, h1, mulM_smul_left, mulM_smul_left, h2, mulM_smul_right, mulM_smul_right,
    trM_smul, trM_smul, norm_mul, norm_mul, norm_e, norm_e, one_mul, one_mul]
  have hfreq : ξ 0 + ξ 2 - ξ 1 + ξ 4 - ξ 3 = ξ 0 - ξ 1 + ξ 2 - ξ 3 + ξ 4 := by abel
  rw [hfreq, trM_P_R hp]
  split_ifs <;> simp

/-! ### Key analytic estimates for `A` -/

private lemma applyM_Op_S {S : Finset (Vec p n × Vec p n)}
    (c : Vec p n × Vec p n → ℂ) (g : Vec p n → ℂ) (x : Vec p n) :
    applyM (Op (fun w => if w ∈ S then c w else 0)) g x =
      ((p : ℂ) ^ n)⁻¹ * ∑ w ∈ S, c w * applyM (R w.1 w.2) g x := by
  unfold applyM Op
  simp_rw [mul_assoc, ← mul_sum]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm]
  have hpt : ∀ w : Vec p n × Vec p n,
      ∑ y : Vec p n, (if w ∈ S then c w else 0) * R w.1 w.2 x y * g y =
      if w ∈ S then c w * ∑ y : Vec p n, R w.1 w.2 x y * g y else 0 := by
    intro w
    by_cases hw : w ∈ S
    · simp only [ite_true_of hw, mul_sum, mul_assoc]
    · simp only [ite_false_of hw, zero_mul, sum_const_zero]
  simp_rw [hpt, sum_ite_mem, univ_inter]

private lemma l2Sq_applyM_A_le {S : Finset (Vec p n × Vec p n)}
    (hScard : (S.card : ℝ) ≤ (p : ℝ) ^ n) {c : Vec p n × Vec p n → ℂ}
    (hc : ∀ w ∈ S, ‖c w‖ = 1) (g : Vec p n → ℂ) :
    l2Sq (applyM (Op (fun w => if w ∈ S then c w else 0)) g) ≤ l2Sq g := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  set A := Op (fun w => if w ∈ S then c w else 0)
  have hsqrt : Real.sqrt (l2Sq (applyM A g)) ≤ Real.sqrt (l2Sq g) := by
    have hscale : l2Sq (applyM A g) =
        (((p : ℝ) ^ n)⁻¹) ^ 2 * l2Sq (fun x => ∑ w ∈ S, c w * applyM (R w.1 w.2) g x) := by
      unfold l2Sq
      have hpt : ∀ x : Vec p n, ‖applyM A g x‖ ^ 2 =
          (((p : ℝ) ^ n)⁻¹) ^ 2 * ‖∑ w ∈ S, c w * applyM (R w.1 w.2) g x‖ ^ 2 := by
        intro x
        rw [applyM_Op_S, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, mul_pow]
      simp_rw [hpt, ← mul_sum]
      ring
    rw [hscale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hsum := sqrt_l2Sq_sum_le S (fun w x => c w * applyM (R w.1 w.2) g x)
    have hterm : ∀ w ∈ S,
        Real.sqrt (l2Sq (fun x => c w * applyM (R w.1 w.2) g x)) = Real.sqrt (l2Sq g) := by
      intro w hw
      have h1 : l2Sq (fun x => c w * applyM (R w.1 w.2) g x) = l2Sq (applyM (R w.1 w.2) g) := by
        unfold l2Sq
        congr 1
        exact sum_congr rfl fun x _ => by rw [norm_mul, hc w hw, one_mul]
      rw [h1, l2Sq_applyM_R]
    calc ((p : ℝ) ^ n)⁻¹ * Real.sqrt (l2Sq (fun x => ∑ w ∈ S, c w * applyM (R w.1 w.2) g x))
        ≤ ((p : ℝ) ^ n)⁻¹ * ∑ w ∈ S, Real.sqrt (l2Sq (fun x => c w * applyM (R w.1 w.2) g x)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((p : ℝ) ^ n)⁻¹ * ((S.card : ℝ) * Real.sqrt (l2Sq g)) := by
          rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
      _ = ((S.card : ℝ) / (p : ℝ) ^ n) * Real.sqrt (l2Sq g) := by ring
      _ ≤ 1 * Real.sqrt (l2Sq g) :=
          mul_le_mul_of_nonneg_right ((div_le_one hN).mpr hScard) (Real.sqrt_nonneg _)
      _ = Real.sqrt (l2Sq g) := one_mul _
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt
  rwa [Real.mul_self_sqrt (l2Sq_nonneg _), Real.mul_self_sqrt (l2Sq_nonneg _)] at hsq

private lemma norm_innerV_applyM_A_le (hp : 5 ≤ p)
    {S : Finset (Vec p n × Vec p n)} (hScard : (S.card : ℝ) ≤ (p : ℝ) ^ n)
    {c : Vec p n × Vec p n → ℂ} (hc : ∀ w ∈ S, ‖c w‖ = 1)
    {g h : Vec p n → ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (hg : ∀ ξ, ‖F g ξ‖ ≤ τ) :
    ‖innerV (applyM (Op (fun w => if w ∈ S then c w else 0)) g) h‖ ≤
      τ * Real.sqrt ((S.image Prod.snd).card : ℝ) * Real.sqrt (l2Sq h) := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  have hNC : ((p : ℂ) ^ n) ≠ 0 := N_ne_zero_C p n
  set A := Op (fun w => if w ∈ S then c w else 0)
  set Ξ := S.image Prod.snd
  let α : Vec p n → Vec p n → ℂ := fun ξ ζ =>
    ((p : ℂ) ^ n)⁻¹ * ∑ w ∈ S.filter (fun w => w.2 = ξ), c w * e (2 * dot (ξ - ζ) w.1)
  have hFA : ∀ ζ : Vec p n, F (applyM A g) ζ = ∑ ξ ∈ Ξ, F g (2 • ξ - ζ) * α ξ ζ := by
    intro ζ
    have hlin : F (applyM A g) ζ =
        ((p : ℂ) ^ n)⁻¹ * ∑ w ∈ S, c w * F (applyM (R w.1 w.2) g) ζ := by
      unfold F
      have h1 : ∑ x : Vec p n, applyM A g x * e (-dot ζ x) =
          ((p : ℂ) ^ n)⁻¹ * ∑ w ∈ S, c w * ∑ x : Vec p n, applyM (R w.1 w.2) g x * e (-dot ζ x) := by
        have hpt : ∀ x : Vec p n, applyM A g x * e (-dot ζ x) =
            ((p : ℂ) ^ n)⁻¹ * ∑ w ∈ S, c w * (applyM (R w.1 w.2) g x * e (-dot ζ x)) := by
          intro x
          rw [applyM_Op_S, mul_assoc, sum_mul]
          congr 1
          exact sum_congr rfl fun w _ => by ring
        simp_rw [hpt, ← mul_sum]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun w _ => (mul_sum _ _ _).symm
      rw [h1, mul_left_comm, mul_sum]
      congr 1
      exact sum_congr rfl fun w _ => by ring
    rw [hlin]
    simp_rw [F_applyM_R]
    have hfib : ∑ w ∈ S, c w * (e (2 * dot (w.2 - ζ) w.1) * F g (2 • w.2 - ζ)) =
        ∑ ξ ∈ Ξ, ∑ w ∈ S.filter (fun w => w.2 = ξ),
          c w * (e (2 * dot (w.2 - ζ) w.1) * F g (2 • w.2 - ζ)) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem Prod.snd hw) _
    rw [hfib, mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    dsimp only [α]
    rw [mul_left_comm]
    refine congrArg (((p : ℂ) ^ n)⁻¹ * ·) ?_
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have hξ : w.2 = ξ := (mem_filter.mp hw).2
    rw [hξ]; ring
  have hα_parseval : ∀ ξ ∈ Ξ,
      ∑ ζ : Vec p n, ‖α ξ ζ‖ ^ 2 =
        ((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ) := by
    intro ξ _
    set Sξ := S.filter (fun w => w.2 = ξ)
    have hC : ∑ ζ : Vec p n, α ξ ζ * star (α ξ ζ) =
        ((p : ℂ) ^ n)⁻¹ * (Sξ.card : ℂ) := by
      dsimp only [α]
      have hterm : ∀ ζ : Vec p n,
          (((p : ℂ) ^ n)⁻¹ * ∑ w ∈ Sξ, c w * e (2 * dot (ξ - ζ) w.1)) *
            star (((p : ℂ) ^ n)⁻¹ * ∑ w' ∈ Sξ, c w' * e (2 * dot (ξ - ζ) w'.1)) =
          ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
            ∑ w ∈ Sξ, ∑ w' ∈ Sξ, c w * star (c w') * e (2 * dot (w.1 - w'.1) (ξ - ζ)) := by
        intro ζ
        rw [star_mul', star_inv_p_pow, star_sum_C]
        calc (((p : ℂ) ^ n)⁻¹ * ∑ w ∈ Sξ, c w * e (2 * dot (ξ - ζ) w.1)) *
              (((p : ℂ) ^ n)⁻¹ * ∑ w' ∈ Sξ, star (c w' * e (2 * dot (ξ - ζ) w'.1)))
            = ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
              ((∑ w ∈ Sξ, c w * e (2 * dot (ξ - ζ) w.1)) *
                (∑ w' ∈ Sξ, star (c w' * e (2 * dot (ξ - ζ) w'.1)))) := by ring
          _ = _ := by
              congr 1
              rw [sum_mul_sum]
              refine sum_congr rfl fun w _ => sum_congr rfl fun w' _ => ?_
              rw [star_mul', star_e]
              have hphase : e (2 * dot (ξ - ζ) w.1) * e (-(2 * dot (ξ - ζ) w'.1)) =
                  e (2 * dot (w.1 - w'.1) (ξ - ζ)) := by
                rw [← e_add]
                congr 1
                rw [dot_comm (ξ - ζ) w.1, dot_comm (ξ - ζ) w'.1, dot_sub_left]
                ring
              calc c w * e (2 * dot (ξ - ζ) w.1) *
                    (star (c w') * e (-(2 * dot (ξ - ζ) w'.1)))
                  = c w * star (c w') * (e (2 * dot (ξ - ζ) w.1) * e (-(2 * dot (ξ - ζ) w'.1))) :=
                    by ring
                _ = _ := by rw [hphase]
      have hsum_term : ∑ ζ : Vec p n, α ξ ζ * star (α ξ ζ) =
          ∑ ζ : Vec p n, ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
            ∑ w ∈ Sξ, ∑ w' ∈ Sξ, c w * star (c w') * e (2 * dot (w.1 - w'.1) (ξ - ζ)) :=
        sum_congr rfl fun ζ _ => hterm ζ
      rw [hsum_term, ← mul_sum]
      rw [sum_comm]
      have hswap : ∑ w ∈ Sξ, ∑ ζ : Vec p n, ∑ w' ∈ Sξ,
            c w * star (c w') * e (2 * dot (w.1 - w'.1) (ξ - ζ)) =
          ∑ w ∈ Sξ, ∑ w' ∈ Sξ, c w * star (c w') *
            ∑ ζ : Vec p n, e (2 * dot (w.1 - w'.1) (ξ - ζ)) := by
        refine sum_congr rfl fun w _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun w' _ => by rw [mul_sum]
      rw [hswap]
      have hinner : ∑ w ∈ Sξ, ∑ w' ∈ Sξ, c w * star (c w') *
            ∑ ζ : Vec p n, e (2 * dot (w.1 - w'.1) (ξ - ζ)) =
          (p : ℂ) ^ n * (Sξ.card : ℂ) := by
        have hdiag : ∀ w ∈ Sξ, ∑ w' ∈ Sξ, c w * star (c w') *
              ∑ ζ : Vec p n, e (2 * dot (w.1 - w'.1) (ξ - ζ)) = (p : ℂ) ^ n := by
          intro w hw
          have hsub : ∀ w' ∈ Sξ,
              ∑ ζ : Vec p n, e (2 * dot (w.1 - w'.1) (ξ - ζ)) =
                if w' = w then (p : ℂ) ^ n else 0 := by
            intro w' hw'
            rw [Fintype.sum_equiv (Equiv.subLeft ξ)
              (fun ζ => e (2 * dot (w.1 - w'.1) (ξ - ζ)))
              (fun y => e (2 * dot (w.1 - w'.1) y)) (fun _ => rfl), sum_e_two_dot hp]
            by_cases heq : w' = w
            · have h0 : w.1 - w'.1 = 0 := by rw [heq, sub_self]
              rw [ite_true_of h0, ite_true_of heq]
            · have hne : w.1 - w'.1 ≠ 0 := by
                intro h0
                apply heq
                exact Prod.ext (sub_eq_zero.mp h0).symm
                  ((mem_filter.mp hw').2.trans (mem_filter.mp hw).2.symm)
              rw [ite_false_of hne, ite_false_of heq]
          rw [sum_congr rfl fun w' hw' => by rw [hsub w' hw', mul_ite, mul_zero]]
          rw [sum_ite_eq' Sξ w, ite_true_of hw]
          have hcw : c w * star (c w) = 1 := by
            rw [mul_star_eq_norm_sq, hc w (mem_filter.mp hw).1]; norm_num
          rw [hcw, one_mul]
        rw [sum_congr rfl hdiag, sum_const, nsmul_eq_mul, mul_comm]
      rw [hinner]
      field_simp [hNC]
    have hre := congrArg Complex.re hC
    have hlhs : (∑ ζ : Vec p n, α ξ ζ * star (α ξ ζ)).re = ∑ ζ : Vec p n, ‖α ξ ζ‖ ^ 2 := by
      rw [Complex.re_sum]
      exact sum_congr rfl fun ζ _ => mul_star_re _
    have hrhs : (((p : ℂ) ^ n)⁻¹ * (Sξ.card : ℂ)).re = ((p : ℝ) ^ n)⁻¹ * (Sξ.card : ℝ) := by
      have hcast : ((p : ℂ) ^ n)⁻¹ * (Sξ.card : ℂ) =
          ((((p : ℝ) ^ n)⁻¹ * (Sξ.card : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    linarith
  rw [← sum_F_mul_star_F]
  simp_rw [hFA, sum_mul]
  rw [sum_comm]
  have htri : ‖∑ ξ ∈ Ξ, ∑ ζ : Vec p n, F g (2 • ξ - ζ) * α ξ ζ * star (F h ζ)‖ ≤
      τ * ∑ ξ ∈ Ξ, ∑ ζ : Vec p n, ‖α ξ ζ‖ * ‖F h ζ‖ := by
    calc ‖∑ ξ ∈ Ξ, ∑ ζ : Vec p n, F g (2 • ξ - ζ) * α ξ ζ * star (F h ζ)‖
        ≤ ∑ ξ ∈ Ξ, ‖∑ ζ : Vec p n, F g (2 • ξ - ζ) * α ξ ζ * star (F h ζ)‖ := norm_sum_le _ _
      _ ≤ ∑ ξ ∈ Ξ, ∑ ζ : Vec p n, ‖F g (2 • ξ - ζ) * α ξ ζ * star (F h ζ)‖ :=
          sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ ∑ ξ ∈ Ξ, ∑ ζ : Vec p n, τ * (‖α ξ ζ‖ * ‖F h ζ‖) := by
          refine sum_le_sum fun ξ _ => sum_le_sum fun ζ _ => ?_
          rw [norm_mul, norm_mul, norm_star, mul_assoc]
          exact mul_le_mul_of_nonneg_right (hg _) (by positivity)
      _ = τ * ∑ ξ ∈ Ξ, ∑ ζ : Vec p n, ‖α ξ ζ‖ * ‖F h ζ‖ := by
          simp_rw [← mul_sum]
  have hcs1 : ∀ ξ ∈ Ξ,
      ∑ ζ : Vec p n, ‖α ξ ζ‖ * ‖F h ζ‖ ≤
        Real.sqrt (((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ)) *
          Real.sqrt (l2Sq h) := by
    intro ξ hξ
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Vec p n))
      (fun ζ => ‖α ξ ζ‖) (fun ζ => ‖F h ζ‖)
    rw [hα_parseval ξ hξ, sum_norm_sq_F] at h1
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le h1
  have hsum_fib : ∑ ξ ∈ Ξ, ((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ) =
      ((p : ℝ) ^ n)⁻¹ * (S.card : ℝ) := by
    rw [← mul_sum]
    congr 1
    have hnat : ∑ ξ ∈ Ξ, (S.filter (fun w => w.2 = ξ)).card = S.card := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := Prod.snd) (s := S) (t := Ξ) (fun w hw => mem_image_of_mem Prod.snd hw)).symm
    exact_mod_cast hnat
  have hcs2 : ∑ ξ ∈ Ξ, Real.sqrt (((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ)) ≤
      Real.sqrt (Ξ.card : ℝ) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Ξ (fun _ => (1 : ℝ))
      (fun ξ => Real.sqrt (((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ)))
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h1
    have hsq_pt : ∀ ξ : Vec p n,
        Real.sqrt (((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ)) ^ 2 =
          ((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ) := fun ξ =>
      Real.sq_sqrt (by positivity)
    have hsq : ∑ ξ ∈ Ξ,
          Real.sqrt (((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ)) ^ 2 =
        ((p : ℝ) ^ n)⁻¹ * (S.card : ℝ) := by
      rw [sum_congr rfl fun ξ _ => hsq_pt ξ, hsum_fib]
    rw [hsq] at h1
    have hle1 : ((p : ℝ) ^ n)⁻¹ * (S.card : ℝ) ≤ 1 := by
      calc ((p : ℝ) ^ n)⁻¹ * (S.card : ℝ)
          ≤ ((p : ℝ) ^ n)⁻¹ * (p : ℝ) ^ n := mul_le_mul_of_nonneg_left hScard (by positivity)
        _ = 1 := inv_mul_cancel₀ hN.ne'
    have h2 : (∑ ξ ∈ Ξ, Real.sqrt (((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ))) ^ 2 ≤
        (Ξ.card : ℝ) := by
      calc _ ≤ (Ξ.card : ℝ) * (((p : ℝ) ^ n)⁻¹ * (S.card : ℝ)) := h1
        _ ≤ (Ξ.card : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 (by positivity)
        _ = (Ξ.card : ℝ) := mul_one _
    exact Real.le_sqrt_of_sq_le h2
  calc ‖∑ ξ ∈ Ξ, ∑ ζ : Vec p n, F g (2 • ξ - ζ) * α ξ ζ * star (F h ζ)‖
      ≤ τ * ∑ ξ ∈ Ξ, ∑ ζ : Vec p n, ‖α ξ ζ‖ * ‖F h ζ‖ := htri
    _ ≤ τ * ∑ ξ ∈ Ξ,
          Real.sqrt (((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ)) *
            Real.sqrt (l2Sq h) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hcs1) hτ
    _ = τ * ((∑ ξ ∈ Ξ,
          Real.sqrt (((p : ℝ) ^ n)⁻¹ * ((S.filter (fun w => w.2 = ξ)).card : ℝ))) *
            Real.sqrt (l2Sq h)) := by rw [← sum_mul]
    _ ≤ τ * (Real.sqrt (Ξ.card : ℝ) * Real.sqrt (l2Sq h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcs2 (Real.sqrt_nonneg _)) hτ
    _ = τ * Real.sqrt (Ξ.card : ℝ) * Real.sqrt (l2Sq h) := by ring

private lemma mulM_Op_R_Op {S : Finset (Vec p n × Vec p n)}
    (c : Vec p n × Vec p n → ℂ) (w : Vec p n × Vec p n) :
    mulM (mulM (Op (fun z => if z ∈ S then c z else 0)) (R w.1 w.2))
      (Op (fun z => if z ∈ S then c z else 0)) =
      fun x y => (((p : ℂ) ^ n) ^ 2)⁻¹ * ∑ z ∈ S ×ˢ S,
        c z.1 * c z.2 * e (2 * symp (z.1 - w) (z.2 - w)) *
          R (z.1.1 + z.2.1 - w.1) (z.1.2 + z.2.2 - w.2) x y := by
  let aS : Vec p n × Vec p n → ℂ := fun z => if z ∈ S then c z else 0
  change mulM (mulM (Op aS) (R w.1 w.2)) (Op aS) = _
  rw [mulM_Op_left, mulM_Op_right]
  have hinner : ∀ z₂ : Vec p n × Vec p n,
      mulM (fun x y => ((p : ℂ) ^ n)⁻¹ * ∑ z₁, aS z₁ * mulM (R z₁.1 z₁.2) (R w.1 w.2) x y)
        (R z₂.1 z₂.2) =
      fun x y => ((p : ℂ) ^ n)⁻¹ * ∑ z₁,
        aS z₁ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y := by
    intro z₂
    rw [mulM_smul_left, mulM_sum_left]
    funext x y; congr 1
    exact sum_congr rfl fun z₁ _ => by rw [mulM_smul_left]
  funext x y
  simp_rw [hinner]
  have hpull : ((p : ℂ) ^ n)⁻¹ * ∑ z₂, aS z₂ * (((p : ℂ) ^ n)⁻¹ *
        ∑ z₁, aS z₁ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y) =
      (((p : ℂ) ^ n) ^ 2)⁻¹ * ∑ z₁, ∑ z₂,
        aS z₁ * aS z₂ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y := by
    simp_rw [mul_left_comm (aS _), ← mul_sum, ← mul_assoc]
    rw [show ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ = (((p : ℂ) ^ n) ^ 2)⁻¹ by rw [sq, mul_inv]]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun z₁ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun z₂ _ => by ring
  rw [hpull]
  congr 1
  have hfilt : ∑ z₁ : Vec p n × Vec p n, ∑ z₂ : Vec p n × Vec p n,
        aS z₁ * aS z₂ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y =
      ∑ z₁ ∈ S, ∑ z₂ ∈ S,
        c z₁ * c z₂ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y := by
    have h1 : ∀ z₁ : Vec p n × Vec p n,
        ∑ z₂ : Vec p n × Vec p n,
          aS z₁ * aS z₂ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y =
        if z₁ ∈ S then ∑ z₂ ∈ S,
          c z₁ * c z₂ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y else 0 := by
      intro z₁
      by_cases hz₁ : z₁ ∈ S
      · rw [ite_true_of hz₁]
        have h2 : ∀ z₂ : Vec p n × Vec p n,
            aS z₁ * aS z₂ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y =
            if z₂ ∈ S then
              c z₁ * c z₂ * mulM (mulM (R z₁.1 z₁.2) (R w.1 w.2)) (R z₂.1 z₂.2) x y else 0 := by
          intro z₂; dsimp only [aS]
          by_cases hz₂ : z₂ ∈ S
          · rw [ite_true_of hz₁, ite_true_of hz₂, ite_true_of hz₂]
          · rw [ite_false_of hz₂, ite_false_of hz₂, mul_zero, zero_mul]
        simp_rw [h2, sum_ite_mem, univ_inter]
      · dsimp only [aS]
        simp_rw [ite_false_of hz₁, zero_mul, sum_const_zero]
    simp_rw [h1, sum_ite_mem, univ_inter]
  rw [hfilt, ← sum_product']
  refine sum_congr rfl fun z _ => ?_
  rw [mulM_R_three]; ring

private lemma hsSq_A_Op_A_le (hp : 5 ≤ p)
    {S : Finset (Vec p n × Vec p n)} (hScard : (S.card : ℝ) ≤ (p : ℝ) ^ n)
    {K : ℝ} (hK : (((S ×ˢ S).image (fun z => z.1 + z.2)).card : ℝ) ≤ K * (p : ℝ) ^ n)
    {c : Vec p n × Vec p n → ℂ} (hc : ∀ w ∈ S, ‖c w‖ = 1)
    {d : Vec p n × Vec p n → ℂ} {ε : ℝ} (_hε : 0 ≤ ε) (hd : ∀ w, ‖d w‖ ≤ ε) :
    hsSq (mulM (mulM (Op (fun w => if w ∈ S then c w else 0)) (Op d))
      (Op (fun w => if w ∈ S then c w else 0))) ≤ ε ^ 2 * K := by
  have hN : (0 : ℝ) < (p : ℝ) ^ n := N_pos p n
  set A := Op (fun w => if w ∈ S then c w else 0)
  set SS := (S ×ˢ S).image (fun z => z.1 + z.2)
  let G : (Vec p n × Vec p n) → (Vec p n × Vec p n) → ℂ := fun s w =>
    ∑ z ∈ (S ×ˢ S).filter (fun z => z.1 + z.2 = s),
      c z.1 * c z.2 * e (2 * symp z.1 s) * e (-4 * symp z.1 w)
  have hcoeff : ∀ w : Vec p n × Vec p n,
      trM (mulM (mulM (mulM A (Op d)) A) (R w.1 w.2)) =
        (((p : ℂ) ^ n) ^ 2)⁻¹ * ∑ s ∈ SS, d (s - w) * e (-2 * symp w s) * G s w := by
    intro w
    have hcyc : trM (mulM (mulM (mulM A (Op d)) A) (R w.1 w.2)) =
        trM (mulM (Op d) (mulM (mulM A (R w.1 w.2)) A)) := by
      rw [mulM_assoc, mulM_assoc, trM_comm A]
      simp only [mulM_assoc]
    rw [hcyc, mulM_Op_R_Op c w, mulM_smul_right, mulM_sum_right, trM_smul, trM_sum]
    congr 1
    have hterm : ∀ z : (Vec p n × Vec p n) × (Vec p n × Vec p n),
        trM (mulM (Op d) (fun x y => c z.1 * c z.2 * e (2 * symp (z.1 - w) (z.2 - w)) *
          R (z.1.1 + z.2.1 - w.1) (z.1.2 + z.2.2 - w.2) x y)) =
        c z.1 * c z.2 * e (2 * symp (z.1 - w) (z.2 - w)) * d (z.1 + z.2 - w) := by
      intro z
      rw [mulM_smul_right, trM_smul]
      exact congrArg _ (trM_mulM_Op_R hp d (z.1 + z.2 - w))
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z : (Vec p n × Vec p n) × (Vec p n × Vec p n) => z.1 + z.2)
      (f := fun z : (Vec p n × Vec p n) × (Vec p n × Vec p n) =>
        c z.1 * c z.2 * e (2 * symp (z.1 - w) (z.2 - w)) * d (z.1 + z.2 - w))
      (s := S ×ˢ S) (t := SS) (fun z hz => mem_image_of_mem _ hz)]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [G]
    rw [mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have hs : z.1 + z.2 = s := (mem_filter.mp hz).2
    have hz2 : z.2 = s - z.1 := eq_sub_of_add_eq' hs
    have hsymp : 2 * symp (z.1 - w) (z.2 - w) =
        -2 * symp w s + 2 * symp z.1 s + (-4 * symp z.1 w) := by
      rw [hz2, symp_sub_left, symp_sub_right, symp_sub_right, symp_sub_right, symp_sub_right,
        symp_self, symp_self]
      have hanti : symp w z.1 = -symp z.1 w := by simp [symp]
      rw [hanti]; ring
    rw [hs, hsymp, e_add, e_add]
    ring
  have hG_parseval : ∀ s ∈ SS,
      ∑ w : Vec p n × Vec p n, ‖G s w‖ ^ 2 =
        ((p : ℝ) ^ n) ^ 2 * (((S ×ˢ S).filter (fun z => z.1 + z.2 = s)).card : ℝ) := by
    intro s _
    set F_s := (S ×ˢ S).filter (fun z => z.1 + z.2 = s)
    have hC : ∑ w : Vec p n × Vec p n, G s w * star (G s w) =
        ((p : ℂ) ^ n) ^ 2 * (F_s.card : ℂ) := by
      dsimp only [G]
      have hterm : ∀ w : Vec p n × Vec p n,
          (∑ z ∈ F_s, c z.1 * c z.2 * e (2 * symp z.1 s) * e (-4 * symp z.1 w)) *
            star (∑ z' ∈ F_s, c z'.1 * c z'.2 * e (2 * symp z'.1 s) * e (-4 * symp z'.1 w)) =
          ∑ z ∈ F_s, ∑ z' ∈ F_s,
            (c z.1 * c z.2 * e (2 * symp z.1 s)) * star (c z'.1 * c z'.2 * e (2 * symp z'.1 s)) *
              e (-4 * symp (z.1 - z'.1) w) := by
        intro w
        rw [star_sum_C, sum_mul_sum]
        refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
        rw [star_mul', star_e]
        have hphase : e (-4 * symp z.1 w) * e (-(-4 * symp z'.1 w)) =
            e (-4 * symp (z.1 - z'.1) w) := by
          rw [← e_add]
          congr 1
          rw [symp_sub_left]; ring
        calc c z.1 * c z.2 * e (2 * symp z.1 s) * e (-4 * symp z.1 w) *
              (star (c z'.1 * c z'.2 * e (2 * symp z'.1 s)) * e (-(-4 * symp z'.1 w)))
            = (c z.1 * c z.2 * e (2 * symp z.1 s)) * star (c z'.1 * c z'.2 * e (2 * symp z'.1 s)) *
              (e (-4 * symp z.1 w) * e (-(-4 * symp z'.1 w))) := by ring
          _ = _ := by rw [hphase]
      have hsum_term : ∑ w : Vec p n × Vec p n, G s w * star (G s w) =
          ∑ w : Vec p n × Vec p n, ∑ z ∈ F_s, ∑ z' ∈ F_s,
            (c z.1 * c z.2 * e (2 * symp z.1 s)) * star (c z'.1 * c z'.2 * e (2 * symp z'.1 s)) *
              e (-4 * symp (z.1 - z'.1) w) :=
        sum_congr rfl fun w _ => hterm w
      rw [hsum_term]
      rw [sum_comm]
      have hswap : ∑ z ∈ F_s, ∑ w : Vec p n × Vec p n, ∑ z' ∈ F_s,
            (c z.1 * c z.2 * e (2 * symp z.1 s)) * star (c z'.1 * c z'.2 * e (2 * symp z'.1 s)) *
              e (-4 * symp (z.1 - z'.1) w) =
          ∑ z ∈ F_s, ∑ z' ∈ F_s,
            (c z.1 * c z.2 * e (2 * symp z.1 s)) * star (c z'.1 * c z'.2 * e (2 * symp z'.1 s)) *
              ∑ w : Vec p n × Vec p n, e (-4 * symp (z.1 - z'.1) w) := by
        refine sum_congr rfl fun z _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun z' _ => by rw [mul_sum]
      rw [hswap]
      have hdiag : ∀ z ∈ F_s,
          ∑ z' ∈ F_s,
            (c z.1 * c z.2 * e (2 * symp z.1 s)) * star (c z'.1 * c z'.2 * e (2 * symp z'.1 s)) *
              ∑ w : Vec p n × Vec p n, e (-4 * symp (z.1 - z'.1) w) = ((p : ℂ) ^ n) ^ 2 := by
        intro z hz
        have hsub : ∀ z' ∈ F_s,
            ∑ w : Vec p n × Vec p n, e (-4 * symp (z.1 - z'.1) w) =
              if z' = z then ((p : ℂ) ^ n) ^ 2 else 0 := by
          intro z' hz'
          rw [sum_e_neg_four_symp hp]
          by_cases heq : z' = z
          · subst heq; rw [ite_true_of rfl, ite_true_of rfl]
          · have hne : z.1 ≠ z'.1 := by
              intro h1
              apply heq
              have hs1 := (mem_filter.mp hz).2
              have hs2 := (mem_filter.mp hz').2
              rw [← h1] at hs2
              exact Prod.ext h1.symm (add_left_cancel (hs2.trans hs1.symm))
            rw [ite_false_of hne, ite_false_of heq]
        rw [sum_congr rfl fun z' hz' => by rw [hsub z' hz', mul_ite, mul_zero]]
        rw [sum_ite_eq' F_s z, ite_true_of hz]
        have hzS := mem_product.mp (mem_filter.mp hz).1
        have hnorm1 : ‖c z.1 * c z.2 * e (2 * symp z.1 s)‖ = 1 := by
          rw [norm_mul, norm_mul, hc z.1 hzS.1, hc z.2 hzS.2, norm_e, one_mul, one_mul]
        have hu : (c z.1 * c z.2 * e (2 * symp z.1 s)) *
            star (c z.1 * c z.2 * e (2 * symp z.1 s)) = 1 := by
          rw [mul_star_eq_norm_sq, hnorm1]; norm_num
        rw [hu, one_mul]
      rw [sum_congr rfl hdiag, sum_const, nsmul_eq_mul, mul_comm]
    have hre := congrArg Complex.re hC
    have hlhs : (∑ w : Vec p n × Vec p n, G s w * star (G s w)).re =
        ∑ w : Vec p n × Vec p n, ‖G s w‖ ^ 2 := by
      rw [Complex.re_sum]
      exact sum_congr rfl fun w _ => mul_star_re _
    have hrhs : (((p : ℂ) ^ n) ^ 2 * (F_s.card : ℂ)).re =
        ((p : ℝ) ^ n) ^ 2 * (F_s.card : ℝ) := by
      have hcast : ((p : ℂ) ^ n) ^ 2 * (F_s.card : ℂ) =
          ((((p : ℝ) ^ n) ^ 2 * (F_s.card : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    linarith
  have hpt_bound : ∀ w : Vec p n × Vec p n,
      ‖trM (mulM (mulM (mulM A (Op d)) A) (R w.1 w.2))‖ ^ 2 ≤
        ε ^ 2 / ((p : ℝ) ^ n) ^ 4 * (SS.card : ℝ) * ∑ s ∈ SS, ‖G s w‖ ^ 2 := by
    intro w
    rw [hcoeff w, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_natCast]
    have htri : ‖∑ s ∈ SS, d (s - w) * e (-2 * symp w s) * G s w‖ ≤
        ε * ∑ s ∈ SS, ‖G s w‖ := by
      calc ‖∑ s ∈ SS, d (s - w) * e (-2 * symp w s) * G s w‖
          ≤ ∑ s ∈ SS, ‖d (s - w) * e (-2 * symp w s) * G s w‖ := norm_sum_le _ _
        _ ≤ ∑ s ∈ SS, ε * ‖G s w‖ := by
            refine sum_le_sum fun s _ => ?_
            rw [norm_mul, norm_mul, norm_e, mul_one]
            exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)
        _ = ε * ∑ s ∈ SS, ‖G s w‖ := by rw [← mul_sum]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq SS (fun _ => (1 : ℝ)) (fun s => ‖G s w‖)
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq1 : ‖∑ s ∈ SS, d (s - w) * e (-2 * symp w s) * G s w‖ ^ 2 ≤
        ε ^ 2 * ((SS.card : ℝ) * ∑ s ∈ SS, ‖G s w‖ ^ 2) := by
      calc ‖∑ s ∈ SS, d (s - w) * e (-2 * symp w s) * G s w‖ ^ 2
          ≤ (ε * ∑ s ∈ SS, ‖G s w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ = ε ^ 2 * (∑ s ∈ SS, ‖G s w‖) ^ 2 := by ring
        _ ≤ ε ^ 2 * ((SS.card : ℝ) * ∑ s ∈ SS, ‖G s w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg ε)
    rw [mul_pow, inv_pow, ← pow_mul]
    calc (((p : ℝ) ^ n) ^ (2 * 2))⁻¹ * ‖∑ s ∈ SS, d (s - w) * e (-2 * symp w s) * G s w‖ ^ 2
        ≤ (((p : ℝ) ^ n) ^ 4)⁻¹ * (ε ^ 2 * ((SS.card : ℝ) * ∑ s ∈ SS, ‖G s w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq1 (by positivity)
      _ = ε ^ 2 / ((p : ℝ) ^ n) ^ 4 * (SS.card : ℝ) * ∑ s ∈ SS, ‖G s w‖ ^ 2 := by ring
  have hwp := wigner_parseval hp (mulM (mulM A (Op d)) A)
  have hsum_all : ∑ w : Vec p n × Vec p n,
        ‖trM (mulM (mulM (mulM A (Op d)) A) (R w.1 w.2))‖ ^ 2 ≤
      ε ^ 2 * (SS.card : ℝ) * (S.card : ℝ) ^ 2 / ((p : ℝ) ^ n) ^ 2 := by
    calc ∑ w : Vec p n × Vec p n, ‖trM (mulM (mulM (mulM A (Op d)) A) (R w.1 w.2))‖ ^ 2
        ≤ ∑ w : Vec p n × Vec p n,
            ε ^ 2 / ((p : ℝ) ^ n) ^ 4 * (SS.card : ℝ) * ∑ s ∈ SS, ‖G s w‖ ^ 2 :=
          sum_le_sum fun w _ => hpt_bound w
      _ = ε ^ 2 / ((p : ℝ) ^ n) ^ 4 * (SS.card : ℝ) *
            ∑ s ∈ SS, ∑ w : Vec p n × Vec p n, ‖G s w‖ ^ 2 := by
          rw [← mul_sum, sum_comm]
      _ = ε ^ 2 / ((p : ℝ) ^ n) ^ 4 * (SS.card : ℝ) *
            (((p : ℝ) ^ n) ^ 2 * (S.card : ℝ) ^ 2) := by
          congr 1
          rw [sum_congr rfl hG_parseval, ← mul_sum]
          congr 1
          have hnat : ∑ s ∈ SS, ((S ×ˢ S).filter (fun z => z.1 + z.2 = s)).card = S.card * S.card := by
            have h1 := (Finset.card_eq_sum_card_fiberwise
              (f := fun z : (Vec p n × Vec p n) × (Vec p n × Vec p n) => z.1 + z.2)
              (s := S ×ˢ S) (t := SS) (fun z hz => mem_image_of_mem _ hz)).symm
            rw [h1, card_product]
          have hreal : ∑ s ∈ SS, (((S ×ˢ S).filter (fun z => z.1 + z.2 = s)).card : ℝ) =
              (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hnat
          rw [hreal, sq]
      _ = ε ^ 2 * (SS.card : ℝ) * (S.card : ℝ) ^ 2 / ((p : ℝ) ^ n) ^ 2 := by
          field_simp [hN.ne']
  have hhs : hsSq (mulM (mulM A (Op d)) A) ≤
      ε ^ 2 * ((SS.card : ℝ) / (p : ℝ) ^ n) * ((S.card : ℝ) / (p : ℝ) ^ n) ^ 2 := by
    have h1 : hsSq (mulM (mulM A (Op d)) A) =
        ((p : ℝ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n,
          ‖trM (mulM (mulM (mulM A (Op d)) A) (R w.1 w.2))‖ ^ 2 := by
      rw [hwp, inv_mul_cancel_left₀ hN.ne']
    rw [h1]
    calc ((p : ℝ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n,
            ‖trM (mulM (mulM (mulM A (Op d)) A) (R w.1 w.2))‖ ^ 2
        ≤ ((p : ℝ) ^ n)⁻¹ * (ε ^ 2 * (SS.card : ℝ) * (S.card : ℝ) ^ 2 / ((p : ℝ) ^ n) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_all (by positivity)
      _ = ε ^ 2 * ((SS.card : ℝ) / (p : ℝ) ^ n) * ((S.card : ℝ) / (p : ℝ) ^ n) ^ 2 := by
          simp only [div_eq_mul_inv, mul_pow]; ring
  have hSS_le : (SS.card : ℝ) / (p : ℝ) ^ n ≤ K := (div_le_iff₀ hN).mpr hK
  have hS_le : ((S.card : ℝ) / (p : ℝ) ^ n) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ (S.card : ℝ) / (p : ℝ) ^ n := by positivity
    have h1 : (S.card : ℝ) / (p : ℝ) ^ n ≤ 1 := (div_le_one hN).mpr hScard
    nlinarith
  have hK0 : 0 ≤ K := le_trans (by positivity) hSS_le
  calc hsSq (mulM (mulM A (Op d)) A)
      ≤ ε ^ 2 * ((SS.card : ℝ) / (p : ℝ) ^ n) * ((S.card : ℝ) / (p : ℝ) ^ n) ^ 2 := hhs
    _ ≤ ε ^ 2 * K * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hSS_le (sq_nonneg ε)) hS_le
          (sq_nonneg _) (mul_nonneg (sq_nonneg ε) hK0)
    _ = ε ^ 2 * K := mul_one _

private lemma sum_fin_succ {α β : Type*} [Fintype α] [AddCommMonoid β] (k : ℕ)
    (g : (Fin (k + 1) → α) → β) :
    ∑ q : Fin (k + 1) → α, g q = ∑ a : α, ∑ r : Fin k → α, g (Fin.cons a r) := by
  have heq := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k + 1) => α)).symm
    g (fun p => g (Fin.cons p.1 p.2)) (fun q => by simp [Fin.consEquiv])
  rw [heq, Fintype.sum_prod_type]

private lemma sum_fin5 {α β : Type*} [Fintype α] [AddCommMonoid β]
    (g : (Fin 5 → α) → β) :
    ∑ q : Fin 5 → α, g q =
      ∑ a₀ : α, ∑ a₁ : α, ∑ a₂ : α, ∑ a₃ : α, ∑ a₄ : α, g ![a₀, a₁, a₂, a₃, a₄] := by
  rw [sum_fin_succ]
  refine sum_congr rfl fun a₀ _ => ?_
  rw [sum_fin_succ]
  refine sum_congr rfl fun a₁ _ => ?_
  rw [sum_fin_succ]
  refine sum_congr rfl fun a₂ _ => ?_
  rw [sum_fin_succ]
  refine sum_congr rfl fun a₃ _ => ?_
  rw [sum_fin_succ]
  refine sum_congr rfl fun a₄ _ => ?_
  rw [Fintype.sum_unique]
  refine congrArg g ?_
  funext i; fin_cases i <;> rfl

private lemma trM_five_Op_expand (Λ : Finset (Vec p n))
    (a₀ a₁ a₂ a₃ a₄ : Vec p n × Vec p n → ℂ) :
    trM (mulM (P Λ) (mulM (mulM (Op a₀) (Op a₁)) (mulM (Op a₂) (mulM (Op a₃) (Op a₄))))) =
      (((p : ℂ) ^ n) ^ 5)⁻¹ * ∑ q : Fin 5 → Vec p n × Vec p n,
        (a₀ (q 0) * a₁ (q 1) * a₂ (q 2) * a₃ (q 3) * a₄ (q 4)) *
        trM (mulM (P Λ)
          (mulM (mulM (R (q 0).1 (q 0).2) (R (q 1).1 (q 1).2))
            (mulM (R (q 2).1 (q 2).2) (mulM (R (q 3).1 (q 3).2) (R (q 4).1 (q 4).2))))) := by
  have hL : ∀ (a : Vec p n × Vec p n → ℂ) (X Y : Mat p n),
      trM (mulM X (mulM (Op a) Y)) =
        ((p : ℂ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n, a w * trM (mulM X (mulM (R w.1 w.2) Y)) := by
    intro a X Y
    rw [mulM_Op_left, mulM_smul_right, mulM_sum_right, trM_smul, trM_sum]
    congr 1
    exact sum_congr rfl fun w _ => by rw [mulM_smul_right, trM_smul]
  have hR1 : ∀ (a : Vec p n × Vec p n → ℂ) (X : Mat p n),
      trM (mulM X (Op a)) =
        ((p : ℂ) ^ n)⁻¹ * ∑ w : Vec p n × Vec p n, a w * trM (mulM X (R w.1 w.2)) := by
    intro a X
    rw [mulM_Op_right, trM_smul, trM_sum]
    congr 1
    exact sum_congr rfl fun w _ => trM_smul _ _
  have hre : ∀ (A₀ A₁ A₂ A₃ A₄ : Mat p n),
      trM (mulM (P Λ) (mulM (mulM A₀ A₁) (mulM A₂ (mulM A₃ A₄)))) =
        trM (mulM (P Λ) (mulM A₀ (mulM A₁ (mulM A₂ (mulM A₃ A₄))))) := by
    intro A₀ A₁ A₂ A₃ A₄; simp only [mulM_assoc]
  rw [hre, hL]
  simp_rw [← mulM_assoc (P Λ) (R _ _), hL, ← mulM_assoc (mulM (P Λ) _) (R _ _), hL,
    ← mulM_assoc (mulM (mulM (P Λ) _) _) (R _ _), hL,
    ← mulM_assoc (mulM (mulM (mulM (P Λ) _) _) _) (R _ _), hR1]
  have hpull1 : ∀ (k : ℂ) (b g : Vec p n × Vec p n → ℂ),
      ∑ w : Vec p n × Vec p n, b w * (k * g w) = k * ∑ w : Vec p n × Vec p n, b w * g w := by
    intro k b g; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  simp_rw [hpull1 ((p : ℂ) ^ n)⁻¹ a₃, hpull1 ((p : ℂ) ^ n)⁻¹ a₂,
    hpull1 ((p : ℂ) ^ n)⁻¹ a₁, hpull1 ((p : ℂ) ^ n)⁻¹ a₀]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  have hpow : ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ *
      ((p : ℂ) ^ n)⁻¹ * ((p : ℂ) ^ n)⁻¹ = (((p : ℂ) ^ n) ^ 5)⁻¹ := by
    simp only [← mul_inv]; congr 1; ring
  rw [hpow]
  congr 1
  rw [sum_fin5]
  refine sum_congr rfl fun w₀ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w₁ _ => ?_
  rw [← mul_assoc, mul_sum]
  refine sum_congr rfl fun w₂ _ => ?_
  rw [← mul_assoc, mul_sum]
  refine sum_congr rfl fun w₃ _ => ?_
  rw [← mul_assoc, mul_sum]
  refine sum_congr rfl fun w₄ _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mulM_assoc]
  ring

/-! ### Main proof assembling the five-reflection trace -/

open Classical in
private lemma u4_five_trace_lower
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ)
    (f : Vec p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : Finset (Vec p n × Vec p n)) (K : ℝ)
    (hSne : S.Nonempty) (hScard : (S.card : ℝ) ≤ (p : ℝ) ^ n) (hK1 : 1 ≤ K)
    (hSS : ((((S ×ˢ S).image (fun z => z.1 + z.2)).card : ℕ) : ℝ) ≤ K * (p : ℝ) ^ n)
    (t : ℝ) (ht : 0 < t) (hS_W : ∀ z ∈ S, t ≤ ‖W f z.1 z.2‖)
    (B : Finset (Vec p n))
    (hBcard : (B.card : ℝ) ≤ (t * S.card / (p : ℝ) ^ n) ^ 8 * (p : ℝ) ^ n / 256) :
    let N := (p : ℝ) ^ n
    let u := t * S.card / N
    let M := ((S.image Prod.snd).card : ℝ)
    let ε := u ^ 4 / (16 * Real.sqrt K)
    let c : Vec p n × Vec p n → ℂ := fun w => if 0 ≤ (W f w.1 w.2).re then 1 else -1
    let A : Mat p n := Op (fun w => if w ∈ S then c w else 0)
    let Λ : Finset (Vec p n) := Finset.univ.filter (fun ξ => u ^ 2 / (2 * Real.sqrt M) ≤ ‖F f ξ‖)
    let d_good : Vec p n × Vec p n → ℂ := fun w =>
      if w.1 ∉ B ∧ ε ≤ ‖W f w.1 w.2‖ then W f w.1 w.2 else 0
    u ^ 4 / 8 ≤ ‖trM (mulM (P Λ) (mulM (mulM A A) (mulM (Op d_good) (mulM A A))))‖ := by
  intro N u M ε c A Λ d_good
  have hN : 0 < N := N_pos p n
  have hScard_pos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hM_pos : 0 < M := by
    have hne : (S.image Prod.snd).Nonempty := hSne.image Prod.snd
    change (0 : ℝ) < ((S.image Prod.snd).card : ℝ)
    exact_mod_cast hne.card_pos
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hc_norm : ∀ w, ‖c w‖ = 1 := fun w => by dsimp only [c]; split_ifs <;> simp
  have hc_star : ∀ w, star (c w) = c w := fun w => by dsimp only [c]; split_ifs <;> simp
  have hc_W : ∀ w, c w * W f w.1 w.2 = (‖W f w.1 w.2‖ : ℂ) := by
    intro w
    rw [W_eq_re f w.1 w.2]
    dsimp only [c]
    split_ifs with h0
    · rw [one_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    · push Not at h0
      rw [neg_one_mul, Complex.norm_real, Real.norm_of_nonpos h0.le]
      push_cast; ring
  have hA_adj : adjM A = A := adjM_Op fun w => by split_ifs; exact hc_star w; simp
  have hA_op : ∀ g : Vec p n → ℂ, l2Sq (applyM A g) ≤ l2Sq g :=
    l2Sq_applyM_A_le hScard (fun w _ => hc_norm w)
  have hA_hs : hsSq A ≤ 1 := by
    dsimp only [A]
    rw [hsSq_Op hp]
    have hsum : ∑ w : Vec p n × Vec p n, ‖if w ∈ S then c w else 0‖ ^ 2 = (S.card : ℝ) := by
      have hpt : ∀ w : Vec p n × Vec p n,
          ‖if w ∈ S then c w else 0‖ ^ 2 = if w ∈ S then (1 : ℝ) else 0 := by
        intro w; split_ifs <;> simp [hc_norm]
      simp_rw [hpt, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]
    calc N⁻¹ * (S.card : ℝ) ≤ N⁻¹ * N := mul_le_mul_of_nonneg_left hScard (by positivity)
      _ = 1 := inv_mul_cancel₀ hN.ne'
  have hf_l2 : l2Sq f ≤ 1 := l2Sq_le_one hf
  have hAf_inner : innerV (applyM A f) f = ((N⁻¹ * ∑ w ∈ S, ‖W f w.1 w.2‖ : ℝ) : ℂ) := by
    rw [← trM_mulM_ρ]
    dsimp only [A]
    rw [trM_mulM_Op]
    have htrR : ∀ w : Vec p n × Vec p n, trM (mulM (R w.1 w.2) (ρ f)) = W f w.1 w.2 := by
      intro w
      rw [trM_mulM_ρ]
      unfold innerV W
      congr 1
      exact sum_congr rfl fun x _ => by rw [applyM_R]; ring
    simp_rw [htrR]
    have hfilt : ∑ w : Vec p n × Vec p n, (if w ∈ S then c w else 0) * W f w.1 w.2 =
        ∑ w ∈ S, (‖W f w.1 w.2‖ : ℂ) := by
      have hpt : ∀ w : Vec p n × Vec p n,
          (if w ∈ S then c w else 0) * W f w.1 w.2 =
          if w ∈ S then (‖W f w.1 w.2‖ : ℂ) else 0 := by
        intro w
        by_cases hw : w ∈ S
        · rw [ite_true_of hw, ite_true_of hw, hc_W]
        · rw [ite_false_of hw, ite_false_of hw, zero_mul]
      simp_rw [hpt, sum_ite_mem, univ_inter]
    rw [hfilt]
    dsimp only [N]; push_cast; rfl
  have hu2_le_Af2 : u ^ 2 ≤ l2Sq (applyM A f) := by
    have h1 : u ≤ ‖innerV (applyM A f) f‖ := by
      rw [hAf_inner, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsum : (S.card : ℝ) * t ≤ ∑ w ∈ S, ‖W f w.1 w.2‖ := by
        calc (S.card : ℝ) * t = ∑ _w ∈ S, t := by simp
          _ ≤ ∑ w ∈ S, ‖W f w.1 w.2‖ := sum_le_sum hS_W
      calc u = N⁻¹ * ((S.card : ℝ) * t) := by dsimp only [u]; ring
        _ ≤ N⁻¹ * ∑ w ∈ S, ‖W f w.1 w.2‖ := mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 : ‖innerV (applyM A f) f‖ ≤ Real.sqrt (l2Sq (applyM A f)) := by
      have h3 : Real.sqrt (l2Sq f) ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hf_l2
      calc ‖innerV (applyM A f) f‖
          ≤ Real.sqrt (l2Sq (applyM A f)) * Real.sqrt (l2Sq f) := norm_innerV_le _ _
        _ ≤ Real.sqrt (l2Sq (applyM A f)) * 1 :=
          mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = Real.sqrt (l2Sq (applyM A f)) := mul_one _
    have hsq := mul_self_le_mul_self hu_pos.le (h1.trans h2)
    rwa [← sq, Real.mul_self_sqrt (l2Sq_nonneg _)] at hsq
  let τ : ℝ := u ^ 2 / (2 * Real.sqrt M)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  let Pf : Vec p n → ℂ := applyM (P Λ) f
  let g_lo : Vec p n → ℂ := fun x => f x - Pf x
  have hg_lo_F : ∀ ξ : Vec p n, ‖F g_lo ξ‖ ≤ τ := by
    intro ξ
    have hsub : F g_lo ξ = F f ξ - F Pf ξ := by
      unfold F g_lo; simp only [sub_mul, sum_sub_distrib, mul_sub]
    rw [hsub, F_applyM_P]
    by_cases hξ : ξ ∈ Λ
    · rw [ite_true_of hξ, sub_self, norm_zero]; exact hτ_pos.le
    · rw [ite_false_of hξ, sub_zero]
      have hnot : ¬ (τ ≤ ‖F f ξ‖) := by simpa [Λ, τ] using hξ
      exact le_of_not_ge hnot
  have hlo_err : ‖innerV (applyM A g_lo) (applyM A f)‖ ≤ u ^ 2 / 2 := by
    have h1 := norm_innerV_applyM_A_le hp hScard (fun w _ => hc_norm w)
      (g := g_lo) (h := applyM A f) hτ_pos.le hg_lo_F
    have hsqrt_le : Real.sqrt (l2Sq (applyM A f)) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((hA_op f).trans hf_l2)
    have hτM : τ * Real.sqrt M = u ^ 2 / 2 := by
      dsimp only [τ]
      have hsqM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      field_simp [hsqM]
    calc ‖innerV (applyM A g_lo) (applyM A f)‖
        ≤ τ * Real.sqrt M * Real.sqrt (l2Sq (applyM A f)) := h1
      _ = (u ^ 2 / 2) * Real.sqrt (l2Sq (applyM A f)) := by rw [hτM]
      _ ≤ (u ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = u ^ 2 / 2 := mul_one _
  let A2 : Mat p n := mulM A A
  have hA2_adj : adjM A2 = A2 := adjM_mulM_self hA_adj
  have hPA2f_lower : u ^ 4 / 4 ≤ l2Sq (applyM (P Λ) (applyM A2 f)) := by
    have hsplit : innerV (applyM A2 f) Pf =
        (l2Sq (applyM A f) : ℂ) - star (innerV (applyM A g_lo) (applyM A f)) :=
      innerV_A2_Pf_split A (P Λ) hA_adj f
    have hnorm_ge : u ^ 2 / 2 ≤ ‖innerV (applyM A2 f) Pf‖ := by
      rw [hsplit]
      have hre_ge : u ^ 2 / 2 ≤
          ((l2Sq (applyM A f) : ℂ) - star (innerV (applyM A g_lo) (applyM A f))).re := by
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.star_def, Complex.conj_re]
        have hre_le : (innerV (applyM A g_lo) (applyM A f)).re ≤ u ^ 2 / 2 :=
          (Complex.re_le_norm _).trans hlo_err
        linarith
      exact hre_ge.trans (Complex.re_le_norm _)
    have hnorm_le : ‖innerV (applyM A2 f) Pf‖ ≤ Real.sqrt (l2Sq (applyM (P Λ) (applyM A2 f))) := by
      have heq : innerV (applyM A2 f) Pf = innerV (applyM (P Λ) (applyM A2 f)) Pf := by
        dsimp only [Pf]
        symm
        rw [innerV_applyM, adjM_P, ← applyM_mulM, mulM_P_P]
      rw [heq]
      have hPf_le : Real.sqrt (l2Sq Pf) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt ((l2Sq_applyM_P_le Λ f).trans hf_l2)
      calc ‖innerV (applyM (P Λ) (applyM A2 f)) Pf‖
          ≤ Real.sqrt (l2Sq (applyM (P Λ) (applyM A2 f))) * Real.sqrt (l2Sq Pf) :=
            norm_innerV_le _ _
        _ ≤ Real.sqrt (l2Sq (applyM (P Λ) (applyM A2 f))) * 1 :=
          mul_le_mul_of_nonneg_left hPf_le (Real.sqrt_nonneg _)
        _ = Real.sqrt (l2Sq (applyM (P Λ) (applyM A2 f))) := mul_one _
    have hsq := mul_self_le_mul_self (by positivity) (hnorm_ge.trans hnorm_le)
    rw [Real.mul_self_sqrt (l2Sq_nonneg _)] at hsq
    linarith
  have htr_total : trM (mulM (P Λ) (mulM A2 (mulM (ρ f) A2))) =
      (l2Sq (applyM (P Λ) (applyM A2 f)) : ℂ) := by
    have hcyc : trM (mulM (P Λ) (mulM A2 (mulM (ρ f) A2))) =
        trM (mulM (mulM A2 (mulM (P Λ) A2)) (ρ f)) := by
      rw [← mulM_assoc, ← mulM_assoc, trM_comm _ A2]
      simp only [mulM_assoc]
    rw [hcyc, trM_mulM_ρ, ← innerV_self, applyM_mulM A2 (mulM (P Λ) A2) f, innerV_applyM A2,
      hA2_adj, applyM_mulM (P Λ) A2 f]
    symm
    rw [innerV_applyM (P Λ), adjM_P, ← applyM_mulM, mulM_P_P]
    symm
    rw [innerV_applyM (P Λ), adjM_P]
  let d_small : Vec p n × Vec p n → ℂ := fun w =>
    if w.1 ∉ B ∧ ¬ (ε ≤ ‖W f w.1 w.2‖) then W f w.1 w.2 else 0
  let d_bad : Vec p n × Vec p n → ℂ := fun w =>
    if w.1 ∈ B then W f w.1 w.2 else 0
  have htr_split :
      trM (mulM (P Λ) (mulM A2 (mulM (ρ f) A2))) =
        trM (mulM (P Λ) (mulM A2 (mulM (Op d_good) A2))) +
        trM (mulM (P Λ) (mulM A2 (mulM (Op d_small) A2))) +
        trM (mulM (P Λ) (mulM A2 (mulM (Op d_bad) A2))) := by
    have heq : ρ f = fun x y => Op d_good x y + (Op d_small x y + Op d_bad x y) := by
      funext x y
      rw [ρ_eq_Op_W hp]
      unfold Op
      rw [← mul_add, ← mul_add, ← sum_add_distrib, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun w _ => ?_
      dsimp only [d_good, d_small, d_bad]
      by_cases hB : w.1 ∈ B
      · simp [hB]
      · by_cases hεw : ε ≤ ‖W f w.1 w.2‖ <;> simp [hB, hεw]
    rw [heq, mulM_add_left, mulM_add_left, mulM_add_right, mulM_add_right,
      mulM_add_right, mulM_add_right, trM_add, trM_add]
    ring
  have herr_small : ‖trM (mulM (P Λ) (mulM A2 (mulM (Op d_small) A2)))‖ ≤ u ^ 4 / 16 := by
    have hcyc : trM (mulM (P Λ) (mulM A2 (mulM (Op d_small) A2))) =
        trM (mulM (mulM A (mulM (P Λ) A)) (mulM (mulM A (Op d_small)) A)) := by
      dsimp only [A2]
      rw [← mulM_assoc, ← mulM_assoc, ← mulM_assoc, trM_comm _ A]
      simp only [mulM_assoc]
    rw [hcyc]
    have hhs_APA : hsSq (mulM A (mulM (P Λ) A)) ≤ 1 := by
      have h1 : hsSq (mulM A (mulM (P Λ) A)) ≤ 1 * hsSq (mulM (P Λ) A) :=
        hsSq_mulM_le (fun g => by rw [one_mul]; exact hA_op g)
      have h2 : hsSq (mulM (P Λ) A) ≤ 1 * hsSq A :=
        hsSq_mulM_le (fun g => by rw [one_mul]; exact l2Sq_applyM_P_le Λ g)
      linarith
    have hd_small_le : ∀ w, ‖d_small w‖ ≤ ε := fun w => by
      dsimp only [d_small]
      split_ifs with h
      · exact le_of_not_ge h.2
      · simpa using hε_pos.le
    have hhs_small : hsSq (mulM (mulM A (Op d_small)) A) ≤ ε ^ 2 * K :=
      hsSq_A_Op_A_le hp hScard hSS (fun w _ => hc_norm w) hε_pos.le hd_small_le
    have hsqrt1 : Real.sqrt (hsSq (mulM A (mulM (P Λ) A))) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhs_APA
    have hsqrt2 : Real.sqrt (hsSq (mulM (mulM A (Op d_small)) A)) ≤ ε * Real.sqrt K := by
      calc Real.sqrt (hsSq (mulM (mulM A (Op d_small)) A))
          ≤ Real.sqrt (ε ^ 2 * K) := Real.sqrt_le_sqrt hhs_small
        _ = ε * Real.sqrt K := by rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]
    have hεK : ε * Real.sqrt K = u ^ 4 / 16 := by
      dsimp only [ε]
      have hsqK : Real.sqrt K ≠ 0 := (Real.sqrt_pos.mpr hK_pos).ne'
      field_simp [hsqK]
    calc ‖trM (mulM (mulM A (mulM (P Λ) A)) (mulM (mulM A (Op d_small)) A))‖
        ≤ Real.sqrt (hsSq (mulM A (mulM (P Λ) A))) *
          Real.sqrt (hsSq (mulM (mulM A (Op d_small)) A)) := norm_trM_mulM_le _ _
      _ ≤ 1 * (ε * Real.sqrt K) :=
          mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) zero_le_one
      _ = u ^ 4 / 16 := by rw [one_mul, hεK]
  have herr_bad : ‖trM (mulM (P Λ) (mulM A2 (mulM (Op d_bad) A2)))‖ ≤ u ^ 4 / 16 := by
    have hcyc : trM (mulM (P Λ) (mulM A2 (mulM (Op d_bad) A2))) =
        trM (mulM (mulM A2 (mulM (P Λ) A2)) (Op d_bad)) := by
      rw [← mulM_assoc, ← mulM_assoc, trM_comm _ A2]
      simp only [mulM_assoc]
    rw [hcyc]
    have hhs_Q : hsSq (mulM A2 (mulM (P Λ) A2)) ≤ 1 := by
      have hA2_op : ∀ g : Vec p n → ℂ, l2Sq (applyM A2 g) ≤ 1 * l2Sq g := fun g => by
        rw [one_mul]; dsimp only [A2]; rw [applyM_mulM]
        exact (hA_op _).trans (hA_op g)
      have h1 : hsSq (mulM A2 (mulM (P Λ) A2)) ≤ 1 * hsSq (mulM (P Λ) A2) := hsSq_mulM_le hA2_op
      have h2 : hsSq (mulM (P Λ) A2) ≤ 1 * hsSq A2 :=
        hsSq_mulM_le (fun g => by rw [one_mul]; exact l2Sq_applyM_P_le Λ g)
      have h3 : hsSq A2 ≤ 1 * hsSq A :=
        hsSq_mulM_le (fun g => by rw [one_mul]; exact hA_op g)
      linarith
    have hhs_bad : hsSq (Op d_bad) ≤ (u ^ 4 / 16) ^ 2 := by
      rw [hsSq_Op hp, Fintype.sum_prod_type]
      have hsum : ∑ m : Vec p n, ∑ ξ : Vec p n, ‖d_bad (m, ξ)‖ ^ 2 ≤ (B.card : ℝ) := by
        have hrow : ∀ m : Vec p n,
            ∑ ξ : Vec p n, ‖d_bad (m, ξ)‖ ^ 2 ≤ if m ∈ B then (1 : ℝ) else 0 := by
          intro m; dsimp only [d_bad]
          by_cases hm : m ∈ B
          · simp_rw [ite_true_of hm]; exact sum_norm_sq_W_le_one hp hf m
          · simp_rw [ite_false_of hm, norm_zero, zero_pow two_ne_zero, sum_const_zero, le_refl]
        calc ∑ m : Vec p n, ∑ ξ : Vec p n, ‖d_bad (m, ξ)‖ ^ 2
            ≤ ∑ m : Vec p n, (if m ∈ B then (1 : ℝ) else 0) := sum_le_sum fun m _ => hrow m
          _ = (B.card : ℝ) := by simp
      calc N⁻¹ * ∑ m : Vec p n, ∑ ξ : Vec p n, ‖d_bad (m, ξ)‖ ^ 2
          ≤ N⁻¹ * (B.card : ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ ≤ N⁻¹ * (u ^ 8 * N / 256) := mul_le_mul_of_nonneg_left hBcard (by positivity)
        _ = (u ^ 4 / 16) ^ 2 := by field_simp [hN.ne']; ring
    have hsqrt1 : Real.sqrt (hsSq (mulM A2 (mulM (P Λ) A2))) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hhs_Q
    have hsqrt2 : Real.sqrt (hsSq (Op d_bad)) ≤ u ^ 4 / 16 := by
      calc Real.sqrt (hsSq (Op d_bad))
          ≤ Real.sqrt ((u ^ 4 / 16) ^ 2) := Real.sqrt_le_sqrt hhs_bad
        _ = u ^ 4 / 16 := Real.sqrt_sq (by positivity)
    calc ‖trM (mulM (mulM A2 (mulM (P Λ) A2)) (Op d_bad))‖
        ≤ Real.sqrt (hsSq (mulM A2 (mulM (P Λ) A2))) * Real.sqrt (hsSq (Op d_bad)) :=
          norm_trM_mulM_le _ _
      _ ≤ 1 * (u ^ 4 / 16) := mul_le_mul hsqrt1 hsqrt2 (Real.sqrt_nonneg _) zero_le_one
      _ = u ^ 4 / 16 := one_mul _
  have htri : ‖trM (mulM (P Λ) (mulM A2 (mulM (ρ f) A2)))‖ ≤
      ‖trM (mulM (P Λ) (mulM A2 (mulM (Op d_good) A2)))‖ +
      ‖trM (mulM (P Λ) (mulM A2 (mulM (Op d_small) A2)))‖ +
      ‖trM (mulM (P Λ) (mulM A2 (mulM (Op d_bad) A2)))‖ := by
    rw [htr_split]
    have h1 := norm_add_le
      (trM (mulM (P Λ) (mulM A2 (mulM (Op d_good) A2))) +
        trM (mulM (P Λ) (mulM A2 (mulM (Op d_small) A2))))
      (trM (mulM (P Λ) (mulM A2 (mulM (Op d_bad) A2))))
    have h2 := norm_add_le
      (trM (mulM (P Λ) (mulM A2 (mulM (Op d_good) A2))))
      (trM (mulM (P Λ) (mulM A2 (mulM (Op d_small) A2))))
    linarith
  rw [htr_total, Complex.norm_real, Real.norm_of_nonneg (l2Sq_nonneg _)] at htri
  linarith

open Classical in
private lemma u4_five_proof
    (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (n : ℕ)
    (f : Vec p n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (S : Finset (Vec p n × Vec p n)) (K : ℝ)
    (hSne : S.Nonempty) (hScard : (S.card : ℝ) ≤ (p : ℝ) ^ n) (hK1 : 1 ≤ K)
    (hSS : ((((S ×ˢ S).image (fun z => z.1 + z.2)).card : ℕ) : ℝ) ≤ K * (p : ℝ) ^ n)
    (t : ℝ) (ht : 0 < t) (hS_W : ∀ z ∈ S, t ≤ ‖W f z.1 z.2‖)
    (B : Finset (Vec p n))
    (hBcard : (B.card : ℝ) ≤ (t * S.card / (p : ℝ) ^ n) ^ 8 * (p : ℝ) ^ n / 256)
    (_hSB : ∀ z ∈ S, z.1 ∉ B) :
    let N := (p : ℝ) ^ n
    let u := t * S.card / N
    let M := ((S.image Prod.snd).card : ℝ)
    let ε := u ^ 4 / (16 * Real.sqrt K)
    let good := fun z : Fin 5 → Vec p n => ∃ ξ : Fin 5 → Vec p n,
      (∀ i, i ≠ 2 → (z i, ξ i) ∈ S) ∧ z 2 ∉ B ∧ ε ≤ ‖W f (z 2) (ξ 2)‖ ∧
      u ^ 2 / (2 * Real.sqrt M) ≤ ‖F f (ξ 0 - ξ 1 + ξ 2 - ξ 3 + ξ 4)‖
    u ^ 4 * ε ^ 10 * N ^ 5 / 8 ≤ ((Finset.univ.filter good).card : ℝ) := by
  intro N u M ε good
  have hN : 0 < N := N_pos p n
  have hScard_pos : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have ht_le_one : t ≤ 1 := by
    rcases hSne with ⟨z₀, hz₀⟩
    exact (hS_W z₀ hz₀).trans (norm_W_le_one hf z₀.1 z₀.2)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hu_le_t : u ≤ t := by
    dsimp only [u]; rw [div_le_iff₀ hN]; exact mul_le_mul_of_nonneg_left hScard ht.le
  have hu_le_one : u ≤ 1 := hu_le_t.trans ht_le_one
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  have hsqrtK_ge_one : 1 ≤ Real.sqrt K := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK1
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_le_t : ε ≤ t := by
    dsimp only [ε]
    have hu4 : u ^ 4 ≤ u := by
      have : u ^ 3 ≤ 1 := pow_le_one₀ hu_pos.le hu_le_one
      nlinarith
    have hden : 1 ≤ 16 * Real.sqrt K := by linarith
    calc u ^ 4 / (16 * Real.sqrt K)
        ≤ u ^ 4 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hden
      _ = u ^ 4 := div_one _
      _ ≤ u := hu4
      _ ≤ t := hu_le_t
  let c : Vec p n × Vec p n → ℂ := fun w => if 0 ≤ (W f w.1 w.2).re then 1 else -1
  have hc_norm : ∀ w, ‖c w‖ = 1 := fun w => by dsimp only [c]; split_ifs <;> simp
  let aS : Vec p n × Vec p n → ℂ := fun w => if w ∈ S then c w else 0
  let τ : ℝ := u ^ 2 / (2 * Real.sqrt M)
  let Λ : Finset (Vec p n) := Finset.univ.filter (fun ξ => τ ≤ ‖F f ξ‖)
  let d_good : Vec p n × Vec p n → ℂ := fun w =>
    if w.1 ∉ B ∧ ε ≤ ‖W f w.1 w.2‖ then W f w.1 w.2 else 0
  have hgood_tr :
      u ^ 4 / 8 ≤ ‖trM (mulM (P Λ) (mulM (mulM (Op aS) (Op aS))
        (mulM (Op d_good) (mulM (Op aS) (Op aS)))))‖ :=
    u4_five_trace_lower p hp n f hf S K hSne hScard hK1 hSS t ht hS_W B hBcard
  let okPair : (Fin 5 → Vec p n) × (Fin 5 → Vec p n) → Prop := fun p5 =>
    (∀ i, i ≠ 2 → (p5.1 i, p5.2 i) ∈ S) ∧ p5.1 2 ∉ B ∧ ε ≤ ‖W f (p5.1 2) (p5.2 2)‖ ∧
    τ ≤ ‖F f (p5.2 0 - p5.2 1 + p5.2 2 - p5.2 3 + p5.2 4)‖
  have hcount_pairs : u ^ 4 * N ^ 5 / 8 ≤ ((Finset.univ.filter okPair).card : ℝ) := by
    let term : (Fin 5 → Vec p n × Vec p n) → ℂ := fun q =>
      (aS (q 0) * aS (q 1) * d_good (q 2) * aS (q 3) * aS (q 4)) *
        trM (mulM (P Λ)
          (mulM (mulM (R (q 0).1 (q 0).2) (R (q 1).1 (q 1).2))
            (mulM (R (q 2).1 (q 2).2) (mulM (R (q 3).1 (q 3).2) (R (q 4).1 (q 4).2)))))
    have hbound : ‖trM (mulM (P Λ) (mulM (mulM (Op aS) (Op aS))
        (mulM (Op d_good) (mulM (Op aS) (Op aS)))))‖ ≤
        (N ^ 5)⁻¹ * ((Finset.univ.filter okPair).card : ℝ) := by
      rw [trM_five_Op_expand, norm_mul, norm_inv, norm_pow, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let eqvPair : (Fin 5 → Vec p n × Vec p n) ≃ ((Fin 5 → Vec p n) × (Fin 5 → Vec p n)) :=
        Equiv.arrowProdEquivProdArrow _ _ _
      have hterm : ∀ q : Fin 5 → Vec p n × Vec p n,
          ‖term q‖ ≤ if okPair (eqvPair q) then (1 : ℝ) else 0 := by
        intro q
        dsimp only [term]
        rw [norm_mul, norm_trM_P_R_five hp Λ (fun i => (q i).1) (fun i => (q i).2)]
        by_cases hok : okPair (eqvPair q)
        · rw [ite_true_of hok]
          have hΛ : (q 0).2 - (q 1).2 + (q 2).2 - (q 3).2 + (q 4).2 ∈ Λ := by
            simp only [Λ, mem_filter, mem_univ, true_and]; exact hok.2.2.2
          rw [ite_true_of hΛ, mul_one]
          dsimp only [aS, d_good]
          have h0 : q 0 ∈ S := hok.1 0 (by decide)
          have h1 : q 1 ∈ S := hok.1 1 (by decide)
          have h3 : q 3 ∈ S := hok.1 3 (by decide)
          have h4 : q 4 ∈ S := hok.1 4 (by decide)
          have h2 : (q 2).1 ∉ B ∧ ε ≤ ‖W f (q 2).1 (q 2).2‖ := ⟨hok.2.1, hok.2.2.1⟩
          rw [ite_true_of h0, ite_true_of h1, ite_true_of h2, ite_true_of h3, ite_true_of h4]
          simp only [norm_mul, hc_norm, one_mul, mul_one]
          exact norm_W_le_one hf _ _
        · rw [ite_false_of hok]
          have hz : ‖aS (q 0) * aS (q 1) * d_good (q 2) * aS (q 3) * aS (q 4)‖ *
              (if (q 0).2 - (q 1).2 + (q 2).2 - (q 3).2 + (q 4).2 ∈ Λ then (1 : ℝ) else 0) = 0 := by
            by_cases h0 : q 0 ∈ S
            · by_cases h1 : q 1 ∈ S
              · by_cases h3 : q 3 ∈ S
                · by_cases h4 : q 4 ∈ S
                  · by_cases h2 : (q 2).1 ∉ B ∧ ε ≤ ‖W f (q 2).1 (q 2).2‖
                    · by_cases hΛ : (q 0).2 - (q 1).2 + (q 2).2 - (q 3).2 + (q 4).2 ∈ Λ
                      · exfalso
                        apply hok
                        refine ⟨fun i hi => ?_, h2.1, h2.2, (mem_filter.mp hΛ).2⟩
                        fin_cases i
                        · exact h0
                        · exact h1
                        · exact absurd rfl hi
                        · exact h3
                        · exact h4
                      · rw [ite_false_of hΛ, mul_zero]
                    · dsimp only [d_good]; rw [ite_false_of h2]; simp
                  · dsimp only [aS]; rw [ite_false_of h4]; simp
                · dsimp only [aS]; rw [ite_false_of h3]; simp
              · dsimp only [aS]; rw [ite_false_of h1]; simp
            · dsimp only [aS]; rw [ite_false_of h0]; simp
          exact le_of_eq hz
      change ‖∑ q : Fin 5 → Vec p n × Vec p n, term q‖ ≤ _
      calc ‖∑ q : Fin 5 → Vec p n × Vec p n, term q‖
          ≤ ∑ q : Fin 5 → Vec p n × Vec p n, ‖term q‖ := norm_sum_le univ term
        _ ≤ ∑ q, (if okPair (eqvPair q) then (1 : ℝ) else 0) := sum_le_sum fun q _ => hterm q
        _ = ∑ p5 : (Fin 5 → Vec p n) × (Fin 5 → Vec p n), (if okPair p5 then (1 : ℝ) else 0) :=
            Fintype.sum_equiv eqvPair _ _ fun _ => rfl
        _ = ((Finset.univ.filter okPair).card : ℝ) := by simp
    have h1 : u ^ 4 / 8 ≤ (N ^ 5)⁻¹ * ((Finset.univ.filter okPair).card : ℝ) :=
      hgood_tr.trans hbound
    have hN5 : 0 < N ^ 5 := pow_pos hN 5
    have h2 := mul_le_mul_of_nonneg_left h1 hN5.le
    calc u ^ 4 * N ^ 5 / 8 = N ^ 5 * (u ^ 4 / 8) := by ring
      _ ≤ N ^ 5 * ((N ^ 5)⁻¹ * ((Finset.univ.filter okPair).card : ℝ)) := h2
      _ = ((Finset.univ.filter okPair).card : ℝ) := by field_simp [hN5.ne']
  have hfiber : ∀ z : Fin 5 → Vec p n,
      (((Finset.univ.filter okPair).filter (fun p5 => p5.1 = z)).card : ℝ) ≤ (ε ^ 10)⁻¹ := by
    intro z
    let E : Fin 5 → Finset (Vec p n) := fun i =>
      Finset.univ.filter (fun ξ => ε ≤ ‖W f (z i) ξ‖)
    have hE_card : ∀ i : Fin 5, ((E i).card : ℝ) ≤ (ε ^ 2)⁻¹ := by
      intro i
      have h1 : ε ^ 2 * ((E i).card : ℝ) ≤ ∑ ξ : Vec p n, ‖W f (z i) ξ‖ ^ 2 := by
        calc ε ^ 2 * ((E i).card : ℝ)
            = ∑ _ξ ∈ E i, ε ^ 2 := by simp [mul_comm]
          _ ≤ ∑ ξ ∈ E i, ‖W f (z i) ξ‖ ^ 2 :=
              sum_le_sum fun ξ hξ => pow_le_pow_left₀ hε_pos.le (mem_filter.mp hξ).2 2
          _ ≤ ∑ ξ : Vec p n, ‖W f (z i) ξ‖ ^ 2 :=
              sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have h2 : ε ^ 2 * ((E i).card : ℝ) ≤ 1 := h1.trans (sum_norm_sq_W_le_one hp hf (z i))
      calc ((E i).card : ℝ) = (ε ^ 2)⁻¹ * (ε ^ 2 * ((E i).card : ℝ)) := by
            field_simp [hε_pos.ne']
        _ ≤ (ε ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (ε ^ 2)⁻¹ := mul_one _
    have hsub : ((Finset.univ.filter okPair).filter (fun p5 => p5.1 = z)).image Prod.snd ⊆
        Fintype.piFinset E := by
      intro ξ hξ
      rcases mem_image.mp hξ with ⟨p5, hp5, rfl⟩
      have h1 := mem_filter.mp hp5
      have hok := (mem_filter.mp h1.1).2
      have hpz : p5.1 = z := h1.2
      rw [Fintype.mem_piFinset]
      intro i
      simp only [E, mem_filter, mem_univ, true_and]
      by_cases hi : i = 2
      · subst hi
        have h2 : ε ≤ ‖W f (p5.1 2) (p5.2 2)‖ := hok.2.2.1
        rwa [hpz] at h2
      · have hS : (p5.1 i, p5.2 i) ∈ S := hok.1 i hi
        have hW : ε ≤ ‖W f (p5.1 i) (p5.2 i)‖ := hε_le_t.trans (hS_W (p5.1 i, p5.2 i) hS)
        rwa [hpz] at hW
    have hcard_le : ((Finset.univ.filter okPair).filter (fun p5 => p5.1 = z)).card ≤
        (Fintype.piFinset E).card := by
      rw [← Finset.card_image_of_injOn (f := Prod.snd)]
      · exact Finset.card_le_card hsub
      · intro a ha b hb hab
        rw [Finset.mem_coe] at ha hb
        exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    have hprod_card : ((Fintype.piFinset E).card : ℝ) = ∏ i : Fin 5, ((E i).card : ℝ) := by
      rw [Fintype.card_piFinset]; push_cast; rfl
    calc (((Finset.univ.filter okPair).filter (fun p5 => p5.1 = z)).card : ℝ)
        ≤ ((Fintype.piFinset E).card : ℝ) := by exact_mod_cast hcard_le
      _ = ∏ i : Fin 5, ((E i).card : ℝ) := hprod_card
      _ ≤ ∏ _i : Fin 5, (ε ^ 2)⁻¹ := by
          gcongr with i _
          exact hE_card i
      _ = ((ε ^ 2)⁻¹) ^ 5 := by simp
      _ = (ε ^ 10)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hmaps : ∀ p5 ∈ Finset.univ.filter okPair, p5.1 ∈ Finset.univ.filter good := by
    intro p5 hp5
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨p5.2, (mem_filter.mp hp5).2⟩
  have hpair_le : ((Finset.univ.filter okPair).card : ℝ) ≤
      ((Finset.univ.filter good).card : ℝ) * (ε ^ 10)⁻¹ := by
    have hnat : (Finset.univ.filter okPair).card =
        ∑ z ∈ Finset.univ.filter good,
          ((Finset.univ.filter okPair).filter (fun p5 => p5.1 = z)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hreal : ((Finset.univ.filter okPair).card : ℝ) =
        ∑ z ∈ Finset.univ.filter good,
          (((Finset.univ.filter okPair).filter (fun p5 => p5.1 = z)).card : ℝ) := by
      exact_mod_cast hnat
    rw [hreal]
    calc ∑ z ∈ Finset.univ.filter good,
            (((Finset.univ.filter okPair).filter (fun p5 => p5.1 = z)).card : ℝ)
        ≤ ∑ _z ∈ Finset.univ.filter good, (ε ^ 10)⁻¹ := sum_le_sum fun z _ => hfiber z
      _ = ((Finset.univ.filter good).card : ℝ) * (ε ^ 10)⁻¹ := by simp
  have hcomb : u ^ 4 * N ^ 5 / 8 ≤ ((Finset.univ.filter good).card : ℝ) * (ε ^ 10)⁻¹ :=
    hcount_pairs.trans hpair_le
  have hε10 : 0 < ε ^ 10 := pow_pos hε_pos 10
  have hmul := mul_le_mul_of_nonneg_right hcomb hε10.le
  calc u ^ 4 * ε ^ 10 * N ^ 5 / 8
      = (u ^ 4 * N ^ 5 / 8) * ε ^ 10 := by ring
    _ ≤ ((Finset.univ.filter good).card : ℝ) * (ε ^ 10)⁻¹ * ε ^ 10 := hmul
    _ = ((Finset.univ.filter good).card : ℝ) := by field_simp [hε10.ne']

end Helpers

end

end BenGreenU4Five

theorem Conjectures.BenGreen.U4Five : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    let dot := fun (a x : V) => ∑ i, a i * x i
    let e := fun z : ZMod p => (ZMod.stdAddChar z : ℂ)
    let W := fun m ξ : V => ((p : ℂ)^n)⁻¹ * ∑ x : V, f (2 • m - x) * star (f x) * e (2 * dot ξ (x - m))
    let F := fun ξ : V => ((p : ℂ)^n)⁻¹ * ∑ x : V, f x * e (-dot ξ x)
    ∀ (S : Finset (V × V)) (K : ℝ), S.Nonempty → (S.card : ℝ) ≤ N → 1 ≤ K →
    ((((S ×ˢ S).image (fun z => z.1 + z.2)).card : ℕ) : ℝ) ≤ K * N →
    ∀ t : ℝ, 0 < t →
    (∀ z ∈ S, t ≤ ‖W z.1 z.2‖) →
    let u := t * S.card / N
    let M := ((S.image Prod.snd).card : ℝ)
    let ε := u^4 / (16 * Real.sqrt K)
    ∀ B : Finset V, (B.card : ℝ) ≤ u^8 * N / 256 → (∀ z ∈ S, z.1 ∉ B) →
    let good := fun z : Fin 5 → V => ∃ ξ : Fin 5 → V,
      (∀ i, i ≠ 2 → (z i, ξ i) ∈ S) ∧ z 2 ∉ B ∧ ε ≤ ‖W (z 2) (ξ 2)‖ ∧
      u^2 / (2 * Real.sqrt M) ≤ ‖F (ξ 0 - ξ 1 + ξ 2 - ξ 3 + ξ 4)‖
    u^4 * ε^10 * N^5 / 8 ≤ ((Finset.univ.filter good).card : ℝ)) := by
  intro p _ hp n V N f hf dot e W F S K hSne hScard hK1 hSS t ht hS_W u M ε B hBcard hSB good
  have h := BenGreenU4Five.u4_five_proof p hp n f hf S K hSne hScard hK1 hSS t ht hS_W B hBcard hSB
  convert h using 2
  congr 1
