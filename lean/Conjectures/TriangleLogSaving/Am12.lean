import Mathlib

/- Expand the fourth power as a quadruple product, and integrate
   the resulting finite Fourier series coordinate by coordinate.
   Equality of the prime-exponent vectors is equivalent to ab=cd;
   on this diagonal both the logarithmic twist and the square roots
   simplify before taking real parts.
-/


open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Torus12

def E (t : ℝ) := Complex.exp (Complex.I * (t : ℂ))

lemma e_add (s t : ℝ) : E (s + t) = E s * E t := by
  rw [E, E, E, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_sub (s t : ℝ) : E (s - t) = E s * conj (E t) := by
  simp [E, mul_add, sub_eq_add_neg, Complex.exp_add, ← Complex.exp_conj]

lemma e_re (t : ℝ) : (E t).re = Real.cos t := by
  rw [E, mul_comm, Complex.exp_ofReal_mul_I_re]

lemma wave (k : ℤ) :
    (∫ x : ℝ in Set.Icc 0 1, E (2 * Real.pi * ((k : ℝ) * x))) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [E, Real.volume_real_Icc]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  let c := (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 := mul_ne_zero hk'
    (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
  have eq (x : ℝ) : E (2 * Real.pi * ((k : ℝ) * x)) = Complex.exp (c * x) := by
    unfold E c
    push_cast
    congr 1
    ring
  simp_rw [eq]
  rw [ite_eq_right hk, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    integral_exp_mul_complex hc]
  simp [c, Complex.exp_int_mul_two_pi_mul_I]

lemma torus {l : ℕ} (k : Fin l → ℤ) :
    (∫ x in Set.Icc (0 : Fin l → ℝ) 1,
      E (2 * Real.pi * (∑ i, ((k i : ℝ) * x i)))) =
        if k = 0 then (1 : ℂ) else 0 := by
  let φ := fun i (u : ℝ) => E (2 * Real.pi * ((k i : ℝ) * u))
  have eq (x : Fin l → ℝ) :
      E (2 * Real.pi * (∑ i, ((k i : ℝ) * x i))) = ∏ i, φ i (x i) := by
    simp only [E, φ, Finset.mul_sum, Complex.ofReal_sum, Complex.exp_sum]
  simp_rw [eq]
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod φ]
  change (∏ i, ∫ t in Set.Icc (0:ℝ) 1, E (2 * Real.pi * ((k i : ℝ) * t))) = _
  simp_rw [wave]
  by_cases hk : k = 0
  · simp [hk]
  rw [ite_eq_right hk]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

end Torus12

end


noncomputable section

namespace Torus12

def ints (K : ℕ) := Finset.Icc 1 K

def S (K n : ℕ) (x : Fin (K+1) → ℝ) :=
  ∑ p ∈ (ints K).filter Nat.Prime,
    (n.factorization p : ℝ) * x (Fin.ofNat (K+1) p)

lemma coord (K n : ℕ) (x : Fin (K+1) → ℝ) :
    S K n x = ∑ i : Fin (K+1), (n.factorization i.val : ℝ) * x i := by
  let f := fun p : ℕ => (n.factorization p : ℝ) * x (Fin.ofNat (K+1) p)
  have hs : (ints K).filter Nat.Prime ⊆ Finset.range (K+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp
      (Finset.mem_filter.mp hp).1).2)
  calc
    _ = ∑ p ∈ Finset.range (K+1), f p := by
      refine Finset.sum_subset hs ?_
      intro p hp hnp
      have h : ¬ Nat.Prime p := fun h => hnp (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨h.one_lt.le, Nat.le_of_lt_succ (Finset.mem_range.mp hp)⟩, h⟩)
      simp [Nat.factorization_eq_zero_of_not_prime n h]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl ?_
      intro i _
      have h : Fin.ofNat (K+1) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simp only [f, h]

def freq (K a b c d : ℕ) (i : Fin (K + 1)) : ℤ :=
  a.factorization i.val + (b.factorization i.val : ℤ) -
    c.factorization i.val - d.factorization i.val

lemma freq_eq {K a b c d : ℕ} (ha : a ∈ ints K) (hb : b ∈ ints K)
    (hc : c ∈ ints K) (hd : d ∈ ints K) :
    freq K a b c d = 0 ↔ a*b = c*d := by
  obtain ⟨ha0,haK⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb0,hbK⟩ := Finset.mem_Icc.mp hb
  obtain ⟨hc0,hcK⟩ := Finset.mem_Icc.mp hc
  obtain ⟨hd0,hdK⟩ := Finset.mem_Icc.mp hd
  have h (p : ℕ) : (a*b).factorization p = (c*d).factorization p ↔
      (a.factorization p : ℤ) + b.factorization p - c.factorization p -
        d.factorization p = 0 := by
    rw [Nat.factorization_mul (by omega) (by omega),
      Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, Finsupp.add_apply]
    omega
  constructor
  · intro he
    apply Nat.eq_of_factorization_eq (by positivity) (by positivity)
    intro p
    apply (h p).mpr
    by_cases hp : p ≤ K
    · exact congrFun he ⟨p, Nat.lt_succ_of_le hp⟩
    simp only [Nat.factorization_eq_zero_of_lt (show a < p by omega),
      Nat.factorization_eq_zero_of_lt (show b < p by omega),
      Nat.factorization_eq_zero_of_lt (show c < p by omega),
      Nat.factorization_eq_zero_of_lt (show d < p by omega)]
    norm_num
  · intro he
    funext i
    exact (h i.val).mp (by rw [he])

lemma freq_sum (K a b c d : ℕ) (x : Fin (K+1) → ℝ) :
    (∑ i, (freq K a b c d i : ℝ) * x i) = S K a x + S K b x - S K c x - S K d x := by
  simp only [coord, freq, Int.cast_sub, Int.cast_add, Int.cast_natCast, sub_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib]

end Torus12

end


open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Torus12

def twist (K : ℕ) (g : ℕ → ℝ) (v : ℝ) (n : ℕ) (x : Fin (K+1) → ℝ) : ℂ :=
  E (g n - v * Real.log n + 2*Real.pi * S K n x) / (Real.sqrt n : ℂ)

def Q (a b c d : ℂ) : ℂ := a * b * conj c * conj d

lemma quad_four (z : ℕ → ℂ) (I : Finset ℕ) :
    ‖∑ n ∈ I, z n‖^4 =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I, (Q (z a) (z b) (z c) (z d)).re := by
  have h (t : ℂ) : ‖t‖^4 = (Q t t t t).re := by
    unfold Q
    rw [show t * t * conj t * conj t = (t * conj t)^2 by ring,
      Complex.mul_conj', ← pow_mul, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [h]
  simp only [Q, map_sum, mul_assoc, Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum]

lemma qterm (A B C D r s t u : ℝ) :
    Q (E A / r) (E B / s) (E C / t) (E D / u) =
      E (A+B-C-D) / ((r*s*t*u : ℝ) : ℂ) := by
  simp only [Q, e_add, e_sub, map_div₀, Complex.conj_ofReal, Complex.ofReal_mul,
    div_mul_div_comm]

lemma qcont (K : ℕ) (g : ℕ → ℝ) (v : ℝ) (a b c d : ℕ) :
    Continuous (fun x => Q (twist K g v a x) (twist K g v b x)
      (twist K g v c x) (twist K g v d x)) := by
  have h (n : ℕ) : Continuous (twist K g v n) := by
    unfold twist E S
    fun_prop
  unfold Q
  exact (((h a).mul (h b)).mul (h c).star).mul (h d).star

lemma qintegral {K : ℕ} (g : ℕ → ℝ) (v : ℝ) {a b c d : ℕ}
    (ha : a ∈ ints K) (hb : b ∈ ints K) (hc : c ∈ ints K) (hd : d ∈ ints K) :
    (∫ x in Set.Icc (0 : Fin (K+1) → ℝ) 1, (Q (twist K g v a x) (twist K g v b x)
      (twist K g v c x) (twist K g v d x)).re) =
    if a*b = c*d then Real.cos (g a+g b-g c-g d)/((a:ℝ)*b) else 0 := by
  let L := Real.log a + Real.log b - Real.log c - Real.log d
  let H := g a + g b - g c - g d - v * L
  let R := Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d
  have eq (x : Fin (K+1) → ℝ) :
      Q (twist K g v a x) (twist K g v b x) (twist K g v c x) (twist K g v d x) =
      E H / (R:ℂ) * E (2*Real.pi*(∑ i, (freq K a b c d i : ℝ)*x i)) := by
    unfold twist
    rw [qterm, freq_sum, div_mul_eq_mul_div, ← e_add]
    unfold R H L
    congr 2
    ring
  have hi := (qcont K g v a b c d).continuousOn.integrableOn_Icc (a := (0 : Fin (K+1) → ℝ)) (b := 1) (μ := volume)
  rw [show (∫ x in Set.Icc (0 : Fin (K+1) → ℝ) 1, (Q (twist K g v a x)
      (twist K g v b x) (twist K g v c x) (twist K g v d x)).re) =
      (∫ x in Set.Icc (0 : Fin (K+1) → ℝ) 1, Q (twist K g v a x)
      (twist K g v b x) (twist K g v c x) (twist K g v d x)).re from integral_re hi]
  simp_rw [eq]
  rw [integral_const_mul, torus]
  by_cases he : a*b = c*d
  · rw [ite_eq_left ((freq_eq ha hb hc hd).mpr he), ite_eq_left he, mul_one]
    have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 from Nat.ne_of_gt (Finset.mem_Icc.mp ha).1)
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast (show b ≠ 0 from Nat.ne_of_gt (Finset.mem_Icc.mp hb).1)
    have hc' : (c:ℝ) ≠ 0 := by exact_mod_cast (show c ≠ 0 from Nat.ne_of_gt (Finset.mem_Icc.mp hc).1)
    have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 from Nat.ne_of_gt (Finset.mem_Icc.mp hd).1)
    have he' : (a:ℝ)*b = c*d := by exact_mod_cast he
    have hl : L = 0 := by
      unfold L
      rw [sub_sub, ← Real.log_mul ha' hb', ← Real.log_mul hc' hd', he', sub_self]
    have hr : R = (a:ℝ)*b := by
      unfold R
      rw [mul_assoc (Real.sqrt a * Real.sqrt b), ← Real.sqrt_mul (by positivity),
        ← Real.sqrt_mul (by positivity), ← he', Real.mul_self_sqrt (by positivity)]
    rw [hr, Complex.div_ofReal_re, e_re]
    simp [H, hl]
  · rw [ite_eq_right ((freq_eq ha hb hc hd).not.mpr he), ite_eq_right he, mul_zero,
      Complex.zero_re]

end Torus12

end


open MeasureTheory

noncomputable section

namespace Torus12

def moment (K : ℕ) (g : ℕ → ℝ) (v : ℝ) :=
  ∫ x in Set.Icc (0 : Fin (K+1) → ℝ) 1, ‖∑ n ∈ ints K, twist K g v n x‖^4

lemma expand (K : ℕ) (g : ℕ → ℝ) (v : ℝ) :
    moment K g v = ∑ a ∈ ints K, ∑ b ∈ ints K, ∑ c ∈ ints K, ∑ d ∈ ints K,
      if a*b = c*d then Real.cos (g a+g b-g c-g d)/((a:ℝ)*b) else 0 := by
  let Y := Fin (K+1) → ℝ
  let F := fun a b c d (x : Y) => (Q (twist K g v a x) (twist K g v b x)
    (twist K g v c x) (twist K g v d x)).re
  have hF (a b c d : ℕ) : Continuous (F a b c d) := Complex.continuous_re.comp (qcont K g v a b c d)
  have exch {G : ℕ → Y → ℝ} (hg : ∀ i, Continuous (G i)) :
      (∫ x in Set.Icc (0:Y) 1, ∑ i ∈ ints K, G i x) =
      ∑ i ∈ ints K, ∫ x in Set.Icc (0:Y) 1, G i x :=
    integral_finsetSum _ (fun i _ => (hg i).continuousOn.integrableOn_Icc)
  unfold moment
  simp_rw [quad_four]
  change (∫ x in Set.Icc (0:Y) 1, ∑ a ∈ ints K, ∑ b ∈ ints K, ∑ c ∈ ints K,
    ∑ d ∈ ints K, F a b c d x) = _
  rw [exch (fun a => by fun_prop)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [exch (fun b => by fun_prop)]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [exch (fun c => by fun_prop)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [exch (hF a b c)]
  exact Finset.sum_congr rfl fun _ hd => qintegral g v ha hb hc hd

lemma main (K : ℕ) (g : ℕ → ℝ) (v : ℝ) :
    moment K 0 v - moment K g v =
    ∑ a ∈ ints K, ∑ b ∈ ints K, ∑ c ∈ ints K, ∑ d ∈ ints K,
      if a*b = c*d then (1-Real.cos (g a+g b-g c-g d))/((a:ℝ)*b) else 0 := by
  rw [expand, expand]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases he : a*b = c*d <;> simp [he, sub_div]

end Torus12

end

theorem Conjectures.TriangleLogSaving.Am12 : open MeasureTheory in
open scoped Classical in
let E := fun r : ℝ => Complex.exp (Complex.I * r)

∀ (K : ℕ) (g : ℕ → ℝ) (v : ℝ), 1 ≤ K →
let I := Finset.Icc 1 K
let P := I.filter Nat.Prime
let A := fun (h : ℕ → ℝ) (x : Fin (K+1) → ℝ) =>
  ∑ n ∈ I, E (h n - v * Real.log n +
    2*Real.pi*(∑ p ∈ P, (n.factorization p : ℝ) * x (Fin.ofNat (K+1) p))) /
      (Real.sqrt n : ℂ)
let M := fun h => ∫ x in Set.Icc (0 : Fin (K+1) → ℝ) 1, ‖A h x‖^4
M 0 - M g = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I,
  if a*b = c*d then (1-Real.cos (g a+g b-g c-g d))/((a:ℝ)*b) else 0 := by
  intro _ K g v _
  exact Torus12.main K g v
