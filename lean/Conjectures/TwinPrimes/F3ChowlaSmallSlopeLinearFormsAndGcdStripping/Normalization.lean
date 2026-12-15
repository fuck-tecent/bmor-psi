import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic

/- Task06Base.lean -/
/- Goldbach twin-primes, L-twin-primes-f3-chowla-small-slope-linear-forms-and-gcd-stripping
   OurGoldbachProofs/fq-char3-exp-two-point-chowla, HarvestStatements.Task06Stmt. -/
namespace Chowla06

def Task06 : Prop :=
(∀ (a b c d X : Polynomial (ZMod 3)),
  Polynomial.Monic a →
  let q : Polynomial (ZMod 3) := Polynomial.divByMonic b a
  let r : Polynomial (ZMod 3) := Polynomial.modByMonic b a
  let X' : Polynomial (ZMod 3) := X + q
  let d' : Polynomial (ZMod 3) := d - c * q
  a * X + b = a * X' + r ∧
  c * X + d = c * X' + d' ∧
  Polynomial.degree r < Polynomial.degree a ∧
  a * d' - c * r = a * d - c * b) ∧
(∀ (A F₀ : ℕ),
  1 ≤ A → 1 ≤ F₀ →
  (ArithmeticFunction.moebius (A * F₀) : ℤ) =
    ArithmeticFunction.moebius A * ArithmeticFunction.moebius F₀ *
      (Nat.divisors (Nat.gcd A F₀)).sum (fun E => ArithmeticFunction.moebius E)) ∧
(∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (MN : Finset (Polynomial (ZMod 3))),
      (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
    ∀ (mu : Polynomial (ZMod 3) → ℤ),
      (∀ f : Polynomial (ZMod 3),
        (f = 0 → mu f = 0) ∧
        (f ≠ 0 →
          (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
          (¬ Squarefree f → mu f = 0))) →
    ∀ (a b c d : Polynomial (ZMod 3)),
      a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
      (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
      (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
    ∀ (ψ : Polynomial (ZMod 3) → ℂ),
      ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
      (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
      ‖((3 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
        C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ))))

def UniformDecay : Prop :=
(∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧
  ∀ (N : ℕ), 1 ≤ N →
    ∀ (MN : Finset (Polynomial (ZMod 3))),
      (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
    ∀ (mu : Polynomial (ZMod 3) → ℤ),
      (∀ f : Polynomial (ZMod 3),
        (f = 0 → mu f = 0) ∧
        (f ≠ 0 →
          (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
          (¬ Squarefree f → mu f = 0))) →
    ∀ (a b c d : Polynomial (ZMod 3)),
      a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
      (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
      (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
      (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
    ∀ (ψ : Polynomial (ZMod 3) → ℂ),
      ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
      (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
      ‖((3 : ℂ) ^ N)⁻¹ *
        MN.sum (fun X =>
          ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
        C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ))))

open Polynomial ArithmeticFunction

theorem euclidean_shift :
(∀ (a b c d X : Polynomial (ZMod 3)),
  Polynomial.Monic a →
  let q : Polynomial (ZMod 3) := Polynomial.divByMonic b a
  let r : Polynomial (ZMod 3) := Polynomial.modByMonic b a
  let X' : Polynomial (ZMod 3) := X + q
  let d' : Polynomial (ZMod 3) := d - c * q
  a * X + b = a * X' + r ∧
  c * X + d = c * X' + d' ∧
  Polynomial.degree r < Polynomial.degree a ∧
  a * d' - c * r = a * d - c * b) := by
  intro a b c d x ha
  dsimp only
  have h := modByMonic_add_div b a
  refine ⟨?_, ?_, degree_modByMonic_lt b ha, ?_⟩
  · calc
      _ = a * x + (b %ₘ a + a * (b /ₘ a)) := congrArg (a * x + ·) h.symm
      _ = _ := by ring
  · ring
  · calc
      _ = a * d - c * (b %ₘ a + a * (b /ₘ a)) := by ring
      _ = _ := congrArg (fun t => a * d - c * t) h

theorem nat_gcd_strip :
(∀ (A F₀ : ℕ),
  1 ≤ A → 1 ≤ F₀ →
  (ArithmeticFunction.moebius (A * F₀) : ℤ) =
    ArithmeticFunction.moebius A * ArithmeticFunction.moebius F₀ *
      (Nat.divisors (Nat.gcd A F₀)).sum (fun E => ArithmeticFunction.moebius E)) := by
  intro A F _ _
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  split
  next h => rw [mul_one, isMultiplicative_moebius.map_mul_of_coprime h]
  next h =>
    rw [mul_zero]
    exact moebius_eq_zero_of_not_squarefree (fun hs => h (Nat.coprime_of_squarefree_mul hs))

theorem task06_iff : Task06 ↔ UniformDecay :=
  ⟨fun h => h.2.2, fun h => ⟨euclidean_shift, nat_gcd_strip, h⟩⟩
end Chowla06

/- Task06Algebra.lean -/
namespace Chowla06
open Polynomial UniqueFactorizationMonoid
open scoped Classical

abbrev R := Polynomial (ZMod 3)

def Mob (μ : R → ℤ) : Prop :=
  ∀ f, (f = 0 → μ f = 0) ∧ (f ≠ 0 →
    (Squarefree f → μ f = (-1 : ℤ) ^ (normalizedFactors f).card) ∧
    (¬ Squarefree f → μ f = 0))

variable {μ : R → ℤ} {a b c d u v g : R} {N : ℕ}

theorem Mob.bound (h : Mob μ) (f : R) : ‖(μ f : ℂ)‖ ≤ 1 := by
  by_cases hf : f = 0
  · simp [(h f).1 hf]
  by_cases hs : Squarefree f
  · simp [((h f).2 hf).1 hs]
  · simp [((h f).2 hf).2 hs]

theorem Mob.kill (h : Mob μ) {f : R} (hn : ¬ Squarefree f) : μ f = 0 := by
  by_cases hf : f = 0
  · exact (h f).1 hf
  · exact ((h f).2 hf).2 hn

theorem Mob.repeated (h : Mob μ) {P f : R} (hp : ¬ IsUnit P) (hd : P ^ 2 ∣ f) :
    μ f = 0 :=
  h.kill fun hs => hp (hs P (by rwa [← pow_two]))

theorem Mob.strip (h : Mob μ) (a b : R) :
    μ (a*b) = if IsCoprime a b then μ a * μ b else 0 := by
  split
  next hc =>
    by_cases ha : a = 0
    · simp [ha, (h 0).1 rfl]
    by_cases hb : b = 0
    · simp [hb, (h 0).1 rfl]
    by_cases hsa : Squarefree a
    · by_cases hsb : Squarefree b
      · have hs : Squarefree (a*b) := squarefree_mul_iff.mpr ⟨hc.isRelPrime,hsa,hsb⟩
        rw [((h _).2 (mul_ne_zero ha hb)).1 hs, ((h _).2 ha).1 hsa, ((h _).2 hb).1 hsb,
          normalizedFactors_mul ha hb, Multiset.card_add, pow_add]
      · rw [h.kill hsb, mul_zero]
        exact h.kill fun hs => hsb (squarefree_mul_iff.mp hs).2.2
    · rw [h.kill hsa, zero_mul]
      exact h.kill fun hs => hsa (squarefree_mul_iff.mp hs).2.1
  next hc =>
    exact h.kill fun hs => hc (isRelPrime_iff_isCoprime.mp (squarefree_mul_iff.mp hs).1)

/-- A centered row has value a*u+b on deg u < N. Its value b at the origin
is monic even when a has leading coefficient -1. -/
def Row (N : ℕ) (a b : R) : Prop :=
  a ≠ 0 ∧ b.Monic ∧ b.natDegree = N + a.natDegree

theorem factor_pair (ha : a ≠ 0) (b : R) :
    ∃ g A B : R, g.Monic ∧ A ≠ 0 ∧ a = g*A ∧ b = g*B ∧ IsCoprime A B := by
  let g := gcd a b
  have hg : g ≠ 0 := gcd_ne_zero_of_left ha
  have hm : g.Monic := (normalize_eq_self_iff_monic hg).mp (normalize_gcd a b)
  exact ⟨g, a / g, b / g, hm, left_div_gcd_ne_zero ha,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_left a b)).symm,
    (EuclideanDomain.mul_div_cancel' hg (gcd_dvd_right a b)).symm,
    isCoprime_div_gcd_div_gcd_of_gcd_ne_zero hg⟩

theorem Row.strip (h : Row N a b) :
    ∃ g A B : R, g.Monic ∧ Row N A B ∧ a = g*A ∧ b = g*B ∧ IsCoprime A B ∧
      a.natDegree = g.natDegree + A.natDegree := by
  obtain ⟨g,A,B,hg,hA,rfl,rfl,hc⟩ := factor_pair h.1 b
  have hB := hg.of_mul_monic_left h.2.1
  have ha := natDegree_mul hg.ne_zero hA
  refine ⟨g,A,B,hg,⟨hA,hB,?_⟩,rfl,rfl,hc,ha⟩
  have hh := h.2.2
  rw [ha, hg.natDegree_mul hB] at hh
  omega

theorem content_det (g u a b c d : R) :
    (g*a)*(u*d)-(u*c)*(g*b) = (g*u)*(a*d-c*b) := by ring

theorem slope_det (g a b c d : R) :
    (g*a)*d-(g*c)*b = g*(a*d-c*b) := by ring

theorem primitive_det (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hac : IsCoprime a c) : IsCoprime (c*a) (a*d-c*b) := by
  apply IsCoprime.mul_left
  · obtain ⟨s,t,h⟩ := hac.symm.mul_right hcd
    exact ⟨s + t*b,t,by linear_combination h⟩
  · obtain ⟨s,t,h⟩ := hac.mul_right hab
    exact ⟨s + t*d,-t,by linear_combination h⟩

end Chowla06

/- Task06Fourier.lean -/
namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

def box (N : ℕ) : Finset R :=
  let _ := Fintype.ofEquiv (Fin N → ZMod 3) (degreeLTEquiv (ZMod 3) N).toEquiv.symm
  univ.image fun x : degreeLT (ZMod 3) N => x.val

@[simp] theorem mem_box {x : R} {N : ℕ} :
    x ∈ box N ↔ x.degree < (N : WithBot ℕ) := by
  simp only [box, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨u,rfl⟩; exact mem_degreeLT.mp u.property,
    fun h => ⟨⟨x,mem_degreeLT.mpr h⟩,rfl⟩⟩

def Twist (ψ : R → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ u v, ψ (u+v) = ψ u * ψ v) ∧ ∀ u, ‖ψ u‖ = 1

def Bound (S : Finset R) (f : R → ℂ) (B : ℝ) : Prop :=
  ∀ ψ : R → ℂ, Twist ψ → ‖∑ x ∈ S, ψ x * f x‖ ≤ B

variable {S : Finset R} {f : R → ℂ} {B : ℝ} {g : R}

theorem Bound.mono (h : Bound S f B) {L : ℝ} (hl : B ≤ L) : Bound S f L :=
  fun ψ hψ => (h ψ hψ).trans hl

theorem Bound.nonneg (h : Bound S f B) : 0 ≤ B :=
  (norm_nonneg _).trans (h (fun _ => 1) ⟨rfl,by simp,by simp⟩)

/-- Restricting an unnormalized sum to a single additive fiber costs no
factor if the original bound holds for every additive character. -/
theorem Bound.fiber (h : Bound S f B) {H : Type} [AddCommGroup H] [Fintype H]
    (q : R →+ H) (t : H) :
    Bound (S.filter (fun x => q x = t)) f B := by
  intro ψ hψ
  have hχ (χ : AddChar H ℂ) :
      ‖∑ x ∈ S, χ (q x - t) * (ψ x * f x)‖ ≤ B := by
    have ht : Twist (fun x => χ (q x) * ψ x) := by
      refine ⟨by simp [hψ.1],fun u v => ?_,fun u => ?_⟩
      · dsimp only
        rw [map_add, χ.map_add_eq_mul, hψ.2.1]
        ring
      · rw [norm_mul, χ.norm_apply, hψ.2.2, one_mul]
    calc
      _ = ‖χ (-t) * ∑ x ∈ S, (χ (q x) * ψ x) * f x‖ := by
        rw [mul_sum]
        congr 1
        exact sum_congr rfl fun x _ => by
          rw [sub_eq_add_neg, χ.map_add_eq_mul]
          ring
      _ ≤ B := by rw [norm_mul, χ.norm_apply, one_mul]; exact h _ ht
  have ht : (Fintype.card H : ℂ) * ∑ x ∈ S.filter (fun x => q x = t), ψ x * f x =
      ∑ χ : AddChar H ℂ, ∑ x ∈ S, χ (q x - t) * (ψ x * f x) := by
    rw [sum_comm, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
    split <;> simp
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card H)).mp
  rw [← Complex.norm_natCast, ← norm_mul, ht, Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun χ _ => hχ χ)).trans ?_)
  rw [sum_const, card_univ, AddChar.card_eq, nsmul_eq_mul]

/-- Quotient coordinates, also valid for reducible g and g = 1.
Power basis construction as in Chowla02.crtField, CrtJet.lean. -/
abbrev residueFinite (hg : g.Monic) : Fintype (AdjoinRoot g) :=
  Fintype.ofEquiv (Fin g.natDegree → ZMod 3) (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv.symm

theorem Bound.periodic (h : Bound S f B) (hg : g.Monic) (w : R → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (hp : ∀ x y, g ∣ x-y → w x = w y) :
    Bound S (fun x => w x * f x) ((3:ℝ)^g.natDegree * B) := by
  let _ := residueFinite hg
  have hc : Fintype.card (AdjoinRoot g) = 3^g.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasisAux' hg).equivFun.toEquiv,
      Fintype.card_fun, ZMod.card, Fintype.card_fin]
  intro ψ hψ
  let q := (AdjoinRoot.mk g).toAddMonoidHom
  have ht (t : AdjoinRoot g) :
      ‖∑ x ∈ S.filter (fun x => q x = t), ψ x * (w x * f x)‖ ≤ B := by
    let y := AdjoinRoot.modByMonicHom hg t
    have hy : q y = t := AdjoinRoot.mk_leftInverse hg t
    calc
      _ = ‖w y * ∑ x ∈ S.filter (fun x => q x = t), ψ x * f x‖ := by
        rw [mul_sum]
        congr 1
        refine sum_congr rfl fun x hx => ?_
        have he : q x = q y := ((mem_filter.mp hx).2).trans hy.symm
        rw [hp x y (AdjoinRoot.mk_eq_mk.mp he)]
        ring
      _ ≤ B := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw y)).trans (h.fiber q t ψ hψ)
  rw [← sum_fiberwise S q (fun x => ψ x * (w x * f x))]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => ht t)).trans ?_)
  rw [sum_const, card_univ, hc, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

end
end Chowla06

/- Task06Content.lean -/
namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

def pair (μ : R → ℤ) (a b c d x : R) : ℂ :=
  (μ (a*x+b) : ℂ) * (μ (c*x+d) : ℂ)

def mask (μ : R → ℤ) (g a b x : R) : ℂ :=
  if IsCoprime g (a*x+b) then (μ g : ℂ) else 0

variable {μ : R → ℤ} {a b c d g t x y : R} {S : Finset R} {B : ℝ}

theorem mask_le (hμ : Mob μ) (g a b x : R) : ‖mask μ g a b x‖ ≤ 1 := by
  unfold mask
  split
  · exact hμ.bound _
  · simp

theorem coprime_mod (h : g ∣ x-y) : IsCoprime g x ↔ IsCoprime g y := by
  rw [← isRelPrime_iff_isCoprime, ← isRelPrime_iff_isCoprime]
  exact ⟨fun hc p hp hy => hc hp ((dvd_sub_left hy).mp (hp.trans h)),
    fun hc p hp hx => hc hp ((dvd_sub_right hx).mp (hp.trans h))⟩

theorem mask_periodic (μ : R → ℤ) (a b : R) (h : g ∣ x-y) :
    mask μ g a b x = mask μ g a b y := by
  have hd : g ∣ (a*x+b)-(a*y+b) := by
    rw [add_sub_add_right_eq_sub, ← mul_sub]
    exact h.mul_left a
  simp only [mask, coprime_mod hd]

theorem Mob.row_factor (hμ : Mob μ) (g a b x : R) :
    (μ (g*a*x+g*b) : ℂ) = mask μ g a b x * (μ (a*x+b) : ℂ) := by
  rw [mul_assoc, ← mul_add, hμ.strip, mask]
  split <;> simp

/-- Each content factor is treated independently, including the case of
a common prime in both contents. No condition on their multiplicities. -/
theorem Bound.restore_content (h : Bound S (pair μ a b c d) B)
    (hμ : Mob μ) (hg : g.Monic) (ht : t.Monic) :
    Bound S (pair μ (g*a) (g*b) (t*c) (t*d)) ((3:ℝ)^(g.natDegree+t.natDegree) * B) := by
  let w := fun x => mask μ g a b x * mask μ t c d x
  have he : pair μ (g*a) (g*b) (t*c) (t*d) = fun x => w x * pair μ a b c d x := by
    funext x
    dsimp only [w,pair]
    rw [hμ.row_factor, hμ.row_factor]
    ring
  rw [he, ← hg.natDegree_mul ht]
  apply h.periodic (hg.mul ht)
  · intro x
    dsimp only [w]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mask_le hμ _ _ _ _)).trans
      (mask_le hμ _ _ _ _)
  · intro x y hd
    exact congrArg₂ (· * ·)
      (mask_periodic μ a b ((dvd_mul_right g t).trans hd))
      (mask_periodic μ c d ((dvd_mul_left t g).trans hd))

end
end Chowla06

/- Task06Center.lean -/
namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

def Monics (N : ℕ) (S : Finset R) : Prop :=
  ∀ x, x ∈ S ↔ x.Monic ∧ x.natDegree = N

variable {N : ℕ} {x a b c d : R} {S : Finset R}

theorem center_mem : x - X^N ∈ box N ↔ x.Monic ∧ x.natDegree = N := by
  have hm : (X^N : R).Monic := monic_X_pow _
  have hd : (X^N : R).degree = (N : WithBot ℕ) := degree_X_pow _
  rw [mem_box, ← hd]
  constructor
  · intro h
    have ht := hm.add_of_left h
    have hn := (natDegree_add_eq_left_of_degree_lt h).trans (natDegree_X_pow _)
    rw [add_sub_cancel] at ht hn
    exact ⟨ht,hn⟩
  · rintro ⟨hx,hn⟩
    apply degree_sub_lt_right _ hm.ne_zero (hx.leadingCoeff.trans hm.leadingCoeff.symm)
    rw [degree_eq_natDegree hx.ne_zero,hn,hd]

def monics (N : ℕ) : Finset R := (box N).image fun u => u+X^N

theorem monics_spec (N : ℕ) : Monics N (monics N) := by
  intro x
  rw [monics,mem_image,← center_mem]
  exact ⟨by rintro ⟨u,hu,rfl⟩; simpa using hu,
    fun hx => ⟨_,hx,sub_add_cancel _ _⟩⟩

theorem Monics.recenter (h : Monics N S) (μ : R → ℤ) (a b c d : R) (ψ : R → ℂ) :
    (∑ x ∈ S, ψ (x-X^N) * (μ (a*x+b) : ℂ) * (μ (c*x+d) : ℂ)) =
      ∑ u ∈ box N, ψ u * pair μ a (a*X^N+b) c (c*X^N+d) u := by
  refine sum_bij (fun x _ => x-X^N) (fun x hx => center_mem.mpr ((h x).mp hx))
    (fun _ _ _ _ he => sub_left_inj.mp he) ?_ ?_
  · intro u hu
    refine ⟨u+X^N, (h _).mpr (center_mem.mp ?_), add_sub_cancel_right _ _⟩
    simpa only [add_sub_cancel_right] using hu
  · intro x _
    rw [pair, mul_assoc, show a*(x-X^N)+(a*X^N+b) = a*x+b by ring,
      show c*(x-X^N)+(c*X^N+d) = c*x+d by ring]

theorem center_det (a b c d t : R) :
    a*(c*t+d)-c*(a*t+b) = a*d-c*b := by ring

def scale (N : ℕ) (δ C : ℝ) : ℝ := C * (3:ℝ)^((N:ℝ)-δ*(N:ℝ))

theorem normalized_iff (N : ℕ) (δ C : ℝ) (z : ℂ) :
    ‖((3:ℂ)^N)⁻¹ * z‖ ≤ C * (3:ℝ)^(-(δ*(N:ℝ))) ↔ ‖z‖ ≤ scale N δ C := by
  rw [norm_mul,norm_inv,norm_pow,Complex.norm_ofNat,inv_mul_le_iff₀ (by positivity),
    scale, sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<3),Real.rpow_natCast,mul_left_comm]

end
end Chowla06

/- Task06Slope.lean -/
namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

variable {N : ℕ} {μ : R → ℤ} {a b c d g x : R} {f : R → ℂ} {B : ℝ}

theorem mul_mem_box (hg : g ≠ 0) :
    g*x ∈ box (N + g.natDegree) ↔ x ∈ box N := by
  by_cases hx : x = 0
  · simp [hx]
  rw [mem_box, mem_box, degree_eq_natDegree (mul_ne_zero hg hx), natDegree_mul hg hx,
    degree_eq_natDegree hx, Nat.cast_lt, Nat.cast_lt]
  omega

theorem Row.unscale (hg : g.Monic) (h : Row N (g*a) b) :
    Row (N+g.natDegree) a b := by
  have ha := (mul_ne_zero_iff.mp h.1).2
  exact ⟨ha,h.2.1,by rw [h.2.2, natDegree_mul hg.ne_zero ha, add_assoc]⟩

theorem Row.neg (h : Row N a b) : Row N (-a) b :=
  ⟨neg_ne_zero.mpr h.1,h.2.1,by rw [natDegree_neg,h.2.2]⟩

theorem Row.value (h : Row N a b) (hx : x ∈ box N) :
    (a*x+b).Monic ∧ (a*x+b).natDegree = N+a.natDegree := by
  have hd : (a*x).degree < b.degree := by
    rw [degree_eq_natDegree h.2.1.ne_zero,h.2.2]
    exact mem_box.mp ((mul_mem_box h.1).mpr hx)
  rw [add_comm]
  exact ⟨h.2.1.add_of_left hd, (natDegree_add_eq_left_of_degree_lt hd).trans h.2.2⟩

/-- Orthogonality restricts v to multiples of g. The quotient map extends
the original twist from this subgroup to the full enlarged box. -/
theorem Bound.pull_mul (hg : g.Monic) (h : Bound (box (N+g.natDegree)) f B) :
    Bound (box N) (fun x => f (g*x)) B := by
  intro ψ hψ
  let _ := residueFinite hg
  let q := (AdjoinRoot.mk g).toAddMonoidHom
  let χ := fun x : R => ψ (x /ₘ g)
  have hc : Twist χ := by
    refine ⟨by simpa only [χ,zero_divByMonic] using hψ.1,?_,fun _ => hψ.2.2 _⟩
    intro u v
    dsimp only [χ]
    rw [add_divByMonic,hψ.2.1]
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.fiber q 0 χ hc)
  refine sum_bij (fun x _ => g*x) (fun x hx => ?_)
    (fun _ _ _ _ he => mul_left_cancel₀ hg.ne_zero he) ?_ (fun x _ => ?_)
  · exact mem_filter.mpr ⟨(mul_mem_box hg.ne_zero).mpr hx,AdjoinRoot.mk_eq_zero.mpr (dvd_mul_right g x)⟩
  · intro y hy
    obtain ⟨hd,he⟩ := mem_filter.mp hy
    obtain ⟨u,rfl⟩ := AdjoinRoot.mk_eq_zero.mp he
    exact ⟨u,(mul_mem_box hg.ne_zero).mp hd,rfl⟩
  · simp only [χ, mul_divByMonic_cancel_left _ hg]

theorem Bound.restore_slope (hg : g.Monic)
    (h : Bound (box (N+g.natDegree)) (pair μ a b c d) B) :
    Bound (box N) (pair μ (g*a) b (g*c) d) B := by
  have he : pair μ (g*a) b (g*c) d = fun x => pair μ a b c d (g*x) := by
    funext x
    rw [pair,pair,mul_comm g a,mul_comm g c,mul_assoc a,mul_assoc c]
  rw [he]
  exact h.pull_mul hg

theorem Bound.reflect (h : Bound (box N) (pair μ (-a) b (-c) d) B) :
    Bound (box N) (pair μ a b c d) B := by
  intro ψ hψ
  have hc : Twist (fun x => ψ (-x)) :=
    ⟨by simpa using hψ.1, fun u v => by simpa only [neg_add] using hψ.2.1 (-u) (-v),
      fun _ => hψ.2.2 _⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) (h _ hc)
  refine sum_bij (fun x _ => -x) (fun x hx => by simpa using hx)
    (fun _ _ _ _ he => neg_injective he) ?_ (fun x _ => ?_)
  · exact fun x hx => ⟨-x, by simpa using hx, neg_neg _⟩
  · simp only [pair, neg_mul_neg, neg_neg]

theorem monic_or_neg (ha : a ≠ 0) : a.Monic ∨ (-a).Monic := by
  have hz := leadingCoeff_ne_zero.mpr ha
  have ht : ∀ z : ZMod 3, z ≠ 0 → z = 1 ∨ -z = 1 := by decide
  rw [Monic, Monic, leadingCoeff_neg]
  exact ht _ hz

end
end Chowla06

/- Task06Reduction.lean -/
namespace Chowla06
open Polynomial Finset
open scoped Classical
noncomputable section

/-- Only a primitive, centered estimate with a monic first slope is required.
The second slope may have either sign. -/
def Core (ε δ C : ℝ) : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ (μ : R → ℤ), Mob μ → ∀ a b c d : R,
    Row N a b → Row N c d → a.Monic →
    IsCoprime a b → IsCoprime c d → IsCoprime a c →
    a*d-c*b ≠ 0 → IsCoprime (c*a) (a*d-c*b) →
    (a.natDegree : ℝ) ≤ ε*N → (c.natDegree : ℝ) ≤ ε*N →
    Bound (box N) (pair μ a b c d) (scale N δ C)

def PrimitiveDecay : Prop := ∃ ε δ C, 0 < ε ∧ 0 < δ ∧ 0 < C ∧ Core ε δ C

variable {N : ℕ} {μ : R → ℤ} {a b c d : R} {ε δ C : ℝ}

theorem Core.both_signs (H : Core ε δ C) (hN : 1 ≤ N) (hμ : Mob μ)
    (ha : Row N a b) (hc : Row N c d)
    (hab : IsCoprime a b) (hcd : IsCoprime c d) (hac : IsCoprime a c)
    (hd : a*d-c*b ≠ 0) (hda : (a.natDegree:ℝ) ≤ ε*N) (hdc : (c.natDegree:ℝ) ≤ ε*N) :
    Bound (box N) (pair μ a b c d) (scale N δ C) := by
  rcases monic_or_neg ha.1 with hm | hm
  · exact H N hN μ hμ a b c d ha hc hm hab hcd hac hd (primitive_det hab hcd hac) hda hdc
  · have ht : -a*d- -c*b ≠ 0 := by rw [show -a*d- -c*b = -(a*d-c*b) by ring]; exact neg_ne_zero.mpr hd
    have hp := hac.neg_left.neg_right
    exact Bound.reflect (H N hN μ hμ (-a) b (-c) d ha.neg hc.neg hm
      hab.neg_left hcd.neg_left hp ht (primitive_det hab.neg_left hcd.neg_left hp)
      (by rwa [natDegree_neg]) (by rwa [natDegree_neg]))

theorem loss_budget {i j s e f : ℕ}
    (ha : i + (s+e) = a.natDegree) (hc : j + (s+f) = c.natDegree) :
    i + j + s + s ≤ a.natDegree + c.natDegree := by omega

theorem absorb {i j s : ℕ} (hδ : 0 < δ) (hC : 0 < C)
    (h : ((i+j+s:ℕ):ℝ) ≤ δ/2*N) :
    (3:ℝ)^(i+j) * scale (N+s) δ C ≤ scale N (δ/2) C := by
  unfold scale
  rw [mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ)<3)]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast at h ⊢
  linarith [mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) s)]

theorem Core.general (H : Core ε δ C) (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C)
    (hN : 1 ≤ N) (hμ : Mob μ) (ha : Row N a b) (hc : Row N c d)
    (hd : a*d-c*b ≠ 0) (hda : (a.natDegree:ℝ) ≤ min ε (δ/4)*N)
    (hdc : (c.natDegree:ℝ) ≤ min ε (δ/4)*N) :
    Bound (box N) (pair μ a b c d) (scale N (δ/2) C) := by
  obtain ⟨i,a₁,b₁,hi,h₁,rfl,rfl,hp,di⟩ := ha.strip
  obtain ⟨j,c₁,d₁,hj,h₂,rfl,rfl,hq,dj⟩ := hc.strip
  obtain ⟨g,A,D,hg,hA,rfl,rfl,hAD⟩ := factor_pair h₁.1 c₁
  have H₁ := h₁.unscale hg
  have H₂ := h₂.unscale hg
  rw [natDegree_mul hg.ne_zero hA] at di
  rw [natDegree_mul hg.ne_zero H₂.1] at dj
  rw [content_det, slope_det] at hd
  have hdet := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).2).2
  have ht (x y : ℕ) (hy : x ≤ y) (h : (y:ℝ) ≤ min ε (δ/4)*N) :
      (x:ℝ) ≤ ε*((N+g.natDegree:ℕ):ℝ) :=
    (Nat.cast_le.mpr hy).trans (h.trans (mul_le_mul (min_le_left _ _) (Nat.cast_le.mpr
      (Nat.le_add_right N _)) (Nat.cast_nonneg _) hε.le))
  have hb := H.both_signs (by omega : 1 ≤ N+g.natDegree) hμ H₁ H₂
    hp.of_mul_left_right hq.of_mul_left_right hAD hdet
    (ht _ _ (by omega) hda) (ht _ _ (by omega) hdc)
  apply ((hb.restore_slope hg).restore_content hμ hi hj).mono
  apply absorb hδ hC
  have hdeg := loss_budget di.symm dj.symm
  refine (Nat.cast_le.mpr (show i.natDegree + j.natDegree + g.natDegree ≤
      (i*(g*A)).natDegree + (j*(g*D)).natDegree by omega)).trans ?_
  rw [Nat.cast_add]
  have ht' := mul_le_mul_of_nonneg_right (min_le_right ε (δ/4)) (Nat.cast_nonneg (α:=ℝ) N)
  linarith

theorem primitive_to_uniform (H : PrimitiveDecay) : UniformDecay := by
  obtain ⟨ε,δ,C,hε,hδ,hC,h⟩ := H
  refine ⟨min ε (δ/4), δ/2, C, lt_min hε (by positivity), by positivity, hC, ?_⟩
  intro N hN S hS μ hμ a b c d ha hc hd hda hdc h₁ h₂ ψ hz had hn
  have hs : Monics N S := hS
  have hx : (X^N : R) ∈ S := (hs _).mpr ⟨monic_X_pow _,natDegree_X_pow _⟩
  have ha' : Row N a (a*X^N+b) := ⟨ha,h₁ _ hx⟩
  have hc' : Row N c (c*X^N+d) := ⟨hc,h₂ _ hx⟩
  rw [hs.recenter, normalized_iff]
  exact h.general hε hδ hC hN hμ ha' hc' (by rwa [center_det]) hda hdc ψ ⟨hz,had,hn⟩

theorem uniform_to_primitive (H : UniformDecay) : PrimitiveDecay := by
  obtain ⟨ε,δ,C,hε,hδ,hC,h⟩ := H
  refine ⟨ε,δ,C,hε,hδ,hC,?_⟩
  intro N hN μ hμ a b c d ha hc _ _ _ _ hd _ hda hdc ψ hψ
  have ht (s t : R) (hr : Row N s t) (x : R) (hx : x ∈ monics N) :
      (s*x+(t-s*X^N)).Monic ∧ (s*x+(t-s*X^N)).natDegree = N+s.natDegree := by
    rw [show s*x+(t-s*X^N) = s*(x-X^N)+t by ring]
    exact hr.value (center_mem.mpr ((monics_spec N x).mp hx))
  have he : a*(d-c*X^N)-c*(b-a*X^N) ≠ 0 := by
    rwa [show a*(d-c*X^N)-c*(b-a*X^N) = a*d-c*b by ring]
  have hh := h N hN _ (monics_spec N) μ hμ _ _ _ _ ha.1 hc.1 he hda hdc
    (ht _ _ ha) (ht _ _ hc) ψ hψ.1 hψ.2.1 hψ.2.2
  rw [(monics_spec N).recenter, normalized_iff, add_sub_cancel, add_sub_cancel] at hh
  exact hh

theorem task06_iff_primitive : Task06 ↔ PrimitiveDecay :=
  task06_iff.trans ⟨uniform_to_primitive,primitive_to_uniform⟩

end
end Chowla06
