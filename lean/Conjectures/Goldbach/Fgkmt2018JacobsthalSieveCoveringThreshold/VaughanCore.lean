import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Input1211Part1
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Real.Pi.Bounds

namespace FgkmtInput1211
noncomputable section
namespace V
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
instance (q : ℕ) : Fintype (ZMod q)ˣ := Fintype.ofFinite _
abbrev D := DirichletCharacter ℂ
abbrev Z := ZMod
abbrev Λ := ArithmeticFunction.vonMangoldt
abbrev μ : ArithmeticFunction ℝ := ArithmeticFunction.moebius
abbrev ζ : ArithmeticFunction ℝ := ArithmeticFunction.zeta
abbrev φ := Nat.totient
abbrev β := Nat.divisorsAntidiagonal
abbrev γ := @Nat.mem_divisorsAntidiagonal
abbrev η := @Nat.right_ne_zero_of_mem_divisorsAntidiagonal
abbrev θ := @ArithmeticFunction.mul_apply
abbrev κ := @mul_le_mul_of_nonneg_left
abbrev ν := @mul_le_mul_of_nonneg_right
abbrev σ := @mul_le_mul
abbrev τ := @mul_nonneg
abbrev ψ := @abs_of_nonneg
abbrev ω := Real.log_natCast_nonneg
abbrev Γ := @Real.log_le_log
abbrev Δ := @div_le_div_of_nonneg_right
abbrev Θ := @Finset.sum_congr
abbrev Ξ := @Finset.sum_le_sum
abbrev Φ := @Finset.sum_le_sum_of_subset_of_nonneg
abbrev Ψ := @Finset.mem_Icc
abbrev Ω := @Finset.mem_filter
abbrev υ := @Finset.mem_range
abbrev ς := @norm_sum_le
abbrev Α := @pow_le_pow_left₀
abbrev Β := Real.fourierChar
abbrev Ε := @ZMod.stdAddChar
abbrev Ζ := @ArithmeticFunction.vonMangoldt_nonneg
abbrev Η := @ArithmeticFunction.vonMangoldt_le_log
abbrev Κ := ArithmeticFunction.moebius_eq_or
abbrev Μ := @ArithmeticFunction.zeta_apply_ne
abbrev Ν := @DirichletCharacter.norm_le_one
abbrev Ο := @norm_nonneg
abbrev Ρ := @sq_nonneg
abbrev Τ := @Real.sqrt_nonneg
abbrev Υ := @Real.sqrt_le_sqrt
abbrev Χ := @Complex.normSq_eq_conj_mul_self
abbrev À := @Nat.le_div_iff_mul_le
abbrev Á := @Nat.pos_of_ne_zero
abbrev Â := @MeasureTheory.integral_indicator
abbrev Ã := @norm_mul
abbrev Ä := @Finset.mul_sum
abbrev Å := @Finset.sum_mul
abbrev Æ := @Finset.sum_nonneg
abbrev Ç := @Finset.sum_eq_zero
abbrev È := @Finset.sum_add_distrib
abbrev É := @Complex.norm_real
abbrev Ê := @Complex.ofReal_sum
abbrev Ë := @Complex.ofReal_mul
abbrev Ì := Complex.I
abbrev Í := Complex.exp
abbrev Î := @Complex.normSq_eq_norm_sq
abbrev Ï := @Complex.norm_conj
abbrev Ð := @Nat.mul_comm
abbrev Ñ := @Nat.mul_pos
abbrev Ò := @Nat.ne_of_gt
abbrev Ó := @Nat.cast_mul
abbrev Ô := @Nat.one_le_iff_ne_zero
abbrev Õ := @Nat.le_of_lt_succ
abbrev Ö := @Nat.le_mul_of_pos_right
abbrev Ø := @Nat.lt_floor_add_one
abbrev Ù := ArithmeticFunction.vonMangoldt_mul_zeta
abbrev Ú := Real.continuous_fourierChar
abbrev Û := @Circle.smul_def
abbrev Ü := @Nat.pow_log_le_self
abbrev Ý := @Real.log_nonneg
abbrev Þ := @Real.log_mul
abbrev ß := @Real.sqrt_eq_rpow
abbrev à := @Real.sq_sqrt
abbrev á := @Real.rpow_mul
abbrev â := @Finset.sum_comm
abbrev ã := @Finset.le_sup'
abbrev ä := @norm_add_le
abbrev å := @pow_nonneg
abbrev æ := @MeasureTheory.ae_of_all
abbrev ç := @Finset.sum_filter
abbrev è := @Real.log_le_sub_one_of_pos
abbrev é := @Real.mul_self_sqrt
abbrev ê := @nsmul_eq_mul
section
open Finset

lemma č
    {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (y : ℕ) :
    ∑ n ∈ Icc 1 y, ∑ pr ∈ β n,
        F pr.1 pr.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [sum_sigma', sum_sigma']
  apply sum_bij
    (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases mem_sigma.1 hx with ⟨hn, hp⟩
    rcases γ.1 hp with ⟨a, hn0⟩
    have g : Ne x.2.1 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have h : Ne x.2.2 0 := η hp
    apply mem_sigma.2
    constructor
    · exact Ψ.2 ⟨Ô.2 g, by
        calc
          x.2.1 ≤ x.2.1 * x.2.2 :=
            Ö x.2.1 (Á h)
          _ = x.1 := a
          _ ≤ y := (Ψ.1 hn).2⟩
    · apply Ψ.2
      constructor
      · exact Ô.2 h
      · apply (À (Á g)).2
        simpa [Ð, a] using (Ψ.1 hn).2
  · intro x hx z hz f
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at f
    rcases f with ⟨rfl, rfl⟩
    have e := (γ.1
      (mem_sigma.1 hx).2).1
    have d := (γ.1
      (mem_sigma.1 hz).2).1
    have i : n = n' := e.symm.trans d
    cases i
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases mem_sigma.1 hz with ⟨hm, hk⟩
    have b : 0 < m := (Ψ.1 hm).1
    have c : 0 < k := (Ψ.1 hk).1
    have a : m * k ≤ y :=
      (by
        have := (À b).1 (Ψ.1 hk).2
        simpa [Ð] using this)
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply mem_sigma.2
      constructor
      · exact Ψ.2 ⟨Ñ b c, a⟩
      · exact γ.2 ⟨rfl,
          (Ñ b c).ne'⟩
    · rfl
  · intro x hx
    rfl

def ë (q : ℕ) : Finset (D q) := by
  classical
  exact univ.filter IsPrimitive
def ô (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    (χ : D q) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)), a n * χ (n : Z q)
def ù {q : ℕ} (a : (Z q)ˣ → ℂ)
    (χ : D q) : ℂ := by
  letI : Fintype (Z q)ˣ := Fintype.ofFinite _
  exact ∑ x, a x * χ (x : Z q)

def ð (a b : ℕ → ℂ)
    (M N Y q : ℕ) (χ : D q) : ℂ :=
  ∑ m ∈ Icc 1 M, ∑ n ∈ Icc 1 N,
    if m * n ≤ Y then a m * b n * χ ((m * n : ℕ) : Z q) else 0
def Ė (a b : ℕ → ℂ)
    (M N X : ℕ) {q : ℕ} (χ : D q) : ℝ :=
  (range (X + 1)).sup' (by simp) fun Y =>
    ‖ð a b M N Y q χ‖
def ą (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 M, ‖a m‖ ^ 2
def ċ (a : ℕ → ℂ) (n : ℤ) : ℂ :=
  a n.toNat
def ñ (a : ℕ → ℂ) (M q : ℕ)
    (χ : D q) : ℂ :=
  ô (ċ a) 0 M q χ
def ú (a : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ n ∈ Ioc (0 : ℤ) (M : ℤ), ‖ċ a n‖ ^ 2
def ě (a b : ℕ → ℂ) (M N q : ℕ)
    (χ : D q) : ℂ :=
  ñ a M q χ * ñ b N q χ

lemma aj {q : ℕ} [NeZero q] (x : Z q) :
    star (Ε x) = Ε (-x) := by
  have a : 0 < ringChar (Z q) := by
    rw [ZMod.ringChar_zmod_n]
    exact Á (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply a (φ := Ε) x)
lemma ab {q : ℕ} [NeZero q] (x y : Z q) :
    (∑ a : Z q,
        star (Ε (x * a)) * Ε (y * a)) =
      if x = y then (q : ℂ) else 0 := by
  have b (a : Z q) : -(x * a) + y * a = a * (y - x) := by
    ring
  simp_rw [aj, ← AddChar.map_add_eq_mul, b]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := Z q) (R' := ℂ) (y - x)
      (ZMod.isPrimitive_stdAddChar q))
def Ĝ {q : ℕ} [NeZero q] (f : Z q → ℂ)
    (a : Z q) : ℂ :=
  ∑ x, f x * Ε (x * a)
lemma bd {q : ℕ} [NeZero q] (f : Z q → ℂ) :
    (∑ a : Z q, star (Ĝ f a) * Ĝ f a) =
      (q : ℂ) * ∑ x, star (f x) * f x := by
  classical
  unfold Ĝ
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, x]
    rw [â]
  have b (a x y : Z q) :
      star (Ε (x * a)) * star (f x) *
          (f y * Ε (y * a)) =
        (star (f x) * f y) *
          (star (Ε (x * a)) * Ε (y * a)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ab]
  simp [mul_ite]
  rw [← Å]
  ring

lemma ay (q : ℕ) (f : D q → ℝ)
    (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ ë q, f χ ≤ ∑ χ, f χ := by
  classical
  exact Finset.sum_le_univ_sum_of_nonneg (s := ë q) hf
lemma a1 {q : ℕ} (χ : D q)
    (x : (Z q)ˣ) :
    star (χ (x : Z q)) = χ ((x : Z q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp
lemma ū {q : ℕ} [NeZero q]
    (x y : (Z q)ˣ) :
    (∑ χ : D q,
        star (χ (x : Z q)) * χ (y : Z q)) =
      if x = y then ((φ q) : ℂ) else 0 := by
  simp_rw [a1]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ)
      x.isUnit (y : Z q))
lemma b7 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q,
        star (ù a χ) * ù a χ) =
      ((φ q) : ℂ) * ∑ x, star (a x) * a x := by
  classical
  unfold ù
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [â]
  conv_lhs =>
    enter [2, y]
    rw [â]
  have b (χ : D q) (x y : (Z q)ˣ) :
      star (χ (x : Z q)) * star (a x) *
          (a y * χ (y : Z q)) =
        (star (a x) * a y) *
          (star (χ (x : Z q)) * χ (y : Z q)) := by
    ring
  simp_rw [b]
  simp_rw [← Ä]
  simp_rw [ū]
  simp [mul_ite]
  rw [← Å]
  ring
lemma a6 {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    (∑ χ : D q, ‖ù a χ‖ ^ 2) =
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Î]
  push_cast
  simpa only [Χ, RCLike.star_def] using
    (b7 a)
lemma Ŭ {q : ℕ} [NeZero q]
    (a : (Z q)ˣ → ℂ) :
    ∑ χ ∈ ë q, ‖ù a χ‖ ^ 2 ≤
      (φ q : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ ≤ ∑ χ : D q,
        ‖ù a χ‖ ^ 2 :=
      ay q _ (fun χ => Ρ ‖ù a χ‖)
    _ = _ := a6 a

lemma ō {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ x : Z q, star (χ x) * χ x) = ((φ q) : ℂ) := by
  calc
    _ = ∑ x : Z q, (star χ * χ) x := by
      simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : Z q, (1 : D q) x := by
      rw [MulChar.star_eq_inv]
      simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      convert ZMod.card_units_eq_totient q
lemma ak {q : ℕ} [NeZero q]
    (χ : D q) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      (q : ℂ) * ((φ q) : ℂ) := by
  calc
    _ = ∑ a : Z q,
        star (Ĝ (fun x => χ x) a) *
          Ĝ (fun x => χ x) a := by
      simp only [Ĝ, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : ℂ) * ∑ x : Z q, star (χ x) * χ x :=
      bd (fun x => χ x)
    _ = _ := by rw [ō]
lemma Ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    (∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a)) =
      ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive Ε c]
  simp_rw [star_mul]
  have b (a : Z q) :
      star (gaussSum χ Ε) * star (χ⁻¹ a) *
          (χ⁻¹ a * gaussSum χ Ε) =
        (star (χ⁻¹ a) * χ⁻¹ a) *
          (star (gaussSum χ Ε) * gaussSum χ Ε) := by
    ring
  simp_rw [b]
  rw [← Å]
  rw [ō (χ := χ⁻¹)]
lemma Ō {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ) :
    star (gaussSum χ Ε) * gaussSum χ Ε =
      (q : ℂ) := by
  have b : ((φ q) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (NeZero.pos q)).ne'
  apply mul_left_cancel₀ b
  calc
    ((φ q) : ℂ) *
        (star (gaussSum χ Ε) * gaussSum χ Ε) =
      ∑ a : Z q,
        star (gaussSum χ ((Ε).mulShift a)) *
          gaussSum χ ((Ε).mulShift a) :=
      (Ŗ c).symm
    _ = (q : ℂ) * ((φ q) : ℂ) := ak χ
    _ = ((φ q) : ℂ) * (q : ℂ) := by ring
lemma ż {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    Complex.normSq (gaussSum χ Ε) = (q : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  rw [Χ]
  simpa only [RCLike.star_def] using Ō a
lemma ļ {q : ℕ} [NeZero q]
    {χ : D q} (a : IsPrimitive χ) :
    ‖gaussSum χ Ε‖ ^ 2 = (q : ℝ) := by
  rw [← Î]
  exact ż a

lemma be {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (k : ι → ι → ℝ) (hk : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ k i j)
    (d : ∀ i ∈ s, ∀ j ∈ s, k i j = k j i)
    {B : ℝ} (c : ∀ i ∈ s, ∑ j ∈ s, k i j ≤ B) (b : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j ≤
      B * ∑ i ∈ s, b i ^ 2 := by
  have a (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      2 * (b i * b j * k i j) ≤ b i ^ 2 * k i j + b j ^ 2 * k i j := by
    have g : 2 * (b i * b j) ≤ b i ^ 2 + b j ^ 2 := by
      nlinarith [Ρ (b i - b j)]
    nlinarith [ν g (hk i hi j hj)]
  have e (j : ι) (hj : j ∈ s) : ∑ i ∈ s, k i j ≤ B := by
    calc
      ∑ i ∈ s, k i j = ∑ i ∈ s, k j i := by
        apply Θ rfl
        intro i hi
        exact d i hi j hj
      _ ≤ B := c j hj
  have f :
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) ≤
        2 * (B * ∑ i ∈ s, b i ^ 2) := by
    calc
      2 * (∑ i ∈ s, ∑ j ∈ s, b i * b j * k i j) =
          ∑ i ∈ s, ∑ j ∈ s, 2 * (b i * b j * k i j) := by
        simp_rw [Ä]
      _ ≤ ∑ i ∈ s, ∑ j ∈ s,
          (b i ^ 2 * k i j + b j ^ 2 * k i j) := by
        exact Ξ fun i hi => Ξ fun j hj =>
          a i hi j hj
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ i ∈ s, ∑ j ∈ s, b j ^ 2 * k i j) := by
        simp_rw [È, Ä]
      _ = (∑ i ∈ s, b i ^ 2 * ∑ j ∈ s, k i j) +
          (∑ j ∈ s, b j ^ 2 * ∑ i ∈ s, k i j) := by
        congr 1
        rw [â]
        simp_rw [Ä]
      _ ≤ (∑ i ∈ s, b i ^ 2 * B) + (∑ j ∈ s, b j ^ 2 * B) := by
        apply add_le_add
        · exact Ξ fun i hi =>
            κ (c i hi) (Ρ (b i))
        · exact Ξ fun j hj =>
            κ (e j hj) (Ρ (b j))
      _ = 2 * (B * ∑ i ∈ s, b i ^ 2) := by
        simp_rw [← Å]
        ring
  linarith

lemma ŵ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ) :
    (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℝ) : ℂ) =
      ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
        ∑ r ∈ sr, conj (A r i) * A r j := by
  have a (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [a]
  simp_rw [map_sum, map_mul, Å, Ä]
  rw [â]
  apply Θ rfl
  intro i hi
  rw [â]
  apply Θ rfl
  intro j hj
  apply Θ rfl
  intro r hr
  ring
lemma Ŷ {ρ ι : Type*}
    [DecidableEq ρ] [DecidableEq ι] (sr : Finset ρ) (si : Finset ι)
    (A : ρ → ι → ℂ) (b : ι → ℂ)
    (k : ι → ι → ℝ)
    (hk : ∀ i ∈ si, ∀ j ∈ si, 0 ≤ k i j)
    (c : ∀ i ∈ si, ∀ j ∈ si, k i j = k j i)
    {B : ℝ} (e : ∀ i ∈ si, ∑ j ∈ si, k i j ≤ B)
    (d : ∀ i ∈ si, ∀ j ∈ si,
      ‖∑ r ∈ sr, conj (A r i) * A r j‖ ≤ k i j) :
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 ≤
      B * ∑ i ∈ si, ‖b i‖ ^ 2 := by
  let G : ℂ := ∑ i ∈ si, ∑ j ∈ si, conj (b i) * b j *
    ∑ r ∈ sr, conj (A r i) * A r j
  have a := ŵ sr si A b
  change ((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ) = G at a
  have f : ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := by
    calc
      ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 =
          (((∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 : ℝ) : ℂ)).re :=
        (Complex.ofReal_re _).symm
      _ = G.re := congrArg Complex.re a
  calc
    ∑ r ∈ sr, ‖∑ i ∈ si, A r i * b i‖ ^ 2 = G.re := f
    _ ≤ ‖G‖ := Complex.re_le_norm G
    _ ≤ ∑ i ∈ si, ‖∑ j ∈ si, conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact ς _ _
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖conj (b i) * b j *
          ∑ r ∈ sr, conj (A r i) * A r j‖ := by
      exact Ξ fun i hi => ς _ _
    _ = ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ *
          ‖∑ r ∈ sr, conj (A r i) * A r j‖ := by
      apply Θ rfl
      intro i hi
      apply Θ rfl
      intro j hj
      simp only [Ã, Ï]
    _ ≤ ∑ i ∈ si, ∑ j ∈ si, ‖b i‖ * ‖b j‖ * k i j := by
      exact Ξ fun i hi => Ξ fun j hj =>
        κ (d i hi j hj)
          (τ (Ο _) (Ο _))
    _ ≤ B * ∑ i ∈ si, ‖b i‖ ^ 2 :=
      be si k hk c e (fun i => ‖b i‖)
lemma Ű {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e)
    (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    ∑ a, g (e a) ≤ ∑ b, g b := by
  have c : univ.image e ⊆ (univ : Finset β) := by
    exact fun b hb => Finset.mem_univ b
  calc
    ∑ a, g (e a) = ∑ b ∈ univ.image e, g b :=
      (sum_image he.injOn).symm
    _ ≤ ∑ b, g b :=
      Φ c (by
        intro b hb d
        exact hg b)

lemma a7 {D : ℕ} (hD : 0 < D) {z : ℚ}
    (e : z.den ≤ D) (hz : Ne z 0) :
    (1 : ℝ) / (D : ℝ) ≤ |(z : ℝ)| := by
  have b : 1 ≤ z.num.natAbs :=
    Ô.2 (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hz))
  have f : (1 : ℝ) ≤ |(z.num : ℝ)| := by
    calc
      (1 : ℝ) ≤ (z.num.natAbs : ℝ) := by exact_mod_cast b
      _ = |(z.num : ℝ)| := by simp
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have a : 0 < (z.den : ℝ) := by exact_mod_cast z.den_pos
  have c : (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := by
    gcongr
  calc
    (1 : ℝ) / (D : ℝ) ≤ 1 / (z.den : ℝ) := c
    _ ≤ |(z.num : ℝ)| / (z.den : ℝ) := by gcongr
    _ = |(z : ℝ)| := by
      rw [Rat.cast_def, abs_div, abs_of_pos a]
lemma az {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (hx : x.den ≤ Q) (hy : y.den ≤ Q) (c : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(x : ℝ) - (y : ℝ)| := by
  let z : ℚ := x - y
  have d : Ne z 0 := sub_ne_zero.2 c
  have b : z.den ≤ x.den * y.den :=
    Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
  have a : z.den ≤ Q ^ 2 := by
    calc
      z.den ≤ x.den * y.den := b
      _ ≤ Q * Q := Nat.mul_le_mul hx hy
      _ = Q ^ 2 := by ring
  simpa [z, Nat.cast_pow] using
    a7 (D := Q ^ 2) (Nat.pow_pos hQ) a d
def ĩ (x y : ℚ) : ℝ :=
  min |(x : ℝ) - (y : ℝ)| (1 - |(x : ℝ) - (y : ℝ)|)
lemma b0 {Q : ℕ} (hQ : 0 < Q) {x y : ℚ}
    (o : 0 ≤ x) (k : x < 1) (n : 0 ≤ y) (m : y < 1)
    (e : x.den ≤ Q) (c : y.den ≤ Q) (j : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ x y := by
  have f := az hQ e c j
  have a : |x - y| < (1 : ℚ) := by
    rw [abs_lt]
    constructor <;> linarith
  let w : ℚ := 1 - |x - y|
  have d : 0 < w := sub_pos.2 a
  have i : w.den ≤ Q ^ 2 := by
    have g : (x - y).den ≤ Q ^ 2 := by
      apply Nat.le_trans
      · exact Nat.le_of_dvd (Ñ x.den_pos y.den_pos) (Rat.sub_den_dvd x y)
      · simpa [pow_two] using Nat.mul_le_mul e c
    simpa [w] using g
  have b : (1 : ℝ) / (Q : ℝ) ^ 2 ≤ |(w : ℝ)| := by
    simpa only [Nat.cast_pow] using
      a7 (D := Q ^ 2) (Nat.pow_pos hQ) i d.ne'
  have h : |(w : ℝ)| = 1 - |(x : ℝ) - (y : ℝ)| := by
    rw [abs_of_pos]
    · simp [w]
    · exact_mod_cast d
  rw [ĩ, le_min_iff]
  exact And.intro f (h ▸ b)

def ø {q : ℕ} (a : (Z q)ˣ) : ℚ :=
  (a.1.val : ℚ) / (q : ℚ)
lemma ł {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    Nat.Coprime a.1.val q := by
  rw [← ZMod.isUnit_iff_coprime]
  simpa only [ZMod.natCast_zmod_val] using a.isUnit
lemma bf {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).den = q := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  have d : ((ø a).den : ℤ) = (q : ℤ) := by
    simpa [ø] using Rat.den_div_eq_of_coprime b c
  exact Int.ofNat_inj.1 d
lemma a8 {q : ℕ} [NeZero q] (a : (Z q)ˣ) :
    (ø a).num = (a.1.val : ℤ) := by
  have b : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have c : Nat.Coprime (a.1.val : ℤ).natAbs (q : ℤ).natAbs := by
    change Nat.Coprime a.1.val q
    exact ł a
  simpa [ø] using Rat.num_div_eq_of_coprime b c
abbrev Ā (Q : ℕ) :=
  Sigma fun q : {q : ℕ // q ∈ Icc 1 Q} => (Z q.1)ˣ
def í {Q : ℕ} (i : Ā Q) : ℚ :=
  ø i.2
lemma Ő {Q : ℕ} (i : Ā Q) :
    (í i).den = i.1.1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  exact bf i.2
lemma ĝ {Q : ℕ} (i : Ā Q) :
    0 ≤ í i := by
  unfold í ø
  positivity
lemma Ğ {Q : ℕ} (i : Ā Q) :
    í i < 1 := by
  let _ : NeZero i.1.1 := ⟨Ò (Ψ.1 i.1.2).1⟩
  unfold í ø
  rw [div_lt_one]
  · exact_mod_cast ZMod.val_lt i.2.val
  · exact_mod_cast NeZero.pos i.1.1
lemma ī (Q : ℕ) :
    Function.Injective (í (Q := Q)) := by
  intro x y g
  have e : 0 < x.1.1 := (Ψ.1 x.1.2).1
  have f : 0 < y.1.1 := (Ψ.1 y.1.2).1
  let _ : NeZero x.1.1 := ⟨e.ne'⟩
  let _ : NeZero y.1.1 := ⟨f.ne'⟩
  have i : x.1.1 = y.1.1 := by
    calc
      x.1.1 = (í x).den := (Ő x).symm
      _ = (í y).den := congrArg Rat.den g
      _ = y.1.1 := Ő y
  cases x with
  | mk q a =>
      cases y with
      | mk r b =>
          simp only at i
          have k : q = r := Subtype.ext i
          subst r
          have h : (a.1.val : ℤ) = (b.1.val : ℤ) := by
            calc
              (a.1.val : ℤ) = (ø a).num := (a8 a).symm
              _ = (ø b).num := congrArg Rat.num g
              _ = (b.1.val : ℤ) := a8 b
          have d : a.1.val = b.1.val := Int.ofNat_inj.1 h
          have c : a.val = b.val := ZMod.val_injective q.1 d
          have j : a = b := Units.ext c
          subst b
          rfl
lemma ű {Q : ℕ} (hQ : 0 < Q)
    {x y : Ā Q} (b : Ne x y) :
    (1 : ℝ) / (Q : ℝ) ^ 2 ≤ ĩ (í x) (í y) := by
  apply b0 hQ
  · exact ĝ x
  · exact Ğ x
  · exact ĝ y
  · exact Ğ y
  · rw [Ő]
    exact (Ψ.1 x.1.2).2
  · rw [Ő]
    exact (Ψ.1 y.1.2).2
  · intro a
    exact b (ī Q a)

def ì (x : ℝ) : ℂ :=
  circleMap 0 1 (2 * π * x)
@[simp]
lemma ŷ (x : ℝ) : ‖ì x‖ = 1 := by
  simp [ì]
@[simp]
lemma bp : ì 0 = 1 := by
  simp [ì, circleMap_zero]
lemma ē (x y : ℝ) :
    ì (x + y) = ì x * ì y := by
  simpa [ì, mul_add] using
    (circleMap_zero_mul 1 1 (2 * π * x) (2 * π * y)).symm
lemma š (n : ℕ) (x : ℝ) :
    ì ((n : ℝ) * x) = ì x ^ n := by
  rw [ì, ì, circleMap_zero, circleMap_zero]
  norm_num
  rw [← Complex.exp_nat_mul]
  congr 1
  ring
@[simp]
lemma bq : ì 1 = 1 := by
  simp [ì, circleMap_zero, Complex.exp_two_pi_mul_I]
@[simp]
lemma b8 (n : ℕ) : ì (n : ℝ) = 1 := by
  calc
    ì (n : ℝ) = ì ((n : ℝ) * 1) := by simp
    _ = ì 1 ^ n := š n 1
    _ = 1 := by simp
@[simp]
lemma į (x : ℝ) :
    conj (ì x) = ì (-x) := by
  rw [ì, ì, conj_circleMap_zero]
  congr 2
  ring
def ò (N : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ range N, ì ((j : ℝ) * x)
lemma bo (N : ℕ) (x : ℝ) :
    conj (ò N x) = ò N (-x) := by
  simp [ò, į]
lemma bg (N : ℕ) (x : ℝ) :
    ò N (1 - x) = conj (ò N x) := by
  rw [ò, ò]
  simp_rw [map_sum]
  apply Θ rfl
  intro j hj
  calc
    ì ((j : ℝ) * (1 - x)) =
        ì ((j : ℝ) + (-((j : ℝ) * x))) := by
      congr 1
      ring
    _ = ì (j : ℝ) * ì (-((j : ℝ) * x)) :=
      ē _ _
    _ = 1 * conj (ì ((j : ℝ) * x)) := by
      rw [b8, į]
    _ = conj (ì ((j : ℝ) * x)) := one_mul _
@[simp]
lemma Ž (N : ℕ) (x : ℝ) :
    ‖ò N (-x)‖ = ‖ò N x‖ := by
  rw [← bo]
  exact Ï _
@[simp]
lemma al (N : ℕ) (x : ℝ) :
    ‖ò N (1 - x)‖ = ‖ò N x‖ := by
  rw [bg]
  exact Ï _
@[simp]
lemma ž (N : ℕ) (x : ℝ) :
    ‖ò N |x|‖ = ‖ò N x‖ := by
  by_cases a : 0 ≤ x
  · rw [ψ a]
  · rw [abs_of_neg (lt_of_not_ge a), Ž]
def þ (x : ℝ) : ℝ := min |x| (1 - |x|)
lemma b9 {x : ℝ} (b : Ne x 0) (a : |x| < 1) :
    0 < þ x := by
  rw [þ, lt_min_iff]
  exact And.intro (abs_pos.2 b) (sub_pos.2 a)
def ā (N : ℕ) (x : ℝ) : ℝ :=
  (2 / (N : ℝ)) * ‖ò N x‖ ^ 2
@[simp]
lemma af (N : ℕ) (x : ℝ) :
    ā N (-x) = ā N x := by
  unfold ā
  rw [Ž]
lemma b1 (N : ℕ) (x : ℝ) :
    0 ≤ ā N x := by
  unfold ā
  positivity
@[simp]
lemma br (x : ℝ) : ā 0 x = 0 := by
  simp [ā]
lemma bh (N : ℕ) (x : ℝ) :
    ‖ò N x‖ ≤ N := by
  calc
    ‖ò N x‖ ≤ ∑ j ∈ range N, ‖ì ((j : ℝ) * x)‖ :=
      ς _ _
    _ = N := by simp
lemma am (N : ℕ) (x : ℝ) :
    ā N x ≤ 2 * N := by
  by_cases a : N = 0
  · simp [a]
  have c : (0 : ℝ) < N := by exact_mod_cast Á a
  have b : ‖ò N x‖ ^ 2 ≤ (N : ℝ) ^ 2 := by
    exact Α (Ο _) (bh N x) 2
  calc
    ā N x ≤ (2 / (N : ℝ)) * (N : ℝ) ^ 2 := by
      exact κ b (by positivity)
    _ = 2 * N := by field_simp
lemma bi (N : ℕ) (x : ℝ) :
    ò N x = ∑ j ∈ range N, ì x ^ j := by
  apply Θ rfl
  intro j hj
  exact š j x
lemma au (N : ℕ) (x : ℝ) :
    ò N x * (ì x - 1) = ì x ^ N - 1 := by
  rw [bi]
  exact geom_sum_mul (ì x) N
lemma ś {x : ℝ}
    (f : 0 ≤ x) (hx : x ≤ 1 / 2) :
    4 * x ≤ ‖ì x - 1‖ := by
  have a : 0 ≤ π * x := τ pi_pos.le f
  have b : |π * x| ≤ π / 2 := by
    rw [ψ a]
    nlinarith [pi_pos]
  have c := Real.mul_abs_le_abs_sin b
  rw [ψ a] at c
  rw [ì, circleMap_zero]
  norm_num
  have d : (2 : ℂ) * π * x * Ì =
      Ì * ((2 * π * x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [d, Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show (2 * π * x) / 2 = π * x by ring]
  rw [norm_eq_abs, abs_mul, ψ (by norm_num : (0 : ℝ) ≤ 2)]
  have e : 2 / π * (π * x) = 2 * x := by
    field_simp [pi_ne_zero]
  nlinarith [pi_pos]
lemma Ŧ {N : ℕ} {x : ℝ}
    (d : 0 < x) (hx : x ≤ 1 / 2) :
    ‖ò N x‖ ≤ 1 / (2 * x) := by
  have e := ś d.le hx
  have a := congrArg norm (au N x)
  rw [Ã] at a
  have b : ‖ì x ^ N - 1‖ ≤ 2 := by
    calc
      ‖ì x ^ N - 1‖ ≤
          ‖ì x ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [ŷ]
  have c : ‖ò N x‖ * ‖ì x - 1‖ ≤ 2 := by
    rw [a]
    exact b
  have g : ‖ò N x‖ * (4 * x) ≤ 2 := by
    calc
      ‖ò N x‖ * (4 * x) ≤
          ‖ò N x‖ * ‖ì x - 1‖ :=
        κ e (Ο _)
      _ ≤ 2 := c
  have f : ‖ò N x‖ * (2 * x) ≤ 1 := by
    nlinarith [Ο (ò N x)]
  exact (le_div_iff₀ (mul_pos (by norm_num) d)).2 f
lemma Ĵ {N : ℕ} {x : ℝ}
    (f : Ne x 0) (e : |x| < 1) :
    ‖ò N x‖ ≤ 1 / (2 * þ x) := by
  have d : 0 < |x| := abs_pos.2 f
  by_cases a : |x| ≤ 1 / 2
  · have b : min |x| (1 - |x|) = |x| := min_eq_left (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ ≤ 1 / (2 * |x|) := Ŧ d a
      _ = 1 / (2 * þ x) := by rw [þ, b]
  · have a' : 1 - |x| ≤ 1 / 2 := by linarith
    have c : 0 < 1 - |x| := sub_pos.2 e
    have b : min |x| (1 - |x|) = 1 - |x| := min_eq_right (by linarith)
    calc
      ‖ò N x‖ = ‖ò N |x|‖ := (ž N x).symm
      _ = ‖ò N (1 - |x|)‖ := (al N |x|).symm
      _ ≤ 1 / (2 * (1 - |x|)) := Ŧ c a'
      _ = 1 / (2 * þ x) := by rw [þ, b]
lemma Ŝ {N : ℕ} (hN : 0 < N)
    {x : ℝ} (d : Ne x 0) (c : |x| < 1) :
    ā N x ≤ 1 / (2 * (N : ℝ) * þ x ^ 2) := by
  have a := b9 d c
  have b := Ĵ (N := N) d c
  have e : ‖ò N x‖ ^ 2 ≤ (1 / (2 * þ x)) ^ 2 :=
    Α (Ο _) b 2
  unfold ā
  calc
    2 / (N : ℝ) * ‖ò N x‖ ^ 2 ≤
        2 / (N : ℝ) * (1 / (2 * þ x)) ^ 2 := by
      exact κ e (by positivity)
    _ = 1 / (2 * (N : ℝ) * þ x ^ 2) := by
      field_simp [Ò hN, ne_of_gt a]
lemma Ţ (x y : ℚ) :
    þ ((x : ℝ) - (y : ℝ)) = ĩ x y := rfl
lemma ag {N : ℕ} (hN : 0 < N)
    {x y : ℚ} (e : 0 ≤ x) (b : x < 1)
    (d : 0 ≤ y) (c : y < 1) (h : Ne x y) :
    ā N ((x : ℝ) - (y : ℝ)) ≤
      1 / (2 * (N : ℝ) * ĩ x y ^ 2) := by
  have e' : (0 : ℝ) ≤ x := by exact_mod_cast e
  have b' : (x : ℝ) < 1 := by exact_mod_cast b
  have d' : (0 : ℝ) ≤ y := by exact_mod_cast d
  have c' : (y : ℝ) < 1 := by exact_mod_cast c
  have a : Ne (x : ℝ) (y : ℝ) := by exact_mod_cast h
  have g : Ne ((x : ℝ) - (y : ℝ)) 0 := sub_ne_zero.2 a
  have f : |(x : ℝ) - (y : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  simpa [Ţ] using
    Ŝ hN g f

def õ (Q : ℕ) : Finset (Ā Q) :=
  (Icc 1 Q).attach.sigma fun q => by
    let : Fintype (Z q.1)ˣ := Fintype.ofFinite _
    exact univ
@[simp]
lemma bj {Q : ℕ} (x : Ā Q) : x ∈ õ Q := by
  rcases x with ⟨q, a⟩; simp [õ]

lemma bk {α : Type*} [DecidableEq α] {N : ℕ} (hN : 0 < N)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset α) (d f : α → ℝ)
    (hd : ∀ y ∈ S, 0 ≤ d y)
    (t : ∀ y ∈ S, ∀ z ∈ S, y ≠ z → δ ≤ |d y - d z|)
    (w : ∀ y ∈ S, f y ≤ 2 * N)
    (x : ∀ y ∈ S, 0 < d y → f y ≤ 1 / (2 * N * (d y) ^ 2)) :
    ∑ y ∈ S, f y ≤ 2 * N + 3 / δ := by
  let a (y : α) : ℕ := ⌊d y / δ⌋₊
  have p : Set.InjOn a S := by
    intro y hy z hz e
    by_contra hne
    have ø := Nat.floor_le (div_nonneg (hd y hy) hδ.le)
    have ö := Ø (d y / δ)
    have ù := Nat.floor_le (div_nonneg (hd z hz) hδ.le)
    have ú := Ø (d z / δ)
    have î : |d y / δ - d z / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith [show (a y : ℝ) = (a z : ℝ) by exact_mod_cast e]
    have q : δ / δ ≤ |d y - d z| / δ := Δ (t y hy z hz hne) hδ.le
    rw [div_self hδ.ne', ← abs_of_pos hδ, ← abs_div, sub_div] at q
    linarith
  let m : ℕ := ⌊1 / ((N : ℝ) * δ)⌋₊ + 1
  let M : ℕ := (S.image a).sup id + 1
  let g (k : ℕ) : ℝ := if k < m then 2 * N else 1 / (2 * N * ((k : ℝ) * δ) ^ 2)
  have í : (0 : ℝ) < N := by exact_mod_cast hN
  have ë : ∀ y ∈ S, f y ≤ g (a y) := by
    intro y hy
    dsimp [g]
    split_ifs with o
    · exact w y hy
    · have n : 1 ≤ a y := by omega
      have v : (a y : ℝ) * δ ≤ d y := (le_div_iff₀ hδ).1 (Nat.floor_le (div_nonneg (hd y hy) hδ.le))
      have c : 0 < (a y : ℝ) * δ := by positivity
      exact (x y hy (c.trans_le v)).trans (by gcongr)
  have ì : ∑ y ∈ S, f y ≤ ∑ k ∈ range (max m M), g k := by
    calc ∑ y ∈ S, f y ≤ ∑ y ∈ S, g (a y) := Ξ ë
      _ = ∑ k ∈ S.image a, g k := (sum_image fun y hy z hz h => p hy hz h).symm
      _ ≤ ∑ k ∈ range (max m M), g k := by
        refine Φ (fun k hk => υ.2 ?_) (fun k _ _ => by dsimp [g]; split_ifs <;> positivity)
        have ð : k ≤ (S.image a).sup id := le_sup (f := id) hk
        omega
  have u : ∑ k ∈ range (max m M), g k = (∑ k ∈ range m, g k) + ∑ k ∈ Ico m (max m M), g k := by
    rw [← sum_range_add_sum_Ico _ (le_max_left m M)]
  have ò : ∑ k ∈ range m, g k ≤ 2 * N + 2 / δ := by
    have e : ∑ k ∈ range m, g k = (m : ℝ) * (2 * N) := by
      calc _ = ∑ _k ∈ range m, (2 * (N : ℝ)) := Θ rfl fun k hk => by simp [g, υ.1 hk]
        _ = _ := by simp
    rw [e]
    have s : ((m - 1 : ℕ) : ℝ) ≤ 1 / ((N : ℝ) * δ) := Nat.floor_le (by positivity)
    have ï' : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by dsimp [m]; push_cast; ring
    rw [ï', add_mul, one_mul]
    have : ((m - 1 : ℕ) : ℝ) * (2 * N) ≤ 2 / δ := by
      calc _ ≤ (1 / ((N : ℝ) * δ)) * (2 * N) := ν s (by positivity)
        _ = 2 / δ := by field_simp
    linarith
  have j : ∀ b, m ≤ b → ∑ k ∈ Ico m b, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 / (m : ℝ) - 1 / (b : ℝ) := by
    intro b hb; induction b, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih => rw [sum_Ico_succ_top hb, ih]; push_cast; ring
  have ô : ∑ k ∈ Ico m (max m M), g k ≤ 1 / δ := by
    calc ∑ k ∈ Ico m (max m M), g k
        ≤ ∑ k ∈ Ico m (max m M), (1 / ((N : ℝ) * δ ^ 2)) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
          refine Ξ fun k hk => ?_
          have ó : m ≤ k := (mem_Ico.1 hk).1
          have n : 1 ≤ k := by omega
          have ñ : (1 : ℝ) ≤ k := by exact_mod_cast n
          have õ : (0 : ℝ) < k := by linarith
          dsimp [g]; rw [ite_eq_right (by omega)]
          have r : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) := by
            rw [show 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) by field_simp; ring]
            exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
          calc 1 / (2 * (N : ℝ) * ((k : ℝ) * δ) ^ 2) = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (2 * (k : ℝ) ^ 2)) := by field_simp
            _ ≤ _ := κ r (by positivity)
      _ = (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ) - 1 / ((max m M : ℕ) : ℝ)) := by
          rw [← Ä, j _ (le_max_left m M)]
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * (1 / (m : ℝ)) :=
          κ (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ (1 / ((N : ℝ) * δ ^ 2)) * ((N : ℝ) * δ) := by
          refine κ ?_ (by positivity)
          have o : 1 / ((N : ℝ) * δ) < (m : ℝ) := by
            have := Ø (1 / ((N : ℝ) * δ)); dsimp [m]; push_cast; linarith
          have i : (0 : ℝ) < m := by positivity
          rw [div_le_iff₀ i]; have := (div_lt_iff₀ (show (0 : ℝ) < (N : ℝ) * δ by positivity)).1 o; linarith
      _ = 1 / δ := by field_simp
  linarith [show 2 / δ + 1 / δ = 3 / δ by ring]

lemma bl {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N) (x : Ā Q) :
    ∑ y ∈ õ Q, ā N ((í x : ℝ) - (í y : ℝ)) ≤
      18 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
  let f (y : Ā Q) : ℝ := ā N ((í x : ℝ) - (í y : ℝ))
  let δ : ℝ := 1 / (Q : ℝ) ^ 2
  have j : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hδ : 0 < δ := by positivity
  have a : ∀ (S : Finset (Ā Q)) (s c : ℝ), (s = 1 ∨ s = -1) →
      (∀ y ∈ S, y ≠ x ∧ þ ((í x : ℝ) - (í y : ℝ)) = s * (í y : ℝ) + c) →
      ∑ y ∈ S, f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 := by
    intro S s c hs hS
    have g := bk hN hδ S (fun y => s * (í y : ℝ) + c) f
      (fun y hy => by rw [← (hS y hy).2]; exact le_min (abs_nonneg _) (by
        have o : (0 : ℝ) ≤ í x := by exact_mod_cast ĝ x
        have n : (í x : ℝ) < 1 := by exact_mod_cast Ğ x
        have r : (0 : ℝ) ≤ í y := by exact_mod_cast ĝ y
        have q : (í y : ℝ) < 1 := by exact_mod_cast Ğ y
        rw [sub_nonneg, abs_le]; constructor <;> linarith))
      (fun y hy z hz e => by
        have i : |s * (í y : ℝ) + c - (s * (í z : ℝ) + c)| = |(í y : ℝ) - (í z : ℝ)| := by
          rcases hs with rfl | rfl
          · simp
          · rw [show (-1 : ℝ) * (í y : ℝ) + c - ((-1 : ℝ) * (í z : ℝ) + c) =
              -((í y : ℝ) - (í z : ℝ)) by ring, abs_neg]
        rw [i]
        exact (ű hQ e).trans (min_le_left _ _))
      (fun y _ => am N _)
      (fun y hy _ => by
        rw [← (hS y hy).2, Ţ]
        exact ag hN (ĝ x) (Ğ x)
          (ĝ y) (Ğ y) (fun h => (hS y hy).1 (ī Q h).symm))
    simpa [δ] using g
  let E := (õ Q).erase x
  have m := (sum_filter_add_sum_filter_not E (fun y => (í x : ℝ) < (í y : ℝ)) f).symm
  have t := (sum_filter_add_sum_filter_not (E.filter fun y => (í x : ℝ) < (í y : ℝ))
    (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2) f).symm
  have p := (sum_filter_add_sum_filter_not (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ))
    (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2) f).symm
  have i : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (-(í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_left (by linarith)]; ring
  have w : ∑ y ∈ (E.filter fun y => (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í y : ℝ) - (í x : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (1 + (í x : ℝ)) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_neg (by linarith), min_eq_right (by linarith)]; ring
  have v : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ (-1) (í x : ℝ) (Or.inr rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_left (by linarith)]; ring
  have u : ∑ y ∈ (E.filter fun y => ¬ (í x : ℝ) < (í y : ℝ)).filter
      (fun y => ¬ (í x : ℝ) - (í y : ℝ) ≤ 1 / 2), f y ≤ 2 * N + 3 * (Q : ℝ) ^ 2 :=
    a _ 1 (1 - (í x : ℝ)) (Or.inl rfl) fun y hy => by
      simp only [E, Ω, mem_erase] at hy
      have d : (í x : ℝ) ≠ (í y : ℝ) := fun h => hy.1.1.1 (ī Q (by exact_mod_cast h)).symm
      refine ⟨hy.1.1.1, ?_⟩
      unfold þ; rw [abs_of_pos (by linarith [lt_of_le_of_ne (not_lt.1 hy.1.2) d.symm]), min_eq_right (by linarith)]; ring
  have k : f x ≤ 2 * N := by simpa [f] using am N 0
  have b := sum_erase_add (õ Q) f (bj x)
  change (∑ y ∈ E, f y) + f x = ∑ y ∈ õ Q, f y at b
  linarith [show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ (Q : ℝ) ^ 2 by positivity]

def Ą {ι : Type*} (L : ℕ) (x : ι → ℝ)
    (r : Fin L × Fin L) (i : ι) : ℂ :=
  ì ((r.1 : ℕ) * x i) * ì (-((r.2 : ℕ) * x i))
lemma ba {ι : Type*} (L : ℕ) (x : ι → ℝ) (i j : ι) :
    ∑ r : Fin L × Fin L,
        conj (Ą L x r i) * Ą L x r j =
      ò L (x j - x i) * conj (ò L (x j - x i)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [Ą, map_mul, į]
  simp only [neg_neg]
  have b (u v : Fin L) :
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := by
    calc
      (ì (-((u : ℕ) * x i)) * ì ((v : ℕ) * x i)) *
          (ì ((u : ℕ) * x j) * ì (-((v : ℕ) * x j))) =
        ì (-((u : ℕ) * x i) + (v : ℕ) * x i) *
          ì ((u : ℕ) * x j + (-((v : ℕ) * x j))) := by
            rw [ē, ē]
      _ = ì
          ((-((u : ℕ) * x i) + (v : ℕ) * x i) +
            ((u : ℕ) * x j + (-((v : ℕ) * x j)))) :=
        (ē _ _).symm
      _ = ì
          ((u : ℕ) * (x j - x i) + (-((v : ℕ) * (x j - x i)))) := by
        congr 1
        ring
      _ = ì ((u : ℕ) * (x j - x i)) *
          ì (-((v : ℕ) * (x j - x i))) := ē _ _
  simp_rw [b]
  simp_rw [← Ä]
  rw [← Å]
  have a : (∑ u : Fin L, ì ((u : ℕ) * (x j - x i))) =
      ò L (x j - x i) := by
    rw [ò]
    exact (sum_range (fun u => ì ((u : ℝ) * (x j - x i)))).symm
  have c : (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
      conj (ò L (x j - x i)) := by
    calc
      (∑ v : Fin L, ì (-((v : ℕ) * (x j - x i)))) =
          ∑ v : Fin L, conj (ì ((v : ℕ) * (x j - x i))) := by
        apply Θ rfl
        intro v hv
        rw [į]
      _ = conj (∑ v : Fin L, ì ((v : ℕ) * (x j - x i))) := by
        rw [map_sum]
      _ = conj (ò L (x j - x i)) := by rw [a]
  rw [a, c]
lemma ah {ι : Type*} {N : ℕ} (hN : 0 < N)
    (x : ι → ℝ) (i j : ι) :
    ‖∑ r : Fin (2 * N) × Fin (2 * N),
        conj (Ą (2 * N) x r i) *
          Ą (2 * N) x r j‖ =
      (N : ℝ) * ā (2 * N) (x j - x i) := by
  rw [ba, Ã, Ï]
  unfold ā
  have a : Ne (N : ℝ) 0 := by exact_mod_cast Ò hN
  push_cast
  field_simp [a]

end
end V
end
end FgkmtInput1211
