import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellDiscHeightInfimum.F2a

/-!
DL 块 F2b-(i)：一般交换环上的递推 gammaRec，它与环同态的相容性、与真实关系系数的一致性，
以及「分次」幂级数上递推的加权齐次性。
-/

namespace DLSym

open PowerSeries DLF2a

noncomputable section

variable {p q : ℕ}

/-- F2a 递推式在一般交换环上的版本。 -/
def gammaRec {R : Type} [CommRing R] (p q : ℕ) (Fp Fq : R⟦X⟧) (ij : ℕ × ℕ) : R :=
  -(coeff (nn p q ij) (Fq ^ p - Fp ^ q)) -
    ∑ x ∈ ((S p q).filter (fun x => nn p q x < nn p q ij)).attach,
      gammaRec p q Fp Fq x.1 * coeff (nn p q ij - nn p q x.1) (Fp ^ x.1.1 * Fq ^ x.1.2)
termination_by nn p q ij
decreasing_by exact (Finset.mem_filter.1 x.2).2

theorem gammaRec_eq {R : Type} [CommRing R] (Fp Fq : R⟦X⟧) (ij : ℕ × ℕ) :
    gammaRec p q Fp Fq ij = -(coeff (nn p q ij) (Fq ^ p - Fp ^ q)) -
      ∑ x ∈ (S p q).filter (fun x => nn p q x < nn p q ij),
        gammaRec p q Fp Fq x * coeff (nn p q ij - nn p q x) (Fp ^ x.1 * Fq ^ x.2) := by
  rw [gammaRec]
  congr 1
  exact Finset.sum_attach _ (fun x => gammaRec p q Fp Fq x * coeff (nn p q ij - nn p q x) (Fp ^ x.1 * Fq ^ x.2))

/-- 与环同态相容。 -/
theorem gammaRec_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (Fp Fq : R⟦X⟧) :
    ∀ ij, gammaRec p q (PowerSeries.map f Fp) (PowerSeries.map f Fq) ij = f (gammaRec p q Fp Fq ij) := by
  intro ij
  induction h : nn p q ij using Nat.strong_induction_on generalizing ij with
  | _ N ih =>
    rw [gammaRec_eq, gammaRec_eq (Fp := Fp)]
    simp only [map_sub, map_neg, map_sum, map_mul, ← map_pow, coeff_map]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_filter] at hx
    rw [ih (nn p q x) (h ▸ hx.2) x rfl, ← map_mul, coeff_map]

/-- 在域上，满足关系的 γ 就是递推值。 -/
theorem gamma_eq_rec {E : Type} [Field E] (hp : 0 < p) (hcop : Nat.Coprime p q) {Fp Fq : E⟦X⟧}
    (hp1 : constantCoeff Fp = 1) (hq1 : constantCoeff Fq = 1) (γ : ℕ × ℕ → E)
    (hrel : Fq ^ p - Fp ^ q +
      ∑ ij ∈ S p q, γ ij • (X ^ (nn p q ij) * (Fp ^ ij.1 * Fq ^ ij.2)) = 0) :
    ∀ ij ∈ S p q, γ ij = gammaRec p q Fp Fq ij := by
  intro ij hij
  induction h : nn p q ij using Nat.strong_induction_on generalizing ij with
  | _ N ih =>
    rw [gamma_eq hp hcop hp1 hq1 γ hrel hij, gammaRec_eq]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_filter] at hx
    rw [ih (nn p q x) (h ▸ hx.2) x hx.1 rfl]

/-! ### 加权齐次性 -/

variable {σ F : Type} [Field F] (w : σ → ℕ)

/-- 第 k 个系数是 k 次加权齐次的幂级数。 -/
def Graded (Φ : (MvPolynomial σ F)⟦X⟧) : Prop :=
  ∀ k, (coeff k Φ).IsWeightedHomogeneous w k

theorem graded_mul {Φ Ψ : (MvPolynomial σ F)⟦X⟧} (hΦ : Graded w Φ) (hΨ : Graded w Ψ) :
    Graded w (Φ * Ψ) := by
  intro k
  rw [coeff_mul]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun x hx => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have := (hΦ x.1).mul (hΨ x.2)
  rwa [hx] at this

theorem graded_one : Graded w (1 : (MvPolynomial σ F)⟦X⟧) := by
  intro k
  rw [coeff_one]
  split_ifs with h
  · subst h; exact MvPolynomial.isWeightedHomogeneous_one (R := F) w
  · exact MvPolynomial.isWeightedHomogeneous_zero (R := F) w k

theorem graded_pow {Φ : (MvPolynomial σ F)⟦X⟧} (hΦ : Graded w Φ) (n : ℕ) : Graded w (Φ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact graded_one w
  | succ n ih => rw [pow_succ]; exact graded_mul w ih hΦ

theorem graded_sub {Φ Ψ : (MvPolynomial σ F)⟦X⟧} (hΦ : Graded w Φ) (hΨ : Graded w Ψ) :
    Graded w (Φ - Ψ) := by
  intro k
  rw [map_sub]
  exact (hΦ k).sub (hΨ k)

/-- 递推值的加权齐次性：γ_ij 是 nn(ij) 次的。 -/
theorem gammaRec_homog {Fp Fq : (MvPolynomial σ F)⟦X⟧} (hp : Graded w Fp) (hq : Graded w Fq) :
    ∀ ij, (gammaRec p q Fp Fq ij).IsWeightedHomogeneous w (nn p q ij) := by
  intro ij
  induction h : nn p q ij using Nat.strong_induction_on generalizing ij with
  | _ N ih =>
    rw [gammaRec_eq]
    subst h
    refine ((graded_sub w (graded_pow w hq p) (graded_pow w hp q)) (nn p q ij)).neg.sub ?_
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun x hx => ?_)
    rw [Finset.mem_filter] at hx
    have h1 := ih (nn p q x) hx.2 x rfl
    have h2 := graded_mul w (graded_pow w hp x.1) (graded_pow w hq x.2) (nn p q ij - nn p q x)
    have := h1.mul h2
    rwa [show nn p q x + (nn p q ij - nn p q x) = nn p q ij by omega] at this

/-! ### 符号幂级数 -/

section Symbolic

variable (F : Type) [Field F] (p q : ℕ) (Ip Iq : Finset ℕ)

/-- 变量：none = s（即 μ），some (inl n) = d̃_n，some (inr n) = ẽ_n。 -/
abbrev Var := Option (Ip ⊕ Iq)

/-- 权：s ↦ 1，d̃_n ↦ p − n，ẽ_n ↦ q − n。 -/
def wt : Var Ip Iq → ℕ
  | none => 1
  | some (Sum.inl n) => p - n.1
  | some (Sum.inr n) => q - n.1

variable {F p q Ip Iq}

/-- 一般的「规范化平移」幂级数：第 k 个系数 = Σ_n coef_n · c_n(k − k₀) · s^(k + n − k₀)，
其中 k₀ 是首项阶，coef_{k₀} = 1。R 是任意 F-代数，s 与 coef 取值在 R 中。 -/
def shiftSeries {R : Type} [CommRing R] [Algebra F R] (k₀ : ℕ) (I : Finset ℕ) (c : ℕ → ℤ → F)
    (s : R) (coef : I → R) : R⟦X⟧ :=
  PowerSeries.mk fun k => algebraMap F R (c k₀ ((k : ℤ) - k₀)) * s ^ k +
    ∑ n ∈ I.attach, coef n * algebraMap F R (c n.1 ((k : ℤ) - k₀)) * s ^ (k + n.1 - k₀)

theorem shiftSeries_map {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
    (f : R →ₐ[F] R') (k₀ : ℕ) (I : Finset ℕ) (c : ℕ → ℤ → F) (s : R) (coef : I → R) :
    PowerSeries.map f.toRingHom (shiftSeries k₀ I c s coef) = shiftSeries k₀ I c (f s) (fun n => f (coef n)) := by
  ext k
  simp [shiftSeries, map_sum, map_mul, map_pow, AlgHom.commutes]

/-- 符号版：系数在 MvPolynomial (Var Ip Iq) F 中。 -/
def symP (c : ℕ → ℤ → F) : (MvPolynomial (Var Ip Iq) F)⟦X⟧ :=
  shiftSeries p Ip c (MvPolynomial.X none) (fun n => MvPolynomial.X (some (Sum.inl n)))

def symQ (c : ℕ → ℤ → F) : (MvPolynomial (Var Ip Iq) F)⟦X⟧ :=
  shiftSeries q Iq c (MvPolynomial.X none) (fun n => MvPolynomial.X (some (Sum.inr n)))

/-- Ψ_ij。 -/
def Psi (c : ℕ → ℤ → F) (ij : ℕ × ℕ) : MvPolynomial (Var Ip Iq) F :=
  gammaRec p q (symP (p := p) (Iq := Iq) c) (symQ (q := q) (Ip := Ip) c) ij

/-- 求值：在 val 处求值后就是实际的规范化平移级数。 -/
theorem Psi_eval {E : Type} [Field E] [Algebra F E] (c : ℕ → ℤ → F) (val : Var Ip Iq → E)
    (ij : ℕ × ℕ) :
    MvPolynomial.aeval val (Psi (p := p) (q := q) c ij) =
      gammaRec p q (shiftSeries p Ip c (val none) (fun n => val (some (Sum.inl n))))
        (shiftSeries q Iq c (val none) (fun n => val (some (Sum.inr n)))) ij := by
  have h := gammaRec_map (p := p) (q := q) (R := MvPolynomial (Var Ip Iq) F) (R' := E)
    (MvPolynomial.aeval val).toRingHom
    (symP (p := p) (Iq := Iq) c) (symQ (q := q) (Ip := Ip) c) ij
  rw [symP, symQ, shiftSeries_map, shiftSeries_map] at h
  simp only [MvPolynomial.aeval_X] at h
  exact h.symm

/-- 分次性：若 c_n(m) = 0（m < −n），则 symP 的第 k 个系数是 k 次加权齐次的。 -/
theorem symP_graded (c : ℕ → ℤ → F) (hc : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0)
    (hIp : ∀ n ∈ Ip, n < p) :
    Graded (wt p q Ip Iq) (symP (p := p) (Iq := Iq) c) := by
  intro k
  simp only [symP, shiftSeries, coeff_mk]
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · rw [← MvPolynomial.C_eq_algebraMap]
    have h3 := MvPolynomial.isWeightedHomogeneous_C (wt p q Ip Iq) (c p ((k : ℤ) - p))
    have h2 := (MvPolynomial.isWeightedHomogeneous_X F (wt p q Ip Iq) none).pow k
    have := h3.mul h2
    convert this using 1
    simp [wt]
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun n _ => ?_)
    by_cases hk : p ≤ k + n.1
    · rw [← MvPolynomial.C_eq_algebraMap]
      have h1 := MvPolynomial.isWeightedHomogeneous_X F (wt p q Ip Iq) (some (Sum.inl n))
      have h2 := (MvPolynomial.isWeightedHomogeneous_X F (wt p q Ip Iq) none).pow (k + n.1 - p)
      have h3 := MvPolynomial.isWeightedHomogeneous_C (wt p q Ip Iq) (c n.1 ((k : ℤ) - p))
      have := (h1.mul h3).mul h2
      convert this using 1
      simp only [wt, smul_eq_mul, mul_one, add_zero]
      have := hIp n.1 n.2
      omega
    · have : c n.1 ((k : ℤ) - p) = 0 := hc n.1 _ (by omega)
      rw [this, map_zero, mul_zero, zero_mul]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

/-- 同上，symQ 版：symQ 的第 k 个系数是 k 次加权齐次的。 -/
theorem symQ_graded (c : ℕ → ℤ → F) (hc : ∀ (n : ℕ) (m : ℤ), m < -(n : ℤ) → c n m = 0)
    (hIq : ∀ n ∈ Iq, n < q) :
    Graded (wt p q Ip Iq) (symQ (q := q) (Ip := Ip) c) := by
  intro k
  simp only [symQ, shiftSeries, coeff_mk]
  refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
  · rw [← MvPolynomial.C_eq_algebraMap]
    have h3 := MvPolynomial.isWeightedHomogeneous_C (wt p q Ip Iq) (c q ((k : ℤ) - q))
    have h2 := (MvPolynomial.isWeightedHomogeneous_X F (wt p q Ip Iq) none).pow k
    have := h3.mul h2
    convert this using 1
    simp [wt]
  · refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun n _ => ?_)
    by_cases hk : q ≤ k + n.1
    · rw [← MvPolynomial.C_eq_algebraMap]
      have h1 := MvPolynomial.isWeightedHomogeneous_X F (wt p q Ip Iq) (some (Sum.inr n))
      have h2 := (MvPolynomial.isWeightedHomogeneous_X F (wt p q Ip Iq) none).pow (k + n.1 - q)
      have h3 := MvPolynomial.isWeightedHomogeneous_C (wt p q Ip Iq) (c n.1 ((k : ℤ) - q))
      have := (h1.mul h3).mul h2
      convert this using 1
      simp only [wt, smul_eq_mul, mul_one, add_zero]
      have := hIq n.1 n.2
      omega
    · have : c n.1 ((k : ℤ) - q) = 0 := hc n.1 _ (by omega)
      rw [this, map_zero, mul_zero, zero_mul]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

end Symbolic

end

end DLSym
