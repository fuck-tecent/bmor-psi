import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Step0
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.GreenPoincare
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.NormBounds
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.CosetBridge
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.GammaFactor
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.Remainder

/-!
# The exact identity and its continuation (blueprint 3.21)

assembly.md Prop. 1.3, Claim 2.1 and the growth bound on horizontal segments, written against an
abstract remainder `r : ℕ → ℕ → ℂ → ℂ`.

* `AkerIdentity r`: the hypothesis (future Cor. A.5 of bilinear_norms) in the inner-product
  convention of `PoincareL2` (conjugate-linear in the first slot).
* `Uv`, `Hp`, `Diag`, `RemR`, `Fstar`: the vectors U_s, H_s, the diagonal, the remainder sum and
  the right side F* of (1.3). The remainder sum is called `RemR` (not `Rem`) because
  `Remainder.lean` already declares `DISoft.SR.Rem`; with the concrete remainder `rKl`
  (`rKl m n s = ∑' c, klT m n (c+1) (c+1)^(-2s) Dker s (mn/(c+1)^2)`) the two agree by `rfl`
  (`RemR_rKl`), and `differentiableOn_Fstar_rKl` needs no hypothesis.
* `Fser_eq_Fstar`: Prop. 1.3 for `Re s > 1`.
* `differentiableOn_Fstar`: Claim 2.1 on `1/2 < Re s < 2`, given holomorphy of `RemR`.
* `norm_Fstar_le`: polynomial growth on `1/2 + δ ≤ Re s ≤ 3/2`, given a linear bound for `RemR`.
* Norm bounds `norm_Uv_le`, `norm_Hp_le` (constant `625/κ`) and the difference bounds
  `norm_Udiff_le`, `norm_Hdiff_le` (constant `4608000/κ`), from `NormBounds` and `cosetMajorant`.
-/

namespace DISoft.SR

open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal

/-! ## 0. Definitions -/

/-- The hypothesis (future Cor. A.5): `A(s) Z(m,n,s) = n^2 ⟨P_m(s), P_n(conj s + 2)⟩_doc
- diagonal - r m n s`; the document's inner product `⟨f, g⟩_doc` is `⟪g, f⟫_ℂ` here. -/
def AkerIdentity (r : ℕ → ℕ → ℂ → ℂ) : Prop :=
  ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ s : ℂ, 1 < s.re →
    DISoft.A s * Zkl m n s = (n : ℂ) ^ 2 * ⟪PL2 n (conj s + 2), PL2 m s⟫_ℂ
      - (if m = n then (n : ℂ) ^ 2 * Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1)
          else 0)
      - r m n s

/-- U_s = ∑ a_m m^(s+1/2) P_m(·, s+1). -/
noncomputable def Uv (M : ℕ) (a : ℕ → ℂ) (s : ℂ) : L2F :=
  toL2 (fun z => ∑ m ∈ Finset.Icc 1 M, a m * (m : ℂ) ^ (s + 1/2) * poinc m (s + 1) z)

/-- `Hp N b (conj s)` is H_s = ∑ conj(b_n) n^(conj s+3/2) P_n(·, conj s+2). -/
noncomputable def Hp (N : ℕ) (b : ℕ → ℂ) (s : ℂ) : L2F :=
  toL2 (fun z => ∑ n ∈ Finset.Icc 1 N, conj (b n) * (n : ℂ) ^ (s + 3/2) * poinc n (s + 2) z)

/-- The diagonal term. -/
noncomputable def Diag (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) : ℂ :=
  Complex.Gamma (2 * s + 1) * (4 * Real.pi) ^ (-2 * s - 1) *
    ∑ n ∈ Finset.Icc 1 (min M N), a n * b n

/-- The remainder sum for an abstract remainder `r`. -/
noncomputable def RemR (M N : ℕ) (a b : ℕ → ℂ) (r : ℕ → ℕ → ℂ → ℂ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * r m n s

/-- F*(s), the right side of (1.3). -/
noncomputable def Fstar (M N : ℕ) (a b : ℕ → ℂ) (r : ℕ → ℕ → ℂ → ℂ) (s : ℂ) : ℂ :=
  (DISoft.A s)⁻¹ * (4 * Real.pi * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ
    - Diag M N a b s - RemR M N a b r s)

/-! ## 1. The vectors as finite combinations of `PL2` -/

theorem idt_natCast_ne_zero {m : ℕ} (hm : 1 ≤ m) : (m : ℂ) ≠ 0 := by
  exact_mod_cast (show m ≠ 0 by omega)

theorem Uv_eq_sum (M : ℕ) (a : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) :
    Uv M a s = ∑ m ∈ Finset.Icc 1 M, (a m * (m : ℂ) ^ (s + 1/2)) • PL2 m (s + 1) := by
  have hs1 : 1 < (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  exact toL2_sum_poinc (fun m hm => mem_Icc_one hm) (fun m => a m * (m : ℂ) ^ (s + 1/2)) hs1

theorem idt_re_add_two (s : ℂ) : (s + 2).re = s.re + 2 := by simp

theorem Hp_eq_sum (N : ℕ) (b : ℕ → ℂ) {s : ℂ} (hs : -1 < s.re) :
    Hp N b s = ∑ n ∈ Finset.Icc 1 N, (conj (b n) * (n : ℂ) ^ (s + 3/2)) • PL2 n (s + 2) := by
  have hs1 : 1 < (s + 2).re := by rw [idt_re_add_two]; linarith
  exact toL2_sum_poinc (fun n hn => mem_Icc_one hn) (fun n => conj (b n) * (n : ℂ) ^ (s + 3/2)) hs1

theorem differentiableOn_Uv (M : ℕ) (a : ℕ → ℂ) :
    DifferentiableOn ℂ (Uv M a) {s : ℂ | 0 < s.re} := by
  have h := differentiableOn_sum_smul_PL2_of (S := Finset.Icc 1 M) (fun m hm => mem_Icc_one hm)
    (k := 1) (U := {s : ℂ | 0 < s.re})
    (fun s hs => by simp only [Set.mem_ofPred_eq] at hs; linarith)
    (c := fun m s => a m * (m : ℂ) ^ (s + 1/2)) (fun m hm => by
      intro s _
      exact ((DifferentiableAt.const_cpow (differentiableAt_id.add_const _)
        (Or.inl (idt_natCast_ne_zero (mem_Icc_one hm)))).const_mul (a m)).differentiableWithinAt)
  refine h.congr (fun s hs => ?_)
  simp only [Complex.ofReal_one]
  exact Uv_eq_sum M a hs

theorem differentiableOn_Hp (N : ℕ) (b : ℕ → ℂ) :
    DifferentiableOn ℂ (Hp N b) {s : ℂ | -1 < s.re} := by
  have h := differentiableOn_sum_smul_PL2_of (S := Finset.Icc 1 N) (fun n hn => mem_Icc_one hn)
    (k := 2) (U := {s : ℂ | -1 < s.re})
    (fun s hs => by simp only [Set.mem_ofPred_eq] at hs; linarith)
    (c := fun n s => conj (b n) * (n : ℂ) ^ (s + 3/2)) (fun n hn => by
      intro s _
      exact ((DifferentiableAt.const_cpow (differentiableAt_id.add_const _)
        (Or.inl (idt_natCast_ne_zero (mem_Icc_one hn)))).const_mul _).differentiableWithinAt)
  refine h.congr (fun s hs => ?_)
  simp only [Complex.ofReal_ofNat]
  exact Hp_eq_sum N b hs

theorem differentiableAt_Uv (M : ℕ) (a : ℕ → ℂ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Uv M a) s :=
  (differentiableOn_Uv M a).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

theorem differentiableAt_Hp (N : ℕ) (b : ℕ → ℂ) {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ (Hp N b) s :=
  (differentiableOn_Hp N b).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)

/-! ## 2. Norm bounds (bilinear_norms B.1, assembly 3.2 and Lemma 3.3) -/

theorem idt_l2n_sq (M : ℕ) (a : ℕ → ℂ) : l2n M a ^ 2 = ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
  unfold l2n
  exact Real.sq_sqrt (Finset.sum_nonneg fun m _ => sq_nonneg _)

theorem idt_l2n_conj (N : ℕ) (b : ℕ → ℂ) : l2n N (fun n => conj (b n)) = l2n N b := by
  unfold l2n
  simp only [Complex.norm_conj]

theorem idt_l2n_nonneg (M : ℕ) (a : ℕ → ℂ) : 0 ≤ l2n M a := Real.sqrt_nonneg _

theorem norm_Uv_le' (M : ℕ) (a : ℕ → ℂ) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) {s : ℂ}
    (h1 : 1/2 ≤ s.re) (h2 : s.re ≤ 5/2) :
    ‖Uv M a s‖ ≤ Real.sqrt ((625 / κ) * (M : ℝ) ^ (1 + κ)) * l2n M a := by
  rw [Uv_eq_sum M a (by linarith)]
  have hw1 : 3/2 ≤ (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hw2 : (s + 1).re ≤ 7/2 := by rw [Complex.add_re, Complex.one_re]; linarith
  have h := norm_PL2comb_le hκ hκ' (cosetMajorant κ hκ (by linarith)) hw1 hw2 M a
  rwa [show s + 1 - 1/2 = s + 1/2 by ring] at h

theorem norm_Uv_le (M : ℕ) (a : ℕ → ℂ) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) {s : ℂ}
    (h1 : 1/2 ≤ s.re) (h2 : s.re ≤ 5/2) :
    ‖Uv M a s‖ ^ 2 ≤ (625 / κ) * (M : ℝ) ^ (1 + κ) * l2n M a ^ 2 := by
  rw [Uv_eq_sum M a (by linarith), idt_l2n_sq]
  have hw1 : 3/2 ≤ (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hw2 : (s + 1).re ≤ 7/2 := by rw [Complex.add_re, Complex.one_re]; linarith
  have h := norm_sq_PL2comb_le hκ hκ' (cosetMajorant κ hκ (by linarith)) hw1 hw2 M a
  rwa [show s + 1 - 1/2 = s + 1/2 by ring] at h

theorem norm_Hp_le' (N : ℕ) (b : ℕ → ℂ) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) {s : ℂ}
    (h1 : -1/2 ≤ s.re) (h2 : s.re ≤ 3/2) :
    ‖Hp N b s‖ ≤ Real.sqrt ((625 / κ) * (N : ℝ) ^ (1 + κ)) * l2n N b := by
  rw [Hp_eq_sum N b (by linarith)]
  have hw1 : 3/2 ≤ (s + 2).re := by rw [idt_re_add_two]; linarith
  have hw2 : (s + 2).re ≤ 7/2 := by rw [idt_re_add_two]; linarith
  have h := norm_PL2comb_le hκ hκ' (cosetMajorant κ hκ (by linarith)) hw1 hw2 N
    (fun n => conj (b n))
  rwa [show s + 2 - 1/2 = s + 3/2 by ring, idt_l2n_conj] at h

theorem norm_Hp_le (N : ℕ) (b : ℕ → ℂ) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) {s : ℂ}
    (h1 : -1/2 ≤ s.re) (h2 : s.re ≤ 3/2) :
    ‖Hp N b s‖ ^ 2 ≤ (625 / κ) * (N : ℝ) ^ (1 + κ) * l2n N b ^ 2 := by
  rw [Hp_eq_sum N b (by linarith), ← idt_l2n_conj, idt_l2n_sq]
  have hw1 : 3/2 ≤ (s + 2).re := by rw [idt_re_add_two]; linarith
  have hw2 : (s + 2).re ≤ 7/2 := by rw [idt_re_add_two]; linarith
  have h := norm_sq_PL2comb_le hκ hκ' (cosetMajorant κ hκ (by linarith)) hw1 hw2 N
    (fun n => conj (b n))
  rwa [show s + 2 - 1/2 = s + 3/2 by ring] at h

/-- Difference bound for `Uv`: the vector at `s` against the vector at `Re s`. -/
theorem norm_Udiff_le_re (M : ℕ) (a : ℕ → ℂ) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) {s : ℂ}
    (h1 : 1/2 ≤ s.re) (h2 : s.re ≤ 5/2) :
    ‖Uv M a s - Uv M a (s.re : ℂ)‖ ^ 2
      ≤ (4608000 / κ) * s.im ^ 2 * (M : ℝ) ^ (1 + κ) * l2n M a ^ 2 := by
  have hs' : 0 < (s.re : ℂ).re := by rw [Complex.ofReal_re]; linarith
  rw [Uv_eq_sum M a (by linarith), Uv_eq_sum M a hs', ← Finset.sum_sub_distrib, idt_l2n_sq]
  have hw1 : 3/2 ≤ (s + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
  have hw2 : (s + 1).re ≤ 7/2 := by rw [Complex.add_re, Complex.one_re]; linarith
  have h := norm_sq_PL2diff_le hκ hκ' (cosetMajorant κ hκ (by linarith)) hw1 hw2 M a
  have er : (((s + 1).re : ℝ) : ℂ) = (s.re : ℂ) + 1 := by
    rw [Complex.add_re, Complex.one_re]; push_cast; ring
  have ei : (s + 1).im = s.im := by simp
  rw [er, ei, show s + 1 - 1/2 = s + 1/2 by ring,
    show (s.re : ℂ) + 1 - 1/2 = (s.re : ℂ) + 1/2 by ring] at h
  exact h

/-- Difference bound for `Hp`: the vector at `w` against the vector at `Re w`. -/
theorem norm_Hdiff_le_re (N : ℕ) (b : ℕ → ℂ) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) {w : ℂ}
    (h1 : -1/2 ≤ w.re) (h2 : w.re ≤ 3/2) :
    ‖Hp N b w - Hp N b (w.re : ℂ)‖ ^ 2
      ≤ (4608000 / κ) * w.im ^ 2 * (N : ℝ) ^ (1 + κ) * l2n N b ^ 2 := by
  have hs' : -1 < (w.re : ℂ).re := by rw [Complex.ofReal_re]; linarith
  rw [Hp_eq_sum N b (by linarith), Hp_eq_sum N b hs', ← Finset.sum_sub_distrib, ← idt_l2n_conj,
    idt_l2n_sq]
  have hw1 : 3/2 ≤ (w + 2).re := by rw [idt_re_add_two]; linarith
  have hw2 : (w + 2).re ≤ 7/2 := by rw [idt_re_add_two]; linarith
  have h := norm_sq_PL2diff_le hκ hκ' (cosetMajorant κ hκ (by linarith)) hw1 hw2 N
    (fun n => conj (b n))
  have er : (((w + 2).re : ℝ) : ℂ) = (w.re : ℂ) + 2 := by
    rw [idt_re_add_two]; push_cast; ring
  have ei : (w + 2).im = w.im := by simp
  rw [er, ei, show w + 2 - 1/2 = w + 3/2 by ring,
    show (w.re : ℂ) + 2 - 1/2 = (w.re : ℂ) + 3/2 by ring] at h
  exact h

/-- assembly Lemma 3.3 for U on the line `Re s = 1/2 + δ`. -/
theorem norm_Udiff_le (M : ℕ) (a : ℕ → ℂ) {κ δ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) (hδ : 0 ≤ δ)
    (hδ' : δ ≤ 2) (t : ℝ) :
    ‖Uv M a (1/2 + δ + t * Complex.I) - Uv M a (1/2 + δ)‖ ^ 2
      ≤ (4608000 / κ) * t ^ 2 * (M : ℝ) ^ (1 + κ) * l2n M a ^ 2 := by
  have hre : ((1/2 + δ + t * Complex.I : ℂ)).re = 1/2 + δ := by simp
  have him : ((1/2 + δ + t * Complex.I : ℂ)).im = t := by simp
  have h := norm_Udiff_le_re M a hκ hκ' (s := 1/2 + δ + t * Complex.I)
    (by rw [hre]; linarith) (by rw [hre]; linarith)
  have e : (((1/2 + δ : ℝ)) : ℂ) = 1/2 + (δ : ℂ) := by push_cast; ring
  rw [hre, him, e] at h
  exact h

/-- assembly Lemma 3.3 for H on the line `Re s = 1/2 + δ` (the vector at `conj s`). -/
theorem norm_Hdiff_le (N : ℕ) (b : ℕ → ℂ) {κ δ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2) (hδ : -1 ≤ δ)
    (hδ' : δ ≤ 1) (t : ℝ) :
    ‖Hp N b (conj (1/2 + δ + t * Complex.I)) - Hp N b (1/2 + δ)‖ ^ 2
      ≤ (4608000 / κ) * t ^ 2 * (N : ℝ) ^ (1 + κ) * l2n N b ^ 2 := by
  have hre : (conj (1/2 + δ + t * Complex.I : ℂ)).re = 1/2 + δ := by simp
  have him : (conj (1/2 + δ + t * Complex.I : ℂ)).im = -t := by simp
  have h := norm_Hdiff_le_re N b hκ hκ' (w := conj (1/2 + δ + t * Complex.I))
    (by rw [hre]; linarith) (by rw [hre]; linarith)
  have e : (((1/2 + δ : ℝ)) : ℂ) = 1/2 + (δ : ℂ) := by push_cast; ring
  rw [hre, him, e, neg_sq] at h
  exact h

/-! ## 3. Prop. 1.3 -/

theorem idt_conj_natCast_cpow (n : ℕ) (w : ℂ) : conj ((n : ℂ) ^ w) = (n : ℂ) ^ (conj w) := by
  have hx : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj (n : ℂ) w hx, Complex.conj_natCast]

/-- Cor. 6.5 summed: `∑ a_m m^(s-1/2) P_m(s) = 4 π s R(λ_s) U_s`. -/
theorem idt_sum_PL2_eq_res (M : ℕ) (a : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) :
    ∑ m ∈ Finset.Icc 1 M, (a m * (m : ℂ) ^ (s - 1/2)) • PL2 m s
      = (4 * Real.pi * s) • res Tc (lam s) (Uv M a s) := by
  rw [Uv_eq_sum M a (by linarith), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hm0 := idt_natCast_ne_zero (mem_Icc_one hm)
  rw [PL2_eq_res (mem_Icc_one hm) hs, smul_smul, map_smul, smul_smul]
  congr 1
  rw [show s + 1/2 = (s - 1/2) + 1 by ring, Complex.cpow_add _ _ hm0, Complex.cpow_one]
  ring

theorem idt_coef {m n : ℕ} (hn : 1 ≤ n) (s x y : ℂ) :
    x * y * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * (n : ℂ) ^ 2
      = conj (conj y * (n : ℂ) ^ (conj s + 3/2)) * (x * (m : ℂ) ^ (s - 1/2)) := by
  have hn0 := idt_natCast_ne_zero hn
  have e1 : conj (conj s + 3/2) = s + 3/2 := by
    rw [map_add, map_div₀, Complex.conj_conj, Complex.conj_ofNat, Complex.conj_ofNat]
  rw [map_mul, Complex.conj_conj, idt_conj_natCast_cpow, e1, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow, show s + 3/2 = (s - 1/2) + 2 by ring,
    Complex.cpow_add _ _ hn0, Complex.cpow_two]
  ring

/-- The main term of Prop. 1.3. -/
theorem idt_main (M N : ℕ) (a b : ℕ → ℂ) {s : ℂ} (hs : 1 < s.re) :
    ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * ((n : ℂ) ^ 2 * ⟪PL2 n (conj s + 2), PL2 m s⟫_ℂ)
      = 4 * Real.pi * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ := by
  have hcs : -1 < (conj s).re := by rw [Complex.conj_re]; linarith
  rw [← inner_smul_right, ← idt_sum_PL2_eq_res M a hs, Hp_eq_sum N b hcs, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n hn => ?_))
  rw [← mul_assoc, idt_coef (m := m) (mem_Icc_one hn) s (a m) (b n)]
  ring

theorem idt_diag_coef {m : ℕ} (hm : 1 ≤ m) (s : ℂ) :
    ((m * m : ℕ) : ℂ) ^ (s - 1/2) * ((m : ℂ) ^ 2 * (4 * Real.pi * m) ^ (-2 * s - 1))
      = (4 * Real.pi) ^ (-2 * s - 1) := by
  have hm0 := idt_natCast_ne_zero hm
  have e : (4 * (Real.pi : ℂ) * (m : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) * ((m : ℝ) : ℂ) := by
    push_cast; ring
  have e2 : ((4 * Real.pi : ℝ) : ℂ) = 4 * (Real.pi : ℂ) := by push_cast; ring
  rw [e, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), Complex.ofReal_natCast,
    e2, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  have h1 := Complex.cpow_add (x := (m : ℂ)) (s - 1/2) (s - 1/2) hm0
  have h2 := Complex.cpow_add (x := (m : ℂ)) (2 : ℂ) (-2 * s - 1) hm0
  have h3 := Complex.cpow_add (x := (m : ℂ)) ((s - 1/2) + (s - 1/2)) ((2 : ℂ) + (-2 * s - 1)) hm0
  have h4 : (s - 1/2) + (s - 1/2) + ((2 : ℂ) + (-2 * s - 1)) = 0 := by ring
  rw [h4, Complex.cpow_zero, h1, h2, Complex.cpow_two] at h3
  linear_combination (-(4 * (Real.pi : ℂ)) ^ (-2 * s - 1)) * h3

/-- The diagonal of Prop. 1.3: the power of `n` cancels. -/
theorem idt_diag (M N : ℕ) (a b : ℕ → ℂ) (s : ℂ) :
    ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) *
      (if m = n then (n : ℂ) ^ 2 * Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1)
        else 0)
      = Diag M N a b s := by
  have h1 : ∀ m ∈ Finset.Icc 1 M, (∑ n ∈ Finset.Icc 1 N,
      a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) *
        (if m = n then (n : ℂ) ^ 2 * Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1)
          else 0))
      = if m ∈ Finset.Icc 1 N then
          Complex.Gamma (2 * s + 1) * (4 * Real.pi) ^ (-2 * s - 1) * (a m * b m) else 0 := by
    intro m hm
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rw [← idt_diag_coef (mem_Icc_one hm) s]
      ring
    · rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_mem]
  unfold Diag
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_inter, Finset.mem_Icc]
  omega

/-- `A(s) F(s)` for `Re s > 1`. -/
theorem A_mul_Fser (M N : ℕ) (a b : ℕ → ℂ) {r : ℕ → ℕ → ℂ → ℂ} (hFK : AkerIdentity r) {s : ℂ}
    (hs : 1 < s.re) :
    DISoft.A s * Fser M N a b s
      = 4 * Real.pi * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ
        - Diag M N a b s - RemR M N a b r s := by
  have e : DISoft.A s * Fser M N a b s = ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      (a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) *
          ((n : ℂ) ^ 2 * ⟪PL2 n (conj s + 2), PL2 m s⟫_ℂ)
        - a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) *
          (if m = n then (n : ℂ) ^ 2 * Complex.Gamma (2 * s + 1) * (4 * Real.pi * n) ^ (-2 * s - 1)
            else 0)
        - a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * r m n s) := by
    unfold Fser
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n hn => ?_)
    have h := hFK m n (mem_Icc_one hm) (mem_Icc_one hn) s hs
    calc DISoft.A s * (a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * Zkl m n s)
        = a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * (DISoft.A s * Zkl m n s) := by ring
      _ = _ := by rw [h]; ring
  rw [e]
  simp only [Finset.sum_sub_distrib]
  rw [idt_main M N a b hs, idt_diag M N a b s]
  rfl

/-- **Prop. 1.3**: `F = F*` on `Re s > 1`. -/
theorem Fser_eq_Fstar (M N : ℕ) (a b : ℕ → ℂ) {r : ℕ → ℕ → ℂ → ℂ} (hFK : AkerIdentity r)
    {s : ℂ} (hs : 1 < s.re) : Fser M N a b s = Fstar M N a b r s := by
  have hA : DISoft.A s ≠ 0 := DISoft.A_ne_zero (by linarith)
  unfold Fstar
  rw [← A_mul_Fser M N a b hFK hs, ← mul_assoc, inv_mul_cancel₀ hA, one_mul]

/-! ## 4. Claim 2.1 -/

theorem differentiableAt_resUv (M : ℕ) (a : ℕ → ℂ) {s : ℂ} (hs : 1/2 < s.re) :
    DifferentiableAt ℂ (fun s => res Tc (lam s) (Uv M a s)) s := by
  have hlam : lam s ∈ slit (1 / (4/5 : ℝ) - 1) :=
    mem_slit_Tc (lam_mem_slit (by intro h; linarith))
  have hres : DifferentiableAt ℂ (res Tc) (lam s) :=
    (differentiableOn_res Tc_isSelfAdjoint Tc_re_inner_nonneg Tc_re_inner_le
      (by norm_num)).differentiableAt ((isOpen_slit _).mem_nhds hlam)
  have hl : DifferentiableAt ℂ lam s := by
    show DifferentiableAt ℂ (fun s : ℂ => s * (1 - s)) s
    fun_prop
  exact (hres.comp s hl).clm_apply (differentiableAt_Uv M a (by linarith))

theorem differentiableAt_Diag (M N : ℕ) (a b : ℕ → ℂ) {s : ℂ} (hs : -1/2 < s.re) :
    DifferentiableAt ℂ (Diag M N a b) s := by
  have hz : 0 < (2 * s + 1).re := by
    have e : (2 * s + 1).re = 2 * s.re + 1 := by simp
    rw [e]; linarith
  have hf : DifferentiableAt ℂ (fun s : ℂ => 2 * s + 1) s := by fun_prop
  have hG : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (2 * s + 1)) s :=
    (DISoft.differentiableAt_Gamma_of_re_pos hz).comp s hf
  have h4 : (4 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hg : DifferentiableAt ℂ (fun s : ℂ => -2 * s - 1) s := by fun_prop
  have hP : DifferentiableAt ℂ (fun s : ℂ => (4 * (Real.pi : ℂ)) ^ (-2 * s - 1)) s :=
    DifferentiableAt.const_cpow hg (Or.inl h4)
  exact (hG.mul hP).mul_const _

/-- Holomorphy of `RemR` from holomorphy of each `r m n`. -/
theorem differentiableOn_RemR (M N : ℕ) (a b : ℕ → ℂ) {r : ℕ → ℕ → ℂ → ℂ} {U : Set ℂ}
    (hr : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → DifferentiableOn ℂ (r m n) U) :
    DifferentiableOn ℂ (RemR M N a b r) U := by
  have h : RemR M N a b r = fun s => ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * ((m * n : ℕ) : ℂ) ^ (s - 1/2) * r m n s := rfl
  rw [h]
  refine DifferentiableOn.fun_sum (fun m hm => DifferentiableOn.fun_sum (fun n hn => ?_))
  have hmn : ((m * n : ℕ) : ℂ) ≠ 0 := by
    have := mem_Icc_one hm
    have := mem_Icc_one hn
    exact_mod_cast Nat.mul_ne_zero (by omega) (by omega)
  refine DifferentiableOn.mul ?_ (hr m n (mem_Icc_one hm) (mem_Icc_one hn))
  refine DifferentiableOn.mul (differentiableOn_const _) ?_
  intro s _
  exact (DifferentiableAt.const_cpow (differentiableAt_id.sub_const _)
    (Or.inl hmn)).differentiableWithinAt

/-- Claim 2.1, general domain form: `F*` is holomorphic wherever `RemR` is, inside `Re s > 1/2`. -/
theorem differentiableOn_Fstar_of (M N : ℕ) (a b : ℕ → ℂ) (r : ℕ → ℕ → ℂ → ℂ) {U : Set ℂ}
    (hU : ∀ s ∈ U, 1/2 < s.re) (hR : DifferentiableOn ℂ (RemR M N a b r) U) :
    DifferentiableOn ℂ (Fstar M N a b r) U := by
  intro s hs
  have hs' := hU s hs
  have h0 : 0 < s.re := by linarith
  have hAi : DifferentiableAt ℂ (fun s => (DISoft.A s)⁻¹) s :=
    (DISoft.A_differentiableAt h0).inv (DISoft.A_ne_zero h0)
  have hV : DifferentiableAt ℂ (Hp N b) (conj s) :=
    differentiableAt_Hp N b (by rw [Complex.conj_re]; linarith)
  have hIn : DifferentiableAt ℂ
      (fun s => ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ) s :=
    differentiableAt_inner_conj hV (differentiableAt_resUv M a hs')
  have hc : DifferentiableAt ℂ (fun s : ℂ => 4 * (Real.pi : ℂ) * s) s := by fun_prop
  have hMain : DifferentiableAt ℂ
      (fun s : ℂ => 4 * (Real.pi : ℂ) * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ) s :=
    hc.mul hIn
  have hD : DifferentiableAt ℂ (Diag M N a b) s := differentiableAt_Diag M N a b (by linarith)
  have e : Fstar M N a b r = fun s => (DISoft.A s)⁻¹ *
      (4 * Real.pi * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ
        - Diag M N a b s - RemR M N a b r s) := rfl
  rw [e]
  exact hAi.differentiableWithinAt.mul
    ((hMain.differentiableWithinAt.sub hD.differentiableWithinAt).sub (hR s hs))

/-- **Claim 2.1**: `F*` is holomorphic on the strip `1/2 < Re s < 2`. -/
theorem differentiableOn_Fstar (M N : ℕ) (a b : ℕ → ℂ) (r : ℕ → ℕ → ℂ → ℂ)
    (hR : DifferentiableOn ℂ (RemR M N a b r) {s : ℂ | 1/2 < s.re ∧ s.re < 2}) :
    DifferentiableOn ℂ (Fstar M N a b r) {s : ℂ | 1/2 < s.re ∧ s.re < 2} :=
  differentiableOn_Fstar_of M N a b r (fun _ hs => hs.1) hR

/-! ## 5. The concrete remainder of `Remainder.lean` -/

/-- The concrete remainder `r m n s = ∑' c, S(m,n;c+1) (c+1)^(-2s) D_s(mn/(c+1)^2)`. -/
noncomputable def rKl (m n : ℕ) (s : ℂ) : ℂ :=
  ∑' c : ℕ, klT m n (c + 1) * ((c + 1 : ℕ) : ℂ) ^ (-2 * s) *
    Dker s ((m * n : ℕ) / ((c + 1 : ℕ) : ℝ) ^ 2)

theorem RemR_rKl (M N : ℕ) (a b : ℕ → ℂ) : RemR M N a b rKl = Rem M N a b := rfl

theorem differentiableOn_RemR_rKl (M N : ℕ) (a b : ℕ → ℂ) :
    DifferentiableOn ℂ (RemR M N a b rKl) {s : ℂ | 1/2 < s.re} := by
  rw [RemR_rKl]
  exact differentiableOn_Rem M N a b

/-- Claim 2.1 for the concrete remainder: no hypothesis left. -/
theorem differentiableOn_Fstar_rKl (M N : ℕ) (a b : ℕ → ℂ) :
    DifferentiableOn ℂ (Fstar M N a b rKl) {s : ℂ | 1/2 < s.re ∧ s.re < 2} :=
  differentiableOn_Fstar M N a b rKl
    ((differentiableOn_RemR_rKl M N a b).mono (fun _ hs => hs.1))

/-! ## 6. Growth on the strip -/

theorem idt_norm_res_le {s : ℂ} {δ : ℝ} (hδ : 0 < δ) (h1 : 1/2 + δ ≤ s.re) :
    ‖res Tc (lam s)‖ ≤ 1 / δ ^ 2 := by
  have hσ : 1/2 < s.re := by linarith
  have hz : lam s ∈ slit (1/4) := lam_mem_slit (by intro h; linarith)
  have hd : (s.re - 1/2) ^ 2 ≤ slitDist (1/4) (lam s) := sq_le_slitDist_lam hσ
  have hδs : δ ^ 2 ≤ (s.re - 1/2) ^ 2 := pow_le_pow_left₀ hδ.le (by linarith) 2
  exact (norm_res_Tc_le hz).trans (one_div_le_one_div_of_le (by positivity) (hδs.trans hd))

/-- Growth of `F*` on `1/2 + δ ≤ Re s ≤ 3/2`, given a linear bound for the remainder sum. -/
theorem norm_Fstar_le (M N : ℕ) (a b : ℕ → ℂ) (r : ℕ → ℕ → ℂ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hR : ∃ CR : ℝ, ∀ s : ℂ, 1/2 + δ ≤ s.re → s.re ≤ 3/2 →
      ‖RemR M N a b r s‖ ≤ CR * (1 + |s.im|)) :
    ∃ C : ℝ, ∀ s : ℂ, 1/2 + δ ≤ s.re → s.re ≤ 3/2 →
      ‖Fstar M N a b r s‖ ≤ C * (1 + |s.im|) ^ (3/2 : ℝ) := by
  obtain ⟨CR, hCR⟩ := hR
  obtain ⟨CA, hCA0, hCA⟩ := DISoft.A_inv_bound_sqrt
  obtain ⟨KU, hKU0, hKU⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 5/2 →
      ‖Uv M a s‖ ≤ K :=
    ⟨_, mul_nonneg (Real.sqrt_nonneg _) (idt_l2n_nonneg M a),
      fun s h1 h2 => norm_Uv_le' M a (κ := 1/2) (by norm_num) le_rfl h1 h2⟩
  obtain ⟨KH, hKH0, hKH⟩ : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, -1/2 ≤ s.re → s.re ≤ 3/2 →
      ‖Hp N b s‖ ≤ K :=
    ⟨_, mul_nonneg (Real.sqrt_nonneg _) (idt_l2n_nonneg N b),
      fun s h1 h2 => norm_Hp_le' N b (κ := 1/2) (by norm_num) le_rfl h1 h2⟩
  obtain ⟨D0, hD00, hD0⟩ : ∃ D : ℝ, 0 ≤ D ∧ ‖∑ n ∈ Finset.Icc 1 (min M N), a n * b n‖ ≤ D :=
    ⟨_, norm_nonneg _, le_rfl⟩
  refine ⟨CA * (6 * Real.pi * (KH * (1 / δ ^ 2 * KU)) + 24 * D0 + |CR|), fun s h1 h2 => ?_⟩
  have hX1 : 1 ≤ 1 + |s.im| := by have := abs_nonneg s.im; linarith
  have hA : ‖(DISoft.A s)⁻¹‖ ≤ CA * (1 + |s.im|) ^ (1/2 : ℝ) :=
    hCA s (by linarith) (by linarith)
  have hU : ‖Uv M a s‖ ≤ KU := hKU s (by linarith) (by linarith)
  have hH : ‖Hp N b (conj s)‖ ≤ KH :=
    hKH (conj s) (by rw [Complex.conj_re]; linarith) (by rw [Complex.conj_re]; linarith)
  have hRU : ‖res Tc (lam s) (Uv M a s)‖ ≤ 1 / δ ^ 2 * KU :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (idt_norm_res_le hδ h1) hU (norm_nonneg _) (by positivity))
  have hIn : ‖⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ‖ ≤ KH * (1 / δ ^ 2 * KU) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hH hRU (norm_nonneg _) hKH0)
  have hsn : ‖s‖ ≤ 3/2 * (1 + |s.im|) := by
    have h3 := Complex.norm_le_abs_re_add_abs_im s
    have hre : |s.re| ≤ 3/2 := abs_le.2 ⟨by linarith, h2⟩
    have := abs_nonneg s.im
    linarith
  have h4 : ‖4 * (Real.pi : ℂ) * s‖ ≤ 6 * Real.pi * (1 + |s.im|) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have h4n : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4n]
    have := mul_le_mul_of_nonneg_left hsn (by positivity : (0:ℝ) ≤ 4 * Real.pi)
    linarith
  have hDg : ‖Diag M N a b s‖ ≤ 24 * D0 := by
    unfold Diag
    rw [norm_mul, show (-2 * s - 1) = (-(2 * s) - 1) by ring]
    exact mul_le_mul (DISoft.diag_factor_bound s (by linarith) (by linarith)) hD0 (norm_nonneg _)
      (by norm_num)
  have hRm : ‖RemR M N a b r s‖ ≤ |CR| * (1 + |s.im|) :=
    (hCR s h1 h2).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have hm : ‖4 * (Real.pi : ℂ) * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ‖
      ≤ 6 * Real.pi * (1 + |s.im|) * (KH * (1 / δ ^ 2 * KU)) := by
    rw [norm_mul]
    exact mul_le_mul h4 hIn (norm_nonneg _) (by positivity)
  have hQ : ‖4 * (Real.pi : ℂ) * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ
        - Diag M N a b s - RemR M N a b r s‖
      ≤ (1 + |s.im|) * (6 * Real.pi * (KH * (1 / δ ^ 2 * KU)) + 24 * D0 + |CR|) := by
    have hle := norm_sub_le_of_le (norm_sub_le_of_le hm hDg) hRm
    have hP : 0 ≤ (1 + |s.im| - 1) * D0 := mul_nonneg (by linarith) hD00
    nlinarith
  have e : Fstar M N a b r s = (DISoft.A s)⁻¹ *
      (4 * Real.pi * s * ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ
        - Diag M N a b s - RemR M N a b r s) := rfl
  have hXp : (1 + |s.im|) ^ (3/2 : ℝ) = (1 + |s.im|) ^ (1/2 : ℝ) * (1 + |s.im|) := by
    rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
  rw [e, norm_mul, hXp]
  calc ‖(DISoft.A s)⁻¹‖ * ‖4 * (Real.pi : ℂ) * s *
          ⟪Hp N b (conj s), res Tc (lam s) (Uv M a s)⟫_ℂ - Diag M N a b s - RemR M N a b r s‖
      ≤ (CA * (1 + |s.im|) ^ (1/2 : ℝ)) *
          ((1 + |s.im|) * (6 * Real.pi * (KH * (1 / δ ^ 2 * KU)) + 24 * D0 + |CR|)) :=
        mul_le_mul hA hQ (norm_nonneg _)
          (mul_nonneg hCA0 (Real.rpow_nonneg (by linarith) _))
    _ = _ := by ring

end DISoft.SR
