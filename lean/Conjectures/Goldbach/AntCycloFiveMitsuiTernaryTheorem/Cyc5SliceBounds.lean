import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Arithmetic
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Torus
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Shared
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Vaughan
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Spacing

/-!
# 4D Lattice-Slice Exponential Sum Bounds and Adjugate Frequency Lemma

Proves:
* Order-convex 1D slice extraction on `Finset.Icc (-M) M`
* 4D coordinate-box slice bound `min_norm_sum_e4_slice_le` for unweighted sums
* 1D Abel summation by parts and weighted `log N(m)` slice bound `min_norm_sum_log_e4_slice_le`
* Coordinate containment of `vaughan_multSet z d` in `min_box4`
* Algebraic adjugate frequency lower bound `min_adjugate_freq_lower`.
-/

namespace Cyc5Mitsui

open Complex Real Finset

/-! ### Section 1: Standard Basis, Linear Frequencies, and Coordinate Box -/

/-- Standard ℤ-basis `{1, ζ, ζ², ζ³}` of `Cyc5`. -/
def min_basis (r : Fin 4) : Cyc5 :=
  match r with
  | 0 => 1
  | 1 => Cyc5.zeta
  | 2 => Cyc5.zeta ^ 2
  | 3 => Cyc5.zeta ^ 3

/-- Extract the `r`-th coordinate of `x : Cyc5`. -/
def min_coordCyc5 (r : Fin 4) (x : Cyc5) : ℤ :=
  match r with
  | 0 => x.c0
  | 1 => x.c1
  | 2 => x.c2
  | 3 => x.c3

lemma min_norm_emb1_basis (r : Fin 4) : ‖emb1 (min_basis r)‖ = 1 := by
  fin_cases r <;> simp [min_basis, emb1_zeta, norm_z1]

lemma min_norm_emb2_basis (r : Fin 4) : ‖emb2 (min_basis r)‖ = 1 := by
  fin_cases r <;> simp [min_basis, emb2_zeta, norm_z2]

/-- Linear pairing `⟨t, x⟩ = t0*x.c0 + t1*x.c1 + t2*x.c2 + t3*x.c3`. -/
def min_dot4 (t0 t1 t2 t3 : ℝ) (x : Cyc5) : ℝ :=
  t0 * (x.c0 : ℝ) + t1 * (x.c1 : ℝ) + t2 * (x.c2 : ℝ) + t3 * (x.c3 : ℝ)

lemma min_e4_eq_e1_dot4 (t0 t1 t2 t3 : ℝ) (x : Cyc5) :
    e4 t0 t1 t2 t3 x = e1 (min_dot4 t0 t1 t2 t3 x) := rfl

lemma min_dot4_add (t0 t1 t2 t3 : ℝ) (x y : Cyc5) :
    min_dot4 t0 t1 t2 t3 (x + y) = min_dot4 t0 t1 t2 t3 x + min_dot4 t0 t1 t2 t3 y := by
  simp only [min_dot4, Cyc5.add_c0, Cyc5.add_c1, Cyc5.add_c2, Cyc5.add_c3, Int.cast_add]
  ring

lemma min_dot4_zsmul (t0 t1 t2 t3 : ℝ) (k : ℤ) (x : Cyc5) :
    min_dot4 t0 t1 t2 t3 (k • x) = (k : ℝ) * min_dot4 t0 t1 t2 t3 x := by
  simp only [min_dot4, Cyc5.zsmul_c0, Cyc5.zsmul_c1, Cyc5.zsmul_c2, Cyc5.zsmul_c3, Int.cast_mul]
  ring

lemma min_dot4_basis (t0 t1 t2 t3 : ℝ) (r : Fin 4) :
    min_dot4 t0 t1 t2 t3 (min_basis r) = min_coord4 r t0 t1 t2 t3 := by
  fin_cases r
  · simp [min_dot4, min_basis, min_coord4]
  · simp [min_dot4, min_basis, min_coord4, Cyc5.zeta]
  · simp only [min_dot4, min_basis, min_coord4, Cyc5.zeta_pow_two]; norm_num
  · simp only [min_dot4, min_basis, min_coord4, Cyc5.zeta_pow_three]; norm_num

/-- Frequency of coordinate `r` under multiplication by `w`: `u_r(w, t) = ⟨t, w * b_r⟩`. -/
def min_freq (t0 t1 t2 t3 : ℝ) (w : Cyc5) (r : Fin 4) : ℝ :=
  min_dot4 t0 t1 t2 t3 (w * min_basis r)

lemma min_freq_zero (t0 t1 t2 t3 : ℝ) (w : Cyc5) :
    min_freq t0 t1 t2 t3 w 0 = min_dot4 t0 t1 t2 t3 w := by
  simp [min_freq, min_basis]

lemma min_e4_mul_line (t0 t1 t2 t3 : ℝ) (w base : Cyc5) (r : Fin 4) (k : ℤ) :
    e4 t0 t1 t2 t3 (w * (base + k • min_basis r)) =
      e4 t0 t1 t2 t3 (w * base) * e1 ((k : ℝ) * min_freq t0 t1 t2 t3 w r) := by
  have hmul : w * (base + k • min_basis r) = w * base + k • (w * min_basis r) := by
    rw [mul_add, zsmul_eq_mul, zsmul_eq_mul]; ring
  rw [hmul, e4_add]
  simp only [min_e4_eq_e1_dot4, min_dot4_zsmul]
  rfl

/-- Symmetric 4D cube `[-M, M]^4` in `Cyc5`. -/
def min_box4 (M : ℕ) : Finset Cyc5 :=
  rectBox4 (-(M : ℤ)) (M : ℤ) (-(M : ℤ)) (M : ℤ) (-(M : ℤ)) (M : ℤ) (-(M : ℤ)) (M : ℤ)

lemma min_mem_box4 {M : ℕ} {x : Cyc5} :
    x ∈ min_box4 M ↔
      -(M : ℤ) ≤ x.c0 ∧ x.c0 ≤ (M : ℤ) ∧ -(M : ℤ) ≤ x.c1 ∧ x.c1 ≤ (M : ℤ) ∧
      -(M : ℤ) ≤ x.c2 ∧ x.c2 ≤ (M : ℤ) ∧ -(M : ℤ) ≤ x.c3 ∧ x.c3 ≤ (M : ℤ) :=
  mem_rectBox4

lemma min_card_box4 (M : ℕ) : (min_box4 M).card = (2 * M + 1) ^ 4 := by
  unfold min_box4 rectBox4
  rw [Finset.card_image_of_injective]
  · simp only [Finset.card_product, Int.card_Icc]
    have h : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [h]; ring
  · rintro ⟨⟨⟨a0, a1⟩, a2⟩, a3⟩ ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ h
    simp only [Cyc5.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Base point with `r`-th coordinate zero and remaining 3 coordinates `a, b, c`. -/
def min_sliceBase (r : Fin 4) (a b c : ℤ) : Cyc5 :=
  match r with
  | 0 => ⟨0, a, b, c⟩
  | 1 => ⟨a, 0, b, c⟩
  | 2 => ⟨a, b, 0, c⟩
  | 3 => ⟨a, b, c, 0⟩

lemma min_sliceBase_add_smul (r : Fin 4) (a b c k : ℤ) :
    min_sliceBase r a b c + k • min_basis r =
      match r with
      | 0 => ⟨k, a, b, c⟩
      | 1 => ⟨a, k, b, c⟩
      | 2 => ⟨a, b, k, c⟩
      | 3 => ⟨a, b, c, k⟩ := by
  fin_cases r
  · apply Cyc5.ext <;> simp [min_sliceBase, min_basis, Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3]
  · apply Cyc5.ext <;> simp [min_sliceBase, min_basis, Cyc5.zeta, Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3]
  · simp only [min_sliceBase, min_basis, Cyc5.zeta_pow_two]
    apply Cyc5.ext <;> simp [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3]
  · simp only [min_sliceBase, min_basis, Cyc5.zeta_pow_three]
    apply Cyc5.ext <;> simp [Cyc5.mul_c0, Cyc5.mul_c1, Cyc5.mul_c2, Cyc5.mul_c3]

lemma min_sum_box4_slice (M : ℕ) (r : Fin 4) {α : Type*} [AddCommMonoid α] (g : Cyc5 → α) :
    ∑ m ∈ min_box4 M, g m =
      ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
            Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          g (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r) := by
  have hprod : ∑ q ∈ ((Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
        Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ),
        g (min_sliceBase r q.1.1.1 q.1.1.2 q.1.2 + q.2 • min_basis r) =
      ∑ p ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
        Finset.Icc (-(M : ℤ)) (M : ℤ),
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        g (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r) := by
    rw [Finset.sum_product]
  rw [← hprod]
  refine Finset.sum_bij'
    (fun m _ => match r with
      | 0 => (((m.c1, m.c2), m.c3), m.c0)
      | 1 => (((m.c0, m.c2), m.c3), m.c1)
      | 2 => (((m.c0, m.c1), m.c3), m.c2)
      | 3 => (((m.c0, m.c1), m.c2), m.c3))
    (fun q _ => min_sliceBase r q.1.1.1 q.1.1.2 q.1.2 + q.2 • min_basis r)
    ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [min_mem_box4] at hm
    fin_cases r <;> simp only [Finset.mem_product, Finset.mem_Icc] <;> tauto
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_Icc] at hq
    rw [min_sliceBase_add_smul, min_mem_box4]
    fin_cases r <;> dsimp only <;> tauto
  · intro m _
    rw [min_sliceBase_add_smul]
    fin_cases r <;> (apply Cyc5.ext <;> rfl)
  · intro q _
    rw [min_sliceBase_add_smul]
    fin_cases r <;> rfl
  · intro m _
    congr 1
    rw [min_sliceBase_add_smul]
    fin_cases r <;> (apply Cyc5.ext <;> rfl)

/-! ### Section 2: Order-Convexity and 4D Lattice-Slice Exponential Sum Bound -/

/-- Any order-convex finite subset of `Icc (-M) M` is either empty or an interval `Icc L R`. -/
lemma min_convex_subset_Icc {M : ℕ} {S : Finset ℤ}
    (hsub : S ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hconv : ∀ a b c : ℤ, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S) :
    S = ∅ ∨ ∃ L R : ℤ, -(M : ℤ) ≤ L ∧ L ≤ R ∧ R ≤ (M : ℤ) ∧ S = Finset.Icc L R := by
  by_cases hne : S.Nonempty
  · right
    let L := S.min' hne
    let R := S.max' hne
    have hL : L ∈ S := Finset.min'_mem S hne
    have hR : R ∈ S := Finset.max'_mem S hne
    have hL_Icc := Finset.mem_Icc.mp (hsub hL)
    have hR_Icc := Finset.mem_Icc.mp (hsub hR)
    refine ⟨L, R, hL_Icc.1, Finset.min'_le S R hR, hR_Icc.2, ?_⟩
    ext k
    rw [Finset.mem_Icc]
    exact ⟨fun hk => ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩,
           fun hk => hconv L k R hL hR hk.1 hk.2⟩
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp hne

/-- Linear-inequality membership `w * (base + k • dir) ∈ primeBox z` is order-convex in `k`. -/
lemma min_primeBox_line_convex (z w base dir : Cyc5) :
    ∀ a b c : ℤ,
      w * (base + a • dir) ∈ primeBox z →
      w * (base + c • dir) ∈ primeBox z →
      a ≤ b → b ≤ c →
      w * (base + b • dir) ∈ primeBox z := by
  have hlin : ∀ (A B lo hi a b c : ℤ),
      lo ≤ A * a + B → A * a + B ≤ hi →
      lo ≤ A * c + B → A * c + B ≤ hi →
      a ≤ b → b ≤ c →
      lo ≤ A * b + B ∧ A * b + B ≤ hi := by
    intro A B lo hi a b c hla hua hlc huc hab hbc
    rcases le_total 0 A with hA | hA
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  have hcoord : ∀ k : ℤ,
      (w * (base + k • dir)).c0 = (w * dir).c0 * k + (w * base).c0 ∧
      (w * (base + k • dir)).c1 = (w * dir).c1 * k + (w * base).c1 ∧
      (w * (base + k • dir)).c2 = (w * dir).c2 * k + (w * base).c2 ∧
      (w * (base + k • dir)).c3 = (w * dir).c3 * k + (w * base).c3 := by
    intro k
    have hmul : w * (base + k • dir) = w * base + k • (w * dir) := by
      rw [mul_add, zsmul_eq_mul, zsmul_eq_mul]; ring
    rw [hmul]
    simp only [Cyc5.add_c0, Cyc5.add_c1, Cyc5.add_c2, Cyc5.add_c3,
      Cyc5.zsmul_c0, Cyc5.zsmul_c1, Cyc5.zsmul_c2, Cyc5.zsmul_c3]
    exact ⟨by ring, by ring, by ring, by ring⟩
  intro a b c ha hc hab hbc
  rw [mem_primeBox] at ha hc ⊢
  have hca := hcoord a
  have hcb := hcoord b
  have hcc := hcoord c
  rw [hca.1, hca.2.1, hca.2.2.1, hca.2.2.2] at ha
  rw [hcc.1, hcc.2.1, hcc.2.2.1, hcc.2.2.2] at hc
  rw [hcb.1, hcb.2.1, hcb.2.2.1, hcb.2.2.2]
  have h0 := hlin (w * dir).c0 (w * base).c0 _ _ a b c ha.1 ha.2.1 hc.1 hc.2.1 hab hbc
  have h1 := hlin (w * dir).c1 (w * base).c1 _ _ a b c ha.2.2.1 ha.2.2.2.1 hc.2.2.1 hc.2.2.2.1 hab hbc
  have h2 := hlin (w * dir).c2 (w * base).c2 _ _ a b c ha.2.2.2.2.1 ha.2.2.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hab hbc
  have h3 := hlin (w * dir).c3 (w * base).c3 _ _ a b c ha.2.2.2.2.2.2.1 ha.2.2.2.2.2.2.2 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2 hab hbc
  exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

/-- Master 4D lattice-slice exponential sum bound for any order-convex filter on `min_box4 M`. -/
theorem min_norm_sum_e4_slice_le (M : ℕ) (r : Fin 4) (w : Cyc5) (t0 t1 t2 t3 : ℝ)
    (P : Cyc5 → Prop) [DecidablePred P]
    (hconv : ∀ (base : Cyc5) (a b c : ℤ),
      P (base + a • min_basis r) → P (base + c • min_basis r) → a ≤ b → b ≤ c →
      P (base + b • min_basis r)) :
    ‖∑ m ∈ (min_box4 M).filter P, e4 t0 t1 t2 t3 (w * m)‖ ≤
      ((2 * M + 1 : ℕ) : ℝ) ^ 3 *
        min_geoBound ((2 * M + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 w r) := by
  rw [Finset.sum_filter, min_sum_box4_slice M r]
  let I3 := (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
            Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcardI : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]; omega
  have hcardI3 : I3.card = (2 * M + 1) ^ 3 := by
    simp only [I3, Finset.card_product, hcardI]; ring
  have hslice : ∀ p ∈ I3,
      ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if P (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r)
        then e4 t0 t1 t2 t3 (w * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r))
        else 0‖ ≤
      min_geoBound ((2 * M + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 w r) := by
    intro p _
    let base := min_sliceBase r p.1.1 p.1.2 p.2
    let S := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => P (base + k • min_basis r))
    rw [← Finset.sum_filter]
    change ‖∑ k ∈ S, e4 t0 t1 t2 t3 (w * (base + k • min_basis r))‖ ≤ _
    have hS_conv : ∀ a b c : ℤ, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S := by
      intro a b c ha hc hab hbc
      rw [Finset.mem_filter, Finset.mem_Icc] at ha hc ⊢
      exact ⟨⟨ha.1.1.trans hab, hbc.trans hc.1.2⟩, hconv base a b c ha.2 hc.2 hab hbc⟩
    rcases min_convex_subset_Icc (S := S) (Finset.filter_subset _ _) hS_conv with hEmpty | ⟨L, R, hLM, _, hRM, hEq⟩
    · rw [hEmpty, Finset.sum_empty, norm_zero]
      exact min_geoBound_nonneg (Nat.cast_nonneg _) _
    · rw [hEq]
      simp_rw [min_e4_mul_line, ← Finset.mul_sum]
      rw [norm_mul, norm_e4, one_mul]
      have hcard_le : ((Finset.Icc L R).card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by
        have hsub : Finset.Icc L R ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) :=
          Finset.Icc_subset_Icc hLM hRM
        have hc := Finset.card_le_card hsub
        rw [hcardI] at hc
        exact_mod_cast hc
      exact (min_norm_sum_e1_Icc_le L R _).trans (min_geoBound_mono hcard_le _)
  calc ‖∑ p ∈ I3, ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if P (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r)
          then e4 t0 t1 t2 t3 (w * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r))
          else 0‖
      ≤ ∑ p ∈ I3, ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if P (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r)
          then e4 t0 t1 t2 t3 (w * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r))
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ I3, min_geoBound ((2 * M + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 w r) :=
        Finset.sum_le_sum hslice
    _ = ((2 * M + 1 : ℕ) : ℝ) ^ 3 *
          min_geoBound ((2 * M + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 w r) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardI3]; push_cast; rfl

/-! ### Section 3: Multiplier Box Containment and Type Ia Weighted Slice Bound -/

/-- Radius `⌈3 * (N / N(d))^(1/4)⌉` containing all `m` with `d * m ∈ primeBox z`. -/
noncomputable def min_multRadius (z d : Cyc5) : ℕ :=
  Nat.ceil (3 * ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ))

lemma min_emb_bounds_of_mem_multSet {z d m : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hd : IsPrimary d) (hm : m ∈ vaughan_multSet z d) :
    (1 / 10 : ℝ) * ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) ≤ ‖emb1 m‖ ∧
    ‖emb1 m‖ ≤ ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) ∧
    (1 / 20 : ℝ) * ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) ≤ ‖emb2 m‖ ∧
    ‖emb2 m‖ ≤ phi * ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) := by
  have hdm : d * m ∈ primeBox z := (vaughan_mem_multSet hd.1).mp hm
  have hb := emb_bounds_of_mem_primeBox hz hN hdm
  have hd1 := emb1_bounds_of_isPrimary hd
  have hd2 := emb2_bounds_of_isPrimary hd
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hdpos : (0 : ℝ) < (cyc5Norm d : ℝ) := by exact_mod_cast cyc5Norm_pos hd.1
  have hdiv_rpow : ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ) =
      (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) / (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) :=
    Real.div_rpow hNpos.le hdpos.le _
  have hd4pos : 0 < (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hdpos _
  have h1mul : ‖emb1 d‖ * ‖emb1 m‖ = ‖emb1 (d * m)‖ := by rw [map_mul, norm_mul]
  have h2mul : ‖emb2 d‖ * ‖emb2 m‖ = ‖emb2 (d * m)‖ := by rw [map_mul, norm_mul]
  have h1d_pos : 0 < ‖emb1 d‖ := norm_pos_iff.mpr (emb1_ne_zero hd.1)
  have h2d_pos : 0 < ‖emb2 d‖ := norm_pos_iff.mpr (emb2_ne_zero hd.1)
  rw [hdiv_rpow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hphi_lt : phi < 10 / 6 := by linarith [phi_bounds.2]
    have h1 : (1 / 6 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ phi * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb1 m‖ := by
      calc (1 / 6 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ ‖emb1 (d * m)‖ := hb.1
        _ = ‖emb1 d‖ * ‖emb1 m‖ := h1mul.symm
        _ ≤ (phi * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ)) * ‖emb1 m‖ :=
          mul_le_mul_of_nonneg_right hd1.2.le (norm_nonneg _)
    have h2 : (1 / 10 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb1 m‖ := by
      have hphi_mul : phi * ((cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb1 m‖) ≤
          (10 / 6 : ℝ) * ((cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb1 m‖) :=
        mul_le_mul_of_nonneg_right hphi_lt.le (by positivity)
      linarith
    rw [mul_div_assoc', div_le_iff₀ hd4pos]; linarith
  · rw [le_div_iff₀ hd4pos]
    calc ‖emb1 m‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) ≤ ‖emb1 m‖ * ‖emb1 d‖ :=
          mul_le_mul_of_nonneg_left hd1.1 (norm_nonneg _)
      _ = ‖emb1 (d * m)‖ := by rw [mul_comm, h1mul]
      _ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := hb.2.1
  · rw [mul_div_assoc', div_le_iff₀ hd4pos]
    calc (1 / 20 : ℝ) * (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) ≤ ‖emb2 (d * m)‖ := hb.2.2.1
      _ = ‖emb2 d‖ * ‖emb2 m‖ := h2mul.symm
      _ ≤ (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb2 m‖ :=
          mul_le_mul_of_nonneg_right hd2.2 (norm_nonneg _)
      _ = ‖emb2 m‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) := by ring
  · rw [mul_div_assoc', le_div_iff₀ hd4pos]
    have h1 : (phi⁻¹ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ)) * ‖emb2 m‖ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := by
      calc (phi⁻¹ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ)) * ‖emb2 m‖ ≤ ‖emb2 d‖ * ‖emb2 m‖ :=
            mul_le_mul_of_nonneg_right hd2.1.le (norm_nonneg _)
        _ = ‖emb2 (d * m)‖ := h2mul
        _ ≤ (cyc5Norm z : ℝ) ^ (1 / 4 : ℝ) := hb.2.2.2
    have hmul := mul_le_mul_of_nonneg_left h1 phi_pos.le
    have hcancel : phi * (phi⁻¹ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb2 m‖) =
        ‖emb2 m‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) := by
      have : phi * phi⁻¹ = 1 := mul_inv_cancel₀ phi_pos.ne'
      calc phi * (phi⁻¹ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb2 m‖)
          = (phi * phi⁻¹) * (‖emb2 m‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = ‖emb2 m‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) := by rw [this, one_mul]
    rw [hcancel] at hmul; exact hmul

lemma min_multSet_eq_filter_box4 {z d : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hd : IsPrimary d) :
    vaughan_multSet z d = (min_box4 (min_multRadius z d)).filter (fun m => d * m ∈ primeBox z) := by
  ext m
  rw [vaughan_mem_multSet hd.1, Finset.mem_filter, min_mem_box4]
  constructor
  · intro hdm
    refine ⟨?_, hdm⟩
    have hb := min_emb_bounds_of_mem_multSet hz hN hd ((vaughan_mem_multSet hd.1).mpr hdm)
    set R := ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ)
    have hR : 0 ≤ R := by positivity
    have hphi2 : phi ^ 2 < 2.63 := by rw [phi_sq]; linarith [phi_bounds.2]
    have hsum : ‖emb1 m‖ ^ 2 + ‖emb2 m‖ ^ 2 ≤ 4 * R ^ 2 := by
      have h1 : ‖emb1 m‖ ^ 2 ≤ R ^ 2 := by nlinarith [hb.2.1, norm_nonneg (emb1 m)]
      have h2 : ‖emb2 m‖ ^ 2 ≤ phi ^ 2 * R ^ 2 := by nlinarith [hb.2.2.2, norm_nonneg (emb2 m), phi_pos]
      nlinarith
    have hsq := coord_sq_sum_le_two_normSq_sum m
    have h9 : (m.c0 : ℝ) ^ 2 + (m.c1 : ℝ) ^ 2 + (m.c2 : ℝ) ^ 2 + (m.c3 : ℝ) ^ 2 ≤ (3 * R) ^ 2 := by
      nlinarith
    have hleB : 3 * R ≤ (min_multRadius z d : ℝ) := Nat.le_ceil _
    have hc : ∀ c : ℤ, (c : ℝ) ^ 2 ≤ (3 * R) ^ 2 → -(min_multRadius z d : ℤ) ≤ c ∧ c ≤ (min_multRadius z d : ℤ) := by
      intro c hcsq
      have habs : |(c : ℝ)| ≤ (min_multRadius z d : ℝ) :=
        (abs_le_of_sq_le_sq hcsq (by positivity)).trans hleB
      have h1 := (abs_le.mp habs).1
      have h2 := (abs_le.mp habs).2
      exact ⟨by exact_mod_cast (show ((-(min_multRadius z d : ℤ) : ℤ) : ℝ) ≤ (c : ℝ) by simpa using h1),
             by exact_mod_cast h2⟩
    have hc0 := hc m.c0 (by nlinarith [sq_nonneg (m.c1 : ℝ), sq_nonneg (m.c2 : ℝ), sq_nonneg (m.c3 : ℝ)])
    have hc1 := hc m.c1 (by nlinarith [sq_nonneg (m.c0 : ℝ), sq_nonneg (m.c2 : ℝ), sq_nonneg (m.c3 : ℝ)])
    have hc2 := hc m.c2 (by nlinarith [sq_nonneg (m.c0 : ℝ), sq_nonneg (m.c1 : ℝ), sq_nonneg (m.c3 : ℝ)])
    have hc3 := hc m.c3 (by nlinarith [sq_nonneg (m.c0 : ℝ), sq_nonneg (m.c1 : ℝ), sq_nonneg (m.c2 : ℝ)])
    exact ⟨hc0.1, hc0.2, hc1.1, hc1.2, hc2.1, hc2.2, hc3.1, hc3.2⟩
  · exact fun h => h.2

/-- Unweighted Type Ib inner-sum bound over `vaughan_multSet z d`. -/
theorem min_norm_sum_multSet_le {z d : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hd : IsPrimary d) (r : Fin 4) (t0 t1 t2 t3 : ℝ) :
    ‖∑ m ∈ vaughan_multSet z d, e4 t0 t1 t2 t3 (d * m)‖ ≤
      ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ^ 3 *
        min_geoBound ((2 * min_multRadius z d + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 d r) := by
  rw [min_multSet_eq_filter_box4 hz hN hd]
  exact min_norm_sum_e4_slice_le (min_multRadius z d) r d t0 t1 t2 t3
    (fun m => d * m ∈ primeBox z)
    (fun base a b c ha hc hab hbc => min_primeBox_line_convex z d base (min_basis r) a b c ha hc hab hbc)

/-- 1D Abel summation by parts bound for weighted exponential sums over `Icc L R`. -/
lemma min_abel_sum_e1_Icc_le (L R : ℤ) (hLR : L ≤ R) (u : ℝ) (f : ℤ → ℝ)
    {H : ℝ} (hH : ((Finset.Icc L R).card : ℝ) ≤ H) :
    ‖∑ k ∈ Finset.Icc L R, (f k : ℂ) * e1 ((k : ℝ) * u)‖ ≤
      (|f R| + ∑ k ∈ Finset.Ico L R, |f (k + 1) - f k|) * min_geoBound H u := by
  let S : ℤ → ℂ := fun k => ∑ j ∈ Finset.Icc L k, e1 ((j : ℝ) * u)
  -- Exact Abel summation identity by induction on (R - L).toNat
  have hident : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc L (L + (n : ℤ)), (f k : ℂ) * e1 ((k : ℝ) * u) =
      (f (L + (n : ℤ)) : ℂ) * S (L + (n : ℤ)) -
      ∑ k ∈ Finset.Ico L (L + (n : ℤ)), ((f (k + 1) - f k : ℝ) : ℂ) * S k := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton,
        Finset.Ico_self, Finset.sum_empty, sub_zero, S]
    | succ m ih =>
      have hIcc_succ : Finset.Icc L (L + ((m + 1 : ℕ) : ℤ)) =
          insert (L + ((m + 1 : ℕ) : ℤ)) (Finset.Icc L (L + (m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_Icc : L + ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc L (L + (m : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      have hIco_succ : Finset.Ico L (L + ((m + 1 : ℕ) : ℤ)) =
          insert (L + (m : ℤ)) (Finset.Ico L (L + (m : ℤ))) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot_Ico : L + (m : ℤ) ∉ Finset.Ico L (L + (m : ℤ)) := by
        simp only [Finset.mem_Ico]; omega
      have hS_succ : S (L + ((m + 1 : ℕ) : ℤ)) =
          S (L + (m : ℤ)) + e1 (((L + ((m + 1 : ℕ) : ℤ)) : ℤ) * u) := by
        simp only [S, hIcc_succ, Finset.sum_insert hnot_Icc]; ring
      have hstep_eq : L + (m : ℤ) + 1 = L + ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hIcc_succ, Finset.sum_insert hnot_Icc, ih, hIco_succ, Finset.sum_insert hnot_Ico,
        hS_succ, hstep_eq]
      push_cast; ring
  have hRL_eq : L + ((R - L).toNat : ℤ) = R := by omega
  have hsum_eq := hident (R - L).toNat
  rw [hRL_eq] at hsum_eq
  rw [hsum_eq]
  have hS_bd : ∀ k : ℤ, k ≤ R → ‖S k‖ ≤ min_geoBound H u := by
    intro k hk
    have hcard : ((Finset.Icc L k).card : ℝ) ≤ H :=
      (by exact_mod_cast Finset.card_le_card (Finset.Icc_subset_Icc_right hk) :
        ((Finset.Icc L k).card : ℝ) ≤ ((Finset.Icc L R).card : ℝ)).trans hH
    exact (min_norm_sum_e1_Icc_le L k u).trans (min_geoBound_mono hcard u)
  have h1 : ‖(f R : ℂ) * S R‖ ≤ |f R| * min_geoBound H u := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hS_bd R (le_refl R)) (abs_nonneg _)
  have h2 : ‖∑ k ∈ Finset.Ico L R, ((f (k + 1) - f k : ℝ) : ℂ) * S k‖ ≤
      (∑ k ∈ Finset.Ico L R, |f (k + 1) - f k|) * min_geoBound H u := by
    calc ‖∑ k ∈ Finset.Ico L R, ((f (k + 1) - f k : ℝ) : ℂ) * S k‖
        ≤ ∑ k ∈ Finset.Ico L R, ‖((f (k + 1) - f k : ℝ) : ℂ) * S k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Ico L R, |f (k + 1) - f k| * min_geoBound H u := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hS_bd k hk.2.le) (abs_nonneg _)
      _ = (∑ k ∈ Finset.Ico L R, |f (k + 1) - f k|) * min_geoBound H u := (Finset.sum_mul _ _ _).symm
  calc ‖(f R : ℂ) * S R - ∑ k ∈ Finset.Ico L R, ((f (k + 1) - f k : ℝ) : ℂ) * S k‖
      ≤ ‖(f R : ℂ) * S R‖ + ‖∑ k ∈ Finset.Ico L R, ((f (k + 1) - f k : ℝ) : ℂ) * S k‖ :=
        norm_sub_le _ _
    _ ≤ |f R| * min_geoBound H u + (∑ k ∈ Finset.Ico L R, |f (k + 1) - f k|) * min_geoBound H u := by
        exact add_le_add h1 h2
    _ = (|f R| + ∑ k ∈ Finset.Ico L R, |f (k + 1) - f k|) * min_geoBound H u := by ring

lemma min_abs_log_sub_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) (hdiff : |a - b| ≤ 1) :
    |Real.log a - Real.log b| ≤ 1 / c := by
  have ha0 : 0 < a := hc.trans_le ha
  have hb0 : 0 < b := hc.trans_le hb
  rw [abs_le]
  constructor
  · have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at h1
    have h2 : b / a - 1 ≤ 1 / c := by
      have : b - a ≤ 1 := by linarith [(abs_le.mp hdiff).1]
      calc b / a - 1 = (b - a) / a := by field_simp
        _ ≤ 1 / a := div_le_div_of_nonneg_right this ha0.le
        _ ≤ 1 / c := one_div_le_one_div_of_le hc ha
    linarith
  · have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    rw [Real.log_div ha0.ne' hb0.ne'] at h1
    have h2 : a / b - 1 ≤ 1 / c := by
      have : a - b ≤ 1 := (abs_le.mp hdiff).2
      calc a / b - 1 = (a - b) / b := by field_simp
        _ ≤ 1 / b := div_le_div_of_nonneg_right this hb0.le
        _ ≤ 1 / c := one_div_le_one_div_of_le hc hb
    linarith

/-- Weighted Type Ia inner-sum bound over `vaughan_multSet z d` with `log N(m)` weights. -/
theorem min_norm_sum_log_multSet_le {z d : Cyc5} (hz : IsPrimary z) (hN : 10 ^ 8 ≤ cyc5Norm z)
    (hd : IsPrimary d) (hdN : cyc5Norm d ≤ cyc5Norm z) (r : Fin 4) (t0 t1 t2 t3 : ℝ) :
    ‖∑ m ∈ vaughan_multSet z d, ((Real.log (cyc5Norm m : ℝ) : ℝ) : ℂ) * e4 t0 t1 t2 t3 (d * m)‖ ≤
      100 * Real.log (cyc5Norm z : ℝ) * ((2 * min_multRadius z d + 1 : ℕ) : ℝ) ^ 3 *
        min_geoBound ((2 * min_multRadius z d + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 d r) := by
  let M := min_multRadius z d
  rw [min_multSet_eq_filter_box4 hz hN hd, Finset.sum_filter, min_sum_box4_slice M r]
  let I3 := (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ
            Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hcardI : (Finset.Icc (-(M : ℤ)) (M : ℤ)).card = 2 * M + 1 := by
    rw [Int.card_Icc]; omega
  have hcardI3 : I3.card = (2 * M + 1) ^ 3 := by
    simp only [I3, Finset.card_product, hcardI]; ring
  have hNpos : (0 : ℝ) < (cyc5Norm z : ℝ) := by exact_mod_cast (by omega : 0 < cyc5Norm z)
  have hdpos : (0 : ℝ) < (cyc5Norm d : ℝ) := by exact_mod_cast cyc5Norm_pos hd.1
  set R := ((cyc5Norm z : ℝ) / (cyc5Norm d : ℝ)) ^ (1 / 4 : ℝ)
  have hR_ge1 : (1 : ℝ) ≤ R := by
    apply Real.one_le_rpow _ (by norm_num)
    rw [one_le_div hdpos]; exact_mod_cast hdN
  have hM_le : ((2 * M + 1 : ℕ) : ℝ) ≤ 9 * R := by
    have hceil : (M : ℝ) ≤ 3 * R + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    push_cast; linarith
  have hlogN_ge : (18 : ℝ) ≤ Real.log (cyc5Norm z : ℝ) := by
    have hexp : Real.exp 18 < (10 ^ 8 : ℝ) := by
      have he : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h18 : Real.exp 18 = (Real.exp 1) ^ 18 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h18]
      have hpow : (Real.exp 1) ^ 18 < (2.72 : ℝ) ^ 18 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by decide)
      norm_num at hpow ⊢; linarith
    have hlt : Real.exp 18 < (cyc5Norm z : ℝ) :=
      hexp.trans_le (by exact_mod_cast hN)
    have := Real.log_lt_log (Real.exp_pos 18) hlt
    rw [Real.log_exp] at this
    exact this.le
  have hslice : ∀ p ∈ I3,
      ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if d * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r) ∈ primeBox z
        then ((Real.log (cyc5Norm (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r) : ℝ) : ℝ) : ℂ) *
          e4 t0 t1 t2 t3 (d * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r))
        else 0‖ ≤
      100 * Real.log (cyc5Norm z : ℝ) *
        min_geoBound ((2 * M + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 d r) := by
    intro p _
    let base := min_sliceBase r p.1.1 p.1.2 p.2
    let S := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun k => d * (base + k • min_basis r) ∈ primeBox z)
    rw [← Finset.sum_filter]
    change ‖∑ k ∈ S, ((Real.log (cyc5Norm (base + k • min_basis r) : ℝ) : ℝ) : ℂ) *
      e4 t0 t1 t2 t3 (d * (base + k • min_basis r))‖ ≤ _
    have hS_conv : ∀ a b c : ℤ, a ∈ S → c ∈ S → a ≤ b → b ≤ c → b ∈ S := by
      intro a b c ha hc hab hbc
      rw [Finset.mem_filter, Finset.mem_Icc] at ha hc ⊢
      exact ⟨⟨ha.1.1.trans hab, hbc.trans hc.1.2⟩,
        min_primeBox_line_convex z d base (min_basis r) a b c ha.2 hc.2 hab hbc⟩
    rcases min_convex_subset_Icc (S := S) (Finset.filter_subset _ _) hS_conv with hEmpty | ⟨L, R0, hLM, hLR0, hR0M, hEq⟩
    · rw [hEmpty, Finset.sum_empty, norm_zero]
      exact mul_nonneg (by positivity) (min_geoBound_nonneg (Nat.cast_nonneg _) _)
    · have hmemS : ∀ k ∈ Finset.Icc L R0, base + k • min_basis r ∈ vaughan_multSet z d := by
        intro k hk
        rw [← hEq] at hk
        exact (vaughan_mem_multSet hd.1).mpr (Finset.mem_filter.mp hk).2
      rw [hEq]
      have hfactor : ∑ k ∈ Finset.Icc L R0,
            ((Real.log (cyc5Norm (base + k • min_basis r) : ℝ) : ℝ) : ℂ) *
              e4 t0 t1 t2 t3 (d * (base + k • min_basis r)) =
          e4 t0 t1 t2 t3 (d * base) *
            ∑ k ∈ Finset.Icc L R0,
              ((Real.log (cyc5Norm (base + k • min_basis r) : ℝ) : ℝ) : ℂ) *
                e1 ((k : ℝ) * min_freq t0 t1 t2 t3 d r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [min_e4_mul_line]; ring
      rw [hfactor, norm_mul, norm_e4, one_mul]
      have hcard_le : ((Finset.Icc L R0).card : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by
        have hsub : Finset.Icc L R0 ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := Finset.Icc_subset_Icc hLM hR0M
        have hc := Finset.card_le_card hsub
        rw [hcardI] at hc
        exact_mod_cast hc
      let f : ℤ → ℝ := fun k => Real.log (cyc5Norm (base + k • min_basis r) : ℝ)
      have habel := min_abel_sum_e1_Icc_le L R0 hLR0 (min_freq t0 t1 t2 t3 d r) f hcard_le
      -- Bound |f R0| ≤ log N
      have hfR0 : |f R0| ≤ Real.log (cyc5Norm z : ℝ) := by
        have hmR := hmemS R0 (Finset.mem_Icc.mpr ⟨hLR0, le_refl R0⟩)
        have hdmR := (vaughan_mem_multSet hd.1).mp hmR
        have hm0 : base + R0 • min_basis r ≠ 0 := right_ne_zero_of_mul (ne_zero_of_mem_primeBox hz hN hdmR)
        have hnorm_le : cyc5Norm (base + R0 • min_basis r) ≤ cyc5Norm z := by
          have h1 := (cyc5Norm_bounds_of_mem_primeBox hz hN hdmR).2
          rw [cyc5Norm_mul] at h1
          exact (Nat.le_mul_of_pos_left _ (cyc5Norm_pos hd.1)).trans h1
        have hnonneg : 0 ≤ f R0 := Real.log_nonneg (by exact_mod_cast cyc5Norm_pos hm0)
        rw [abs_of_nonneg hnonneg]
        exact Real.log_le_log (by exact_mod_cast cyc5Norm_pos hm0) (by exact_mod_cast hnorm_le)
      -- Bound each step |f (k + 1) - f k| ≤ 60 / R
      have hstep : ∀ k ∈ Finset.Ico L R0, |f (k + 1) - f k| ≤ 60 / R := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        set mk := base + k • min_basis r
        set mk1 := base + (k + 1) • min_basis r
        have hmk : mk ∈ vaughan_multSet z d := hmemS k (Finset.mem_Icc.mpr ⟨hk.1, hk.2.le⟩)
        have hmk1 : mk1 ∈ vaughan_multSet z d := hmemS (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hbk := min_emb_bounds_of_mem_multSet hz hN hd hmk
        have hbk1 := min_emb_bounds_of_mem_multSet hz hN hd hmk1
        have hdiff_el : mk1 - mk = min_basis r := by
          simp only [mk1, mk, add_smul, one_zsmul]; abel
        have hdiff1 : |‖emb1 mk1‖ - ‖emb1 mk‖| ≤ 1 := by
          calc |‖emb1 mk1‖ - ‖emb1 mk‖| ≤ ‖emb1 mk1 - emb1 mk‖ := abs_norm_sub_norm_le _ _
            _ = ‖emb1 (mk1 - mk)‖ := by rw [← map_sub]
            _ = 1 := by rw [hdiff_el, min_norm_emb1_basis]
        have hdiff2 : |‖emb2 mk1‖ - ‖emb2 mk‖| ≤ 1 := by
          calc |‖emb2 mk1‖ - ‖emb2 mk‖| ≤ ‖emb2 mk1 - emb2 mk‖ := abs_norm_sub_norm_le _ _
            _ = ‖emb2 (mk1 - mk)‖ := by rw [← map_sub]
            _ = 1 := by rw [hdiff_el, min_norm_emb2_basis]
        have h1pos_k : 0 < ‖emb1 mk‖ := by linarith [hbk.1, hR_ge1]
        have h2pos_k : 0 < ‖emb2 mk‖ := by linarith [hbk.2.2.1, hR_ge1]
        have h1pos_k1 : 0 < ‖emb1 mk1‖ := by linarith [hbk1.1, hR_ge1]
        have h2pos_k1 : 0 < ‖emb2 mk1‖ := by linarith [hbk1.2.2.1, hR_ge1]
        have hlog_eq : ∀ x : Cyc5, 0 < ‖emb1 x‖ → 0 < ‖emb2 x‖ →
            Real.log (cyc5Norm x : ℝ) = 2 * Real.log ‖emb1 x‖ + 2 * Real.log ‖emb2 x‖ := by
          intro x h1 h2
          rw [cyc5Norm_cast, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast; ring
        have hd1 : |Real.log ‖emb1 mk1‖ - Real.log ‖emb1 mk‖| ≤ 1 / ((1 / 10 : ℝ) * R) :=
          min_abs_log_sub_le (by positivity) hbk1.1 hbk.1 hdiff1
        have hd2 : |Real.log ‖emb2 mk1‖ - Real.log ‖emb2 mk‖| ≤ 1 / ((1 / 20 : ℝ) * R) :=
          min_abs_log_sub_le (by positivity) hbk1.2.2.1 hbk.2.2.1 hdiff2
        have hfk1 : f (k + 1) = 2 * Real.log ‖emb1 mk1‖ + 2 * Real.log ‖emb2 mk1‖ :=
          hlog_eq mk1 h1pos_k1 h2pos_k1
        have hfk : f k = 2 * Real.log ‖emb1 mk‖ + 2 * Real.log ‖emb2 mk‖ :=
          hlog_eq mk h1pos_k h2pos_k
        have hsplit : f (k + 1) - f k =
            2 * (Real.log ‖emb1 mk1‖ - Real.log ‖emb1 mk‖) +
            2 * (Real.log ‖emb2 mk1‖ - Real.log ‖emb2 mk‖) := by linarith
        rw [hsplit]
        calc |2 * (Real.log ‖emb1 mk1‖ - Real.log ‖emb1 mk‖) +
              2 * (Real.log ‖emb2 mk1‖ - Real.log ‖emb2 mk‖)|
            ≤ |2 * (Real.log ‖emb1 mk1‖ - Real.log ‖emb1 mk‖)| +
              |2 * (Real.log ‖emb2 mk1‖ - Real.log ‖emb2 mk‖)| := abs_add_le _ _
          _ = 2 * |Real.log ‖emb1 mk1‖ - Real.log ‖emb1 mk‖| +
              2 * |Real.log ‖emb2 mk1‖ - Real.log ‖emb2 mk‖| := by
                rw [abs_mul, abs_mul, abs_of_pos two_pos]
          _ ≤ 2 * (1 / ((1 / 10 : ℝ) * R)) + 2 * (1 / ((1 / 20 : ℝ) * R)) := by linarith
          _ = 60 / R := by ring
      have hvar : ∑ k ∈ Finset.Ico L R0, |f (k + 1) - f k| ≤ 540 := by
        have hcard_Ico : ((Finset.Ico L R0).card : ℝ) ≤ 9 * R :=
          ((by exact_mod_cast Finset.card_le_card Finset.Ico_subset_Icc_self :
            ((Finset.Ico L R0).card : ℝ) ≤ ((Finset.Icc L R0).card : ℝ)).trans hcard_le).trans hM_le
        calc ∑ k ∈ Finset.Ico L R0, |f (k + 1) - f k|
            ≤ ∑ _k ∈ Finset.Ico L R0, (60 / R) := Finset.sum_le_sum hstep
          _ = ((Finset.Ico L R0).card : ℝ) * (60 / R) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (9 * R) * (60 / R) := mul_le_mul_of_nonneg_right hcard_Ico (by positivity)
          _ = 540 := by field_simp [show R ≠ 0 by positivity]; norm_num
      have htot : |f R0| + ∑ k ∈ Finset.Ico L R0, |f (k + 1) - f k| ≤ 100 * Real.log (cyc5Norm z : ℝ) := by
        linarith
      exact habel.trans (mul_le_mul_of_nonneg_right htot (min_geoBound_nonneg (Nat.cast_nonneg _) _))
  calc ‖∑ p ∈ I3, ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if d * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r) ∈ primeBox z
          then ((Real.log (cyc5Norm (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r) : ℝ) : ℝ) : ℂ) *
            e4 t0 t1 t2 t3 (d * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r))
          else 0‖
      ≤ ∑ p ∈ I3, ‖∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          if d * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r) ∈ primeBox z
          then ((Real.log (cyc5Norm (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r) : ℝ) : ℝ) : ℂ) *
            e4 t0 t1 t2 t3 (d * (min_sliceBase r p.1.1 p.1.2 p.2 + k • min_basis r))
          else 0‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ I3, 100 * Real.log (cyc5Norm z : ℝ) *
          min_geoBound ((2 * M + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 d r) := Finset.sum_le_sum hslice
    _ = 100 * Real.log (cyc5Norm z : ℝ) * ((2 * M + 1 : ℕ) : ℝ) ^ 3 *
          min_geoBound ((2 * M + 1 : ℕ) : ℝ) (min_freq t0 t1 t2 t3 d r) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardI3]; push_cast; ring

/-! ### Section 4: Adjugate Frequency Lower Bound for Small `d` -/

/-- Algebraic adjugate frequency lemma: for any primary `d` and coordinate `j : Fin 4`,
at least one of the four frequencies `u_r(d, t)` (`r : Fin 4`) satisfies
`distToInt (N(d) * t_j) ≤ 12 * N(d)^(3/4) * distToInt (u_r(d, t))`. -/
theorem min_adjugate_freq_lower {d : Cyc5} (hd : IsPrimary d) (j : Fin 4) (t0 t1 t2 t3 : ℝ) :
    ∃ r : Fin 4,
      distToInt ((cyc5Norm d : ℝ) * min_coord4 j t0 t1 t2 t3) ≤
        12 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) * distToInt (min_freq t0 t1 t2 t3 d r) := by
  let v : Cyc5 := cyc5Adj d * min_basis j
  have hdv : d * v = (cyc5Norm d : Cyc5) * min_basis j := by
    simp only [v, ← mul_assoc, mul_cyc5Adj, ← cyc5Norm_eq_normInt]
    rfl
  have hv_decomp : v = v.c0 • min_basis 0 + v.c1 • min_basis 1 +
      v.c2 • min_basis 2 + v.c3 • min_basis 3 := by
    conv_lhs => rw [Cyc5.decompose v]
    simp only [min_basis, zsmul_eq_mul, mul_one]
  have hdv_expand : (cyc5Norm d : Cyc5) * min_basis j =
      v.c0 • (d * min_basis 0) + v.c1 • (d * min_basis 1) +
      v.c2 • (d * min_basis 2) + v.c3 • (d * min_basis 3) := by
    rw [← hdv]
    conv_lhs => rw [hv_decomp]
    simp only [zsmul_eq_mul]; ring
  have hdot_eq : (cyc5Norm d : ℝ) * min_coord4 j t0 t1 t2 t3 =
      (v.c0 : ℝ) * min_freq t0 t1 t2 t3 d 0 +
      (v.c1 : ℝ) * min_freq t0 t1 t2 t3 d 1 +
      (v.c2 : ℝ) * min_freq t0 t1 t2 t3 d 2 +
      (v.c3 : ℝ) * min_freq t0 t1 t2 t3 d 3 := by
    have hL : min_dot4 t0 t1 t2 t3 ((cyc5Norm d : Cyc5) * min_basis j) =
        (cyc5Norm d : ℝ) * min_coord4 j t0 t1 t2 t3 := by
      have hz : (cyc5Norm d : Cyc5) * min_basis j = ((cyc5Norm d : ℤ) • min_basis j) := by
        rw [zsmul_eq_mul]; rfl
      rw [hz, min_dot4_zsmul, min_dot4_basis]; push_cast; rfl
    rw [← hL, hdv_expand, min_dot4_add, min_dot4_add, min_dot4_add,
      min_dot4_zsmul, min_dot4_zsmul, min_dot4_zsmul, min_dot4_zsmul]
    rfl
  -- Bound coordinates |v.ci| ≤ 3 * N(d)^(3/4)
  have hdpos : (0 : ℝ) < (cyc5Norm d : ℝ) := by exact_mod_cast cyc5Norm_pos hd.1
  have hd4pos : 0 < (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hdpos _
  have hd1 := emb1_bounds_of_isPrimary hd
  have hd2 := emb2_bounds_of_isPrimary hd
  have hpow34 : (cyc5Norm d : ℝ) / (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) = (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by
    rw [div_eq_iff hd4pos.ne', ← Real.rpow_add hdpos]; norm_num
  have hv1 : ‖emb1 v‖ ≤ (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by
    have hmul : ‖emb1 d‖ * ‖emb1 v‖ = (cyc5Norm d : ℝ) := by
      rw [← norm_mul, ← map_mul, hdv, map_mul, norm_mul, min_norm_emb1_basis, mul_one,
        map_natCast, Complex.norm_natCast]
    rw [← hpow34, le_div_iff₀ hd4pos]
    calc ‖emb1 v‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) ≤ ‖emb1 v‖ * ‖emb1 d‖ :=
          mul_le_mul_of_nonneg_left hd1.1 (norm_nonneg _)
      _ = (cyc5Norm d : ℝ) := by rw [mul_comm, hmul]
  have hv2 : ‖emb2 v‖ ≤ phi * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by
    have hmul : ‖emb2 d‖ * ‖emb2 v‖ = (cyc5Norm d : ℝ) := by
      rw [← norm_mul, ← map_mul, hdv, map_mul, norm_mul, min_norm_emb2_basis, mul_one,
        map_natCast, Complex.norm_natCast]
    rw [← hpow34, mul_div_assoc', le_div_iff₀ hd4pos]
    have h1 : (phi⁻¹ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ)) * ‖emb2 v‖ ≤ (cyc5Norm d : ℝ) := by
      calc (phi⁻¹ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ)) * ‖emb2 v‖ ≤ ‖emb2 d‖ * ‖emb2 v‖ :=
            mul_le_mul_of_nonneg_right hd2.1.le (norm_nonneg _)
        _ = (cyc5Norm d : ℝ) := hmul
    have h2 := mul_le_mul_of_nonneg_left h1 phi_pos.le
    have hc : phi * (phi⁻¹ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb2 v‖) =
        ‖emb2 v‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) := by
      have : phi * phi⁻¹ = 1 := mul_inv_cancel₀ phi_pos.ne'
      calc phi * (phi⁻¹ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) * ‖emb2 v‖)
          = (phi * phi⁻¹) * (‖emb2 v‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = ‖emb2 v‖ * (cyc5Norm d : ℝ) ^ (1 / 4 : ℝ) := by rw [this, one_mul]
    rw [hc] at h2; exact h2
  have hv_coords : |(v.c0 : ℝ)| ≤ 3 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) ∧
      |(v.c1 : ℝ)| ≤ 3 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) ∧
      |(v.c2 : ℝ)| ≤ 3 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) ∧
      |(v.c3 : ℝ)| ≤ 3 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by
    have hphi2 : phi ^ 2 < 2.63 := by rw [phi_sq]; linarith [phi_bounds.2]
    have hsq := coord_sq_sum_le_two_normSq_sum v
    have h1 : ‖emb1 v‖ ^ 2 ≤ ((cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv1 2
    have h2 : ‖emb2 v‖ ^ 2 ≤ phi ^ 2 * ((cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hv2 2
      simpa [mul_pow] using this
    have h9 : (v.c0 : ℝ) ^ 2 + (v.c1 : ℝ) ^ 2 + (v.c2 : ℝ) ^ 2 + (v.c3 : ℝ) ^ 2 ≤
        (3 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      exact abs_le_of_sq_le_sq
        (by nlinarith [sq_nonneg (v.c0 : ℝ), sq_nonneg (v.c1 : ℝ), sq_nonneg (v.c2 : ℝ), sq_nonneg (v.c3 : ℝ)])
        (by positivity)
  have htri : distToInt ((cyc5Norm d : ℝ) * min_coord4 j t0 t1 t2 t3) ≤
      3 * (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) *
        (distToInt (min_freq t0 t1 t2 t3 d 0) + distToInt (min_freq t0 t1 t2 t3 d 1) +
         distToInt (min_freq t0 t1 t2 t3 d 2) + distToInt (min_freq t0 t1 t2 t3 d 3)) := by
    rw [hdot_eq]
    have hadd : distToInt
          ((v.c0 : ℝ) * min_freq t0 t1 t2 t3 d 0 + (v.c1 : ℝ) * min_freq t0 t1 t2 t3 d 1 +
           (v.c2 : ℝ) * min_freq t0 t1 t2 t3 d 2 + (v.c3 : ℝ) * min_freq t0 t1 t2 t3 d 3) ≤
        distToInt ((v.c0 : ℝ) * min_freq t0 t1 t2 t3 d 0) +
        distToInt ((v.c1 : ℝ) * min_freq t0 t1 t2 t3 d 1) +
        distToInt ((v.c2 : ℝ) * min_freq t0 t1 t2 t3 d 2) +
        distToInt ((v.c3 : ℝ) * min_freq t0 t1 t2 t3 d 3) := by
      have h1 := min_distToInt_add_le
        ((v.c0 : ℝ) * min_freq t0 t1 t2 t3 d 0 + (v.c1 : ℝ) * min_freq t0 t1 t2 t3 d 1 +
          (v.c2 : ℝ) * min_freq t0 t1 t2 t3 d 2)
        ((v.c3 : ℝ) * min_freq t0 t1 t2 t3 d 3)
      have h2 := min_distToInt_add_le
        ((v.c0 : ℝ) * min_freq t0 t1 t2 t3 d 0 + (v.c1 : ℝ) * min_freq t0 t1 t2 t3 d 1)
        ((v.c2 : ℝ) * min_freq t0 t1 t2 t3 d 2)
      have h3 := min_distToInt_add_le
        ((v.c0 : ℝ) * min_freq t0 t1 t2 t3 d 0)
        ((v.c1 : ℝ) * min_freq t0 t1 t2 t3 d 1)
      linarith
    have hm0 := (min_distToInt_int_mul_le v.c0 (min_freq t0 t1 t2 t3 d 0)).trans
      (mul_le_mul_of_nonneg_right hv_coords.1 (distToInt_nonneg _))
    have hm1 := (min_distToInt_int_mul_le v.c1 (min_freq t0 t1 t2 t3 d 1)).trans
      (mul_le_mul_of_nonneg_right hv_coords.2.1 (distToInt_nonneg _))
    have hm2 := (min_distToInt_int_mul_le v.c2 (min_freq t0 t1 t2 t3 d 2)).trans
      (mul_le_mul_of_nonneg_right hv_coords.2.2.1 (distToInt_nonneg _))
    have hm3 := (min_distToInt_int_mul_le v.c3 (min_freq t0 t1 t2 t3 d 3)).trans
      (mul_le_mul_of_nonneg_right hv_coords.2.2.2 (distToInt_nonneg _))
    linarith
  let g : Fin 4 → ℝ := fun r => distToInt (min_freq t0 t1 t2 t3 d r)
  obtain ⟨r, _, hr_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4)) g
    ⟨0, Finset.mem_univ 0⟩
  refine ⟨r, ?_⟩
  have h0 : g 0 ≤ g r := hr_max 0 (Finset.mem_univ 0)
  have h1 : g 1 ≤ g r := hr_max 1 (Finset.mem_univ 1)
  have h2 : g 2 ≤ g r := hr_max 2 (Finset.mem_univ 2)
  have h3 : g 3 ≤ g r := hr_max 3 (Finset.mem_univ 3)
  have hpos34 : 0 ≤ (cyc5Norm d : ℝ) ^ (3 / 4 : ℝ) := by positivity
  nlinarith [htri]

end Cyc5Mitsui
