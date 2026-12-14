import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamSwapFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIJacobiDualFI

/-!
# Type II Dispersion Seam QLS Engine (`TypeIIDispersionSeamQLSFI`)

Decouples and bounds the swapped seam bilinear sum on a Gauss-reduced box `[-M, M]^2`:
1. `seam_det_equiv_partition`: for any modulus `Q ≥ 1`, `Q ∣ z2Det p₁ p₂` is an equivalence
   relation on primitive pairs `gcd(u, v) = 1`, yielding a zero-loss disjoint partition.
2. `seam_dyadic_jacobi_bilinear_le`: bilinear Heath-Brown QLS wrapper for `r ∈ oddSqfDyadicDiv R T_τ`
   coprime to `g`, separating `jacobiSym (a₁' * a₂') r` into `jacobiSym u₁ r * jacobiSym u₂ r`.
3. `seam_whitney_gaussian_bilinear_le`: Gaussian-Mellin integral (`[-T_ξ, T_ξ]`) + Whitney
   slope decomposition + rank-1 binomial expansion + `seam_dyadic_jacobi_bilinear_le`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-! ### Section 1: Zero-Loss Projective Equivalence Partition for `Q ∣ z2Det p₁ p₂` -/

lemma z2Det_dvd_trans_of_primitive {Q : ℕ} {p₁ p₂ p₃ : ℤ × ℤ}
    (hp₂ : Int.gcd p₂.1 p₂.2 = 1)
    (h12 : (Q : ℤ) ∣ z2Det p₁ p₂) (h23 : (Q : ℤ) ∣ z2Det p₂ p₃) :
    (Q : ℤ) ∣ z2Det p₁ p₃ := by
  have hbez : IsCoprime p₂.1 p₂.2 := Int.isCoprime_iff_gcd_eq_one.mpr hp₂
  rcases hbez with ⟨x, y, hxy⟩
  have hid : z2Det p₁ p₃ =
      x * (p₁.1 * z2Det p₂ p₃ + p₃.1 * z2Det p₁ p₂) +
      y * (p₁.2 * z2Det p₂ p₃ + p₃.2 * z2Det p₁ p₂) := by
    unfold z2Det
    calc p₁.1 * p₃.2 - p₁.2 * p₃.1
        = (x * p₂.1 + y * p₂.2) * (p₁.1 * p₃.2 - p₁.2 * p₃.1) := by rw [hxy, one_mul]
      _ = x * (p₁.1 * (p₂.1 * p₃.2 - p₂.2 * p₃.1) + p₃.1 * (p₁.1 * p₂.2 - p₁.2 * p₂.1)) +
          y * (p₁.2 * (p₂.1 * p₃.2 - p₂.2 * p₃.1) + p₃.2 * (p₁.1 * p₂.2 - p₁.2 * p₂.1)) := by ring
  rw [hid]
  exact dvd_add
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right h23 _) (dvd_mul_of_dvd_right h12 _)) _)
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right h23 _) (dvd_mul_of_dvd_right h12 _)) _)

/-- Any finite set `S` of primitive lattice points partitions into pairwise disjoint
equivalence classes for `(Q : ℤ) ∣ z2Det p₁ p₂`, so any bilinear sum restricted to
`(Q : ℤ) ∣ z2Det p₁ p₂` splits as a sum over classes `C` with `∑_C C.card = S.card`. -/
theorem seam_det_equiv_partition (Q : ℕ) (S : Finset (ℤ × ℤ))
    (hprim : ∀ p ∈ S, Int.gcd p.1 p.2 = 1) (F : (ℤ × ℤ) → (ℤ × ℤ) → ℂ) :
    ∃ classes : Finset (Finset (ℤ × ℤ)),
      (∀ C ∈ classes, C ⊆ S) ∧
      (∑ C ∈ classes, C.card) = S.card ∧
      (∑ p₁ ∈ S, ∑ p₂ ∈ S, if (Q : ℤ) ∣ z2Det p₁ p₂ then F p₁ p₂ else 0) =
        ∑ C ∈ classes, ∑ p₁ ∈ C, ∑ p₂ ∈ C, F p₁ p₂ := by
  let cls : (ℤ × ℤ) → Finset (ℤ × ℤ) := fun p => S.filter (fun q => (Q : ℤ) ∣ z2Det p q)
  let classes : Finset (Finset (ℤ × ℤ)) := S.image cls
  have hmem_self : ∀ p ∈ S, p ∈ cls p := fun p hp =>
    Finset.mem_filter.mpr ⟨hp, by unfold z2Det; rw [mul_comm, sub_self]; exact dvd_zero _⟩
  have hcls_eq : ∀ p ∈ S, ∀ q ∈ S, (Q : ℤ) ∣ z2Det p q → cls p = cls q := by
    intro p hp q hq hpq
    have hqp : (Q : ℤ) ∣ z2Det q p := by
      have : z2Det q p = -z2Det p q := by unfold z2Det; ring
      rw [this]; exact dvd_neg.mpr hpq
    ext r
    simp only [cls, Finset.mem_filter]
    constructor
    · rintro ⟨hr, hpr⟩; exact ⟨hr, z2Det_dvd_trans_of_primitive (hprim p hp) hqp hpr⟩
    · rintro ⟨hr, hqr⟩; exact ⟨hr, z2Det_dvd_trans_of_primitive (hprim q hq) hpq hqr⟩
  have hcls_sub : ∀ C ∈ classes, C ⊆ S := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
    exact Finset.filter_subset _ _
  have hdisj : (classes : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr₁ hr₂
    rcases Finset.mem_image.mp hC₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨p₂, hp₂, rfl⟩
    rcases Finset.mem_filter.mp hr₁ with ⟨hrS, h1r⟩
    rcases Finset.mem_filter.mp hr₂ with ⟨_, h2r⟩
    have hr2 : (Q : ℤ) ∣ z2Det r p₂ := by
      have : z2Det r p₂ = -z2Det p₂ r := by unfold z2Det; ring
      rw [this]; exact dvd_neg.mpr h2r
    have h12 : (Q : ℤ) ∣ z2Det p₁ p₂ := z2Det_dvd_trans_of_primitive (hprim r hrS) h1r hr2
    exact hne (hcls_eq p₁ hp₁ p₂ hp₂ h12)
  have hbi : classes.biUnion id = S := by
    ext p
    simp only [Finset.mem_biUnion, id]
    constructor
    · rintro ⟨C, hC, hpC⟩; exact hcls_sub C hC hpC
    · intro hpS; exact ⟨cls p, Finset.mem_image_of_mem cls hpS, hmem_self p hpS⟩
  refine ⟨classes, hcls_sub, ?_, ?_⟩
  · have h := Finset.card_biUnion hdisj
    simpa [hbi] using h.symm
  · have hsum_out : (∑ p₁ ∈ S, ∑ p₂ ∈ S, if (Q : ℤ) ∣ z2Det p₁ p₂ then F p₁ p₂ else 0) =
        ∑ C ∈ classes, ∑ p₁ ∈ C, ∑ p₂ ∈ S, if (Q : ℤ) ∣ z2Det p₁ p₂ then F p₁ p₂ else 0 := by
      calc (∑ p₁ ∈ S, ∑ p₂ ∈ S, if (Q : ℤ) ∣ z2Det p₁ p₂ then F p₁ p₂ else 0)
          = ∑ p₁ ∈ classes.biUnion id, ∑ p₂ ∈ S, if (Q : ℤ) ∣ z2Det p₁ p₂ then F p₁ p₂ else 0 := by rw [hbi]
        _ = ∑ C ∈ classes, ∑ p₁ ∈ C, ∑ p₂ ∈ S, if (Q : ℤ) ∣ z2Det p₁ p₂ then F p₁ p₂ else 0 :=
            Finset.sum_biUnion (s := classes) (t := id) (f := fun p₁ => ∑ p₂ ∈ S, if (Q : ℤ) ∣ z2Det p₁ p₂ then F p₁ p₂ else 0) hdisj
    rw [hsum_out]
    refine Finset.sum_congr rfl (fun C hC => Finset.sum_congr rfl (fun p₁ hp₁ => ?_))
    rw [← Finset.sum_filter]
    rcases Finset.mem_image.mp hC with ⟨p₀, hp₀, rfl⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hp₁S, h01⟩
    have heq : S.filter (fun p₂ => (Q : ℤ) ∣ z2Det p₁ p₂) = cls p₀ := (hcls_eq p₀ hp₀ p₁ hp₁S h01).symm
    rw [heq]

/-! ### Section 2: Dyadic Bilinear Jacobi Sum via Heath-Brown QLS -/

/-- Exact bijection between divisibility `r ∣ z2Det p₁ p₂` with `Coprime r |p_i.1|` and
the unique line parameter `t ∈ range r` with `r ∣ (p_i.2 - t * p_i.1)`. -/
lemma seam_line_param_iff {r : ℕ} (hr : 1 ≤ r) {p₁ p₂ : ℤ × ℤ}
    (hprim₁ : Int.gcd p₁.1 p₁.2 = 1) (hprim₂ : Int.gcd p₂.1 p₂.2 = 1) :
    ((r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs) ↔
    ∃! t : ℕ, t ∈ Finset.range r ∧ (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) ∧ (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) := by
  constructor
  · rintro ⟨hdet, hcop₁, hcop₂⟩
    have hcop₁' : IsCoprime p₁.1 (r : ℤ) :=
      Int.isCoprime_iff_gcd_eq_one.mpr (by
        have h1 : Int.gcd p₁.1 (r : ℤ) = Nat.gcd p₁.1.natAbs r := by simp [Int.gcd]
        rw [h1, Nat.gcd_comm]; exact hcop₁.gcd_eq_one)
    have hcop₁'_save := hcop₁'
    rcases hcop₁'_save with ⟨u, v, huv⟩
    set t_int : ℤ := (p₁.2 * u) % (r : ℤ)
    have hr_pos : (0 : ℤ) < (r : ℤ) := by positivity
    have ht_nn : 0 ≤ t_int := Int.emod_nonneg _ hr_pos.ne'
    have ht_lt : t_int < (r : ℤ) := Int.emod_lt_of_pos _ hr_pos
    set t : ℕ := t_int.toNat
    have ht_cast : (t : ℤ) = t_int := Int.toNat_of_nonneg ht_nn
    have ht_mem : t ∈ Finset.range r := Finset.mem_range.mpr (by omega)
    have hd1 : (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) := by
      have hmod : (r : ℤ) ∣ (p₁.2 * u - t_int) := by
        refine ⟨(p₁.2 * u) / (r : ℤ), ?_⟩
        have := Int.mul_ediv_add_emod (p₁.2 * u) (r : ℤ); linarith
      have hid : p₁.2 - (t : ℤ) * p₁.1 = p₁.2 * v * (r : ℤ) + p₁.1 * (p₁.2 * u - t_int) := by
        rw [ht_cast]
        calc p₁.2 - t_int * p₁.1 = p₁.2 * (u * p₁.1 + v * (r : ℤ)) - t_int * p₁.1 := by rw [huv, mul_one]
          _ = p₁.2 * v * (r : ℤ) + p₁.1 * (p₁.2 * u - t_int) := by ring
      rw [hid]; exact dvd_add ⟨p₁.2 * v, by ring⟩ (dvd_mul_of_dvd_right hmod _)
    have hd2 : (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) := by
      have hmul : (r : ℤ) ∣ p₁.1 * (p₂.2 - (t : ℤ) * p₂.1) := by
        have hid : p₁.1 * (p₂.2 - (t : ℤ) * p₂.1) = z2Det p₁ p₂ + p₂.1 * (p₁.2 - (t : ℤ) * p₁.1) := by
          unfold z2Det; ring
        rw [hid]; exact dvd_add hdet (dvd_mul_of_dvd_right hd1 _)
      have hcop_rev : IsCoprime (r : ℤ) p₁.1 := hcop₁'.symm
      exact hcop_rev.dvd_of_dvd_mul_left hmul
    refine ⟨t, ⟨ht_mem, hd1, hd2⟩, ?_⟩
    rintro t' ⟨ht'_mem, hd1', _⟩
    have ht'_lt : t' < r := Finset.mem_range.mp ht'_mem
    have hsub : (r : ℤ) ∣ ((t' : ℤ) - (t : ℤ)) * p₁.1 := by
      have hid : ((t' : ℤ) - (t : ℤ)) * p₁.1 = (p₁.2 - (t : ℤ) * p₁.1) - (p₁.2 - (t' : ℤ) * p₁.1) := by ring
      rw [hid]; exact dvd_sub hd1 hd1'
    have hdiff : (r : ℤ) ∣ ((t' : ℤ) - (t : ℤ)) := hcop₁'.symm.dvd_of_dvd_mul_right hsub
    rcases hdiff with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk; omega
  · rintro ⟨t, ⟨_, hd1, hd2⟩, _⟩
    have hcop_of : ∀ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 → (r : ℤ) ∣ (p.2 - (t : ℤ) * p.1) → Nat.Coprime r p.1.natAbs := by
      intro p hp hd
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
      have hqr : (q : ℤ) ∣ (r : ℤ) := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
      have hq1 : (q : ℤ) ∣ p.1 := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
      have hq2 : (q : ℤ) ∣ p.2 := by
        have hid : p.2 = (p.2 - (t : ℤ) * p.1) + (t : ℤ) * p.1 := by ring
        rw [hid]; exact dvd_add (dvd_trans hqr hd) (dvd_mul_of_dvd_right hq1 _)
      have hqg : q ∣ Int.gcd p.1 p.2 := Nat.dvd_gcd (Int.natCast_dvd.mp hq1) (Int.natCast_dvd.mp hq2)
      rw [hp] at hqg; exact hq.ne_one (Nat.dvd_one.mp hqg)
    have hdet : (r : ℤ) ∣ z2Det p₁ p₂ := by
      have hid : z2Det p₁ p₂ = p₁.1 * (p₂.2 - (t : ℤ) * p₂.1) - p₂.1 * (p₁.2 - (t : ℤ) * p₁.1) := by
        unfold z2Det; ring
      rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_right hd1 _)
    exact ⟨hdet, hcop_of p₁ hprim₁ hd1, hcop_of p₂ hprim₂ hd2⟩

/-- Bilinear Heath-Brown QLS bound on `[-M, M]^2` for `r ∈ oddSqfDyadicDiv R T_τ` coprime to `g`. -/
theorem seam_dyadic_jacobi_bilinear_le {C_hb ε : ℝ} (hC : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {M R T_τ D₀ g : ℕ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * R) (hg : 1 ≤ g)
    (v₁ v₂ : ℤ × ℤ)
    {S₁ S₂ : Finset (ℤ × ℤ)}
    (hS₁ : S₁ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hS₂ : S₂ ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ))
    (hprim₁ : ∀ p ∈ S₁, Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    (hprim₂ : ∀ p ∈ S₂, Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    {β₁ β₂ : ℤ × ℤ → ℂ} (hβ₁ : ∀ p, ‖β₁ p‖ ≤ 1) (hβ₂ : ∀ p, ‖β₂ p‖ ≤ 1)
    {w : ℕ → ℂ} (hw : ∀ r, ‖w r‖ ≤ 1) :
    let Dsub := (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)
    let L_f := 2 * M + 2
    let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
    let M_qls : ℝ := (D₀ : ℝ) +
      4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
        ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
    let a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
    ‖∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, β₁ p₁ * β₂ p₂ *
      ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
        w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤
      B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) := by
  dsimp only
  set Dset := oddSqfDyadicDiv R T_τ
  set Dsub := Dset.filter (fun r => Nat.Coprime g r)
  set a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
  set Box := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  -- Step 1: Swap sums to bring `r ∈ Dsub` and `t ∈ range r` outside
  have hswap :
      (∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
          w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)) =
      ∑ r ∈ Dsub, w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
        (∑ p₁ ∈ S₁, if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
        (∑ p₂ ∈ S₂, if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0) := by
    have h1 : ∀ p₁ ∈ S₁, ∀ p₂ ∈ S₂,
        β₁ p₁ * β₂ p₂ *
          ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
            w r * (jacobiSym (a' p₁ * a' p₂) r : ℂ) =
        ∑ r ∈ Dsub, w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
          ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
           (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0)) := by
      intro p₁ hp₁ p₂ hp₂
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hr1 : 1 ≤ r := by
        have h := (Finset.mem_filter.mp hr).1
        simp only [Dset, oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at h
        exact h.1.1.1
      have hcop_gr : Nat.Coprime g r := (Finset.mem_filter.mp hr).2
      have hbij := seam_line_param_iff hr1 (hprim₁ p₁ hp₁).1 (hprim₂ p₂ hp₂).1
      by_cases hcond : (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs
      · rw [if_pos hcond]
        rcases hbij.mp hcond with ⟨t₀, ⟨ht₀_mem, hd1, hd2⟩, huniq⟩
        have hsum_t : (∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
            ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
             (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0))) =
            (jacobiSym ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2) r : ℂ) *
              ((β₁ p₁ * (jacobiSym p₁.1 r : ℂ)) * (β₂ p₂ * (jacobiSym p₂.1 r : ℂ))) := by
          rw [Finset.sum_eq_single t₀]
          · simp [hd1, hd2]
          · intro t ht hne
            by_cases h12 : (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) ∧ (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1)
            · exact absurd (huniq t ⟨ht, h12.1, h12.2⟩) hne
            · by_cases h1' : (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1)
              · have h2' : ¬ (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) := fun h => h12 ⟨h1', h⟩
                simp [h2']
              · simp [h1']
          · intro hnot; exact absurd ht₀_mem hnot
        rw [hsum_t]
        have hjs_eq : jacobiSym (a' p₁ * a' p₂) r =
            jacobiSym ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2) r * jacobiSym p₁.1 r * jacobiSym p₂.1 r := by
          have hg1 : (g : ℤ) * a' p₁ = p₁.1 * v₁.1 + p₁.2 * v₂.1 := Int.mul_ediv_cancel' (hprim₁ p₁ hp₁).2
          have hg2 : (g : ℤ) * a' p₂ = p₂.1 * v₁.1 + p₂.2 * v₂.1 := Int.mul_ediv_cancel' (hprim₂ p₂ hp₂).2
          have hcong1 : (g : ℤ) * a' p₁ ≡ p₁.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) [ZMOD (r : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            have hid : p₁.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) - (g : ℤ) * a' p₁ = -v₂.1 * (p₁.2 - (t₀ : ℤ) * p₁.1) := by
              rw [hg1]; ring
            rw [hid]; exact dvd_mul_of_dvd_right hd1 _
          have hcong2 : (g : ℤ) * a' p₂ ≡ p₂.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) [ZMOD (r : ℤ)] := by
            rw [Int.modEq_iff_dvd]
            have hid : p₂.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) - (g : ℤ) * a' p₂ = -v₂.1 * (p₂.2 - (t₀ : ℤ) * p₂.1) := by
              rw [hg2]; ring
            rw [hid]; exact dvd_mul_of_dvd_right hd2 _
          have hprod_cong : ((g : ℤ) ^ 2) * (a' p₁ * a' p₂) ≡
              ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2) * (p₁.1 * p₂.1) [ZMOD (r : ℤ)] := by
            have h1 := hcong1.mul hcong2
            have hL : (g : ℤ) * a' p₁ * ((g : ℤ) * a' p₂) = (g : ℤ) ^ 2 * (a' p₁ * a' p₂) := by ring
            have hR : p₁.1 * (v₁.1 + (t₀ : ℤ) * v₂.1) * (p₂.1 * (v₁.1 + (t₀ : ℤ) * v₂.1)) =
                (v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2 * (p₁.1 * p₂.1) := by ring
            rwa [hL, hR] at h1
          have hg2_one : jacobiSym ((g : ℤ) ^ 2) r = 1 := by
            rw [sq, jacobiSym.mul_left, ← sq]
            exact jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hcop_gr)
          calc jacobiSym (a' p₁ * a' p₂) r
              = jacobiSym ((g : ℤ) ^ 2 * (a' p₁ * a' p₂)) r := by symm; rw [jacobiSym.mul_left, hg2_one, one_mul]
            _ = jacobiSym ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2 * (p₁.1 * p₂.1)) r := jacobiSym.mod_left' hprod_cong
            _ = jacobiSym ((v₁.1 + (t₀ : ℤ) * v₂.1) ^ 2) r * jacobiSym p₁.1 r * jacobiSym p₂.1 r := by
                rw [jacobiSym.mul_left, jacobiSym.mul_left, mul_assoc]
        rw [hjs_eq]; push_cast; ring
      · rw [if_neg hcond]
        have hzero : ∀ t ∈ Finset.range r,
            (if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
            (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0) = 0 := by
          intro t ht
          by_cases hd1 : (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1)
          · by_cases hd2 : (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1)
            · exfalso; apply hcond; rw [hbij]
              have hcop1 : Nat.Coprime r p₁.1.natAbs := by
                rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
                obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
                have hqr : (q : ℤ) ∣ (r : ℤ) := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
                have hq1 : (q : ℤ) ∣ p₁.1 := Int.natCast_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
                have hq2 : (q : ℤ) ∣ p₁.2 := by
                  have hid : p₁.2 = (p₁.2 - (t : ℤ) * p₁.1) + (t : ℤ) * p₁.1 := by ring
                  rw [hid]; exact dvd_add (dvd_trans hqr hd1) (dvd_mul_of_dvd_right hq1 _)
                have hqg : q ∣ Int.gcd p₁.1 p₁.2 := Nat.dvd_gcd (Int.natCast_dvd.mp hq1) (Int.natCast_dvd.mp hq2)
                rw [(hprim₁ p₁ hp₁).1] at hqg; exact hq.ne_one (Nat.dvd_one.mp hqg)
              refine ⟨t, ⟨ht, hd1, hd2⟩, ?_⟩
              rintro t' ⟨ht', hd1', _⟩
              have ht_lt := Finset.mem_range.mp ht; have ht'_lt := Finset.mem_range.mp ht'
              have hsub : (r : ℤ) ∣ ((t' : ℤ) - (t : ℤ)) * p₁.1 := by
                have hid : ((t' : ℤ) - (t : ℤ)) * p₁.1 = (p₁.2 - (t : ℤ) * p₁.1) - (p₁.2 - (t' : ℤ) * p₁.1) := by ring
                rw [hid]; exact dvd_sub hd1 hd1'
              have hcop1' : IsCoprime (r : ℤ) p₁.1 :=
                Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Int.gcd] using hcop1.gcd_eq_one)
              rcases hcop1'.dvd_of_dvd_mul_right hsub with ⟨k, hk⟩
              have hk0 : k = 0 := by nlinarith
              rw [hk0, mul_zero] at hk; omega
            · simp [hd2]
          · simp [hd1]
        have hsum0 : (∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
            ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
             (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0))) = 0 :=
          Finset.sum_eq_zero (fun t ht => by rw [hzero t ht, mul_zero])
        rw [hsum0, mul_zero]
    rw [Finset.sum_congr rfl (fun p₁ hp₁ => Finset.sum_congr rfl (fun p₂ hp₂ => h1 p₁ hp₁ p₂ hp₂))]
    have hcomm : (∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, ∑ r ∈ Dsub,
        w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
          ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
           (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0))) =
        ∑ r ∈ Dsub, w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
          ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂,
            (if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
            (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∀ p₂ ∈ S₂, (∑ p₁ ∈ S₁, ∑ r ∈ Dsub, ∑ t ∈ Finset.range r,
          w r * ((jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
            ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
             (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0)))) =
          ∑ r ∈ Dsub, ∑ t ∈ Finset.range r, ∑ p₁ ∈ S₁,
            w r * ((jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
              ((if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
               (if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0))) := fun p₂ _ => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_comm]
    rw [hcomm]
    refine Finset.sum_congr rfl (fun r _ => congr_arg _ (Finset.sum_congr rfl (fun t _ => ?_)))
    rw [← Finset.sum_mul_sum]; ring
  rw [hswap]
  -- Step 2: Triangle inequality + Cauchy-Schwarz over `(r, t)` + `hPrimal`
  let F₁ : ℕ → ℕ → ℝ := fun r t =>
    ‖∑ p₁ ∈ S₁, if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0‖
  let F₂ : ℕ → ℕ → ℝ := fun r t =>
    ‖∑ p₂ ∈ S₂, if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0‖
  have htri : ‖∑ r ∈ Dsub, w r * ∑ t ∈ Finset.range r, (jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℂ) *
        (∑ p₁ ∈ S₁, if (r : ℤ) ∣ (p₁.2 - (t : ℤ) * p₁.1) then β₁ p₁ * (jacobiSym p₁.1 r : ℂ) else 0) *
        (∑ p₂ ∈ S₂, if (r : ℤ) ∣ (p₂.2 - (t : ℤ) * p₂.1) then β₂ p₂ * (jacobiSym p₂.1 r : ℂ) else 0)‖ ≤
      ∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t * F₂ r t := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun r => ∑ t ∈ Finset.range r, F₁ r t * F₂ r t) (fun r _ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    rw [norm_mul]
    refine (mul_le_mul (hw r) (norm_sum_le _ _) (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have hj : |(jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r with h | h | h <;> (rw [h]; norm_num)
    calc |(jacobiSym ((v₁.1 + (t : ℤ) * v₂.1) ^ 2) r : ℝ)| * F₁ r t * F₂ r t
        ≤ 1 * F₁ r t * F₂ r t := by gcongr
      _ = F₁ r t * F₂ r t := by ring
  have hcs : (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t * F₂ r t) ≤
      Real.sqrt (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t ^ 2) *
      Real.sqrt (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₂ r t ^ 2) := by
    let idx := Dset.sigma (fun r => Finset.range r)
    have hL : (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t * F₂ r t) = ∑ x ∈ idx, F₁ x.1 x.2 * F₂ x.1 x.2 :=
      (Finset.sum_sigma Dset (fun r => Finset.range r) (fun x => F₁ x.1 x.2 * F₂ x.1 x.2)).symm
    have hR1 : (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t ^ 2) = ∑ x ∈ idx, F₁ x.1 x.2 ^ 2 :=
      (Finset.sum_sigma Dset (fun r => Finset.range r) (fun x => F₁ x.1 x.2 ^ 2)).symm
    have hR2 : (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₂ r t ^ 2) = ∑ x ∈ idx, F₂ x.1 x.2 ^ 2 :=
      (Finset.sum_sigma Dset (fun r => Finset.range r) (fun x => F₂ x.1 x.2 ^ 2)).symm
    rw [hL, hR1, hR2, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq idx (fun x => F₁ x.1 x.2) (fun x => F₂ x.1 x.2))
  let L_f := 2 * M + 2
  let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
  let M_qls : ℝ := (D₀ : ℝ) +
    4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
      ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
  let B_tot : ℝ :=
    8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
        48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
  have hB_nn : 0 ≤ B_tot := by positivity
  have hL2 : ∀ (S : Finset (ℤ × ℤ)) (hS : S ⊆ Box) (β : ℤ × ℤ → ℂ) (hβ : ∀ p, ‖β p‖ ≤ 1),
      (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
        ‖∑ p ∈ S, if (r : ℤ) ∣ (p.2 - (t : ℤ) * p.1) then β p * (jacobiSym p.1 r : ℂ) else 0‖ ^ 2) ≤
      B_tot * (S.card : ℝ) := by
    intro S hS β hβ
    let α' : ℤ × ℤ → ℂ := fun p => if p ∈ S then β p else 0
    have hpr := hPrimal (T_τ' := T_τ) hM hR hD₀ hD₀_le α'
    have hrew : (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
        ‖∑ p ∈ S, if (r : ℤ) ∣ (p.2 - (t : ℤ) * p.1) then β p * (jacobiSym p.1 r : ℂ) else 0‖ ^ 2) =
        ∑ r ∈ Dset, ∑ t ∈ Finset.range r,
          ‖∑ p ∈ Box, if (r : ℤ) ∣ (p.2 - (t : ℤ) * p.1) then α' p * (jacobiSym p.1 r : ℂ) else 0‖ ^ 2 := by
      refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun t _ => congr_arg (· ^ 2) (congr_arg norm ?_)))
      rw [← Finset.sum_subset hS]
      · refine Finset.sum_congr rfl (fun p hp => by dsimp only [α']; simp [hp])
      · intro p _ hnot; dsimp only [α']; simp [hnot]
    have hnorm : (∑ p ∈ Box, ‖α' p‖ ^ 2) ≤ (S.card : ℝ) := by
      rw [← Finset.sum_subset hS (fun p _ hnot => by dsimp only [α']; simp [hnot])]
      calc (∑ p ∈ S, ‖α' p‖ ^ 2) ≤ ∑ _p ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun p hp => by
            dsimp only [α']; rw [if_pos hp]; have h1 := hβ p; nlinarith [norm_nonneg (β p)])
        _ = (S.card : ℝ) := by simp
    rw [hrew]
    exact hpr.trans (mul_le_mul_of_nonneg_left hnorm hB_nn)
  have h1 := hL2 S₁ hS₁ β₁ hβ₁
  have h2 := hL2 S₂ hS₂ β₂ hβ₂
  calc ‖_‖ ≤ ∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t * F₂ r t := htri
    _ ≤ Real.sqrt (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₁ r t ^ 2) *
        Real.sqrt (∑ r ∈ Dset, ∑ t ∈ Finset.range r, F₂ r t ^ 2) := hcs
    _ ≤ Real.sqrt (B_tot * (S₁.card : ℝ)) * Real.sqrt (B_tot * (S₂.card : ℝ)) :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) := by
        rw [Real.sqrt_mul hB_nn, Real.sqrt_mul hB_nn, Real.sqrt_mul (Nat.cast_nonneg _)]
        have hsq : Real.sqrt B_tot * Real.sqrt B_tot = B_tot := Real.mul_self_sqrt hB_nn
        calc Real.sqrt B_tot * Real.sqrt (S₁.card : ℝ) * (Real.sqrt B_tot * Real.sqrt (S₂.card : ℝ))
            = (Real.sqrt B_tot * Real.sqrt B_tot) * (Real.sqrt (S₁.card : ℝ) * Real.sqrt (S₂.card : ℝ)) := by ring
          _ = B_tot * (Real.sqrt (S₁.card : ℝ) * Real.sqrt (S₂.card : ℝ)) := by rw [hsq]

/-! ### Section 3: Gaussian-Mellin + Whitney + Binomial Bilinear Bound -/

/-- Elementary Gaussian-exponential integral bound:
`(1 / (2 √π)) * ∫ ξ in Icc (-T) T, exp(-ξ^2 / 4) * 2^|ξ| ≤ 12`. -/
lemma integral_gauss_mul_two_pow_abs_le {T : ℝ} (hT : 0 ≤ T) :
    (1 / (2 * Real.sqrt Real.pi)) *
      ∫ ξ in Set.Icc (-T) T, Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ| ≤ 12 := by
  have hpt : ∀ ξ : ℝ, Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ| ≤ Real.exp 2 * Real.exp (-(ξ ^ 2 / 8)) := by
    intro ξ
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have h2 : (2 : ℝ) ^ |ξ| ≤ Real.exp |ξ| := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg ξ])
    calc Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|
        ≤ Real.exp (-(ξ ^ 2 / 4)) * Real.exp |ξ| := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      _ = Real.exp (-(ξ ^ 2 / 4) + |ξ|) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 - ξ ^ 2 / 8) := Real.exp_le_exp.mpr (by
            have hsq : 0 ≤ (|ξ| - 4) ^ 2 := sq_nonneg _
            have habs2 : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
            nlinarith)
      _ = Real.exp 2 * Real.exp (-(ξ ^ 2 / 8)) := by rw [sub_eq_add_neg, Real.exp_add]
  have hint_g : Integrable (fun ξ : ℝ => Real.exp 2 * Real.exp (-(ξ ^ 2 / 8))) := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)
    simpa [div_eq_mul_inv, mul_comm] using h.const_mul (Real.exp 2)
  have hint_l : IntegrableOn (fun ξ : ℝ => Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|) (Set.Icc (-T) T) := by
    have hcont : Continuous (fun ξ : ℝ => Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|) :=
      (Real.continuous_exp.comp (by fun_prop)).mul
        ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp continuous_abs)
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hle1 : (∫ ξ in Set.Icc (-T) T, Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|) ≤
      ∫ ξ : ℝ, Real.exp 2 * Real.exp (-(ξ ^ 2 / 8)) := by
    calc (∫ ξ in Set.Icc (-T) T, Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|)
        ≤ ∫ ξ in Set.Icc (-T) T, Real.exp 2 * Real.exp (-(ξ ^ 2 / 8)) :=
          setIntegral_mono_on hint_l hint_g.integrableOn measurableSet_Icc (fun ξ _ => hpt ξ)
      _ ≤ ∫ ξ : ℝ, Real.exp 2 * Real.exp (-(ξ ^ 2 / 8)) :=
          setIntegral_le_integral hint_g (Filter.Eventually.of_forall (fun ξ => by positivity))
  have hval : (∫ ξ : ℝ, Real.exp 2 * Real.exp (-(ξ ^ 2 / 8))) = Real.exp 2 * Real.sqrt (8 * Real.pi) := by
    rw [integral_const_mul]
    have hg := integral_gaussian (1 / 8 : ℝ)
    have hrew : (fun x : ℝ => Real.exp (-(x ^ 2 / 8))) = (fun x : ℝ => Real.exp (-(1 / 8) * x ^ 2)) := by
      ext x; ring_nf
    rw [hrew, hg]
    congr 1; field_simp
  have he2 : Real.exp 2 < 8 := by
    have he := Real.exp_one_lt_d9
    calc Real.exp 2 = Real.exp (1 + 1) := by norm_num
      _ = Real.exp 1 * Real.exp 1 := Real.exp_add 1 1
      _ < 2.7182818286 * 2.7182818286 := mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
      _ < 8 := by norm_num
  have hsq8 : Real.sqrt (8 * Real.pi) / (2 * Real.sqrt Real.pi) = Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h8]
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi]
  have hsq2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  calc (1 / (2 * Real.sqrt Real.pi)) * (∫ ξ in Set.Icc (-T) T, Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|)
      ≤ (1 / (2 * Real.sqrt Real.pi)) * (Real.exp 2 * Real.sqrt (8 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (hval ▸ hle1) (by positivity)
    _ = Real.exp 2 * (Real.sqrt (8 * Real.pi) / (2 * Real.sqrt Real.pi)) := by ring
    _ = Real.exp 2 * Real.sqrt 2 := by rw [hsq8]
    _ ≤ 8 * (3 / 2) := mul_le_mul he2.le hsq2.le (Real.sqrt_nonneg _) (by norm_num)
    _ = 12 := by norm_num

private lemma integrableOn_finset_sum_c {ι : Type*} {s : Set ℝ} (t : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ t, IntegrableOn (f i) s) :
    IntegrableOn (fun ξ => ∑ i ∈ t, f i ξ) s := by
  induction t using Finset.induction_on with
  | empty => simp [integrableOn_zero]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma setIntegral_finset_sum_c {ι : Type*} {s : Set ℝ} (t : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ t, IntegrableOn (f i) s) :
    (∫ ξ in s, ∑ i ∈ t, f i ξ) = ∑ i ∈ t, ∫ ξ in s, f i ξ := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha_int : IntegrableOn (f a) s := hf a (Finset.mem_insert_self _ _)
    have ht_int : IntegrableOn (fun ξ => ∑ i ∈ t, f i ξ) s :=
      integrableOn_finset_sum_c t f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add ha_int ht_int, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma whitney_block_coord_bounds {M J k δ m : ℕ} (hδ : 9 ≤ δ) {p : ℤ × ℤ}
    (hp1 : 1 ≤ p.1) (hp2 : |p.2| ≤ (M : ℤ)) (hm : slopeBin M J p / 2 ^ k = m) :
    let f_sl : ℝ := ((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)
    let h_step : ℝ := (2 ^ k : ℝ) / (2 ^ J : ℝ)
    let c_sc : ℝ := (δ : ℝ) * h_step
    0 ≤ (f_sl - (m : ℝ) * h_step) / c_sc ∧ (f_sl - (m : ℝ) * h_step) / c_sc ≤ 1 / 9 := by
  dsimp only
  set f_sl : ℝ := ((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)
  set h_step : ℝ := (2 ^ k : ℝ) / (2 ^ J : ℝ)
  set c_sc : ℝ := (δ : ℝ) * h_step
  have h0 : 0 ≤ f_sl := by
    have hu1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
    have hv1 : -(M : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (abs_le.mp hp2).1
    have hdiv : -(M : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    exact div_nonneg (by linarith) (by positivity)
  have ha_fl : (slopeBin M J p : ℝ) ≤ f_sl * (2 ^ J : ℝ) ∧
      f_sl * (2 ^ J : ℝ) < (slopeBin M J p : ℝ) + 1 := by
    have hprod_nn : 0 ≤ (2 ^ J : ℝ) * f_sl := mul_nonneg (by positivity) h0
    have h1 : (slopeBin M J p : ℝ) ≤ (2 ^ J : ℝ) * f_sl := Nat.floor_le hprod_nn
    have h2 : (2 ^ J : ℝ) * f_sl < (slopeBin M J p : ℝ) + 1 := Nat.lt_floor_add_one _
    exact ⟨by linarith, by linarith⟩
  have hdiv_lo : m * 2 ^ k ≤ slopeBin M J p := by
    rw [← hm, mul_comm]; exact Nat.mul_div_le _ _
  have hdiv_hi : slopeBin M J p + 1 ≤ (m + 1) * 2 ^ k := by
    have hlt : slopeBin M J p < (m + 1) * 2 ^ k := by
      rw [← hm, add_mul, one_mul, mul_comm]
      exact Nat.lt_mul_div_succ _ (by positivity)
    omega
  have hdiv_loR : (m : ℝ) * (2 ^ k : ℝ) ≤ (slopeBin M J p : ℝ) := by exact_mod_cast hdiv_lo
  have hdiv_hiR : (slopeBin M J p : ℝ) + 1 ≤ ((m : ℝ) + 1) * (2 ^ k : ℝ) := by exact_mod_cast hdiv_hi
  have h2J : (0 : ℝ) < (2 ^ J : ℝ) := by positivity
  have hfl1 : (m : ℝ) * h_step ≤ f_sl := by
    dsimp only [h_step]; rw [mul_div_assoc', div_le_iff₀ h2J]; linarith
  have hfl2 : f_sl < ((m : ℝ) + 1) * h_step := by
    dsimp only [h_step]; rw [mul_div_assoc', lt_div_iff₀ h2J]; linarith
  have hh_pos : 0 < h_step := by positivity
  have hδ9 : (9 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hc_pos : 0 < c_sc := mul_pos (by linarith) hh_pos
  constructor
  · exact div_nonneg (by linarith) hc_pos.le
  · rw [div_le_div_iff₀ hc_pos (by norm_num : (0 : ℝ) < 9), one_mul]
    dsimp only [c_sc]; nlinarith

set_option maxHeartbeats 600000 in
/-- Core Whitney + Gaussian-Mellin + binomial + QLS bound for positive-determinant pairs
`(p₁, p₂) ∈ S ×ˢ S` (`p₁.1, p₂.1 ∈ [1, M]`, `|p₁.2|, |p₂.2| ≤ M`, all primitive) and
dyadic `r ∈ oddSqfDyadicDiv R T_τ` coprime to `g`. -/
theorem seam_whitney_gaussian_bilinear_le {C_hb ε : ℝ} (hC : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {M R T_τ D₀ g J N : ℕ} (hM : 1 ≤ M) (hR : 1 ≤ R) (hD₀ : 1 ≤ D₀) (hD₀_le : D₀ ≤ 2 * R) (hg : 1 ≤ g)
    (hJ : 9 * (2 * M + 1) * M ^ 2 < 2 ^ J)
    {T_ξ K_scale : ℝ} (hTξ : 1 ≤ T_ξ) (hKscale : 0 < K_scale)
    (v₁ v₂ : ℤ × ℤ)
    {S : Finset (ℤ × ℤ)}
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ (M : ℤ) ∧ |p.2| ≤ (M : ℤ) ∧
      Int.gcd p.1 p.2 = 1 ∧ (g : ℤ) ∣ (p.1 * v₁.1 + p.2 * v₂.1))
    {β₁ β₂ : ℤ × ℤ → ℂ} (hβ₁ : ∀ p, ‖β₁ p‖ ≤ 1) (hβ₂ : ∀ p, ‖β₂ p‖ ≤ 1)
    {w_r : ℕ → ℂ} (hw : ∀ r, ‖w_r r‖ ≤ 1) :
    let Dsub := (oddSqfDyadicDiv R T_τ).filter (fun r => Nat.Coprime g r)
    let L_f := 2 * M + 2
    let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
    let M_qls : ℝ := (D₀ : ℝ) +
      4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
        ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
    let B_tot : ℝ :=
      8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
    let a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
    ‖∑ p₁ ∈ S, ∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
        β₁ p₁ * β₂ p₂ *
          ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
            w_r r *
            ((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) *
            (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      else 0‖ ≤
      216 * (J : ℝ) * B_tot * (S.card : ℝ) +
      (S.card : ℝ) ^ 2 * (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by
  dsimp only
  set Dset := oddSqfDyadicDiv R T_τ
  set Dsub := Dset.filter (fun r => Nat.Coprime g r)
  set a' : ℤ × ℤ → ℤ := fun p => (p.1 * v₁.1 + p.2 * v₂.1) / (g : ℤ)
  let L_f := 2 * M + 2
  let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
  let M_qls : ℝ := (D₀ : ℝ) +
    4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
      ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
  let B_tot : ℝ :=
    8 * (T_τ : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
        48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
    4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ : ℝ) / (R : ℝ)) * M_qls
  have hB_nn : 0 ≤ B_tot := by positivity
  have hDsub_card : (Dsub.card : ℝ) ≤ (R : ℝ) := by
    have hsub : Dsub ⊆ Finset.Icc R (2 * R - 1) := by
      intro r hr
      have h := (Finset.mem_filter.mp hr).1
      simp only [Dset, oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at h
      exact Finset.mem_Icc.mpr ⟨h.2.1, h.1.1.2⟩
    have hc : Dsub.card ≤ R := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast hc
  have hS_box : S ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro p hp
    rcases hS p hp with ⟨h1, h2, h3, _, _⟩
    rcases abs_le.mp h3 with ⟨h3a, h3b⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, Finset.mem_Icc.mpr ⟨h3a, h3b⟩⟩
  -- Step 1: Replace Gaussian weight by truncated Fourier integral on `Icc (-T_ξ) T_ξ`
  let F_int : ℝ → ℂ := fun ξ =>
    ∑ p₁ ∈ S, ∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
      β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
          w_r r *
          Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) *
          (jacobiSym (a' p₁ * a' p₂) r : ℂ)
    else 0
  let MainInt : ℂ := ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
    ∫ ξ in Set.Icc (-T_ξ) T_ξ, ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) * F_int ξ
  have htrunc_err :
      ‖(∑ p₁ ∈ S, ∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
          β₁ p₁ * β₂ p₂ *
            ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              w_r r *
              ((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) *
              (jacobiSym (a' p₁ * a' p₂) r : ℂ)
        else 0) - MainInt‖ ≤
      (S.card : ℝ) ^ 2 * (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4))) := by
    have hint_term : ∀ u : ℝ, IntegrableOn (fun ξ : ℝ => ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))) (Set.Icc (-T_ξ) T_ξ) := fun u => by
      have hc : Continuous (fun ξ : ℝ => ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * (u : ℂ))) := by fun_prop
      exact hc.continuousOn.integrableOn_compact isCompact_Icc
    have hMain_eq : MainInt =
        ∑ p₁ ∈ S, ∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
          β₁ p₁ * β₂ p₂ *
            ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              w_r r *
              (((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
                ∫ ξ in Set.Icc (-T_ξ) T_ξ, ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ))) *
              (jacobiSym (a' p₁ * a' p₂) r : ℂ)
        else 0 := by
      dsimp only [MainInt, F_int]
      have hpull : (∫ ξ in Set.Icc (-T_ξ) T_ξ, ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
          ∑ p₁ ∈ S, ∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ *
              ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0) =
          ∑ p₁ ∈ S, ∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ *
              ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                (∫ ξ in Set.Icc (-T_ξ) T_ξ, ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ))) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0 := by
        have hrew0 : (fun ξ : ℝ => ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
            ∑ p₁ ∈ S, ∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
              β₁ p₁ * β₂ p₂ *
                ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  w_r r *
                  Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)
            else 0) =
            (fun ξ : ℝ => ∑ p₁ ∈ S, ∑ p₂ ∈ S, ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
              (if 0 < z2Det p₁ p₂ then
                β₁ p₁ * β₂ p₂ *
                  ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_r r *
                    Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ)
              else 0)) := by ext ξ; simp_rw [Finset.mul_sum]
        have hint_p2 : ∀ p₁ p₂, IntegrableOn (fun ξ : ℝ => ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
            (if 0 < z2Det p₁ p₂ then
              β₁ p₁ * β₂ p₂ *
                ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  w_r r *
                  Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)
            else 0)) (Set.Icc (-T_ξ) T_ξ) := fun p₁ p₂ => by
          by_cases hpos : 0 < z2Det p₁ p₂
          · simp only [hpos, ↓reduceIte]
            have hrw : (fun ξ : ℝ => ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                (β₁ p₁ * β₂ p₂ *
                  ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                    w_r r *
                    Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) *
                    (jacobiSym (a' p₁ * a' p₂) r : ℂ))) =
                (fun ξ : ℝ => ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  (β₁ p₁ * β₂ p₂ * w_r r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)) *
                  (((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)))) := by
              ext ξ; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
            rw [hrw]
            exact integrableOn_finset_sum_c _ _ (fun r _ =>
              (hint_term (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))))).const_mul _)
          · simp only [hpos, ↓reduceIte, mul_zero]; exact integrableOn_zero
        rw [hrew0, setIntegral_finset_sum_c S _ (fun p₁ _ => integrableOn_finset_sum_c S _ (fun p₂ _ => hint_p2 p₁ p₂))]
        refine Finset.sum_congr rfl (fun p₁ _ => ?_)
        rw [setIntegral_finset_sum_c S _ (fun p₂ _ => hint_p2 p₁ p₂)]
        refine Finset.sum_congr rfl (fun p₂ _ => ?_)
        by_cases hpos : 0 < z2Det p₁ p₂
        · simp only [hpos, ↓reduceIte]
          have hrew : (fun ξ : ℝ => ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
              (β₁ p₁ * β₂ p₂ * ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ))) =
              (fun ξ : ℝ => ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                (β₁ p₁ * β₂ p₂ * w_r r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)) *
                (((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)))) := by
            ext ξ; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
          rw [hrew, setIntegral_finset_sum_c
            (Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs))
            (fun r ξ => (β₁ p₁ * β₂ p₂ * w_r r * (jacobiSym (a' p₁ * a' p₂) r : ℂ)) *
              (((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ))))
            (fun r _ => (hint_term (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))))).const_mul _)]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [integral_const_mul]; ring
        · simp only [hpos, ↓reduceIte, mul_zero, integral_zero]
      rw [hpull, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun p₂ _ => ?_)
      by_cases hpos : 0 < z2Det p₁ p₂
      · simp only [hpos, ↓reduceIte]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)
      · simp [hpos]
    rw [hMain_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_p1 : ∀ p₁ ∈ S,
        ‖(∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ *
              ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                ((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0) -
         (∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
            β₁ p₁ * β₂ p₂ *
              ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                w_r r *
                (((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
                  ∫ ξ in Set.Icc (-T_ξ) T_ξ, ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ))) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)
          else 0)‖ ≤ (S.card : ℝ) * (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4))) := by
      intro p₁ _
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ => (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)))) (fun p₂ _ => ?_)).trans (by rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; exact le_rfl)
      by_cases hpos : 0 < z2Det p₁ p₂
      · simp only [hpos, ↓reduceIte, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
        have hb12 : ‖β₁ p₁‖ * ‖β₂ p₂‖ ≤ 1 := by
          have := hβ₁ p₁; have := hβ₂ p₂; nlinarith [norm_nonneg (β₁ p₁), norm_nonneg (β₂ p₂)]
        calc ‖β₁ p₁‖ * ‖β₂ p₂‖ * ‖∑ r ∈ _, _‖
            ≤ 1 * ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                ‖w_r r *
                  ((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ) -
                 w_r r *
                  (((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
                    ∫ ξ in Set.Icc (-T_ξ) T_ξ, ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                      Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ))) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ :=
              mul_le_mul hb12 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
          _ = ∑ r ∈ _, _ := one_mul _
          _ ≤ ∑ _r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                (4 * Real.exp (-(T_ξ ^ 2 / 4))) := Finset.sum_le_sum (fun r _ => by
              have hfac : ∀ a b c d : ℂ, a * b * d - a * c * d = a * d * (b - c) := fun _ _ _ _ => by ring
              rw [hfac, norm_mul, norm_mul, Complex.norm_intCast]
              have hj : |(jacobiSym (a' p₁ * a' p₂) r : ℝ)| ≤ 1 := by
                rcases jacobiSym.trichotomy (a' p₁ * a' p₂) r with h | h | h <;> (rw [h]; norm_num)
              have hgf := gaussian_fourier_trunc_err (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) hTξ
              have hrew_int : (∫ ξ in Set.Icc (-T_ξ) T_ξ, ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) *
                    Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ))) =
                  ∫ ξ in Set.Icc (-T_ξ) T_ξ, Complex.exp (-(ξ : ℂ) ^ 2 / 4) *
                    Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) := by
                refine setIntegral_congr_fun measurableSet_Icc (fun ξ _ => ?_)
                congr 1; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
              rw [hrew_int]
              have hle1 : ‖w_r r‖ * |(jacobiSym (a' p₁ * a' p₂) r : ℝ)| ≤ 1 := by
                have := hw r; nlinarith [norm_nonneg (w_r r), abs_nonneg (jacobiSym (a' p₁ * a' p₂) r : ℝ)]
              have hgf' : ‖((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) -
                  ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
                    ∫ ξ in Set.Icc (-T_ξ) T_ξ, Complex.exp (-(ξ : ℂ) ^ 2 / 4) *
                      Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ))‖ ≤
                  4 * Real.exp (-(T_ξ ^ 2 / 4)) := by
                simpa [neg_div] using hgf
              calc ‖w_r r‖ * |(jacobiSym (a' p₁ * a' p₂) r : ℝ)| * ‖_‖
                  ≤ 1 * (4 * Real.exp (-(T_ξ ^ 2 / 4))) :=
                    mul_le_mul hle1 hgf' (norm_nonneg _) zero_le_one
                _ = 4 * Real.exp (-(T_ξ ^ 2 / 4)) := one_mul _)
          _ = (((Dsub.filter _).card : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)))) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4))) := by
              have hc : ((Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs)).card : ℝ) ≤ (R : ℝ) :=
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hDsub_card
              exact mul_le_mul_of_nonneg_right hc (by positivity)
      · simp only [hpos, ↓reduceIte, sub_self, norm_zero]; positivity
    calc (∑ p₁ ∈ S, ‖_‖) ≤ ∑ _p₁ ∈ S, ((S.card : ℝ) * (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)))) := Finset.sum_le_sum hper_p1
      _ = (S.card : ℝ) ^ 2 * (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4))) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 2: Pointwise bound on `‖F_int ξ‖` via Whitney + binomial + `seam_dyadic_jacobi_bilinear_le`
  have hF_bound : ∀ ξ : ℝ, ‖F_int ξ‖ ≤
      18 * (J : ℝ) * (2 : ℝ) ^ |ξ| * B_tot * (S.card : ℝ) +
      2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ) := by
    intro ξ
    let f_sl : ℤ × ℤ → ℝ := fun p => ((p.2 : ℝ) / (p.1 : ℝ) + (M : ℝ)) / (2 * (M : ℝ) + 1)
    let P_pos := (S ×ˢ S).filter (fun z => 0 < z2Det z.1 z.2)
    let G_pair : (ℤ × ℤ) → (ℤ × ℤ) → ℂ := fun p₁ p₂ =>
      β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
          w_r r *
          Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ))) : ℂ)) *
          (jacobiSym (a' p₁ * a' p₂) r : ℂ)
    have hF_eq : F_int ξ = ∑ z ∈ P_pos, G_pair z.1 z.2 := by
      dsimp only [F_int, P_pos, G_pair]
      rw [← Finset.sum_product', ← Finset.sum_filter]
    -- Whitney index set `W_idx`: `(k, δ, m₁)` with `k < J`, `9 ≤ δ ≤ 17`, `m₁ < 2^J`, `(m₁ + δ)/2 - m₁/2 ≤ 8`
    let W_idx := ((Finset.range J ×ˢ Finset.Icc 9 17) ×ˢ Finset.range (2 ^ J)).filter
      (fun idx => (idx.2 + idx.1.2) / 2 - idx.2 / 2 ≤ 8)
    let W_blk : ((ℕ × ℕ) × ℕ) → Finset ((ℤ × ℤ) × (ℤ × ℤ)) := fun idx =>
      (S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2)) ×ˢ
      (S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2 + idx.1.2))
    have hW_disj : (W_idx : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint W_blk := by
      intro idx₁ h₁ idx₂ h₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      rcases Finset.mem_product.mp hz₁ with ⟨hz1a, hz1b⟩
      rcases Finset.mem_product.mp hz₂ with ⟨hz2a, hz2b⟩
      have hp1 := hS z.1 (Finset.mem_filter.mp hz1a).1
      have hp2 := hS z.2 (Finset.mem_filter.mp hz1b).1
      have hws := whitney_slope_decomp hM hJ hp1.1 hp1.2.1 hp1.2.2.1 hp2.1 hp2.2.1 hp2.2.2.1
      set a := slopeBin M J z.1; set b := slopeBin M J z.2
      have h1_a : a / 2 ^ idx₁.1.1 = idx₁.2 := (Finset.mem_filter.mp hz1a).2
      have h1_b : b / 2 ^ idx₁.1.1 = idx₁.2 + idx₁.1.2 := (Finset.mem_filter.mp hz1b).2
      have h2_a : a / 2 ^ idx₂.1.1 = idx₂.2 := (Finset.mem_filter.mp hz2a).2
      have h2_b : b / 2 ^ idx₂.1.1 = idx₂.2 + idx₂.1.2 := (Finset.mem_filter.mp hz2b).2
      rcases Finset.mem_filter.mp h₁ with ⟨h1p, h1_8⟩
      rcases Finset.mem_filter.mp h₂ with ⟨h2p, h2_8⟩
      have h1k := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp h1p).1).1
      have h1d := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h1p).1).2
      have h2k := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp h2p).1).1
      have h2d := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp h2p).1).2
      have hab1 : 9 ≤ b / 2 ^ idx₁.1.1 - a / 2 ^ idx₁.1.1 ∧ b / 2 ^ (idx₁.1.1 + 1) - a / 2 ^ (idx₁.1.1 + 1) ≤ 8 := by
        have hdiv_s : ∀ x k : ℕ, x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := fun x k => by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        rw [hdiv_s, hdiv_s, h1_a, h1_b]; exact ⟨by omega, h1_8⟩
      have hab2 : 9 ≤ b / 2 ^ idx₂.1.1 - a / 2 ^ idx₂.1.1 ∧ b / 2 ^ (idx₂.1.1 + 1) - a / 2 ^ (idx₂.1.1 + 1) ≤ 8 := by
        have hdiv_s : ∀ x k : ℕ, x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := fun x k => by
          rw [pow_succ, Nat.div_div_eq_div_mul]
        rw [hdiv_s, hdiv_s, h2_a, h2_b]; exact ⟨by omega, h2_8⟩
      have hab_le : a ≤ b ∧ 9 ≤ b - a := by
        have hlt : a / 2 ^ idx₁.1.1 < b / 2 ^ idx₁.1.1 := by omega
        have hle : a ≤ b := by
          by_contra hgt; push_neg at hgt
          have := Nat.div_le_div_right (c := 2 ^ idx₁.1.1) hgt.le; omega
        have hanti := nat_div_pow_two_sub_antitone hle idx₁.1.1
        have hpow0 : b / 2 ^ 0 - a / 2 ^ 0 = b - a := by simp
        have hge9 : 9 ≤ b / 2 ^ 0 - a / 2 ^ 0 := le_trans hab1.1 (by
          have : ∀ k, b / 2 ^ k - a / 2 ^ k ≤ b / 2 ^ 0 - a / 2 ^ 0 := by
            intro k; induction k with
            | zero => exact le_rfl
            | succ k ih => exact (nat_div_pow_two_sub_antitone hle k).1.trans ih
          exact this idx₁.1.1)
        exact ⟨hle, by omega⟩
      have huniq := (whitney_nat_diff_ge_nine_iff_existsUnique hws.1.1 hws.1.2).mp hab_le
      rcases huniq with ⟨k₀, _, hk₀_uniq⟩
      have hk1 : idx₁.1.1 = k₀ := hk₀_uniq idx₁.1.1 ⟨h1k, hab1.1, hab1.2⟩
      have hk2 : idx₂.1.1 = k₀ := hk₀_uniq idx₂.1.1 ⟨h2k, hab2.1, hab2.2⟩
      have hk_eq : idx₁.1.1 = idx₂.1.1 := hk1.trans hk2.symm
      have hm_eq : idx₁.2 = idx₂.2 := by rw [← h1_a, ← h2_a, hk_eq]
      have hd_eq : idx₁.1.2 = idx₂.1.2 := by
        have : idx₁.2 + idx₁.1.2 = idx₂.2 + idx₂.1.2 := by rw [← h1_b, ← h2_b, hk_eq]
        omega
      exact hne (Prod.ext (Prod.ext hk_eq hd_eq) hm_eq)
    have hW_union : W_idx.biUnion W_blk = P_pos := by
      ext ⟨p₁, p₂⟩
      simp only [Finset.mem_biUnion, P_pos, W_blk, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨idx, hidx, ⟨hp1, ha⟩, ⟨hp2, hb⟩⟩
        have h1 := hS p₁ hp1; have h2 := hS p₂ hp2
        have hws := whitney_slope_decomp hM hJ h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1
        rcases Finset.mem_filter.mp hidx with ⟨hp_idx, _⟩
        have hd9 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp_idx).1).2).1
        have hlt : slopeBin M J p₁ / 2 ^ idx.1.1 < slopeBin M J p₂ / 2 ^ idx.1.1 := by omega
        have hle : slopeBin M J p₁ ≤ slopeBin M J p₂ := by
          by_contra hgt; push_neg at hgt
          have := Nat.div_le_div_right (c := 2 ^ idx.1.1) hgt.le; omega
        have hge9 : 9 ≤ slopeBin M J p₂ - slopeBin M J p₁ := by
          have hstep : ∀ k, slopeBin M J p₂ / 2 ^ k - slopeBin M J p₁ / 2 ^ k ≤
              slopeBin M J p₂ - slopeBin M J p₁ := by
            intro k; induction k with
            | zero => simp
            | succ k ih => exact (nat_div_pow_two_sub_antitone hle k).1.trans ih
          have := hstep idx.1.1; omega
        exact ⟨⟨hp1, hp2⟩, hws.2.1.mpr ⟨hle, hge9⟩⟩
      · rintro ⟨⟨hp1, hp2⟩, hpos⟩
        have h1 := hS p₁ hp1; have h2 := hS p₂ hp2
        have hws := whitney_slope_decomp hM hJ h1.1 h1.2.1 h1.2.2.1 h2.1 h2.2.1 h2.2.2.1
        rcases (whitney_nat_diff_ge_nine_iff_existsUnique hws.1.1 hws.1.2).mp (hws.2.1.mp hpos) with
          ⟨k, ⟨hkJ, hge9, hle8⟩, _⟩
        set m₁ := slopeBin M J p₁ / 2 ^ k
        set δ := slopeBin M J p₂ / 2 ^ k - m₁
        have hle_ab : slopeBin M J p₁ ≤ slopeBin M J p₂ := (hws.2.1.mp hpos).1
        have hm1_le : m₁ ≤ slopeBin M J p₂ / 2 ^ k := Nat.div_le_div_right hle_ab
        have hδ_le17 : δ ≤ 17 := by
          have hdiv_s : ∀ x : ℕ, x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := fun x => by
            rw [pow_succ, Nat.div_div_eq_div_mul]
          rw [hdiv_s, hdiv_s] at hle8; omega
        have hm1_lt : m₁ < 2 ^ J := lt_of_le_of_lt (Nat.div_le_self _ _) hws.1.1
        have heq_m2 : m₁ + δ = slopeBin M J p₂ / 2 ^ k := by omega
        have h8' : (m₁ + δ) / 2 - m₁ / 2 ≤ 8 := by
          have hdiv_s : ∀ x : ℕ, x / 2 ^ (k + 1) = (x / 2 ^ k) / 2 := fun x => by
            rw [pow_succ, Nat.div_div_eq_div_mul]
          rw [hdiv_s, hdiv_s] at hle8
          rw [heq_m2]; exact hle8
        refine ⟨((k, δ), m₁), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hkJ, Finset.mem_Icc.mpr ⟨by omega, hδ_le17⟩⟩,
            Finset.mem_range.mpr hm1_lt⟩, h8'⟩, ⟨hp1, rfl⟩, ⟨hp2, heq_m2.symm⟩⟩
    rw [hF_eq, ← hW_union, Finset.sum_biUnion hW_disj]
    -- Bound each Whitney block `idx = ((k, δ), m₁)` via binomial expansion + QLS!
    have hblk_bound : ∀ idx ∈ W_idx,
        ‖∑ z ∈ W_blk idx, G_pair z.1 z.2‖ ≤
          2 * (2 : ℝ) ^ |ξ| * B_tot *
            Real.sqrt (((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2)).card : ℝ) *
              ((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2 + idx.1.2)).card : ℝ)) +
          2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N *
            ((W_blk idx).card : ℝ) * (R : ℝ) := by
      intro idx hidx
      rcases Finset.mem_filter.mp hidx with ⟨hp_idx, _⟩
      have hkJ := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hp_idx).1).1
      have hδI := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp_idx).1).2
      set k := idx.1.1; set δ := idx.1.2; set m₁ := idx.2
      set S₁ := S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)
      set S₂ := S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)
      let h_step : ℝ := (2 ^ k : ℝ) / (2 ^ J : ℝ)
      let c_sc : ℝ := (δ : ℝ) * h_step
      let x_fn : ℤ × ℤ → ℝ := fun p => (f_sl p - (m₁ : ℝ) * h_step) / c_sc
      let y_fn : ℤ × ℤ → ℝ := fun p => (f_sl p - ((m₁ + δ : ℕ) : ℝ) * h_step) / c_sc
      let c_bin : ℕ → ℕ → ℂ := fun n j =>
        Ring.choose (Complex.I * (ξ : ℂ)) n * (Nat.choose n j : ℂ) * (-1 : ℂ) ^ (n - j) * ((1 / 9 : ℝ) : ℂ) ^ n
      let MainBlk : ℂ :=
        Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((2 * (M : ℝ) + 1) * c_sc / K_scale) : ℂ)) *
        ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), c_bin n j *
          ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂,
            (β₁ p₁ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₁.1 : ℝ) : ℂ)) * (((9 * x_fn p₁ : ℝ) : ℂ) ^ (n - j))) *
            (β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₂.1 : ℝ) : ℂ)) * (((9 * y_fn p₂ : ℝ) : ℂ) ^ j)) *
            ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
              (w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
              (jacobiSym (a' p₁ * a' p₂) r : ℂ)
      have hdiff_blk : ‖(∑ z ∈ W_blk idx, G_pair z.1 z.2) - MainBlk‖ ≤
          2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * ((W_blk idx).card : ℝ) * (R : ℝ) := by
        have hMain_rew : MainBlk = ∑ z ∈ W_blk idx,
            β₁ z.1 * β₂ z.2 *
              ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det z.1 z.2 ∧ Nat.Coprime r z.1.1.natAbs ∧ Nat.Coprime r z.2.1.natAbs),
                w_r r *
                (Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((2 * (M : ℝ) + 1) * c_sc / K_scale) : ℂ)) *
                 Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.1.1 : ℝ) : ℂ)) *
                 Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.2.1 : ℝ) : ℂ)) *
                 Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ))) *
                 (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1),
                    c_bin n j * (((9 * x_fn z.1 : ℝ) : ℂ) ^ (n - j)) * (((9 * y_fn z.2 : ℝ) : ℂ) ^ j))) *
                (jacobiSym (a' z.1 * a' z.2) r : ℂ) := by
          dsimp only [MainBlk, W_blk]
          have hsw1 : (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), c_bin n j *
              ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂,
                (β₁ p₁ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₁.1 : ℝ) : ℂ)) * (((9 * x_fn p₁ : ℝ) : ℂ) ^ (n - j))) *
                (β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₂.1 : ℝ) : ℂ)) * (((9 * y_fn p₂ : ℝ) : ℂ) ^ j)) *
                ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  (w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)) =
              ∑ z ∈ S₁ ×ˢ S₂, ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), c_bin n j *
                ((β₁ z.1 * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.1.1 : ℝ) : ℂ)) * (((9 * x_fn z.1 : ℝ) : ℂ) ^ (n - j))) *
                 (β₂ z.2 * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.2.1 : ℝ) : ℂ)) * (((9 * y_fn z.2 : ℝ) : ℂ) ^ j)) *
                 ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det z.1 z.2 ∧ Nat.Coprime r z.1.1.natAbs ∧ Nat.Coprime r z.2.1.natAbs),
                   (w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
                   (jacobiSym (a' z.1 * a' z.2) r : ℂ)) := by
            have ha : ∀ n ∈ Finset.range N,
                (∑ j ∈ Finset.range (n + 1), c_bin n j *
                  ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂,
                    (β₁ p₁ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₁.1 : ℝ) : ℂ)) * (((9 * x_fn p₁ : ℝ) : ℂ) ^ (n - j))) *
                    (β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₂.1 : ℝ) : ℂ)) * (((9 * y_fn p₂ : ℝ) : ℂ) ^ j)) *
                    ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                      (w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
                      (jacobiSym (a' p₁ * a' p₂) r : ℂ)) =
                ∑ z ∈ S₁ ×ˢ S₂, ∑ j ∈ Finset.range (n + 1), c_bin n j *
                  ((β₁ z.1 * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.1.1 : ℝ) : ℂ)) * (((9 * x_fn z.1 : ℝ) : ℂ) ^ (n - j))) *
                   (β₂ z.2 * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.2.1 : ℝ) : ℂ)) * (((9 * y_fn z.2 : ℝ) : ℂ) ^ j)) *
                   ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det z.1 z.2 ∧ Nat.Coprime r z.1.1.natAbs ∧ Nat.Coprime r z.2.1.natAbs),
                     (w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
                     (jacobiSym (a' z.1 * a' z.2) r : ℂ)) := fun n _ => by
              simp_rw [← Finset.sum_product' (s := S₁) (t := S₂), Finset.mul_sum]
              exact Finset.sum_comm
            rw [Finset.sum_congr rfl ha, Finset.sum_comm]
          rw [hsw1, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          -- Swap `r` outside `(n, j)`
          have hsw2 : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ → ℕ → ℂ,
              (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), ∑ r ∈ s, f n j r) =
              ∑ r ∈ s, ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), f n j r := fun s f => by
            rw [Finset.sum_comm]
            have h' : ∀ n ∈ Finset.range N, (∑ j ∈ Finset.range (n + 1), ∑ r ∈ s, f n j r) =
                ∑ r ∈ s, ∑ j ∈ Finset.range (n + 1), f n j r := fun _ _ => Finset.sum_comm
            rw [Finset.sum_comm, Finset.sum_congr rfl h', Finset.sum_comm]
          rw [hsw2]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun j _ => by ring))
        rw [hMain_rew, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ => 2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * (R : ℝ)) (fun z hz => ?_)).trans
          (by rw [Finset.sum_const, nsmul_eq_mul]; ring_nf; exact le_rfl)
        rcases Finset.mem_product.mp hz with ⟨hz1, hz2⟩
        have hp1 := hS z.1 (Finset.mem_filter.mp hz1).1
        have hp2 := hS z.2 (Finset.mem_filter.mp hz2).1
        have hws := whitney_slope_decomp hM hJ hp1.1 hp1.2.1 hp1.2.2.1 hp2.1 hp2.2.1 hp2.2.2.1
        have hm1_eq : slopeBin M J z.1 / 2 ^ k = m₁ := (Finset.mem_filter.mp hz1).2
        have hba : slopeBin M J z.2 / 2 ^ k = slopeBin M J z.1 / 2 ^ k + δ := by
          rw [hm1_eq, (Finset.mem_filter.mp hz2).2]
        have hdec := hws.2.2 k δ hkJ hδI.1 hδI.2 hba
        dsimp only at hdec
        rw [hm1_eq] at hdec
        have hx_abs : |x_fn z.1| ≤ 1 / 9 := abs_le.mpr ⟨by linarith [hdec.1.1], hdec.1.2⟩
        have hy_abs : |y_fn z.2| ≤ 1 / 9 := abs_le.mpr ⟨by linarith [hdec.2.1.1], hdec.2.1.2⟩
        have hdet_fac : (z2Det z.1 z.2 : ℝ) =
            (2 * (M : ℝ) + 1) * (z.1.1 : ℝ) * (z.2.1 : ℝ) * c_sc * (1 + (y_fn z.2 - x_fn z.1)) := hdec.2.2
        have h1yx_pos : 0 < 1 + (y_fn z.2 - x_fn z.1) := by
          have := abs_le.mp hx_abs; have := abs_le.mp hy_abs; linarith
        have hc_pos : 0 < c_sc := mul_pos (by exact_mod_cast (by omega : 0 < δ)) (by positivity)
        have hu1_pos : (0 : ℝ) < (z.1.1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < z.1.1)
        have hu2_pos : (0 : ℝ) < (z.2.1 : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < z.2.1)
        dsimp only [G_pair]
        rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_mul]
        have hb12 : ‖β₁ z.1‖ * ‖β₂ z.2‖ ≤ 1 := by
          have := hβ₁ z.1; have := hβ₂ z.2; nlinarith [norm_nonneg (β₁ z.1), norm_nonneg (β₂ z.2)]
        refine (mul_le_mul hb12 (norm_sum_le _ _) (norm_nonneg _) zero_le_one).trans ?_
        rw [one_mul]
        refine (Finset.sum_le_sum (g := fun _ => 2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N) (fun r hr => ?_)).trans ?_
        · have hr_pos : (0 : ℝ) < (r : ℝ) := by
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
            simp only [Dset, oddSqfDyadicDiv, oddSqf, Finset.mem_filter, Finset.mem_Icc] at h
            have : 1 ≤ r := h.1.1.1; positivity
          have hlog_split : Real.log ((z2Det z.1 z.2 : ℝ) / (K_scale * (r : ℝ))) =
              Real.log ((2 * (M : ℝ) + 1) * c_sc / K_scale) + Real.log (z.1.1 : ℝ) +
              Real.log (z.2.1 : ℝ) - Real.log (r : ℝ) + Real.log (1 + (y_fn z.2 - x_fn z.1)) := by
            rw [hdet_fac]
            have hrew : (2 * (M : ℝ) + 1) * (z.1.1 : ℝ) * (z.2.1 : ℝ) * c_sc * (1 + (y_fn z.2 - x_fn z.1)) /
                (K_scale * (r : ℝ)) =
                (((2 * (M : ℝ) + 1) * c_sc / K_scale) * (z.1.1 : ℝ) * (z.2.1 : ℝ) / (r : ℝ)) *
                (1 + (y_fn z.2 - x_fn z.1)) := by ring
            rw [hrew, Real.log_mul (by positivity) h1yx_pos.ne',
              Real.log_div (by positivity) hr_pos.ne',
              Real.log_mul (by positivity) hu2_pos.ne',
              Real.log_mul (by positivity) hu1_pos.ne']
          have hexp_split :
              Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((z2Det z.1 z.2 : ℝ) / (K_scale * (r : ℝ))) : ℂ)) =
              (Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((2 * (M : ℝ) + 1) * c_sc / K_scale) : ℂ)) *
               Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.1.1 : ℝ) : ℂ)) *
               Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.2.1 : ℝ) : ℂ)) *
               Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
              Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (1 + (y_fn z.2 - x_fn z.1)) : ℂ)) := by
            rw [hlog_split]; push_cast
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
            congr 1; ring
          rw [hexp_split]
          have hfac : ∀ a u v w' d : ℂ, a * (u * v) * d - a * (u * w') * d = (a * d * u) * (v - w') :=
            fun _ _ _ _ _ => by ring
          rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_intCast]
          have hu_norm : ‖Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((2 * (M : ℝ) + 1) * c_sc / K_scale) : ℂ)) *
               Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.1.1 : ℝ) : ℂ)) *
               Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (z.2.1 : ℝ) : ℂ)) *
               Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))‖ = 1 := by
            have hI : ∀ t : ℝ, ‖Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := fun t => by
              rw [show Complex.I * (ξ : ℂ) * (t : ℂ) = ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            have hIn : ∀ t : ℝ, ‖Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))‖ = 1 := fun t => by
              rw [show -(Complex.I * (ξ : ℂ) * (t : ℂ)) = ((-(ξ * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [norm_mul, norm_mul, norm_mul, hI, hI, hI, hIn]; norm_num
          have hj : |(jacobiSym (a' z.1 * a' z.2) r : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy (a' z.1 * a' z.2) r with h | h | h <;> (rw [h]; norm_num)
          have hle1 : ‖w_r r‖ * |(jacobiSym (a' z.1 * a' z.2) r : ℝ)| * 1 ≤ 1 := by
            have := hw r; nlinarith [norm_nonneg (w_r r), abs_nonneg (jacobiSym (a' z.1 * a' z.2) r : ℝ)]
          rw [hu_norm]
          calc ‖w_r r‖ * |(jacobiSym (a' z.1 * a' z.2) r : ℝ)| * 1 * ‖_‖
              ≤ 1 * (2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N) :=
                mul_le_mul hle1 (one_add_sub_cpow_approx hx_abs hy_abs N) (norm_nonneg _) zero_le_one
            _ = 2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N := one_mul _
        · rw [Finset.sum_const, nsmul_eq_mul]
          have hc : ((Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det z.1 z.2 ∧ Nat.Coprime r z.1.1.natAbs ∧ Nat.Coprime r z.2.1.natAbs)).card : ℝ) ≤ (R : ℝ) :=
            (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hDsub_card
          calc ((Dsub.filter _).card : ℝ) * (2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N)
              ≤ (R : ℝ) * (2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = 2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * (R : ℝ) := by ring
      have hMain_bound : ‖MainBlk‖ ≤
          2 * (2 : ℝ) ^ |ξ| * B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) := by
        dsimp only [MainBlk]
        rw [norm_mul]
        have hce : ‖Complex.exp (Complex.I * (ξ : ℂ) * (Real.log ((2 * (M : ℝ) + 1) * c_sc / K_scale) : ℂ))‖ = 1 := by
          rw [show Complex.I * (ξ : ℂ) * (Real.log ((2 * (M : ℝ) + 1) * c_sc / K_scale) : ℂ) =
              ((ξ * Real.log ((2 * (M : ℝ) + 1) * c_sc / K_scale) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hce, one_mul]
        refine (norm_sum_le _ _).trans ?_
        have hper_nj : ∀ n ∈ Finset.range N, ∀ j ∈ Finset.range (n + 1),
            ‖c_bin n j * ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂,
              (β₁ p₁ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₁.1 : ℝ) : ℂ)) * (((9 * x_fn p₁ : ℝ) : ℂ) ^ (n - j))) *
              (β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₂.1 : ℝ) : ℂ)) * (((9 * y_fn p₂ : ℝ) : ℂ) ^ j)) *
              ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                (w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
                (jacobiSym (a' p₁ * a' p₂) r : ℂ)‖ ≤
            ‖c_bin n j‖ * (B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) := by
          intro n _ j _
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          let β₁' : ℤ × ℤ → ℂ := fun p => if p ∈ S₁ then
            β₁ p * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p.1 : ℝ) : ℂ)) * (((9 * x_fn p : ℝ) : ℂ) ^ (n - j)) else 0
          let β₂' : ℤ × ℤ → ℂ := fun p => if p ∈ S₂ then
            β₂ p * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p.1 : ℝ) : ℂ)) * (((9 * y_fn p : ℝ) : ℂ) ^ j) else 0
          have hrew : (∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂,
                (β₁ p₁ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₁.1 : ℝ) : ℂ)) * (((9 * x_fn p₁ : ℝ) : ℂ) ^ (n - j))) *
                (β₂ p₂ * Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p₂.1 : ℝ) : ℂ)) * (((9 * y_fn p₂ : ℝ) : ℂ) ^ j)) *
                ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  (w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ)) =
              ∑ p₁ ∈ S₁, ∑ p₂ ∈ S₂, β₁' p₁ * β₂' p₂ *
                ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
                  (w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))) *
                  (jacobiSym (a' p₁ * a' p₂) r : ℂ) :=
            Finset.sum_congr rfl (fun p₁ hp₁ => Finset.sum_congr rfl (fun p₂ hp₂ => by dsimp only [β₁', β₂']; simp [hp₁, hp₂]))
          rw [hrew]
          have hβ₁' : ∀ p, ‖β₁' p‖ ≤ 1 := by
            intro p; dsimp only [β₁']; split_ifs with hp
            · have hpS := hS p (Finset.mem_filter.mp hp).1
              have hhm := (Finset.mem_filter.mp hp).2
              have hx_bounds : 0 ≤ x_fn p ∧ x_fn p ≤ 1 / 9 :=
                whitney_block_coord_bounds hδI.1 hpS.1 hpS.2.2.1 hhm
              have h9x : ‖((9 * x_fn p : ℝ) : ℂ) ^ (n - j)‖ ≤ 1 := by
                rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hx_bounds.1])]
                exact pow_le_one₀ (by linarith [hx_bounds.1]) (by linarith [hx_bounds.2])
              have he1 : ‖Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p.1 : ℝ) : ℂ))‖ = 1 := by
                rw [show Complex.I * (ξ : ℂ) * (Real.log (p.1 : ℝ) : ℂ) =
                    ((ξ * Real.log (p.1 : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
                exact Complex.norm_exp_ofReal_mul_I _
              rw [norm_mul, norm_mul, he1, mul_one]
              exact mul_le_one₀ (hβ₁ p) (norm_nonneg _) h9x
            · simp
          have hβ₂' : ∀ p, ‖β₂' p‖ ≤ 1 := by
            intro p; dsimp only [β₂']; split_ifs with hp
            · have hpS := hS p (Finset.mem_filter.mp hp).1
              have hhm := (Finset.mem_filter.mp hp).2
              have hy_bounds : 0 ≤ y_fn p ∧ y_fn p ≤ 1 / 9 :=
                whitney_block_coord_bounds hδI.1 hpS.1 hpS.2.2.1 hhm
              have h9y : ‖((9 * y_fn p : ℝ) : ℂ) ^ j‖ ≤ 1 := by
                rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith [hy_bounds.1])]
                exact pow_le_one₀ (by linarith [hy_bounds.1]) (by linarith [hy_bounds.2])
              have he2 : ‖Complex.exp (Complex.I * (ξ : ℂ) * (Real.log (p.1 : ℝ) : ℂ))‖ = 1 := by
                rw [show Complex.I * (ξ : ℂ) * (Real.log (p.1 : ℝ) : ℂ) =
                    ((ξ * Real.log (p.1 : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
                exact Complex.norm_exp_ofReal_mul_I _
              rw [norm_mul, norm_mul, he2, mul_one]
              exact mul_le_one₀ (hβ₂ p) (norm_nonneg _) h9y
            · simp
          have hw' : ∀ r, ‖w_r r * Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))‖ ≤ 1 := by
            intro r
            have her : ‖Complex.exp (-(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)))‖ = 1 := by
              rw [show -(Complex.I * (ξ : ℂ) * (Real.log (r : ℝ) : ℂ)) =
                  ((-(ξ * Real.log (r : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
              exact Complex.norm_exp_ofReal_mul_I _
            rw [norm_mul, her, mul_one]
            exact hw r
          exact seam_dyadic_jacobi_bilinear_le hC hε hPrimal hM hR hD₀ hD₀_le hg v₁ v₂
            ((Finset.filter_subset _ _).trans hS_box) ((Finset.filter_subset _ _).trans hS_box)
            (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).2.2.2.1, (hS p (Finset.mem_filter.mp hp).1).2.2.2.2⟩)
            (fun p hp => ⟨(hS p (Finset.mem_filter.mp hp).1).2.2.2.1, (hS p (Finset.mem_filter.mp hp).1).2.2.2.2⟩)
            hβ₁' hβ₂' hw'
        calc (∑ n ∈ Finset.range N, ‖∑ j ∈ Finset.range (n + 1), _‖)
            ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1),
                ‖c_bin n j‖ * (B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) :=
              Finset.sum_le_sum (fun n hn => (norm_sum_le _ _).trans
                (Finset.sum_le_sum (fun j hj => hper_nj n hn j hj)))
          _ = (∑ n ∈ Finset.range N, ∑ j ∈ Finset.range (n + 1), ‖c_bin n j‖) *
                (B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => (Finset.sum_mul _ _ _).symm)
          _ ≤ (2 * (2 : ℝ) ^ |ξ|) * (B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ))) :=
              mul_le_mul_of_nonneg_right (one_add_sub_cpow_l1_le ξ N) (by positivity)
          _ = 2 * (2 : ℝ) ^ |ξ| * B_tot * Real.sqrt ((S₁.card : ℝ) * (S₂.card : ℝ)) := by ring
      calc ‖∑ z ∈ W_blk idx, G_pair z.1 z.2‖
          = ‖MainBlk + ((∑ z ∈ W_blk idx, G_pair z.1 z.2) - MainBlk)‖ := by ring_nf
        _ ≤ ‖MainBlk‖ + ‖(∑ z ∈ W_blk idx, G_pair z.1 z.2) - MainBlk‖ := norm_add_le _ _
        _ ≤ _ := add_le_add hMain_bound hdiff_blk
    -- Sum `hblk_bound` over `idx ∈ W_idx`!
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hblk_bound).trans ?_)
    rw [Finset.sum_add_distrib]
    have hsum_main :
        (∑ idx ∈ W_idx, 2 * (2 : ℝ) ^ |ξ| * B_tot *
          Real.sqrt (((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2)).card : ℝ) *
            ((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2 + idx.1.2)).card : ℝ))) ≤
        18 * (J : ℝ) * (2 : ℝ) ^ |ξ| * B_tot * (S.card : ℝ) := by
      rw [← Finset.mul_sum]
      have hsub_idx : W_idx ⊆ (Finset.range J ×ˢ Finset.Icc 9 17) ×ˢ Finset.range (2 ^ J) :=
        Finset.filter_subset _ _
      have h1 : (∑ idx ∈ W_idx,
            Real.sqrt (((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2)).card : ℝ) *
              ((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2 + idx.1.2)).card : ℝ))) ≤
          ∑ k ∈ Finset.range J, ∑ δ ∈ Finset.Icc 9 17, ∑ m₁ ∈ Finset.range (2 ^ J),
            Real.sqrt (((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)).card : ℝ) *
              ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)).card : ℝ)) := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun idx : (ℕ × ℕ) × ℕ =>
            Real.sqrt (((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2)).card : ℝ) *
              ((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2 + idx.1.2)).card : ℝ)))
          hsub_idx (fun _ _ _ => Real.sqrt_nonneg _)
        rw [Finset.sum_product, Finset.sum_product] at hle; exact hle
      have hper_kd : ∀ k ∈ Finset.range J, ∀ δ ∈ Finset.Icc 9 17,
          (∑ m₁ ∈ Finset.range (2 ^ J),
            Real.sqrt (((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)).card : ℝ) *
              ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)).card : ℝ))) ≤ (S.card : ℝ) := by
        intro k _ δ _
        have hcs_m : (∑ m₁ ∈ Finset.range (2 ^ J),
            Real.sqrt ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)).card : ℝ) *
            Real.sqrt ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)).card : ℝ)) ≤
            Real.sqrt ((∑ m₁ ∈ Finset.range (2 ^ J), ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)).card : ℝ)) *
              (∑ m₁ ∈ Finset.range (2 ^ J), ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)).card : ℝ))) := by
          apply Real.le_sqrt_of_sq_le
          have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 ^ J))
            (fun m₁ => Real.sqrt ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)).card : ℝ))
            (fun m₁ => Real.sqrt ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)).card : ℝ))
          simpa [Real.sq_sqrt (Nat.cast_nonneg _)] using h
        have hdisj_card : ∀ shift : ℕ,
            (∑ m₁ ∈ Finset.range (2 ^ J), ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + shift)).card : ℝ)) ≤
            (S.card : ℝ) := by
          intro shift
          have hdisj : ((Finset.range (2 ^ J)) : Set ℕ).PairwiseDisjoint
              (fun m₁ => S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + shift)) := by
            intro a _ b _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp1 hp2
            have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
            omega
          have hcN : (∑ m₁ ∈ Finset.range (2 ^ J), (S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + shift)).card) ≤ S.card := by
            rw [← Finset.card_biUnion hdisj]
            exact Finset.card_le_card (Finset.biUnion_subset.mpr (fun _ _ => Finset.filter_subset _ _))
          exact_mod_cast hcN
        calc (∑ m₁ ∈ Finset.range (2 ^ J),
              Real.sqrt (((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)).card : ℝ) *
                ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)).card : ℝ)))
            = ∑ m₁ ∈ Finset.range (2 ^ J),
                Real.sqrt ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)).card : ℝ) *
                Real.sqrt ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)).card : ℝ) :=
              Finset.sum_congr rfl (fun _ _ => Real.sqrt_mul (Nat.cast_nonneg _) _)
          _ ≤ Real.sqrt ((∑ m₁ ∈ Finset.range (2 ^ J), ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁)).card : ℝ)) *
                (∑ m₁ ∈ Finset.range (2 ^ J), ((S.filter (fun p => slopeBin M J p / 2 ^ k = m₁ + δ)).card : ℝ))) := hcs_m
          _ ≤ Real.sqrt ((S.card : ℝ) * (S.card : ℝ)) := Real.sqrt_le_sqrt (mul_le_mul
                (by simpa using hdisj_card 0) (hdisj_card δ)
                (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
          _ = (S.card : ℝ) := Real.sqrt_mul_self (Nat.cast_nonneg _)
      have htot : (∑ idx ∈ W_idx,
            Real.sqrt (((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2)).card : ℝ) *
              ((S.filter (fun p => slopeBin M J p / 2 ^ idx.1.1 = idx.2 + idx.1.2)).card : ℝ))) ≤
          9 * (J : ℝ) * (S.card : ℝ) := by
        calc _ ≤ ∑ k ∈ Finset.range J, ∑ _δ ∈ Finset.Icc 9 17, (S.card : ℝ) :=
              h1.trans (Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun δ hδ => hper_kd k hk δ hδ)))
          _ = 9 * (J : ℝ) * (S.card : ℝ) := by
              simp only [Finset.sum_const, Nat.card_Icc, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      calc (2 * (2 : ℝ) ^ |ξ| * B_tot) * ∑ idx ∈ W_idx, _
          ≤ (2 * (2 : ℝ) ^ |ξ| * B_tot) * (9 * (J : ℝ) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
        _ = 18 * (J : ℝ) * (2 : ℝ) ^ |ξ| * B_tot * (S.card : ℝ) := by ring
    have hsum_err :
        (∑ idx ∈ W_idx, 2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * ((W_blk idx).card : ℝ) * (R : ℝ)) ≤
        2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ) := by
      have hcard_sum : (∑ idx ∈ W_idx, ((W_blk idx).card : ℝ)) ≤ (S.card : ℝ) ^ 2 := by
        have hcN : (∑ idx ∈ W_idx, (W_blk idx).card) ≤ S.card ^ 2 := by
          rw [← Finset.card_biUnion hW_disj, hW_union]
          exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_product, sq])
        exact_mod_cast hcN
      calc (∑ idx ∈ W_idx, 2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * ((W_blk idx).card : ℝ) * (R : ℝ))
          = (2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * (R : ℝ)) * ∑ idx ∈ W_idx, ((W_blk idx).card : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * (R : ℝ)) * (S.card : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hcard_sum (by positivity)
        _ = 2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ) := by ring
    exact add_le_add hsum_main hsum_err
  -- Step 3: Integrate `hF_bound` over `Icc (-T_ξ) T_ξ` via `integral_gauss_mul_two_pow_abs_le`
  have hMain_norm : ‖MainInt‖ ≤
      216 * (J : ℝ) * B_tot * (S.card : ℝ) + (S.card : ℝ) ^ 2 * (R : ℝ) * (24 * (1 / 2 : ℝ) ^ N) := by
    dsimp only [MainInt]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt Real.pi))]
    have hcont_sum : ∀ {ι : Type} (t : Finset ι) (f : ι → ℝ → ℂ),
        (∀ i ∈ t, Continuous (f i)) → Continuous (fun ξ => ∑ i ∈ t, f i ξ) := by
      intro ι t f hf
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    have hcont_F : Continuous F_int := by
      dsimp only [F_int]
      refine hcont_sum _ _ (fun p₁ _ => hcont_sum _ _ (fun p₂ _ => ?_))
      split_ifs
      · refine continuous_const.mul (hcont_sum _ _ (fun r _ => ?_))
        fun_prop
      · exact continuous_const
    have hcont_expC : Continuous (fun ξ : ℝ => ((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))
    have hint_n : IntegrableOn (fun ξ : ℝ => ‖((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) * F_int ξ‖) (Set.Icc (-T_ξ) T_ξ) :=
      ((hcont_expC.mul hcont_F).norm).continuousOn.integrableOn_compact isCompact_Icc
    have hint_rhs : IntegrableOn (fun ξ : ℝ =>
        (18 * (J : ℝ) * B_tot * (S.card : ℝ) + 2 * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ)) *
        (Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|)) (Set.Icc (-T_ξ) T_ξ) := by
      have hc : Continuous (fun ξ : ℝ => Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|) :=
        (Real.continuous_exp.comp (by fun_prop)).mul
          ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).comp continuous_abs)
      exact (continuous_const.mul hc).continuousOn.integrableOn_compact isCompact_Icc
    have hmono : (∫ ξ in Set.Icc (-T_ξ) T_ξ, ‖((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) * F_int ξ‖) ≤
        (18 * (J : ℝ) * B_tot * (S.card : ℝ) + 2 * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ)) *
        ∫ ξ in Set.Icc (-T_ξ) T_ξ, Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ| := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_n hint_rhs measurableSet_Icc (fun ξ _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc Real.exp (-(ξ ^ 2 / 4)) * ‖F_int ξ‖
          ≤ Real.exp (-(ξ ^ 2 / 4)) *
              (18 * (J : ℝ) * (2 : ℝ) ^ |ξ| * B_tot * (S.card : ℝ) +
               2 * (2 : ℝ) ^ |ξ| * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ)) :=
            mul_le_mul_of_nonneg_left (hF_bound ξ) (Real.exp_nonneg _)
        _ = (18 * (J : ℝ) * B_tot * (S.card : ℝ) + 2 * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ)) *
              (Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|) := by ring
    have hg12 := integral_gauss_mul_two_pow_abs_le (by linarith : (0 : ℝ) ≤ T_ξ)
    calc (1 / (2 * Real.sqrt Real.pi)) * ‖∫ ξ in Set.Icc (-T_ξ) T_ξ, _‖
        ≤ (1 / (2 * Real.sqrt Real.pi)) * ∫ ξ in Set.Icc (-T_ξ) T_ξ, ‖((Real.exp (-(ξ ^ 2 / 4)) : ℝ) : ℂ) * F_int ξ‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (1 / (2 * Real.sqrt Real.pi)) *
            ((18 * (J : ℝ) * B_tot * (S.card : ℝ) + 2 * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ)) *
              ∫ ξ in Set.Icc (-T_ξ) T_ξ, Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = (18 * (J : ℝ) * B_tot * (S.card : ℝ) + 2 * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ)) *
            ((1 / (2 * Real.sqrt Real.pi)) * ∫ ξ in Set.Icc (-T_ξ) T_ξ, Real.exp (-(ξ ^ 2 / 4)) * (2 : ℝ) ^ |ξ|) := by ring
      _ ≤ (18 * (J : ℝ) * B_tot * (S.card : ℝ) + 2 * (1 / 2 : ℝ) ^ N * (S.card : ℝ) ^ 2 * (R : ℝ)) * 12 :=
          mul_le_mul_of_nonneg_left hg12 (by positivity)
      _ = 216 * (J : ℝ) * B_tot * (S.card : ℝ) + (S.card : ℝ) ^ 2 * (R : ℝ) * (24 * (1 / 2 : ℝ) ^ N) := by ring
  set Total : ℂ := ∑ p₁ ∈ S, ∑ p₂ ∈ S, if 0 < z2Det p₁ p₂ then
      β₁ p₁ * β₂ p₂ *
        ∑ r ∈ Dsub.filter (fun r : ℕ => (r : ℤ) ∣ z2Det p₁ p₂ ∧ Nat.Coprime r p₁.1.natAbs ∧ Nat.Coprime r p₂.1.natAbs),
          w_r r *
          ((Real.exp (-(Real.log (((z2Det p₁ p₂ : ℝ) / (K_scale * (r : ℝ)))) ^ 2)) : ℝ) : ℂ) *
          (jacobiSym (a' p₁ * a' p₂) r : ℂ)
    else 0
  calc ‖Total‖
      = ‖MainInt + (Total - MainInt)‖ := by congr 1; ring
    _ ≤ ‖MainInt‖ + ‖Total - MainInt‖ := norm_add_le _ _
    _ ≤ (216 * (J : ℝ) * B_tot * (S.card : ℝ) + (S.card : ℝ) ^ 2 * (R : ℝ) * (24 * (1 / 2 : ℝ) ^ N)) +
        (S.card : ℝ) ^ 2 * (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4))) := add_le_add hMain_norm htrunc_err
    _ = 216 * (J : ℝ) * B_tot * (S.card : ℝ) +
        (S.card : ℝ) ^ 2 * (R : ℝ) * (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N) := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
