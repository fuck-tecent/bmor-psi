import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.TypeIIBilinear

/-!
# Module 5C: Type II Off-Diagonal Cross-Product Sums and Primitive Plane Lattice Counts

Completes the geometric Type II dispersion bounds from Module 5A (TypeIIBilinear.lean):

1. Primitive collinear characterization: for primitive 3-vectors u, v with t2Cross3 u v = 0,
   v = u or v = -u; hence the collinear diagonal sum over primitive Gset is bounded by
   2 * sum_{gamma in Gset} b(gamma)^2.
2. Refined 2D plane lattice count inside [-G, G]^3 for any primitive normal vector p:
     #{v in box3 G : t2Dot3 v p = 0} <= 4 * G^2 / ||p||_inf + 4 * G + 1.
3. 3D l_infinity shell bounds: #(shell3 L) <= 54 * L^2,
     sum_{p in box3Punctured B} 1 / ||p||_inf^3 <= 54 * (log B + 1),
     sum_{p in box3Punctured B} 1 / ||p||_inf <= 54 * B^2.
4. Off-diagonal cross-product reciprocal sum bound over Gset subset box3 G:
     sum_{gamma1, gamma2, non-collinear} 2 * floor(B / ||primVec(gamma1^rev x gamma2^rev)||_inf)
       <= 3456 * B * G^4 * (log B + 1) + 5400 * B^3 * G^2.
5. Combined Type II master dispersion inequality over bounded primitive boxes.
-/

namespace HeathBrown2001

open Finset

/-! ## Section 1: Primitive Collinear Characterization & Diagonal Bound -/

lemma gcd3_smul3 (t : ℤ) (u : ℤ × ℤ × ℤ) : t2Gcd3 (smul3 t u) = t.natAbs * t2Gcd3 u := by
  unfold t2Gcd3 smul3
  simp only [Int.natAbs_mul, Nat.gcd_mul_left]

lemma exists_smul3_of_cross3_zero {u v : ℤ × ℤ × ℤ}
    (hu : u ≠ (0, 0, 0)) (hcross : t2Cross3 u v = (0, 0, 0)) :
    ∃ t : ℤ, v = smul3 t (primVec u) := by
  set p := primVec u
  have hg_pos : 0 < t2Gcd3 u := gcd3_pos_of_ne_zero hu
  have hgZ_ne : (t2Gcd3 u : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hsmul := smul3_primVec u
  have hu1 : (t2Gcd3 u : ℤ) * p.1 = u.1 := congrArg Prod.fst hsmul
  have hu2 : (t2Gcd3 u : ℤ) * p.2.1 = u.2.1 := congrArg (fun q => q.2.1) hsmul
  have hu3 : (t2Gcd3 u : ℤ) * p.2.2 = u.2.2 := congrArg (fun q => q.2.2) hsmul
  have hc1 : u.2.1 * v.2.2 - u.2.2 * v.2.1 = 0 := congrArg Prod.fst hcross
  have hc2 : u.2.2 * v.1 - u.1 * v.2.2 = 0 := congrArg (fun q => q.2.1) hcross
  have hc3 : u.1 * v.2.1 - u.2.1 * v.1 = 0 := congrArg (fun q => q.2.2) hcross
  have hp12 : p.1 * v.2.1 = p.2.1 * v.1 := by
    apply mul_left_cancel₀ hgZ_ne
    calc (t2Gcd3 u : ℤ) * (p.1 * v.2.1) = ((t2Gcd3 u : ℤ) * p.1) * v.2.1 := by ring
      _ = u.1 * v.2.1 := by rw [hu1]
      _ = u.2.1 * v.1 := by linarith
      _ = ((t2Gcd3 u : ℤ) * p.2.1) * v.1 := by rw [hu2]
      _ = (t2Gcd3 u : ℤ) * (p.2.1 * v.1) := by ring
  have hp13 : p.1 * v.2.2 = p.2.2 * v.1 := by
    apply mul_left_cancel₀ hgZ_ne
    calc (t2Gcd3 u : ℤ) * (p.1 * v.2.2) = ((t2Gcd3 u : ℤ) * p.1) * v.2.2 := by ring
      _ = u.1 * v.2.2 := by rw [hu1]
      _ = u.2.2 * v.1 := by linarith
      _ = ((t2Gcd3 u : ℤ) * p.2.2) * v.1 := by rw [hu3]
      _ = (t2Gcd3 u : ℤ) * (p.2.2 * v.1) := by ring
  have hp23 : p.2.1 * v.2.2 = p.2.2 * v.2.1 := by
    apply mul_left_cancel₀ hgZ_ne
    calc (t2Gcd3 u : ℤ) * (p.2.1 * v.2.2) = ((t2Gcd3 u : ℤ) * p.2.1) * v.2.2 := by ring
      _ = u.2.1 * v.2.2 := by rw [hu2]
      _ = u.2.2 * v.2.1 := by linarith
      _ = ((t2Gcd3 u : ℤ) * p.2.2) * v.2.1 := by rw [hu3]
      _ = (t2Gcd3 u : ℤ) * (p.2.2 * v.2.1) := by ring
  obtain ⟨c₁, c₂, c₃, hbez⟩ := exists_bezout_primVec hu
  refine ⟨c₁ * v.1 + c₂ * v.2.1 + c₃ * v.2.2, ?_⟩
  simp only [smul3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination -v.1 * hbez - c₂ * hp12 - c₃ * hp13
  · linear_combination -v.2.1 * hbez + c₁ * hp12 - c₃ * hp23
  · linear_combination -v.2.2 * hbez + c₁ * hp13 + c₂ * hp23

lemma primVec_eq_self_of_gcd3_eq_one {u : ℤ × ℤ × ℤ} (hu : t2Gcd3 u = 1) : primVec u = u := by
  simp [primVec, hu]

lemma ne_zero_of_gcd3_eq_one {u : ℤ × ℤ × ℤ} (hu : t2Gcd3 u = 1) : u ≠ (0, 0, 0) := by
  intro h; subst h; simp [t2Gcd3] at hu

/-- Two primitive 3-vectors with zero cross product are equal up to sign. -/
lemma eq_or_neg_of_cross3_zero_of_primitive {u v : ℤ × ℤ × ℤ}
    (hu : t2Gcd3 u = 1) (hv : t2Gcd3 v = 1) (hcross : t2Cross3 u v = (0, 0, 0)) :
    v = u ∨ v = smul3 (-1) u := by
  obtain ⟨t, ht⟩ := exists_smul3_of_cross3_zero (ne_zero_of_gcd3_eq_one hu) hcross
  rw [primVec_eq_self_of_gcd3_eq_one hu] at ht
  have hgt : t.natAbs = 1 := by
    have h := congrArg t2Gcd3 ht
    rw [hv, gcd3_smul3, hu, mul_one] at h
    exact h.symm
  have ht1 : t = 1 ∨ t = -1 := by omega
  rcases ht1 with rfl | rfl
  · left; rw [ht]; simp [smul3]
  · right; exact ht

/-- For CubicInt elements with primitive revVec, zero cross product forces gamma2 = +-gamma1. -/
lemma cubic_eq_or_neg_of_cross3_zero {γ₁ γ₂ : CubicInt}
    (h₁ : t2Gcd3 (revVec γ₁) = 1) (h₂ : t2Gcd3 (revVec γ₂) = 1)
    (hcross : t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0)) :
    γ₂ = γ₁ ∨ γ₂ = -γ₁ := by
  rcases eq_or_neg_of_cross3_zero_of_primitive h₁ h₂ hcross with h | h
  · left
    exact CubicInt.ext (congrArg (fun p => p.2.2) h)
      (congrArg (fun p => p.2.1) h) (congrArg Prod.fst h)
  · right
    simp only [smul3, revVec] at h
    exact CubicInt.ext
      (by simp only [CubicInt.neg_a]; have := congrArg (fun p => p.2.2) h; linarith)
      (by simp only [CubicInt.neg_b]; have := congrArg (fun p => p.2.1) h; linarith)
      (by simp only [CubicInt.neg_c]; have := congrArg Prod.fst h; linarith)

/-- Collinear diagonal bound over primitive Gset: bounded by 2 * sum_{gamma in Gset} b(gamma)^2. -/
theorem sum_collinear_primitive_le {Gset : Finset CubicInt}
    (hprim : ∀ γ ∈ Gset, t2Gcd3 (revVec γ) = 1) (b : CubicInt → ℝ) :
    (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
      if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then |b γ₁| * |b γ₂| else 0) ≤
      2 * ∑ γ ∈ Gset, (b γ) ^ 2 := by
  -- Use AM-GM |b γ₁| * |b γ₂| <= (b γ₁^2 + b γ₂^2) / 2 and note each γ₁ has at most 2 collinear γ₂.
  have hstep1 :
      (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
        if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then |b γ₁| * |b γ₂| else 0) ≤
      ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
        if γ₂ = γ₁ ∨ γ₂ = -γ₁ then ((b γ₁) ^ 2 + (b γ₂) ^ 2) / 2 else 0 := by
    refine Finset.sum_le_sum (fun γ₁ hγ₁ => Finset.sum_le_sum (fun γ₂ hγ₂ => ?_))
    have hamgm : |b γ₁| * |b γ₂| ≤ ((b γ₁) ^ 2 + (b γ₂) ^ 2) / 2 := by
      have hsq : 0 ≤ (|b γ₁| - |b γ₂|) ^ 2 := sq_nonneg _
      have h1 : |b γ₁| ^ 2 = (b γ₁) ^ 2 := sq_abs _
      have h2 : |b γ₂| ^ 2 = (b γ₂) ^ 2 := sq_abs _
      nlinarith
    split_ifs with h1 h2
    · exact hamgm
    · exfalso; exact h2 (cubic_eq_or_neg_of_cross3_zero (hprim γ₁ hγ₁) (hprim γ₂ hγ₂) h1)
    · positivity
    · exact le_rfl
  have hsym : ∀ γ₁ γ₂ : CubicInt, (γ₂ = γ₁ ∨ γ₂ = -γ₁) ↔ (γ₁ = γ₂ ∨ γ₁ = -γ₂) := fun γ₁ γ₂ => by
    constructor <;> rintro (rfl | rfl)
    · left; rfl
    · right; simp
    · left; rfl
    · right; simp
  have hcount : ∀ γ₁ ∈ Gset,
      (Gset.filter (fun γ₂ => γ₂ = γ₁ ∨ γ₂ = -γ₁)).card ≤ 2 := by
    intro γ₁ _
    have hsub : Gset.filter (fun γ₂ => γ₂ = γ₁ ∨ γ₂ = -γ₁) ⊆ {γ₁, -γ₁} := by
      intro γ₂ hγ₂
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hγ₂ ⊢
      exact hγ₂.2
    exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hsplit :
      (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
        if γ₂ = γ₁ ∨ γ₂ = -γ₁ then ((b γ₁) ^ 2 + (b γ₂) ^ 2) / 2 else 0) =
      ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
        if γ₂ = γ₁ ∨ γ₂ = -γ₁ then (b γ₁) ^ 2 else 0 := by
    have hadd :
        (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if γ₂ = γ₁ ∨ γ₂ = -γ₁ then ((b γ₁) ^ 2 + (b γ₂) ^ 2) / 2 else 0) =
        (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if γ₂ = γ₁ ∨ γ₂ = -γ₁ then (b γ₁) ^ 2 / 2 else 0) +
        (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if γ₂ = γ₁ ∨ γ₂ = -γ₁ then (b γ₂) ^ 2 / 2 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun γ₁ _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun γ₂ _ => ?_)
      split_ifs <;> ring
    have hsecond :
        (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if γ₂ = γ₁ ∨ γ₂ = -γ₁ then (b γ₂) ^ 2 / 2 else 0) =
        ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if γ₂ = γ₁ ∨ γ₂ = -γ₁ then (b γ₁) ^ 2 / 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun γ₂ _ => Finset.sum_congr rfl (fun γ₁ _ => ?_))
      simp only [hsym γ₁ γ₂]
    rw [hadd, hsecond, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun γ₁ _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun γ₂ _ => ?_)
    split_ifs <;> ring
  have hbound :
      (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
        if γ₂ = γ₁ ∨ γ₂ = -γ₁ then (b γ₁) ^ 2 else 0) ≤
      2 * ∑ γ ∈ Gset, (b γ) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun γ₁ hγ₁ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Gset.filter (fun γ₂ => γ₂ = γ₁ ∨ γ₂ = -γ₁)).card : ℝ) ≤ 2 := by
      exact_mod_cast hcount γ₁ hγ₁
    nlinarith [sq_nonneg (b γ₁)]
  exact le_trans hstep1 (hsplit ▸ hbound)

/-! ## Section 2: Refined 2D Plane Lattice Count for Primitive Normal Vectors -/

/-- Number of integers in [-G, G] lying in a single congruence class modulo q >= 1 is
    at most (2 * G) / q + 1. -/
lemma card_Icc_cong_le (G q : ℕ) (hq : 0 < q) (y₀ : ℤ) :
    ((Finset.Icc (-(G : ℤ)) (G : ℤ)).filter (fun y => (q : ℤ) ∣ y - y₀)).card ≤
      (2 * G) / q + 1 := by
  let S := (Finset.Icc (-(G : ℤ)) (G : ℤ)).filter (fun y => (q : ℤ) ∣ y - y₀)
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_box := Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1
    have hm_dvd : (q : ℤ) ∣ m - y₀ := (Finset.mem_filter.mp hm_mem).2
    let K := (2 * G) / q
    have hsub : S ⊆ (Finset.range (K + 1)).image (fun k : ℕ => m + (q : ℤ) * (k : ℤ)) := by
      intro y hy
      have hy_box := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
      have hy_dvd : (q : ℤ) ∣ y - y₀ := (Finset.mem_filter.mp hy).2
      have hm_le_y : m ≤ y := Finset.min'_le S y hy
      have hdiff_dvd : (q : ℤ) ∣ y - m := by
        have hsub_eq : y - m = (y - y₀) - (m - y₀) := by ring
        rw [hsub_eq]
        exact dvd_sub hy_dvd hm_dvd
      rcases hdiff_dvd with ⟨kZ, hkZ⟩
      have hkZ_nn : 0 ≤ kZ := by
        have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
        nlinarith
      let k : ℕ := kZ.toNat
      have hk_eq : (k : ℤ) = kZ := Int.toNat_of_nonneg hkZ_nn
      have hy_eq : y = m + (q : ℤ) * (k : ℤ) := by rw [hk_eq]; linarith
      have hqk_le : q * k ≤ 2 * G := by
        have h1 : (q : ℤ) * (k : ℤ) ≤ 2 * (G : ℤ) := by linarith
        exact_mod_cast h1
      have hk_le : k ≤ K := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hqk_le)
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_range.mpr (by omega), hy_eq.symm⟩
    calc S.card ≤ ((Finset.range (K + 1)).image (fun k : ℕ => m + (q : ℤ) * (k : ℤ))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range (K + 1)).card := Finset.card_image_le
      _ = K + 1 := Finset.card_range _
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Helper: refined 2D plane count inside [-G, G]^3 when |p.1| = infNorm3 p and t2Gcd3 p = 1. -/
private lemma card_orthog_primitive_box3_first (G : ℕ) {p : ℤ × ℤ × ℤ}
    (hprim : t2Gcd3 p = 1) (hmax1 : p.1.natAbs = infNorm3 p) :
    (((box3 G).filter (fun v => t2Dot3 v p = 0)).card : ℝ) ≤
      4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) + 4 * (G : ℝ) + 1 := by
  have hp_ne : p ≠ (0, 0, 0) := ne_zero_of_gcd3_eq_one hprim
  have hL_pos : 0 < infNorm3 p := infNorm3_pos_of_ne_zero hp_ne
  set L : ℕ := infNorm3 p
  have hp1_ne : p.1 ≠ 0 := by
    intro h0
    have hL0 : L = 0 := by simpa [h0] using hmax1.symm
    omega
  set g : ℕ := Nat.gcd p.1.natAbs p.2.1.natAbs
  have hg_dvd_L : g ∣ L := by rw [← hmax1]; exact Nat.gcd_dvd_left _ _
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_L hL_pos
  set q : ℕ := L / g
  have hgq : g * q = L := Nat.mul_div_cancel' hg_dvd_L
  have hq_pos : 0 < q := by
    by_contra h0; push Not at h0
    have hq0 : q = 0 := Nat.le_zero.mp h0
    rw [hq0, mul_zero] at hgq
    exact hL_pos.ne' hgq.symm
  have hcop_gp3 : Nat.Coprime g p.2.2.natAbs := by
    change Nat.gcd g p.2.2.natAbs = 1
    dsimp [g]
    rw [Nat.gcd_assoc]
    exact hprim
  -- Group plane solutions by z in [-G, G] with g | z.
  let I := Finset.Icc (-(G : ℤ)) (G : ℤ)
  let Zset := I.filter (fun z => (g : ℤ) ∣ z)
  let S := (box3 G).filter (fun v => t2Dot3 v p = 0)
  have hS_part : S.card = ∑ z ∈ Zset, (S.filter (fun v => v.2.2 = z)).card := by
    have hbi : S = Zset.biUnion (fun z => S.filter (fun v => v.2.2 = z)) := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_filter, Zset, I, S]
      constructor
      · intro hv
        have hbox := mem_box3_iff.mp hv.1
        have hgv : (g : ℤ) ∣ p.2.2 * v.2.2 := by
          have hg1 : (g : ℤ) ∣ p.1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
          have hg2 : (g : ℤ) ∣ p.2.1 := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
          have hdot : p.2.2 * v.2.2 = -(v.1 * p.1 + v.2.1 * p.2.1) := by
            dsimp [t2Dot3] at hv; linarith
          rw [hdot]
          exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right hg1 v.1) (dvd_mul_of_dvd_right hg2 v.2.1))
        have hg_dvd_z : (g : ℤ) ∣ v.2.2 := by
          have hnat : g ∣ p.2.2.natAbs * v.2.2.natAbs := by
            have := Int.ofNat_dvd_left.mp hgv
            rwa [Int.natAbs_mul] at this
          exact Int.ofNat_dvd_left.mpr (hcop_gp3.dvd_of_dvd_mul_left hnat)
        refine ⟨v.2.2, ⟨Finset.mem_Icc.mpr (by omega), hg_dvd_z⟩, hv, rfl⟩
      · rintro ⟨_, _, hv, _⟩; exact hv
    have hdisj : Set.PairwiseDisjoint (Zset : Set ℤ) (fun z => S.filter (fun v => v.2.2 = z)) := by
      intro z₁ _ z₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)
    conv_lhs => rw [hbi]
    rw [Finset.card_biUnion hdisj]
  -- For each fixed z in Zset, the fiber S_z has card <= (2*G)/q + 1.
  have hfiber : ∀ z ∈ Zset, (S.filter (fun v => v.2.2 = z)).card ≤ (2 * G) / q + 1 := by
    intro z _
    let Fz := S.filter (fun v => v.2.2 = z)
    by_cases hne : Fz.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      -- Project Fz injectively to y = v.2.1 in Icc (-G) G with q | (y - v₀.2.1).
      have hinj : Set.InjOn (fun v : ℤ × ℤ × ℤ => v.2.1) (Fz : Set (ℤ × ℤ × ℤ)) := by
        intro x hx y hy heq
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        have hxS := Finset.mem_filter.mp hx.1
        have hyS := Finset.mem_filter.mp hy.1
        dsimp only [t2Dot3] at hxS hyS
        dsimp only at heq
        have hz_eq : x.2.2 = y.2.2 := hx.2.trans hy.2.symm
        have h1 : (x.1 - y.1) * p.1 = 0 := by
          rw [heq, hz_eq] at hxS
          linear_combination hxS.2 - hyS.2
        have hx1 : x.1 = y.1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hp1_ne)
        exact Prod.ext hx1 (Prod.ext heq hz_eq)
      have himg : Fz.image (fun v => v.2.1) ⊆
          I.filter (fun y => (q : ℤ) ∣ y - v₀.2.1) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
        rw [Finset.mem_filter] at hv ⊢
        have hvS := Finset.mem_filter.mp hv.1
        have hv₀_f := Finset.mem_filter.mp hv₀
        have hv₀S := Finset.mem_filter.mp hv₀_f.1
        have hbox := mem_box3_iff.mp hvS.1
        refine ⟨Finset.mem_Icc.mpr (by omega), ?_⟩
        have hz_eq : v.2.2 = v₀.2.2 := hv.2.trans hv₀_f.2.symm
        dsimp only [t2Dot3] at hvS hv₀S
        have hrel : (v.1 - v₀.1) * p.1 + (v.2.1 - v₀.2.1) * p.2.1 = 0 := by
          rw [hz_eq] at hvS
          linear_combination hvS.2 - hv₀S.2
        have hnat : L ∣ (v.2.1 - v₀.2.1).natAbs * p.2.1.natAbs := by
          rw [← hmax1]
          have hmul_eq : (v.2.1 - v₀.2.1) * p.2.1 = p.1 * (-(v.1 - v₀.1)) := by linarith
          refine ⟨(-(v.1 - v₀.1)).natAbs, ?_⟩
          rw [← Int.natAbs_mul, ← Int.natAbs_mul, hmul_eq]
        have hcop_q : Nat.Coprime q (p.2.1.natAbs / g) := by
          have h := Nat.coprime_div_gcd_div_gcd hg_pos (m := p.1.natAbs) (n := p.2.1.natAbs)
          simpa [g, q, hmax1] using h
        have hq_dvd_nat : q ∣ (v.2.1 - v₀.2.1).natAbs := by
          have hdiv_g : g * q ∣ (v.2.1 - v₀.2.1).natAbs * (g * (p.2.1.natAbs / g)) := by
            rw [hgq, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
            exact hnat
          have hdiv_g' : g * q ∣ g * ((v.2.1 - v₀.2.1).natAbs * (p.2.1.natAbs / g)) := by
            simpa [mul_left_comm, mul_assoc] using hdiv_g
          have hq_dvd_prod : q ∣ (v.2.1 - v₀.2.1).natAbs * (p.2.1.natAbs / g) :=
            (Nat.mul_dvd_mul_iff_left hg_pos).mp hdiv_g'
          exact hcop_q.dvd_of_dvd_mul_right hq_dvd_prod
        exact Int.ofNat_dvd_left.mpr hq_dvd_nat
      calc Fz.card = (Fz.image (fun v => v.2.1)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (I.filter (fun y => (q : ℤ) ∣ y - v₀.2.1)).card := Finset.card_le_card himg
        _ ≤ (2 * G) / q + 1 := card_Icc_cong_le G q hq_pos v₀.2.1
    · change Fz.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  have hZ_card : Zset.card ≤ (2 * G) / g + 1 := by
    have hcong : Zset = I.filter (fun z => (g : ℤ) ∣ z - 0) := by
      ext z; simp [Zset]
    rw [hcong]
    exact card_Icc_cong_le G g hg_pos 0
  have hS_nat : S.card ≤ ((2 * G) / g + 1) * ((2 * G) / q + 1) := by
    calc S.card = ∑ z ∈ Zset, (S.filter (fun v => v.2.2 = z)).card := hS_part
      _ ≤ ∑ _z ∈ Zset, ((2 * G) / q + 1) := Finset.sum_le_sum hfiber
      _ = Zset.card * ((2 * G) / q + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ((2 * G) / g + 1) * ((2 * G) / q + 1) := Nat.mul_le_mul_right _ hZ_card
  have hS_real : (S.card : ℝ) ≤
      (2 * (G : ℝ) / (g : ℝ) + 1) * (2 * (G : ℝ) / (q : ℝ) + 1) := by
    have h1 : (((2 * G) / g : ℕ) : ℝ) ≤ 2 * (G : ℝ) / (g : ℝ) := by
      have hgR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
      rw [le_div_iff₀ hgR]
      exact_mod_cast Nat.div_mul_le_self (2 * G) g
    have h2 : (((2 * G) / q : ℕ) : ℝ) ≤ 2 * (G : ℝ) / (q : ℝ) := by
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      rw [le_div_iff₀ hqR]
      exact_mod_cast Nat.div_mul_le_self (2 * G) q
    have hcast : (S.card : ℝ) ≤
        ((((2 * G) / g : ℕ) : ℝ) + 1) * ((((2 * G) / q : ℕ) : ℝ) + 1) := by
      exact_mod_cast hS_nat
    exact le_trans hcast (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hgqR : (g : ℝ) * (q : ℝ) = (L : ℝ) := by exact_mod_cast hgq
  have hexpand :
      (2 * (G : ℝ) / (g : ℝ) + 1) * (2 * (G : ℝ) / (q : ℝ) + 1) =
      4 * (G : ℝ) ^ 2 / (L : ℝ) + 2 * (G : ℝ) / (g : ℝ) + 2 * (G : ℝ) / (q : ℝ) + 1 := by
    rw [← hgqR]
    field_simp
    ring
  have hdiv_g : 2 * (G : ℝ) / (g : ℝ) ≤ 2 * (G : ℝ) := div_le_self (by positivity) hgR
  have hdiv_q : 2 * (G : ℝ) / (q : ℝ) ≤ 2 * (G : ℝ) := div_le_self (by positivity) hqR
  linarith [hS_real, hexpand, hdiv_g, hdiv_q]

/-- Refined 2D plane count inside [-G, G]^3 for ANY primitive normal vector p (t2Gcd3 p = 1). -/
theorem card_orthog_primitive_box3_le (G : ℕ) {p : ℤ × ℤ × ℤ} (hprim : t2Gcd3 p = 1) :
    (((box3 G).filter (fun v => t2Dot3 v p = 0)).card : ℝ) ≤
      4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) + 4 * (G : ℝ) + 1 := by
  have hmax : p.1.natAbs = infNorm3 p ∨ p.2.1.natAbs = infNorm3 p ∨ p.2.2.natAbs = infNorm3 p := by
    unfold infNorm3
    rcases le_total p.2.1.natAbs p.2.2.natAbs with h23 | h23
    · rw [max_eq_right h23]
      rcases le_total p.1.natAbs p.2.2.natAbs with h13 | h13
      · right; right; rw [max_eq_right h13]
      · left; rw [max_eq_left h13]
    · rw [max_eq_left h23]
      rcases le_total p.1.natAbs p.2.1.natAbs with h12 | h12
      · right; left; rw [max_eq_right h12]
      · left; rw [max_eq_left h12]
  rcases hmax with h1 | h2 | h3
  · exact card_orthog_primitive_box3_first G hprim h1
  · -- Swap coordinates 1 and 2 via bijection (x, y, z) |-> (y, x, z).
    let swap12 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun v => (v.2.1, v.1, v.2.2)
    have hprim' : t2Gcd3 (swap12 p) = 1 := by
      unfold t2Gcd3 swap12
      dsimp only
      rw [← Nat.gcd_assoc, Nat.gcd_comm p.2.1.natAbs p.1.natAbs, Nat.gcd_assoc]
      exact hprim
    have hnorm' : infNorm3 (swap12 p) = infNorm3 p := by
      unfold infNorm3 swap12; dsimp only; omega
    have hmax1' : (swap12 p).1.natAbs = infNorm3 (swap12 p) := by
      rw [hnorm']; exact h2
    have hcard_eq : ((box3 G).filter (fun v => t2Dot3 v p = 0)).card =
        ((box3 G).filter (fun v => t2Dot3 v (swap12 p) = 0)).card := by
      refine Finset.card_bij (fun v _ => swap12 v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨?_, ?_⟩
        · rw [mem_box3_iff] at hv ⊢; exact ⟨hv.1.2.1, hv.1.1, hv.1.2.2⟩
        · dsimp [t2Dot3, swap12] at hv ⊢; linarith [hv.2]
      · intro x _ y _ h
        dsimp only [swap12] at h
        rcases Prod.mk.inj h with ⟨h2, h13⟩
        rcases Prod.mk.inj h13 with ⟨h1, h3⟩
        exact Prod.ext h1 (Prod.ext h2 h3)
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨swap12 v, Finset.mem_filter.mpr ⟨?_, ?_⟩, by cases v; rfl⟩
        · rw [mem_box3_iff] at hv ⊢; exact ⟨hv.1.2.1, hv.1.1, hv.1.2.2⟩
        · dsimp [t2Dot3, swap12] at hv ⊢; linarith [hv.2]
    rw [hcard_eq, ← hnorm']
    exact card_orthog_primitive_box3_first G hprim' hmax1'
  · -- Swap coordinates 1 and 3 via bijection (x, y, z) |-> (z, y, x).
    let swap13 : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun v => (v.2.2, v.2.1, v.1)
    have hprim' : t2Gcd3 (swap13 p) = 1 := by
      unfold t2Gcd3 swap13
      dsimp only
      rw [Nat.gcd_comm p.2.2.natAbs, Nat.gcd_comm p.2.1.natAbs p.1.natAbs, Nat.gcd_assoc]
      exact hprim
    have hnorm' : infNorm3 (swap13 p) = infNorm3 p := by
      unfold infNorm3 swap13; dsimp only; omega
    have hmax1' : (swap13 p).1.natAbs = infNorm3 (swap13 p) := by
      rw [hnorm']; exact h3
    have hcard_eq : ((box3 G).filter (fun v => t2Dot3 v p = 0)).card =
        ((box3 G).filter (fun v => t2Dot3 v (swap13 p) = 0)).card := by
      refine Finset.card_bij (fun v _ => swap13 v) ?_ ?_ ?_
      · intro v hv
        rw [Finset.mem_filter] at hv ⊢
        refine ⟨?_, ?_⟩
        · rw [mem_box3_iff] at hv ⊢; exact ⟨hv.1.2.2, hv.1.2.1, hv.1.1⟩
        · dsimp [t2Dot3, swap13] at hv ⊢; linarith [hv.2]
      · intro x _ y _ h
        dsimp only [swap13] at h
        exact Prod.ext (congrArg (fun q => q.2.2) h)
          (Prod.ext (congrArg (fun q => q.2.1) h) (congrArg Prod.fst h))
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨swap13 v, Finset.mem_filter.mpr ⟨?_, ?_⟩, by cases v; rfl⟩
        · rw [mem_box3_iff] at hv ⊢; exact ⟨hv.1.2.2, hv.1.2.1, hv.1.1⟩
        · dsimp [t2Dot3, swap13] at hv ⊢; linarith [hv.2]
    rw [hcard_eq, ← hnorm']
    exact card_orthog_primitive_box3_first G hprim' hmax1'

/-! ## Section 3: 3D l_infinity Shell Bounds & Off-Diagonal Cross-Product Sum -/

/-- The punctured 3D cube [-B, B]^3 \ {(0, 0, 0)}. -/
def box3Punctured (B : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box3 B).filter (fun p => p ≠ (0, 0, 0))

/-- The 3D l_infinity sphere of radius L: {p in Z^3 : infNorm3 p = L}. -/
def shell3 (L : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (box3 L).filter (fun p => infNorm3 p = L)

lemma shell3_card_le (L : ℕ) (hL : 1 ≤ L) : (shell3 L).card ≤ 54 * L ^ 2 := by
  let I := Finset.Icc (-(L : ℤ)) (L : ℤ)
  let E : Finset ℤ := {-(L : ℤ), (L : ℤ)}
  have hsub : shell3 L ⊆ (E ×ˢ (I ×ˢ I)) ∪ (I ×ˢ (E ×ˢ I)) ∪ (I ×ˢ (I ×ˢ E)) := by
    intro p hp
    rw [shell3, Finset.mem_filter] at hp
    have hbox := mem_box3_iff.mp hp.1
    have hmax : p.1.natAbs = L ∨ p.2.1.natAbs = L ∨ p.2.2.natAbs = L := by
      unfold infNorm3 at hp
      omega
    rcases hmax with h1 | h2 | h3
    · apply Finset.mem_union_left; apply Finset.mem_union_left
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega),
        Finset.mem_Icc.mpr (by omega)⟩⟩
      simp only [E, Finset.mem_insert, Finset.mem_singleton]; omega
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega),
        Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr (by omega)⟩⟩
      simp only [E, Finset.mem_insert, Finset.mem_singleton]; omega
    · apply Finset.mem_union_right
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (by omega), ?_⟩⟩
      simp only [E, Finset.mem_insert, Finset.mem_singleton]; omega
  have hI : I.card = 2 * L + 1 := by dsimp [I]; rw [Int.card_Icc]; omega
  have hE : E.card ≤ 2 := Finset.card_le_two
  have hface1 : (E ×ˢ (I ×ˢ I)).card ≤ 2 * (2 * L + 1) ^ 2 := by
    rw [Finset.card_product, Finset.card_product, hI, ← sq]
    exact Nat.mul_le_mul_right _ hE
  have hface2 : (I ×ˢ (E ×ˢ I)).card ≤ 2 * (2 * L + 1) ^ 2 := by
    rw [Finset.card_product, Finset.card_product, hI]
    calc (2 * L + 1) * (E.card * (2 * L + 1)) = E.card * (2 * L + 1) ^ 2 := by ring
      _ ≤ 2 * (2 * L + 1) ^ 2 := Nat.mul_le_mul_right _ hE
  have hface3 : (I ×ˢ (I ×ˢ E)).card ≤ 2 * (2 * L + 1) ^ 2 := by
    rw [Finset.card_product, Finset.card_product, hI]
    calc (2 * L + 1) * ((2 * L + 1) * E.card) = E.card * (2 * L + 1) ^ 2 := by ring
      _ ≤ 2 * (2 * L + 1) ^ 2 := Nat.mul_le_mul_right _ hE
  have h3L : 2 * L + 1 ≤ 3 * L := by omega
  have hsq : (2 * L + 1) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
  calc (shell3 L).card
      ≤ ((E ×ˢ (I ×ˢ I)) ∪ (I ×ˢ (E ×ˢ I)) ∪ (I ×ˢ (I ×ˢ E))).card := Finset.card_le_card hsub
    _ ≤ ((E ×ˢ (I ×ˢ I)) ∪ (I ×ˢ (E ×ˢ I))).card + (I ×ˢ (I ×ˢ E)).card := Finset.card_union_le _ _
    _ ≤ (E ×ˢ (I ×ˢ I)).card + (I ×ˢ (E ×ˢ I)).card + (I ×ˢ (I ×ˢ E)).card := by
        linarith [Finset.card_union_le (E ×ˢ (I ×ˢ I)) (I ×ˢ (E ×ˢ I))]
    _ ≤ 6 * (2 * L + 1) ^ 2 := by linarith
    _ ≤ 54 * L ^ 2 := by nlinarith

lemma box3Punctured_eq_biUnion_shell3 (B : ℕ) :
    box3Punctured B = (Finset.Icc 1 B).biUnion shell3 := by
  ext p
  simp only [box3Punctured, shell3, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hbox, hne⟩
    have hpos : 0 < infNorm3 p := infNorm3_pos_of_ne_zero hne
    have hcoords := mem_box3_iff.mp hbox
    have hle : infNorm3 p ≤ B := by unfold infNorm3; omega
    refine ⟨infNorm3 p, ⟨hpos, hle⟩, ?_, rfl⟩
    rw [mem_box3_iff]; unfold infNorm3; omega
  · rintro ⟨L, ⟨hL1, hLB⟩, hbox, hnorm⟩
    have hcoords := mem_box3_iff.mp hbox
    refine ⟨mem_box3_iff.mpr ⟨by omega, by omega, by omega⟩, ?_⟩
    intro h0; subst h0; simp [infNorm3] at hnorm; omega

lemma shell3_pairwiseDisjoint (B : ℕ) :
    Set.PairwiseDisjoint (Finset.Icc 1 B : Set ℕ) shell3 := by
  intro L₁ _ L₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Elementary harmonic sum bound: sum_{L=1}^B 1/L <= log B + 1 for B >= 1. -/
lemma harmonic_sum_le_log_add_one (B : ℕ) (hB : 1 ≤ B) :
    (∑ L ∈ Finset.Icc 1 B, (1 : ℝ) / (L : ℝ)) ≤ Real.log (B : ℝ) + 1 := by
  induction B with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (k + 1) ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) =
            -Real.log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.log_div hk_pos.ne' hk1_pos.ne']; ring
        rw [hlog]
        have hle := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hk1]

lemma sum_shell3_inv_cube_le (B : ℕ) (hB : 1 ≤ B) :
    (∑ p ∈ box3Punctured B, (1 : ℝ) / (infNorm3 p : ℝ) ^ 3) ≤
      54 * (Real.log (B : ℝ) + 1) := by
  rw [box3Punctured_eq_biUnion_shell3, Finset.sum_biUnion (shell3_pairwiseDisjoint B)]
  calc ∑ L ∈ Finset.Icc 1 B, ∑ p ∈ shell3 L, (1 : ℝ) / (infNorm3 p : ℝ) ^ 3
      = ∑ L ∈ Finset.Icc 1 B, ((shell3 L).card : ℝ) / (L : ℝ) ^ 3 := by
        refine Finset.sum_congr rfl (fun L _ => ?_)
        have hconst : ∑ p ∈ shell3 L, (1 : ℝ) / (infNorm3 p : ℝ) ^ 3 =
            ∑ _p ∈ shell3 L, (1 : ℝ) / (L : ℝ) ^ 3 :=
          Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        rw [hconst, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ L ∈ Finset.Icc 1 B, 54 * ((1 : ℝ) / (L : ℝ)) := by
        refine Finset.sum_le_sum (fun L hL => ?_)
        have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
        have hcard : ((shell3 L).card : ℝ) ≤ 54 * (L : ℝ) ^ 2 := by
          exact_mod_cast shell3_card_le L hL1
        rw [div_le_iff₀ (pow_pos hL_pos 3)]
        have hrhs : 54 * ((1 : ℝ) / (L : ℝ)) * (L : ℝ) ^ 3 = 54 * (L : ℝ) ^ 2 := by
          field_simp [hL_pos.ne']
        linarith
    _ = 54 * ∑ L ∈ Finset.Icc 1 B, (1 : ℝ) / (L : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 54 * (Real.log (B : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one B hB) (by norm_num)

lemma sum_shell3_inv_le (B : ℕ) :
    (∑ p ∈ box3Punctured B, (1 : ℝ) / (infNorm3 p : ℝ)) ≤ 54 * (B : ℝ) ^ 2 := by
  rw [box3Punctured_eq_biUnion_shell3, Finset.sum_biUnion (shell3_pairwiseDisjoint B)]
  calc ∑ L ∈ Finset.Icc 1 B, ∑ p ∈ shell3 L, (1 : ℝ) / (infNorm3 p : ℝ)
      = ∑ L ∈ Finset.Icc 1 B, ((shell3 L).card : ℝ) / (L : ℝ) := by
        refine Finset.sum_congr rfl (fun L _ => ?_)
        have hconst : ∑ p ∈ shell3 L, (1 : ℝ) / (infNorm3 p : ℝ) =
            ∑ _p ∈ shell3 L, (1 : ℝ) / (L : ℝ) :=
          Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        rw [hconst, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ L ∈ Finset.Icc 1 B, 54 * (L : ℝ) := by
        refine Finset.sum_le_sum (fun L hL => ?_)
        have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
        have hcard : ((shell3 L).card : ℝ) ≤ 54 * (L : ℝ) ^ 2 := by
          exact_mod_cast shell3_card_le L hL1
        rw [div_le_iff₀ hL_pos]
        linarith
    _ ≤ ∑ _L ∈ Finset.Icc 1 B, 54 * (B : ℝ) := by
        refine Finset.sum_le_sum (fun L hL => ?_)
        have hLB : (L : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hL).2
        linarith
    _ = 54 * (B : ℝ) ^ 2 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring

lemma gcd3_primVec_eq_one {w : ℤ × ℤ × ℤ} (hw : w ≠ (0, 0, 0)) : t2Gcd3 (primVec w) = 1 := by
  have hg_pos : 0 < t2Gcd3 w := gcd3_pos_of_ne_zero hw
  have h := congrArg t2Gcd3 (smul3_primVec w)
  rw [gcd3_smul3, Int.natAbs_natCast] at h
  have hmul : t2Gcd3 w * t2Gcd3 (primVec w) = t2Gcd3 w * 1 := by rw [h, mul_one]
  exact Nat.eq_of_mul_eq_mul_left hg_pos hmul

/-- Off-diagonal cross-product reciprocal sum bound over bounded CubicInt set Gset subset box3 G:
    swaps the double sum onto primitive normal vectors p in box3Punctured B and applies the
    refined 2D plane lattice count to each orthogonal factor. -/
theorem sum_offdiag_cross3_le {B G : ℕ} (hB : 1 ≤ B) (hG : 1 ≤ G)
    {Gset : Finset CubicInt} (hGset : ∀ γ ∈ Gset, toVec3 γ ∈ box3 G) :
    (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
      if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then (0 : ℝ)
      else ((2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) : ℕ) : ℝ)) ≤
      3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
      5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2 := by
  -- Every nonzero term has p = primVec (t2Cross3 (revVec γ₁) (revVec γ₂)) in box3Punctured B
  -- (since B / infNorm3 p = 0 when infNorm3 p > B), and p is orthogonal to revVec γ₁ and revVec γ₂.
  let Pset := (box3Punctured B).filter (fun p => t2Gcd3 p = 1)
  have hterm_le : ∀ γ₁ ∈ Gset, ∀ γ₂ ∈ Gset,
      (if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then (0 : ℝ)
        else ((2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) : ℕ) : ℝ)) ≤
      ∑ p ∈ Pset,
        if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
          2 * (B : ℝ) / (infNorm3 p : ℝ)
        else 0 := by
    intro γ₁ _ γ₂ _
    split_ifs with hcross
    · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
    · set p₀ := primVec (t2Cross3 (revVec γ₁) (revVec γ₂))
      by_cases hbig : B < infNorm3 p₀
      · have hdiv0 : B / infNorm3 p₀ = 0 := Nat.div_eq_of_lt hbig
        rw [hdiv0, mul_zero, Nat.cast_zero]
        exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
      · push Not at hbig
        have hp₀_ne : p₀ ≠ (0, 0, 0) := primVec_ne_zero hcross
        have hp₀_prim : t2Gcd3 p₀ = 1 := gcd3_primVec_eq_one hcross
        have hp₀_pos : 0 < infNorm3 p₀ := infNorm3_pos_of_ne_zero hp₀_ne
        have hp₀_mem : p₀ ∈ Pset := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨?_, hp₀_ne⟩, hp₀_prim⟩
          rw [mem_box3_iff]; unfold infNorm3 at hbig; omega
        have horth : t2Dot3 (revVec γ₁) p₀ = 0 ∧ t2Dot3 (revVec γ₂) p₀ = 0 := by
          have hg_pos : 0 < t2Gcd3 (t2Cross3 (revVec γ₁) (revVec γ₂)) := gcd3_pos_of_ne_zero hcross
          have hgZ : (t2Gcd3 (t2Cross3 (revVec γ₁) (revVec γ₂)) : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
          have hsmul := smul3_primVec (t2Cross3 (revVec γ₁) (revVec γ₂))
          have hdot_comm : ∀ a b : ℤ × ℤ × ℤ, t2Dot3 a b = t2Dot3 b a := fun a b => by
            unfold t2Dot3; ring
          have hdot_smul : ∀ (t : ℤ) (a b : ℤ × ℤ × ℤ), t2Dot3 (smul3 t a) b = t * t2Dot3 a b :=
            fun t a b => by unfold t2Dot3 smul3; ring
          constructor
          · rw [hdot_comm]
            apply mul_left_cancel₀ hgZ
            rw [mul_zero, ← hdot_smul, hsmul]
            exact t2Dot3_t2Cross3_left (revVec γ₁) (revVec γ₂)
          · rw [hdot_comm]
            apply mul_left_cancel₀ hgZ
            rw [mul_zero, ← hdot_smul, hsmul]
            exact t2Dot3_t2Cross3_right (revVec γ₁) (revVec γ₂)
        have hsingle := Finset.single_le_sum
          (f := fun p : ℤ × ℤ × ℤ =>
            if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
              2 * (B : ℝ) / (infNorm3 p : ℝ)
            else 0)
          (fun _ _ => by split_ifs <;> positivity) hp₀_mem
        simp only [horth, and_self, ↓reduceIte] at hsingle
        have hdiv_le : ((2 * (B / infNorm3 p₀) : ℕ) : ℝ) ≤ 2 * (B : ℝ) / (infNorm3 p₀ : ℝ) := by
          have hR : (0 : ℝ) < (infNorm3 p₀ : ℝ) := by exact_mod_cast hp₀_pos
          rw [le_div_iff₀ hR]
          have hnat : 2 * (B / infNorm3 p₀) * infNorm3 p₀ ≤ 2 * B := by
            calc 2 * (B / infNorm3 p₀) * infNorm3 p₀ = 2 * ((B / infNorm3 p₀) * infNorm3 p₀) := by ring
              _ ≤ 2 * B := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self B (infNorm3 p₀))
          exact_mod_cast hnat
        exact le_trans hdiv_le hsingle
  -- Sum over γ₁, γ₂ and swap the triple sum so p in Pset is on the outside!
  have hrev_inj : Function.Injective revVec := by
    intro x y h
    exact CubicInt.ext (congrArg (fun q => q.2.2) h)
      (congrArg (fun q => q.2.1) h) (congrArg Prod.fst h)
  have hrev_box : ∀ γ ∈ Gset, revVec γ ∈ box3 G := by
    intro γ hγ
    have h := mem_box3_iff.mp (hGset γ hγ)
    exact mem_box3_iff.mpr ⟨h.2.2, h.2.1, h.1⟩
  calc (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then (0 : ℝ)
          else ((2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) : ℕ) : ℝ))
      ≤ ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset, ∑ p ∈ Pset,
          if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
            2 * (B : ℝ) / (infNorm3 p : ℝ)
          else 0 := Finset.sum_le_sum (fun γ₁ hγ₁ => Finset.sum_le_sum (hterm_le γ₁ hγ₁))
    _ = ∑ p ∈ Pset, ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
            2 * (B : ℝ) / (infNorm3 p : ℝ)
          else 0 := by
        calc ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset, ∑ p ∈ Pset,
                (if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
                  2 * (B : ℝ) / (infNorm3 p : ℝ) else 0)
            = ∑ γ₁ ∈ Gset, ∑ p ∈ Pset, ∑ γ₂ ∈ Gset,
                (if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
                  2 * (B : ℝ) / (infNorm3 p : ℝ) else 0) :=
              Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ p ∈ Pset, ∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
                (if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
                  2 * (B : ℝ) / (infNorm3 p : ℝ) else 0) := Finset.sum_comm
    _ ≤ ∑ p ∈ Pset,
          (64 * (B : ℝ) * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 3 +
           100 * (B : ℝ) * (G : ℝ) ^ 2 / (infNorm3 p : ℝ)) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp_prim : t2Gcd3 p = 1 := (Finset.mem_filter.mp hp).2
        have hinner_eq :
            (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
              if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
                2 * (B : ℝ) / (infNorm3 p : ℝ)
              else 0) =
            ((Gset.filter (fun γ => t2Dot3 (revVec γ) p = 0)).card : ℝ) ^ 2 *
              (2 * (B : ℝ) / (infNorm3 p : ℝ)) := by
          have hfact : ∀ γ₁ ∈ Gset,
              (∑ γ₂ ∈ Gset,
                if t2Dot3 (revVec γ₁) p = 0 ∧ t2Dot3 (revVec γ₂) p = 0 then
                  2 * (B : ℝ) / (infNorm3 p : ℝ)
                else 0) =
              if t2Dot3 (revVec γ₁) p = 0 then
                ((Gset.filter (fun γ => t2Dot3 (revVec γ) p = 0)).card : ℝ) *
                  (2 * (B : ℝ) / (infNorm3 p : ℝ))
              else 0 := by
            intro γ₁ _
            by_cases h1 : t2Dot3 (revVec γ₁) p = 0
            · simp only [h1, true_and, ↓reduceIte]
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [Finset.sum_congr rfl hfact, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hinner_eq]
        have hplane : ((Gset.filter (fun γ => t2Dot3 (revVec γ) p = 0)).card : ℝ) ≤
            4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) + 4 * (G : ℝ) + 1 := by
          have himg : (Gset.filter (fun γ => t2Dot3 (revVec γ) p = 0)).image revVec ⊆
              (box3 G).filter (fun v => t2Dot3 v p = 0) := by
            intro v hv
            rcases Finset.mem_image.mp hv with ⟨γ, hγ, rfl⟩
            rw [Finset.mem_filter] at hγ ⊢
            exact ⟨hrev_box γ hγ.1, hγ.2⟩
          have hcard : (Gset.filter (fun γ => t2Dot3 (revVec γ) p = 0)).card ≤
              ((box3 G).filter (fun v => t2Dot3 v p = 0)).card := by
            rw [← Finset.card_image_of_injective _ hrev_inj]
            exact Finset.card_le_card himg
          exact le_trans (by exact_mod_cast hcard) (card_orthog_primitive_box3_le G hp_prim)
        have hGR : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
        have hplane2 : ((Gset.filter (fun γ => t2Dot3 (revVec γ) p = 0)).card : ℝ) ≤
            4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) + 5 * (G : ℝ) := by linarith
        have hsq_le : ((Gset.filter (fun γ => t2Dot3 (revVec γ) p = 0)).card : ℝ) ^ 2 ≤
            32 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2 + 50 * (G : ℝ) ^ 2 := by
          have h1 : ((Gset.filter (fun γ => t2Dot3 (revVec γ) p = 0)).card : ℝ) ^ 2 ≤
              (4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) + 5 * (G : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hplane2 2
          have h2 : (4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) + 5 * (G : ℝ)) ^ 2 ≤
              2 * (4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ)) ^ 2 + 2 * (5 * (G : ℝ)) ^ 2 := by
            nlinarith [sq_nonneg (4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) - 5 * (G : ℝ))]
          have h3 : 2 * (4 * (G : ℝ) ^ 2 / (infNorm3 p : ℝ)) ^ 2 + 2 * (5 * (G : ℝ)) ^ 2 =
              32 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2 + 50 * (G : ℝ) ^ 2 := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_right hsq_le
          (by positivity : (0 : ℝ) ≤ 2 * (B : ℝ) / (infNorm3 p : ℝ))
        have hrhs : (32 * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 2 + 50 * (G : ℝ) ^ 2) *
            (2 * (B : ℝ) / (infNorm3 p : ℝ)) =
            64 * (B : ℝ) * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 3 +
            100 * (B : ℝ) * (G : ℝ) ^ 2 / (infNorm3 p : ℝ) := by ring
        linarith
    _ ≤ ∑ p ∈ box3Punctured B,
          (64 * (B : ℝ) * (G : ℝ) ^ 4 / (infNorm3 p : ℝ) ^ 3 +
           100 * (B : ℝ) * (G : ℝ) ^ 2 / (infNorm3 p : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 64 * (B : ℝ) * (G : ℝ) ^ 4 * (∑ p ∈ box3Punctured B, (1 : ℝ) / (infNorm3 p : ℝ) ^ 3) +
        100 * (B : ℝ) * (G : ℝ) ^ 2 * (∑ p ∈ box3Punctured B, (1 : ℝ) / (infNorm3 p : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ 64 * (B : ℝ) * (G : ℝ) ^ 4 * (54 * (Real.log (B : ℝ) + 1)) +
        100 * (B : ℝ) * (G : ℝ) ^ 2 * (54 * (B : ℝ) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left (sum_shell3_inv_cube_le B hB)
          (by positivity : (0 : ℝ) ≤ 64 * (B : ℝ) * (G : ℝ) ^ 4)
        have h2 := mul_le_mul_of_nonneg_left (sum_shell3_inv_le B)
          (by positivity : (0 : ℝ) ≤ 100 * (B : ℝ) * (G : ℝ) ^ 2)
        linarith
    _ = 3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
        5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2 := by ring

/-- Master Type II bilinear dispersion bound for bounded primitive boxes:
    if Bset subset box3 B, Gset subset box3 G with primitive elements and |b gamma| <= Mb,
    then (typeIISum Bset Gset a b)^2 <= (sum a^2) * Mb^2 *
      (2 * #Gset * (2B+1)^2 + (#Gset)^2 + 3456*B*G^4*(log B + 1) + 5400*B^3*G^2). -/
theorem typeIISum_sq_le_master {B G : ℕ} (hB : 1 ≤ B) (hG : 1 ≤ G)
    {Bset Gset : Finset CubicInt}
    (hBset : ∀ β ∈ Bset, toVec3 β ∈ box3 B)
    (hGset : ∀ γ ∈ Gset, toVec3 γ ∈ box3 G)
    (hprim : ∀ γ ∈ Gset, t2Gcd3 (revVec γ) = 1)
    {Mb : ℝ} (hMb : 0 ≤ Mb) (a b : CubicInt → ℝ) (hb : ∀ γ ∈ Gset, |b γ| ≤ Mb) :
    (typeIISum Bset Gset a b) ^ 2 ≤
      (∑ β ∈ Bset, (a β) ^ 2) * Mb ^ 2 *
        (2 * (Gset.card : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ 2 +
         (Gset.card : ℝ) ^ 2 +
         3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
         5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2) := by
  have hGne : ∀ γ ∈ Gset, γ ≠ 0 := fun γ hγ =>
    (revVec_ne_zero_iff γ).mp (ne_zero_of_gcd3_eq_one (hprim γ hγ))
  have hdisp := typeIISum_sq_le_box3_split hBset hGne a b
  have hinner :
      (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
        |b γ₁| * |b γ₂| *
          if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then
            ((2 * B + 1 : ℕ) : ℝ) ^ 2
          else
            (2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) + 1 : ℕ)) ≤
      Mb ^ 2 *
        (2 * (Gset.card : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ 2 +
         (Gset.card : ℝ) ^ 2 +
         3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
         5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2) := by
    have hsplit :
        (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          |b γ₁| * |b γ₂| *
            if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then
              ((2 * B + 1 : ℕ) : ℝ) ^ 2
            else
              (2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) + 1 : ℕ)) ≤
        ((2 * B + 1 : ℕ) : ℝ) ^ 2 *
          (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
            if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then |b γ₁| * |b γ₂| else 0) +
        Mb ^ 2 * (Gset.card : ℝ) ^ 2 +
        Mb ^ 2 *
          (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
            if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then (0 : ℝ)
            else ((2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) : ℕ) : ℝ)) := by
      have hcard_sq : Mb ^ 2 * (Gset.card : ℝ) ^ 2 =
          ∑ _γ₁ ∈ Gset, ∑ _γ₂ ∈ Gset, Mb ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hcard_sq, Finset.mul_sum, Finset.mul_sum]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun γ₁ hγ₁ => ?_)
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun γ₂ hγ₂ => ?_)
      have hbb : |b γ₁| * |b γ₂| ≤ Mb ^ 2 := by
        rw [sq]
        exact mul_le_mul (hb γ₁ hγ₁) (hb γ₂ hγ₂) (abs_nonneg _) hMb
      split_ifs with hcross
      · nlinarith [sq_nonneg Mb]
      · push_cast
        have hnn : (0 : ℝ) ≤ ((2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) : ℕ) : ℝ) :=
          Nat.cast_nonneg _
        have h1 : |b γ₁| * |b γ₂| *
            ((2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) : ℕ) : ℝ) ≤
            Mb ^ 2 * ((2 * (B / infNorm3 (primVec (t2Cross3 (revVec γ₁) (revVec γ₂)))) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hbb hnn
        nlinarith
    have hdiag :
        (∑ γ₁ ∈ Gset, ∑ γ₂ ∈ Gset,
          if t2Cross3 (revVec γ₁) (revVec γ₂) = (0, 0, 0) then |b γ₁| * |b γ₂| else 0) ≤
        2 * (Gset.card : ℝ) * Mb ^ 2 := by
      have h1 := sum_collinear_primitive_le hprim b
      have h2 : (∑ γ ∈ Gset, (b γ) ^ 2) ≤ (Gset.card : ℝ) * Mb ^ 2 := by
        calc ∑ γ ∈ Gset, (b γ) ^ 2 ≤ ∑ _γ ∈ Gset, Mb ^ 2 :=
              Finset.sum_le_sum (fun γ hγ => by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hb γ hγ) 2)
          _ = (Gset.card : ℝ) * Mb ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      linarith
    have hoff := sum_offdiag_cross3_le hB hG hGset
    have hdiag_mul := mul_le_mul_of_nonneg_left hdiag (sq_nonneg ((2 * B + 1 : ℕ) : ℝ))
    have hoff_mul := mul_le_mul_of_nonneg_left hoff (sq_nonneg Mb)
    linarith
  have hA_nn : 0 ≤ ∑ β ∈ Bset, (a β) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hfinal := le_trans hdisp (mul_le_mul_of_nonneg_left hinner hA_nn)
  linarith [show (∑ β ∈ Bset, (a β) ^ 2) * (Mb ^ 2 *
      (2 * (Gset.card : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ 2 +
       (Gset.card : ℝ) ^ 2 +
       3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
       5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2)) =
      (∑ β ∈ Bset, (a β) ^ 2) * Mb ^ 2 *
      (2 * (Gset.card : ℝ) * ((2 * B + 1 : ℕ) : ℝ) ^ 2 +
       (Gset.card : ℝ) ^ 2 +
       3456 * (B : ℝ) * (G : ℝ) ^ 4 * (Real.log (B : ℝ) + 1) +
       5400 * (B : ℝ) ^ 3 * (G : ℝ) ^ 2) by ring]

end HeathBrown2001
