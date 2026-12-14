import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBilinearMaster

/-!
# Module 9C-1: Short-Box Projection and Zero-Discrepancy Type II Bilinear Error

Provides two clean `L2`-contractive short-box projections on `V subset [-G, G]^3`:
1. `t2BoxModProj G h W V beta`: averages `beta` on each residue class `b = r (mod W)` inside
   every short box `t2ShortBox3 G h idx V`. For `f = beta - t2BoxModProj G h W V beta`,
   both the short-box sums and all congruence-class discrepancies mod `d | W` vanish identically
   (`DeltaBox = 0`), yielding `typeII_prim_bilinear_sub_modProj_le` for arbitrary `c, beta`.
2. `t2BoxPredProj G h P V beta`: averages `beta` on `(t2ShortBox3 G h idx V).filter P`
   (e.g. `gcd(N(b), P(Y)) = 1`), giving identically zero short-box sums and `L2`-contraction,
   yielding `typeII_prim_bilinear_sub_predProj_le` whenever `beta - t2BoxPredProj` has small
   mod-`d` discrepancy for `2 <= d <= Q0`.
-/

namespace HeathBrown2001

open scoped Classical

noncomputable section

/-! ## Section 1: Generic Orthogonal Projection onto Fiber Means -/

/-- Mean of `beta` over a finite set `S : Finset Vec3Z` (zero if `S` is empty). -/
def finsetMean3 (S : Finset Vec3Z) (beta : Vec3Z → ℂ) : ℂ :=
  if S.card = 0 then 0 else (∑ b ∈ S, beta b) / (S.card : ℂ)

lemma sum_sub_finsetMean3 (S : Finset Vec3Z) (beta : Vec3Z → ℂ) :
    (∑ b ∈ S, (beta b - finsetMean3 S beta)) = 0 := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp
  · unfold finsetMean3
    simp only [h0, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    field_simp [hne]
    ring

lemma norm_finsetMean3_le (S : Finset Vec3Z) (beta : Vec3Z → ℂ) {M : ℝ}
    (hM : 0 ≤ M) (hbeta : ∀ b ∈ S, ‖beta b‖ ≤ M) :
    ‖finsetMean3 S beta‖ ≤ M := by
  by_cases h0 : S.card = 0
  · unfold finsetMean3; simp only [h0, ↓reduceIte, norm_zero]; exact hM
  · unfold finsetMean3
    simp only [h0, ↓reduceIte, norm_div, Complex.norm_natCast]
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [div_le_iff₀ hpos]
    calc ‖∑ b ∈ S, beta b‖ ≤ ∑ b ∈ S, ‖beta b‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ S, M := Finset.sum_le_sum fun b hb => hbeta b hb
      _ = M * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma sum_norm_sq_sub_finsetMean3_le (S : Finset Vec3Z) (beta : Vec3Z → ℂ) :
    (∑ b ∈ S, ‖beta b - finsetMean3 S beta‖ ^ 2) ≤ ∑ b ∈ S, ‖beta b‖ ^ 2 := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]; simp
  · set m : ℂ := finsetMean3 S beta
    have hne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    have hsum_eq : (∑ b ∈ S, beta b) = (S.card : ℂ) * m := by
      dsimp only [m, finsetMean3]
      simp only [h0, ↓reduceIte]
      field_simp [hne]
    have hexpand : ∀ b : Vec3Z,
        ‖beta b - m‖ ^ 2 = ‖beta b‖ ^ 2 + ‖m‖ ^ 2 - 2 * (beta b * starRingEnd ℂ m).re := by
      intro b
      have h1 : (‖beta b - m‖ ^ 2 : ℝ) = ((beta b - m) * starRingEnd ℂ (beta b - m)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h2 : (‖beta b‖ ^ 2 : ℝ) = (beta b * starRingEnd ℂ (beta b)).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have h3 : (‖m‖ ^ 2 : ℝ) = (m * starRingEnd ℂ m).re := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hconj : (m * starRingEnd ℂ (beta b)).re = (beta b * starRingEnd ℂ m).re := by
        have := Complex.conj_re (m * starRingEnd ℂ (beta b))
        simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm] at this
        exact this.symm
      rw [h1, h2, h3, map_sub]
      have halg : (beta b - m) * (starRingEnd ℂ (beta b) - starRingEnd ℂ m) =
          beta b * starRingEnd ℂ (beta b) + m * starRingEnd ℂ m -
          beta b * starRingEnd ℂ m - m * starRingEnd ℂ (beta b) := by ring
      rw [halg, Complex.sub_re, Complex.sub_re, Complex.add_re, hconj]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Complex.re_sum, ← Finset.sum_mul, hsum_eq]
    have hm_re : ((S.card : ℂ) * m * starRingEnd ℂ m).re = (S.card : ℝ) * ‖m‖ ^ 2 := by
      rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have : ((S.card : ℂ) * ((‖m‖ ^ 2 : ℝ) : ℂ)) = (((S.card : ℝ) * ‖m‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hm_re]
    have hnn : 0 ≤ (S.card : ℝ) * ‖m‖ ^ 2 := by positivity
    linarith

/-! ## Section 2: Short-Box Mod-W Projection (`t2BoxModProj`) -/

/-- Short-box index containing `b` (canonical via floor division `(b + G) / h`). -/
def t2ShortBoxIdxOf (G h : ℕ) (b : Vec3Z) : (ℕ × ℕ) × ℕ :=
  (((b.1 + (G : ℤ)).toNat / h, (b.2.1 + (G : ℤ)).toNat / h), (b.2.2 + (G : ℤ)).toNat / h)

lemma mem_t2ShortBox3_idxOf {G h K : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) {b : Vec3Z} (hb : b ∈ V) :
    t2ShortBoxIdxOf G h b ∈ t2ShortBoxIdx K ∧ b ∈ t2ShortBox3 G h (t2ShortBoxIdxOf G h b) V := by
  have hbox := hV_box b hb
  unfold vec3InfNorm at hbox
  have h1d : ∀ x : ℤ, x.natAbs ≤ G →
      (x + (G : ℤ)).toNat / h < K ∧
      -(G : ℤ) + (((x + (G : ℤ)).toNat / h : ℕ) : ℤ) * (h : ℤ) ≤ x ∧
      x < -(G : ℤ) + ((((x + (G : ℤ)).toNat / h + 1 : ℕ) : ℤ)) * (h : ℤ) := by
    intro x hx
    have hnn : 0 ≤ x + (G : ℤ) := by omega
    have hle2G : (x + (G : ℤ)).toNat ≤ 2 * G := by omega
    set i : ℕ := (x + (G : ℤ)).toNat / h
    have hi_lt : i < K := (Nat.div_lt_iff_lt_mul (by omega)).mpr (lt_of_le_of_lt hle2G hcov)
    have hmul : i * h ≤ (x + (G : ℤ)).toNat := Nat.div_mul_le_self _ _
    have hcast : ((i * h : ℕ) : ℤ) ≤ ((x + (G : ℤ)).toNat : ℤ) := by exact_mod_cast hmul
    rw [Nat.cast_mul, Int.toNat_of_nonneg hnn] at hcast
    have hlt : (x + (G : ℤ)).toNat < (i + 1) * h := by
      have hdiv := Nat.lt_div_mul_add (a := (x + (G : ℤ)).toNat) (b := h) (by omega)
      have heq : (i + 1) * h = (x + (G : ℤ)).toNat / h * h + h := by dsimp only [i]; ring
      linarith
    have hcast2 : ((x + (G : ℤ)).toNat : ℤ) < (((i + 1) * h : ℕ) : ℤ) := by exact_mod_cast hlt
    rw [Nat.cast_mul, Int.toNat_of_nonneg hnn] at hcast2
    exact ⟨hi_lt, by linarith, by linarith⟩
  have h1 := h1d b.1 (le_trans (le_max_left _ _) hbox)
  have h2 := h1d b.2.1 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hbox)
  have h3 := h1d b.2.2 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hbox)
  refine ⟨?_, ?_⟩
  · unfold t2ShortBoxIdx t2ShortBoxIdxOf
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨⟨h1.1, h2.1⟩, h3.1⟩
  · unfold t2ShortBox3 t2ShortBoxIdxOf
    exact Finset.mem_filter.mpr ⟨hb, h1.2.1, h1.2.2, h2.2.1, h2.2.2, h3.2.1, h3.2.2⟩

lemma t2ShortBoxIdxOf_eq_of_mem {G h K : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    {idx : (ℕ × ℕ) × ℕ} (hidx : idx ∈ t2ShortBoxIdx K)
    {b : Vec3Z} (hb : b ∈ t2ShortBox3 G h idx V) :
    t2ShortBoxIdxOf G h b = idx := by
  have hbV : b ∈ V := t2ShortBox3_subset G h idx V hb
  have hown := mem_t2ShortBox3_idxOf hh hcov hV_box hbV
  by_contra hne
  have hdisj := t2ShortBox3_pairwiseDisjoint G h K hh V hown.1 hidx hne
  exact Finset.disjoint_left.mp hdisj hown.2 hb

/-- Residue class of `b : Vec3Z` modulo `W` in `t2ShortBox3 G h idx V`. -/
def t2ShortBoxModClass (G h W : ℕ) (idx : (ℕ × ℕ) × ℕ) (r : (ℕ × ℕ) × ℕ)
    (V : Finset Vec3Z) : Finset Vec3Z :=
  (t2ShortBox3 G h idx V).filter fun b =>
    b.1 % (W : ℤ) = (r.1.1 : ℤ) ∧
    b.2.1 % (W : ℤ) = (r.1.2 : ℤ) ∧
    b.2.2 % (W : ℤ) = (r.2 : ℤ)

/-- Residue triple `((b.1 % W).toNat, (b.2.1 % W).toNat, (b.2.2 % W).toNat)`. -/
def vec3ModTriple (W : ℕ) (b : Vec3Z) : (ℕ × ℕ) × ℕ :=
  (((b.1 % (W : ℤ)).toNat, (b.2.1 % (W : ℤ)).toNat), (b.2.2 % (W : ℤ)).toNat)

lemma vec3ModTriple_mem {W : ℕ} (hW : 1 ≤ W) (b : Vec3Z) :
    vec3ModTriple W b ∈ t2ShortBoxIdx W := by
  have hW_pos : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hW
  unfold vec3ModTriple t2ShortBoxIdx
  simp only [Finset.mem_product, Finset.mem_range]
  have h1 : (b.1 % (W : ℤ)).toNat < W := by
    have := Int.emod_lt_of_pos b.1 hW_pos; have := Int.emod_nonneg b.1 hW_pos.ne'; omega
  have h2 : (b.2.1 % (W : ℤ)).toNat < W := by
    have := Int.emod_lt_of_pos b.2.1 hW_pos; have := Int.emod_nonneg b.2.1 hW_pos.ne'; omega
  have h3 : (b.2.2 % (W : ℤ)).toNat < W := by
    have := Int.emod_lt_of_pos b.2.2 hW_pos; have := Int.emod_nonneg b.2.2 hW_pos.ne'; omega
  exact ⟨⟨h1, h2⟩, h3⟩

lemma mem_t2ShortBoxModClass_self {G h W : ℕ} (hW : 1 ≤ W) (idx : (ℕ × ℕ) × ℕ)
    (V : Finset Vec3Z) {b : Vec3Z} (hb : b ∈ t2ShortBox3 G h idx V) :
    b ∈ t2ShortBoxModClass G h W idx (vec3ModTriple W b) V := by
  have hW_pos : (0 : ℤ) < (W : ℤ) := by exact_mod_cast hW
  unfold t2ShortBoxModClass vec3ModTriple
  refine Finset.mem_filter.mpr ⟨hb, ?_, ?_, ?_⟩
  · exact (Int.toNat_of_nonneg (Int.emod_nonneg b.1 hW_pos.ne')).symm
  · exact (Int.toNat_of_nonneg (Int.emod_nonneg b.2.1 hW_pos.ne')).symm
  · exact (Int.toNat_of_nonneg (Int.emod_nonneg b.2.2 hW_pos.ne')).symm

lemma t2ShortBoxModClass_pairwiseDisjoint (G h W : ℕ) (idx : (ℕ × ℕ) × ℕ) (V : Finset Vec3Z) :
    ((t2ShortBoxIdx W) : Set ((ℕ × ℕ) × ℕ)).PairwiseDisjoint
      (fun r => t2ShortBoxModClass G h W idx r V) := by
  intro r1 _ r2 _ hne
  change Disjoint (t2ShortBoxModClass G h W idx r1 V) (t2ShortBoxModClass G h W idx r2 V)
  rw [Finset.disjoint_left]
  intro b hb1 hb2
  have h1 := (Finset.mem_filter.mp hb1).2
  have h2 := (Finset.mem_filter.mp hb2).2
  apply hne
  rcases r1 with ⟨⟨a1, b1⟩, c1⟩; rcases r2 with ⟨⟨a2, b2⟩, c2⟩
  simp only [Prod.mk.injEq] at h1 h2 ⊢
  exact ⟨⟨by omega, by omega⟩, by omega⟩

lemma biUnion_t2ShortBoxModClass_eq {G h W : ℕ} (hW : 1 ≤ W) (idx : (ℕ × ℕ) × ℕ)
    (V : Finset Vec3Z) :
    (t2ShortBoxIdx W).biUnion (fun r => t2ShortBoxModClass G h W idx r V) =
      t2ShortBox3 G h idx V := by
  ext b
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨r, _, hb⟩; exact (Finset.mem_filter.mp hb).1
  · intro hb; exact ⟨vec3ModTriple W b, vec3ModTriple_mem hW b, mem_t2ShortBoxModClass_self hW idx V hb⟩

/-- Short-box mod-`W` projection of `beta` on `V`. -/
def t2BoxModProj (G h W : ℕ) (V : Finset Vec3Z) (beta : Vec3Z → ℂ) (b : Vec3Z) : ℂ :=
  finsetMean3 (t2ShortBoxModClass G h W (t2ShortBoxIdxOf G h b) (vec3ModTriple W b) V) beta

lemma t2BoxModProj_eq_on_class {G h K W : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h) (hW : 1 ≤ W)
    {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) (beta : Vec3Z → ℂ)
    {idx : (ℕ × ℕ) × ℕ} (hidx : idx ∈ t2ShortBoxIdx K)
    {r : (ℕ × ℕ) × ℕ} (hr : r ∈ t2ShortBoxIdx W)
    {b : Vec3Z} (hb : b ∈ t2ShortBoxModClass G h W idx r V) :
    t2BoxModProj G h W V beta b = finsetMean3 (t2ShortBoxModClass G h W idx r V) beta := by
  have hb_box : b ∈ t2ShortBox3 G h idx V := (Finset.mem_filter.mp hb).1
  have hidx_eq : t2ShortBoxIdxOf G h b = idx := t2ShortBoxIdxOf_eq_of_mem hh hcov hV_box hidx hb_box
  have hr_eq : vec3ModTriple W b = r := by
    have hown := mem_t2ShortBoxModClass_self hW idx V hb_box
    by_contra hne
    have hdisj := t2ShortBoxModClass_pairwiseDisjoint G h W idx V (vec3ModTriple_mem hW b) hr hne
    exact Finset.disjoint_left.mp hdisj hown hb
  unfold t2BoxModProj
  rw [hidx_eq, hr_eq]

lemma sum_sub_t2BoxModProj_mod_dvd_eq_zero {G h K W : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    (hW : 1 ≤ W) {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) (beta : Vec3Z → ℂ)
    {idx : (ℕ × ℕ) × ℕ} (hidx : idx ∈ t2ShortBoxIdx K)
    {d : ℕ} (hdW : d ∣ W) (r1 r2 r3 : ℕ) :
    (∑ b ∈ (t2ShortBox3 G h idx V).filter (fun b =>
        (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
        (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
        (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))),
      (beta b - t2BoxModProj G h W V beta b)) = 0 := by
  set F : Finset Vec3Z := (t2ShortBox3 G h idx V).filter (fun b =>
    (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
    (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
    (d : ℤ) ∣ (b.2.2 - (r3 : ℤ)))
  set R : Finset ((ℕ × ℕ) × ℕ) := (t2ShortBoxIdx W).filter (fun r =>
    (d : ℤ) ∣ ((r.1.1 : ℤ) - (r1 : ℤ)) ∧
    (d : ℤ) ∣ ((r.1.2 : ℤ) - (r2 : ℤ)) ∧
    (d : ℤ) ∣ ((r.2 : ℤ) - (r3 : ℤ)))
  have hF_eq : F = R.biUnion (fun r => t2ShortBoxModClass G h W idx r V) := by
    have hdWZ : (d : ℤ) ∣ (W : ℤ) := by exact_mod_cast hdW
    ext b
    rw [Finset.mem_biUnion]
    constructor
    · intro hb
      have hb' := Finset.mem_filter.mp hb
      refine ⟨vec3ModTriple W b, ?_, mem_t2ShortBoxModClass_self hW idx V hb'.1⟩
      refine Finset.mem_filter.mpr ⟨vec3ModTriple_mem hW b, ?_⟩
      have hself := (Finset.mem_filter.mp (mem_t2ShortBoxModClass_self hW idx V hb'.1)).2
      have hcoord : ∀ (x c : ℤ) (q : ℕ), (d : ℤ) ∣ (x - c) → x % (W : ℤ) = (q : ℤ) →
          (d : ℤ) ∣ ((q : ℤ) - c) := by
        intro x c q hxc hmod
        have hdiv : (W : ℤ) ∣ (x - (q : ℤ)) := by
          rw [← hmod]
          exact ⟨x / (W : ℤ), by linarith [Int.mul_ediv_add_emod x (W : ℤ)]⟩
        have h1 : (d : ℤ) ∣ (x - (q : ℤ)) := dvd_trans hdWZ hdiv
        have h2 : (d : ℤ) ∣ ((x - c) - (x - (q : ℤ))) := dvd_sub hxc h1
        simpa [sub_sub_sub_cancel_left] using h2
      exact ⟨hcoord b.1 (r1 : ℤ) _ hb'.2.1 hself.1,
        hcoord b.2.1 (r2 : ℤ) _ hb'.2.2.1 hself.2.1,
        hcoord b.2.2 (r3 : ℤ) _ hb'.2.2.2 hself.2.2⟩
    · rintro ⟨r, hr, hb⟩
      have hr' := Finset.mem_filter.mp hr
      have hb' := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hb'.1, ?_⟩
      have hcoord : ∀ (x c : ℤ) (q : ℕ), (d : ℤ) ∣ ((q : ℤ) - c) → x % (W : ℤ) = (q : ℤ) →
          (d : ℤ) ∣ (x - c) := by
        intro x c q hqc hmod
        have hdiv : (W : ℤ) ∣ (x - (q : ℤ)) := by
          rw [← hmod]
          exact ⟨x / (W : ℤ), by linarith [Int.mul_ediv_add_emod x (W : ℤ)]⟩
        have h1 : (d : ℤ) ∣ (x - (q : ℤ)) := dvd_trans hdWZ hdiv
        have h2 : (d : ℤ) ∣ ((x - (q : ℤ)) + ((q : ℤ) - c)) := dvd_add h1 hqc
        simpa using h2
      exact ⟨hcoord b.1 (r1 : ℤ) _ hr'.2.1 hb'.2.1,
        hcoord b.2.1 (r2 : ℤ) _ hr'.2.2.1 hb'.2.2.1,
        hcoord b.2.2 (r3 : ℤ) _ hr'.2.2.2 hb'.2.2.2⟩
  rw [hF_eq, Finset.sum_biUnion (fun r1 hr1 r2 hr2 hne =>
    t2ShortBoxModClass_pairwiseDisjoint G h W idx V
      (Finset.mem_filter.mp hr1).1 (Finset.mem_filter.mp hr2).1 hne)]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrW : r ∈ t2ShortBoxIdx W := (Finset.mem_filter.mp hr).1
  have hcongr : (∑ b ∈ t2ShortBoxModClass G h W idx r V, (beta b - t2BoxModProj G h W V beta b)) =
      ∑ b ∈ t2ShortBoxModClass G h W idx r V,
        (beta b - finsetMean3 (t2ShortBoxModClass G h W idx r V) beta) :=
    Finset.sum_congr rfl fun b hb => by rw [t2BoxModProj_eq_on_class hh hcov hW hV_box beta hidx hrW hb]
  rw [hcongr, sum_sub_finsetMean3]

lemma sum_sub_t2BoxModProj_box_eq_zero {G h K W : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    (hW : 1 ≤ W) {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) (beta : Vec3Z → ℂ)
    {idx : (ℕ × ℕ) × ℕ} (hidx : idx ∈ t2ShortBoxIdx K) :
    (∑ b ∈ t2ShortBox3 G h idx V, (beta b - t2BoxModProj G h W V beta b)) = 0 := by
  have h1 := sum_sub_t2BoxModProj_mod_dvd_eq_zero hh hcov hW hV_box beta hidx (one_dvd W) 0 0 0
  have hfilt : (t2ShortBox3 G h idx V).filter (fun b =>
      ((1 : ℕ) : ℤ) ∣ (b.1 - ((0 : ℕ) : ℤ)) ∧
      ((1 : ℕ) : ℤ) ∣ (b.2.1 - ((0 : ℕ) : ℤ)) ∧
      ((1 : ℕ) : ℤ) ∣ (b.2.2 - ((0 : ℕ) : ℤ))) = t2ShortBox3 G h idx V := by
    ext b; simp
  rwa [hfilt] at h1

lemma norm_sub_t2BoxModProj_le {G h K W : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h) (_hW : 1 ≤ W)
    {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) (beta : Vec3Z → ℂ)
    {M : ℝ} (hM : 0 ≤ M) (hbeta : ∀ b ∈ V, ‖beta b‖ ≤ M) {b : Vec3Z} (hb : b ∈ V) :
    ‖beta b - t2BoxModProj G h W V beta b‖ ≤ 2 * M := by
  have hown := mem_t2ShortBox3_idxOf hh hcov hV_box hb
  have hproj : ‖t2BoxModProj G h W V beta b‖ ≤ M :=
    norm_finsetMean3_le _ beta hM fun b' hb' =>
      hbeta b' (t2ShortBox3_subset G h _ V (Finset.mem_filter.mp hb').1)
  calc ‖beta b - t2BoxModProj G h W V beta b‖
      ≤ ‖beta b‖ + ‖t2BoxModProj G h W V beta b‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hbeta b hb) hproj
    _ = 2 * M := by ring

lemma sum_norm_sq_sub_t2BoxModProj_le {G h K W : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    (hW : 1 ≤ W) {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G) (beta : Vec3Z → ℂ) :
    (∑ b ∈ V, ‖beta b - t2BoxModProj G h W V beta b‖ ^ 2) ≤ ∑ b ∈ V, ‖beta b‖ ^ 2 := by
  rw [← sum_t2ShortBox3_eq hh hcov hV_box, ← sum_t2ShortBox3_eq hh hcov hV_box]
  refine Finset.sum_le_sum fun idx hidx => ?_
  rw [← biUnion_t2ShortBoxModClass_eq hW idx V,
      Finset.sum_biUnion (t2ShortBoxModClass_pairwiseDisjoint G h W idx V),
      Finset.sum_biUnion (t2ShortBoxModClass_pairwiseDisjoint G h W idx V)]
  refine Finset.sum_le_sum fun r hr => ?_
  have hcongr : (∑ b ∈ t2ShortBoxModClass G h W idx r V,
        ‖beta b - t2BoxModProj G h W V beta b‖ ^ 2) =
      ∑ b ∈ t2ShortBoxModClass G h W idx r V,
        ‖beta b - finsetMean3 (t2ShortBoxModClass G h W idx r V) beta‖ ^ 2 :=
    Finset.sum_congr rfl fun b hb => by rw [t2BoxModProj_eq_on_class hh hcov hW hV_box beta hidx hr hb]
  rw [hcongr]
  exact sum_norm_sq_sub_finsetMean3_le _ beta

/-- **Zero-Discrepancy Master Type II Bilinear Error Bound (Way 2)**:
    For ANY `c, beta` and `W` divisible by every `d in [2, Q0]`, the error
    `f = beta - t2BoxModProj G h W V beta` has identically zero `DeltaBox` and identically
    zero short-box sums, so the bilinear orthogonality sum is bounded solely by the
    divisor-free `L2` and `Mf^2` terms! -/
theorem typeII_prim_bilinear_sub_modProj_le (U V : Finset Vec3Z)
    {B G G0 Q0 W D1 D2 h K : ℕ}
    (hB : 1 ≤ B)
    (hU_prim : ∀ a ∈ U, isPrimitive3 a) (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    (hV_prim : ∀ b ∈ V, isPrimitive3 b) (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hG0_le : G0 ≤ G) (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b)
    (hQ0 : 1 ≤ Q0) (hW : 1 ≤ W) (hW_dvd : ∀ d ∈ Finset.Icc 2 Q0, d ∣ W)
    (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    (c beta : Vec3Z → ℂ)
    {Mbeta tauMaxV : ℝ}
    (hMbeta : 0 ≤ Mbeta) (hbeta : ∀ b ∈ V, ‖beta b‖ ≤ Mbeta)
    (htauV : 0 ≤ tauMaxV) (htauV_le : ∀ m ∈ Finset.Icc 1 (2 * G ^ 2), (m.divisors.card : ℝ) ≤ tauMaxV) :
    ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0),
        (beta b - t2BoxModProj G h W V beta b)‖ ^ 2 ≤
      (∑ a ∈ U, ‖c a‖ ^ 2) *
        ((2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
          2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
          (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
          2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
               8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
               4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
          2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
            ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
              Real.log ((D2 : ℝ) / (D1 : ℝ)) +
             (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
          2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2) * (∑ b ∈ V, ‖beta b‖ ^ 2) +
         (1 + tauMaxV ^ 2) * (34992 * Mbeta ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)))) := by
  let f : Vec3Z → ℂ := fun b => beta b - t2BoxModProj G h W V beta b
  have hmaster := typeII_prim_bilinear_master_le U V hB hU_prim hU_box hV_prim hV_box
    hG0 hG0_le hV_norm hQ0 hD1 hQ0D1 hD12 hh hcov c f
    (Mf := 2 * Mbeta) (tauMaxV := tauMaxV) (DeltaBox := 0)
    (by linarith) (fun b hb => norm_sub_t2BoxModProj_le hh hcov hW hV_box beta hMbeta hbeta hb)
    htauV htauV_le le_rfl
    (fun idx hidx d hd r1 _ r2 _ r3 _ => by
      dsimp only [f]
      rw [sum_sub_t2BoxModProj_mod_dvd_eq_zero hh hcov hW hV_box beta hidx (hW_dvd d hd) r1 r2 r3,
        norm_zero])
  have hbox0 : (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) = 0 :=
    Finset.sum_eq_zero fun idx hidx => by
      dsimp only [f]
      rw [sum_sub_t2BoxModProj_box_eq_zero hh hcov hW hV_box beta hidx, norm_zero]
  rw [hbox0] at hmaster
  have hL2_le : ∑ b ∈ V, ‖f b‖ ^ 2 ≤ ∑ b ∈ V, ‖beta b‖ ^ 2 :=
    sum_norm_sq_sub_t2BoxModProj_le hh hcov hW hV_box beta
  have hD2 : 1 ≤ D2 := le_trans hD1 hD12
  have hlog_nn : 0 ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)) := by
    apply Real.log_nonneg
    rw [one_le_div (by exact_mod_cast hD1)]
    exact_mod_cast hD12
  have hLS_nn : 0 ≤ t2SharpLSFactorNoTau h Q0 D1 D2 := t2SharpLSFactorNoTau_nonneg h Q0 D1 D2 hQ0 hD2
  have hfac_nn : 0 ≤
      2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
      2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
      (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
      2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
           8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
           4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
      2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
        ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
          Real.log ((D2 : ℝ) / (D1 : ℝ)) +
         (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
      2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2 := by positivity
  have hL2c_nn : 0 ≤ ∑ a ∈ U, ‖c a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrew : (1 + tauMaxV ^ 2) * (8748 * (2 * Mbeta) ^ 2 * (G : ℝ) ^ 4 *
        min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
      (8 / (D1 : ℝ)) * (0 : ℝ) ^ 2 +
      2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * (0 : ℝ) ^ 2 =
      (1 + tauMaxV ^ 2) * (34992 * Mbeta ^ 2 * (G : ℝ) ^ 4 *
        min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) := by ring
  have hstep : _ ≤ _ := mul_le_mul_of_nonneg_left hL2_le hfac_nn
  exact hmaster.trans (mul_le_mul_of_nonneg_left (by linarith [hrew, hstep]) hL2c_nn)

/-! ## Section 3: Short-Box Predicate Projection (`t2BoxPredProj`, Way 1) -/

/-- Short-box projection of `beta` onto a predicate `P : Vec3Z -> Prop` (e.g. coprime to `P(Y)`):
    constant equal to the mean of `beta` on `(t2ShortBox3 G h idx V).filter P`, and `0` outside `P`. -/
def t2BoxPredProj (G h : ℕ) (P : Vec3Z → Prop) (V : Finset Vec3Z) (beta : Vec3Z → ℂ)
    (b : Vec3Z) : ℂ :=
  if P b then finsetMean3 ((t2ShortBox3 G h (t2ShortBoxIdxOf G h b) V).filter P) beta else 0

lemma sum_sub_t2BoxPredProj_box_eq_zero {G h K : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    {P : Vec3Z → Prop} {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (beta : Vec3Z → ℂ) (hsupp : ∀ b ∈ V, ¬ P b → beta b = 0)
    {idx : (ℕ × ℕ) × ℕ} (hidx : idx ∈ t2ShortBoxIdx K) :
    (∑ b ∈ t2ShortBox3 G h idx V, (beta b - t2BoxPredProj G h P V beta b)) = 0 := by
  have hfilt : (∑ b ∈ t2ShortBox3 G h idx V, (beta b - t2BoxPredProj G h P V beta b)) =
      ∑ b ∈ (t2ShortBox3 G h idx V).filter P,
        (beta b - finsetMean3 ((t2ShortBox3 G h idx V).filter P) beta) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hidx_eq := t2ShortBoxIdxOf_eq_of_mem hh hcov hV_box hidx hb
    by_cases hP : P b
    · simp only [hP, ↓reduceIte, t2BoxPredProj, hidx_eq]
    · simp only [hP, ↓reduceIte, t2BoxPredProj, hsupp b (t2ShortBox3_subset G h idx V hb) hP, sub_zero]
  rw [hfilt, sum_sub_finsetMean3]

lemma norm_sub_t2BoxPredProj_le {G h K : ℕ} (_hh : 1 ≤ h) (_hcov : 2 * G < K * h)
    {P : Vec3Z → Prop} {V : Finset Vec3Z} (_hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (beta : Vec3Z → ℂ) {M : ℝ} (hM : 0 ≤ M) (hbeta : ∀ b ∈ V, ‖beta b‖ ≤ M)
    {b : Vec3Z} (hb : b ∈ V) :
    ‖beta b - t2BoxPredProj G h P V beta b‖ ≤ 2 * M := by
  have hproj : ‖t2BoxPredProj G h P V beta b‖ ≤ M := by
    unfold t2BoxPredProj
    split_ifs
    · exact norm_finsetMean3_le _ beta hM fun b' hb' =>
        hbeta b' (t2ShortBox3_subset G h _ V (Finset.mem_filter.mp hb').1)
    · rw [norm_zero]; exact hM
  calc ‖beta b - t2BoxPredProj G h P V beta b‖
      ≤ ‖beta b‖ + ‖t2BoxPredProj G h P V beta b‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hbeta b hb) hproj
    _ = 2 * M := by ring

lemma sum_norm_sq_sub_t2BoxPredProj_le {G h K : ℕ} (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    {P : Vec3Z → Prop} {V : Finset Vec3Z} (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (beta : Vec3Z → ℂ) (hsupp : ∀ b ∈ V, ¬ P b → beta b = 0) :
    (∑ b ∈ V, ‖beta b - t2BoxPredProj G h P V beta b‖ ^ 2) ≤ ∑ b ∈ V, ‖beta b‖ ^ 2 := by
  rw [← sum_t2ShortBox3_eq hh hcov hV_box, ← sum_t2ShortBox3_eq hh hcov hV_box]
  refine Finset.sum_le_sum fun idx hidx => ?_
  have hlhs : (∑ b ∈ t2ShortBox3 G h idx V, ‖beta b - t2BoxPredProj G h P V beta b‖ ^ 2) =
      ∑ b ∈ (t2ShortBox3 G h idx V).filter P,
        ‖beta b - finsetMean3 ((t2ShortBox3 G h idx V).filter P) beta‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hidx_eq := t2ShortBoxIdxOf_eq_of_mem hh hcov hV_box hidx hb
    by_cases hP : P b
    · simp only [hP, ↓reduceIte, t2BoxPredProj, hidx_eq]
    · simp only [hP, ↓reduceIte, t2BoxPredProj, hsupp b (t2ShortBox3_subset G h idx V hb) hP,
        sub_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  have hrhs : (∑ b ∈ (t2ShortBox3 G h idx V).filter P, ‖beta b‖ ^ 2) ≤
      ∑ b ∈ t2ShortBox3 G h idx V, ‖beta b‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  rw [hlhs]
  exact (sum_norm_sq_sub_finsetMean3_le _ beta).trans hrhs

/-- **Predicate-Projected Master Type II Bilinear Error Bound (Way 1)**:
    For `beta` supported on `P` with mod-`d` discrepancy `<= DeltaBox` for `2 <= d <= Q0`,
    the error `f = beta - t2BoxPredProj G h P V beta` has identically zero short-box sums
    and `L2`-contraction `<= sum_{b in V} ||beta b||^2`. -/
theorem typeII_prim_bilinear_sub_predProj_le (U V : Finset Vec3Z)
    {B G G0 Q0 D1 D2 h K : ℕ}
    (hB : 1 ≤ B)
    (hU_prim : ∀ a ∈ U, isPrimitive3 a) (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    (hV_prim : ∀ b ∈ V, isPrimitive3 b) (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hG0_le : G0 ≤ G) (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b)
    (hQ0 : 1 ≤ Q0) (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    (P : Vec3Z → Prop) (c beta : Vec3Z → ℂ)
    (hsupp : ∀ b ∈ V, ¬ P b → beta b = 0)
    {Mbeta tauMaxV DeltaBox : ℝ}
    (hMbeta : 0 ≤ Mbeta) (hbeta : ∀ b ∈ V, ‖beta b‖ ≤ Mbeta)
    (htauV : 0 ≤ tauMaxV) (htauV_le : ∀ m ∈ Finset.Icc 1 (2 * G ^ 2), (m.divisors.card : ℝ) ≤ tauMaxV)
    (hDelta : 0 ≤ DeltaBox)
    (hdisc : ∀ idx ∈ t2ShortBoxIdx K,
      ∀ d ∈ Finset.Icc 2 Q0,
      ∀ r1 ∈ Finset.range d, ∀ r2 ∈ Finset.range d, ∀ r3 ∈ Finset.range d,
        ‖∑ b ∈ (t2ShortBox3 G h idx V).filter (fun b =>
            (d : ℤ) ∣ (b.1 - (r1 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.1 - (r2 : ℤ)) ∧
            (d : ℤ) ∣ (b.2.2 - (r3 : ℤ))),
          (beta b - t2BoxPredProj G h P V beta b)‖ ≤ DeltaBox) :
    ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0),
        (beta b - t2BoxPredProj G h P V beta b)‖ ^ 2 ≤
      (∑ a ∈ U, ‖c a‖ ^ 2) *
        ((2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
          2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
          (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
          2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
               8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
               4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
          2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
            ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
              Real.log ((D2 : ℝ) / (D1 : ℝ)) +
             (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
          2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2) * (∑ b ∈ V, ‖beta b‖ ^ 2) +
         (1 + tauMaxV ^ 2) * (34992 * Mbeta ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
         2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2) := by
  let f : Vec3Z → ℂ := fun b => beta b - t2BoxPredProj G h P V beta b
  have hmaster := typeII_prim_bilinear_master_le U V hB hU_prim hU_box hV_prim hV_box
    hG0 hG0_le hV_norm hQ0 hD1 hQ0D1 hD12 hh hcov c f
    (Mf := 2 * Mbeta) (tauMaxV := tauMaxV) (DeltaBox := DeltaBox)
    (by linarith) (fun b hb => norm_sub_t2BoxPredProj_le hh hcov hV_box beta hMbeta hbeta hb)
    htauV htauV_le hDelta hdisc
  have hbox0 : (∑ idx ∈ t2ShortBoxIdx K, ‖∑ b ∈ t2ShortBox3 G h idx V, f b‖) = 0 :=
    Finset.sum_eq_zero fun idx hidx => by
      dsimp only [f]
      rw [sum_sub_t2BoxPredProj_box_eq_zero hh hcov hV_box beta hsupp hidx, norm_zero]
  rw [hbox0] at hmaster
  have hL2_le : ∑ b ∈ V, ‖f b‖ ^ 2 ≤ ∑ b ∈ V, ‖beta b‖ ^ 2 :=
    sum_norm_sq_sub_t2BoxPredProj_le hh hcov hV_box beta hsupp
  have hD2 : 1 ≤ D2 := le_trans hD1 hD12
  have hlog_nn : 0 ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)) := by
    apply Real.log_nonneg
    rw [one_le_div (by exact_mod_cast hD1)]
    exact_mod_cast hD12
  have hLS_nn : 0 ≤ t2SharpLSFactorNoTau h Q0 D1 D2 := t2SharpLSFactorNoTau_nonneg h Q0 D1 D2 hQ0 hD2
  have hfac_nn : 0 ≤
      2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
      2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
      (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
      2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
           8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
           4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
      2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
        ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
          Real.log ((D2 : ℝ) / (D1 : ℝ)) +
         (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
      2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2 := by positivity
  have hL2c_nn : 0 ≤ ∑ a ∈ U, ‖c a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrew : (1 + tauMaxV ^ 2) * (8748 * (2 * Mbeta) ^ 2 * (G : ℝ) ^ 4 *
        min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
      (8 / (D1 : ℝ)) * (0 : ℝ) ^ 2 +
      2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2 =
      (1 + tauMaxV ^ 2) * (34992 * Mbeta ^ 2 * (G : ℝ) ^ 4 *
        min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) +
      2 * ((K : ℝ) ^ 6) * (4 * (Real.log (Q0 : ℝ) + 1) * ((Q0 : ℝ) ^ 6) / (D1 : ℝ)) * DeltaBox ^ 2 := by ring
  have hstep : _ ≤ _ := mul_le_mul_of_nonneg_left hL2_le hfac_nn
  exact hmaster.trans (mul_le_mul_of_nonneg_left (by linarith [hrew, hstep]) hL2c_nn)

end

end HeathBrown2001
