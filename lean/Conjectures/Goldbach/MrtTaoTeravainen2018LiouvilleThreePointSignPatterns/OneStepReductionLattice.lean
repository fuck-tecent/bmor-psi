import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.TypeITypeIIQuad
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.OneStepReductionKz

/-!
# Bohr Norm, Lattice Clearing of Denominators (Leng Lemma 7.5), and Convolution Linearization

Pure Mathlib module developing:
- The Bohr seminorm `bohrNorm S x` and signed-representative arithmetic on small Bohr sets,
- Multilinear `eR (quadBracket φ ...)` scaling and finite-sum identities,
- `bohr_lattice_basis_decomp` and `clearing_denominators_locQuad` (Leng Lemma 7.5) via
  `hermite_kz_reduction_basis` and `kz_basis_coord_bound`,
- `locQuad_corr_le_of_bilinear_small`: convolution-linearization reduction to global
  linear exponential sums on `[1, N]`.
-/

namespace MrtTt2018

open Finset

noncomputable section

/-! ## Bohr Norm and Signed-Representative API -/

/-- Bohr seminorm `max_{ξ ∈ S} torusDist ((ξ * x).val / P)` on `ZMod P` (zero if `S = ∅`). -/
def bohrNorm {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (x : ZMod P) : ℝ :=
  if h : S.Nonempty then S.sup' h (fun ξ => torusDist (((ξ * x).val : ℝ) / (P : ℝ))) else 0

lemma bohrNorm_nonneg {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (x : ZMod P) :
    0 ≤ bohrNorm S x := by
  unfold bohrNorm; split_ifs with h
  · obtain ⟨ξ, hξ⟩ := h
    exact (torusDist_nonneg _).trans (Finset.le_sup' (fun ξ => torusDist (((ξ * x).val : ℝ) / (P : ℝ))) hξ)
  · exact le_rfl

lemma bohrNorm_le_iff_mem_bohrSet {P : ℕ} [NeZero P] (S : Finset (ZMod P)) {r : ℝ} (hr : 0 ≤ r)
    (x : ZMod P) : bohrNorm S x ≤ r ↔ x ∈ BohrSet S r := by
  unfold bohrNorm; rw [mem_bohrSet]
  split_ifs with h
  · rw [Finset.sup'_le_iff]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, hr]

lemma mem_bohrSet_bohrNorm {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (x : ZMod P) :
    x ∈ BohrSet S (bohrNorm S x) :=
  (bohrNorm_le_iff_mem_bohrSet S (bohrNorm_nonneg S x) x).mp le_rfl

lemma torusDist_le_bohrNorm {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ξ : ZMod P} (hξ : ξ ∈ S)
    (x : ZMod P) : torusDist (((ξ * x).val : ℝ) / (P : ℝ)) ≤ bohrNorm S x :=
  mem_bohrSet.mp (mem_bohrSet_bohrNorm S x) ξ hξ

lemma bohrNorm_zero {P : ℕ} [NeZero P] (S : Finset (ZMod P)) : bohrNorm S 0 = 0 :=
  le_antisymm ((bohrNorm_le_iff_mem_bohrSet S le_rfl 0).mpr (zero_mem_bohrSet S le_rfl))
    (bohrNorm_nonneg S 0)

lemma bohrNorm_neg {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (x : ZMod P) :
    bohrNorm S (-x) = bohrNorm S x := by
  apply le_antisymm
  · exact (bohrNorm_le_iff_mem_bohrSet S (bohrNorm_nonneg S x) (-x)).mpr
      (neg_mem_bohrSet (mem_bohrSet_bohrNorm S x))
  · have h := (bohrNorm_le_iff_mem_bohrSet S (bohrNorm_nonneg S (-x)) (-(-x))).mpr
      (neg_mem_bohrSet (mem_bohrSet_bohrNorm S (-x)))
    simpa only [neg_neg] using h

lemma bohrNorm_add_le {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (x y : ZMod P) :
    bohrNorm S (x + y) ≤ bohrNorm S x + bohrNorm S y :=
  (bohrNorm_le_iff_mem_bohrSet S (by linarith [bohrNorm_nonneg S x, bohrNorm_nonneg S y]) _).mpr
    (add_mem_bohrSet (mem_bohrSet_bohrNorm S x) (mem_bohrSet_bohrNorm S y))

lemma bohrNorm_sub_le {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (x y : ZMod P) :
    bohrNorm S (x - y) ≤ bohrNorm S x + bohrNorm S y := by
  rw [sub_eq_add_neg, ← bohrNorm_neg S y]; exact bohrNorm_add_le S x (-y)

lemma bohrNorm_nat_mul_le {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (k : ℕ) (x : ZMod P) :
    bohrNorm S ((k : ZMod P) * x) ≤ (k : ℝ) * bohrNorm S x :=
  (bohrNorm_le_iff_mem_bohrSet S (mul_nonneg (Nat.cast_nonneg k) (bohrNorm_nonneg S x)) _).mpr
    (nat_mul_mem_bohrSet (bohrNorm_nonneg S x) (mem_bohrSet_bohrNorm S x) k)

lemma bohrNorm_int_mul_le {P : ℕ} [NeZero P] (S : Finset (ZMod P)) (k : ℤ) (x : ZMod P) :
    bohrNorm S ((k : ZMod P) * x) ≤ ((|k| : ℤ) : ℝ) * bohrNorm S x :=
  (bohrNorm_le_iff_mem_bohrSet S (mul_nonneg (by exact_mod_cast abs_nonneg k) (bohrNorm_nonneg S x)) _).mpr
    (int_mul_mem_bohrSet (bohrNorm_nonneg S x) (mem_bohrSet_bohrNorm S x) k)

lemma abs_signedVal_le_mul_bohrNorm {P : ℕ} [NeZero P] {S : Finset (ZMod P)}
    (h1S : (1 : ZMod P) ∈ S) (x : ZMod P) :
    |(signedVal P x : ℝ)| ≤ (P : ℝ) * bohrNorm S x := by
  simpa only [mul_comm] using abs_signedVal_le_of_mem_bohr h1S (mem_bohrSet_bohrNorm S x)

lemma bohrNorm_pos_of_ne_zero {P : ℕ} [NeZero P] {S : Finset (ZMod P)}
    (h1S : (1 : ZMod P) ∈ S) {x : ZMod P} (hx : x ≠ 0) :
    1 / (P : ℝ) ≤ bohrNorm S x := by
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hsne : signedVal P x ≠ 0 := by
    intro h0; apply hx; rw [← signedVal_cast_zmod P x, h0, Int.cast_zero]
  have hs1 : (1 : ℝ) ≤ |(signedVal P x : ℝ)| := by exact_mod_cast Int.one_le_abs hsne
  rw [div_le_iff₀ hP]; linarith [abs_signedVal_le_mul_bohrNorm h1S x]

lemma signedVal_sub_of_mem_bohr {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {r : ℝ}
    (h1S : (1 : ZMod P) ∈ S) (hr : r < 1 / 4) {x y : ZMod P}
    (hx : x ∈ BohrSet S r) (hy : y ∈ BohrSet S r) :
    signedVal P (x - y) = signedVal P x - signedVal P y := by
  have hP : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  have hcong : ((signedVal P (x - y) - (signedVal P x - signedVal P y) : ℤ) : ZMod P) = 0 := by
    push_cast; simp only [signedVal_cast_zmod]; ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcong
  have hxy : x - y ∈ BohrSet S (2 * r) := by
    have h := sub_mem_bohrSet hx hy; rwa [show r + r = 2 * r by ring] at h
  have b1 := abs_signedVal_le_of_mem_bohr h1S hxy
  have b2 := abs_signedVal_le_of_mem_bohr h1S hx
  have b3 := abs_signedVal_le_of_mem_bohr h1S hy
  have hlt : |(signedVal P (x - y) : ℝ) - ((signedVal P x : ℝ) - (signedVal P y : ℝ))| < (P : ℝ) := by
    have h1 := abs_sub (signedVal P (x - y) : ℝ) ((signedVal P x : ℝ) - (signedVal P y : ℝ))
    have h2 := abs_sub (signedVal P x : ℝ) (signedVal P y : ℝ)
    nlinarith
  have hk0 : k = 0 := by
    by_contra hne
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hc : (signedVal P (x - y) : ℝ) - ((signedVal P x : ℝ) - (signedVal P y : ℝ)) = (P : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    rw [hc, abs_mul, abs_of_pos hP] at hlt
    nlinarith
  rw [hk0, mul_zero] at hk; omega

/-! ## Torus Distance and Multilinear `quadBracket` Helpers -/

lemma torusDist_eq_of_eR_eq {s t : ℝ} (h : eR s = eR t) : torusDist s = torusDist t := by
  have h1 : eR (s - t) = 1 := by
    rw [sub_eq_add_neg, eR_add, eR_neg, h, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp h1
  rw [show s = t + (k : ℝ) by linarith, torusDist_add_int]

lemma torusDist_int_mul_le (k : ℤ) (t : ℝ) : torusDist ((k : ℝ) * t) ≤ ((|k| : ℤ) : ℝ) * torusDist t := by
  cases k with
  | ofNat n => simpa using torusDist_nat_mul_le n t
  | negSucc n =>
    rw [Int.cast_negSucc, neg_mul, torusDist_neg]
    have habs : ((|(Int.negSucc n : ℤ)| : ℤ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      have hz : |(Int.negSucc n : ℤ)| = ((n + 1 : ℕ) : ℤ) := by
        rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]; push_cast; rfl
      exact_mod_cast hz
    rw [habs]; exact_mod_cast torusDist_nat_mul_le (n + 1) t

lemma torusDist_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    torusDist (∑ i ∈ s, f i) ≤ ∑ i ∈ s, torusDist (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [torusDist_zero]
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (torusDist_add_le _ _).trans (add_le_add le_rfl ih)

lemma eR_quadBracket_nat_mul_left {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {a b : ZMod P} (hb : b ∈ BohrSet S (20 * ρ)) :
    ∀ k : ℕ, (∀ j : ℕ, j ≤ k → (j : ZMod P) * a ∈ BohrSet S (20 * ρ)) →
      eR (quadBracket φ ((k : ZMod P) * a) b) = eR ((k : ℝ) * quadBracket φ a b)
  | 0, _ => by simp [quadBracket_zero_left]
  | m + 1, hk => by
    have ha : a ∈ BohrSet S (20 * ρ) := by simpa using hk 1 (by omega)
    have hm : (m : ZMod P) * a ∈ BohrSet S (20 * ρ) := hk m (by omega)
    have hih := eR_quadBracket_nat_mul_left hρ hφ hb m (fun j hj => hk j (by omega))
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul, eR_quadBracket_add_left hρ hφ hm ha hb, hih, ← eR_add]

lemma eR_quadBracket_nat_mul_right {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {a b : ZMod P} (ha : a ∈ BohrSet S (20 * ρ))
    (k : ℕ) (hk : ∀ j : ℕ, j ≤ k → (j : ZMod P) * b ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ a ((k : ZMod P) * b)) = eR ((k : ℝ) * quadBracket φ a b) := by
  rw [quadBracket_comm, quadBracket_comm φ a b]
  exact eR_quadBracket_nat_mul_left hρ hφ ha k hk

lemma eR_quadBracket_int_mul_left {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {a b : ZMod P} (hb : b ∈ BohrSet S (20 * ρ)) (k : ℤ)
    (hk : ∀ j : ℕ, j ≤ k.natAbs → (j : ZMod P) * a ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ ((k : ZMod P) * a) b) = eR ((k : ℝ) * quadBracket φ a b) := by
  cases k with
  | ofNat n =>
    simpa using eR_quadBracket_nat_mul_left hρ hφ hb n (by simpa using hk)
  | negSucc n =>
    have hpos := eR_quadBracket_nat_mul_left hρ hφ hb (n + 1) (by simpa using hk)
    have hmem : ((n + 1 : ℕ) : ZMod P) * a ∈ BohrSet S (20 * ρ) := hk (n + 1) (by simp)
    have hcast : ((Int.negSucc n : ZMod P) * a) = -(((n + 1 : ℕ) : ZMod P) * a) := by
      rw [Int.cast_negSucc]; push_cast; ring
    rw [hcast, eR_quadBracket_neg_left hρ hφ hmem hb, eR_neg, hpos, ← eR_neg, Int.cast_negSucc]
    congr 1; push_cast; ring

lemma eR_quadBracket_int_mul_right {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {a b : ZMod P} (ha : a ∈ BohrSet S (20 * ρ)) (k : ℤ)
    (hk : ∀ j : ℕ, j ≤ k.natAbs → (j : ZMod P) * b ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ a ((k : ZMod P) * b)) = eR ((k : ℝ) * quadBracket φ a b) := by
  rw [quadBracket_comm, quadBracket_comm φ a b]
  exact eR_quadBracket_int_mul_left hρ hφ ha k hk

lemma eR_quadBracket_sum_left {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {ι : Type*} (t : Finset ι) (u : ι → ZMod P) {b : ZMod P} (hb : b ∈ BohrSet S (20 * ρ))
    (hstay : ∀ s ⊆ t, (∑ i ∈ s, u i) ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ (∑ i ∈ t, u i) b) = eR (∑ i ∈ t, quadBracket φ (u i) b) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [quadBracket_zero_left]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, eR_add]
    have ha : u a ∈ BohrSet S (20 * ρ) := by
      simpa using hstay {a} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a s))
    have hs : (∑ i ∈ s, u i) ∈ BohrSet S (20 * ρ) :=
      hstay s (Finset.subset_insert a s)
    rw [eR_quadBracket_add_left hρ hφ ha hs hb,
      ih (fun s' hs' => hstay s' (hs'.trans (Finset.subset_insert a s)))]

lemma eR_quadBracket_sum_right {P : ℕ} [NeZero P] {S : Finset (ZMod P)} {ρ : ℝ}
    (hρ : 0 < ρ) {φ : ZMod P → ℝ} (hφ : IsLocQuad S ρ φ)
    {ι : Type*} (t : Finset ι) (u : ι → ZMod P) {a : ZMod P} (ha : a ∈ BohrSet S (20 * ρ))
    (hstay : ∀ s ⊆ t, (∑ i ∈ s, u i) ∈ BohrSet S (20 * ρ)) :
    eR (quadBracket φ a (∑ i ∈ t, u i)) = eR (∑ i ∈ t, quadBracket φ a (u i)) := by
  rw [quadBracket_comm, eR_quadBracket_sum_left hρ hφ t u ha hstay]
  congr 1; exact Finset.sum_congr rfl fun _ _ => quadBracket_comm φ _ _

/-! ## Bohr Lattice Basis Decomposition and Clearing Denominators (Leng Lemma 7.5) -/

/-- Explicit dimension-only lattice constant `√d * d! * 2^(d*(d-1)/2)`. -/
def latConst (d : ℕ) : ℝ :=
  Real.sqrt (d : ℝ) * (d.factorial : ℝ) * (2 : ℝ) ^ (d * (d - 1) / 2)

lemma latConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < latConst d := by
  unfold latConst; positivity

lemma latConst_ge_one {d : ℕ} (hd : 1 ≤ d) : 1 ≤ latConst d := by
  unfold latConst
  have h1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]; exact_mod_cast hd
  have h2 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (d * (d - 1) / 2) := one_le_pow₀ (by norm_num)
  have h12 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) * (d.factorial : ℝ) := by nlinarith
  nlinarith

private lemma zmod_int_mul_val_div_sub (P : ℕ) [NeZero P] (ξ : ZMod P) (s : ℤ) :
    ∃ k : ℤ, (((ξ * (s : ZMod P)).val : ℝ) / (P : ℝ)) =
      (s : ℝ) * ((ξ.val : ℝ) / (P : ℝ)) + (k : ℝ) := by
  have heq : eP P (ξ * (s : ZMod P)) = eR ((s : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) := by
    have hnat : ∀ n : ℕ, eP P (ξ * (n : ZMod P)) = eR ((n : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) := by
      intro n
      rw [mul_comm, eP_nat_mul]; unfold eP eR
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    cases s with
    | ofNat n => simpa using hnat n
    | negSucc n =>
      rw [Int.cast_negSucc, mul_neg, eP_neg, hnat (n + 1), ← eR_neg, Int.cast_negSucc]
      congr 1; push_cast; ring
  have h1 : eR ((((ξ * (s : ZMod P)).val : ℝ) / (P : ℝ)) - (s : ℝ) * ((ξ.val : ℝ) / (P : ℝ))) = 1 := by
    rw [sub_eq_add_neg, eR_add, eR_neg]
    change eP P (ξ * (s : ZMod P)) * (eR ((s : ℝ) * ((ξ.val : ℝ) / (P : ℝ))))⁻¹ = 1
    rw [heq, mul_inv_cancel₀ (by unfold eR; exact Complex.exp_ne_zero _)]
  obtain ⟨k, hk⟩ := (eR_eq_one_iff _).mp h1
  exact ⟨k, by linarith⟩

set_option maxHeartbeats 600000 in
/-- Geometry-of-numbers basis decomposition for any Bohr set `S'` containing `1`:
produces generators `g : Fin d' → ZMod P` and positive scales `nv : Fin d' → ℝ` with
`bohrNorm S' (g i) ≤ nv i` such that every `u` with `bohrNorm S' u < 1/2` decomposes as
`u = ∑ i, (c i : ZMod P) * g i` with `|c i| * nv i ≤ latConst d' * bohrNorm S' u`. -/
theorem bohr_lattice_basis_decomp {P : ℕ} [NeZero P] (hP : 2 ≤ P)
    (S' : Finset (ZMod P)) (h1S : (1 : ZMod P) ∈ S') :
    ∃ (g : Fin S'.card → ZMod P) (nv : Fin S'.card → ℝ),
      (∀ i, 0 < nv i) ∧
      (∀ i, bohrNorm S' (g i) ≤ nv i) ∧
      (∀ u : ZMod P, bohrNorm S' u < 1 / 2 →
        ∃ c : Fin S'.card → ℤ,
          u = ∑ i : Fin S'.card, (c i : ZMod P) * g i ∧
          ∀ i : Fin S'.card, |(c i : ℝ)| * nv i ≤ latConst S'.card * bohrNorm S' u) := by
  classical
  set d' : ℕ := S'.card
  have hd'_pos : 0 < d' := Finset.card_pos.mpr ⟨1, h1S⟩
  have hPR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (NeZero.pos P)
  let eS : Fin d' ≃ S' := S'.equivFin.symm
  let i₀ : Fin d' := eS.symm ⟨1, h1S⟩
  have hi₀ : (eS i₀ : ZMod P) = 1 := by simp [i₀]
  let e_std : OrthonormalBasis (Fin d') ℝ (EuclideanSpace ℝ (Fin d')) :=
    EuclideanSpace.basisFun (Fin d') ℝ
  let v0 : EuclideanSpace ℝ (Fin d') :=
    WithLp.toLp 2 (fun k => (((eS k : ZMod P).val : ℝ) / (P : ℝ)))
  have hv1_val : (1 : ZMod P).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  have hv0_i₀ : v0.ofLp i₀ = 1 / (P : ℝ) := by
    simp only [v0, hi₀, hv1_val, Nat.cast_one]
  let a_lat : Fin d' → EuclideanSpace ℝ (Fin d') := Function.update (fun j => e_std j) i₀ v0
  have hdet_a : e_std.toBasis.det a_lat = 1 / (P : ℝ) := by
    have hv0_sum : v0 = ∑ k : Fin d', (v0.ofLp k) • e_std k := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ k : Fin d', (v0.ofLp k • e_std k).ofLp j = if k = j then v0.ofLp j else 0 := by
        intro k; simp only [e_std, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj]
      simp_rw [hterm]; simp
    dsimp only [a_lat]
    conv_lhs => rw [hv0_sum]
    rw [AlternatingMap.map_update_sum, Finset.sum_eq_single i₀]
    · rw [AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul,
        show (fun j => e_std j) = ⇑e_std.toBasis from rfl, e_std.toBasis.det_self, mul_one, hv0_i₀]
    · intro k _ hki
      rw [AlternatingMap.map_update_smul]
      have hz : e_std.toBasis.det (Function.update (fun j => e_std j) i₀ (e_std k)) = 0 :=
        e_std.toBasis.det.map_eq_zero_of_eq _ (i := i₀) (j := k)
          (by rw [Function.update_self, Function.update_of_ne hki]) hki.symm
      rw [hz, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  have ha_ind : LinearIndependent ℝ a_lat := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hmv : (e_std.toBasis.toMatrix a_lat).mulVec c = 0 := by
      ext i
      have h1 : e_std.toBasis.equivFun (∑ j : Fin d', c j • a_lat j) i = 0 := by
        rw [hc, map_zero, Pi.zero_apply]
      rw [map_sum, Finset.sum_apply] at h1
      simpa [Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, mul_comm] using h1
    have hdet_ne : (e_std.toBasis.toMatrix a_lat).det ≠ 0 := by
      rw [← Module.Basis.det_apply, hdet_a]; positivity
    have hinv := congrArg ((e_std.toBasis.toMatrix a_lat)⁻¹.mulVec) hmv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
    intro j; exact congrFun hinv j
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d')) = d' := by simp
  obtain ⟨v, hv_ind, hv_span, hv_prod⟩ := hermite_kz_reduction_basis d' hfinrank e_std a_lat ha_ind
  have hdet_v : |e_std.toBasis.det v| = |e_std.toBasis.det a_lat| :=
    abs_det_eq_of_span_int_eq e_std.toBasis a_lat v ha_ind hv_ind hv_span
  have hv_prod' : (∏ i : Fin d', ‖v i‖) ≤ (2 : ℝ) ^ (d' * (d' - 1) / 2) * |e_std.toBasis.det v| := by
    rwa [hdet_v]
  have hmem_span_iff : ∀ u : EuclideanSpace ℝ (Fin d'),
      u ∈ Submodule.span ℤ (Set.range a_lat) ↔ ∃ z : Fin d' → ℤ, ∑ j : Fin d', z j • a_lat j = u := by
    intro u; constructor
    · intro hu; rcases (Finsupp.mem_span_range_iff_exists_finsupp (R := ℤ)).mp hu with ⟨c, rfl⟩
      exact ⟨fun j => c j, (Finsupp.sum_fintype c (fun i x => x • a_lat i) (fun _ => zero_smul _ _)).symm⟩
    · rintro ⟨z, rfl⟩
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (z j) (Submodule.subset_span (Set.mem_range_self j))
  have ha_eval : ∀ (z : Fin d' → ℤ) (k : Fin d'),
      (∑ j : Fin d', z j • a_lat j).ofLp k =
        (z i₀ : ℝ) * (((eS k : ZMod P).val : ℝ) / (P : ℝ)) + (if k = i₀ then 0 else (z k : ℝ)) := by
    intro z k
    rw [WithLp.ofLp_sum, Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : (z i₀ • a_lat i₀).ofLp k = (z i₀ : ℝ) * (((eS k : ZMod P).val : ℝ) / (P : ℝ)) := by
      simp [a_lat, v0, zsmul_eq_mul]
    rw [h0]; congr 1
    have hrest : ∀ j ∈ Finset.univ.erase i₀, (z j • a_lat j).ofLp k = if j = k then (z k : ℝ) else 0 := by
      intro j hj
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp only [a_lat, Function.update_of_ne hji, WithLp.ofLp_smul, Pi.smul_apply, zsmul_eq_mul,
        e_std, EuclideanSpace.basisFun_apply, PiLp.ofLp_single]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [Finset.sum_congr rfl hrest]
    by_cases hki : k = i₀
    · subst hki; simp
    · simp only [hki, ↓reduceIte]
      rw [Finset.sum_eq_single k (fun j _ hjk => ite_eq_right hjk)
        (fun h => absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) h), ite_eq_left rfl]
  let gZ : Fin d' → ℤ := fun i => round ((P : ℝ) * (v i).ofLp i₀)
  let g : Fin d' → ZMod P := fun i => (gZ i : ZMod P)
  have hv_i₀ : ∀ i : Fin d', (P : ℝ) * (v i).ofLp i₀ = (gZ i : ℝ) := by
    intro i
    have hvi : v i ∈ Submodule.span ℤ (Set.range a_lat) := by
      rw [← hv_span]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨z, hz⟩ := (hmem_span_iff (v i)).mp hvi
    have hcoord := ha_eval z i₀
    rw [hz, ite_eq_left rfl, add_zero, hi₀, hv1_val, Nat.cast_one] at hcoord
    have hmul : (P : ℝ) * (v i).ofLp i₀ = (z i₀ : ℝ) := by rw [hcoord]; field_simp [hPR.ne']
    have hr : gZ i = z i₀ := by dsimp only [gZ]; rw [hmul, round_intCast]
    rw [hmul, hr]
  have hbohr_g : ∀ i : Fin d', bohrNorm S' (g i) ≤ ‖v i‖ := by
    intro i
    rw [bohrNorm_le_iff_mem_bohrSet S' (norm_nonneg _), mem_bohrSet]
    intro ξ hξ
    set k : Fin d' := eS.symm ⟨ξ, hξ⟩
    have hk : (eS k : ZMod P) = ξ := by simp [k]
    have hvi : v i ∈ Submodule.span ℤ (Set.range a_lat) := by
      rw [← hv_span]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨z, hz⟩ := (hmem_span_iff (v i)).mp hvi
    have hzi₀ : z i₀ = gZ i := by
      have hcoord := ha_eval z i₀
      rw [hz, ite_eq_left rfl, add_zero, hi₀, hv1_val, Nat.cast_one] at hcoord
      have hmul : (P : ℝ) * (v i).ofLp i₀ = (z i₀ : ℝ) := by rw [hcoord]; field_simp [hPR.ne']
      exact_mod_cast (hmul.symm.trans (hv_i₀ i))
    have hcoord := ha_eval z k
    rw [hz, hzi₀, hk] at hcoord
    obtain ⟨m, hm⟩ := zmod_int_mul_val_div_sub P ξ (gZ i)
    let m' : ℤ := if k = i₀ then 0 else z k
    have hdiff : ((ξ * g i).val : ℝ) / (P : ℝ) = (v i).ofLp k + ((m - m' : ℤ) : ℝ) := by
      dsimp only [g, m']; rw [hm, hcoord]; split_ifs <;> push_cast <;> ring
    rw [hdiff, torusDist_add_int]
    calc torusDist ((v i).ofLp k) ≤ |(v i).ofLp k| := by simpa using torusDist_le_abs_sub_int _ 0
      _ = ‖(v i).ofLp k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖v i‖ := PiLp.norm_apply_le (v i) k
  refine ⟨g, fun i => ‖v i‖, fun i => norm_pos_iff.mpr (hv_ind.ne_zero i), hbohr_g, ?_⟩
  intro u hu_lt
  let w_u : EuclideanSpace ℝ (Fin d') := WithLp.toLp 2 fun k =>
    (((eS k * u).val : ℝ) / (P : ℝ)) - (round (((eS k * u).val : ℝ) / (P : ℝ)) : ℝ)
  have hw_i₀ : w_u.ofLp i₀ = (signedVal P u : ℝ) / (P : ℝ) := by
    simp only [w_u, hi₀, one_mul]
    have hlt_u : u.val < P := ZMod.val_lt u
    have htd_lt : torusDist ((u.val : ℝ) / (P : ℝ)) < 1 / 2 :=
      lt_of_le_of_lt (by simpa [one_mul] using torusDist_le_bohrNorm h1S u) hu_lt
    unfold signedVal
    by_cases h2 : 2 * u.val ≤ P
    · rw [ite_eq_left h2, Int.cast_natCast]
      have hne : 2 * u.val ≠ P := by
        intro heq
        have hhalf : (u.val : ℝ) / (P : ℝ) = 1 / 2 := by
          have : (2 : ℝ) * (u.val : ℝ) = (P : ℝ) := by exact_mod_cast heq
          field_simp [hPR.ne']; linarith
        rw [hhalf, torusDist_of_nonneg_of_le_half (by norm_num) le_rfl] at htd_lt
        linarith
      have hlt_half : (u.val : ℝ) / (P : ℝ) < 1 / 2 := by
        rw [div_lt_iff₀ hPR]
        have h2lt : (2 : ℝ) * (u.val : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 2 * u.val < P)
        linarith
      have hr0 : round ((u.val : ℝ) / (P : ℝ)) = 0 := by
        have hnn : (0 : ℝ) ≤ (u.val : ℝ) / (P : ℝ) := by positivity
        rw [round_eq]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hr0]; simp
    · rw [ite_eq_right h2, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      have hgt_half : (1 / 2 : ℝ) < (u.val : ℝ) / (P : ℝ) := by
        rw [lt_div_iff₀ hPR]
        have h2gt : (P : ℝ) < (2 : ℝ) * (u.val : ℝ) := by exact_mod_cast (by omega : P < 2 * u.val)
        linarith
      have hlt_one : (u.val : ℝ) / (P : ℝ) < 1 := (div_lt_one hPR).mpr (by exact_mod_cast hlt_u)
      have hr1 : round ((u.val : ℝ) / (P : ℝ)) = 1 := by
        rw [round_eq]; exact Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hr1, Int.cast_one]; field_simp [hPR.ne']
  have hw_mem : w_u ∈ Submodule.span ℤ (Set.range a_lat) := by
    have hcoeff : ∀ k : Fin d', ∃ m : ℤ,
        w_u.ofLp k = (signedVal P u : ℝ) * (((eS k : ZMod P).val : ℝ) / (P : ℝ)) + (m : ℝ) := by
      intro k
      obtain ⟨m0, hm0⟩ := zmod_int_mul_val_div_sub P (eS k : ZMod P) (signedVal P u)
      rw [signedVal_cast_zmod] at hm0
      refine ⟨m0 - round (((eS k * u).val : ℝ) / (P : ℝ)), ?_⟩
      simp only [w_u, hm0, Int.cast_sub]; ring
    choose m hm using hcoeff
    let z : Fin d' → ℤ := Function.update m i₀ (signedVal P u)
    refine (hmem_span_iff w_u).mpr ⟨z, ?_⟩
    ext k; rw [ha_eval z k]
    by_cases hki : k = i₀
    · subst hki
      simp only [z, Function.update_self, ↓reduceIte, add_zero, hw_i₀, hi₀, hv1_val, Nat.cast_one]
      ring
    · simp only [z, Function.update_self, Function.update_of_ne hki, hki, ↓reduceIte]
      exact (hm k).symm
  have hw_span_v : w_u ∈ Submodule.span ℤ (Set.range v) := by rwa [hv_span]
  obtain ⟨c, hc⟩ := (by
    rcases (Finsupp.mem_span_range_iff_exists_finsupp (R := ℤ)).mp hw_span_v with ⟨f, hf⟩
    exact ⟨fun j => f j, (Finsupp.sum_fintype f (fun i x => x • v i) (fun _ => zero_smul _ _)).symm.trans hf⟩ :
    ∃ c : Fin d' → ℤ, ∑ j : Fin d', c j • v j = w_u)
  have hu_eq : u = ∑ j : Fin d', (c j : ZMod P) * g j := by
    have hreal : (signedVal P u : ℝ) = ∑ j : Fin d', (c j : ℝ) * (gZ j : ℝ) := by
      have h1 : (P : ℝ) * w_u.ofLp i₀ = (signedVal P u : ℝ) := by rw [hw_i₀]; field_simp [hPR.ne']
      rw [← h1, ← hc, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, zsmul_eq_mul]
      rw [← mul_assoc, mul_comm (P : ℝ) (c j : ℝ), mul_assoc, hv_i₀ j]
    have hint : signedVal P u = ∑ j : Fin d', c j * gZ j := by exact_mod_cast hreal
    rw [← signedVal_cast_zmod P u, hint]; push_cast; rfl
  have hw_norm : ‖w_u‖ ≤ Real.sqrt (d' : ℝ) * bohrNorm S' u := by
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ k : Fin d', ‖w_u.ofLp k‖ ^ 2 ≤ (d' : ℝ) * (bohrNorm S' u) ^ 2 := by
      calc ∑ k : Fin d', ‖w_u.ofLp k‖ ^ 2
          ≤ ∑ _k : Fin d', (bohrNorm S' u) ^ 2 := Finset.sum_le_sum fun k _ => by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (torusDist_le_bohrNorm (eS k).2 u) 2
        _ = (d' : ℝ) * (bohrNorm S' u) ^ 2 := by simp
    calc Real.sqrt (∑ k : Fin d', ‖w_u.ofLp k‖ ^ 2)
        ≤ Real.sqrt ((d' : ℝ) * (bohrNorm S' u) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (d' : ℝ) * bohrNorm S' u := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d'), Real.sqrt_sq (bohrNorm_nonneg S' u)]
  refine ⟨c, hu_eq, fun i => ?_⟩
  have hcb := kz_basis_coord_bound hfinrank e_std v hv_ind hv_prod' c i
  rw [hc] at hcb
  calc |(c i : ℝ)| * ‖v i‖
      ≤ (d'.factorial : ℝ) * (2 : ℝ) ^ (d' * (d' - 1) / 2) * ‖w_u‖ := hcb
    _ ≤ (d'.factorial : ℝ) * (2 : ℝ) ^ (d' * (d' - 1) / 2) * (Real.sqrt (d' : ℝ) * bohrNorm S' u) :=
        mul_le_mul_of_nonneg_left hw_norm (by positivity)
    _ = latConst d' * bohrNorm S' u := by unfold latConst; ring


end

end MrtTt2018
