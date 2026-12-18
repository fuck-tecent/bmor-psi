import Conjectures.BenGreen.PyjamaDouble.Part011

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)














namespace OMA.Port25

open Complex ComplexConjugate




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def gaussFloor (z : ℂ) : GaussianInt := ⟨⌊z.re⌋, ⌊z.im⌋⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gaussFloor_re (z : ℂ) : ((gaussFloor z : ℂ)).re = (⌊z.re⌋ : ℝ) := by
  simp [gaussFloor, GaussianInt.toComplex_def]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gaussFloor_im (z : ℂ) : ((gaussFloor z : ℂ)).im = (⌊z.im⌋ : ℝ) := by
  simp [gaussFloor, GaussianInt.toComplex_def]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_sub_gaussFloor_lt (z : ℂ) : ‖z - gaussFloor z‖ < Real.sqrt 2 := by
  have h1 := Int.fract_nonneg z.re
  have h2 := Int.fract_lt_one z.re
  have h3 := Int.fract_nonneg z.im
  have h4 := Int.fract_lt_one z.im
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [sub_re, sub_im, gaussFloor_re, gaussFloor_im]
  have e1 : z.re - ⌊z.re⌋ = Int.fract z.re := rfl
  have e2 : z.im - ⌊z.im⌋ = Int.fract z.im := rfl
  rw [e1, e2]
  apply Real.sqrt_lt_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma floor_sub_cases (a b : ℝ) : ⌊a - b⌋ = ⌊a⌋ - ⌊b⌋ ∨ ⌊a - b⌋ = ⌊a⌋ - ⌊b⌋ - 1 := by
  have h : a - b = ((⌊a⌋ - ⌊b⌋ : ℤ) : ℝ) + (Int.fract a - Int.fract b) := by
    rw [Int.fract, Int.fract]; push_cast; ring
  have ha0 := Int.fract_nonneg a
  have ha1 := Int.fract_lt_one a
  have hb0 := Int.fract_nonneg b
  have hb1 := Int.fract_lt_one b
  rw [h, Int.floor_intCast_add]
  rcases le_or_gt 0 (Int.fract a - Int.fract b) with h0 | h0
  · left
    have : ⌊Int.fract a - Int.fract b⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, by linarith⟩
    rw [this, add_zero]
  · right
    have : ⌊Int.fract a - Int.fract b⌋ = -1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [this]; ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def corrections : Finset GaussianInt := {0, 1, ⟨0, 1⟩, ⟨1, 1⟩}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma card_corrections : corrections.card = 4 := by decide


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gaussFloor_sub (u v : ℂ) :
    ∃ d ∈ corrections, gaussFloor (u - v) = gaussFloor u - gaussFloor v - d := by
  have hre := floor_sub_cases u.re v.re
  have him := floor_sub_cases u.im v.im
  have hr : (u - v).re = u.re - v.re := sub_re u v
  have hi : (u - v).im = u.im - v.im := sub_im u v
  rcases hre with hre | hre <;> rcases him with him | him
  · refine ⟨0, by simp [corrections], ?_⟩
    ext <;> simp [gaussFloor, hr, hi, hre, him]
  · refine ⟨⟨0, 1⟩, by simp [corrections], ?_⟩
    ext <;> simp [gaussFloor, hr, hi, hre, him]
  · refine ⟨1, by simp [corrections], ?_⟩
    ext <;> simp [gaussFloor, hr, hi, hre, him]
  · refine ⟨⟨1, 1⟩, by simp [corrections], ?_⟩
    ext <;> simp [gaussFloor, hr, hi, hre, him]




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def cellGen (π ρ : GaussianInt) (n α β : ℕ) : ℂ :=
  ((star π : GaussianInt) : ℂ) ^ α * ((star ρ : GaussianInt) : ℂ) ^ β / (π : ℂ) ^ n

namespace DigitPrime

variable {π : GaussianInt} {p : ℕ} (hπ : DigitPrime π p)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def label (ρ : GaussianInt) (n α β : ℕ) (x : ℂ) : ZMod (p ^ n) :=
  hπ.ψ n (gaussFloor (x / cellGen π ρ n α β))

include hπ in


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_le_four_mul_card_sq (ρ : GaussianInt) (n α β : ℕ) (Z : Finset ℂ)
    (hall : ∀ l : ZMod (p ^ n), ∃ x ∈ Z, ∃ x' ∈ Z, hπ.label ρ n α β (x - x') = l) :
    p ^ n ≤ 4 * ((Z.image (hπ.label ρ n α β)).card) ^ 2 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hπ.prime.ne_zero⟩
  set Y := Z.image (hπ.label ρ n α β)
  set S := (Y ×ˢ Y) ×ˢ corrections
  let f : (ZMod (p ^ n) × ZMod (p ^ n)) × GaussianInt → ZMod (p ^ n) :=
    fun t => t.1.1 - t.1.2 - hπ.ψ n t.2
  have hsub : (Finset.univ : Finset (ZMod (p ^ n))) ⊆ S.image f := by
    intro l _
    obtain ⟨x, hx, x', hx', hl⟩ := hall l
    obtain ⟨d, hd, hfl⟩ := gaussFloor_sub (x / cellGen π ρ n α β) (x' / cellGen π ρ n α β)
    rw [Finset.mem_image]
    refine ⟨((hπ.label ρ n α β x, hπ.label ρ n α β x'), d), ?_, ?_⟩
    · simp only [S, Y, Finset.mem_product, Finset.mem_image]
      exact ⟨⟨⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩⟩, hd⟩
    · rw [← hl]
      simp only [f, label, sub_div, hfl, map_sub]
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_univ, ZMod.card] at h1
  calc p ^ n ≤ (S.image f).card := h1
    _ ≤ S.card := Finset.card_image_le
    _ = 4 * Y.card ^ 2 := by
      simp only [S, Finset.card_product, card_corrections]; ring

end DigitPrime



namespace DigitPrime

variable {π : GaussianInt} {p : ℕ} (hπ : DigitPrime π p)
include hπ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma toComplex_ne_zero : (π : ℂ) ≠ 0 := by
  rw [Ne, GaussianInt.toComplex_eq_zero]; exact hπ.prime_π.ne_zero

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma toComplex_star_ne_zero : ((star π : GaussianInt) : ℂ) ≠ 0 := by
  rw [GaussianInt.toComplex_star]; exact (map_ne_zero _).mpr hπ.toComplex_ne_zero

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_mul_conj_pow (n : ℕ) : (π : ℂ) ^ n * ((star π : GaussianInt) : ℂ) ^ n = (p : ℂ) ^ n := by
  have h := congrArg (fun z : GaussianInt => (z : ℂ)) (hπ.natCast_pow_eq n)
  simp only [map_natCast, map_mul, map_pow, star_pow, Nat.cast_pow] at h
  exact h.symm


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma re_div_pow (n : ℕ) (z : GaussianInt) : ∃ k : ℤ,
    ((z : ℂ) / (π : ℂ) ^ n).re =
      ((((((π ^ n).re : ℤ) : ZMod (p ^ n)) * hπ.ψ n z).val : ℕ) : ℝ) / (p : ℝ) ^ n + k := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hπ.prime.ne_zero⟩
  have hπ0 := hπ.toComplex_ne_zero
  have hpc : ((p : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hπ.prime.ne_zero)
  have hπb0 := hπ.toComplex_star_ne_zero
  have hdiv : (z : ℂ) / (π : ℂ) ^ n =
      ((z * star (π ^ n) : GaussianInt) : ℂ) / (((p : ℝ) ^ n : ℝ) : ℂ) := by
    rw [map_mul, star_pow, map_pow]
    push_cast
    rw [← hπ.pow_mul_conj_pow n]
    field_simp
  set A := (z * star (π ^ n)).re with hA
  set X := (((π ^ n).re : ℤ) : ZMod (p ^ n)) * hπ.ψ n z with hX
  have hsf : ((A : ℤ) : ZMod (p ^ n)) = X := hπ.stripe_formula n z
  have hv : (((X.val : ℕ) : ℤ) : ZMod (p ^ n)) = X := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hcong : ((p ^ n : ℕ) : ℤ) ∣ A - (X.val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; rw [hv, hsf]
  obtain ⟨k, hk⟩ := hcong
  refine ⟨k, ?_⟩
  rw [hdiv, Complex.div_ofReal_re, ← GaussianInt.intCast_re, ← hA]
  have hA' : (A : ℝ) = (X.val : ℝ) + ((p : ℝ) ^ n) * k := by
    have : A = (X.val : ℤ) + ((p ^ n : ℕ) : ℤ) * k := by linarith
    rw [this]; push_cast; ring
  rw [hA']
  have hpr : ((p : ℝ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hπ.prime.ne_zero)
  field_simp

omit hπ in

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma val_pow_mul_div {p n j : ℕ} (hp : 0 < p) (hj : j ≤ n) (Y : ZMod (p ^ n)) : ∃ k : ℤ,
    ((((p : ZMod (p ^ n)) ^ j * Y).val : ℕ) : ℝ) / (p : ℝ) ^ n =
      ((Y.val : ℕ) : ℝ) / (p : ℝ) ^ (n - j) + k := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have hcast : (p : ZMod (p ^ n)) ^ j * Y = ((p ^ j * Y.val : ℕ) : ZMod (p ^ n)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast]
  obtain ⟨q, hq⟩ : ∃ q, p ^ j * Y.val = p ^ j * Y.val % p ^ n + p ^ n * q :=
    ⟨_, (Nat.mod_add_div _ _).symm⟩
  refine ⟨-(q : ℤ), ?_⟩
  have hR : ((p ^ j * Y.val % p ^ n : ℕ) : ℝ) = (p : ℝ) ^ j * Y.val - (p : ℝ) ^ n * q := by
    have h1 := congrArg (fun x : ℕ => (x : ℝ)) hq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h1
    linarith
  rw [hR]
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ j * (p : ℝ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  have hpj : (p : ℝ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  have hpnj : (p : ℝ) ^ (n - j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  rw [hpn]
  field_simp
  push_cast
  ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def Xfac (ρ : GaussianInt) (n α β j : ℕ) : ZMod (p ^ n) :=
  (((π ^ n).re : ℤ) : ZMod (p ^ n)) * ((hπ.ψ n (star π))⁻¹) ^ j * hπ.ψ n (star π) ^ (α - j) *
    hπ.ψ n (star ρ) ^ β


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma re_label_formula {ρ : GaussianInt} (hρ' : ¬ π ∣ star ρ) (hρ0 : ((star ρ : GaussianInt) : ℂ) ≠ 0)
    {n α β j w : ℕ} (hn : 0 < n) (hj : j ≤ α) (hw : w ≤ β) (hjn : j ≤ n) (m : GaussianInt) :
    ∃ k : ℤ, (((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ j * ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ w *
        (cellGen π ρ n α β * m)).re =
      (((hπ.Xfac ρ n α β j * hπ.mult ρ n ^ w * hπ.ψ n m).val : ℕ) : ℝ) / (p : ℝ) ^ (n - j) +
        k := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hπ.prime.ne_zero⟩
  set z : GaussianInt := π ^ j * star π ^ (α - j) * ρ ^ w * star ρ ^ (β - w) * m with hz
  have hπ0 := hπ.toComplex_ne_zero
  have hπb0 := hπ.toComplex_star_ne_zero
  have hcx : ((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ j * ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ w *
      (cellGen π ρ n α β * m) = (z : ℂ) / (π : ℂ) ^ n := by
    simp only [hz, cellGen, map_mul, map_pow, div_pow]
    obtain ⟨a, rfl⟩ : ∃ a, α = a + j := ⟨α - j, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, β = b + w := ⟨β - w, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    field_simp
    ring
  obtain ⟨k₁, hk₁⟩ := hπ.re_div_pow n z
  have hunit : hπ.ψ n (star π) * (hπ.ψ n (star π))⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((hπ.isUnit_ψ_iff hn _).mpr hπ.not_dvd_star)
  have hψπ : hπ.ψ n π = (p : ZMod (p ^ n)) * (hπ.ψ n (star π))⁻¹ := by
    rw [← hπ.ψ_mul_star n, mul_assoc, hunit, mul_one]
  have hψρ : hπ.ψ n ρ = hπ.mult ρ n * hπ.ψ n (star ρ) := (hπ.mult_mul hn hρ').symm
  have hX : (((π ^ n).re : ℤ) : ZMod (p ^ n)) * hπ.ψ n z =
      (p : ZMod (p ^ n)) ^ j * (hπ.Xfac ρ n α β j * hπ.mult ρ n ^ w * hπ.ψ n m) := by
    simp only [hz, map_mul, map_pow, hψπ, hψρ, Xfac]
    obtain ⟨b, rfl⟩ : ∃ b, β = b + w := ⟨β - w, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  obtain ⟨k₂, hk₂⟩ := val_pow_mul_div hπ.prime.pos hjn
    (hπ.Xfac ρ n α β j * hπ.mult ρ n ^ w * hπ.ψ n m)
  refine ⟨k₁ + k₂, ?_⟩
  rw [hcx, hk₁, hX, hk₂]
  push_cast; ring

end DigitPrime

end OMA.Port25
