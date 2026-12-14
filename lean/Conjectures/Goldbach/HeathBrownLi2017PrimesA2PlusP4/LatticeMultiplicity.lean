import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.GaussianFactorization
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIEstimate

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators

/-- Imaginary part of w1 * star w2, i.e., Im(w1) * Re(w2) - Re(w1) * Im(w2). -/
def detIm (w₁ w₂ : GaussianInt) : ℤ :=
  w₁.im * w₂.re - w₁.re * w₂.im

/-- Decidable instance for IsPrimary. -/
instance instDecidablePredIsPrimary : DecidablePred IsPrimary := fun w => by
  unfold IsPrimary
  infer_instance

/-- Decidable instance for IsPrimitive. -/
instance instDecidablePredIsPrimitive : DecidablePred IsPrimitive := fun w => by
  unfold IsPrimitive
  infer_instance

/-- Primary primitive Gaussian integers with norm in [M, 2*M]. -/
def primaryPrimitiveSet (M : ℕ) : Finset GaussianInt :=
  let R : ℤ := (Nat.sqrt (2 * M) : ℤ)
  (((Finset.Icc (-R) R) ×ˢ (Finset.Icc (-R) R)).image
    (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).filter
    (fun w => (M : ℤ) ≤ w.norm ∧ w.norm ≤ (2 * M : ℤ) ∧ IsPrimary w ∧ IsPrimitive w)

lemma mem_primaryPrimitiveSet_iff {M : ℕ} {w : GaussianInt} :
    w ∈ primaryPrimitiveSet M ↔
      (M : ℤ) ≤ w.norm ∧ w.norm ≤ (2 * M : ℤ) ∧ IsPrimary w ∧ IsPrimitive w := by
  unfold primaryPrimitiveSet
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  constructor
  · intro h; exact h.2
  · intro h
    refine ⟨?_, h⟩
    refine ⟨(w.re, w.im), ?_, by ext <;> rfl⟩
    have hnorm : w.re ^ 2 + w.im ^ 2 ≤ (2 * M : ℤ) := by
      have := h.2.1; rw [gnorm_eq] at this; exact this
    have hre_sq : w.re.natAbs ^ 2 ≤ 2 * M := by
      have h1 : (w.re.natAbs : ℤ) ^ 2 = w.re ^ 2 := Int.natAbs_sq w.re
      have h2 : w.re ^ 2 ≤ (2 * M : ℤ) := by nlinarith [sq_nonneg w.im]
      exact_mod_cast (h1.symm ▸ h2)
    have him_sq : w.im.natAbs ^ 2 ≤ 2 * M := by
      have h1 : (w.im.natAbs : ℤ) ^ 2 = w.im ^ 2 := Int.natAbs_sq w.im
      have h2 : w.im ^ 2 ≤ (2 * M : ℤ) := by nlinarith [sq_nonneg w.re]
      exact_mod_cast (h1.symm ▸ h2)
    have hre_le : w.re.natAbs ≤ Nat.sqrt (2 * M) := by
      rw [Nat.le_sqrt]; nlinarith
    have him_le : w.im.natAbs ≤ Nat.sqrt (2 * M) := by
      rw [Nat.le_sqrt]; nlinarith
    constructor
    · constructor <;> omega
    · constructor <;> omega

/-- Cardinality of primaryPrimitiveSet M is at most 18 * M for M >= 1. -/
lemma card_primaryPrimitiveSet_le {M : ℕ} (hM : 1 ≤ M) :
    (primaryPrimitiveSet M).card ≤ 18 * M := by
  unfold primaryPrimitiveSet
  set R : ℕ := Nat.sqrt (2 * M)
  have h1 : ((((Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))).image
      (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).filter
      (fun w => (M : ℤ) ≤ w.norm ∧ w.norm ≤ (2 * M : ℤ) ∧ IsPrimary w ∧ IsPrimitive w)).card ≤
      (2 * R + 1) ^ 2 := by
    calc _ ≤ (((Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))).image
            (fun p : ℤ × ℤ => (⟨p.1, p.2⟩ : GaussianInt))).card := Finset.card_filter_le _ _
      _ ≤ ((Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))).card :=
          Finset.card_image_le
      _ = (Finset.Icc (-(R : ℤ)) (R : ℤ)).card * (Finset.Icc (-(R : ℤ)) (R : ℤ)).card :=
          Finset.card_product _ _
      _ = (2 * R + 1) ^ 2 := by
          have hc : (Finset.Icc (-(R : ℤ)) (R : ℤ)).card = 2 * R + 1 := by
            rw [Int.card_Icc]; omega
          rw [hc, sq]
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]; rw [Nat.le_sqrt]; omega
  have hR_sq : R * R ≤ 2 * M := Nat.sqrt_le (2 * M)
  have h2 : (2 * R + 1) ^ 2 ≤ 9 * (R * R) := by nlinarith
  nlinarith

/-- Congruence relation for a pair (w1, w2) with |detIm w1 w2| = q and w2 = lam * w1 mod q. -/
def gaussPairCong (q lam : ℕ) (w₁ w₂ : GaussianInt) : Prop :=
  (detIm w₁ w₂).natAbs = q ∧
    (q : ℤ) ∣ (w₂.re - (lam : ℤ) * w₁.re) ∧
    (q : ℤ) ∣ (w₂.im - (lam : ℤ) * w₁.im)

instance instDecidableGaussPairCong (q lam : ℕ) (w₁ w₂ : GaussianInt) :
    Decidable (gaussPairCong q lam w₁ w₂) := by
  unfold gaussPairCong
  infer_instance

/-- Multiplicity of (q, lam) among pairs in primaryPrimitiveSet M. -/
def gaussPairMult (M q lam : ℕ) : ℕ :=
  ((primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter
    (fun p => gaussPairCong q lam p.1 p.2)).card

/-- For any primitive w1 and w2 with |detIm w1 w2| = q >= 1, there is a unique lam < q
    such that gaussPairCong q lam w1 w2 holds. -/
lemma exists_unique_lam_of_detIm {w₁ w₂ : GaussianInt} {q : ℕ}
    (hprim : IsPrimitive w₁) (hq : 1 ≤ q) (hdet : (detIm w₁ w₂).natAbs = q) :
    ∃! lam : ℕ, lam < q ∧ gaussPairCong q lam w₁ w₂ := by
  have hgcd : Int.gcd w₁.re w₁.im = 1 := hprim
  have hbez : (1 : ℤ) = w₁.re * Int.gcdA w₁.re w₁.im + w₁.im * Int.gcdB w₁.re w₁.im := by
    have := Int.gcd_eq_gcd_ab w₁.re w₁.im
    rw [hgcd] at this
    exact_mod_cast this
  set a : ℤ := Int.gcdA w₁.re w₁.im
  set b : ℤ := Int.gcdB w₁.re w₁.im
  set lam0 : ℤ := a * w₂.re + b * w₂.im
  have hq_pos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast (by omega : 0 < q)
  set lam_z : ℤ := lam0 % (q : ℤ)
  have hlam_nn : 0 ≤ lam_z := Int.emod_nonneg lam0 (ne_of_gt hq_pos)
  have hlam_lt : lam_z < (q : ℤ) := Int.emod_lt_of_pos lam0 hq_pos
  set lam : ℕ := lam_z.toNat
  have hlam_cast : (lam : ℤ) = lam_z := Int.toNat_of_nonneg hlam_nn
  have hq_dvd_det : (q : ℤ) ∣ detIm w₁ w₂ := by
    rcases Int.natAbs_eq (detIm w₁ w₂) with h | h
    · rw [h, hdet]
    · rw [h, hdet]; exact dvd_neg.mpr (dvd_refl _)
  have hq_dvd_diff : (q : ℤ) ∣ (lam0 - (lam : ℤ)) := by
    rw [hlam_cast]
    refine ⟨lam0 / (q : ℤ), ?_⟩
    have := Int.mul_ediv_add_emod lam0 (q : ℤ)
    linarith
  have hdvd_re : (q : ℤ) ∣ (w₂.re - (lam : ℤ) * w₁.re) := by
    have hid : w₂.re - (lam : ℤ) * w₁.re =
        b * detIm w₁ w₂ + (lam0 - (lam : ℤ)) * w₁.re := by
      have h1 : w₂.re * (w₁.re * a + w₁.im * b) = w₂.re := by rw [← hbez]; ring
      dsimp only [detIm, lam0]
      linarith
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hq_dvd_det b) (dvd_mul_of_dvd_left hq_dvd_diff w₁.re)
  have hdvd_im : (q : ℤ) ∣ (w₂.im - (lam : ℤ) * w₁.im) := by
    have hid : w₂.im - (lam : ℤ) * w₁.im =
        (-a) * detIm w₁ w₂ + (lam0 - (lam : ℤ)) * w₁.im := by
      have h1 : w₂.im * (w₁.re * a + w₁.im * b) = w₂.im := by rw [← hbez]; ring
      dsimp only [detIm, lam0]
      linarith
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hq_dvd_det (-a)) (dvd_mul_of_dvd_left hq_dvd_diff w₁.im)
  refine ⟨lam, ⟨by omega, ⟨hdet, hdvd_re, hdvd_im⟩⟩, ?_⟩
  rintro lam' ⟨hlam'_lt, ⟨_, hre', him'⟩⟩
  have hd1 : (q : ℤ) ∣ (((lam : ℤ) - (lam' : ℤ)) * w₁.re) := by
    have hsub := dvd_sub hre' hdvd_re
    convert hsub using 1; ring
  have hd2 : (q : ℤ) ∣ (((lam : ℤ) - (lam' : ℤ)) * w₁.im) := by
    have hsub := dvd_sub him' hdvd_im
    convert hsub using 1; ring
  have hd3 : (q : ℤ) ∣ ((lam : ℤ) - (lam' : ℤ)) := by
    have hcomb := dvd_add (dvd_mul_of_dvd_left hd1 a) (dvd_mul_of_dvd_left hd2 b)
    have hid : ((lam : ℤ) - (lam' : ℤ)) * w₁.re * a + ((lam : ℤ) - (lam' : ℤ)) * w₁.im * b =
        ((lam : ℤ) - (lam' : ℤ)) * (w₁.re * a + w₁.im * b) := by ring
    rw [hid, ← hbez, mul_one] at hcomb
    exact hcomb
  rcases hd3 with ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (q : ℤ) ≤ |(q : ℤ) * k| := by
      rw [abs_mul, abs_of_pos hq_pos]
      have : (1 : ℤ) ≤ |k| := Int.one_le_abs hne
      nlinarith
    have h2 : |(lam : ℤ) - (lam' : ℤ)| < (q : ℤ) := by
      rw [abs_lt]; constructor <;> omega
    rw [← hk] at h1; linarith
  rw [hk0, mul_zero] at hk
  omega

/-- For fixed w1 in primaryPrimitiveSet M and fixed integer s, at most 5 elements w2 in
    primaryPrimitiveSet M satisfy detIm w1 w2 = s. -/
lemma card_detIm_eq_fixed_le {M : ℕ} (hM : 1 ≤ M) {w₁ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (s : ℤ) :
    ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = s)).card ≤ 5 := by
  set S := (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = s)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨w₀, hw₀⟩
    have hw₁' := mem_primaryPrimitiveSet_iff.mp hw₁
    have hw₀' : w₀ ∈ primaryPrimitiveSet M ∧ detIm w₁ w₀ = s := Finset.mem_filter.mp hw₀
    have hw₀_m := mem_primaryPrimitiveSet_iff.mp hw₀'.1
    have hbez : (1 : ℤ) = w₁.re * Int.gcdA w₁.re w₁.im + w₁.im * Int.gcdB w₁.re w₁.im := by
      have := Int.gcd_eq_gcd_ab w₁.re w₁.im
      rw [hw₁'.2.2.2] at this
      exact_mod_cast this
    set a : ℤ := Int.gcdA w₁.re w₁.im
    set b : ℤ := Int.gcdB w₁.re w₁.im
    let f : GaussianInt → ℤ := fun w₂ => a * (w₂.re - w₀.re) + b * (w₂.im - w₀.im)
    have hf_sub : ∀ w₂ ∈ S, f w₂ ∈ Finset.Icc (-2 : ℤ) 2 := by
      intro w₂ hw₂
      have hw₂' : w₂ ∈ primaryPrimitiveSet M ∧ detIm w₁ w₂ = s := Finset.mem_filter.mp hw₂
      have hw₂_m := mem_primaryPrimitiveSet_iff.mp hw₂'.1
      have hdet0 : w₁.im * (w₂.re - w₀.re) = w₁.re * (w₂.im - w₀.im) := by
        have h1 : detIm w₁ w₂ = detIm w₁ w₀ := hw₂'.2.trans hw₀'.2.symm
        unfold detIm at h1; linarith
      have hre : w₂.re - w₀.re = f w₂ * w₁.re := by
        calc w₂.re - w₀.re = (w₂.re - w₀.re) * (w₁.re * a + w₁.im * b) := by rw [← hbez]; ring
          _ = a * (w₂.re - w₀.re) * w₁.re + b * (w₁.im * (w₂.re - w₀.re)) := by ring
          _ = a * (w₂.re - w₀.re) * w₁.re + b * (w₁.re * (w₂.im - w₀.im)) := by rw [hdet0]
          _ = f w₂ * w₁.re := by dsimp only [f]; ring
      have him : w₂.im - w₀.im = f w₂ * w₁.im := by
        calc w₂.im - w₀.im = (w₂.im - w₀.im) * (w₁.re * a + w₁.im * b) := by rw [← hbez]; ring
          _ = a * (w₁.re * (w₂.im - w₀.im)) + b * (w₂.im - w₀.im) * w₁.im := by ring
          _ = a * (w₁.im * (w₂.re - w₀.re)) + b * (w₂.im - w₀.im) * w₁.im := by rw [← hdet0]
          _ = f w₂ * w₁.im := by dsimp only [f]; ring
      have hsq_le : f w₂ ^ 2 * w₁.norm ≤ 8 * (M : ℤ) := by
        have h1 : f w₂ ^ 2 * w₁.norm = (w₂.re - w₀.re) ^ 2 + (w₂.im - w₀.im) ^ 2 := by
          rw [gnorm_eq, hre, him]; ring
        have h2 : (w₂.re - w₀.re) ^ 2 + (w₂.im - w₀.im) ^ 2 ≤
            2 * (w₂.norm + w₀.norm) := by
          rw [gnorm_eq, gnorm_eq]
          nlinarith [sq_nonneg (w₂.re + w₀.re), sq_nonneg (w₂.im + w₀.im)]
        linarith [hw₂_m.2.1, hw₀_m.2.1]
      have hk_sq : f w₂ ^ 2 ≤ 8 := by
        have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (by omega : 0 < M)
        nlinarith [hw₁'.1, sq_nonneg (f w₂)]
      simp only [Finset.mem_Icc]
      constructor <;> nlinarith
    have hf_inj : Set.InjOn f (S : Set GaussianInt) := by
      intro x hx y hy hxy
      have hx' : x ∈ primaryPrimitiveSet M ∧ detIm w₁ x = s := Finset.mem_filter.mp hx
      have hy' : y ∈ primaryPrimitiveSet M ∧ detIm w₁ y = s := Finset.mem_filter.mp hy
      have hdetx : w₁.im * (x.re - w₀.re) = w₁.re * (x.im - w₀.im) := by
        have h1 : detIm w₁ x = detIm w₁ w₀ := hx'.2.trans hw₀'.2.symm
        unfold detIm at h1; linarith
      have hdety : w₁.im * (y.re - w₀.re) = w₁.re * (y.im - w₀.im) := by
        have h1 : detIm w₁ y = detIm w₁ w₀ := hy'.2.trans hw₀'.2.symm
        unfold detIm at h1; linarith
      have hxre : x.re - w₀.re = f x * w₁.re := by
        calc x.re - w₀.re = (x.re - w₀.re) * (w₁.re * a + w₁.im * b) := by rw [← hbez]; ring
          _ = a * (x.re - w₀.re) * w₁.re + b * (w₁.im * (x.re - w₀.re)) := by ring
          _ = a * (x.re - w₀.re) * w₁.re + b * (w₁.re * (x.im - w₀.im)) := by rw [hdetx]
          _ = f x * w₁.re := by dsimp only [f]; ring
      have hxim : x.im - w₀.im = f x * w₁.im := by
        calc x.im - w₀.im = (x.im - w₀.im) * (w₁.re * a + w₁.im * b) := by rw [← hbez]; ring
          _ = a * (w₁.re * (x.im - w₀.im)) + b * (x.im - w₀.im) * w₁.im := by ring
          _ = a * (w₁.im * (x.re - w₀.re)) + b * (x.im - w₀.im) * w₁.im := by rw [← hdetx]
          _ = f x * w₁.im := by dsimp only [f]; ring
      have hyre : y.re - w₀.re = f y * w₁.re := by
        calc y.re - w₀.re = (y.re - w₀.re) * (w₁.re * a + w₁.im * b) := by rw [← hbez]; ring
          _ = a * (y.re - w₀.re) * w₁.re + b * (w₁.im * (y.re - w₀.re)) := by ring
          _ = a * (y.re - w₀.re) * w₁.re + b * (w₁.re * (y.im - w₀.im)) := by rw [hdety]
          _ = f y * w₁.re := by dsimp only [f]; ring
      have hyim : y.im - w₀.im = f y * w₁.im := by
        calc y.im - w₀.im = (y.im - w₀.im) * (w₁.re * a + w₁.im * b) := by rw [← hbez]; ring
          _ = a * (w₁.re * (y.im - w₀.im)) + b * (y.im - w₀.im) * w₁.im := by ring
          _ = a * (w₁.im * (y.re - w₀.re)) + b * (y.im - w₀.im) * w₁.im := by rw [← hdety]
          _ = f y * w₁.im := by dsimp only [f]; ring
      rw [hxy] at hxre hxim
      ext
      · linarith [hxre, hyre]
      · linarith [hxim, hyim]
    have hcard := Finset.card_le_card_of_injOn f (fun x hx => hf_sub x hx) hf_inj
    have hIcc : (Finset.Icc (-2 : ℤ) 2).card = 5 := by rw [Int.card_Icc]; omega
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- Sum of gaussPairMult M q lam over all lam < q is at most 180 * M. -/
lemma sum_gaussPairMult_fixed_q_le {M q : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) :
    ∑ lam ∈ Finset.range q, gaussPairMult M q lam ≤ 180 * M := by
  set P := (primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter
    (fun p => (detIm p.1 p.2).natAbs = q)
  have hsum_eq : ∑ lam ∈ Finset.range q, gaussPairMult M q lam = P.card := by
    unfold gaussPairMult
    have hdisj : Set.PairwiseDisjoint (Finset.range q : Set ℕ)
        (fun lam => (primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter
          (fun p => gaussPairCong q lam p.1 p.2)) := by
      intro l₁ hl₁ l₂ hl₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      simp only [Finset.mem_coe, Finset.mem_range] at hl₁ hl₂
      have hprim := (mem_primaryPrimitiveSet_iff.mp hp₁.1.1).2.2.2
      obtain ⟨lam, _, huniq⟩ := exists_unique_lam_of_detIm hprim hq hp₁.2.1
      have e1 : l₁ = lam := huniq l₁ ⟨hl₁, hp₁.2⟩
      have e2 : l₂ = lam := huniq l₂ ⟨hl₂, hp₂.2⟩
      exact hne (e1.trans e2.symm)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_product, P]
    constructor
    · rintro ⟨lam, _, hp, hcong⟩
      exact ⟨hp, hcong.1⟩
    · rintro ⟨hp, hdet⟩
      have hprim := (mem_primaryPrimitiveSet_iff.mp hp.1).2.2.2
      obtain ⟨lam, ⟨hlam_lt, hcong⟩, _⟩ := exists_unique_lam_of_detIm hprim hq hdet
      exact ⟨lam, hlam_lt, hp, hcong⟩
  rw [hsum_eq]
  have hP_le : P.card ≤ ∑ w₁ ∈ primaryPrimitiveSet M,
      ((primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = q)).card := by
    have h1 : P.card = ∑ w₁ ∈ primaryPrimitiveSet M,
        ((primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = q)).card := by
      dsimp only [P]
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl; intro w₁ _
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact le_of_eq h1
  have hper_w₁ : ∀ w₁ ∈ primaryPrimitiveSet M,
      ((primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = q)).card ≤ 10 := by
    intro w₁ hw₁
    have hsub : (primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = q) ⊆
        ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = (q : ℤ))) ∪
        ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = -(q : ℤ))) := by
      intro w₂ hw₂
      simp only [Finset.mem_filter, Finset.mem_union] at hw₂ ⊢
      have hcases : detIm w₁ w₂ = (q : ℤ) ∨ detIm w₁ w₂ = -(q : ℤ) := by
        have h1 : |detIm w₁ w₂| = (q : ℤ) := by
          rw [← Int.natCast_natAbs, hw₂.2]
        rcases abs_cases (detIm w₁ w₂) with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> linarith
      rcases hcases with h | h
      · left; exact ⟨hw₂.1, h⟩
      · right; exact ⟨hw₂.1, h⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le
      ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = (q : ℤ)))
      ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ = -(q : ℤ)))
    have h3 := card_detIm_eq_fixed_le hM hw₁ (q : ℤ)
    have h4 := card_detIm_eq_fixed_le hM hw₁ (-(q : ℤ))
    omega
  calc P.card
      ≤ ∑ w₁ ∈ primaryPrimitiveSet M,
          ((primaryPrimitiveSet M).filter (fun w₂ => (detIm w₁ w₂).natAbs = q)).card := hP_le
    _ ≤ ∑ _w₁ ∈ primaryPrimitiveSet M, 10 := Finset.sum_le_sum hper_w₁
    _ = (primaryPrimitiveSet M).card * 10 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (18 * M) * 10 := Nat.mul_le_mul_right 10 (card_primaryPrimitiveSet_le hM)
    _ = 180 * M := by ring

/-- Membership in the 2D congruence lattice L_{q, lam} = {(a, b) : q | (b - lam * a)}. -/
private def InLat (q lam : ℕ) (v : ℤ × ℤ) : Prop :=
  (q : ℤ) ∣ (v.2 - (lam : ℤ) * v.1)

/-- Basis of L_{q, lam}: two vectors in L_{q, lam} with |det| = q. -/
private def IsLatBasis (q lam : ℕ) (e₁ e₂ : ℤ × ℤ) : Prop :=
  InLat q lam e₁ ∧ InLat q lam e₂ ∧ (e₁.1 * e₂.2 - e₁.2 * e₂.1).natAbs = q

/-- Squared Euclidean norm of a 2D integer vector as a natural number. -/
private def vNorm (v : ℤ × ℤ) : ℕ :=
  (v.1 ^ 2 + v.2 ^ 2).toNat

private lemma vNorm_cast (v : ℤ × ℤ) : (vNorm v : ℤ) = v.1 ^ 2 + v.2 ^ 2 := by
  unfold vNorm
  exact Int.toNat_of_nonneg (by positivity)

/-- Gauss 2D lattice reduction by well-ordering: every L_{q, lam} (q >= 1) has a reduced basis
    with |e1|^2 <= |e2|^2 and 2 * |e1 . e2| <= |e1|^2. -/
private lemma exists_reduced_basis {q lam : ℕ} (hq : 1 ≤ q) :
    ∃ e₁ e₂ : ℤ × ℤ, IsLatBasis q lam e₁ e₂ ∧
      vNorm e₁ ≤ vNorm e₂ ∧
      2 * |e₁.1 * e₂.1 + e₁.2 * e₂.2| ≤ e₁.1 ^ 2 + e₁.2 ^ 2 := by
  have hex : ∃ s : ℕ, ∃ e₁ e₂ : ℤ × ℤ, IsLatBasis q lam e₁ e₂ ∧ vNorm e₁ + vNorm e₂ = s := by
    refine ⟨vNorm (1, (lam : ℤ)) + vNorm (0, (q : ℤ)), (1, (lam : ℤ)), (0, (q : ℤ)), ?_, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold InLat; simp
    · unfold InLat; simp
    · simp
  classical
  set s₀ := Nat.find hex
  obtain ⟨e₁, e₂, hbas, hsum⟩ := Nat.find_spec hex
  have hmin : ∀ f₁ f₂ : ℤ × ℤ, IsLatBasis q lam f₁ f₂ → s₀ ≤ vNorm f₁ + vNorm f₂ := by
    intro f₁ f₂ hf
    exact Nat.find_min' hex ⟨f₁, f₂, hf, rfl⟩
  have hswap : ∀ f₁ f₂ : ℤ × ℤ, IsLatBasis q lam f₁ f₂ →
      vNorm f₁ + vNorm f₂ = s₀ → vNorm f₁ ≤ vNorm f₂ →
      2 * |f₁.1 * f₂.1 + f₁.2 * f₂.2| ≤ f₁.1 ^ 2 + f₁.2 ^ 2 := by
    intro f₁ f₂ hf hfs _
    have hshift : ∀ sign : ℤ, (sign = 1 ∨ sign = -1) →
        f₁.1 ^ 2 + f₁.2 ^ 2 + 2 * sign * (f₁.1 * f₂.1 + f₁.2 * f₂.2) ≥ 0 := by
      intro sign hsign
      set g₂ : ℤ × ℤ := (f₂.1 + sign * f₁.1, f₂.2 + sign * f₁.2)
      have hg_bas : IsLatBasis q lam f₁ g₂ := by
        refine ⟨hf.1, ?_, ?_⟩
        · have hf1 : InLat q lam f₁ := hf.1
          have hf2 : InLat q lam f₂ := hf.2.1
          unfold InLat at hf1 hf2 ⊢
          have hid : g₂.2 - (lam : ℤ) * g₂.1 =
              (f₂.2 - (lam : ℤ) * f₂.1) + sign * (f₁.2 - (lam : ℤ) * f₁.1) := by
            dsimp only [g₂]; ring
          rw [hid]
          exact dvd_add hf2 (dvd_mul_of_dvd_right hf1 sign)
        · have hdet : f₁.1 * g₂.2 - f₁.2 * g₂.1 = f₁.1 * f₂.2 - f₁.2 * f₂.1 := by
            dsimp only [g₂]; ring
          rw [hdet]; exact hf.2.2
      have hle : s₀ ≤ vNorm f₁ + vNorm g₂ := hmin f₁ g₂ hg_bas
      have hle' : (vNorm f₂ : ℤ) ≤ (vNorm g₂ : ℤ) := by omega
      rw [vNorm_cast, vNorm_cast] at hle'
      have hsign2 : sign ^ 2 = 1 := by rcases hsign with rfl | rfl <;> norm_num
      have hexp : g₂.1 ^ 2 + g₂.2 ^ 2 - (f₂.1 ^ 2 + f₂.2 ^ 2) =
          sign ^ 2 * (f₁.1 ^ 2 + f₁.2 ^ 2) + 2 * sign * (f₁.1 * f₂.1 + f₁.2 * f₂.2) := by
        dsimp only [g₂]; ring
      rw [hsign2, one_mul] at hexp
      linarith
    have hp := hshift 1 (Or.inl rfl)
    have hm := hshift (-1) (Or.inr rfl)
    have habs : |f₁.1 * f₂.1 + f₁.2 * f₂.2| ≤ (f₁.1 ^ 2 + f₁.2 ^ 2) := by
      rw [abs_le]; constructor <;> linarith
    have habs2 : 2 * |f₁.1 * f₂.1 + f₁.2 * f₂.2| ≤ f₁.1 ^ 2 + f₁.2 ^ 2 := by
      rcases abs_cases (f₁.1 * f₂.1 + f₁.2 * f₂.2) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
    exact habs2
  by_cases hle : vNorm e₁ ≤ vNorm e₂
  · exact ⟨e₁, e₂, hbas, hle, hswap e₁ e₂ hbas hsum hle⟩
  · have hbas' : IsLatBasis q lam e₂ e₁ := by
      refine ⟨hbas.2.1, hbas.1, ?_⟩
      have hneg : e₂.1 * e₁.2 - e₂.2 * e₁.1 = -(e₁.1 * e₂.2 - e₁.2 * e₂.1) := by ring
      rw [hneg, Int.natAbs_neg]; exact hbas.2.2
    have hsum' : vNorm e₂ + vNorm e₁ = s₀ := by omega
    have hle' : vNorm e₂ ≤ vNorm e₁ := by omega
    exact ⟨e₂, e₁, hbas', hle', hswap e₂ e₁ hbas' hsum' hle'⟩

/-- Pointwise multiplicity bound: for any M >= 1, q >= 1, lam < q,
    gaussPairMult M q lam <= 960 * M / q. -/
lemma gaussPairMult_le {M q lam : ℕ} (hM : 1 ≤ M) (hq : 1 ≤ q) :
    gaussPairMult M q lam ≤ 960 * M / q := by
  obtain ⟨e₁, e₂, hbas, hN_le, hred⟩ := exists_reduced_basis (q := q) (lam := lam) hq
  set N₁ : ℕ := vNorm e₁
  set N₂ : ℕ := vNorm e₂
  have hN1_cast : (N₁ : ℤ) = e₁.1 ^ 2 + e₁.2 ^ 2 := vNorm_cast e₁
  have hN2_cast : (N₂ : ℤ) = e₂.1 ^ 2 + e₂.2 ^ 2 := vNorm_cast e₂
  set d : ℤ := e₁.1 * e₂.2 - e₁.2 * e₂.1
  have hd_abs : d.natAbs = q := hbas.2.2
  have hd_sq : d ^ 2 = (q : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq d, hd_abs]
  have hd_ne : d ≠ 0 := by
    intro h0; rw [h0, Int.natAbs_zero] at hd_abs; omega
  have hN1N2_ge : q ^ 2 ≤ N₁ * N₂ := by
    have hlag : (N₁ : ℤ) * (N₂ : ℤ) =
        (e₁.1 * e₂.1 + e₁.2 * e₂.2) ^ 2 + d ^ 2 := by
      rw [hN1_cast, hN2_cast]; dsimp only [d]; ring
    have hge : (q : ℤ) ^ 2 ≤ (N₁ : ℤ) * (N₂ : ℤ) := by
      rw [hlag, hd_sq]; nlinarith [sq_nonneg (e₁.1 * e₂.1 + e₁.2 * e₂.2)]
    exact_mod_cast hge
  have hN1_pos : 1 ≤ N₁ := by
    by_contra h0
    have h1 : N₁ = 0 := by omega
    rw [h1, zero_mul] at hN1N2_ge
    nlinarith
  have hN2_pos : 1 ≤ N₂ := le_trans hN1_pos hN_le
  -- Coercivity of reduced basis: 2 |a e1 + b e2|^2 >= a^2 N1 + b^2 N2
  have hcoerc : ∀ a b : ℤ,
      a ^ 2 * (N₁ : ℤ) + b ^ 2 * (N₂ : ℤ) ≤
        2 * ((a * e₁.1 + b * e₂.1) ^ 2 + (a * e₁.2 + b * e₂.2) ^ 2) := by
    intro a b
    have hcross : 4 * (e₁.1 * e₂.1 + e₁.2 * e₂.2) ^ 2 ≤ (N₁ : ℤ) * (N₂ : ℤ) := by
      have h1 : (2 * |e₁.1 * e₂.1 + e₁.2 * e₂.2|) ^ 2 ≤ (N₁ : ℤ) ^ 2 := by
        rw [hN1_cast]
        exact pow_le_pow_left₀ (by positivity) hred 2
      have h2 : (2 * |e₁.1 * e₂.1 + e₁.2 * e₂.2|) ^ 2 =
          4 * (e₁.1 * e₂.1 + e₁.2 * e₂.2) ^ 2 := by
        rw [mul_pow, sq_abs]; norm_num
      have h3 : (N₁ : ℤ) ^ 2 ≤ (N₁ : ℤ) * (N₂ : ℤ) := by
        have : (N₁ : ℤ) ≤ (N₂ : ℤ) := by exact_mod_cast hN_le
        nlinarith
      linarith
    have hcross2 : (4 * a * b * (e₁.1 * e₂.1 + e₁.2 * e₂.2)) ^ 2 ≤
        (a ^ 2 * (N₁ : ℤ) + b ^ 2 * (N₂ : ℤ)) ^ 2 := by
      have h1 : (4 * a * b * (e₁.1 * e₂.1 + e₁.2 * e₂.2)) ^ 2 =
          4 * a ^ 2 * b ^ 2 * (4 * (e₁.1 * e₂.1 + e₁.2 * e₂.2) ^ 2) := by ring
      rw [h1]
      have h2 : 4 * a ^ 2 * b ^ 2 * (4 * (e₁.1 * e₂.1 + e₁.2 * e₂.2) ^ 2) ≤
          4 * a ^ 2 * b ^ 2 * ((N₁ : ℤ) * (N₂ : ℤ)) :=
        mul_le_mul_of_nonneg_left hcross (by positivity)
      nlinarith [sq_nonneg (a ^ 2 * (N₁ : ℤ) - b ^ 2 * (N₂ : ℤ))]
    have hlin : -(a ^ 2 * (N₁ : ℤ) + b ^ 2 * (N₂ : ℤ)) ≤
        4 * a * b * (e₁.1 * e₂.1 + e₁.2 * e₂.2) := by
      have hnn : 0 ≤ a ^ 2 * (N₁ : ℤ) + b ^ 2 * (N₂ : ℤ) := by positivity
      have habs : |4 * a * b * (e₁.1 * e₂.1 + e₁.2 * e₂.2)| ≤
          a ^ 2 * (N₁ : ℤ) + b ^ 2 * (N₂ : ℤ) := by
        rw [← abs_of_nonneg hnn]
        exact sq_le_sq.mp hcross2
      exact (abs_le.mp habs).1
    have hexp : 2 * ((a * e₁.1 + b * e₂.1) ^ 2 + (a * e₁.2 + b * e₂.2) ^ 2) =
        2 * (a ^ 2 * (N₁ : ℤ) + b ^ 2 * (N₂ : ℤ)) + 4 * a * b * (e₁.1 * e₂.1 + e₁.2 * e₂.2) := by
      rw [hN1_cast, hN2_cast]; ring
    linarith
  -- Bounds on coordinates
  set R₁ : ℕ := Nat.sqrt ((8 * M) / N₁)
  set R₂ : ℕ := Nat.sqrt ((8 * M) / N₂)
  have hR2_le_R1 : R₂ ≤ R₁ := Nat.sqrt_le_sqrt (Nat.div_le_div_left hN_le hN1_pos)
  have hR1R2_le : R₁ * R₂ ≤ 8 * M / q := by
    have hsq1 : R₁ * R₁ ≤ (8 * M) / N₁ := Nat.sqrt_le _
    have hsq2 : R₂ * R₂ ≤ (8 * M) / N₂ := Nat.sqrt_le _
    have hprod : (R₁ * R₂) ^ 2 * q ^ 2 ≤ (8 * M) ^ 2 := by
      calc (R₁ * R₂) ^ 2 * q ^ 2
          ≤ (R₁ * R₁) * (R₂ * R₂) * (N₁ * N₂) := by
            have heq : (R₁ * R₂) ^ 2 = (R₁ * R₁) * (R₂ * R₂) := by ring
            rw [heq]
            exact Nat.mul_le_mul_left _ hN1N2_ge
        _ = (R₁ * R₁ * N₁) * (R₂ * R₂ * N₂) := by ring
        _ ≤ (8 * M) * (8 * M) :=
            Nat.mul_le_mul
              ((Nat.mul_le_mul_right N₁ hsq1).trans (Nat.div_mul_le_self (8 * M) N₁))
              ((Nat.mul_le_mul_right N₂ hsq2).trans (Nat.div_mul_le_self (8 * M) N₂))
        _ = (8 * M) ^ 2 := by ring
    have hmul_le : R₁ * R₂ * q ≤ 8 * M := by
      have : (R₁ * R₂ * q) ^ 2 ≤ (8 * M) ^ 2 := by
        calc (R₁ * R₂ * q) ^ 2 = (R₁ * R₂) ^ 2 * q ^ 2 := by ring
          _ ≤ (8 * M) ^ 2 := hprod
      nlinarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
  -- Map each pair (w1, w2) to integer matrix (alpha, beta, gamma, delta)
  set S := (primaryPrimitiveSet M ×ˢ primaryPrimitiveSet M).filter
    (fun p => gaussPairCong q lam p.1 p.2)
  let toMat : GaussianInt × GaussianInt → (ℤ × ℤ) × (ℤ × ℤ) := fun p =>
    let x : ℤ × ℤ := (p.1.re, p.2.re)
    let y : ℤ × ℤ := (p.1.im, p.2.im)
    (((x.1 * e₂.2 - x.2 * e₂.1) / d, (e₁.1 * x.2 - e₁.2 * x.1) / d),
     ((y.1 * e₂.2 - y.2 * e₂.1) / d, (e₁.1 * y.2 - e₁.2 * y.1) / d))
  -- Every v in InLat q lam has d dividing Cramer numerators
  have hd_dvd_cram : ∀ v : ℤ × ℤ, InLat q lam v →
      d ∣ (v.1 * e₂.2 - v.2 * e₂.1) ∧ d ∣ (e₁.1 * v.2 - e₁.2 * v.1) := by
    intro v hv
    have hd_dvd_q : d ∣ (q : ℤ) := by
      rcases Int.natAbs_eq d with h | h
      · rw [h, hd_abs]
      · rw [h, hd_abs]; exact neg_dvd.mpr (dvd_refl _)
    have h1 : (q : ℤ) ∣ (v.1 * e₂.2 - v.2 * e₂.1) := by
      have hid : v.1 * e₂.2 - v.2 * e₂.1 =
          v.1 * (e₂.2 - (lam : ℤ) * e₂.1) - e₂.1 * (v.2 - (lam : ℤ) * v.1) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hbas.2.1 v.1) (dvd_mul_of_dvd_right hv e₂.1)
    have h2 : (q : ℤ) ∣ (e₁.1 * v.2 - e₁.2 * v.1) := by
      have hid : e₁.1 * v.2 - e₁.2 * v.1 =
          e₁.1 * (v.2 - (lam : ℤ) * v.1) - v.1 * (e₁.2 - (lam : ℤ) * e₁.1) := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_of_dvd_right hv e₁.1) (dvd_mul_of_dvd_right hbas.1 v.1)
    exact ⟨dvd_trans hd_dvd_q h1, dvd_trans hd_dvd_q h2⟩
  have hreconst : ∀ v : ℤ × ℤ, InLat q lam v →
      let a := (v.1 * e₂.2 - v.2 * e₂.1) / d
      let b := (e₁.1 * v.2 - e₁.2 * v.1) / d
      v.1 = a * e₁.1 + b * e₂.1 ∧ v.2 = a * e₁.2 + b * e₂.2 := by
    intro v hv
    rcases hd_dvd_cram v hv with ⟨hd1, hd2⟩
    set a := (v.1 * e₂.2 - v.2 * e₂.1) / d
    set b := (e₁.1 * v.2 - e₁.2 * v.1) / d
    have ha : a * d = v.1 * e₂.2 - v.2 * e₂.1 := Int.ediv_mul_cancel hd1
    have hb : b * d = e₁.1 * v.2 - e₁.2 * v.1 := Int.ediv_mul_cancel hd2
    constructor
    · apply mul_right_cancel₀ hd_ne
      calc v.1 * d = (v.1 * e₂.2 - v.2 * e₂.1) * e₁.1 + (e₁.1 * v.2 - e₁.2 * v.1) * e₂.1 := by
              dsimp only [d]; ring
        _ = (a * d) * e₁.1 + (b * d) * e₂.1 := by rw [ha, hb]
        _ = (a * e₁.1 + b * e₂.1) * d := by ring
    · apply mul_right_cancel₀ hd_ne
      calc v.2 * d = (v.1 * e₂.2 - v.2 * e₂.1) * e₁.2 + (e₁.1 * v.2 - e₁.2 * v.1) * e₂.2 := by
              dsimp only [d]; ring
        _ = (a * d) * e₁.2 + (b * d) * e₂.2 := by rw [ha, hb]
        _ = (a * e₁.2 + b * e₂.2) * d := by ring
  -- Target set of unimodular matrices in box [-R1, R1] x [-R2, R2] x [-R1, R1] x [-R2, R2]
  set B₁ : Finset ℤ := Finset.Icc (-(R₁ : ℤ)) (R₁ : ℤ)
  set B₂ : Finset ℤ := Finset.Icc (-(R₂ : ℤ)) (R₂ : ℤ)
  set U : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    ((B₁ ×ˢ B₂) ×ˢ (B₁ ×ˢ B₂)).filter
      (fun m => (m.1.1 * m.2.2 - m.1.2 * m.2.1).natAbs = 1)
  have hmaps : ∀ p ∈ S, toMat p ∈ U := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_product] at hp
    have hw₁ := mem_primaryPrimitiveSet_iff.mp hp.1.1
    have hw₂ := mem_primaryPrimitiveSet_iff.mp hp.1.2
    have hlat_x : InLat q lam (p.1.re, p.2.re) := hp.2.2.1
    have hlat_y : InLat q lam (p.1.im, p.2.im) := hp.2.2.2
    have hrx := hreconst (p.1.re, p.2.re) hlat_x
    have hry := hreconst (p.1.im, p.2.im) hlat_y
    dsimp only at hrx hry
    set α := (p.1.re * e₂.2 - p.2.re * e₂.1) / d
    set β := (e₁.1 * p.2.re - e₁.2 * p.1.re) / d
    set γ := (p.1.im * e₂.2 - p.2.im * e₂.1) / d
    set δ := (e₁.1 * p.2.im - e₁.2 * p.1.im) / d
    have hdet_mat : (α * δ - β * γ) * d = -detIm p.1 p.2 := by
      have hid : p.1.re * p.2.im - p.2.re * p.1.im =
          (α * δ - β * γ) * (e₁.1 * e₂.2 - e₁.2 * e₂.1) := by
        rw [hrx.1, hrx.2, hry.1, hry.2]; ring
      dsimp only [detIm, d]; linarith
    have hdet_one : (α * δ - β * γ).natAbs = 1 := by
      have h1 : (α * δ - β * γ).natAbs * q = q := by
        calc (α * δ - β * γ).natAbs * q
            = (α * δ - β * γ).natAbs * d.natAbs := by rw [hd_abs]
          _ = ((α * δ - β * γ) * d).natAbs := (Int.natAbs_mul _ _).symm
          _ = (-detIm p.1 p.2).natAbs := by rw [hdet_mat]
          _ = (detIm p.1 p.2).natAbs := Int.natAbs_neg _
          _ = q := hp.2.1
      have : q * (α * δ - β * γ).natAbs = q * 1 := by linarith
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hnorm_x : p.1.re ^ 2 + p.2.re ^ 2 ≤ 4 * (M : ℤ) := by
      have h1 : p.1.re ^ 2 + p.1.im ^ 2 ≤ (2 * M : ℤ) := by
        have := hw₁.2.1; rw [gnorm_eq] at this; exact this
      have h2 : p.2.re ^ 2 + p.2.im ^ 2 ≤ (2 * M : ℤ) := by
        have := hw₂.2.1; rw [gnorm_eq] at this; exact this
      linarith [sq_nonneg p.1.im, sq_nonneg p.2.im]
    have hnorm_y : p.1.im ^ 2 + p.2.im ^ 2 ≤ 4 * (M : ℤ) := by
      have h1 : p.1.re ^ 2 + p.1.im ^ 2 ≤ (2 * M : ℤ) := by
        have := hw₁.2.1; rw [gnorm_eq] at this; exact this
      have h2 : p.2.re ^ 2 + p.2.im ^ 2 ≤ (2 * M : ℤ) := by
        have := hw₂.2.1; rw [gnorm_eq] at this; exact this
      linarith [sq_nonneg p.1.re, sq_nonneg p.2.re]
    have hcx := hcoerc α β
    rw [← hrx.1, ← hrx.2] at hcx
    have hcy := hcoerc γ δ
    rw [← hry.1, ← hry.2] at hcy
    have hbound1 : ∀ z : ℤ, z ^ 2 * (N₁ : ℤ) ≤ 8 * (M : ℤ) → z ∈ B₁ := by
      intro z hz
      have h1 : z.natAbs ^ 2 * N₁ ≤ 8 * M := by
        have : ((z.natAbs ^ 2 * N₁ : ℕ) : ℤ) ≤ (8 * M : ℤ) := by
          push_cast; rw [sq_abs]; exact hz
        exact_mod_cast this
      have h2 : z.natAbs ^ 2 ≤ (8 * M) / N₁ := (Nat.le_div_iff_mul_le hN1_pos).mpr h1
      have h3 : z.natAbs ≤ R₁ := by dsimp only [R₁]; rw [Nat.le_sqrt, ← sq]; exact h2
      simp only [B₁, Finset.mem_Icc]; constructor <;> omega
    have hbound2 : ∀ z : ℤ, z ^ 2 * (N₂ : ℤ) ≤ 8 * (M : ℤ) → z ∈ B₂ := by
      intro z hz
      have h1 : z.natAbs ^ 2 * N₂ ≤ 8 * M := by
        have : ((z.natAbs ^ 2 * N₂ : ℕ) : ℤ) ≤ (8 * M : ℤ) := by
          push_cast; rw [sq_abs]; exact hz
        exact_mod_cast this
      have h2 : z.natAbs ^ 2 ≤ (8 * M) / N₂ := (Nat.le_div_iff_mul_le hN2_pos).mpr h1
      have h3 : z.natAbs ≤ R₂ := by dsimp only [R₂]; rw [Nat.le_sqrt, ← sq]; exact h2
      simp only [B₂, Finset.mem_Icc]; constructor <;> omega
    have hcx' : α ^ 2 * (N₁ : ℤ) + β ^ 2 * (N₂ : ℤ) ≤ 8 * (M : ℤ) :=
      hcx.trans (by linarith [hnorm_x])
    have hcy' : γ ^ 2 * (N₁ : ℤ) + δ ^ 2 * (N₂ : ℤ) ≤ 8 * (M : ℤ) :=
      hcy.trans (by linarith [hnorm_y])
    have hα_bd : α ^ 2 * (N₁ : ℤ) ≤ 8 * (M : ℤ) :=
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg β) (Nat.cast_nonneg N₂))).trans hcx'
    have hβ_bd : β ^ 2 * (N₂ : ℤ) ≤ 8 * (M : ℤ) :=
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg α) (Nat.cast_nonneg N₁))).trans hcx'
    have hγ_bd : γ ^ 2 * (N₁ : ℤ) ≤ 8 * (M : ℤ) :=
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg N₂))).trans hcy'
    have hδ_bd : δ ^ 2 * (N₂ : ℤ) ≤ 8 * (M : ℤ) :=
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg γ) (Nat.cast_nonneg N₁))).trans hcy'
    simp only [U, Finset.mem_filter, Finset.mem_product, toMat]
    exact ⟨⟨⟨hbound1 α hα_bd, hbound2 β hβ_bd⟩, ⟨hbound1 γ hγ_bd, hbound2 δ hδ_bd⟩⟩, hdet_one⟩
  have hinj : Set.InjOn toMat (S : Set (GaussianInt × GaussianInt)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter] at hp₁ hp₂
    have hrx₁ := hreconst (p₁.1.re, p₁.2.re) hp₁.2.2.1
    have hry₁ := hreconst (p₁.1.im, p₁.2.im) hp₁.2.2.2
    have hrx₂ := hreconst (p₂.1.re, p₂.2.re) hp₂.2.2.1
    have hry₂ := hreconst (p₂.1.im, p₂.2.im) hp₂.2.2.2
    dsimp only at hrx₁ hry₁ hrx₂ hry₂
    have h11 : (toMat p₁).1.1 = (toMat p₂).1.1 := congrArg (fun m => m.1.1) heq
    have h12 : (toMat p₁).1.2 = (toMat p₂).1.2 := congrArg (fun m => m.1.2) heq
    have h21 : (toMat p₁).2.1 = (toMat p₂).2.1 := congrArg (fun m => m.2.1) heq
    have h22 : (toMat p₁).2.2 = (toMat p₂).2.2 := congrArg (fun m => m.2.2) heq
    dsimp only [toMat] at h11 h12 h21 h22
    apply Prod.ext <;> ext
    · rw [hrx₁.1, hrx₂.1, h11, h12]
    · rw [hry₁.1, hry₂.1, h21, h22]
    · rw [hrx₁.2, hrx₂.2, h11, h12]
    · rw [hry₁.2, hry₂.2, h21, h22]
  have hS_le_U : S.card ≤ U.card := Finset.card_le_card_of_injOn toMat hmaps hinj
  -- Bound U.card <= 120 * R1 * R2
  have hU_le : U.card ≤ 120 * R₁ * R₂ := by
    by_cases hR2 : R₂ = 0
    · have hU_empty : U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        simp only [U, B₂, hR2, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hm
        have hb0 : m.1.2 = 0 := by omega
        have hd0 : m.2.2 = 0 := by omega
        rw [hb0, hd0] at hm
        norm_num at hm
      rw [hU_empty, Finset.card_empty]; omega
    · have hR2_pos : 1 ≤ R₂ := by omega
      -- Group U by (beta, delta) in B2 x B2 with max(|beta|, |delta|) = k in Icc 1 R2
      let proj : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ × ℤ := fun m => (m.1.2, m.2.2)
      have hproj_mem : ∀ m ∈ U, proj m ∈ (B₂ ×ˢ B₂).filter (fun bd => 1 ≤ max bd.1.natAbs bd.2.natAbs) := by
        intro m hm
        simp only [U, Finset.mem_filter, Finset.mem_product] at hm
        simp only [Finset.mem_filter, Finset.mem_product, proj]
        refine ⟨⟨hm.1.1.2, hm.1.2.2⟩, ?_⟩
        by_contra h0
        have hb0 : m.1.2 = 0 := by omega
        have hd0 : m.2.2 = 0 := by omega
        rw [hb0, hd0] at hm; norm_num at hm
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hproj_mem]
      -- For fixed (beta, delta) with k = max(|beta|, |delta|) >= 1, count (alpha, gamma) in B1 x B1
      -- with |alpha * delta - beta * gamma| = 1: at most 2 * (4 * R1 / k + 1)
      have hfiber_le : ∀ bd ∈ (B₂ ×ˢ B₂).filter (fun bd => 1 ≤ max bd.1.natAbs bd.2.natAbs),
          (∑ _m ∈ U.filter (fun m => proj m = bd), 1) ≤
            2 * (4 * R₁ / max bd.1.natAbs bd.2.natAbs + 1) := by
        intro bd hbd
        rw [← Finset.card_eq_sum_ones]
        simp only [Finset.mem_filter, Finset.mem_product] at hbd
        set k : ℕ := max bd.1.natAbs bd.2.natAbs
        have hk_pos : 1 ≤ k := hbd.2
        have hper_sign : ∀ s : ℤ, s = 1 ∨ s = -1 →
            (U.filter (fun m => proj m = bd ∧ m.1.1 * m.2.2 - m.1.2 * m.2.1 = s)).card ≤
              4 * R₁ / k + 1 := by
          intro s hs
          set Fs := U.filter (fun m => proj m = bd ∧ m.1.1 * m.2.2 - m.1.2 * m.2.1 = s)
          by_cases hne : Fs.Nonempty
          · rcases hne with ⟨m₀, hm₀⟩
            have hm₀' := Finset.mem_filter.mp hm₀
            have hm₀_u := Finset.mem_filter.mp hm₀'.1
            have hbd_eq : m₀.1.2 = bd.1 ∧ m₀.2.2 = bd.2 := Prod.ext_iff.mp hm₀'.2.1
            -- Since m0.1.1 * bd.2 - bd.1 * m0.2.1 = s = +-1, gcd(bd.1, bd.2) = 1
            have hbez : s = m₀.1.1 * bd.2 - bd.1 * m₀.2.1 := by
              rw [← hbd_eq.1, ← hbd_eq.2]; exact hm₀'.2.2.symm
            -- Map m in Fs to t = s * (m0.2.1 * (m.1.1 - m0.1.1) ... )
            -- Actually: (m.1.1 - m0.1.1) * bd.2 = (m.2.1 - m0.2.1) * bd.1
            -- Multiply by m0.1.1 and m0.2.1:
            -- s * (m.1.1 - m0.1.1) = (m0.1.1 * bd.2 - bd.1 * m0.2.1) * (m.1.1 - m0.1.1)
            -- = bd.1 * (m0.1.1 * (m.2.1 - m0.2.1) - m0.2.1 * (m.1.1 - m0.1.1))
            let tmap : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ := fun m =>
              s * (m₀.1.1 * (m.2.1 - m₀.2.1) - m₀.2.1 * (m.1.1 - m₀.1.1))
            have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
            have ht_eq : ∀ m ∈ Fs,
                m.1.1 - m₀.1.1 = tmap m * bd.1 ∧ m.2.1 - m₀.2.1 = tmap m * bd.2 := by
              intro m hm
              have hm' := Finset.mem_filter.mp hm
              have hmbd : m.1.2 = bd.1 ∧ m.2.2 = bd.2 := Prod.ext_iff.mp hm'.2.1
              have hrel : (m.1.1 - m₀.1.1) * bd.2 = (m.2.1 - m₀.2.1) * bd.1 := by
                have h1 : m.1.1 * bd.2 - bd.1 * m.2.1 = s := by
                  rw [← hmbd.1, ← hmbd.2]; exact hm'.2.2
                linarith
              constructor
              · have h1 : s * (m.1.1 - m₀.1.1) =
                    bd.1 * (m₀.1.1 * (m.2.1 - m₀.2.1) - m₀.2.1 * (m.1.1 - m₀.1.1)) := by
                  calc s * (m.1.1 - m₀.1.1)
                      = (m₀.1.1 * bd.2 - bd.1 * m₀.2.1) * (m.1.1 - m₀.1.1) := by rw [hbez]
                    _ = m₀.1.1 * ((m.1.1 - m₀.1.1) * bd.2) -
                          bd.1 * m₀.2.1 * (m.1.1 - m₀.1.1) := by ring
                    _ = m₀.1.1 * ((m.2.1 - m₀.2.1) * bd.1) -
                          bd.1 * m₀.2.1 * (m.1.1 - m₀.1.1) := by rw [hrel]
                    _ = bd.1 * (m₀.1.1 * (m.2.1 - m₀.2.1) - m₀.2.1 * (m.1.1 - m₀.1.1)) := by ring
                calc m.1.1 - m₀.1.1 = s * (s * (m.1.1 - m₀.1.1)) := by
                      rw [← mul_assoc, hs2, one_mul]
                  _ = tmap m * bd.1 := by rw [h1]; dsimp only [tmap]; ring
              · have h1 : s * (m.2.1 - m₀.2.1) =
                    bd.2 * (m₀.1.1 * (m.2.1 - m₀.2.1) - m₀.2.1 * (m.1.1 - m₀.1.1)) := by
                  calc s * (m.2.1 - m₀.2.1)
                      = (m₀.1.1 * bd.2 - bd.1 * m₀.2.1) * (m.2.1 - m₀.2.1) := by rw [hbez]
                    _ = m₀.1.1 * bd.2 * (m.2.1 - m₀.2.1) -
                          m₀.2.1 * ((m.2.1 - m₀.2.1) * bd.1) := by ring
                    _ = m₀.1.1 * bd.2 * (m.2.1 - m₀.2.1) -
                          m₀.2.1 * ((m.1.1 - m₀.1.1) * bd.2) := by rw [← hrel]
                    _ = bd.2 * (m₀.1.1 * (m.2.1 - m₀.2.1) - m₀.2.1 * (m.1.1 - m₀.1.1)) := by ring
                calc m.2.1 - m₀.2.1 = s * (s * (m.2.1 - m₀.2.1)) := by
                      rw [← mul_assoc, hs2, one_mul]
                  _ = tmap m * bd.2 := by rw [h1]; dsimp only [tmap]; ring
            set T : ℕ := 2 * R₁ / k
            have ht_mem : ∀ m ∈ Fs, tmap m ∈ Finset.Icc (-(T : ℤ)) (T : ℤ) := by
              intro m hm
              have hte := ht_eq m hm
              have hm_u := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
              simp only [Finset.mem_product, B₁, Finset.mem_Icc] at hm_u hm₀_u
              have hdiff1 : (m.1.1 - m₀.1.1).natAbs ≤ 2 * R₁ := by omega
              have hdiff2 : (m.2.1 - m₀.2.1).natAbs ≤ 2 * R₁ := by omega
              have htk : (tmap m).natAbs * k ≤ 2 * R₁ := by
                have h1 : (tmap m).natAbs * bd.1.natAbs ≤ 2 * R₁ := by
                  rw [← Int.natAbs_mul, ← hte.1]; exact hdiff1
                have h2 : (tmap m).natAbs * bd.2.natAbs ≤ 2 * R₁ := by
                  rw [← Int.natAbs_mul, ← hte.2]; exact hdiff2
                dsimp only [k]
                rcases max_choice bd.1.natAbs bd.2.natAbs with hmax | hmax <;> rw [hmax]
                · exact h1
                · exact h2
              have ht_le : (tmap m).natAbs ≤ T := (Nat.le_div_iff_mul_le hk_pos).mpr htk
              simp only [Finset.mem_Icc]; constructor <;> omega
            have ht_inj : Set.InjOn tmap (Fs : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
              intro m₁ hm₁ m₂ hm₂ heq
              have he1 := ht_eq m₁ hm₁
              have he2 := ht_eq m₂ hm₂
              have hbd1 : m₁.1.2 = bd.1 ∧ m₁.2.2 = bd.2 := Prod.ext_iff.mp (Finset.mem_filter.mp hm₁).2.1
              have hbd2 : m₂.1.2 = bd.1 ∧ m₂.2.2 = bd.2 := Prod.ext_iff.mp (Finset.mem_filter.mp hm₂).2.1
              rw [heq] at he1
              apply Prod.ext <;> apply Prod.ext
              · linarith [he1.1, he2.1]
              · exact hbd1.1.trans hbd2.1.symm
              · linarith [he1.2, he2.2]
              · exact hbd1.2.trans hbd2.2.symm
            have hcard := Finset.card_le_card_of_injOn tmap ht_mem ht_inj
            have hIcc : (Finset.Icc (-(T : ℤ)) (T : ℤ)).card = 2 * T + 1 := by
              rw [Int.card_Icc]; omega
            have h2T : 2 * T ≤ 4 * R₁ / k := by
              dsimp only [T]
              rw [Nat.le_div_iff_mul_le hk_pos]
              have hdiv := Nat.div_mul_le_self (2 * R₁) k
              calc 2 * (2 * R₁ / k) * k = 2 * ((2 * R₁ / k) * k) := by ring
                _ ≤ 2 * (2 * R₁) := Nat.mul_le_mul_left 2 hdiv
                _ = 4 * R₁ := by ring
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
        have hsub : U.filter (fun m => proj m = bd) ⊆
            (U.filter (fun m => proj m = bd ∧ m.1.1 * m.2.2 - m.1.2 * m.2.1 = 1)) ∪
            (U.filter (fun m => proj m = bd ∧ m.1.1 * m.2.2 - m.1.2 * m.2.1 = -1)) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_union] at hm ⊢
          have hdet1 : (m.1.1 * m.2.2 - m.1.2 * m.2.1).natAbs = 1 := (Finset.mem_filter.mp hm.1).2
          have hcases : m.1.1 * m.2.2 - m.1.2 * m.2.1 = 1 ∨
              m.1.1 * m.2.2 - m.1.2 * m.2.1 = -1 := by
            have : |m.1.1 * m.2.2 - m.1.2 * m.2.1| = 1 := by
              rw [← Int.natCast_natAbs, hdet1]; norm_num
            rcases abs_cases (m.1.1 * m.2.2 - m.1.2 * m.2.1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
              [left; right] <;> linarith
          rcases hcases with h | h
          · left; exact ⟨hm.1, hm.2, h⟩
          · right; exact ⟨hm.1, hm.2, h⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          (U.filter (fun m => proj m = bd ∧ m.1.1 * m.2.2 - m.1.2 * m.2.1 = 1))
          (U.filter (fun m => proj m = bd ∧ m.1.1 * m.2.2 - m.1.2 * m.2.1 = -1))
        have h3 := hper_sign 1 (Or.inl rfl)
        have h4 := hper_sign (-1) (Or.inr rfl)
        omega
      -- Group (beta, delta) by k = max(|beta|, |delta|) in Icc 1 R2
      calc ∑ bd ∈ (B₂ ×ˢ B₂).filter (fun bd => 1 ≤ max bd.1.natAbs bd.2.natAbs),
              ∑ _m ∈ U.filter (fun m => proj m = bd), 1
          ≤ ∑ bd ∈ (B₂ ×ˢ B₂).filter (fun bd => 1 ≤ max bd.1.natAbs bd.2.natAbs),
              2 * (4 * R₁ / max bd.1.natAbs bd.2.natAbs + 1) := Finset.sum_le_sum hfiber_le
        _ = ∑ k ∈ Finset.Icc 1 R₂,
              ∑ bd ∈ ((B₂ ×ˢ B₂).filter (fun bd => 1 ≤ max bd.1.natAbs bd.2.natAbs)).filter
                (fun bd => max bd.1.natAbs bd.2.natAbs = k),
                2 * (4 * R₁ / max bd.1.natAbs bd.2.natAbs + 1) := by
            symm
            apply Finset.sum_fiberwise_of_maps_to
            intro bd hbd
            simp only [Finset.mem_filter, Finset.mem_product, B₂, Finset.mem_Icc] at hbd ⊢
            exact ⟨hbd.2, max_le (by omega) (by omega)⟩
        _ ≤ ∑ k ∈ Finset.Icc 1 R₂, 120 * R₁ := by
            apply Finset.sum_le_sum; intro k hk
            simp only [Finset.mem_Icc] at hk
            have hconst : ∀ bd ∈ ((B₂ ×ˢ B₂).filter (fun bd => 1 ≤ max bd.1.natAbs bd.2.natAbs)).filter
                (fun bd => max bd.1.natAbs bd.2.natAbs = k),
                2 * (4 * R₁ / max bd.1.natAbs bd.2.natAbs + 1) = 2 * (4 * R₁ / k + 1) := by
              intro bd hbd; rw [(Finset.mem_filter.mp hbd).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
            -- Count bd with max(|b|, |d|) = k: at most 12 * k
            have hshell : (((B₂ ×ˢ B₂).filter (fun bd => 1 ≤ max bd.1.natAbs bd.2.natAbs)).filter
                (fun bd => max bd.1.natAbs bd.2.natAbs = k)).card ≤ 12 * k := by
              set Bk : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
              set S1 := ({(k : ℤ), -(k : ℤ)} : Finset ℤ) ×ˢ Bk
              set S2 := Bk ×ˢ ({(k : ℤ), -(k : ℤ)} : Finset ℤ)
              have hsub : ((B₂ ×ˢ B₂).filter (fun bd => 1 ≤ max bd.1.natAbs bd.2.natAbs)).filter
                  (fun bd => max bd.1.natAbs bd.2.natAbs = k) ⊆ S1 ∪ S2 := by
                intro bd hbd
                simp only [Finset.mem_filter, Finset.mem_union, S1, S2, Finset.mem_product,
                  Finset.mem_insert, Finset.mem_singleton, Bk, Finset.mem_Icc] at hbd ⊢
                have hmax := hbd.2
                have hb_le : bd.1.natAbs ≤ k := by omega
                have hd_le : bd.2.natAbs ≤ k := by omega
                rcases max_choice bd.1.natAbs bd.2.natAbs with hm | hm
                · left
                  have hbk : bd.1.natAbs = k := hm ▸ hmax
                  exact ⟨by omega, by omega, by omega⟩
                · right
                  have hdk : bd.2.natAbs = k := hm ▸ hmax
                  exact ⟨⟨by omega, by omega⟩, by omega⟩
              have h1 := Finset.card_le_card hsub
              have h2 := Finset.card_union_le S1 S2
              have hBk : Bk.card = 2 * k + 1 := by dsimp only [Bk]; rw [Int.card_Icc]; omega
              have hpair : ({(k : ℤ), -(k : ℤ)} : Finset ℤ).card ≤ 2 := Finset.card_le_two
              have hS1 : S1.card ≤ 2 * (2 * k + 1) := by
                dsimp only [S1]; rw [Finset.card_product, hBk]; exact Nat.mul_le_mul_right _ hpair
              have hS2 : S2.card ≤ (2 * k + 1) * 2 := by
                dsimp only [S2]; rw [Finset.card_product, hBk]; exact Nat.mul_le_mul_left _ hpair
              omega
            calc _ ≤ (12 * k) * (2 * (4 * R₁ / k + 1)) := Nat.mul_le_mul_right _ hshell
              _ = 24 * (k * (4 * R₁ / k) + k) := by ring
              _ ≤ 24 * (4 * R₁ + R₁) := by
                  have hdiv : k * (4 * R₁ / k) ≤ 4 * R₁ := Nat.mul_div_le (4 * R₁) k
                  have hkR1 : k ≤ R₁ := hk.2.trans hR2_le_R1
                  omega
              _ = 120 * R₁ := by ring
        _ = (Finset.Icc 1 R₂).card * (120 * R₁) := by rw [Finset.sum_const, smul_eq_mul]
        _ = 120 * R₁ * R₂ := by rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]; ring
  calc gaussPairMult M q lam = S.card := rfl
    _ ≤ U.card := hS_le_U
    _ ≤ 120 * R₁ * R₂ := hU_le
    _ = 120 * (R₁ * R₂) := by ring
    _ ≤ 120 * (8 * M / q) := Nat.mul_le_mul_left 120 hR1R2_le
    _ ≤ (120 * (8 * M)) / q := Nat.mul_div_le_mul_div_assoc 120 (8 * M) q
    _ = 960 * M / q := by rw [show 120 * (8 * M) = 960 * M by ring]

/-- L2 norm of gaussPairMult M q lam over all q in [1, 2*M] and lam < q. -/
theorem sum_sq_gaussPairMult_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam ∈ Finset.range q,
      (gaussPairMult M q lam : ℝ) ^ 2) ≤
      172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) := by
  have hper_q : ∀ q ∈ Finset.Icc 1 (2 * M),
      (∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2) ≤
        172800 * (M : ℝ) ^ 2 * (1 / (q : ℝ)) := by
    intro q hq
    simp only [Finset.mem_Icc] at hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hmax : ∀ lam ∈ Finset.range q,
        (gaussPairMult M q lam : ℝ) ^ 2 ≤ (960 * (M : ℝ) / (q : ℝ)) * (gaussPairMult M q lam : ℝ) := by
      intro lam _
      have h1 : (gaussPairMult M q lam : ℝ) ≤ 960 * (M : ℝ) / (q : ℝ) := by
        have hnat := gaussPairMult_le (lam := lam) hM hq.1
        have hcast : (gaussPairMult M q lam : ℝ) ≤ ((960 * M / q : ℕ) : ℝ) := by exact_mod_cast hnat
        have hdiv : ((960 * M / q : ℕ) : ℝ) ≤ (960 * (M : ℝ)) / (q : ℝ) := by
          rw [le_div_iff₀ hq_pos]
          exact_mod_cast Nat.div_mul_le_self (960 * M) q
        exact hcast.trans hdiv
      rw [sq]
      exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    have hsum_le : (∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ)) ≤ 180 * (M : ℝ) := by
      exact_mod_cast sum_gaussPairMult_fixed_q_le hM hq.1
    calc ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2
        ≤ ∑ lam ∈ Finset.range q, (960 * (M : ℝ) / (q : ℝ)) * (gaussPairMult M q lam : ℝ) :=
          Finset.sum_le_sum hmax
      _ = (960 * (M : ℝ) / (q : ℝ)) * ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ (960 * (M : ℝ) / (q : ℝ)) * (180 * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 172800 * (M : ℝ) ^ 2 * (1 / (q : ℝ)) := by ring
  calc ∑ q ∈ Finset.Icc 1 (2 * M), ∑ lam ∈ Finset.range q, (gaussPairMult M q lam : ℝ) ^ 2
      ≤ ∑ q ∈ Finset.Icc 1 (2 * M), 172800 * (M : ℝ) ^ 2 * (1 / (q : ℝ)) :=
        Finset.sum_le_sum hper_q
    _ = 172800 * (M : ℝ) ^ 2 * ∑ q ∈ Finset.Icc 1 (2 * M), (1 : ℝ) / (q : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ 172800 * (M : ℝ) ^ 2 * (Real.log ((2 * M : ℕ) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_log_add_one (D := 2 * M) (by omega)) (by positivity)

/-- Number of solutions u in [0, q) coprime to q of u^2 = lam (mod q) is at most 2 * tau(q). -/
lemma sq_roots_mod_count_le (q lam : ℕ) (hq : 1 ≤ q) :
    ((Finset.range q).filter (fun u => Nat.Coprime u q ∧ u ^ 2 % q = lam % q)).card ≤
      2 * (Nat.divisors q).card := by
  set S := (Finset.range q).filter (fun u => Nat.Coprime u q ∧ u ^ 2 % q = lam % q)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨u₀, hu₀⟩
    have hu₀' := Finset.mem_filter.mp hu₀
    have hq_pos : 0 < q := by omega
    haveI : NeZero q := ⟨hq_pos.ne'⟩
    -- Biject S into kernel K = { v in range q : Coprime v q ∧ v^2 % q = 1 % q } via v = u * u0^{-1}
    set K := (Finset.range q).filter (fun v => Nat.Coprime v q ∧ v ^ 2 % q = 1 % q)
    have hS_le_K : S.card ≤ K.card := by
      have hu₀_unit : IsUnit (u₀ : ZMod q) := (ZMod.isUnit_iff_coprime u₀ q).mpr hu₀'.2.1
      set u₀_inv : ZMod q := ((hu₀_unit.unit⁻¹ : (ZMod q)ˣ) : ZMod q)
      let f : ℕ → ℕ := fun u => ((u : ZMod q) * u₀_inv).val
      have hf_mem : ∀ u ∈ S, f u ∈ K := by
        intro u hu
        have hu' := Finset.mem_filter.mp hu
        simp only [K, Finset.mem_filter, Finset.mem_range, f]
        refine ⟨ZMod.val_lt _, ?_, ?_⟩
        · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
          exact ((ZMod.isUnit_iff_coprime u q).mpr hu'.2.1).mul (Units.isUnit _)
        · have hz : (((((u : ZMod q) * u₀_inv).val : ℕ) : ZMod q) ^ 2) = (1 : ZMod q) := by
            rw [ZMod.natCast_zmod_val, mul_pow]
            have hsq : (u : ZMod q) ^ 2 = (u₀ : ZMod q) ^ 2 := by
              have h1 : ((u ^ 2 : ℕ) : ZMod q) = ((lam : ℕ) : ZMod q) :=
                (ZMod.natCast_eq_natCast_iff' (u ^ 2) lam q).mpr hu'.2.2
              have h2 : ((u₀ ^ 2 : ℕ) : ZMod q) = ((lam : ℕ) : ZMod q) :=
                (ZMod.natCast_eq_natCast_iff' (u₀ ^ 2) lam q).mpr hu₀'.2.2
              push_cast at h1 h2; exact h1.trans h2.symm
            rw [hsq, ← mul_pow]
            have hinv : (u₀ : ZMod q) * u₀_inv = 1 := by
              change (hu₀_unit.unit : ZMod q) * ((hu₀_unit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1
              exact Units.mul_inv hu₀_unit.unit
            rw [hinv, one_pow]
          have hz' : ((((u : ZMod q) * u₀_inv).val ^ 2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
            push_cast; exact hz
          exact (ZMod.natCast_eq_natCast_iff' _ 1 q).mp hz'
      have hf_inj : Set.InjOn f (S : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hu₁' := Finset.mem_filter.mp hu₁
        have hu₂' := Finset.mem_filter.mp hu₂
        have hz : ((u₁ : ZMod q) * u₀_inv) = ((u₂ : ZMod q) * u₀_inv) := by
          rw [← ZMod.natCast_zmod_val ((u₁ : ZMod q) * u₀_inv),
            ← ZMod.natCast_zmod_val ((u₂ : ZMod q) * u₀_inv)]
          exact congrArg (fun n : ℕ => (n : ZMod q)) heq
        have hmul := congrArg (fun x : ZMod q => x * (u₀ : ZMod q)) hz
        have hinv : u₀_inv * (u₀ : ZMod q) = 1 := by
          change ((hu₀_unit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (hu₀_unit.unit : ZMod q) = 1
          exact Units.inv_mul hu₀_unit.unit
        have hmul' : (u₁ : ZMod q) * (u₀_inv * (u₀ : ZMod q)) =
            (u₂ : ZMod q) * (u₀_inv * (u₀ : ZMod q)) := by
          simpa [mul_assoc] using hmul
        rw [hinv, mul_one, mul_one] at hmul'
        have hval := congrArg ZMod.val hmul'
        rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₁'.1),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hu₂'.1)] at hval
        exact hval
      exact Finset.card_le_card_of_injOn f hf_mem hf_inj
    -- Bound K.card <= 2 * (Nat.divisors q).card
    have hK_le : K.card ≤ 2 * (Nat.divisors q).card := by
      by_cases hq1 : q = 1
      · subst hq1
        have h1 : K.card ≤ (Finset.range 1).card := Finset.card_filter_le _ _
        simp only [Finset.card_range, Nat.divisors_one, Finset.card_singleton] at h1 ⊢
        omega
      · have hq2 : 2 ≤ q := by omega
        -- Map v in K to d = gcd(q, v - 1) in Nat.divisors q
        let g : ℕ → ℕ := fun v => Nat.gcd q (v - 1)
        have hg_mem : ∀ v ∈ K, g v ∈ Nat.divisors q := by
          intro v _
          exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left q (v - 1), by omega⟩
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hg_mem]
        calc ∑ d ∈ Nat.divisors q, ∑ _v ∈ K.filter (fun v => g v = d), 1
            ≤ ∑ _d ∈ Nat.divisors q, 2 := by
              apply Finset.sum_le_sum; intro d hd
              rw [← Finset.card_eq_sum_ones]
              set F := K.filter (fun v => g v = d)
              by_cases hFne : F.Nonempty
              · rcases hFne with ⟨v₀, hv₀⟩
                have hv₀' := Finset.mem_filter.mp hv₀
                have hv₀_k := Finset.mem_filter.mp hv₀'.1
                have hv₀_pos : 1 ≤ v₀ := by
                  by_contra h0
                  have hv0 : v₀ = 0 := by omega
                  rw [hv0] at hv₀_k
                  have h1 : 0 = 1 % q := by simpa using hv₀_k.2.2
                  rw [Nat.mod_eq_of_lt hq2] at h1; omega
                have hd_dvd_q : d ∣ q := (Nat.mem_divisors.mp hd).1
                have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_q (by omega)
                -- For any v in F: d | (v - 1) and (q / d) | (v + 1)
                have hdiv_prop : ∀ v ∈ F, d ∣ (v - 1) ∧ (q / d) ∣ (v + 1) ∧ 1 ≤ v := by
                  intro v hv
                  have hv' := Finset.mem_filter.mp hv
                  have hv_k := Finset.mem_filter.mp hv'.1
                  have hv_pos : 1 ≤ v := by
                    by_contra h0
                    have hv0 : v = 0 := by omega
                    rw [hv0] at hv_k
                    have h1 : 0 = 1 % q := by simpa using hv_k.2.2
                    rw [Nat.mod_eq_of_lt hq2] at h1; omega
                  have hd1 : d ∣ (v - 1) := hv'.2 ▸ Nat.gcd_dvd_right q (v - 1)
                  have hq_dvd_prod : q ∣ (v - 1) * (v + 1) := by
                    have hsq : v ^ 2 % q = 1 := by
                      rw [hv_k.2.2, Nat.mod_eq_of_lt hq2]
                    have hv_sq : 1 ≤ v ^ 2 := by nlinarith
                    have heq : (v - 1) * (v + 1) = v ^ 2 - 1 := by
                      zify [hv_pos, hv_sq]; ring
                    rw [heq]
                    refine ⟨v ^ 2 / q, ?_⟩
                    have hdm := Nat.div_add_mod (v ^ 2) q
                    omega
                  have hcop_div : Nat.Coprime (q / d) ((v - 1) / d) := by
                    have hgcd_eq : Nat.gcd q (v - 1) = d := hv'.2
                    exact Nat.coprime_div_gcd_div_gcd (by omega : 0 < Nat.gcd q (v - 1)) |>
                      fun h => hgcd_eq ▸ h
                  have hqd_dvd : (q / d) ∣ ((v - 1) / d) * (v + 1) := by
                    have h1 : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd_q
                    have h2 : d * ((v - 1) / d) = v - 1 := Nat.mul_div_cancel' hd1
                    rw [← h1, ← h2, mul_assoc] at hq_dvd_prod
                    exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < d)).mp hq_dvd_prod
                  exact ⟨hd1, hcop_div.dvd_of_dvd_mul_left hqd_dvd, hv_pos⟩
                -- gcd(d, q/d) divides 2, so 2 * lcm(d, q/d) >= q
                have hgcd_le2 : Nat.gcd d (q / d) ≤ 2 := by
                  have hp0 := hdiv_prop v₀ hv₀
                  have h1 : Nat.gcd d (q / d) ∣ (v₀ - 1) :=
                    dvd_trans (Nat.gcd_dvd_left d (q / d)) hp0.1
                  have h2 : Nat.gcd d (q / d) ∣ (v₀ + 1) :=
                    dvd_trans (Nat.gcd_dvd_right d (q / d)) hp0.2.1
                  have hsub : Nat.gcd d (q / d) ∣ ((v₀ + 1) - (v₀ - 1)) := Nat.dvd_sub h2 h1
                  have htwo : (v₀ + 1) - (v₀ - 1) = 2 := by omega
                  rw [htwo] at hsub
                  exact Nat.le_of_dvd (by omega) hsub
                set L : ℕ := Nat.lcm d (q / d)
                have h2L_ge : q ≤ 2 * L := by
                  have hgl : Nat.gcd d (q / d) * L = d * (q / d) := Nat.gcd_mul_lcm d (q / d)
                  rw [Nat.mul_div_cancel' hd_dvd_q] at hgl
                  nlinarith
                -- Any v in F satisfies L | |v - v0| and v < q <= 2 * L, so v in {v0, v0 + L, v0 - L}
                -- Actually since v < q <= 2 * L: if v >= v0, v - v0 in {0, L}; if v < v0, v0 - v = L
                -- Even simpler: v / L in {0, 1} determines v uniquely since v % L = v0 % L!
                have hmod_eq : ∀ v ∈ F, v % L = v₀ % L := by
                  intro v hv
                  have hp := hdiv_prop v hv
                  have hp0 := hdiv_prop v₀ hv₀
                  have hdiff_d : (d : ℤ) ∣ ((v : ℤ) - (v₀ : ℤ)) := by
                    have h1 : (d : ℤ) ∣ ((v : ℤ) - 1) := by
                      have := Int.natCast_dvd_natCast.mpr hp.1
                      have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
                      rwa [hv1] at this
                    have h2 : (d : ℤ) ∣ ((v₀ : ℤ) - 1) := by
                      have := Int.natCast_dvd_natCast.mpr hp0.1
                      have hv1 : ((v₀ - 1 : ℕ) : ℤ) = (v₀ : ℤ) - 1 := by omega
                      rwa [hv1] at this
                    convert dvd_sub h1 h2 using 1; ring
                  have hdiff_qd : ((q / d : ℕ) : ℤ) ∣ ((v : ℤ) - (v₀ : ℤ)) := by
                    have h1 : ((q / d : ℕ) : ℤ) ∣ ((v : ℤ) + 1) := by
                      exact_mod_cast hp.2.1
                    have h2 : ((q / d : ℕ) : ℤ) ∣ ((v₀ : ℤ) + 1) := by
                      exact_mod_cast hp0.2.1
                    convert dvd_sub h1 h2 using 1; ring
                  have hdiff_L : L ∣ ((v : ℤ) - (v₀ : ℤ)).natAbs := by
                    apply Nat.lcm_dvd
                    · exact Int.natCast_dvd.mp hdiff_d
                    · exact Int.natCast_dvd.mp hdiff_qd
                  have hL_dvd_int : (L : ℤ) ∣ ((v : ℤ) - (v₀ : ℤ)) :=
                    Int.natCast_dvd.mpr hdiff_L
                  have hmodz : (v : ℤ) % (L : ℤ) = (v₀ : ℤ) % (L : ℤ) :=
                    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hL_dvd_int)
                  exact_mod_cast hmodz
                have hcard_F : F.card ≤ 2 := by
                  let qmap : ℕ → ℕ := fun v => v / L
                  have hq_mem : ∀ v ∈ F, qmap v ∈ Finset.range 2 := by
                    intro v hv
                    have hv_lt : v < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
                    simp only [Finset.mem_range, qmap]
                    have hL_pos : 0 < L := by omega
                    exact (Nat.div_lt_iff_lt_mul hL_pos).mpr (by omega)
                  have hq_inj : Set.InjOn qmap (F : Set ℕ) := by
                    intro v₁ hv₁ v₂ hv₂ heq
                    have hm1 := hmod_eq v₁ hv₁
                    have hm2 := hmod_eq v₂ hv₂
                    dsimp only [qmap] at heq
                    rw [← Nat.div_add_mod v₁ L, ← Nat.div_add_mod v₂ L, heq, hm1, hm2]
                  calc F.card ≤ (Finset.range 2).card := Finset.card_le_card_of_injOn qmap hq_mem hq_inj
                    _ = 2 := by simp
                exact hcard_F
              · rw [Finset.not_nonempty_iff_eq_empty.mp hFne, Finset.card_empty]; omega
          _ = 2 * (Nat.divisors q).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact hS_le_K.trans hK_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
