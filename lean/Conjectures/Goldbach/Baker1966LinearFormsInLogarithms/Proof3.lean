import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof1
import Conjectures.Goldbach.Baker1966LinearFormsInLogarithms.Proof2

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/ApproxSchwarzNat.lean
   Grouped dependencies and retained only relevant source text.
-/

open Metric Polynomial Finset

namespace Matveev

def natGap (r r' : ℕ) : ℕ := if r' < r then r - r' else r' - r

lemma natGap_cast (r r' : ℕ) : ‖(r : ℂ) - r'‖ = (natGap r r' : ℝ) := by
  have : (r : ℂ) - r' = (((r : ℝ) - r' : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, natGap]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)), Nat.cast_sub h.le]
  · have h' : r ≤ r' := Nat.le_of_not_lt h
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h')), Nat.cast_sub h']
    ring

lemma prod_natGap_eq {R₀ r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ R₀) :
    ∏ r' ∈ (Icc 1 R₀).erase r, natGap r r' = (r - 1).factorial * (R₀ - r).factorial := by
  have hsplit : (Icc 1 R₀).erase r = Ico 1 r ∪ Ioc r R₀ := by
    ext x; simp only [mem_erase, mem_Icc, mem_union, mem_Ico, mem_Ioc]; omega
  have hdisj : Disjoint (Ico 1 r) (Ioc r R₀) := by
    rw [disjoint_left]; intro x hx hx'; simp only [mem_Ico, mem_Ioc] at hx hx'; omega
  rw [hsplit, prod_union hdisj]
  have h1 : ∏ x ∈ Ico 1 r, natGap r x = (r - 1).factorial := by
    have e : ∏ x ∈ Ico 1 r, natGap r x = ∏ x ∈ Ico 1 r, (r - x) :=
      prod_congr rfl fun x hx ↦ by
        simp only [mem_Ico] at hx
        simp [natGap, hx.2]
    have hrefl := prod_range_reflect (fun j ↦ j + 1) (r - 1)
    rw [prod_range_add_one_eq_factorial] at hrefl
    rw [e, prod_Ico_eq_prod_range, ← hrefl]
    refine prod_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    omega
  have h2 : ∏ x ∈ Ioc r R₀, natGap r x = (R₀ - r).factorial := by
    have e : ∏ x ∈ Ioc r R₀, natGap r x = ∏ x ∈ Ioc r R₀, (x - r) :=
      prod_congr rfl fun x hx ↦ by
        simp only [mem_Ioc] at hx
        simp [natGap, show ¬ x < r by omega]
    have hI : Ioc r R₀ = Ico (r + 1) (R₀ + 1) := by
      ext x; simp only [mem_Ioc, mem_Ico]; omega
    rw [e, hI, prod_Ico_eq_prod_range, show R₀ + 1 - (r + 1) = R₀ - r by omega,
      ← prod_range_add_one_eq_factorial]
    refine prod_congr rfl fun k _ ↦ ?_
    omega
  rw [h1, h2]

lemma factorial_le_two_pow_mul {R₀ r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ R₀) :
    (R₀ - 1).factorial ≤ 2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ R₀ - 1 by omega)
  rw [show R₀ - 1 - (r - 1) = R₀ - r by omega] at h
  calc (R₀ - 1).factorial = (R₀ - 1).choose (r - 1) * ((r - 1).factorial * (R₀ - r).factorial) := by
        rw [← h]; ring
    _ ≤ 2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

noncomputable def natPoints (R₀ : ℕ) : Finset ℂ := (Icc 1 R₀).image fun r : ℕ ↦ (r : ℂ)

lemma card_natPoints (R₀ : ℕ) : (natPoints R₀).card = R₀ := by
  rw [natPoints, card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]

lemma separated_natPoints' (R₀ : ℕ) : Separated (natPoints R₀) := by
  intro a ha b hb hab
  obtain ⟨r₁, -, rfl⟩ := mem_image.mp ha
  obtain ⟨r₂, -, rfl⟩ := mem_image.mp hb
  have hne : (r₁ : ℤ) - r₂ ≠ 0 := by
    intro h; apply hab; congr 1; omega
  have : ((r₁ : ℂ) - r₂) = (((r₁ : ℤ) - r₂ : ℤ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hne

lemma hermiteGBound_natPoints_le (R₀ s : ℕ) {a : ℂ} (ha : a ∈ natPoints R₀) :
    hermiteGBound (natPoints R₀) s a ≤ ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s := by
  classical
  obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
  rw [mem_Icc] at hr
  have herase : (natPoints R₀).erase (r : ℂ) = ((Icc 1 R₀).erase r).image fun r : ℕ ↦ (r : ℂ) := by
    rw [natPoints, image_erase Nat.cast_injective]
  rw [hermiteGBound, herase, prod_image fun x _ y _ h ↦ Nat.cast_injective h, prod_pow]
  refine pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ by positivity) ?_ _
  simp only [natGap_cast]
  rw [prod_div_distrib, prod_const, card_erase_of_mem (by simp; omega), Nat.card_Icc,
    Nat.add_sub_cancel, ← Nat.cast_prod, prod_natGap_eq hr.1 hr.2]
  have hfac := factorial_le_two_pow_mul hr.1 hr.2
  have hpos : (0 : ℝ) < ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by positivity
  have hfac' : ((R₀ - 1).factorial : ℝ) ≤
      2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by
    exact_mod_cast hfac
  rw [div_le_div_iff₀ hpos (by positivity)]
  calc (2 : ℝ) ^ (R₀ - 1) * ((R₀ - 1).factorial : ℝ)
      ≤ 2 ^ (R₀ - 1) * (2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ)) := by gcongr
    _ = (4 : ℝ) ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

theorem norm_le_of_approx_zeros_nat {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R₀ s : ℕ}
    (hR₀ : 1 ≤ R₀) {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ)
    (hρR : 3 * ρ < R) (hR : 1 ≤ R) (hM : 1 ≤ M)
    (hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m < s, ‖iteratedDeriv m f r‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s) *
        (2 * ρ / (R - ρ)) ^ (R₀ * s) +
      ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s := by
  set Z := natPoints R₀
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ := fun a ha ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hr
    rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  have hsm : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε := fun a ha m hm ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hr
    exact hsmall r hr.1 hr.2 m hm
  have h := norm_le_of_approx_zeros_of hf (separated_natPoints' R₀) hε hρ hρR hR hM hZ
    (hermiteGBound Z s) (fun a _ ↦ hermiteGBound_nonneg Z s a)
    (fun a ha z hz ↦ norm_hermiteG_le_sharp (separated_natPoints' R₀) ha hz) hsm hbound hw
  rw [card_natPoints] at h

  set E₁ := ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) * ∑ a ∈ Z, hermiteGBound Z s a
  set E₂ := ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s
  have hfact : (0 : ℝ) < ((R₀ - 1).factorial : ℝ) ^ s := by positivity
  have hsum : ∑ a ∈ Z, hermiteGBound Z s a ≤
      R₀ * ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s := by
    calc ∑ a ∈ Z, hermiteGBound Z s a ≤ ∑ _a ∈ Z, ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s :=
          sum_le_sum fun a ha ↦ hermiteGBound_natPoints_le R₀ s ha
      _ = _ := by rw [sum_const, card_natPoints, nsmul_eq_mul]
  have hE : E₁ ≤ E₂ := by
    have hpre : 0 ≤ ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) := by positivity
    calc E₁ ≤ ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) *
          (R₀ * ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s) :=
          mul_le_mul_of_nonneg_left hsum hpre
      _ = E₂ := by
          have e1 : (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) * ((4 : ℝ) ^ (R₀ - 1)) ^ s =
              (8 * R) ^ (s * R₀) := by
            obtain ⟨n, hn⟩ : ∃ n, R₀ = n + 1 := ⟨R₀ - 1, by omega⟩
            rw [hn, Nat.add_sub_cancel, ← pow_mul, mul_comm n s, mul_assoc, ← mul_pow,
              show (2 * R * 4 : ℝ) = 8 * R by ring, ← pow_add, Nat.mul_succ, add_comm]
          rw [div_pow,
            show E₂ = ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s from rfl,
            ← e1]
          field_simp
  have hq : 0 ≤ (2 * ρ / (R - ρ)) ^ (R₀ * s) := pow_nonneg (div_nonneg (by linarith)
    (by linarith)) _
  calc ‖f w‖ ≤ (M + E₁) * (2 * ρ / (R - ρ)) ^ (R₀ * s) + E₁ := h
    _ ≤ (M + E₂) * (2 * ρ / (R - ρ)) ^ (R₀ * s) + E₂ := by gcongr

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/ExtrapCh3.lean
   Grouped dependencies and retained only relevant source text.
-/

open Metric Finset

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N)

def ProxVanish (La L h : ℕ) (p : Idx3 N → ℤ) (R T : ℕ) : Prop :=
  ∀ l m₀ (m : Fin N → ℕ), 1 ≤ l → l ≤ R → m₀ + ∑ r, m r ≤ T →
    A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l = 0

variable {A}

lemma ProxVanish.mono {La L h : ℕ} {p : Idx3 N → ℤ} {R T R' T' : ℕ}
    (hv : A.ProxVanish La L h p R T) (hR : R' ≤ R) (hT : T' ≤ T) :
    A.ProxVanish La L h p R' T' :=
  fun l m₀ m h1 h2 hm ↦ hv l m₀ m h1 (h2.trans hR) (hm.trans hT)

lemma separated_natPoints (R₀ : ℕ) :
    Matveev.Separated ((Icc 1 R₀).image fun r : ℕ ↦ (r : ℂ)) := by
  intro a ha b hb hab
  obtain ⟨r₁, -, rfl⟩ := mem_image.mp ha
  obtain ⟨r₂, -, rfl⟩ := mem_image.mp hb
  have hne : (r₁ : ℤ) - r₂ ≠ 0 := by
    intro h; apply hab; congr 1; omega
  have : ((r₁ : ℂ) - r₂) = (((r₁ : ℤ) - r₂ : ℤ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hne

variable {σ : K →+* ℂ} {ℓ : Fin N → ℂ}

theorem proxVanish_step {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ R₁ T T' s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hs : s + T' ≤ T) (hR₀ : 1 ≤ R₀) {ρ R M ε : ℝ}
    (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R)
    (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    (hlower : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' →
      A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0 →
      (M + ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s) *
          (2 * ρ / (R - ρ)) ^ (R₀ * s) +
        ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s + ε <
        ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖) :
    A.ProxVanish La L h p R₁ T' := by
  classical
  intro l m₀ m hl1 hlR₁ hm
  rcases le_or_gt l R₀ with hlR₀ | hlR₀
  · exact hvan l m₀ m hl1 hlR₀ (by omega)
  by_contra hne
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3

  have hsmall0 : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m₀' (m' : Fin N → ℕ), m₀' + ∑ i, m' i ≤ T →
      ‖f m₀' m' r‖ ≤ ε := by
    intro r hr1 hrR m₀' m' hm'
    have h := herr r (by omega) m₀' m' hm'
    rwa [hvan r m₀' m' hr1 hrR hm', map_zero, mul_zero, sub_zero] at h
  have hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ k < s,
      ‖iteratedDeriv k (f m₀ m) r‖ ≤ ((N : ℝ) + 1) ^ s * ε := by
    intro r hr1 hrR k hk
    have h := (A.toData σ ℓ).norm_iteratedDeriv_fG_le (box3 N La L) (fun i ↦ (p i : ℂ))
      (F3 ℂ h) lam3 (z := r) (T := T) (ε := ε) (hsmall0 r hr1 hrR) k m₀ m (by omega)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hk.le
  have hlρ : ‖(l : ℂ)‖ ≤ ρ := by
    rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hlR₁).trans hR₁ρ
  have hfl := norm_le_of_approx_zeros_nat ((A.toData σ ℓ).differentiable_fG _ _ _ _ m₀ m)
    (s := s) hR₀ (mul_nonneg (by positivity) hε) hρ hR₀ρ hρR hR1 hM hsmall (hbound m₀ m hm) hlρ
  have herrl := herr l hlR₁ m₀ m (by omega)
  have hlow := hlower l hlR₀ hlR₁ m₀ m hm hne
  have htri : ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤
      ‖f m₀ m l‖ + ε := by
    rw [← norm_mul]
    have := norm_sub_norm_le ((∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l))
      (f m₀ m l)
    rw [norm_sub_rev] at this
    linarith
  linarith

lemma F3_map [CharZero K] (σ : K →+* ℂ) (h : ℕ) :
    (fun i : Idx3 N ↦ (F3 K h i).map σ) = F3 ℂ h := by
  funext i
  exact map_bakerF σ h i.1 (i.2.1 + 1)

theorem norm_fG_box3_sub_proxy_le [CharZero K] {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} {B P δ' : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (p : Idx3 N → ℤ)
    (hp : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (l : ℕ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hsmall : (l : ℝ) * L * δ' ≤ 1) {Wb : ℝ}
    (hW : ∀ i ∈ box3 N La L, ‖(A.toData σ ℓ).W (0, lam3 i)‖ ≤ Wb) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤
      (box3 N La L).card * (P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈(l : ℝ)⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
        Real.exp (l * Wb)) * (2 * Real.exp 1 * (l * L * δ'))) := by
  set Λ' := (σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn
  set St : ℝ := (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
    2 ^ ((⌈(l : ℝ)⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
    Real.exp (l * Wb) with hSt
  have hδ0 : 0 ≤ δ' := (norm_nonneg _).trans hΛ
  have hz : ∀ i ∈ box3 N La L, ‖(l : ℂ) * (lam3 i).2 * Λ'‖ ≤ l * L * δ' := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, -, hlamn⟩ := mem_box.mp hi2
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    gcongr
    · exact_mod_cast hlamn
  have herr := norm_fG_natCast_sub_le (box3 N La L) p (F3 K h) lam3 hℓ hℓn m₀ m l
    (fun i hi ↦ (hz i hi).trans hsmall)
  rw [F3_map σ h] at herr
  refine herr.trans ?_
  have hterm : ∀ i ∈ box3 N La L,
      ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l)‖ *
      (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖) ≤ P * St * (2 * Real.exp 1 * (l * L * δ')) := by
    intro i hi
    have hT := termG_natCast_eq (F3 K h) lam3 hℓ hℓn i m₀ m l
    rw [F3_map σ h] at hT

    have hX : (∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l) =
        (A.toData σ ℓ).termG (F3 ℂ h) lam3 i m₀ m l *
          Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ')) := by
      rw [hT, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    have hsize := (A.toData σ ℓ).norm_termG_box3_le_of (h := h) hB hβc hβ₀c hℓc hm
      (Nat.cast_nonneg l) (z := (l : ℂ)) (by rw [Complex.norm_natCast]) hi (hW i hi)
    have hexp : ‖Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ'))‖ ≤ Real.exp 1 :=
      (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
        rw [norm_neg]; exact (hz i hi).trans hsmall))
    have hpi : ‖(p i : ℂ)‖ ≤ P := by
      rw [Complex.norm_intCast]
      have := hp i hi
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    rw [hX, norm_mul]
    have hzi := hz i hi
    have hP0 : 0 ≤ P := (norm_nonneg _).trans hpi
    have hSt0 : 0 ≤ St := by positivity
    have hPS : 0 ≤ P * (St * Real.exp 1) := mul_nonneg hP0 (mul_nonneg hSt0 (Real.exp_pos 1).le)
    calc ‖(p i : ℂ)‖ * (‖(A.toData σ ℓ).termG (F3 ℂ h) lam3 i m₀ m l‖ *
          ‖Complex.exp (-((l : ℂ) * (lam3 i).2 * Λ'))‖) * (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖)
        ≤ P * (St * Real.exp 1) * (2 * (l * L * δ')) := by gcongr
      _ = P * St * (2 * Real.exp 1 * (l * L * δ')) := by ring
  calc ∑ i ∈ box3 N La L, ‖(p i : ℂ)‖ * ‖(∏ r, ℓ r ^ m r) * σ (A.τG (F3 K h) lam3 i m₀ m l)‖ *
        (2 * ‖(l : ℂ) * (lam3 i).2 * Λ'‖)
      ≤ ∑ _i ∈ box3 N La L, P * St * (2 * Real.exp 1 * (l * L * δ')) := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Matveev.Baker.AlgData

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/ValuesFrac.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial Finset

namespace Matveev.Baker

noncomputable def ξFrac {N : ℕ} {K' : Type*} [Field K'] (S : Finset (Idx3 N)) (p : Idx3 N → ℤ)
    (h k l : ℕ) (ω : Fin N → K') (ωn : K') : K' :=
  ∑ i ∈ S, (p i : K') * (F3 K' h i).eval ((l : K') / k) *
    ((∏ r, ω r ^ (l * (lam3 i).1 r)) * ωn ^ (l * (lam3 i).2))

lemma map_ξFrac {N : ℕ} {K' : Type*} [Field K'] [CharZero K'] (τ : K' →+* ℂ)
    (S : Finset (Idx3 N)) (p : Idx3 N → ℤ) (h k l : ℕ) (ω : Fin N → K') (ωn : K') :
    τ (ξFrac S p h k l ω ωn) = ξFrac S p h k l (fun r ↦ τ (ω r)) (τ ωn) := by
  unfold ξFrac
  rw [map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have hF : τ ((F3 K' h i).eval ((l : K') / k)) = (F3 ℂ h i).eval ((l : ℂ) / k) := by
    rw [← eval₂_hom, ← eval_map, F3, F3, map_bakerF, map_div₀, map_natCast, map_natCast]
  simp only [map_mul, map_intCast, map_prod, map_pow, hF]

namespace AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}
  {ℓn : ℂ}

lemma exp_frac_mul_W (lam' : (Fin N → ℕ) × ℕ) (k l : ℕ) :
    Complex.exp ((l : ℂ) / k * (A.toData σ ℓ).W (0, lam')) =
      ((∏ r, Complex.exp (ℓ r / k) ^ (l * lam'.1 r)) * Complex.exp (ℓn / k) ^ (l * lam'.2)) *
        Complex.exp ((l : ℂ) / k * lam'.2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) := by
  rw [W_eq_gen]
  have hα : ∀ r, Complex.exp (ℓ r / k) ^ (l * lam'.1 r) =
      Complex.exp ((l : ℂ) / k * (lam'.1 r * ℓ r)) := by
    intro r
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hαn : Complex.exp (ℓn / k) ^ (l * lam'.2) = Complex.exp ((l : ℂ) / k * (lam'.2 * ℓn)) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    ring_nf
  simp only [hα, hαn, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [← Finset.mul_sum]
  ring

theorem fG_frac_eq (S : Finset (Idx3 N)) (p : Idx3 N → ℤ) (h k l : ℕ) :
    (A.toData σ ℓ).fG S (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k) =
      ξFrac S p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) +
        ∑ i ∈ S, (p i : ℂ) * (F3 ℂ h i).eval ((l : ℂ) / k) *
          ((∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
            Complex.exp (ℓn / k) ^ (l * (lam3 i).2)) *
          (Complex.exp ((l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) -
            1) := by
  rw [Data.fG, ξFrac, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Data.termG, exp_frac_mul_W (ℓn := ℓn)]
  simp only [QP, Data.P, Pi.zero_apply, pow_zero, prod_const_one, mul_one]
  ring

theorem norm_fG_frac_sub_le {La L h k l : ℕ} (p : Idx3 N → ℤ) {P Bℓ δ' : ℝ}
    (hp : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ P) (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ')
    (hsmall : (l : ℝ) / k * L * δ' ≤ 1) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k) -
        ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ ≤
      (box3 N La L).card * (P * (2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
        Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ))) * (2 * ((l : ℝ) / k * L * δ'))) := by
  rw [fG_frac_eq (A := A) (σ := σ) (ℓ := ℓ) (ℓn := ℓn), add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  obtain ⟨hi0, hlr, hln⟩ := mem_box.mp hi2
  have hx0 : (0 : ℝ) ≤ (l : ℝ) / k := by positivity
  have hxn : ‖(l : ℂ) / k‖ = (l : ℝ) / k := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have hδ0 : 0 ≤ δ' := (norm_nonneg _).trans hΛ
  have hB0 : 0 ≤ Bℓ := (norm_nonneg _).trans hℓnB

  have hF : ‖(F3 ℂ h i).eval ((l : ℂ) / k)‖ ≤ 2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) := by
    have := norm_eval_QP_bakerF_le 0 ((l : ℂ) / k) h i.1 (i.2.1 + 1) 0 (C := 1) (R := (l : ℝ) / k)
      (norm_zero.trans_le zero_le_one) le_rfl hxn.le
    simp only [QP, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, zero_add,
      one_mul] at this
    refine this.trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_)
    exact Nat.mul_le_mul (by omega) (by omega)

  have hW : ‖(∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
      Complex.exp (ℓn / k) ^ (l * (lam3 i).2)‖ ≤ Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ)) := by
    have e : (∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
        Complex.exp (ℓn / k) ^ (l * (lam3 i).2) =
        Complex.exp ((l : ℂ) / k * (∑ r, ((lam3 i).1 r : ℂ) * ℓ r + (lam3 i).2 * ℓn)) := by
      have ex : (l : ℂ) / k * (∑ r, ((lam3 i).1 r : ℂ) * ℓ r + (lam3 i).2 * ℓn) =
          ∑ r, ((l * (lam3 i).1 r : ℕ) : ℂ) * (ℓ r / k) +
            ((l * (lam3 i).2 : ℕ) : ℂ) * (ℓn / k) := by
        push_cast
        rw [mul_add, Finset.mul_sum]
        congr 1
        · exact sum_congr rfl fun r _ ↦ by ring
        · ring
      rw [ex, Complex.exp_add, Complex.exp_sum]
      simp only [Complex.exp_nat_mul]
    rw [e]
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul, hxn]
    refine mul_le_mul_of_nonneg_left ?_ hx0
    have hs : ‖∑ r, ((lam3 i).1 r : ℂ) * ℓ r‖ ≤ N * (L * Bℓ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ r, ‖((lam3 i).1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * Bℓ := by
            refine sum_le_sum fun r _ ↦ ?_
            rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul (by exact_mod_cast hlr r) (hℓB r) (norm_nonneg _) (Nat.cast_nonneg _)
        _ = N * (L * Bℓ) := by simp
    have hn : ‖((lam3 i).2 : ℂ) * ℓn‖ ≤ L * Bℓ := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast hln) hℓnB (norm_nonneg _) (Nat.cast_nonneg _)
    calc ‖∑ r, ((lam3 i).1 r : ℂ) * ℓ r + ((lam3 i).2 : ℂ) * ℓn‖
        ≤ N * (L * Bℓ) + L * Bℓ := (norm_add_le _ _).trans (add_le_add hs hn)
      _ = (N + 1) * L * Bℓ := by ring

  have hz : ‖(l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)‖ ≤
      (l : ℝ) / k * L * δ' := by
    rw [norm_mul, norm_mul, hxn, Complex.norm_natCast]
    gcongr
    exact_mod_cast hln
  have hexp := Complex.norm_exp_sub_one_le (hz.trans hsmall)
  rw [norm_mul, norm_mul, norm_mul]
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hp i hi)
  calc ‖(p i : ℂ)‖ * ‖(F3 ℂ h i).eval ((l : ℂ) / k)‖ *
        ‖(∏ r, Complex.exp (ℓ r / k) ^ (l * (lam3 i).1 r)) *
          Complex.exp (ℓn / k) ^ (l * (lam3 i).2)‖ *
        ‖Complex.exp ((l : ℂ) / k * (lam3 i).2 * ((σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn)) - 1‖
      ≤ P * 2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
          Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ)) * (2 * ((l : ℝ) / k * L * δ')) := by
        gcongr
        · exact hp i hi
        · exact hexp.trans (by gcongr)
    _ = _ := by ring

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/BinomialDenom.lean
   Grouped dependencies and retained only relevant source text.
-/

open Finset Polynomial

namespace Matveev

theorem dvd_prod_arith {Q k h : ℕ} (l c : ℕ) (hQ : Q ∣ h.factorial) (hQk : Nat.Coprime k Q) :
    Q ∣ ∏ i ∈ range h, (l + (c + i) * k) := by
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    exact Nat.factorial_ne_zero h (Nat.eq_zero_of_zero_dvd hQ)
  obtain ⟨y, -, hy⟩ := Nat.exists_mul_mod_eq_of_coprime l hQk hQ0
  have e1 : (∏ i ∈ range h, (l + (c + i) * k)) % Q =
      (∏ i ∈ range h, (k * y + (c + i) * k)) % Q := by
    rw [Finset.prod_nat_mod, Finset.prod_nat_mod (f := fun i ↦ k * y + (c + i) * k)]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Nat.add_mod, ← hy, ← Nat.add_mod]
  have e2 : ∏ i ∈ range h, (k * y + (c + i) * k) = k ^ h * (y + c).ascFactorial h := by
    calc ∏ i ∈ range h, (k * y + (c + i) * k) = ∏ i ∈ range h, (k * (y + c + i)) :=
          Finset.prod_congr rfl fun i _ ↦ by ring
      _ = k ^ h * ∏ i ∈ range h, (y + c + i) := by rw [prod_mul_distrib, prod_const, card_range]
      _ = _ := by rw [Nat.ascFactorial_eq_prod_range]
  have hdvd : Q ∣ k ^ h * (y + c).ascFactorial h :=
    hQ.trans ((Nat.factorial_dvd_ascFactorial _ _).trans (dvd_mul_left _ _))
  rw [Nat.dvd_iff_mod_eq_zero] at hdvd ⊢
  rw [e1, e2, hdvd]

def twoFact (h : ℕ) : ℕ := 2 ^ (h.factorial.factorization 2)

def oddFact (h : ℕ) : ℕ := h.factorial / 2 ^ (h.factorial.factorization 2)

lemma twoFact_mul_oddFact (h : ℕ) : twoFact h * oddFact h = h.factorial :=
  Nat.ordProj_mul_ordCompl_eq_self _ _

lemma oddFact_pos (h : ℕ) : 0 < oddFact h :=
  Nat.pos_of_ne_zero fun h0 ↦ Nat.factorial_ne_zero h (by
    rw [← twoFact_mul_oddFact, h0, mul_zero])

lemma twoFact_pos (h : ℕ) : 0 < twoFact h := Nat.two_pow_pos _

lemma twoFact_le (h : ℕ) : twoFact h ≤ 2 ^ h :=
  Nat.pow_le_pow_right two_pos (by
    simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two h)

theorem oddFact_dvd_prod (e l c h : ℕ) :
    oddFact h ∣ ∏ i ∈ range h, (l + (c + i) * 2 ^ e) := by
  refine dvd_prod_arith l c (Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)) ?_
  exact ((Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero h)).pow_left e)

def binomNum (e l a h : ℕ) : ℕ :=
  (∏ i ∈ range h, (l + (a + 1 + i) * 2 ^ e)) / oddFact h

theorem cleared_binomPoly {R : Type*} [Field R] [CharZero R] (e l a h : ℕ) :
    ((2 : R) ^ e) ^ h * twoFact h * (binomPoly R h).eval ((l : R) / 2 ^ e + a) =
      binomNum e l a h := by
  have hk0 : (2 : R) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  have hQ0 : (oddFact h : R) ≠ 0 := Nat.cast_ne_zero.mpr (oddFact_pos h).ne'
  have hT0 : (twoFact h : R) ≠ 0 := Nat.cast_ne_zero.mpr (twoFact_pos h).ne'
  have hfac : (h.factorial : R) = twoFact h * oddFact h := by
    rw [← Nat.cast_mul, twoFact_mul_oddFact]
  have hprod : ((∏ i ∈ range h, (l + (a + 1 + i) * 2 ^ e) : ℕ) : R) =
      ((2 : R) ^ e) ^ h * ∏ i ∈ range h, ((l : R) / 2 ^ e + a + ((i : R) + 1)) := by
    push_cast
    calc ∏ i ∈ range h, ((l : R) + (a + 1 + i) * 2 ^ e)
        = ∏ i ∈ range h, ((2 : R) ^ e * ((l : R) / 2 ^ e + a + ((i : R) + 1))) :=
          Finset.prod_congr rfl fun i _ ↦ by field_simp; ring
      _ = _ := by rw [prod_mul_distrib, prod_const, card_range]
  rw [binomNum, Nat.cast_div (oddFact_dvd_prod e l (a + 1) h) hQ0, hprod, binomPoly, eval_mul,
    eval_C, eval_prod, hfac]
  simp only [eval_add, eval_X, eval_C]
  field_simp

theorem binomNum_le (e l a h : ℕ) :
    (binomNum e l a h : ℝ) ≤
      ((2 : ℝ) ^ e) ^ h * 2 ^ h * 2 ^ (⌈(l : ℝ) / 2 ^ e + a⌉₊ + h + 1) := by
  have hC := cleared_binomPoly (R := ℂ) e l a h
  have hz : ‖((l : ℂ) / 2 ^ e + a)‖ = (l : ℝ) / 2 ^ e + a := by
    rw [show ((l : ℂ) / 2 ^ e + a) = (((l : ℝ) / 2 ^ e + a : ℝ) : ℂ) by push_cast; ring]
    exact Complex.norm_of_nonneg (by positivity)
  have hΔ := norm_binomDelta_le h 1 0 ((l : ℂ) / 2 ^ e + a)
  rw [binomDelta, hasseDeriv_zero, LinearMap.id_apply, pow_one, hz, mul_one] at hΔ
  have hn : (binomNum e l a h : ℝ) = ‖((binomNum e l a h : ℕ) : ℂ)‖ := by
    rw [Complex.norm_natCast]
  rw [hn, ← hC, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_two]
  have hT : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
  gcongr

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/KummerField.lean
   Grouped dependencies and retained only relevant source text.
-/

open NumberField IntermediateField Module Polynomial
open scoped IntermediateField

namespace Matveev

theorem one_le_norm_mul_house_pow {F : Type*} [Field F] [NumberField F] (τ : F →+* ℂ) {x : F}
    (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    1 ≤ ‖τ x‖ * house x ^ (finrank ℚ F - 1) := by
  refine le_trans ?_ (norm_norm_le_norm_mul_house_pow x τ)
  set y : 𝓞 F := ⟨x, hx⟩
  have hy : y ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hc : ((Algebra.norm ℚ x : ℚ) : ℝ) = ((Algebra.norm ℤ y : ℤ) : ℝ) := by
    rw [show Algebra.norm ℚ x = Algebra.norm ℚ (y : F) from rfl, ← Algebra.coe_norm_int,
      Rat.cast_intCast]
  rw [← Rat.norm_cast_real, Real.norm_eq_abs, hc, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hy)

lemma house_le_of {F : Type*} [Field F] [NumberField F] {x : F} {G : ℝ} (hG : 0 ≤ G)
    (h : ∀ τ : F →+* ℂ, ‖τ x‖ ≤ G) : house x ≤ G := by
  rw [house_eq_sup']
  have : (Finset.univ.sup' Finset.univ_nonempty fun φ : F →+* ℂ ↦ ‖φ x‖₊) ≤ G.toNNReal :=
    Finset.sup'_le _ _ fun τ _ ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hG]; exact h τ
  exact (NNReal.coe_le_coe.mpr this).trans_eq (Real.coe_toNNReal _ hG)

theorem finrank_finset_sup_le {ι : Type*} (s : Finset ι)
    (E : ι → IntermediateField ℚ ℂ) {b : ℕ} (hE : ∀ i, finrank ℚ (E i) ≤ b) :
    finrank ℚ ((s.sup E : IntermediateField ℚ ℂ)) ≤ b ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, IntermediateField.finrank_bot, Finset.card_empty, pow_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul (hE i) ih)

variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ) {r : ℕ} (ω : Fin r → ℂ)

noncomputable def supRoots : IntermediateField ℚ ℂ :=
  (Finset.univ : Finset (Fin r)).sup fun i ↦ ℚ⟮ω i⟯

noncomputable def rootField : IntermediateField ℚ ℂ :=
  σ.toRatAlgHom.fieldRange ⊔ supRoots ω

lemma mem_rootField_σ (x : K) : σ x ∈ rootField σ ω :=
  (le_sup_left : σ.toRatAlgHom.fieldRange ≤ rootField σ ω) (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)

lemma mem_rootField_ω (i : Fin r) : ω i ∈ rootField σ ω :=
  (le_sup_right : supRoots ω ≤ rootField σ ω)
    ((Finset.le_sup (f := fun i ↦ (ℚ⟮ω i⟯ : IntermediateField ℚ ℂ)) (Finset.mem_univ i) :
      ℚ⟮ω i⟯ ≤ supRoots ω) (mem_adjoin_simple_self ℚ (ω i)))

noncomputable def rootFieldι : K →+* rootField σ ω :=
  σ.codRestrict (rootField σ ω) (mem_rootField_σ σ ω)

@[simp] lemma rootFieldι_coe (x : K) : ((rootFieldι σ ω x : rootField σ ω) : ℂ) = σ x := rfl

noncomputable def rootFieldω (i : Fin r) : rootField σ ω := ⟨ω i, mem_rootField_ω σ ω i⟩

variable {k : ℕ} (hk : 0 < k) {α : Fin r → K} (hω : ∀ i, ω i ^ k = σ (α i))
include hk hω

lemma isIntegral_ω (i : Fin r) : IsIntegral ℚ (ω i) := by
  refine IsIntegral.of_pow hk ?_
  rw [hω i]
  exact (Algebra.IsIntegral.isIntegral (R := ℚ) (α i)).map σ.toRatAlgHom

lemma finrank_adjoin_ω_le (i : Fin r) : finrank ℚ ℚ⟮ω i⟯ ≤ k * finrank ℚ K := by
  have hint := isIntegral_ω σ ω hk hω i
  rw [adjoin.finrank hint]
  set P := minpoly ℚ (α i)
  have hP : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (α i))
  have hXk : (X ^ k : ℚ[X]).Monic := monic_X_pow k
  have hQ : (P.comp (X ^ k)).Monic :=
    hP.comp hXk (by rw [natDegree_X_pow]; exact hk.ne')
  have hroot : aeval (ω i) (P.comp (X ^ k)) = 0 := by
    rw [aeval_comp, map_pow, aeval_X, hω i]
    change aeval (σ.toRatAlgHom (α i)) P = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have hdeg := minpoly.degree_le_of_ne_zero ℚ (ω i) hQ.ne_zero hroot
  have hnat := natDegree_le_natDegree hdeg
  rw [natDegree_comp, natDegree_X_pow] at hnat
  have hPD : P.natDegree ≤ finrank ℚ K := minpoly.natDegree_le (α i)
  calc (minpoly ℚ (ω i)).natDegree ≤ P.natDegree * k := hnat
    _ ≤ finrank ℚ K * k := Nat.mul_le_mul_right k hPD
    _ = k * finrank ℚ K := mul_comm _ _

theorem finrank_rootField_le : finrank ℚ (rootField σ ω) ≤ finrank ℚ K * (k * finrank ℚ K) ^ r := by
  classical
  have h1 : finrank ℚ σ.toRatAlgHom.fieldRange = finrank ℚ K :=
    (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv.finrank_eq.symm
  have h2 := finrank_finset_sup_le Finset.univ (fun i ↦ ℚ⟮ω i⟯) (finrank_adjoin_ω_le σ ω hk hω)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  change finrank ℚ (supRoots ω) ≤ _ at h2
  calc finrank ℚ (rootField σ ω) ≤ _ := finrank_sup_le _ _
    _ ≤ finrank ℚ K * (k * finrank ℚ K) ^ r := by rw [h1]; exact Nat.mul_le_mul_left _ h2

lemma finiteDimensional_rootField : FiniteDimensional ℚ (rootField σ ω) := by
  classical
  have : FiniteDimensional ℚ σ.toRatAlgHom.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField σ.toRatAlgHom).toLinearEquiv
  have : ∀ i, FiniteDimensional ℚ ℚ⟮ω i⟯ := fun i ↦ adjoin.finiteDimensional
    (isIntegral_ω σ ω hk hω i)
  have : FiniteDimensional ℚ (supRoots ω) := by
    have : ∀ s : Finset (Fin r),
        FiniteDimensional ℚ ((s.sup fun i ↦ ℚ⟮ω i⟯ : IntermediateField ℚ ℂ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty]
        infer_instance
      | insert i s hi ih =>
        rw [Finset.sup_insert]
        infer_instance
    exact this _
  unfold rootField
  infer_instance

lemma numberField_rootField : NumberField (rootField σ ω) where
  to_finiteDimensional := finiteDimensional_rootField σ ω hk hω

omit hk in
lemma rootFieldω_pow (i : Fin r) : rootFieldω σ ω i ^ k = rootFieldι σ ω (α i) := by
  apply Subtype.ext
  change ω i ^ k = σ (α i)
  exact hω i

lemma isIntegral_δω {δ : ℕ} {i : Fin r} (hδα : IsIntegral ℤ ((δ : K) * α i)) :
    IsIntegral ℤ ((δ : rootField σ ω) * rootFieldω σ ω i) := by
  refine IsIntegral.of_pow hk ?_
  have e : ((δ : rootField σ ω) * rootFieldω σ ω i) ^ k =
      (δ : rootField σ ω) ^ (k - 1) * rootFieldι σ ω ((δ : K) * α i) := by
    rw [mul_pow, rootFieldω_pow σ ω hω, map_mul, map_natCast, ← mul_assoc, ← pow_succ]
    congr 2; omega
  rw [e]
  exact (isIntegral_algebraMap.pow _).mul (hδα.map (rootFieldι σ ω).toIntAlgHom)

variable [NumberField (rootField σ ω)]

omit hk hω in

lemma house_ι_le (β : K) : house (rootFieldι σ ω β) ≤ house β :=
  house_le_of (house_nonneg β) fun τ ↦ norm_embedding_le_house β (τ.comp (rootFieldι σ ω))

lemma house_δω_le {δ : ℕ} {G : ℝ} {i : Fin r} (hδG : (δ : ℝ) ≤ G)
    (hG : house ((δ : K) * α i) ≤ G) :
    house ((δ : rootField σ ω) * rootFieldω σ ω i) ≤ G := by
  have hG0 : 0 ≤ G := (Nat.cast_nonneg δ).trans hδG
  refine house_le_of hG0 fun τ ↦ ?_
  have e : τ ((δ : rootField σ ω) * rootFieldω σ ω i) ^ k =
      (δ : ℂ) ^ (k - 1) * (τ.comp (rootFieldι σ ω)) ((δ : K) * α i) := by
    rw [← map_pow, mul_pow, rootFieldω_pow σ ω hω, RingHom.comp_apply]
    simp only [map_mul, map_pow, map_natCast]
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
  have hb : ‖τ ((δ : rootField σ ω) * rootFieldω σ ω i)‖ ^ k ≤ G ^ k := by
    rw [← norm_pow, e, norm_mul, norm_pow, Complex.norm_natCast]
    calc (δ : ℝ) ^ (k - 1) * ‖(τ.comp (rootFieldι σ ω)) ((δ : K) * α i)‖
        ≤ G ^ (k - 1) * G := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg δ) hδG _)
          ((norm_embedding_le_house _ _).trans hG) (norm_nonneg _) (pow_nonneg hG0 _)
      _ = G ^ k := by rw [← pow_succ]; congr 1; omega
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hG0 hk.ne').mp hb

end Matveev

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/LiouvilleFrac.lean
   Grouped dependencies and retained only relevant source text.
-/

open Polynomial Finset NumberField

namespace Matveev.Baker

noncomputable def fracRoots {N : ℕ} (ℓ : Fin N → ℂ) (ℓn : ℂ) (k : ℕ) : Fin (N + 1) → ℂ :=
  Fin.snoc (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))

def fracScale (N e h L l δ : ℕ) : ℕ := ((2 ^ e) ^ h * twoFact h) ^ (L + 1) * δ ^ ((N + 1) * (l * L))

noncomputable def fracA (e h l La L : ℕ) : ℝ :=
  (((2 : ℝ) ^ e) ^ h * 2 ^ h * 2 ^ (⌈(l : ℝ) / 2 ^ e + La⌉₊ + h + 1)) ^ (L + 1)

noncomputable def fracHouse (N e h l La L P : ℕ) (G : ℝ) : ℝ :=
  (box3 N La L).card * (P * (fracA e h l La L * G ^ ((N + 1) * (l * L))))

lemma one_le_fracA (e h l La L : ℕ) : 1 ≤ fracA e h l La L :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num)))

lemma cleared_F3 {R : Type*} [Field R] [CharZero R] {N : ℕ} (e h l L : ℕ) (i : Idx3 N)
    (hi : i.2.1 ≤ L) :
    (((2 : R) ^ e) ^ h * twoFact h) ^ (L + 1) * (F3 R h i).eval ((l : R) / 2 ^ e) =
      ((((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1) : ℕ) : R) := by
  have hC := cleared_binomPoly (R := R) e l i.1 h
  rw [F3, bakerF, taylor_eval, eval_pow, show L + 1 = (L - i.2.1) + (i.2.1 + 1) by omega,
    pow_add, mul_assoc, ← mul_pow, hC]
  push_cast
  ring

lemma cleared_F3_le {N : ℕ} (e h l La L : ℕ) (i : Idx3 N) (hi1 : i.1 ≤ La) (hi : i.2.1 ≤ L) :
    ((((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1) : ℕ) : ℝ) ≤
      fracA e h l La L := by
  set c : ℝ := ((2 : ℝ) ^ e) ^ h * 2 ^ h
  set G : ℝ := 2 ^ (⌈(l : ℝ) / 2 ^ e + La⌉₊ + h + 1)
  have hc1 : 1 ≤ c := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    (one_le_pow₀ (by norm_num))
  have hG1 : 1 ≤ G := one_le_pow₀ (by norm_num)
  have hT1 : ((2 : ℝ) ^ e) ^ h * (twoFact h : ℝ) ≤ c := by
    have : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hT2 : ((2 : ℝ) ^ e) ^ h * (twoFact h : ℝ) ≤ c * G :=
    hT1.trans (le_mul_of_one_le_right (by linarith) hG1)
  have hB : (binomNum e l i.1 h : ℝ) ≤ c * G := by
    refine (binomNum_le e l i.1 h).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_) (by positivity)
    have : ⌈(l : ℝ) / 2 ^ e + i.1⌉₊ ≤ ⌈(l : ℝ) / 2 ^ e + La⌉₊ :=
      Nat.ceil_mono (by have : (i.1 : ℝ) ≤ La := by exact_mod_cast hi1
                        linarith)
    omega
  push_cast
  calc ((((2 : ℝ) ^ e) ^ h * twoFact h) ^ (L - i.2.1) * (binomNum e l i.1 h : ℝ) ^ (i.2.1 + 1))
      ≤ (c * G) ^ (L - i.2.1) * (c * G) ^ (i.2.1 + 1) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hT2 _)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hB _) (by positivity) (by positivity)
    _ = fracA e h l La L := by
        rw [← pow_add, show L - i.2.1 + (i.2.1 + 1) = L + 1 by omega]
        rfl

section Field

variable {F : Type*} [Field F] [NumberField F]

lemma house_natCast' (n : ℕ) : house (n : F) = n := by
  rw [← Int.cast_natCast, house_intCast]; simp

omit [NumberField F] in

lemma fracProd_eq {N : ℕ} (δ l L : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hlam : (∀ r, lam.1 r ≤ L) ∧ lam.2 ≤ L) :
    (δ : F) ^ ((N + 1) * (l * L)) * ((∏ r, ω r ^ (l * lam.1 r)) * ωn ^ (l * lam.2)) =
      (δ : F) ^ ((N + 1) * (l * L) - (∑ r, l * lam.1 r + l * lam.2)) *
        ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) * ((δ : F) * ωn) ^ (l * lam.2)) := by
  have hsum : ∑ r, l * lam.1 r + l * lam.2 ≤ (N + 1) * (l * L) := by
    have h1 : ∑ r, l * lam.1 r ≤ ∑ _r : Fin N, l * L :=
      sum_le_sum fun r _ ↦ Nat.mul_le_mul_left l (hlam.1 r)
    have h2 : l * lam.2 ≤ l * L := Nat.mul_le_mul_left l hlam.2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [show (δ : F) ^ ((N + 1) * (l * L)) = (δ : F) ^ ((N + 1) * (l * L) -
      (∑ r, l * lam.1 r + l * lam.2)) * ((δ : F) ^ (∑ r, l * lam.1 r) * (δ : F) ^ (l * lam.2)) by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hsum]]
  ring

omit [NumberField F] in
lemma isIntegral_fracProd {N : ℕ} (δ l : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hω : ∀ r, IsIntegral ℤ ((δ : F) * ω r)) (hωn : IsIntegral ℤ ((δ : F) * ωn)) (n : ℕ) :
    IsIntegral ℤ ((δ : F) ^ n *
      ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) * ((δ : F) * ωn) ^ (l * lam.2))) :=
  ((isIntegral_natCast δ).pow _).mul ((IsIntegral.prod _ fun r _ ↦ (hω r).pow _).mul
    (hωn.pow _))

lemma house_fracProd_le {N : ℕ} (δ l L : ℕ) (ω : Fin N → F) (ωn : F) (lam : (Fin N → ℕ) × ℕ)
    (hlam : (∀ r, lam.1 r ≤ L) ∧ lam.2 ≤ L) {G : ℝ} (hδG : (δ : ℝ) ≤ G)
    (hω : ∀ r, house ((δ : F) * ω r) ≤ G) (hωn : house ((δ : F) * ωn) ≤ G) :
    house ((δ : F) ^ ((N + 1) * (l * L)) * ((∏ r, ω r ^ (l * lam.1 r)) * ωn ^ (l * lam.2))) ≤
      G ^ ((N + 1) * (l * L)) := by
  have hG0 : 0 ≤ G := (Nat.cast_nonneg δ).trans hδG
  have hsum : ∑ r, l * lam.1 r + l * lam.2 ≤ (N + 1) * (l * L) := by
    have h1 : ∑ r, l * lam.1 r ≤ ∑ _r : Fin N, l * L :=
      sum_le_sum fun r _ ↦ Nat.mul_le_mul_left l (hlam.1 r)
    have h2 : l * lam.2 ≤ l * L := Nat.mul_le_mul_left l hlam.2
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith
  rw [fracProd_eq δ l L ω ωn lam hlam]
  set n := (N + 1) * (l * L) - (∑ r, l * lam.1 r + l * lam.2)
  calc house ((δ : F) ^ n * ((∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) *
        ((δ : F) * ωn) ^ (l * lam.2)))
      ≤ house ((δ : F) ^ n) * (house (∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) *
          house (((δ : F) * ωn) ^ (l * lam.2))) :=
        (house_mul_le _ _).trans (mul_le_mul_of_nonneg_left (house_mul_le _ _) (house_nonneg _))
    _ ≤ G ^ n * ((∏ r, G ^ (l * lam.1 r)) * G ^ (l * lam.2)) := by
        have e1 : house ((δ : F) ^ n) ≤ G ^ n := by
          rw [← Nat.cast_pow, house_natCast']; push_cast
          exact pow_le_pow_left₀ (Nat.cast_nonneg δ) hδG n
        have e2 : house (∏ r, ((δ : F) * ω r) ^ (l * lam.1 r)) ≤ ∏ r, G ^ (l * lam.1 r) :=
          (AlgData.house_prod_le' _ _).trans (Finset.prod_le_prod₀ (fun r _ ↦ house_nonneg _)
            fun r _ ↦ (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) (hω r) _))
        have e3 : house (((δ : F) * ωn) ^ (l * lam.2)) ≤ G ^ (l * lam.2) :=
          (house_pow _ _).le.trans (pow_le_pow_left₀ (house_nonneg _) hωn _)
        exact mul_le_mul e1 (mul_le_mul e2 e3 (house_nonneg _) (by positivity))
          (mul_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
    _ = G ^ ((N + 1) * (l * L)) := by
        rw [prod_pow_eq_pow_sum, ← pow_add, ← pow_add, Nat.sub_add_cancel hsum]

end Field

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

variable (A) in

def fracAlphas : Fin (N + 1) → K := Fin.snoc A.α A.αn

omit [NumberField K] in
lemma fracRoots_pow (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {k : ℕ} (hk : k ≠ 0) (i : Fin (N + 1)) :
    fracRoots ℓ ℓn k i ^ k = σ (A.fracAlphas i) := by
  have hk' : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [fracRoots, fracAlphas, Fin.snoc_last]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', hℓn]
  · simp only [fracRoots, fracAlphas, Fin.snoc_castSucc]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', hℓ r]

theorem one_le_liouville_frac (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {δa : ℕ} (hδa : 0 < δa) {Ga : ℝ} (hδGa : (δa : ℝ) ≤ Ga)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    {La L h e k l P : ℕ} (hke : k = 2 ^ e) (p : Idx3 N → ℤ) (hP : 1 ≤ P)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    (hξ : ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k))
      (Complex.exp (ℓn / k)) ≠ 0) :
    1 ≤ fracScale N e h L l δa *
      ‖ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) := by
  classical
  have hk0 : 0 < k := hke ▸ Nat.two_pow_pos e
  set ω := fracRoots ℓ ℓn k with hωdef
  have hω : ∀ i, ω i ^ k = σ (A.fracAlphas i) := fracRoots_pow hℓ hℓn hk0.ne'
  have : NumberField (rootField σ ω) := numberField_rootField σ ω hk0 hω
  let ωK : Fin N → rootField σ ω := fun r ↦ rootFieldω σ ω (Fin.castSucc r)
  let ωnK : rootField σ ω := rootFieldω σ ω (Fin.last N)
  set ξ' := ξFrac (box3 N La L) p h k l ωK ωnK with hξ'
  let τ : rootField σ ω →+* ℂ := (rootField σ ω).val.toRingHom
  have hτξ : τ ξ' = ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k))
      (Complex.exp (ℓn / k)) := by
    rw [hξ', map_ξFrac]
    congr 1
    · funext r
      change ω (Fin.castSucc r) = _
      simp [hωdef, fracRoots, Fin.snoc_castSucc]
    · change ω (Fin.last N) = _
      simp [hωdef, fracRoots, Fin.snoc_last]

  have iω : ∀ r, IsIntegral ℤ ((δa : rootField σ ω) * ωK r) := fun r ↦
    isIntegral_δω σ ω hk0 hω (i := Fin.castSucc r) (by simpa [fracAlphas] using iα r)
  have iωn : IsIntegral ℤ ((δa : rootField σ ω) * ωnK) :=
    isIntegral_δω σ ω hk0 hω (i := Fin.last N) (by simpa [fracAlphas] using iαn)
  have gω : ∀ r, house ((δa : rootField σ ω) * ωK r) ≤ Ga := fun r ↦
    house_δω_le σ ω hk0 hω hδGa (i := Fin.castSucc r) (by simpa [fracAlphas] using gα r)
  have gωn : house ((δa : rootField σ ω) * ωnK) ≤ Ga :=
    house_δω_le σ ω hk0 hω hδGa (i := Fin.last N) (by simpa [fracAlphas] using gαn)

  set nA : Idx3 N → ℕ := fun i ↦
    ((2 ^ e) ^ h * twoFact h) ^ (L - i.2.1) * binomNum e l i.1 h ^ (i.2.1 + 1)
  set b : Idx3 N → rootField σ ω := fun i ↦ (δa : rootField σ ω) ^ ((N + 1) * (l * L)) *
    ((∏ r, ωK r ^ (l * (lam3 i).1 r)) * ωnK ^ (l * (lam3 i).2))
  have hx : ((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ' =
      ∑ i ∈ box3 N La L, (p i : rootField σ ω) * (nA i : rootField σ ω) * b i := by
    rw [hξ', ξFrac, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨hi0, -, -⟩ := mem_box.mp hi2
    have hc := cleared_F3 (R := rootField σ ω) e h l L i hi0
    have hk' : ((k : ℕ) : rootField σ ω) = (2 : rootField σ ω) ^ e := by rw [hke]; push_cast; rfl
    rw [hk']
    simp only [nA, b, fracScale]
    rw [← hc]
    push_cast
    ring
  have hbI : ∀ i ∈ box3 N La L, IsIntegral ℤ (b i) := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    simp only [b]
    rw [fracProd_eq δa l L ωK ωnK (lam3 i) ⟨h1, h2⟩]
    exact isIntegral_fracProd δa l ωK ωnK (lam3 i) iω iωn _
  have hxI : IsIntegral ℤ (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') := by
    rw [hx]
    exact IsIntegral.sum _ fun i hi ↦
      ((isIntegral_intCast _).mul (isIntegral_natCast _)).mul (hbI i hi)
  have hGa1 : 1 ≤ Ga := le_trans (by exact_mod_cast hδa) hδGa
  have hxH : house (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ≤
      fracHouse N e h l La L P Ga := by
    rw [hx]
    refine (house_sum_le_sum_house _ _).trans ?_
    rw [fracHouse, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
    obtain ⟨hi0, h1, h2⟩ := mem_box.mp hi2
    have e1 : house ((p i : rootField σ ω)) ≤ P := by
      rw [house_intCast, Int.cast_abs]
      have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
      rwa [Nat.cast_natAbs, Int.cast_abs] at this
    have e2 : house ((nA i : ℕ) : rootField σ ω) ≤ fracA e h l La L := by
      rw [house_natCast']; exact cleared_F3_le e h l La L i hi1 hi0
    have e3 : house (b i) ≤ Ga ^ ((N + 1) * (l * L)) :=
      house_fracProd_le δa l L ωK ωnK (lam3 i) ⟨h1, h2⟩ hδGa gω gωn
    calc house ((p i : rootField σ ω) * (nA i : rootField σ ω) * b i)
        ≤ house ((p i : rootField σ ω)) * house ((nA i : rootField σ ω)) * house (b i) :=
          (house_mul_le _ _).trans (mul_le_mul_of_nonneg_right (house_mul_le _ _)
            (house_nonneg _))
      _ ≤ P * fracA e h l La L * Ga ^ ((N + 1) * (l * L)) :=
          mul_le_mul (mul_le_mul e1 e2 (house_nonneg _) (Nat.cast_nonneg _)) e3 (house_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_fracA _ _ _ _ _)))
      _ = _ := by ring

  have hξ'0 : ξ' ≠ 0 := fun h0 ↦ hξ (by rw [← hτξ, h0, map_zero])
  have hC0 : 0 < fracScale N e h L l δa := by
    unfold fracScale
    exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos e))
      (twoFact_pos h))) (Nat.pow_pos hδa)
  have hx0 : (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hC0.ne') hξ'0
  have hL := one_le_norm_mul_house_pow τ hxI hx0
  have hτx : ‖τ (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ')‖ = fracScale N e h L l δa *
      ‖ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))‖ := by
    rw [map_mul, map_natCast, hτξ, norm_mul, Complex.norm_natCast]

  have hdeg := finrank_rootField_le σ ω hk0 hω
  have hH1 : 1 ≤ fracHouse N e h l La L P Ga := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_mul_of_one_le_of_one_le (one_le_fracA _ _ _ _ _)
        (one_le_pow₀ hGa1)))
  have hpow : house (((fracScale N e h L l δa : ℕ) : rootField σ ω) * ξ') ^
      (Module.finrank ℚ (rootField σ ω) - 1) ≤
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) :=
    (pow_le_pow_left₀ (house_nonneg _) hxH _).trans
      (pow_le_pow_right₀ hH1 ((Nat.sub_le _ _).trans hdeg))
  rw [hτx] at hL
  calc (1 : ℝ) ≤ _ := hL
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma6Ch3.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Metric Finset Height

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}

theorem proxVanish_step_of_exp {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ R₁ T T' s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hs : s + T' ≤ T) (hR₀ : 1 ≤ R₀) {ρ R M ε V : ℝ}
    (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R)
    (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    (hLiou : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T' →
      A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0 →
      exp (-V) ≤ ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖)
    (hSch : M * (2 * ρ / (R - ρ)) ^ (R₀ * s) < exp (-V) / 4)
    (hE : ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s <
      exp (-V) / 4)
    (hεV : ε < exp (-V) / 4) :
    A.ProxVanish La L h p R₁ T' := by
  refine proxVanish_step hvan hs hR₀ hρ hR₀ρ hR₁ρ hρR hR1 hM hε hbound herr ?_
  intro l hl0 hl1 m₀ m hm hne
  set E := ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s
  set q := (2 * ρ / (R - ρ)) ^ (R₀ * s)
  have hq0 : 0 ≤ q := pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hq1 : q ≤ 1 := pow_le_one₀ (div_nonneg (by linarith) (by linarith))
    (by rw [div_le_one (by linarith)]; linarith)
  have hE0 : 0 ≤ E := by positivity
  have hEq : E * q ≤ E := mul_le_of_le_one_right hE0 hq1
  have hL := hLiou l hl0 hl1 m₀ m hm hne
  calc (M + E) * q + E + ε = M * q + E * q + E + ε := by ring
    _ < exp (-V) / 4 + exp (-V) / 4 + exp (-V) / 4 + exp (-V) / 4 := by linarith
    _ = exp (-V) := by ring
    _ ≤ _ := hL

variable [NumberField K]

theorem exp_neg_le_norm_proxy (p : Idx3 N → ℤ) {La L h l m₀ V T : ℕ} {m : Fin N → ℕ}
    {B H : ℝ} (hB0 : 0 ≤ B) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hm : m₀ + ∑ r, m r ≤ T) (hV1 : 1 ≤ V)
    (hH : logHeight₁ ((V : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤ H)
    (hξ : A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0) :
    exp (-(T * B + H + m₀ * log V)) ≤
      ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  set ξ := A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l
  have hσξ : 0 < ‖σ ξ‖ := norm_pos_iff.mpr ((map_ne_zero σ).mpr hξ)
  have hLiou := log_norm_ξ3_ge (A := A) σ p (La := La) (L := L) (h := h) (l := l) (m₀ := m₀) m hV1
  have hprod0 : ∏ r, ℓ r ^ m r ≠ 0 := prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hℓ0 r)
  have hP : 0 < ‖∏ r, ℓ r ^ m r‖ := norm_pos_iff.mpr hprod0

  have hlogP : -(T * B) ≤ log ‖∏ r, ℓ r ^ m r‖ := by
    rw [norm_prod, log_prod (fun r _ ↦ by
      rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hℓ0 r)))]
    simp only [norm_pow, log_pow]
    have h1 : ∑ r, (m r : ℝ) * (-B) ≤ ∑ r, (m r : ℝ) * log ‖ℓ r‖ :=
      sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
        (by linarith [neg_abs_le (log ‖ℓ r‖), hlog r]) (Nat.cast_nonneg _)
    have h2 : ((∑ r, m r : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega : ∑ r, m r ≤ T)
    rw [← sum_mul] at h1
    push_cast at h2
    nlinarith
  have e1 : exp (-(T * B)) ≤ ‖∏ r, ℓ r ^ m r‖ := by
    rw [← exp_log hP]; exact exp_le_exp.mpr hlogP
  have e2 : exp (-(H + m₀ * log V)) ≤ ‖σ ξ‖ := by
    rw [← exp_log hσξ]; exact exp_le_exp.mpr (by linarith)
  calc exp (-(T * B + H + m₀ * log V)) = exp (-(T * B)) * exp (-(H + m₀ * log V)) := by
        rw [← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul e1 e2 (exp_pos _).le hP.le

end Matveev.Baker.AlgData

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma6Step.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Metric Finset Height

namespace Matveev.Baker

noncomputable def stBound (La L h T : ℕ) (Bc R Wb : ℝ) : ℝ :=
  (T + 1) * T.factorial * max ((L : ℝ) * Bc) 1 ^ T * 2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) *
    (2 * (L + 1) * Bc ^ 2) ^ T * exp (R * Wb)

lemma one_le_stBound (La L h T : ℕ) {Bc R Wb : ℝ} (hB : 1 ≤ Bc) (hRW : 0 ≤ R * Wb) :
    1 ≤ stBound La L h T Bc R Wb := by
  have h1 : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have h2 : (1 : ℝ) ≤ T.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero T)
  have h3 : (1 : ℝ) ≤ max ((L : ℝ) * Bc) 1 ^ T := one_le_pow₀ (le_max_right _ _)
  have h4 : (1 : ℝ) ≤ 2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := one_le_pow₀ (by norm_num)
  have h5 : (1 : ℝ) ≤ (2 * (L + 1) * Bc ^ 2) ^ T := by
    refine one_le_pow₀ ?_
    have : (1 : ℝ) ≤ Bc ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have h6 : 1 ≤ exp (R * Wb) := one_le_exp hRW
  unfold stBound
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5) h6

lemma stBound_mono {La L h T T' : ℕ} {Bc R R' Wb : ℝ} (hB : 1 ≤ Bc) (hW : 0 ≤ Wb)
    (hT : T ≤ T') (hR : R ≤ R') :
    stBound La L h T Bc R Wb ≤ stBound La L h T' Bc R' Wb := by
  unfold stBound
  have e1 : ((T : ℝ) + 1) ≤ T' + 1 := by exact_mod_cast Nat.add_le_add_right hT 1
  have e2 : (T.factorial : ℝ) ≤ T'.factorial := by exact_mod_cast Nat.factorial_le hT
  have e3 : max ((L : ℝ) * Bc) 1 ^ T ≤ max ((L : ℝ) * Bc) 1 ^ T' :=
    pow_le_pow_right₀ (le_max_right _ _) hT
  have e4 : (2 : ℝ) ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) ≤ 2 ^ ((⌈R'⌉₊ + La + h + 1) * (L + 1)) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (by have := Nat.ceil_mono hR; omega))
  have e5 : (2 * ((L : ℝ) + 1) * Bc ^ 2) ^ T ≤ (2 * (L + 1) * Bc ^ 2) ^ T' := by
    refine pow_le_pow_right₀ ?_ hT
    have : (1 : ℝ) ≤ Bc ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have e6 : exp (R * Wb) ≤ exp (R' * Wb) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR hW)
  gcongr ?_ * ?_ * ?_ * ?_ * ?_ * ?_

lemma termBound_le_stBound {La L h T m₀ : ℕ} {Bc R Wb : ℝ} (hm₀ : m₀ ≤ T) :
    (m₀ + 1) * m₀.factorial * max ((L : ℝ) * Bc) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * Bc ^ 2) ^ T * exp (R * Wb) ≤
      stBound La L h T Bc R Wb := by
  unfold stBound
  have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast Nat.add_le_add_right hm₀ 1
  have e2 : (m₀.factorial : ℝ) ≤ T.factorial := by exact_mod_cast Nat.factorial_le hm₀
  have e3 : max ((L : ℝ) * Bc) 1 ^ m₀ ≤ max ((L : ℝ) * Bc) 1 ^ T :=
    pow_le_pow_right₀ (le_max_right _ _) hm₀
  gcongr ?_ * ?_ * ?_ * _ * _ * _

noncomputable def supB (N La L h T P : ℕ) (Bc R Wb : ℝ) : ℝ :=
  (box3 N La L).card * (P * stBound La L h T Bc R Wb)

noncomputable def epsB (N La L h T R₁ P : ℕ) (Bc Wb δ' : ℝ) : ℝ :=
  (box3 N La L).card * (P * stBound La L h T Bc R₁ Wb) * (2 * exp 1 * (R₁ * L * δ'))

noncomputable def liouV (D N La L h R₁ T P : ℕ) (Bd Hα Hβ : ℝ) : ℝ :=
  T * Bd + (D * log (max (((box3 N La L).card * P * (T + 1) *
    bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T : ℕ) : ℝ) 1) +
    (((R₁ * L : ℕ) : ℝ) * Hα + T * Hβ)) + T * log (V3 R₁ La h)

lemma lt_exp_neg_div_four {X V : ℝ} (hX : 0 < X) (h : log X + V + log 4 < 0) :
    X < exp (-V) / 4 := by
  rw [show exp (-V) / 4 = exp (-V - log 4) by rw [exp_sub, exp_log (by norm_num)]]
  calc X = exp (log X) := (exp_log hX).symm
    _ < _ := exp_lt_exp.mpr (by linarith)

lemma pow_div_factorial_pred_le {R₀ : ℕ} (hR₀ : 1 ≤ R₀) {c : ℝ} (hc : 0 ≤ c) :
    (8 * (R₀ * c)) ^ R₀ / ((R₀ - 1).factorial : ℝ) ≤ R₀ * (8 * exp 1 * c) ^ R₀ := by
  have hf : (0 : ℝ) < (R₀ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hfac : ((R₀.factorial : ℕ) : ℝ) = R₀ * (R₀ - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega : R₀ ≠ 0)]; push_cast; ring
  have hst := pow_div_factorial_le_exp (R₀ : ℝ) (Nat.cast_nonneg R₀) R₀
  rw [div_le_iff₀ (by rw [hfac]; positivity), hfac] at hst
  rw [div_le_iff₀ hf]
  have he : exp 1 ^ R₀ = exp (R₀ : ℝ) := by rw [← exp_nat_mul, mul_one]
  calc (8 * (R₀ * c)) ^ R₀ = (R₀ : ℝ) ^ R₀ * (8 * c) ^ R₀ := by rw [← mul_pow]; ring
    _ ≤ exp R₀ * (R₀ * (R₀ - 1).factorial) * (8 * c) ^ R₀ := by gcongr
    _ = R₀ * (8 * exp 1 * c) ^ R₀ * (R₀ - 1).factorial := by
        rw [show (8 * exp 1 * c) = exp 1 * (8 * c) by ring, mul_pow (exp 1), he]; ring

namespace Data

variable {N : ℕ} (D : Data N)

theorem norm_fG_box3_le_stBound {La L h : ℕ} {Bc P R Wb : ℝ} (hB : 1 ≤ Bc)
    (hβ : ∀ r, ‖D.β r‖ ≤ Bc) (hβ₀ : ‖D.β₀‖ ≤ Bc) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ Bc) (p : Idx3 N → ℂ)
    (hp : ∀ i ∈ box3 N La L, ‖p i‖ ≤ P) (hW : ∀ i ∈ box3 N La L, ‖D.W (0, lam3 i)‖ ≤ Wb)
    {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.fG (box3 N La L) p (F3 ℂ h) lam3 m₀ m z‖ ≤
      (box3 N La L).card * (P * stBound La L h T Bc R Wb) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  rw [norm_mul]
  have ht := D.norm_termG_box3_le_of (h := h) hB hβ hβ₀ hℓ hm hR hz hi (hW i hi)
  exact mul_le_mul (hp i hi) (ht.trans (termBound_le_stBound (by omega)))
    (norm_nonneg _) ((norm_nonneg _).trans (hp i hi))

end Data

namespace AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}

variable [NumberField K]

theorem exp_neg_liouV_le (p : Idx3 N → ℤ) {La L h R₁ T P : ℕ} (hL : 1 ≤ L)
    {Bd Hα Hβ : ℝ} (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) {l m₀ : ℕ} {m : Fin N → ℕ} (hl : l ≤ R₁)
    (hm : m₀ + ∑ r, m r ≤ T) (hξ : A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0) :
    exp (-liouV (Module.finrank ℚ K) N La L h R₁ T P Bd Hα Hβ) ≤
      ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  have hV1 : 1 ≤ V3 l La h := V3_pos l La h
  have hH := A.logHeight₁_ξ3_le_places p m (h := h) (l := l) (m₀ := m₀)
    (fun a ha j hj ↦ dvd_V3 ha hj) hp
  have hnat : (box3 N La L).card * P * (m₀ + 1) * bakerQB La L h l m₀ (V3 l La h) *
        (2 * L) ^ (∑ r, m r) ≤
      (box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T := by
    have h1 : m₀ + 1 ≤ T + 1 := by omega
    have h2 := bakerQB_le_bakerQB (La := La) (L := L) (h := h) hl (show m₀ ≤ T by omega)
    have h3 : (2 * L) ^ (∑ r, m r) ≤ (2 * L) ^ T := Nat.pow_le_pow_right (by omega) (by omega)
    gcongr
  have hαs : 0 ≤ logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) := by
    exact add_nonneg (zero_le_logHeight₁ _) (sum_nonneg fun r _ ↦ zero_le_logHeight₁ _)
  have hHβ0 : 0 ≤ Hβ := (zero_le_logHeight₁ _).trans hHβ₀
  have hβs : (m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ T * Hβ := by
    have e1 : (m₀ : ℝ) * logHeight₁ A.β₀ ≤ m₀ * Hβ :=
      mul_le_mul_of_nonneg_left hHβ₀ (Nat.cast_nonneg _)
    have e2 : ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ ∑ r, (m r : ℝ) * Hβ :=
      sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hHβ r) (Nat.cast_nonneg _)
    have e3 : ((m₀ + ∑ r, m r : ℕ) : ℝ) ≤ T := by exact_mod_cast hm
    push_cast at e3
    rw [← sum_mul] at e2
    nlinarith
  have hlL : (((l * L : ℕ) : ℝ)) ≤ ((R₁ * L : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right L hl
  have hlogmax : log (max (((box3 N La L).card * P * (m₀ + 1) * bakerQB La L h l m₀ (V3 l La h) *
        (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) ≤
      log (max (((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
        (2 * L) ^ T : ℕ) : ℝ) 1) :=
    log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _))
      (max_le_max (by exact_mod_cast hnat) le_rfl)
  have hHb : logHeight₁ (((V3 l La h : ℕ) : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      Module.finrank ℚ K * log (max (((box3 N La L).card * P * (T + 1) *
        bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T : ℕ) : ℝ) 1) +
        (((R₁ * L : ℕ) : ℝ) * Hα + T * Hβ) := by
    refine hH.trans ?_
    have := mul_le_mul_of_nonneg_left hlogmax (Nat.cast_nonneg (Module.finrank ℚ K))
    have := mul_le_mul hlL hHα hαs (Nat.cast_nonneg _)
    linarith
  have hE := exp_neg_le_norm_proxy (σ := σ) p hBd hℓ0 hlog hm hV1 hHb hξ
  refine le_trans (exp_le_exp.mpr ?_) hE
  have hlogV : log (V3 l La h : ℝ) ≤ log (V3 R₁ La h : ℝ) :=
    log_le_log (by exact_mod_cast V3_pos l La h) (by exact_mod_cast V3_mono hl)
  have hlogV0 : 0 ≤ log (V3 l La h : ℝ) := log_nonneg (by exact_mod_cast hV1)
  have hm₀ : (m₀ : ℝ) ≤ T := by exact_mod_cast (show m₀ ≤ T by omega)
  have : (m₀ : ℝ) * log (V3 l La h) ≤ T * log (V3 R₁ La h) :=
    mul_le_mul hm₀ hlogV hlogV0 (Nat.cast_nonneg _)
  unfold liouV
  linarith

theorem proxVanish_step_explicit {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} (hL : 1 ≤ L) {Bc Bℓ Bd Hα Hβ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    {R₀ s t m : ℕ} (hR₀ : 1 ≤ R₀) (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (hvan : A.ProxVanish La L h p R₀ (2 * s))
    (hsmall : ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ 1)
    (N1 : log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
        liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ + log 4 <
        R₀ * s * (m * log t - log 4))
    (N3 : s * log (N + 1) + log (epsB N La L h (2 * s) (R₀ * t) P Bc ((N + 1) * L * Bℓ) δ') +
        log s + (s + 1) * log R₀ + R₀ * s * (log 8 + 1 + (m + 1) * log t) +
        liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < 0) :
    A.ProxVanish La L h p (R₀ * t) s := by
  set Wb : ℝ := (N + 1) * L * Bℓ with hWb
  set V := liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ with hV
  set Mb := supB N La L h s P Bc (R₀ * t ^ (m + 1)) Wb with hMb
  set ε := epsB N La L h (2 * s) (R₀ * t) P Bc Wb δ' with hε
  have hBℓ0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hWb0 : 0 ≤ Wb := by positivity
  have ht0 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hR₀r : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have htm1 : (t : ℝ) ^ (m + 1) = t ^ m * t := pow_succ _ _
  have hW : ∀ i ∈ box3 N La L, ‖(A.toData σ ℓ).W (0, lam3 i)‖ ≤ Wb := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact norm_W_le_of_logs hℓB hlt ⟨h1, h2⟩
  have hcard : (1 : ℝ) ≤ (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hpr : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ (P : ℝ) := fun i hi ↦ by
    exact_mod_cast hp i hi
  have hSt1 := one_le_stBound La L h s hB (R := (R₀ : ℝ) * t ^ (m + 1))
    (mul_nonneg (by positivity) hWb0)
  have hMb1 : 1 ≤ Mb :=
    one_le_mul_of_one_le_of_one_le hcard (one_le_mul_of_one_le_of_one_le hPr hSt1)
  have hε0 : 0 < ε := by
    have hS := one_le_stBound La L h (2 * s) hB (R := ((R₀ * t : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) hWb0)
    have hR₁0 : (0 : ℝ) < ((R₀ * t : ℕ) : ℝ) := by
      have : 0 < R₀ * t := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    exact mul_pos (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))
      (mul_pos (mul_pos two_pos (exp_pos 1)) (mul_pos (mul_pos hR₁0 (by linarith)) hδ))

  have hlogN : 0 ≤ log ((N : ℝ) + 1) := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hlogs : 0 ≤ log (s : ℝ) := log_nonneg hsr
  have hlogR₀ : 0 ≤ log (R₀ : ℝ) := log_nonneg hR₀r
  have hlogt : 0 ≤ log (t : ℝ) := log_nonneg (by linarith)
  have hlog8 : 0 ≤ log (8 : ℝ) := log_nonneg (by norm_num)
  have hrest : 0 ≤ s * log ((N : ℝ) + 1) + log s + (s + 1) * log R₀ +
      R₀ * s * (log 8 + 1 + (m + 1) * log t) := by positivity
  refine proxVanish_step_of_exp (σ := σ) (ℓ := ℓ) (R₁ := R₀ * t) (T' := s) (s := s)
    (ρ := (R₀ : ℝ) * t) (R := (R₀ : ℝ) * t ^ (m + 1)) (M := Mb)
    (ε := ε) (V := V) hvan (by omega) hR₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) (by linarith)) (by push_cast; rfl)
    (by
      rw [htm1]
      have h0 : 0 < (R₀ : ℝ) * t := by positivity
      nlinarith [mul_le_mul_of_nonneg_left htm h0.le])
    (by
      rw [htm1]
      exact one_le_mul_of_one_le_of_one_le hR₀r
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
    hMb1 hε0.le ?_ ?_ ?_ ?_ ?_ ?_
  ·
    intro m₀ m' hm' z hz
    exact (A.toData σ ℓ).norm_fG_box3_le_stBound hB hβc hβ₀c hℓc _ hpc hW hm' (by positivity)
      (mem_closedBall_zero_iff.mp hz)
  ·
    intro l hl m₀ m' hm'
    have hlr : (l : ℝ) ≤ ((R₀ * t : ℕ) : ℝ) := by exact_mod_cast hl
    have hsl : (l : ℝ) * L * δ' ≤ 1 :=
      le_trans (by gcongr) hsmall
    refine (norm_fG_box3_sub_proxy_le hℓ hℓn hB hβc hβ₀c hℓc p hpr hm' l hΛ hsl hW).trans ?_
    have hS := (termBound_le_stBound (La := La) (L := L) (h := h) (Bc := Bc) (R := (l : ℝ))
      (Wb := Wb) (show m₀ ≤ 2 * s by omega)).trans (stBound_mono hB hWb0 le_rfl hlr)
    have hSt0 : 0 ≤ stBound La L h (2 * s) Bc ((R₀ * t : ℕ) : ℝ) Wb :=
      zero_le_one.trans (one_le_stBound _ _ _ _ hB (mul_nonneg (Nat.cast_nonneg _) hWb0))
    have hlL : (l : ℝ) * L * δ' ≤ ((R₀ * t : ℕ) : ℝ) * L * δ' := by gcongr
    rw [hε]
    unfold epsB
    rw [mul_assoc ((box3 N La L).card : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
      (mul_le_mul_of_nonneg_left hlL (by positivity)) (by positivity)
      (mul_nonneg (by positivity) hSt0)) (by positivity)
  ·
    intro l _ hl1 m₀ m' hm' hne
    exact exp_neg_liouV_le p hL hBd hℓ0 hlog hHα hHβ₀ hHβ hp hl1 hm' hne
  ·
    have hRt0 : 0 < (R₀ : ℝ) * t := by positivity
    have hden : 0 < (R₀ : ℝ) * t ^ (m + 1) - R₀ * t := by
      rw [htm1]
      linarith [mul_lt_mul_of_pos_left (show (1 : ℝ) < t ^ m by linarith) hRt0]
    have hq0 : 0 ≤ 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) :=
      div_nonneg (by positivity) hden.le
    have hMb0 : 0 < Mb := by linarith
    have hq : 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) ≤ 4 / (t : ℝ) ^ m := by
      rw [div_le_div_iff₀ hden (by positivity), htm1]
      have : 0 ≤ (R₀ : ℝ) * t * ((t : ℝ) ^ m - 2) := by
        have : (0 : ℝ) ≤ (t : ℝ) ^ m - 2 := by linarith
        positivity
      linarith
    have hX0 : 0 < Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) := by
      have : 0 < 4 / (t : ℝ) ^ m := by positivity
      positivity
    have hlogX : log (Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s)) =
        log Mb + R₀ * s * (log 4 - m * log t) := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_div (by norm_num) (by positivity),
        log_pow]
      push_cast; ring
    calc Mb * (2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t)) ^ (R₀ * s)
        ≤ Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) := by gcongr
      _ < exp (-V) / 4 := lt_exp_neg_div_four hX0 (by rw [hlogX]; linarith)
  ·
    set c : ℝ := (t : ℝ) ^ (m + 1)
    have hc0 : 0 ≤ c := by positivity
    have hfd := pow_div_factorial_pred_le hR₀ hc0
    have hf : (0 : ℝ) < (R₀ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hE : ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * (R₀ * c)) ^ (s * R₀) /
          ((R₀ - 1).factorial) ^ s ≤
        ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s := by
      rw [mul_comm s R₀, pow_mul, mul_div_assoc, ← div_pow]
      gcongr
    have hX0 : 0 < ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s := by
      positivity
    have hlogX : log (((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s) =
        s * log ((N : ℝ) + 1) + log ε + log s + (s + 1) * log R₀ +
          R₀ * s * (log 8 + 1 + (m + 1) * log t) := by
      have hc : log (8 * exp 1 * c) = log 8 + 1 + (m + 1) * log t := by
        rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
          log_exp, log_pow]
        push_cast; ring
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, log_mul (by positivity) (by positivity), log_pow, hc]
      ring
    exact lt_of_le_of_lt hE (lt_exp_neg_div_four hX0 (by rw [hlogX]; linarith))
  ·
    exact lt_exp_neg_div_four hε0 (by linarith)

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/SmallFrac.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Metric Finset Height

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}

theorem norm_fG_zero_le_of_proxVanish {La L h : ℕ} {p : Idx3 N → ℤ} {R₀ T s : ℕ}
    (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀) {ρ R M ε : ℝ}
    (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hR1 : 1 ≤ R) (hM : 1 ≤ M)
    (hε : 0 ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R,
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 z‖ ≤ M)
    (herr : ∀ l : ℕ, l ≤ R₀ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T →
      ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 m₀ m l -
        (∏ r, ℓ r ^ m r) * σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ ≤ ε)
    {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 w‖ ≤
      (M + ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s) *
          (2 * ρ / (R - ρ)) ^ (R₀ * s) +
        ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s := by
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3
  have hsmall0 : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m₀' (m' : Fin N → ℕ), m₀' + ∑ i, m' i ≤ T →
      ‖f m₀' m' r‖ ≤ ε := by
    intro r hr1 hrR m₀' m' hm'
    have h := herr r hrR m₀' m' hm'
    rwa [hvan r m₀' m' hr1 hrR hm', map_zero, mul_zero, sub_zero] at h
  have hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ k < s,
      ‖iteratedDeriv k (f 0 0) r‖ ≤ ((N : ℝ) + 1) ^ s * ε := by
    intro r hr1 hrR k hk
    have h := (A.toData σ ℓ).norm_iteratedDeriv_fG_le (box3 N La L) (fun i ↦ (p i : ℂ))
      (F3 ℂ h) lam3 (z := r) (T := T) (ε := ε) (hsmall0 r hr1 hrR) k 0 0 (by simp; omega)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hε)
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) hk.le
  exact norm_le_of_approx_zeros_nat ((A.toData σ ℓ).differentiable_fG _ _ _ _ 0 0)
    (s := s) hR₀ (mul_nonneg (by positivity) hε) hρ hR₀ρ hρR hR1 hM hsmall hbound hw

theorem norm_fG_zero_le_explicit [CharZero K] {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} {Bc Bℓ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    {R₀ T s t m : ℕ} (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀)
    (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m) (hsmall : (R₀ : ℝ) * L * δ' ≤ 1)
    {w : ℂ} (hw : ‖w‖ ≤ R₀ * t) :
    ‖(A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 w‖ ≤
      supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) * (4 / (t : ℝ) ^ m) ^ (R₀ * s) +
        2 * (((N : ℝ) + 1) ^ s * epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' * s * R₀ *
          (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s) := by
  set Wb : ℝ := (N + 1) * L * Bℓ with hWb
  set Mb := supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) Wb with hMb
  set ε := epsB N La L h T R₀ P Bc Wb δ' with hε
  have hBℓ0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hWb0 : 0 ≤ Wb := by positivity
  have ht0 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hR₀r : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have htm1 : (t : ℝ) ^ (m + 1) = t ^ m * t := pow_succ _ _
  have hW : ∀ i ∈ box3 N La L, ‖(A.toData σ ℓ).W (0, lam3 i)‖ ≤ Wb := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact norm_W_le_of_logs hℓB hlt ⟨h1, h2⟩
  have hcard : (1 : ℝ) ≤ (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hpr : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ (P : ℝ) := fun i hi ↦ by
    exact_mod_cast hp i hi
  have hSt1 := one_le_stBound La L h 0 hB (R := (R₀ : ℝ) * t ^ (m + 1))
    (mul_nonneg (by positivity) hWb0)
  have hMb1 : 1 ≤ Mb :=
    one_le_mul_of_one_le_of_one_le hcard (one_le_mul_of_one_le_of_one_le hPr hSt1)
  have hε0 : 0 ≤ ε := by
    have hS := one_le_stBound La L h T hB (R := ((R₀ : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) hWb0)
    simp only [hε, epsB]
    have : (0 : ℝ) ≤ stBound La L h T Bc R₀ Wb := by linarith
    positivity
  have hRt0 : 0 < (R₀ : ℝ) * t := by positivity
  have hden : 0 < (R₀ : ℝ) * t ^ (m + 1) - R₀ * t := by
    rw [htm1]
    linarith [mul_lt_mul_of_pos_left (show (1 : ℝ) < t ^ m by linarith) hRt0]

  have hmain := norm_fG_zero_le_of_proxVanish (A := A) (σ := σ) (ℓ := ℓ) (p := p) (s := s)
    hvan hsT hR₀ (ρ := (R₀ : ℝ) * t) (R := (R₀ : ℝ) * t ^ (m + 1)) (M := Mb) (ε := ε) hRt0
    (le_mul_of_one_le_right (by positivity) (by linarith))
    (by
      rw [htm1]
      nlinarith [mul_le_mul_of_nonneg_left htm hRt0.le])
    (by
      rw [htm1]
      exact one_le_mul_of_one_le_of_one_le hR₀r
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
    hMb1 hε0
    (fun z hz ↦ (A.toData σ ℓ).norm_fG_box3_le_stBound hB hβc hβ₀c hℓc _ hpc hW (T := 0)
      (by simp) (by positivity) (mem_closedBall_zero_iff.mp hz))
    (by
      intro l hl m₀ m' hm'
      have hlr : (l : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hl
      have hsl : (l : ℝ) * L * δ' ≤ 1 := le_trans (by gcongr) hsmall
      refine (norm_fG_box3_sub_proxy_le hℓ hℓn hB hβc hβ₀c hℓc p hpr hm' l hΛ hsl hW).trans ?_
      have hS := (termBound_le_stBound (La := La) (L := L) (h := h) (Bc := Bc) (R := (l : ℝ))
        (Wb := Wb) (show m₀ ≤ T by omega)).trans (stBound_mono hB hWb0 le_rfl hlr)
      have hSt0 : 0 ≤ stBound La L h T Bc ((R₀ : ℕ) : ℝ) Wb :=
        zero_le_one.trans (one_le_stBound _ _ _ _ hB (mul_nonneg (Nat.cast_nonneg _) hWb0))
      have hlL : (l : ℝ) * L * δ' ≤ (R₀ : ℝ) * L * δ' := by gcongr
      rw [hε]
      unfold epsB
      rw [mul_assoc ((box3 N La L).card : ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
        (mul_le_mul_of_nonneg_left hlL (by positivity)) (by positivity)
        (mul_nonneg (by positivity) hSt0)) (by positivity))
    hw

  set E := ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * ((R₀ : ℝ) * t ^ (m + 1))) ^ (s * R₀) /
    ((R₀ - 1).factorial) ^ s with hE
  set q := 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) with hq
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hden.le
  have hq4 : q ≤ 4 / (t : ℝ) ^ m := by
    rw [hq, div_le_div_iff₀ hden (by positivity), htm1]
    have : 0 ≤ (R₀ : ℝ) * t * ((t : ℝ) ^ m - 2) := by
      have : (0 : ℝ) ≤ (t : ℝ) ^ m - 2 := by linarith
      positivity
    linarith
  have hq1 : q ≤ 1 := hq4.trans (by rw [div_le_one (by positivity)]; linarith)
  have hEX : E ≤
      ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s := by
    have hfd := pow_div_factorial_pred_le hR₀ (c := (t : ℝ) ^ (m + 1)) (by positivity)
    rw [hE, mul_comm s R₀, pow_mul, mul_div_assoc, ← div_pow]
    gcongr
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hqp : q ^ (R₀ * s) ≤ (4 / (t : ℝ) ^ m) ^ (R₀ * s) := pow_le_pow_left₀ hq0 hq4 _
  have hqp1 : q ^ (R₀ * s) ≤ 1 := pow_le_one₀ hq0 hq1
  calc _ ≤ (Mb + E) * q ^ (R₀ * s) + E := hmain
    _ = Mb * q ^ (R₀ * s) + E * q ^ (R₀ * s) + E := by ring
    _ ≤ Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) + E * 1 + E := by gcongr
    _ ≤ _ := by linarith

end Matveev.Baker.AlgData

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma7.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset Height NumberField

namespace Matveev.Baker

noncomputable def smallFracBound (N La L h T s t m R₀ P : ℕ) (Bc Bℓ δ' : ℝ) : ℝ :=
  supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) * (4 / (t : ℝ) ^ m) ^ (R₀ * s) +
    2 * (((N : ℝ) + 1) ^ s * epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' * s * R₀ *
      (R₀ * (8 * exp 1 * (t : ℝ) ^ (m + 1)) ^ R₀) ^ s)

noncomputable def fracErrBound (N La L h k l P : ℕ) (Bℓ δ' : ℝ) : ℝ :=
  (box3 N La L).card * (P * (2 ^ ((⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1)) *
    Real.exp ((l : ℝ) / k * ((N + 1) * L * Bℓ))) * (2 * ((l : ℝ) / k * L * δ')))

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

theorem ξFrac_eq_zero (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) {δa : ℕ} (hδa : 0 < δa) {Ga : ℝ} (hδGa : (δa : ℝ) ≤ Ga)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    {La L h e k : ℕ} (hke : k = 2 ^ e) {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) {Bc Bℓ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hℓnB : ‖ℓn‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {R₀ T s t m : ℕ} (hvan : A.ProxVanish La L h p R₀ T) (hsT : s ≤ T) (hR₀ : 1 ≤ R₀)
    (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m) (hsmall : (R₀ : ℝ) * L * δ' ≤ 1)
    {l : ℕ} (hlk : (l : ℝ) / k ≤ R₀ * t) (hsmall' : (l : ℝ) / k * L * δ' ≤ 1)
    (hnum : fracScale N e h L l δa * (smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) <
        1) :
    ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k)) = 0 := by
  by_contra hξ
  have hL := one_le_liouville_frac hℓ hℓn hδa hδGa iα iαn gα gαn hke p hP hp hξ
  set ξc := ξFrac (box3 N La L) p h k l (fun r ↦ Complex.exp (ℓ r / k)) (Complex.exp (ℓn / k))
  set f := (A.toData σ ℓ).fG (box3 N La L) (fun i ↦ (p i : ℂ)) (F3 ℂ h) lam3 0 0 ((l : ℂ) / k)
  have hw : ‖(l : ℂ) / k‖ ≤ R₀ * t := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlk
  have hf : ‖f‖ ≤ smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' :=
    norm_fG_zero_le_explicit hℓ hℓn hB hβc hβ₀c hℓc hℓB hlt hΛ hδ hP hp hvan hsT hR₀ hs ht hm
      hsmall hw
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have herr : ‖f - ξc‖ ≤ fracErrBound N La L h k l P Bℓ δ' :=
    norm_fG_frac_sub_le (A := A) p hpc hℓB hℓnB hΛ hsmall'
  have hξc : ‖ξc‖ ≤ smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
      fracErrBound N La L h k l P Bℓ δ' := by
    have := norm_sub_norm_le ξc f
    rw [norm_sub_rev] at this
    linarith
  have hH0 : 0 ≤ fracHouse N e h l La L P Ga ^
      (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) := by
    unfold fracHouse
    have := one_le_fracA e h l La L
    have hGa0 : 0 ≤ Ga := (Nat.cast_nonneg δa).trans hδGa
    positivity
  have hC0 : (0 : ℝ) ≤ fracScale N e h L l δa := Nat.cast_nonneg _
  have : (fracScale N e h L l δa : ℝ) * ‖ξc‖ * fracHouse N e h l La L P Ga ^
      (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) ≤
      fracScale N e h L l δa * (smallFracBound N La L h T s t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (Module.finrank ℚ K * (k * Module.finrank ℚ K) ^ (N + 1)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξc hC0) hH0
  linarith

end AlgData

end Matveev.Baker

end

section

/- Adapted from jcobosmeta/lean-matveev-theorem, Apache-2.0.
   https://github.com/jcobosmeta/lean-matveev-theorem/blob/4ecdc9f1dc6bac40a7f61ca41f620b176704e550/Matveev/Baker/Lemma6Logs.lean
   Grouped dependencies and retained only relevant source text.
-/

open Real Finset

namespace Matveev.Baker

lemma log_two_lt_one : log 2 < 1 := by
  have := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith

lemma log_two_pos' : 0 < log (2 : ℝ) := log_pos (by norm_num)

lemma log_natCast_add_one_le (T : ℕ) : log ((T : ℝ) + 1) ≤ T := by
  have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T + 1); linarith

lemma log_factorial_le (T : ℕ) : log (T.factorial : ℝ) ≤ T * log T := by
  rw [← log_pow]
  exact log_le_log (by exact_mod_cast Nat.factorial_pos T)
    (by exact_mod_cast Nat.factorial_le_pow T)

lemma log_card_box3_le {N La L : ℕ} {Λ : ℝ} (hLa : log ((La : ℝ) + 1) ≤ Λ)
    (hL' : log ((L : ℝ) + 1) ≤ Λ) : log ((box3 N La L).card : ℝ) ≤ (N + 3) * Λ := by
  rw [card_box3]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow]
  push_cast
  have h0 : 0 ≤ log ((L : ℝ) + 1) :=
    log_nonneg (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  nlinarith

lemma log_stBound_le {La L h T : ℕ} {Bc R Wb Λ : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ Bc) (hR : 0 ≤ R)
    (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hBc : log Bc ≤ Λ) :
    log (stBound La L h T Bc R Wb) ≤ 8 * T * Λ + (R + La + h + 2) * (L + 1) * log 2 + R * Wb := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hB0 : 0 < Bc := by linarith
  have hLB : 1 ≤ (L : ℝ) * Bc := by nlinarith
  unfold stBound
  rw [max_eq_left hLB, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_exp,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'
  have e1 := log_natCast_add_one_le T
  have e2 : log (T.factorial : ℝ) ≤ T * Λ :=
    (log_factorial_le T).trans (mul_le_mul_of_nonneg_left hT hT0)
  have hlogL : log (L : ℝ) ≤ Λ := (log_le_log (by linarith) (by linarith)).trans hL'
  have hlogB0 : 0 ≤ log Bc := log_nonneg hB
  have e3 : (T : ℝ) * (log L + log Bc) ≤ T * (2 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have e4 : (T : ℝ) * (log 2 + log ((L : ℝ) + 1) + 2 * log Bc) ≤ T * (3 * Λ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have hceil : (⌈R⌉₊ : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR).le
  have e5 : ((⌈R⌉₊ : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ (R + La + h + 2) * (L + 1) * log 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      hl20.le
  have e6 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
  nlinarith

lemma log_supB_le {N La L h T P : ℕ} {Bc R Wb Λ : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) (hB : 1 ≤ Bc)
    (hR : 0 ≤ R) (hW : 0 ≤ Wb) (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ)
    (hLa : log ((La : ℝ) + 1) ≤ Λ) (hBc : log Bc ≤ Λ) :
    log (supB N La L h T P Bc R Wb) ≤ (N + 3) * Λ + log P + 8 * T * Λ +
      (R + La + h + 2) * (L + 1) * log 2 + R * Wb := by
  have hSt := one_le_stBound La L h T hB (mul_nonneg hR hW) (R := R)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hc : (0 : ℝ) < (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  unfold supB
  rw [log_mul hc.ne' (by positivity), log_mul (by positivity) (by positivity)]
  have := log_card_box3_le (N := N) hLa hL'
  have := log_stBound_le (La := La) (h := h) (Wb := Wb) hL hB hR hΛ hT hL' hBc
  linarith

lemma log_epsB_le {N La L h T R₁ P : ℕ} {Bc Wb δ' Λ : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hR₁ : 1 ≤ R₁) (hB : 1 ≤ Bc) (hW : 0 ≤ Wb) (hδ : 0 < δ') (hL' : log ((L : ℝ) + 1) ≤ Λ)
    (hLa : log ((La : ℝ) + 1) ≤ Λ) :
    log (epsB N La L h T R₁ P Bc Wb δ') ≤ (N + 3) * Λ + log P +
      log (stBound La L h T Bc R₁ Wb) + 2 + R₁ * L + log δ' := by
  have hSt := one_le_stBound La L h T hB (mul_nonneg (Nat.cast_nonneg R₁) hW) (R := R₁)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hR1 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hc : (0 : ℝ) < (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  unfold epsB
  rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp]
  have := log_card_box3_le (N := N) hLa hL'
  have h2 := log_two_lt_one
  have hRL : log ((R₁ : ℝ) * L) ≤ R₁ * L := log_le_self (by positivity)
  rw [log_mul (by positivity) (by positivity)] at hRL
  linarith

lemma log_bakerQB_le {La L h l m₀ V : ℕ} {Λ : ℝ} (hV : 1 ≤ V) (hm₀ : log m₀ ≤ Λ)
    (hL' : log ((L : ℝ) + 1) ≤ Λ) :
    log (bakerQB La L h l m₀ V : ℝ) ≤ m₀ * Λ + m₀ * log V +
      (l + La + h + 1) * (L + 1) * log 2 + m₀ * Λ := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  unfold bakerQB
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  have h0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  have e1 : log (m₀.factorial : ℝ) ≤ m₀ * Λ :=
    (log_factorial_le m₀).trans (mul_le_mul_of_nonneg_left hm₀ h0)
  have e2 : (m₀ : ℝ) * log ((L : ℝ) + 1) ≤ m₀ * Λ := mul_le_mul_of_nonneg_left hL' h0
  linarith

lemma log_houseBound3_le {N La L h R T : ℕ} {Ga Gb Λ : ℝ} (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb)
    (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hGbΛ : log Gb ≤ Λ) :
    log (houseBound3 N Ga Gb La L h R T) ≤ 7 * T * Λ + T * log (V3 R La h) +
      (R + La + h + 1) * (L + 1) * log 2 + (N + 1) * (R * L) * log Ga := by
  have hV1 : 1 ≤ V3 R La h := V3_pos R La h
  have hQB : (0 : ℝ) < bakerQB La L h R T (V3 R La h) := by
    have : 0 < bakerQB La L h R T (V3 R La h) := by
      unfold bakerQB
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
        (Nat.pow_pos (V3_pos R La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
    exact_mod_cast this
  have hGb0 : 0 < Gb := by linarith
  have hGa0 : 0 < Ga := by linarith
  unfold houseBound3
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul hQB.ne' (by positivity), log_pow, log_pow,
    log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  push_cast
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have e0 := log_natCast_add_one_le T
  have e1 := log_bakerQB_le (La := La) (L := L) (h := h) (l := R) hV1 hT hL'
  have hl2 := log_two_lt_one
  have hlogG0 : 0 ≤ log Gb := log_nonneg hGb
  have e2 : (T : ℝ) * log Gb ≤ T * Λ := mul_le_mul_of_nonneg_left hGbΛ hT0
  have e3 : (T : ℝ) * (log 2 + log ((L : ℝ) + 1) + log Gb) ≤ T * (1 + 2 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have e4 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
  nlinarith

lemma liouV_le {D N La L h R₁ T P : ℕ} {Bd Hα Hβ Λ : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hΛ : 1 ≤ Λ)
    (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hLa : log ((La : ℝ) + 1) ≤ Λ) :
    liouV D N La L h R₁ T P Bd Hα Hβ ≤ T * Bd + D * ((N + 3) * Λ + log P + 5 * T * Λ +
      T * log (V3 R₁ La h) + (R₁ + La + h + 1) * (L + 1) * log 2) + R₁ * L * Hα + T * Hβ +
      T * log (V3 R₁ La h) := by
  have hV1 : 1 ≤ V3 R₁ La h := V3_pos R₁ La h
  have hQB : 0 < bakerQB La L h R₁ T (V3 R₁ La h) := by
    unfold bakerQB
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
      (Nat.pow_pos (V3_pos R₁ La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
  have hc : 0 < (box3 N La L).card := by rw [card_box3]; positivity
  have hnat : 1 ≤ (box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnatr : (1 : ℝ) ≤ (((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T : ℕ) : ℝ) := by exact_mod_cast hnat
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQBr : (0 : ℝ) < bakerQB La L h R₁ T (V3 R₁ La h) := by exact_mod_cast hQB
  have hcr : (0 : ℝ) < (box3 N La L).card := by exact_mod_cast hc
  have hlog : log ((((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T : ℕ) : ℝ)) ≤ (N + 3) * Λ + log P + 5 * T * Λ + T * log (V3 R₁ La h) +
        (R₁ + La + h + 1) * (L + 1) * log 2 := by
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul hcr.ne' (by positivity), log_pow,
      log_mul (by positivity) (by positivity)]
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have e0 := log_natCast_add_one_le T
    have e1 := log_bakerQB_le (La := La) (L := L) (h := h) (l := R₁) hV1 hT hL'
    have e2 := log_card_box3_le (N := N) hLa hL'
    have hl2 := log_two_lt_one
    have hlogL : log (L : ℝ) ≤ Λ := (log_le_log (by linarith) (by linarith)).trans hL'
    have e3 : (T : ℝ) * (log 2 + log L) ≤ T * (1 + Λ) :=
      mul_le_mul_of_nonneg_left (by linarith) hT0
    have e4 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
    nlinarith
  unfold liouV
  rw [max_eq_left hnatr]
  have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg D)
  have hRL : ((R₁ * L : ℕ) : ℝ) * Hα = R₁ * L * Hα := by push_cast; ring
  linarith

lemma log_V3_le (l La h : ℕ) (hk : 1 ≤ La + h) :
    log (V3 l La h : ℝ) ≤ (La + h) * (log ((l + (La + h)) / (La + h)) + 8) := by
  have := log_binomCommonMultiple_le l (La + h) hk
  push_cast at this
  exact this

end Matveev.Baker

end
