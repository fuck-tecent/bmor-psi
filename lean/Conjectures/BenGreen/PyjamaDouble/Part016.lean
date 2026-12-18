import Conjectures.BenGreen.PyjamaDouble.Part015

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)












namespace OMA.Port25

open Complex ComplexConjugate Finset




set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma frac_on_fiber {p n s ℓ : ℕ} (hp : 0 < p) (hsn : s ≤ n) (hℓs : ℓ ≤ s) (X B yv lam w : ℕ)
    (hlam : yv % p ^ (s - ℓ) = lam) :
    ∃ k : ℤ, ((X * B ^ w * yv % p ^ n : ℕ) : ℝ) / (p : ℝ) ^ s =
      (B : ℝ) ^ w * (((X * (yv % p ^ s / p ^ (s - ℓ)) : ℕ) : ℝ) / ((p ^ ℓ : ℕ) : ℝ) +
        ((X * lam : ℕ) : ℝ) / (p : ℝ) ^ s) + k := by
  set r := yv % p ^ s with hr
  set z := r / p ^ (s - ℓ) with hz
  set Q := yv / p ^ s with hQ
  set M := X * B ^ w * yv with hM
  have hdvd : p ^ (s - ℓ) ∣ p ^ s := pow_dvd_pow p (Nat.sub_le s ℓ)
  have hrl : r % p ^ (s - ℓ) = lam := by rw [hr, Nat.mod_mod_of_dvd _ hdvd, hlam]
  have hr1 : r = lam + p ^ (s - ℓ) * z := by
    have := Nat.mod_add_div r (p ^ (s - ℓ)); rw [hrl] at this; exact this.symm
  have hy1 : yv = r + p ^ s * Q := by
    have := Nat.mod_add_div yv (p ^ s); exact this.symm
  have hM1 : M % p ^ n + p ^ n * (M / p ^ n) = M := Nat.mod_add_div M (p ^ n)
  set qM := M / p ^ n with hqM
  refine ⟨(X * B ^ w * Q : ℕ) - (p ^ (n - s) * qM : ℕ), ?_⟩
  have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hps : (p : ℝ) ^ s = (p : ℝ) ^ (s - ℓ) * (p : ℝ) ^ ℓ := by
    rw [← pow_add, Nat.sub_add_cancel hℓs]
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ s * (p : ℝ) ^ (n - s) := by
    rw [← pow_add, Nat.add_sub_cancel' hsn]
  have eM : ((M % p ^ n : ℕ) : ℝ) = (M : ℝ) - (p : ℝ) ^ n * (qM : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) hM1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at this
    linarith
  have eMv : (M : ℝ) = X * (B : ℝ) ^ w * ((lam : ℝ) + (p : ℝ) ^ (s - ℓ) * z + (p : ℝ) ^ s * Q) := by
    rw [hM, hy1, hr1]; push_cast; ring
  rw [eM, eMv]
  push_cast
  rw [hpn, hps]
  field_simp
  ring


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma mul_mod_inj {p ℓ X z₁ z₂ : ℕ} (hX : Nat.Coprime X p) (h1 : z₁ < p ^ ℓ) (h2 : z₂ < p ^ ℓ)
    (h : X * z₁ % p ^ ℓ = X * z₂ % p ^ ℓ) : z₁ = z₂ := by
  have hc : Nat.gcd (p ^ ℓ) X = 1 := by
    rw [Nat.gcd_comm]; exact (Nat.Coprime.pow_right ℓ hX)
  have hmod : z₁ ≡ z₂ [MOD p ^ ℓ] := Nat.ModEq.cancel_left_of_coprime hc h
  unfold Nat.ModEq at hmod
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod



namespace DigitPrime

variable {π : GaussianInt} {p : ℕ} (hπ : DigitPrime π p)
include hπ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma isUnit_Xfac {ρ : GaussianInt} (hρ2 : ¬ π ∣ star ρ) {n α β j : ℕ} (hn : 0 < n) :
    IsUnit (hπ.Xfac ρ n α β j) := by
  unfold Xfac
  have h1 := hπ.isUnit_re n
  have h2 : IsUnit (hπ.ψ n (star π)) := (hπ.isUnit_ψ_iff hn _).mpr hπ.not_dvd_star
  have h2' : IsUnit ((hπ.ψ n (star π))⁻¹) :=
    IsUnit.of_mul_eq_one_right _ (ZMod.mul_inv_of_unit _ h2)
  have h3 : IsUnit (hπ.ψ n (star ρ)) := (hπ.isUnit_ψ_iff hn _).mpr hρ2
  exact ((h1.mul (h2'.pow j)).mul (h2.pow _)).mul (h3.pow _)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma coprime_val_of_isUnit {n : ℕ} (hn : 0 < n) {X : ZMod (p ^ n)} (hX : IsUnit X) :
    Nat.Coprime X.val p := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hπ.prime.ne_zero⟩
  rw [← ZMod.natCast_zmod_val X, ZMod.isUnit_iff_coprime] at hX
  exact Nat.Coprime.coprime_dvd_right (dvd_pow_self p hn.ne') hX

omit hπ in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_rotOf {ρ : GaussianInt} (hρ0 : ((star ρ : GaussianInt) : ℂ) ≠ 0) :
    ‖(ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)‖ = 1 := by
  have h : ‖((star ρ : GaussianInt) : ℂ)‖ = ‖(ρ : ℂ)‖ := by
    rw [GaussianInt.toComplex_star, Complex.norm_conj]
  rw [norm_div, h, div_self]
  rw [← h]; exact norm_ne_zero_iff.mpr hρ0


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem minor_arc_core (hp5 : 5 ≤ p) {ρ : GaussianInt}
    (hρ1 : ¬ π ∣ ρ) (hρ2 : ¬ π ∣ star ρ) (hρ4 : ¬ star π ∣ star ρ)
    (hρ0 : ((star ρ : GaussianInt) : ℂ) ≠ 0)
    {n α β A L ℓ S H : ℕ} (hL : 0 < L) (hℓ : ℓ = 4 * L) (hS : S = (p - 1) * p ^ (ℓ - 1))
    (hSβ : S ≤ β) (hnA : n = 8 * (A + ℓ)) (hα : α = n - A)
    (hordA : orderOf (hπ.mult (star ρ) (n + 4)) = (p - 1) * p ^ (n + 3))
    (hordB : orderOf (((hπ.mult ρ n).val : ℕ) : ZMod (p ^ ℓ)) = S)
    {ε : ℝ} (hε : 0 < ε) (hH : 2 ≤ (H : ℝ) * ε ^ 2) (hHL : 25 * H ^ 3 < 4 * p ^ L)
    (hg : Real.sqrt 2 * ‖cellGen π ρ n α β‖ ≤ ε / 2)
    (w : ℂ) {N₀ a₁ b₁ a₂ b₂ v E : ℕ} (ha₁ : a₁ ≤ N₀) (hb₁ : b₁ ≤ N₀) (ha₂ : a₂ ≤ N₀)
    (hb₂ : b₂ ≤ N₀) (hE : (p - 1) * p ^ (n + 3) + β ≤ E) {q₂ : GaussianInt}
    (hq₂ : ¬ star π ∣ q₂)
    (he' : ‖(((star π) ^ v * (star ρ) ^ E * q₂ : GaussianInt) : ℂ) -
        (((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ a₁ *
            ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ b₁ -
          ((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ a₂ *
            ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ b₂) * w‖ <
        21 / 50 * ‖cellGen π ρ n α β‖) :
    ∃ a b : ℕ, a ≤ N₀ + v + (A + 4) + n ∧ b ≤ N₀ + (p - 1) * p ^ (n + 3) + S ∧
      ∃ k : ℤ, |(((π : ℂ) / ((star π : GaussianInt) : ℂ)) ^ a *
        ((ρ : ℂ) / ((star ρ : GaussianInt) : ℂ)) ^ b * w).re - k| < ε := by
  set σ : ℂ := (π : ℂ) / ((star π : GaussianInt) : ℂ) with hσ
  set τ : ℂ := (ρ : ℂ) / ((star ρ : GaussianInt) : ℂ) with hτ
  set g := cellGen π ρ n α β with hg_def
  set T := (p - 1) * p ^ (n + 3) with hT
  set j := v + (n - α + 4) with hj
  set q : ℂ := (((star π) ^ v * (star ρ) ^ E * q₂ : GaussianInt) : ℂ) with hq
  set r : ℂ := σ ^ a₁ * τ ^ b₁ - σ ^ a₂ * τ ^ b₂ with hr
  set e' : ℂ := r * w - q with he'_def
  have he'n : ‖e'‖ < 21 / 50 * ‖g‖ := by rw [he'_def, norm_sub_rev]; exact he'
  have hrw : r * w = q + e' := by rw [he'_def]; ring
  have hn0 : 0 < n := by omega
  have hαn : α ≤ n := by omega
  have hp0 : 0 < p := by omega
  
  have hA : ∀ l : ZMod (p ^ n), ∃ t < T, hπ.label ρ n α β (σ ^ j * τ ^ t * (q + e')) = l :=
    fun l => hπ.stepA hp5 hρ1 hρ4 hρ0 hαn hordA hE hq₂ he'n l
  
  set Z : Finset ℂ := ((range (N₀ + j + 1)) ×ˢ (range (N₀ + T + 1))).image
    (fun ab => σ ^ ab.1 * τ ^ ab.2 * w) with hZ
  have hmemZ : ∀ a b, a ≤ N₀ + j → b ≤ N₀ + T → σ ^ a * τ ^ b * w ∈ Z := by
    intro a b ha hb
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
  have hall : ∀ l : ZMod (p ^ n), ∃ x ∈ Z, ∃ x' ∈ Z, hπ.label ρ n α β (x - x') = l := by
    intro l
    obtain ⟨t, ht, hl⟩ := hA l
    refine ⟨σ ^ (j + a₁) * τ ^ (t + b₁) * w, hmemZ _ _ (by omega) (by omega),
      σ ^ (j + a₂) * τ ^ (t + b₂) * w, hmemZ _ _ (by omega) (by omega), ?_⟩
    rw [← hl, ← hrw]
    congr 1
    rw [hr]; ring
  
  have hcount := hπ.pow_le_four_mul_card_sq ρ n α β Z hall
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hπ.prime.ne_zero⟩
  set Yl := Z.image (hπ.label ρ n α β) with hYl
  set Yn : Finset ℕ := Yl.image ZMod.val with hYn
  have hYncard : Yn.card = Yl.card := Finset.card_image_of_injective _ (ZMod.val_injective (p ^ n))
  have hYnlt : ∀ y ∈ Yn, y < p ^ n := by
    intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact ZMod.val_lt x
  
  obtain ⟨s, hs1, hs2, lam, hfib⟩ := digit_pigeonhole hp5 hL (by rw [hnA, hℓ]) Yn hYnlt
    (by rw [hYncard]; exact hcount)
  rw [← hℓ] at hs1 hfib
  set F := digitFiber p s ℓ lam Yn with hF
  set j' := n - s with hj'
  set X := hπ.Xfac ρ n α β j' with hXdef
  have hXu : IsUnit X := hπ.isUnit_Xfac hρ2 hn0
  have hXc : Nat.Coprime X.val p := hπ.coprime_val_of_isUnit hn0 hXu
  have hX0 : X.val ≠ 0 := by
    intro h0; rw [h0, Nat.coprime_zero_left] at hXc; omega
  have hd : p ^ (s - ℓ) ∣ p ^ s := pow_dvd_pow p (Nat.sub_le s ℓ)
  have hFmem : ∀ r ∈ F, ∃ y ∈ Yn, y % p ^ (s - ℓ) = lam ∧ r = y % p ^ s := by
    intro r hr
    simp only [hF, digitFiber, Finset.mem_image, Finset.mem_filter] at hr
    obtain ⟨y, ⟨hy, hyl⟩, rfl⟩ := hr
    exact ⟨y, hy, hyl, rfl⟩
  have hzlt : ∀ r ∈ F, r / p ^ (s - ℓ) < p ^ ℓ := by
    intro r hr
    obtain ⟨y, _, _, rfl⟩ := hFmem r hr
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_cancel' (by omega : ℓ ≤ s)]
    exact Nat.mod_lt _ (by positivity)
  have hrinj : Set.InjOn (fun r => r / p ^ (s - ℓ)) F := by
    intro r₁ h₁ r₂ h₂ h
    obtain ⟨y₁, _, hy₁, rfl⟩ := hFmem r₁ h₁
    obtain ⟨y₂, _, hy₂, rfl⟩ := hFmem r₂ h₂
    have e1 := Nat.mod_add_div (y₁ % p ^ s) (p ^ (s - ℓ))
    have e2 := Nat.mod_add_div (y₂ % p ^ s) (p ^ (s - ℓ))
    rw [Nat.mod_mod_of_dvd _ hd, hy₁] at e1
    rw [Nat.mod_mod_of_dvd _ hd, hy₂] at e2
    simp only at h
    rw [← e1, ← e2, h]
  set Yd : Finset ℕ := F.image (fun r => X.val * (r / p ^ (s - ℓ))) with hYd
  have hYdinj : Set.InjOn (fun r => X.val * (r / p ^ (s - ℓ))) F := by
    intro r₁ h₁ r₂ h₂ h
    apply hrinj h₁ h₂
    simp only at h ⊢
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hX0) h
  have hYdcard : Yd.card = F.card := Finset.card_image_of_injOn hYdinj
  have hYdmod : Set.InjOn (· % p ^ ℓ) Yd := by
    intro y₁ h₁ y₂ h₂ h
    obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp h₂
    simp only at h ⊢
    rw [mul_mod_inj hXc (hzlt r₁ hr₁) (hzlt r₂ hr₂) h]
  
  set B := (hπ.mult ρ n).val with hB
  have hBinj : Set.InjOn (fun w : ℕ => ((B : ZMod (p ^ ℓ)) ^ w)) (Set.Iio S) := by
    rw [← hordB]; exact pow_injOn_Iio_orderOf
  have hYdbig : 25 * H ^ 3 < 4 * Yd.card := by rw [hYdcard]; omega
  set γ : ℝ := ((X.val * lam : ℕ) : ℝ) / (p : ℝ) ^ s with hγ
  obtain ⟨w', hw', y', hy', hclose⟩ :=
    discrete_core hp5 hS (by omega : 1 ≤ ℓ) hε hH hBinj γ Yd hYdmod hYdbig
  
  obtain ⟨r₀, hr₀F, rfl⟩ := Finset.mem_image.mp hy'
  obtain ⟨yv, hyvYn, hyvl, rfl⟩ := hFmem r₀ hr₀F
  obtain ⟨yl, hylYl, rfl⟩ := Finset.mem_image.mp hyvYn
  obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hylYl
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hxZ
  simp only [Finset.mem_product, Finset.mem_range] at hab
  
  set m := gaussFloor ((σ ^ a * τ ^ b * w) / g) with hm
  have hlabel : hπ.label ρ n α β (σ ^ a * τ ^ b * w) = hπ.ψ n m := rfl
  obtain ⟨k₁, hk₁⟩ := hπ.re_label_formula hρ2 hρ0 (n := n) (α := α) (β := β) (j := j') (w := w')
    hn0 (by omega) (by omega) (by omega) m
  have hnj : n - j' = s := by omega
  rw [hnj] at hk₁
  have hval : (X * hπ.mult ρ n ^ w' * hπ.ψ n m).val =
      X.val * B ^ w' * (hπ.ψ n m).val % p ^ n := by
    rw [← ZMod.val_natCast]
    congr 1
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hlabel] at hyvl
  obtain ⟨k₂, hk₂⟩ := frac_on_fiber hp0 (by omega : s ≤ n) (by omega : ℓ ≤ s) X.val B
    ((hπ.ψ n m).val) lam w' hyvl
  
  refine ⟨a + j', b + w', by omega, by omega, ?_⟩
  have hsplit : σ ^ (a + j') * τ ^ (b + w') * w =
      σ ^ j' * τ ^ w' * (g * m) + σ ^ j' * τ ^ w' * (σ ^ a * τ ^ b * w - g * m) := by
    rw [pow_add, pow_add]; ring
  have hg0 : g ≠ 0 := by
    simp only [hg_def, cellGen]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hπ.toComplex_star_ne_zero)
      (pow_ne_zero _ hρ0)) (pow_ne_zero _ hπ.toComplex_ne_zero)
  have hnear : ‖σ ^ a * τ ^ b * w - g * m‖ < Real.sqrt 2 * ‖g‖ := by
    have : σ ^ a * τ ^ b * w - g * m = g * ((σ ^ a * τ ^ b * w) / g - m) := by
      field_simp
    rw [this, norm_mul, mul_comm]
    exact mul_lt_mul_of_pos_right (norm_sub_gaussFloor_lt _) (norm_pos_iff.mpr hg0)
  have hunit : ‖σ ^ j' * τ ^ w'‖ = 1 := by
    rw [norm_mul, Complex.norm_pow, Complex.norm_pow, hσ, hπ.norm_sigma, hτ, norm_rotOf hρ0,
      one_pow, one_pow, one_mul]
  have hre2 : |(σ ^ j' * τ ^ w' * (σ ^ a * τ ^ b * w - g * m)).re| < ε / 2 := by
    calc |(σ ^ j' * τ ^ w' * (σ ^ a * τ ^ b * w - g * m)).re|
        ≤ ‖σ ^ j' * τ ^ w' * (σ ^ a * τ ^ b * w - g * m)‖ := Complex.abs_re_le_norm _
      _ = ‖σ ^ j' * τ ^ w' * (σ ^ a * τ ^ b * w - g * m)‖ := rfl
      _ = ‖σ ^ a * τ ^ b * w - g * m‖ := by rw [norm_mul, hunit, one_mul]
      _ < Real.sqrt 2 * ‖g‖ := hnear
      _ ≤ ε / 2 := hg
  refine ⟨round ((B : ℝ) ^ w' * (((X.val * ((hπ.ψ n m).val % p ^ s / p ^ (s - ℓ)) : ℕ) : ℝ) /
      ((p ^ ℓ : ℕ) : ℝ) + γ)) + k₁ + k₂, ?_⟩
  rw [← hγ] at hk₂
  have hc2 := hclose
  push_cast at hc2
  rw [hlabel] at hc2
  rw [hsplit, add_re, hk₁, hval, hk₂]
  push_cast
  rw [abs_lt] at hc2 hre2 ⊢
  constructor <;> linarith [hc2.1, hc2.2, hre2.1, hre2.2]

end DigitPrime

end OMA.Port25
