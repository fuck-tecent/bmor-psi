import Mathlib

namespace AntZneg2PrimeNormCriterionAux

private abbrev R := Zsqrtd (-2)

private lemma norm_eq (z : R) : z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  simp [Zsqrtd.norm]
  ring

private lemma norm_nonneg (z : R) : 0 ≤ z.norm := by
  rw [norm_eq]
  positivity

private lemma norm_eq_zero_iff (z : R) : z.norm = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [norm_eq] at h
    have hre : z.re = 0 := by nlinarith
    have him : z.im = 0 := by nlinarith
    ext <;> assumption
  · rintro rfl
    simp [Zsqrtd.norm]

private lemma norm_natAbs_eq_zero_iff (z : R) : z.norm.natAbs = 0 ↔ z = 0 := by
  rw [Int.natAbs_eq_zero, norm_eq_zero_iff]

private lemma norm_coe_nat (n : ℕ) : ((n : R)).norm = (n : ℤ) ^ 2 := by
  simp [Zsqrtd.norm]
  ring

private lemma mul_star_eq_norm (z : R) : z * star z = (z.norm : R) := by
  ext
  · simp [Zsqrtd.norm]
  · simp [Zsqrtd.norm]; ring

private lemma isUnit_iff_norm_eq_one (z : R) : IsUnit z ↔ z.norm = 1 := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := h
    have hm : (u : R).norm * (↑u⁻¹ : R).norm = 1 := by
      rw [← Zsqrtd.norm_mul, Units.mul_inv, Zsqrtd.norm_one]
    exact Int.eq_one_of_mul_eq_one_right (norm_nonneg (u : R)) hm
  · intro h
    refine isUnit_iff_exists_inv.mpr ⟨star z, ?_⟩
    rw [mul_star_eq_norm, h, Int.cast_one]

private lemma isUnit_iff_norm_natAbs_eq_one (z : R) : IsUnit z ↔ z.norm.natAbs = 1 := by
  rw [isUnit_iff_norm_eq_one]
  have h0 := norm_nonneg z
  omega

private theorem noZeroDivisorsR : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hn : a.norm * b.norm = 0 := by
      rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · exact Or.inl ((norm_eq_zero_iff a).mp ha)
    · exact Or.inr ((norm_eq_zero_iff b).mp hb)

private def roundDiv (a d : ℤ) : ℤ :=
  (2 * a + d) / (2 * d)

private lemma two_mul_sub_roundDiv_le (a d : ℤ) (hd : 0 < d) :
    |2 * (a - d * roundDiv a d)| ≤ d := by
  unfold roundDiv
  have h2d : 0 < 2 * d := by omega
  set q := (2 * a + d) / (2 * d)
  set r := (2 * a + d) % (2 * d)
  have hdiv : 2 * d * q + r = 2 * a + d := Int.mul_ediv_add_emod (2 * a + d) (2 * d)
  have hr0 : 0 ≤ r := Int.emod_nonneg (2 * a + d) (by omega)
  have hrl : r < 2 * d := Int.emod_lt_of_pos (2 * a + d) h2d
  rw [abs_le]
  constructor <;> linarith

private def quotR (a b : R) : R :=
  if b = 0 then 0
  else
    let p := a * star b
    let d := b.norm
    ⟨roundDiv p.re d, roundDiv p.im d⟩

private def remR (a b : R) : R :=
  a - b * quotR a b

private lemma norm_remR_lt (a b : R) (hb : b ≠ 0) :
    (remR a b).norm.natAbs < b.norm.natAbs := by
  have hd_pos : 0 < b.norm := by
    have h0 := norm_nonneg b
    have hne : b.norm ≠ 0 := mt (norm_eq_zero_iff b).mp hb
    omega
  set d := b.norm
  set p := a * star b
  have hq : quotR a b = ⟨roundDiv p.re d, roundDiv p.im d⟩ := by
    simp [quotR, hb, p, d]
  have hprod : remR a b * star b = ⟨p.re - d * roundDiv p.re d, p.im - d * roundDiv p.im d⟩ := by
    have h1 : remR a b * star b = a * star b - quotR a b * (b * star b) := by
      unfold remR
      ring
    rw [h1, mul_star_eq_norm, hq]
    ext <;> simp [p, d] <;> ring
  have hnorm_prod : (remR a b).norm * d =
      (p.re - d * roundDiv p.re d) ^ 2 + 2 * (p.im - d * roundDiv p.im d) ^ 2 := by
    have h2 := congrArg Zsqrtd.norm hprod
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h2
    rw [h2, norm_eq]
  have hre_bd := abs_le.mp (two_mul_sub_roundDiv_le p.re d hd_pos)
  have him_bd := abs_le.mp (two_mul_sub_roundDiv_le p.im d hd_pos)
  have h4 : 4 * ((remR a b).norm * d) < 4 * (d * d) := by
    rw [hnorm_prod]
    nlinarith [hre_bd.1, hre_bd.2, him_bd.1, him_bd.2]
  have hlt : (remR a b).norm < d := by nlinarith
  have hr0 := norm_nonneg (remR a b)
  omega

private lemma dvd_or_dvd_of_irreducible {z : R} (hz : Irreducible z) : Prime z := by
  classical
  have : NoZeroDivisors R := noZeroDivisorsR
  have hnz : z ≠ 0 := hz.ne_zero
  refine ⟨hnz, hz.not_isUnit, ?_⟩
  intro a b hab
  by_cases hza : z ∣ a
  · exact Or.inl hza
  · right
    let I : Set ℕ := {m : ℕ | 0 < m ∧ ∃ x y : R, (z * x + a * y).norm.natAbs = m}
    have hI : I.Nonempty := by
      refine ⟨z.norm.natAbs, ?_, 1, 0, by simp⟩
      have : z.norm.natAbs ≠ 0 := mt (norm_natAbs_eq_zero_iff z).mp hnz
      omega
    set m := Nat.find hI
    obtain ⟨hm_pos, x₀, y₀, hm_eq⟩ := Nat.find_spec hI
    set g := z * x₀ + a * y₀
    have hg0 : g ≠ 0 := by
      intro hg
      have : g.norm.natAbs = 0 := (norm_natAbs_eq_zero_iff g).mpr hg
      omega
    have hg_dvd : ∀ w : R, (∃ x y : R, z * x + a * y = w) → g ∣ w := by
      intro w ⟨x, y, hw⟩
      by_contra hnd
      have hrem_ne : remR w g ≠ 0 := by
        intro hr0
        apply hnd
        refine ⟨quotR w g, ?_⟩
        have : w - g * quotR w g = 0 := hr0
        linear_combination this
      have hrem_mem : (remR w g).norm.natAbs ∈ I := by
        refine ⟨?_, x - x₀ * quotR w g, y - y₀ * quotR w g, ?_⟩
        · have : (remR w g).norm.natAbs ≠ 0 := mt (norm_natAbs_eq_zero_iff _).mp hrem_ne
          omega
        · congr 1
          unfold remR
          rw [← hw]
          simp only [g]
          ring
      have hle : m ≤ (remR w g).norm.natAbs := Nat.find_min' hI hrem_mem
      have hlt := norm_remR_lt w g hg0
      omega
    have hgz : g ∣ z := hg_dvd z ⟨1, 0, by simp⟩
    have hga : g ∣ a := hg_dvd a ⟨0, 1, by simp⟩
    obtain ⟨v, hv⟩ := hgz
    rcases hz.isUnit_or_isUnit hv with hgu | hvu
    · obtain ⟨g_inv, hg_inv⟩ := isUnit_iff_exists_inv.mp hgu
      have h1 : z * (x₀ * g_inv) + a * (y₀ * g_inv) = 1 := by
        calc z * (x₀ * g_inv) + a * (y₀ * g_inv) = g * g_inv := by simp only [g]; ring
          _ = 1 := hg_inv
      have hb_eq : b = z * (x₀ * g_inv * b) + (a * b) * (y₀ * g_inv) := by
        calc b = 1 * b := (one_mul b).symm
          _ = (z * (x₀ * g_inv) + a * (y₀ * g_inv)) * b := by rw [h1]
          _ = z * (x₀ * g_inv * b) + (a * b) * (y₀ * g_inv) := by ring
      rw [hb_eq]
      exact dvd_add (dvd_mul_right z _) (dvd_mul_of_dvd_left hab _)
    · obtain ⟨v_inv, hv_inv⟩ := isUnit_iff_exists_inv.mp hvu
      have hzg : z ∣ g := ⟨v_inv, by rw [hv, mul_assoc, hv_inv, mul_one]⟩
      exact (hza (dvd_trans hzg hga)).elim

private lemma prime_of_norm_prime {z : R} (hp : z.norm.natAbs.Prime) : Prime z := by
  apply dvd_or_dvd_of_irreducible
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_norm_natAbs_eq_one]
    exact hp.ne_one
  · intro a b hab
    have hm : a.norm.natAbs * b.norm.natAbs = z.norm.natAbs := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab]
    rcases (Nat.dvd_prime hp).mp ⟨b.norm.natAbs, hm.symm⟩ with ha1 | haz
    · exact Or.inl ((isUnit_iff_norm_natAbs_eq_one a).mpr ha1)
    · right
      rw [isUnit_iff_norm_natAbs_eq_one]
      rw [haz] at hm
      have hpos := hp.pos
      nlinarith

private lemma isSquare_neg_two_zmod_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := legendreSym.at_neg_one (p := p) hp2
  have h2 := legendreSym.at_two (p := p) hp2
  have hmul : legendreSym p (-2 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (2 : ℤ) := by
    rw [show (-2 : ℤ) = (-1 : ℤ) * 2 by norm_num, legendreSym.mul]
  have hcast : ((-2 : ℤ) : ZMod p) = (-2 : ZMod p) := by norm_num
  have hne0 : (-2 : ZMod p) ≠ 0 := by
    intro h0
    have h20 : (2 : ZMod p) = 0 := by
      have := neg_eq_zero.mp h0
      simpa using this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge := hp.two_le
    omega
  have hsq : IsSquare (-2 : ZMod p) ↔ legendreSym p (-2 : ℤ) = 1 := by
    rw [← hcast, legendreSym.eq_one_iff p (by rwa [hcast])]
  rw [hsq, hmul, h1, h2]
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact (hp2 rfl).elim
    · exact h
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod8 with h | h | h | h
  · have h4 : (p : ZMod 4) = 1 := by
      rw [← ZMod.natCast_mod, show p % 4 = 1 by omega]; rfl
    have h8 : (p : ZMod 8) = 1 := by
      rw [← ZMod.natCast_mod, h]; rfl
    simp [h, ZMod.χ₄, ZMod.χ₈, h4, h8]
  · have h4 : (p : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, show p % 4 = 3 by omega]; rfl
    have h8 : (p : ZMod 8) = 3 := by
      rw [← ZMod.natCast_mod, h]; rfl
    simp [h, ZMod.χ₄, ZMod.χ₈, h4, h8]
  · have h4 : (p : ZMod 4) = 1 := by
      rw [← ZMod.natCast_mod, show p % 4 = 1 by omega]; rfl
    have h8 : (p : ZMod 8) = 5 := by
      rw [← ZMod.natCast_mod, h]; rfl
    simp [h, ZMod.χ₄, ZMod.χ₈, h4, h8]
  · have h4 : (p : ZMod 4) = 3 := by
      rw [← ZMod.natCast_mod, show p % 4 = 3 by omega]; rfl
    have h8 : (p : ZMod 8) = 7 := by
      rw [← ZMod.natCast_mod, h]; rfl
    simp [h, ZMod.χ₄, ZMod.χ₈, h4, h8]

private lemma no_norm_eq_inert_prime {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) (w : R) : w.norm ≠ (p : ℤ) := by
  intro hw
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hxy : w.re ^ 2 + 2 * w.im ^ 2 = (p : ℤ) := by
    rw [← norm_eq]; exact hw
  have hzmod : ((w.re : ZMod p) ^ 2) + 2 * ((w.im : ZMod p) ^ 2) = 0 := by
    have hcast := congrArg (fun t : ℤ => (t : ZMod p)) hxy
    simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, ZMod.natCast_self] using hcast
  have hy_ne : (w.im : ZMod p) ≠ 0 := by
    intro hy0
    have hpdvd_y : (p : ℤ) ∣ w.im := (ZMod.intCast_zmod_eq_zero_iff_dvd w.im p).mp hy0
    rw [hy0] at hzmod
    have hx0 : (w.re : ZMod p) = 0 := by
      have : (w.re : ZMod p) ^ 2 = 0 := by simpa using hzmod
      exact sq_eq_zero_iff.mp this
    have hpdvd_x : (p : ℤ) ∣ w.re := (ZMod.intCast_zmod_eq_zero_iff_dvd w.re p).mp hx0
    obtain ⟨a, ha⟩ := hpdvd_x
    obtain ⟨b, hb⟩ := hpdvd_y
    rw [ha, hb] at hxy
    have hp2_dvd : (p : ℤ) ^ 2 ∣ (p : ℤ) := ⟨a ^ 2 + 2 * b ^ 2, by linarith⟩
    have hle : (p : ℤ) ^ 2 ≤ (p : ℤ) := Int.le_of_dvd (by exact_mod_cast hp.pos) hp2_dvd
    have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    nlinarith
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(w.re : ZMod p) * (w.im : ZMod p)⁻¹, ?_⟩
    have h1 : ((w.re : ZMod p) * (w.im : ZMod p)⁻¹) * ((w.re : ZMod p) * (w.im : ZMod p)⁻¹) =
        ((w.re : ZMod p) ^ 2) * ((w.im : ZMod p) ^ 2)⁻¹ := by ring
    rw [h1]
    have hy2_ne : (w.im : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hy_ne
    have hre2 : (w.re : ZMod p) ^ 2 = -2 * (w.im : ZMod p) ^ 2 := by
      linear_combination hzmod
    rw [hre2, mul_assoc, mul_inv_cancel₀ hy2_ne, mul_one]
  have hiff := (isSquare_neg_two_zmod_iff hp hp2).mp hsq
  omega

private lemma prime_of_inert_prime_sq {z : R} {p : ℕ} (hp : p.Prime)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) (hnorm : z.norm = (p : ℤ) ^ 2) : Prime z := by
  apply dvd_or_dvd_of_irreducible
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_norm_eq_one, hnorm]
    have hge : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  · intro a b hab
    have hm : a.norm.natAbs * b.norm.natAbs = p ^ 2 := by
      have h1 : a.norm * b.norm = (p : ℤ) ^ 2 := by
        rw [← Zsqrtd.norm_mul, ← hab, hnorm]
      have h2 := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
    have ha_dvd : a.norm.natAbs ∣ p ^ 2 := ⟨b.norm.natAbs, hm.symm⟩
    rw [Nat.dvd_prime_pow hp] at ha_dvd
    obtain ⟨k, hk2, hak⟩ := ha_dvd
    interval_cases k
    · left
      rw [isUnit_iff_norm_natAbs_eq_one]
      simpa using hak
    · exfalso
      have ha_eq : a.norm = (p : ℤ) := by
        have h0 := norm_nonneg a
        have : a.norm.natAbs = p := by simpa using hak
        omega
      exact no_norm_eq_inert_prime hp hmod a ha_eq
    · right
      rw [isUnit_iff_norm_natAbs_eq_one]
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      rw [hak] at hm
      nlinarith

private lemma not_prime_two : ¬ Prime (2 : R) := by
  intro h2
  have heq : (2 : R) = -(⟨0, 1⟩ : R) * (⟨0, 1⟩ : R) := by
    ext <;> simp
  have hndvd : ¬ (2 : R) ∣ (⟨0, 1⟩ : R) := by
    rintro ⟨w, hw⟩
    have him := congrArg Zsqrtd.im hw
    simp at him
    omega
  have hdvd : (2 : R) ∣ (-(⟨0, 1⟩ : R)) * (⟨0, 1⟩ : R) := ⟨1, by rw [mul_one, heq]⟩
  rcases h2.dvd_or_dvd hdvd with h | h
  · exact hndvd (dvd_neg.mp h)
  · exact hndvd h

private lemma not_prime_split {p : ℕ} (hp : p.Prime) (hmod : p % 8 = 1 ∨ p % 8 = 3) :
    ¬ Prime (p : R) := by
  intro hprime
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-2 : ZMod p) := (isSquare_neg_two_zmod_iff hp hp2).mpr hmod
  obtain ⟨r, hr⟩ := hsq
  set a : ℤ := (r.val : ℤ)
  have hdvd_z : (p : ℤ) ∣ a ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ha : (a : ZMod p) = r := by simp [a]
    push_cast
    rw [ha, sq, ← hr]
    ring
  obtain ⟨k, hk⟩ := hdvd_z
  have hprod : (⟨a, 1⟩ : R) * (⟨a, -1⟩ : R) = (p : R) * (k : R) := by
    ext
    · simp
      linarith
    · simp
  have hdvd : (p : R) ∣ (⟨a, 1⟩ : R) * (⟨a, -1⟩ : R) := ⟨(k : R), hprod⟩
  rcases hprime.dvd_or_dvd hdvd with ⟨w, hw⟩ | ⟨w, hw⟩
  · have him := congrArg Zsqrtd.im hw
    simp at him
    have hd1 : (p : ℤ) ∣ 1 := ⟨w.im, by linarith⟩
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos hd1
    have hge : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    omega
  · have him := congrArg Zsqrtd.im hw
    simp at him
    have hd1 : (p : ℤ) ∣ -1 := ⟨w.im, by linarith⟩
    have hd1' : (p : ℤ) ∣ 1 := dvd_neg.mp hd1
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos hd1'
    have hge : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    omega

private lemma prime_dvd_list_prod {z : R} (hz : Prime z) :
    ∀ L : List ℕ, z ∣ (L.prod : R) → ∃ p ∈ L, z ∣ (p : R) := by
  intro L
  induction L with
  | nil =>
    intro h
    simp only [List.prod_nil, Nat.cast_one] at h
    exact (hz.not_isUnit (isUnit_of_dvd_one h)).elim
  | cons a t ih =>
    intro h
    simp only [List.prod_cons, Nat.cast_mul] at h
    rcases hz.dvd_or_dvd h with ha | ht
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨p, hp, hzp⟩ := ih ht
      exact ⟨p, List.mem_cons_of_mem a hp, hzp⟩

private lemma exists_prime_dvd_of_prime {z : R} (hz : Prime z) :
    ∃ p : ℕ, p.Prime ∧ z ∣ (p : R) := by
  have hdvd_norm : z ∣ (z.norm.natAbs : R) := by
    refine ⟨star z, ?_⟩
    rw [mul_star_eq_norm]
    have h0 := norm_nonneg z
    have hcast : ((z.norm.natAbs : ℤ) : R) = (z.norm : R) := by
      congr 1
      omega
    exact hcast.symm ▸ rfl
  have hne0 : z.norm.natAbs ≠ 0 := mt (norm_natAbs_eq_zero_iff z).mp hz.ne_zero
  have hprod : (z.norm.natAbs.primeFactorsList.prod : R) = (z.norm.natAbs : R) := by
    rw [Nat.prod_primeFactorsList hne0]
  rw [← hprod] at hdvd_norm
  obtain ⟨p, hp_mem, hzp⟩ := prime_dvd_list_prod hz _ hdvd_norm
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp_mem, hzp⟩

private lemma prime_norm_criterion (z : R) :
    Prime z ↔
      (z.norm.natAbs.Prime ∨
        ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ z.norm = (p : ℤ) ^ 2) := by
  constructor
  · intro hz
    obtain ⟨p, hp, ⟨w, hw⟩⟩ := exists_prime_dvd_of_prime hz
    have hmul : z.norm.natAbs * w.norm.natAbs = p ^ 2 := by
      have h1 : z.norm * w.norm = (p : ℤ) ^ 2 := by
        rw [← Zsqrtd.norm_mul, ← hw, norm_coe_nat]
      have h2 := congrArg Int.natAbs h1
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h2
    have hdvd : z.norm.natAbs ∣ p ^ 2 := ⟨w.norm.natAbs, hmul.symm⟩
    rw [Nat.dvd_prime_pow hp] at hdvd
    obtain ⟨k, hk2, hzk⟩ := hdvd
    interval_cases k
    · exfalso
      have h1 : z.norm.natAbs = 1 := by simpa using hzk
      exact hz.not_isUnit ((isUnit_iff_norm_natAbs_eq_one z).mpr h1)
    · left
      rw [pow_one] at hzk
      rw [hzk]
      exact hp
    · right
      have hw1 : w.norm.natAbs = 1 := by
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        rw [hzk] at hmul
        nlinarith
      have hwu : IsUnit w := (isUnit_iff_norm_natAbs_eq_one w).mpr hw1
      have hp_prime : Prime (p : R) := by
        rw [hw]
        exact (associated_mul_unit_right z w hwu).prime hz
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact not_prime_two (by simpa using hp_prime)
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | h
        · exact (hp2 rfl).elim
        · exact h
      have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
      have h57 : p % 8 = 5 ∨ p % 8 = 7 := by
        rcases hmod8 with h | h | h | h
        · exact (not_prime_split hp (Or.inl h) hp_prime).elim
        · exact (not_prime_split hp (Or.inr h) hp_prime).elim
        · exact Or.inl h
        · exact Or.inr h
      have hzn : z.norm = (p : ℤ) ^ 2 := by
        rw [← Int.natAbs_of_nonneg (norm_nonneg z), hzk]
        push_cast
        rfl
      exact ⟨p, hp, h57, hzn⟩
  · rintro (hnp | ⟨p, hp, hmod, hnorm⟩)
    · exact prime_of_norm_prime hnp
    · exact prime_of_inert_prime_sq hp hmod hnorm

end AntZneg2PrimeNormCriterionAux

theorem Conjectures.Goldbach.AntZneg2PrimeNormCriterion : (by
  classical
  exact ∀ z : Zsqrtd (-2),
    Prime z ↔
      (z.norm.natAbs.Prime ∨
        ∃ p : ℕ, p.Prime ∧ (p % 8 = 5 ∨ p % 8 = 7) ∧ z.norm = (p : ℤ) ^ 2)) := by
  classical
  exact AntZneg2PrimeNormCriterionAux.prime_norm_criterion
