import Mathlib
import Conjectures.PrimeCertificates.CmSingleField.Eis

namespace CmSingleFieldAux

open Eis

namespace Jacobi

def ζ : Eis := -ω

theorem ζ_pow_six : ζ ^ 6 = 1 := by
  apply Eis.ext <;> simp [ζ, ω, pow_succ]

theorem ζ_pow_three : ζ ^ 3 = -1 := by
  apply Eis.ext <;> simp [ζ, ω, pow_succ]

theorem ζ_pow_two : ζ ^ 2 = ω ^ 2 := by
  apply Eis.ext <;> simp [ζ, ω, pow_succ]

theorem ζ_pow_four : ζ ^ 4 = ω := by
  apply Eis.ext <;> simp [ζ, ω, pow_succ]

theorem conj_ζ : conj ζ = ζ ^ 5 := by
  apply Eis.ext <;> simp [ζ, ω, conj, pow_succ]

theorem ζ_mul_conj : ζ * conj ζ = 1 := by
  apply Eis.ext <;> simp [ζ, ω, conj]

theorem normN_ζ : normN ζ = 1 := rfl

theorem ζ_pow_eq_of_mod_six {m n : ℕ} (h : m % 6 = n % 6) : ζ ^ m = ζ ^ n := by
  have hred : ∀ k : ℕ, ζ ^ k = ζ ^ (k % 6) := by
    intro k
    have hdiv : k = 6 * (k / 6) + k % 6 := (Nat.div_add_mod k 6).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, ζ_pow_six, one_pow, one_mul]
  rw [hred m, hred n, h]

section PrimeQ

variable {q : ℕ} [Fact q.Prime]

theorem exists_gen_units :
    ∃ g : (ZMod q)ˣ, (∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) ∧ orderOf g = q - 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : q.Prime)]
  have hord : orderOf g = q - 1 := by
    rw [← hcard, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  refine ⟨g, ?_, hord⟩
  intro u
  have hu : u ∈ Subgroup.zpowers g := hg u
  rw [Subgroup.mem_zpowers_iff] at hu
  obtain ⟨k, rfl⟩ := hu
  have hpos : 0 < orderOf g := by
    have hp := (Fact.out : q.Prime).two_le
    omega
  refine ⟨(k % (orderOf g : ℤ)).toNat, ?_⟩
  have hnn : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by omega)
  have hcast : (((k % (orderOf g : ℤ)).toNat : ℕ) : ℤ) = k % (orderOf g : ℤ) :=
    Int.toNat_of_nonneg hnn
  rw [← zpow_natCast, hcast]
  have hdiv : k = (orderOf g : ℤ) * (k / (orderOf g : ℤ)) + k % (orderOf g : ℤ) :=
    (Int.mul_ediv_add_emod k (orderOf g : ℤ)).symm
  conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, one_mul]

private theorem pow_eq_mod_order {g : (ZMod q)ˣ} (hord : orderOf g = q - 1)
    {m n : ℕ} (h : g ^ m = g ^ n) : m % (q - 1) = n % (q - 1) := by
  have h1 : g ^ (m % (q - 1)) = g ^ (n % (q - 1)) := by
    rw [← hord, pow_mod_orderOf, pow_mod_orderOf, h]
  have hpos : 0 < q - 1 := by have := (Fact.out : q.Prime).two_le; omega
  have hm : m % (q - 1) < orderOf g := by rw [hord]; exact Nat.mod_lt m hpos
  have hn : n % (q - 1) < orderOf g := by rw [hord]; exact Nat.mod_lt n hpos
  have hlt_inj : ∀ {x y : ℕ}, x < orderOf g → y < orderOf g → g ^ x = g ^ y → x = y := by
    intro x y hx hy hxy
    have haux : ∀ {u v : ℕ}, u ≤ v → v < orderOf g → g ^ u = g ^ v → u = v := by
      intro u v huv hv h1
      have hsub : g ^ (v - u) = 1 := by
        apply mul_left_cancel (a := g ^ u)
        rw [← pow_add, Nat.add_sub_cancel' huv, mul_one, h1]
      have hd : orderOf g ∣ v - u := orderOf_dvd_of_pow_eq_one hsub
      have h0 : v - u = 0 := by
        rcases Nat.eq_zero_or_pos (v - u) with h | h
        · exact h
        · have := Nat.le_of_dvd h hd; omega
      omega
    rcases le_total x y with hle | hle
    · exact haux hle hy hxy
    · exact (haux hle hx hxy.symm).symm
  exact hlt_inj hm hn h1

private theorem mod_six_of_pow_eq (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ} (hord : orderOf g = q - 1)
    {m n : ℕ} (h : g ^ m = g ^ n) : m % 6 = n % 6 := by
  have hmod := pow_eq_mod_order hord h
  obtain ⟨r, hr⟩ := hq6
  have h1 : ∀ k : ℕ, (k % (q - 1)) % 6 = k % 6 := by
    intro k
    rw [hr, Nat.mod_mul_right_mod]
  rw [← h1 m, ← h1 n, hmod]

noncomputable def χu (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (u : (ZMod q)ˣ) : Eis :=
  ζ ^ Classical.choose (hgen u)

private theorem χu_pow (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) (k : ℕ) :
    χu g hgen (g ^ k) = ζ ^ k := by
  dsimp only [χu]
  apply ζ_pow_eq_of_mod_six
  exact mod_six_of_pow_eq hq6 hord (Classical.choose_spec (hgen (g ^ k)))

private theorem χu_mul (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1)
    (u v : (ZMod q)ˣ) : χu g hgen (u * v) = χu g hgen u * χu g hgen v := by
  obtain ⟨m, rfl⟩ := hgen u
  obtain ⟨n, rfl⟩ := hgen v
  rw [← pow_add, χu_pow hq6 hgen hord, χu_pow hq6 hgen hord, χu_pow hq6 hgen hord, pow_add]

private theorem χu_one (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) :
    χu g hgen 1 = 1 := by
  have := χu_pow hq6 hgen hord 0
  simpa using this

private theorem χu_conj (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (u : (ZMod q)ˣ) : conj (χu g hgen u) = (χu g hgen u) ^ 5 := by
  dsimp only [χu]
  rw [conj_pow, conj_ζ, ← pow_mul, mul_comm, pow_mul]

private theorem χu_mul_conj (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (u : (ZMod q)ˣ) : χu g hgen u * conj (χu g hgen u) = 1 := by
  dsimp only [χu]
  rw [conj_pow, ← mul_pow, ζ_mul_conj, one_pow]

private theorem χu_normN (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (u : (ZMod q)ˣ) : normN (χu g hgen u) = 1 := by
  dsimp only [χu]
  rw [normN_pow, normN_ζ, one_pow]

noncomputable def χ (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (x : ZMod q) : Eis :=
  if hx : x = 0 then 0 else χu g hgen (Units.mk0 x hx)

noncomputable def χ₂ (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (x : ZMod q) : Eis :=
  if hx : x = 0 then 0 else (χu g hgen (Units.mk0 x hx)) ^ 3

noncomputable def χ₃ (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (x : ZMod q) : Eis :=
  if hx : x = 0 then 0 else (χu g hgen (Units.mk0 x hx)) ^ 2

private theorem χ_zero (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) :
    χ g hgen 0 = 0 := by simp [χ]

private theorem χ₂_zero (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) :
    χ₂ g hgen 0 = 0 := by simp [χ₂]

private theorem χ₃_zero (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) :
    χ₃ g hgen 0 = 0 := by simp [χ₃]

private theorem χ_unit (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (u : (ZMod q)ˣ) : χ g hgen (u : ZMod q) = χu g hgen u := by
  have hu : (u : ZMod q) ≠ 0 := u.ne_zero
  simp [χ, hu]

private theorem χ₂_unit (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (u : (ZMod q)ˣ) : χ₂ g hgen (u : ZMod q) = (χu g hgen u) ^ 3 := by
  have hu : (u : ZMod q) ≠ 0 := u.ne_zero
  simp [χ₂, hu]

private theorem χ₃_unit (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (u : (ZMod q)ˣ) : χ₃ g hgen (u : ZMod q) = (χu g hgen u) ^ 2 := by
  have hu : (u : ZMod q) ≠ 0 := u.ne_zero
  simp [χ₃, hu]

private theorem χ_mul (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1)
    (x y : ZMod q) : χ g hgen (x * y) = χ g hgen x * χ g hgen y := by
  by_cases hx : x = 0
  · subst hx; simp [χ]
  · by_cases hy : y = 0
    · subst hy; simp [χ]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [χ, hx, hy, hxy, ↓reduceDIte]
      have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; rfl
      rw [hu, χu_mul hq6 hgen hord]

private theorem χ₂_mul (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1)
    (x y : ZMod q) : χ₂ g hgen (x * y) = χ₂ g hgen x * χ₂ g hgen y := by
  by_cases hx : x = 0
  · subst hx; simp [χ₂]
  · by_cases hy : y = 0
    · subst hy; simp [χ₂]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [χ₂, hx, hy, hxy, ↓reduceDIte]
      have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; rfl
      rw [hu, χu_mul hq6 hgen hord, mul_pow]

private theorem χ₃_mul (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1)
    (x y : ZMod q) : χ₃ g hgen (x * y) = χ₃ g hgen x * χ₃ g hgen y := by
  by_cases hx : x = 0
  · subst hx; simp [χ₃]
  · by_cases hy : y = 0
    · subst hy; simp [χ₃]
    · have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [χ₃, hx, hy, hxy, ↓reduceDIte]
      have hu : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; rfl
      rw [hu, χu_mul hq6 hgen hord, mul_pow]

private theorem conj_χ₂ (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (x : ZMod q) : conj (χ₂ g hgen x) = χ₂ g hgen x := by
  by_cases hx : x = 0
  · subst hx; apply Eis.ext <;> simp [χ₂, conj]
  · simp only [χ₂, hx, ↓reduceDIte, χu]
    rw [conj_pow, conj_pow, conj_ζ]
    have h1 : (ζ ^ 5) ^ Classical.choose (hgen (Units.mk0 x hx)) =
        (ζ ^ Classical.choose (hgen (Units.mk0 x hx))) ^ 5 := by
      rw [← pow_mul, mul_comm, pow_mul]
    rw [h1, ← pow_mul, ← pow_mul]
    rw [← pow_mul]
    apply ζ_pow_eq_of_mod_six
    omega

private theorem χ₂_sq (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    {x : ZMod q} (hx : x ≠ 0) : (χ₂ g hgen x) ^ 2 = 1 := by
  simp only [χ₂, hx, ↓reduceDIte, χu]
  rw [← pow_mul, ← pow_mul, mul_comm _ 6, pow_mul, ζ_pow_six, one_pow]

private theorem χ₃_mul_conj (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    {x : ZMod q} (hx : x ≠ 0) : χ₃ g hgen x * conj (χ₃ g hgen x) = 1 := by
  simp only [χ₃, hx, ↓reduceDIte]
  rw [conj_pow, ← mul_pow, χu_mul_conj, one_pow]

private theorem χ₃_mul_χ₂ (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u)
    (x : ZMod q) : χ₃ g hgen x * χ₂ g hgen x = conj (χ g hgen x) := by
  by_cases hx : x = 0
  · subst hx; apply Eis.ext <;> simp [χ, χ₂, χ₃, conj]
  · simp only [χ, χ₂, χ₃, hx, ↓reduceDIte, χu_conj]
    ring

private theorem sum_char_eq_zero {f : ZMod q → Eis} (hmul : ∀ x y, f (x * y) = f x * f y)
    {a : ZMod q} (ha0 : a ≠ 0) (hfa : f a ≠ 1) :
    ∑ x : ZMod q, f x = 0 := by
  set S := ∑ x : ZMod q, f x
  have hbij : ∑ x : ZMod q, f (a * x) = S := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha0) _ _ (fun _ => rfl)
  have h1 : f a * S = S := by
    rw [Finset.mul_sum]
    conv_lhs => arg 2; ext x; rw [← hmul a x]
    exact hbij
  have h2 : (f a - 1) * S = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hfa)

private theorem sum_χ₂ (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) :
    ∑ x : ZMod q, χ₂ g hgen x = 0 := by
  apply sum_char_eq_zero (χ₂_mul hq6 hgen hord) g.ne_zero
  have hg1 : χu g hgen g = ζ := by simpa using χu_pow hq6 hgen hord 1
  rw [χ₂_unit, hg1, ζ_pow_three]
  intro h; have := congrArg Eis.a h; simp at this

private theorem sum_χ₃ (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) :
    ∑ x : ZMod q, χ₃ g hgen x = 0 := by
  apply sum_char_eq_zero (χ₃_mul hq6 hgen hord) g.ne_zero
  have hg1 : χu g hgen g = ζ := by simpa using χu_pow hq6 hgen hord 1
  rw [χ₃_unit, hg1, ζ_pow_two]
  intro h; have := congrArg Eis.a h; simp [ω, sq] at this

private theorem sum_conj_χ (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) :
    ∑ x : ZMod q, conj (χ g hgen x) = 0 := by
  apply sum_char_eq_zero (fun x y => by rw [χ_mul hq6 hgen hord, Eis.conj_mul]) g.ne_zero
  have hg1 : χu g hgen g = ζ := by simpa using χu_pow hq6 hgen hord 1
  rw [χ_unit, hg1, conj_ζ]
  intro h; have := congrArg Eis.b h; simp [ζ, ω, pow_succ] at this

private theorem card_sq_eq (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) (a : ZMod q) :
    ((Finset.univ.filter (fun y : ZMod q => y ^ 2 = a)).card : Eis) = 1 + χ₂ g hgen a := by
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
    have hq7 : 7 ≤ q := by
      have hp := (Fact.out : q.Prime).two_le
      obtain ⟨r, hr⟩ := hq6
      have hrpos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        rw [hr0] at hr; omega
      omega
    have := Nat.le_of_dvd (by decide) hd
    omega
  by_cases ha : a = 0
  · subst ha
    have hfilt : Finset.univ.filter (fun y : ZMod q => y ^ 2 = 0) = {0} := by
      ext y; simp
    rw [hfilt, Finset.card_singleton, χ₂_zero]; simp
  · obtain ⟨k, hk⟩ := hgen (Units.mk0 a ha)
    have ha_eq : a = ((g ^ k : (ZMod q)ˣ) : ZMod q) := by rw [hk]; rfl
    rw [ha_eq, χ₂_unit, χu_pow hq6 hgen hord k]
    by_cases hev : Even k
    · obtain ⟨m, rfl⟩ := hev
      have hζ : (ζ ^ (m + m)) ^ 3 = 1 := by
        rw [← pow_mul, show (m + m) * 3 = 6 * m by ring, pow_mul, ζ_pow_six, one_pow]
      rw [hζ]
      set r : ZMod q := ((g ^ m : (ZMod q)ˣ) : ZMod q)
      have hr0 : r ≠ 0 := (g ^ m).ne_zero
      have hr2 : r ^ 2 = ((g ^ (m + m) : (ZMod q)ˣ) : ZMod q) := by
        dsimp only [r]; push_cast; rw [sq, pow_add]
      have hne : r ≠ -r := by
        intro h
        have h2r : (2 : ZMod q) * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp h2r).elim h2ne0 hr0
      have hfilt : Finset.univ.filter (fun y : ZMod q => y ^ 2 = ((g ^ (m + m) : (ZMod q)ˣ) : ZMod q)) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [← hr2, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hfilt, Finset.card_pair hne]; push_cast; ring
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
      obtain ⟨m, rfl⟩ := hodd
      have hζ : (ζ ^ (2 * m + 1)) ^ 3 = -1 := by
        rw [← pow_mul, show (2 * m + 1) * 3 = 6 * m + 3 by ring, pow_add, pow_mul,
            ζ_pow_six, one_pow, one_mul, ζ_pow_three]
      rw [hζ]
      have hempty : Finset.univ.filter (fun y : ZMod q => y ^ 2 = ((g ^ (2 * m + 1) : (ZMod q)ˣ) : ZMod q)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        have hy0 : y ≠ 0 := by
          intro h0; subst h0; simp at hy
          exact (g ^ (2 * m + 1)).ne_zero hy.symm
        obtain ⟨j, hj⟩ := hgen (Units.mk0 y hy0)
        have hpow : g ^ (2 * j) = g ^ (2 * m + 1) := by
          apply Units.ext
          have hy_eq : y = ((g ^ j : (ZMod q)ˣ) : ZMod q) := by rw [hj]; rfl
          rw [hy_eq] at hy
          simpa [mul_comm 2 j, pow_mul] using hy
        have hmod := mod_six_of_pow_eq hq6 hord hpow
        omega
      rw [hempty, Finset.card_empty]; simp

private theorem card_cube_eq (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) (a : ZMod q) :
    ((Finset.univ.filter (fun x : ZMod q => x ^ 3 = a)).card : Eis) =
      1 + χ₃ g hgen a + conj (χ₃ g hgen a) := by
  by_cases ha : a = 0
  · subst ha
    have hfilt : Finset.univ.filter (fun x : ZMod q => x ^ 3 = 0) = {0} := by
      ext x; simp [pow_eq_zero_iff (by decide : 3 ≠ 0)]
    rw [hfilt, Finset.card_singleton, χ₃_zero]
    apply Eis.ext <;> simp [conj]
  · obtain ⟨k, hk⟩ := hgen (Units.mk0 a ha)
    have ha_eq : a = ((g ^ k : (ZMod q)ˣ) : ZMod q) := by rw [hk]; rfl
    rw [ha_eq, χ₃_unit, χu_pow hq6 hgen hord k]
    by_cases h3k : 3 ∣ k
    · obtain ⟨m, rfl⟩ := h3k
      have hζ : (ζ ^ (3 * m)) ^ 2 = 1 := by
        rw [← pow_mul, show 3 * m * 2 = 6 * m by ring, pow_mul, ζ_pow_six, one_pow]
      rw [hζ]
      set d := (q - 1) / 3
      have hd3 : 3 * d = q - 1 := by
        obtain ⟨r, hr⟩ := hq6; omega
      have hdpos : 0 < d := by
        obtain ⟨r, hr⟩ := hq6
        have hp := (Fact.out : q.Prime).two_le
        omega
      set x0 : ZMod q := ((g ^ m : (ZMod q)ˣ) : ZMod q)
      set x1 : ZMod q := ((g ^ (m + d) : (ZMod q)ˣ) : ZMod q)
      set x2 : ZMod q := ((g ^ (m + 2 * d) : (ZMod q)ˣ) : ZMod q)
      have hmod_ne : ∀ {a b : ℕ}, 0 < b → b < 3 * d → (a + b) % (3 * d) ≠ a % (3 * d) := by
        intro a b hb hbn heq
        have h1 : 3 * d * (a / (3 * d)) + a % (3 * d) = a := Nat.div_add_mod a (3 * d)
        have h2 : 3 * d * ((a + b) / (3 * d)) + (a + b) % (3 * d) = a + b := Nat.div_add_mod (a + b) (3 * d)
        have hdiff : 3 * d * ((a + b) / (3 * d)) = 3 * d * (a / (3 * d)) + b := by omega
        have hlt : a / (3 * d) < (a + b) / (3 * d) := by nlinarith
        nlinarith
      have hne01 : x0 ≠ x1 := by
        intro h
        have hu : g ^ m = g ^ (m + d) := Units.ext h
        have hmod := pow_eq_mod_order hord hu
        rw [← hd3] at hmod
        exact hmod_ne hdpos (by omega) hmod.symm
      have hne02 : x0 ≠ x2 := by
        intro h
        have hu : g ^ m = g ^ (m + 2 * d) := Units.ext h
        have hmod := pow_eq_mod_order hord hu
        rw [← hd3] at hmod
        exact hmod_ne (by omega) (by omega) hmod.symm
      have hne12 : x1 ≠ x2 := by
        intro h
        have hu : g ^ (m + d) = g ^ (m + 2 * d) := Units.ext h
        have hmod := pow_eq_mod_order hord hu
        rw [← hd3, show m + 2 * d = (m + d) + d by omega] at hmod
        exact hmod_ne hdpos (by omega) hmod.symm
      have hfilt : Finset.univ.filter (fun x : ZMod q => x ^ 3 = ((g ^ (3 * m) : (ZMod q)ˣ) : ZMod q)) =
          {x0, x1, x2} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hx0 : x ≠ 0 := by
            intro h0; subst h0; simp at hx
            exact (g ^ (3 * m)).ne_zero hx.symm
          obtain ⟨j, hj⟩ := hgen (Units.mk0 x hx0)
          have hpow : g ^ (3 * j) = g ^ (3 * m) := by
            apply Units.ext
            have hx_eq : x = ((g ^ j : (ZMod q)ˣ) : ZMod q) := by rw [hj]; rfl
            rw [hx_eq] at hx
            simpa [pow_mul, mul_comm] using hx
          have hmod := pow_eq_mod_order hord hpow
          have h3j : (3 * j) % (3 * d) = (3 * m) % (3 * d) := by rwa [hd3]
          have hjd : j % d = m % d := by
            rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3j
            omega
          have hcases : j % (3 * d) = m % (3 * d) ∨
              j % (3 * d) = (m + d) % (3 * d) ∨
              j % (3 * d) = (m + 2 * d) % (3 * d) := by
            set rj := j % (3 * d)
            set rm := m % (3 * d)
            have hrj_lt : rj < 3 * d := Nat.mod_lt j (by omega)
            have hrm_lt : rm < 3 * d := Nat.mod_lt m (by omega)
            have hqj : rj / d < 3 := by
              rw [Nat.div_lt_iff_lt_mul hdpos]; omega
            have hqm : rm / d < 3 := by
              rw [Nat.div_lt_iff_lt_mul hdpos]; omega
            have hrj_eq : d * (rj / d) + rj % d = rj := Nat.div_add_mod rj d
            have hrm_eq : d * (rm / d) + rm % d = rm := Nat.div_add_mod rm d
            have hrem_eq : rj % d = rm % d := by
              dsimp only [rj, rm]
              rw [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod, hjd]
            have hmod_add : ∀ k : ℕ, (m + k * d) % (3 * d) = (rm + k * d) % (3 * d) := by
              intro k
              dsimp only [rm]
              conv_lhs => rw [Nat.add_mod]
              conv_rhs => rw [Nat.add_mod]
              rw [Nat.mod_mod]
            rw [show m + d = m + 1 * d by omega, hmod_add 1, one_mul, hmod_add 2]
            have hrem_lt : rm % d < d := Nat.mod_lt rm hdpos
            generalize h1 : rj / d = qj at hqj hrj_eq
            generalize h2 : rm / d = qm at hqm hrm_eq
            interval_cases qj <;> interval_cases qm
            · left; omega
            · right; right
              rw [show rm + 2 * d = rj + 3 * d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrj_lt]
            · right; left
              rw [show rm + d = rj + 3 * d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrj_lt]
            · right; left
              rw [show rm + d = rj by omega, Nat.mod_eq_of_lt hrj_lt]
            · left; omega
            · right; right
              rw [show rm + 2 * d = rj + 3 * d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hrj_lt]
            · right; right
              rw [show rm + 2 * d = rj by omega, Nat.mod_eq_of_lt hrj_lt]
            · right; left
              rw [show rm + d = rj by omega, Nat.mod_eq_of_lt hrj_lt]
            · left; omega
          have hge : ∀ n : ℕ, j % (3 * d) = n % (3 * d) → x = ((g ^ n : (ZMod q)ˣ) : ZMod q) := by
            intro n hn
            have hx_eq : x = ((g ^ j : (ZMod q)ˣ) : ZMod q) := by rw [hj]; rfl
            rw [hx_eq]
            congr 1
            rw [← pow_mod_orderOf g j, ← pow_mod_orderOf g n, hord, ← hd3, hn]
          rcases hcases with h | h | h
          · left; exact hge m h
          · right; left; exact hge (m + d) h
          · right; right; exact hge (m + 2 * d) h
        · rintro (rfl | rfl | rfl)
          · dsimp only [x0]; push_cast; rw [← pow_mul, mul_comm]
          · dsimp only [x1]
            have hu : (g ^ (m + d)) ^ 3 = g ^ (3 * m) := by
              rw [← pow_mul, show (m + d) * 3 = 3 * m + (q - 1) by omega, pow_add, ← hord,
                  pow_orderOf_eq_one, mul_one]
            exact_mod_cast congrArg Units.val hu
          · dsimp only [x2]
            have hu : (g ^ (m + 2 * d)) ^ 3 = g ^ (3 * m) := by
              rw [← pow_mul, show (m + 2 * d) * 3 = 3 * m + (q - 1) * 2 by omega, pow_add,
                  pow_mul g (q - 1) 2, ← hord, pow_orderOf_eq_one, one_pow, mul_one]
            exact_mod_cast congrArg Units.val hu
      rw [hfilt, Finset.card_insert_of_notMem (by simp [hne01, hne02]),
          Finset.card_pair hne12]
      apply Eis.ext <;> simp [conj]
    · have hempty : Finset.univ.filter (fun x : ZMod q => x ^ 3 = ((g ^ k : (ZMod q)ˣ) : ZMod q)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        have hx0 : x ≠ 0 := by
          intro h0; subst h0; simp at hx
          exact (g ^ k).ne_zero hx.symm
        obtain ⟨j, hj⟩ := hgen (Units.mk0 x hx0)
        have hpow : g ^ (3 * j) = g ^ k := by
          apply Units.ext
          have hx_eq : x = ((g ^ j : (ZMod q)ˣ) : ZMod q) := by rw [hj]; rfl
          rw [hx_eq] at hx
          simpa [pow_mul, mul_comm] using hx
        have hmod := mod_six_of_pow_eq hq6 hord hpow
        exact h3k (by omega)
      rw [hempty, Finset.card_empty]
      have hkm : k % 3 = 1 ∨ k % 3 = 2 := by omega
      have hval : (ζ ^ k) ^ 2 = ω ∨ (ζ ^ k) ^ 2 = ω ^ 2 := by
        rw [← pow_mul]
        have h2k : (k * 2) % 6 = 2 ∨ (k * 2) % 6 = 4 := by omega
        rcases h2k with h2 | h4
        · right; rw [ζ_pow_eq_of_mod_six (n := 2) (by omega), ζ_pow_two]
        · left; rw [ζ_pow_eq_of_mod_six (n := 4) (by omega), ζ_pow_four]
      rcases hval with h | h <;> rw [h] <;> apply Eis.ext <;> simp [ω, conj, sq]

noncomputable def Jsum (g : (ZMod q)ˣ) (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) : Eis :=
  ∑ v : ZMod q, χ₃ g hgen v * χ₂ g hgen (1 - v)

private theorem Jsum_normN (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) :
    normN (Jsum g hgen) = q := by
  let J := Jsum g hgen
  let S : ZMod q → Eis := fun c => ∑ x : ZMod q, χ₃ g hgen x * χ₂ g hgen (c - x)
  have hS0 : S 0 = 0 := by
    dsimp only [S]
    have hrew : ∀ x : ZMod q, χ₃ g hgen x * χ₂ g hgen (0 - x) =
        χ₂ g hgen (-1) * conj (χ g hgen x) := by
      intro x
      rw [zero_sub, show -x = (-1 : ZMod q) * x by ring, χ₂_mul hq6 hgen hord,
          ← χ₃_mul_χ₂ g hgen x]; ring
    simp_rw [hrew, ← Finset.mul_sum, sum_conj_χ hq6 hgen hord, mul_zero]
  have hSc : ∀ c : ZMod q, c ≠ 0 → S c * conj (S c) = J * conj J := by
    intro c hc
    have h1 : S c = conj (χ g hgen c) * J := by
      dsimp only [S, J, Jsum]
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft₀ c hc).symm _ _ ?_
      intro x
      set v := (Equiv.mulLeft₀ c hc).symm x
      have hx : x = c * v := ((Equiv.mulLeft₀ c hc).apply_symm_apply x).symm
      rw [hx, show c - c * v = c * (1 - v) by ring, χ₃_mul hq6 hgen hord, χ₂_mul hq6 hgen hord,
          ← χ₃_mul_χ₂ g hgen c]
      ring
    rw [h1, Eis.conj_mul, conj_conj]
    have hunit : conj (χ g hgen c) * χ g hgen c = 1 := by
      rw [mul_comm]; simp only [χ, hc, ↓reduceDIte]; exact χu_mul_conj g hgen _
    calc conj (χ g hgen c) * J * (χ g hgen c * conj J)
        = (conj (χ g hgen c) * χ g hgen c) * (J * conj J) := by ring
      _ = J * conj J := by rw [hunit, one_mul]
  have hlhs : ∑ c : ZMod q, S c * conj (S c) = ((q - 1 : ℕ) : Eis) * (J * conj J) := by
    have hsplit : ∑ c : ZMod q, S c * conj (S c) =
        S 0 * conj (S 0) + ∑ c ∈ Finset.univ.erase (0 : ZMod q), S c * conj (S c) :=
      (Finset.add_sum_erase Finset.univ (fun c => S c * conj (S c)) (Finset.mem_univ (0 : ZMod q))).symm
    rw [hsplit, hS0, zero_mul, zero_add]
    have hsum : ∑ c ∈ Finset.univ.erase (0 : ZMod q), S c * conj (S c) =
        ∑ _c ∈ Finset.univ.erase (0 : ZMod q), (J * conj J) := by
      refine Finset.sum_congr rfl (fun c hc => hSc c (Finset.ne_of_mem_erase hc))
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod q)),
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hinner : ∀ x y : ZMod q,
      ∑ c : ZMod q, χ₂ g hgen (c - x) * χ₂ g hgen (c - y) =
        if x = y then ((q - 1 : ℕ) : Eis) else -1 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl]
      have hsplit : ∑ c : ZMod q, χ₂ g hgen (c - x) * χ₂ g hgen (c - x) =
          χ₂ g hgen (x - x) * χ₂ g hgen (x - x) +
            ∑ c ∈ Finset.univ.erase x, χ₂ g hgen (c - x) * χ₂ g hgen (c - x) :=
        (Finset.add_sum_erase Finset.univ (fun c => χ₂ g hgen (c - x) * χ₂ g hgen (c - x))
          (Finset.mem_univ x)).symm
      rw [hsplit, sub_self, χ₂_zero, zero_mul, zero_add]
      have h1 : ∑ c ∈ Finset.univ.erase x, χ₂ g hgen (c - x) * χ₂ g hgen (c - x) =
          ∑ _c ∈ Finset.univ.erase x, (1 : Eis) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [← sq]
        exact χ₂_sq g hgen (sub_ne_zero.mpr (Finset.ne_of_mem_erase hc))
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x),
          Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hxy]
      set t : ZMod q := x - y
      have ht : t ≠ 0 := sub_ne_zero.mpr hxy
      have hshift : ∑ c : ZMod q, χ₂ g hgen (c - x) * χ₂ g hgen (c - y) =
          ∑ d : ZMod q, χ₂ g hgen d * χ₂ g hgen (d + t) := by
        refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun c => ?_
        change χ₂ g hgen (c - x) * χ₂ g hgen (c - y) = χ₂ g hgen (c - x) * χ₂ g hgen (c - x + (x - y))
        rw [show c - y = c - x + (x - y) by ring]
      rw [hshift]
      have h0 : ∑ d : ZMod q, χ₂ g hgen d * χ₂ g hgen (d + t) =
          ∑ d ∈ Finset.univ.erase (0 : ZMod q), χ₂ g hgen (1 + t * d⁻¹) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod q)), χ₂_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
        have hrew : d + t = d * (1 + t * d⁻¹) := by field_simp [hd0]
        rw [hrew, χ₂_mul hq6 hgen hord, ← mul_assoc, ← sq, χ₂_sq g hgen hd0, one_mul]
      rw [h0]
      have hbij : ∑ d ∈ Finset.univ.erase (0 : ZMod q), χ₂ g hgen (1 + t * d⁻¹) =
          ∑ u ∈ Finset.univ.erase (1 : ZMod q), χ₂ g hgen u := by
        refine Finset.sum_bij (fun d _ => 1 + t * d⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d hd
          have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
          exact Finset.mem_erase.mpr ⟨by
            intro h1
            have : t * d⁻¹ = 0 := by linear_combination h1
            exact (mul_eq_zero.mp this).elim ht (inv_ne_zero hd0), Finset.mem_univ _⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          have h1 : t * d₁⁻¹ = t * d₂⁻¹ := by linear_combination heq
          have h2 : d₁⁻¹ = d₂⁻¹ := mul_left_cancel₀ ht h1
          exact inv_injective h2
        · intro u hu
          have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hu)
          refine ⟨t * (u - 1)⁻¹, Finset.mem_erase.mpr ⟨mul_ne_zero ht (inv_ne_zero hu1), Finset.mem_univ _⟩, ?_⟩
          field_simp [ht, hu1]; ring
      rw [hbij]
      have hsum := sum_χ₂ hq6 hgen hord
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod q))] at hsum
      have hχ₂_1 : χ₂ g hgen 1 = 1 := by
        have := χ₂_unit g hgen 1
        rw [χu_one hq6 hgen hord, one_pow] at this
        simpa using this
      rw [hχ₂_1] at hsum
      linear_combination hsum
  have hrhs : ∑ c : ZMod q, S c * conj (S c) = ((q - 1 : ℕ) : Eis) * (q : Eis) := by
    have hexp : ∑ c : ZMod q, S c * conj (S c) =
        ∑ x : ZMod q, ∑ y : ZMod q,
          χ₃ g hgen x * conj (χ₃ g hgen y) *
            (∑ c : ZMod q, χ₂ g hgen (c - x) * χ₂ g hgen (c - y)) := by
      have hstep1 : ∀ c : ZMod q, S c * conj (S c) =
          ∑ x : ZMod q, ∑ y : ZMod q,
            χ₃ g hgen x * conj (χ₃ g hgen y) * (χ₂ g hgen (c - x) * χ₂ g hgen (c - y)) := by
        intro c
        have hconj_sum : conj (S c) = ∑ y : ZMod q, conj (χ₃ g hgen y) * χ₂ g hgen (c - y) := by
          dsimp only [S]
          have hc_add : ∀ (s : Finset (ZMod q)) (f : ZMod q → Eis),
              conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) := by
            intro s f
            induction s using Finset.cons_induction with
            | empty => apply Eis.ext <;> simp [conj]
            | cons a s ha ih => rw [Finset.sum_cons, conj_add, ih, Finset.sum_cons]
          rw [hc_add]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Eis.conj_mul, conj_χ₂]
        rw [hconj_sum]
        dsimp only [S]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hstep1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum]
    rw [hexp]
    simp_rw [hinner]
    have hsum_y : ∀ x : ZMod q,
        ∑ y : ZMod q, χ₃ g hgen x * conj (χ₃ g hgen y) * (if x = y then ((q - 1 : ℕ) : Eis) else -1) =
          (q : Eis) * (χ₃ g hgen x * conj (χ₃ g hgen x)) := by
      intro x
      have hrew : ∀ y : ZMod q,
          χ₃ g hgen x * conj (χ₃ g hgen y) * (if x = y then ((q - 1 : ℕ) : Eis) else -1) =
            (if x = y then (q : Eis) * (χ₃ g hgen x * conj (χ₃ g hgen x)) else 0) -
              χ₃ g hgen x * conj (χ₃ g hgen y) := by
        intro y
        by_cases hxy : x = y
        · subst hxy
          have hq1 : ((q - 1 : ℕ) : Eis) + 1 = (q : Eis) := by
            have h1 : q - 1 + 1 = q := Nat.sub_add_cancel (Fact.out : q.Prime).one_le
            have h2 := congrArg (fun n : ℕ => (n : Eis)) h1
            simpa only [Nat.cast_add, Nat.cast_one] using h2
          simp only [↓reduceIte]
          linear_combination (χ₃ g hgen x * conj (χ₃ g hgen x)) * hq1
        · simp only [if_neg hxy]; ring
      simp_rw [hrew]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ x)]
      have hconj3 : ∑ y : ZMod q, conj (χ₃ g hgen y) = 0 := by
        have hc_add : ∀ (s : Finset (ZMod q)) (f : ZMod q → Eis),
            conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => apply Eis.ext <;> simp [conj]
          | cons a s ha ih => rw [Finset.sum_cons, conj_add, ih, Finset.sum_cons]
        rw [← hc_add, sum_χ₃ hq6 hgen hord]
        apply Eis.ext <;> simp [conj]
      rw [← Finset.mul_sum, hconj3, mul_zero, sub_zero]
    simp_rw [hsum_y, ← Finset.mul_sum]
    have hsum_x : ∑ x : ZMod q, χ₃ g hgen x * conj (χ₃ g hgen x) = ((q - 1 : ℕ) : Eis) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), χ₃_zero, zero_mul, zero_add]
      have h1 : ∑ x ∈ Finset.univ.erase (0 : ZMod q), χ₃ g hgen x * conj (χ₃ g hgen x) =
          ∑ _x ∈ Finset.univ.erase (0 : ZMod q), (1 : Eis) :=
        Finset.sum_congr rfl fun x hx => χ₃_mul_conj g hgen (Finset.ne_of_mem_erase hx)
      rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [hsum_x, mul_comm]
  have hmul_eq : ((q - 1 : ℕ) : Eis) * (J * conj J) = ((q - 1 : ℕ) : Eis) * (q : Eis) :=
    hlhs.symm.trans hrhs
  have hqm1_ne : ((q - 1 : ℕ) : Eis) ≠ 0 := by
    intro h
    have ha := congrArg Eis.a h
    simp only [natCast_a, zero_a] at ha
    have := (Fact.out : q.Prime).two_le
    omega
  have hJc : J * conj J = (q : Eis) := mul_left_cancel₀ hqm1_ne hmul_eq
  rw [mul_conj] at hJc
  have ha := congrArg Eis.a hJc
  simp only [intCast_a, natCast_a] at ha
  have hcast := normN_cast J
  rw [ha] at hcast
  exact_mod_cast hcast

private theorem card_aff_eq_normN (hq6 : 6 ∣ q - 1) {g : (ZMod q)ˣ}
    (hgen : ∀ u : (ZMod q)ˣ, ∃ k : ℕ, g ^ k = u) (hord : orderOf g = q - 1) (B : (ZMod q)ˣ) :
    1 + (Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + (B : ZMod q))).card =
      normN (conj (χu g hgen B) * (-Jsum g hgen) - 1) := by
  let cardAff := (Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + (B : ZMod q))).card
  have hcount : cardAff = ∑ u : ZMod q,
      (Finset.univ.filter (fun x : ZMod q => x ^ 3 = u)).card *
      (Finset.univ.filter (fun y : ZMod q => y ^ 2 = u + (B : ZMod q))).card := by
    dsimp only [cardAff]
    have hbi : Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + (B : ZMod q)) =
        Finset.univ.biUnion (fun u : ZMod q =>
          (Finset.univ.filter (fun x : ZMod q => x ^ 3 = u)) ×ˢ
          (Finset.univ.filter (fun y : ZMod q => y ^ 2 = u + (B : ZMod q)))) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product]
      constructor
      · intro h; exact ⟨x ^ 3, rfl, h⟩
      · rintro ⟨u, rfl, h⟩; exact h
    rw [hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u _ => Finset.card_product _ _
    · intro u₁ _ u₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hcast : (cardAff : Eis) = ∑ u : ZMod q,
      (1 + χ₃ g hgen u + conj (χ₃ g hgen u)) * (1 + χ₂ g hgen (u + (B : ZMod q))) := by
    rw [hcount, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Nat.cast_mul, card_cube_eq hq6 hgen hord u, card_sq_eq hq6 hgen hord (u + (B : ZMod q))]
  have hneg1_χ₃ : χ₃ g hgen (-1) = 1 := by
    have hneg1_ne : (-1 : ZMod q) ≠ 0 := by
      intro h; have := neg_eq_zero.mp h; exact one_ne_zero this
    obtain ⟨k, hk⟩ := hgen (Units.mk0 (-1) hneg1_ne)
    have h2k : g ^ (2 * k) = 1 := by
      apply Units.ext
      have h1 : ((g ^ k : (ZMod q)ˣ) : ZMod q) = -1 := by rw [hk]; rfl
      calc ((g ^ (2 * k) : (ZMod q)ˣ) : ZMod q)
          = (((g ^ k : (ZMod q)ˣ) : ZMod q)) ^ 2 := by rw [mul_comm, pow_mul]; push_cast; rfl
        _ = (-1 : ZMod q) ^ 2 := by rw [h1]
        _ = 1 := by ring
    have hd : q - 1 ∣ 2 * k := by
      rw [← hord]
      exact orderOf_dvd_of_pow_eq_one h2k
    have h3k : 3 ∣ k := by
      obtain ⟨r, hr⟩ := hq6
      obtain ⟨s, hs⟩ := hd
      exact ⟨r * s, by nlinarith⟩
    have h1 : (-1 : ZMod q) = ((g ^ k : (ZMod q)ˣ) : ZMod q) := by rw [hk]; rfl
    rw [h1, χ₃_unit, χu_pow hq6 hgen hord k]
    obtain ⟨m, rfl⟩ := h3k
    rw [← pow_mul, show 3 * m * 2 = 6 * m by ring, pow_mul, ζ_pow_six, one_pow]
  have hcross : ∑ u : ZMod q, χ₃ g hgen u * χ₂ g hgen (u + (B : ZMod q)) =
      conj (χu g hgen B) * Jsum g hgen := by
    have hnegB : (-(B : ZMod q)) ≠ 0 := neg_ne_zero.mpr B.ne_zero
    dsimp only [Jsum]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (-(B : ZMod q)) hnegB).symm _ _ ?_
    intro u
    set v := (Equiv.mulLeft₀ (-(B : ZMod q)) hnegB).symm u
    have hu : u = -(B : ZMod q) * v := ((Equiv.mulLeft₀ (-(B : ZMod q)) hnegB).apply_symm_apply u).symm
    rw [hu, show -(B : ZMod q) * v + (B : ZMod q) = (B : ZMod q) * (1 - v) by ring,
        show -(B : ZMod q) * v = (-1 : ZMod q) * ((B : ZMod q) * v) by ring,
        χ₃_mul hq6 hgen hord, hneg1_χ₃, one_mul, χ₃_mul hq6 hgen hord, χ₂_mul hq6 hgen hord,
        χ₃_unit, χ₂_unit, χu_conj]
    ring
  have hc_add : ∀ (s : Finset (ZMod q)) (f : ZMod q → Eis),
      conj (∑ i ∈ s, f i) = ∑ i ∈ s, conj (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => apply Eis.ext <;> simp [conj]
    | cons a s ha ih => rw [Finset.sum_cons, conj_add, ih, Finset.sum_cons]
  have hcross_conj : ∑ u : ZMod q, conj (χ₃ g hgen u) * χ₂ g hgen (u + (B : ZMod q)) =
      conj (conj (χu g hgen B) * Jsum g hgen) := by
    rw [← hcross, hc_add]
    refine Finset.sum_congr rfl fun u _ => by rw [Eis.conj_mul, conj_χ₂]
  have hsum_χ₂_shift : ∑ u : ZMod q, χ₂ g hgen (u + (B : ZMod q)) = 0 :=
    (Fintype.sum_equiv (Equiv.addRight (B : ZMod q)) _ _ (fun _ => rfl)).trans (sum_χ₂ hq6 hgen hord)
  have hsum_conj3 : ∑ u : ZMod q, conj (χ₃ g hgen u) = 0 := by
    rw [← hc_add, sum_χ₃ hq6 hgen hord]; apply Eis.ext <;> simp [conj]
  have hexp : (cardAff : Eis) = (q : Eis) + conj (χu g hgen B) * Jsum g hgen +
      conj (conj (χu g hgen B) * Jsum g hgen) := by
    rw [hcast]
    have hsplit : ∀ u : ZMod q,
        (1 + χ₃ g hgen u + conj (χ₃ g hgen u)) * (1 + χ₂ g hgen (u + (B : ZMod q))) =
          1 + χ₂ g hgen (u + (B : ZMod q)) + χ₃ g hgen u + conj (χ₃ g hgen u) +
            χ₃ g hgen u * χ₂ g hgen (u + (B : ZMod q)) +
            conj (χ₃ g hgen u) * χ₂ g hgen (u + (B : ZMod q)) := fun _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        hsum_χ₂_shift, sum_χ₃ hq6 hgen hord, hsum_conj3, hcross, hcross_conj]
    ring
  set ρ : Eis := conj (χu g hgen B) * (-Jsum g hgen)
  have hρnorm : ρ * conj ρ = (q : Eis) := by
    dsimp only [ρ]
    rw [Eis.conj_mul, conj_conj, show conj (-Jsum g hgen) = -conj (Jsum g hgen) by apply Eis.ext <;> (simp [conj]; try ring)]
    have hJ : Jsum g hgen * conj (Jsum g hgen) = (q : Eis) := by
      rw [mul_conj, ← normN_cast, Jsum_normN hq6 hgen hord]
      exact Int.cast_natCast q
    calc conj (χu g hgen B) * -Jsum g hgen * (χu g hgen B * -conj (Jsum g hgen))
        = (χu g hgen B * conj (χu g hgen B)) * (Jsum g hgen * conj (Jsum g hgen)) := by ring
      _ = (q : Eis) := by rw [χu_mul_conj, hJ, one_mul]
  have hnorm_eq : (ρ - 1) * conj (ρ - 1) = (1 + cardAff : Eis) := by
    rw [conj_sub, show conj (1 : Eis) = 1 by apply Eis.ext <;> simp [conj]]
    have hneg_ρ : -ρ = conj (χu g hgen B) * Jsum g hgen := by dsimp only [ρ]; ring
    have hneg_cρ : -conj ρ = conj (conj (χu g hgen B) * Jsum g hgen) := by
      rw [← hneg_ρ]; apply Eis.ext <;> (simp [conj]; try ring)
    rw [hexp]
    linear_combination hρnorm + hneg_ρ + hneg_cρ
  rw [mul_conj] at hnorm_eq
  have ha := congrArg Eis.a hnorm_eq
  simp only [intCast_a, add_a, one_a, natCast_a] at ha
  have hcastN := normN_cast (ρ - 1)
  omega

theorem exists_jacobi_prime (hq6 : 6 ∣ q - 1) :
    ∃ J : Eis, normN J = q ∧
      (∀ B : (ZMod q)ˣ, ∃ u : Eis, normN u = 1 ∧
        1 + (Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + (B : ZMod q))).card =
          normN (u * (-J) - 1)) ∧
      (∀ u : Eis, normN u = 1 → ∃ B : (ZMod q)ˣ,
        1 + (Finset.univ.filter (fun p : ZMod q × ZMod q => p.2 ^ 2 = p.1 ^ 3 + (B : ZMod q))).card =
          normN (u * (-J) - 1)) := by
  obtain ⟨g, hgen, hord⟩ := exists_gen_units (q := q)
  refine ⟨Jsum g hgen, Jsum_normN hq6 hgen hord, ?_, ?_⟩
  · intro B
    refine ⟨conj (χu g hgen B), by rw [normN_conj, χu_normN], card_aff_eq_normN hq6 hgen hord B⟩
  · intro u hu
    have hex : ∃ k : ℕ, conj (ζ ^ k) = u := by
      rcases unit_cases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by apply Eis.ext <;> simp [conj]⟩
      · exact ⟨3, by apply Eis.ext <;> simp [ζ, ω, conj, pow_succ]⟩
      · exact ⟨2, by apply Eis.ext <;> simp [ζ, ω, conj, pow_succ]⟩
      · exact ⟨5, by apply Eis.ext <;> simp [ζ, ω, conj, pow_succ]⟩
      · exact ⟨4, by apply Eis.ext <;> simp [ζ, ω, conj, pow_succ]⟩
      · exact ⟨1, by apply Eis.ext <;> simp [ζ, ω, conj, pow_succ]⟩
    obtain ⟨k, hk⟩ := hex
    refine ⟨g ^ k, ?_⟩
    rw [card_aff_eq_normN hq6 hgen hord (g ^ k), χu_pow hq6 hgen hord k, hk]

end PrimeQ

end Jacobi

end CmSingleFieldAux
