import Mathlib
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FF0
import Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFInt

namespace DEX

open PowerSeries

noncomputable section

/-- 一个整环 B 带一个剩余域为 F 的离散赋值结构（由一致化元 π 给出）。 -/
structure PAdic (F B : Type) [Field F] [CommRing B] where
  ι : F →+* B
  π : B
  π0 : π ≠ 0
  πnu : ¬ IsUnit π
  res : ∀ z : B, ∃ c : F, π ∣ z - ι c
  disc : ∀ x : B, x ≠ 0 → ∃ (n : ℕ) (u : B), IsUnit u ∧ x = u * π ^ n

variable {F B : Type} [Field F] [CommRing B] [IsDomain B] (S : PAdic F B)

namespace PAdic

/-- 截断求值 -/
def E (n : ℕ) (s : PowerSeries F) : B := (trunc n s).eval₂ S.ι S.π

lemma E_sub (n : ℕ) (s s' : PowerSeries F) : S.E n (s - s') = S.E n s - S.E n s' := by
  simp only [E, map_sub, Polynomial.eval₂_sub]

lemma E_add (n : ℕ) (s s' : PowerSeries F) : S.E n (s + s') = S.E n s + S.E n s' := by
  simp only [E, map_add, Polynomial.eval₂_add]

lemma E_zero (n : ℕ) : S.E n 0 = 0 := by
  simp only [E, map_zero, Polynomial.eval₂_zero]

lemma E_zero_left (s : PowerSeries F) : S.E 0 s = 0 := by
  simp only [E, trunc_zero', Polynomial.eval₂_zero]

lemma ι_dvd_zero {c : F} (h : S.π ∣ S.ι c) : c = 0 := by
  by_contra hc
  have hu : IsUnit (S.ι c) := (isUnit_iff_ne_zero.mpr hc).map S.ι
  exact S.πnu (isUnit_of_dvd_unit h hu)

lemma uniq {s s' : PowerSeries F} (h : ∀ n, S.π ^ n ∣ S.E n s - S.E n s') : s = s' := by
  rw [← sub_eq_zero]
  set d := s - s' with hd
  have hE : ∀ n, S.π ^ n ∣ S.E n d := fun n => by rw [hd, S.E_sub]; exact h n
  ext k
  simp only [map_zero]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have htr : trunc (k + 1) d = Polynomial.monomial k (coeff k d) := by
      ext i
      rw [coeff_trunc]
      by_cases hik : i = k
      · subst hik; simp
      · rw [Polynomial.coeff_monomial_of_ne _ hik]
        split_ifs with hi
        · exact ih i (by omega)
        · rfl
    have h1 := hE (k + 1)
    rw [E, htr, Polynomial.eval₂_monomial, pow_succ, mul_comm (S.ι _)] at h1
    have h2 : S.π ∣ S.ι (coeff k d) :=
      (mul_dvd_mul_iff_left (pow_ne_zero k S.π0)).mp h1
    exact S.ι_dvd_zero h2

/-- 剩余 -/
def rc (z : B) : F := (S.res z).choose

lemma rc_spec (z : B) : S.π ∣ z - S.ι (S.rc z) := (S.res z).choose_spec

open Classical in
/-- 除以 π -/
def quo (z : B) : B := if h : S.π ∣ z then h.choose else 0

lemma quo_spec {z : B} (h : S.π ∣ z) : z = S.π * S.quo z := by
  classical
  rw [quo, dif_pos h]; exact h.choose_spec

/-- 余项序列 -/
def rem (x : B) : ℕ → B
  | 0 => x
  | n + 1 => S.quo (rem x n - S.ι (S.rc (rem x n)))

/-- π 进展开 -/
def φ0 (x : B) : PowerSeries F := PowerSeries.mk fun n => S.rc (S.rem x n)

lemma expand (x : B) (n : ℕ) : x = S.E n (S.φ0 x) + S.π ^ n * S.rem x n := by
  induction n with
  | zero => simp [E_zero_left, rem]
  | succ n ih =>
    have hq := S.quo_spec (S.rc_spec (S.rem x n))
    have hE : S.E (n + 1) (S.φ0 x) = S.E n (S.φ0 x) + S.ι (S.rc (S.rem x n)) * S.π ^ n := by
      simp only [E, trunc_succ, Polynomial.eval₂_add, Polynomial.eval₂_monomial, φ0, coeff_mk]
    rw [hE]
    change x = _ + S.π ^ (n + 1) * S.quo (S.rem x n - S.ι (S.rc (S.rem x n)))
    rw [pow_succ]
    linear_combination ih + S.π ^ n * hq

lemma dvd_E (x : B) (n : ℕ) : S.π ^ n ∣ x - S.E n (S.φ0 x) :=
  ⟨S.rem x n, by have := S.expand x n; linear_combination this⟩

lemma eq_of (x : B) (s : PowerSeries F) (h : ∀ n, S.π ^ n ∣ x - S.E n s) : S.φ0 x = s :=
  S.uniq fun n => by
    have := dvd_sub (h n) (S.dvd_E x n)
    rwa [show x - S.E n s - (x - S.E n (S.φ0 x)) = S.E n (S.φ0 x) - S.E n s by ring] at this

lemma E_poly (P : Polynomial F) (n : ℕ) :
    S.π ^ n ∣ P.eval₂ S.ι S.π - S.E n (P : PowerSeries F) := by
  have hX : (Polynomial.X : Polynomial F) ^ n ∣ P - trunc n (P : PowerSeries F) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]
  obtain ⟨Q, hQ⟩ := hX
  refine ⟨Q.eval₂ S.ι S.π, ?_⟩
  have := congrArg (Polynomial.eval₂ S.ι S.π) hQ
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at this
  rw [E, this]

lemma E_mul (n : ℕ) (f g : PowerSeries F) :
    S.π ^ n ∣ S.E n f * S.E n g - S.E n (f * g) := by
  have h1 : S.E n (f * g) = S.E n ((trunc n f * trunc n g : Polynomial F) : PowerSeries F) := by
    rw [E, E, Polynomial.coe_mul, trunc_trunc_mul_trunc]
  rw [h1, show S.E n f * S.E n g = (trunc n f * trunc n g).eval₂ S.ι S.π by
    rw [Polynomial.eval₂_mul]; rfl]
  exact S.E_poly _ n

lemma φ0_zero : S.φ0 0 = 0 := S.eq_of 0 0 fun n => by rw [S.E_zero, sub_zero]; exact dvd_zero _

lemma φ0_one : S.φ0 1 = 1 := S.eq_of 1 1 fun n => by
  cases n with
  | zero => simp
  | succ n => rw [E, trunc_one, Polynomial.eval₂_one, sub_self]; exact dvd_zero _

lemma φ0_add (x y : B) : S.φ0 (x + y) = S.φ0 x + S.φ0 y := S.eq_of _ _ fun n => by
  rw [S.E_add, show x + y - (S.E n (S.φ0 x) + S.E n (S.φ0 y)) =
    (x - S.E n (S.φ0 x)) + (y - S.E n (S.φ0 y)) by ring]
  exact dvd_add (S.dvd_E x n) (S.dvd_E y n)

lemma φ0_mul (x y : B) : S.φ0 (x * y) = S.φ0 x * S.φ0 y := S.eq_of _ _ fun n => by
  rw [show x * y - S.E n (S.φ0 x * S.φ0 y) =
    x * (y - S.E n (S.φ0 y)) + S.E n (S.φ0 y) * (x - S.E n (S.φ0 x)) +
      (S.E n (S.φ0 x) * S.E n (S.φ0 y) - S.E n (S.φ0 x * S.φ0 y)) by ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (S.dvd_E y n) _)
    (dvd_mul_of_dvd_right (S.dvd_E x n) _)) (S.E_mul n _ _)

/-- 展开环同态 -/
def φ : B →+* PowerSeries F where
  toFun := S.φ0
  map_one' := S.φ0_one
  map_mul' := S.φ0_mul
  map_zero' := S.φ0_zero
  map_add' := S.φ0_add

lemma φ_apply (x : B) : S.φ x = S.φ0 x := rfl

lemma φ_ι (c : F) : S.φ (S.ι c) = PowerSeries.C c := S.eq_of _ _ fun n => by
  cases n with
  | zero => simp
  | succ n => rw [E, trunc_C, Polynomial.eval₂_C, sub_self]; exact dvd_zero _

lemma φ_π : S.φ S.π = PowerSeries.X := S.eq_of _ _ fun n => by
  match n with
  | 0 => simp
  | 1 =>
    have : trunc 1 (PowerSeries.X : PowerSeries F) = 0 := by
      ext i; rw [coeff_trunc]; split_ifs with h
      · rw [coeff_X, if_neg (by omega)]; rfl
      · rfl
    rw [E, this, Polynomial.eval₂_zero, sub_zero, pow_one]
  | n + 2 => rw [E, trunc_X, Polynomial.eval₂_X, sub_self]; exact dvd_zero _

lemma φ_injective : Function.Injective S.φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  obtain ⟨m, u, hu, rfl⟩ := S.disc x hx0
  have h := S.expand (u * S.π ^ m) (m + 1)
  rw [← φ_apply, hx, S.E_zero, zero_add, pow_succ] at h
  have h2 : S.π ∣ u := by
    refine (mul_dvd_mul_iff_left (pow_ne_zero m S.π0)).mp ⟨S.rem (u * S.π ^ m) (m + 1), ?_⟩
    exact (mul_comm _ _).trans h
  exact S.πnu (isUnit_of_dvd_unit h2 hu)

lemma φ_unit_coeff {u : B} (hu : IsUnit u) : PowerSeries.constantCoeff (S.φ u) ≠ 0 := by
  intro h0
  have h : PowerSeries.coeff 0 (S.φ u) = 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [φ_apply, φ0, coeff_mk] at h
  have := S.rc_spec (S.rem u 0)
  rw [h, map_zero, sub_zero] at this
  exact S.πnu (isUnit_of_dvd_unit this hu)

end PAdic

section Field

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem ofPS_coeff_neg (p : PowerSeries F) (m : ℤ) (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ F p).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  simp at hn
  omega

theorem ofPS_order_nonneg (p : PowerSeries F) :
    0 ≤ (HahnSeries.ofPowerSeries ℤ F p).order := by
  by_contra h
  push Not at h
  have h1 := ofPS_coeff_neg p _ h
  rw [HahnSeries.coeff_order_eq_zero] at h1
  rw [h1, HahnSeries.order_zero] at h
  exact lt_irrefl _ h

theorem ofPS_order_of_unit (p : PowerSeries F) (hp : PowerSeries.constantCoeff p ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ F p).order = 0 := by
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (ofPS_order_nonneg p)
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simp only [Nat.cast_zero] at this
  rw [this, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact hp

/-- 由 DVR 结构得到 PAdic -/
def padicOf (O : ValuationSubring K) (hF : ∀ a : F, algebraMap F K a ∈ O)
    (hres : ∀ z ∈ O, ∃ c : F, z - algebraMap F K c ∈ O.nonunits) (π : O) (hπ : Irreducible π)
    [IsDiscreteValuationRing O] : PAdic F O where
  ι := (algebraMap F K).codRestrict O hF
  π := π
  π0 := hπ.ne_zero
  πnu := hπ.not_isUnit
  res := by
    intro z
    obtain ⟨c, hc⟩ := hres z z.2
    refine ⟨c, ?_⟩
    obtain ⟨hm, hm2⟩ := (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal).mp hc
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm2
    convert hm2 using 1
    exact Subtype.ext (by simp)
  disc := by
    intro x hx
    obtain ⟨n, u, h⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
    exact ⟨n, u, u.isUnit, h⟩

variable (O : ValuationSubring K) (S : PAdic F O)

/-- 延拓到 K 的环同态 -/
def jR : K →+* LaurentSeries F :=
  IsFractionRing.lift (A := O) (g := (HahnSeries.ofPowerSeries ℤ F).comp S.φ)
    (HahnSeries.ofPowerSeries_injective.comp S.φ_injective)

lemma jR_O (x : O) : jR O S (x : K) = HahnSeries.ofPowerSeries ℤ F (S.φ x) := by
  have := IsFractionRing.lift_algebraMap (A := O) (K := K)
    (g := (HahnSeries.ofPowerSeries ℤ F).comp S.φ)
    (HahnSeries.ofPowerSeries_injective.comp S.φ_injective) x
  exact this

lemma jR_order_O (x : O) (hx : x ≠ 0) :
    ∃ n : ℕ, ∃ u : O, IsUnit u ∧ x = u * S.π ^ n ∧ (jR O S (x : K)).order = n := by
  obtain ⟨n, u, hu, rfl⟩ := S.disc x hx
  refine ⟨n, u, hu, rfl, ?_⟩
  rw [jR_O, map_mul, map_pow, S.φ_π, map_mul, HahnSeries.ofPowerSeries_X_pow]
  have h1 : HahnSeries.ofPowerSeries ℤ F (S.φ u) ≠ 0 := by
    intro h0
    have := S.φ_unit_coeff hu
    rw [(map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).mp h0, map_zero] at this
    exact this rfl
  rw [HahnSeries.order_mul h1 (HahnSeries.single_ne_zero one_ne_zero),
    ofPS_order_of_unit _ (S.φ_unit_coeff hu), HahnSeries.order_single one_ne_zero, zero_add]

lemma jR_order_iff (f : K) : 0 ≤ (jR O S f).order ↔ f ∈ O := by
  constructor
  · intro h
    by_contra hf
    have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ O.zero_mem)
    have hi := (O.mem_or_inv_mem f).resolve_left hf
    set x : O := ⟨f⁻¹, hi⟩ with hx
    have hx0 : x ≠ 0 := by
      intro h0; apply hf0; have := congrArg Subtype.val h0; simpa [hx] using this
    obtain ⟨n, u, hu, hxe, hord⟩ := jR_order_O O S x hx0
    have hn : n ≠ 0 := by
      rintro rfl
      rw [pow_zero, mul_one] at hxe
      apply hf
      obtain ⟨v, hv⟩ := hu.exists_right_inv
      have : f = ((v : O) : K) := by
        have h2 := congrArg (fun y : O => (y : K)) hv
        simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h2
        rw [← hxe] at h2
        simp only [hx] at h2
        field_simp at h2
        exact h2.symm
      rw [this]; exact v.2
    have hmul : (jR O S f).order + (jR O S (x : K)).order = 0 := by
      have hj : jR O S f * jR O S (x : K) = 1 := by
        rw [← map_mul, hx]; simp [hf0]
      have hj0 : jR O S f ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hj; exact zero_ne_one hj
      have hj1 : jR O S (x : K) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hj; exact zero_ne_one hj
      rw [← HahnSeries.order_mul hj0 hj1, hj, HahnSeries.order_one]
    rw [hord] at hmul
    omega
  · intro hf
    by_cases hf0 : f = 0
    · simp [hf0]
    have hx0 : (⟨f, hf⟩ : O) ≠ 0 := by
      intro h0; apply hf0; have := congrArg Subtype.val h0; simpa using this
    obtain ⟨n, u, hu, hxe, hord⟩ := jR_order_O O S ⟨f, hf⟩ hx0
    have : (jR O S f).order = n := hord
    rw [this]; exact Int.natCast_nonneg n

lemma jR_π : (jR O S (S.π : K)).order = 1 := by
  rw [jR_O, S.φ_π, HahnSeries.ofPowerSeries_X, HahnSeries.order_single one_ne_zero]

end Field

end

end DEX


namespace DEX

open PowerSeries

noncomputable section

section Int

variable {F : Type} [Field F] (D : F) (hD : IsIntegral ℤ D) (k : ℕ)

/-- 前 n 个系数的加权整性 -/
def Pl (n c : ℕ) (f : PowerSeries F) : Prop :=
  ∀ l < n, IsIntegral ℤ (D ^ (c + k * l) * coeff l f)

include hD

lemma Pl_mono {n c c' : ℕ} (hc : c ≤ c') {f : PowerSeries F} (h : Pl D k n c f) :
    Pl D k n c' f := by
  intro l hl
  have : D ^ (c' + k * l) * coeff l f = D ^ (c' - c) * (D ^ (c + k * l) * coeff l f) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [this]; exact (hD.pow _).mul (h l hl)

omit hD in
lemma Pl_add {n c : ℕ} {f g : PowerSeries F} (hf : Pl D k n c f) (hg : Pl D k n c g) :
    Pl D k n c (f + g) := by
  intro l hl
  rw [map_add, mul_add]; exact (hf l hl).add (hg l hl)

omit hD in
lemma Pl_zero {n c : ℕ} : Pl D k n c 0 := by
  intro l _; simp only [map_zero, mul_zero]; exact isIntegral_zero

omit hD in
lemma Pl_sum {n c : ℕ} {ι : Type} (s : Finset ι) (f : ι → PowerSeries F)
    (h : ∀ i ∈ s, Pl D k n c (f i)) : Pl D k n c (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pl_zero D k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Pl_add D k (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit hD in
lemma Pl_mul {n c1 c2 : ℕ} {f g : PowerSeries F} (hf : Pl D k n c1 f) (hg : Pl D k n c2 g) :
    Pl D k n (c1 + c2) (f * g) := by
  intro l hl
  rw [coeff_mul, Finset.mul_sum]
  refine IsIntegral.sum _ fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have : D ^ (c1 + c2 + k * l) * (coeff p.1 f * coeff p.2 g) =
      (D ^ (c1 + k * p.1) * coeff p.1 f) * (D ^ (c2 + k * p.2) * coeff p.2 g) := by
    rw [← hp']; ring
  rw [this]
  exact (hf _ (by omega)).mul (hg _ (by omega))

omit hD in
lemma Pl_one {n : ℕ} : Pl D k n 0 1 := by
  intro l _
  rw [coeff_one]
  split_ifs with h
  · subst h; simpa using isIntegral_one
  · simp only [mul_zero]; exact isIntegral_zero

omit hD in
lemma Pl_pow {n c : ℕ} {f : PowerSeries F} (hf : Pl D k n c f) (b : ℕ) :
    Pl D k n (b * c) (f ^ b) := by
  induction b with
  | zero => simpa using Pl_one D k
  | succ b ih =>
    rw [pow_succ, show (b + 1) * c = b * c + c by ring]
    exact Pl_mul D k ih hf

omit hD in
lemma Pl_X {n c : ℕ} {f : PowerSeries F} (hf : Pl D k n (c + k) f) :
    Pl D k (n + 1) c (X * f) := by
  intro l hl
  cases l with
  | zero => simp only [coeff_zero_X_mul, mul_zero]; exact isIntegral_zero
  | succ l =>
    rw [coeff_succ_X_mul]
    have := hf l (by omega)
    rwa [show c + k * (l + 1) = c + k + k * l by ring]

lemma Pl_poly {n : ℕ} (P : Polynomial F) (hP : ∀ i, IsIntegral ℤ (D * P.coeff i)) :
    Pl D k n 1 (P : PowerSeries F) := by
  intro l _
  rw [Polynomial.coeff_coe, pow_add, pow_one, mul_comm D, mul_assoc]
  exact (hD.pow _).mul (hP l)

/-- 不动点方程的整性 -/
theorem fix_integral (w : PowerSeries F) (A : Polynomial F) (G : ℕ → Polynomial F) (d : ℕ)
    (hw : w = (A : PowerSeries F) + X * ∑ b ∈ Finset.range (d + 1), (G b : PowerSeries F) * w ^ b)
    (hA : ∀ i, IsIntegral ℤ (D * A.coeff i))
    (hG : ∀ b < d + 1, ∀ i, IsIntegral ℤ (D * (G b).coeff i)) :
    ∀ m, IsIntegral ℤ (D ^ ((d + 1) * (m + 1)) * coeff m w) := by
  have key : ∀ n, Pl D (d + 1) n 1 w := by
    intro n
    induction n with
    | zero => intro l hl; omega
    | succ n ih =>
      rw [hw]
      refine Pl_add D (d + 1) (Pl_poly D hD (d + 1) A hA) (Pl_X D (d + 1) ?_)
      refine Pl_sum D (d + 1) _ _ fun b hb => ?_
      have hb' := Finset.mem_range.mp hb
      have h1 := Pl_mul D (d + 1) (Pl_poly D hD (d + 1) (n := n) (G b) (hG b hb'))
        (Pl_pow D (d + 1) ih b)
      refine Pl_mono D hD (d + 1) ?_ h1
      omega
  intro m
  have := key (m + 1) m (by omega)
  have e : D ^ ((d + 1) * (m + 1)) * coeff m w =
      D ^ d * (D ^ (1 + (d + 1) * m) * coeff m w) := by
    rw [← mul_assoc, ← pow_add]; congr 2; ring
  rw [e]; exact (hD.pow _).mul this

end Int

section Growth

variable {F : Type} [Field F] (σ : F →+* ℂ) (ρ : ℝ)

/-- 加权 ℓ¹ 范数（前 n 项） -/
def Nr (n : ℕ) (f : PowerSeries F) : ℝ :=
  ∑ l ∈ Finset.range n, ‖σ (coeff l f)‖ * ρ ^ l

variable {ρ}

lemma Nr_nonneg (hρ : 0 ≤ ρ) (n : ℕ) (f : PowerSeries F) : 0 ≤ Nr σ ρ n f :=
  Finset.sum_nonneg fun l _ => mul_nonneg (norm_nonneg _) (pow_nonneg hρ _)

lemma Nr_add (n : ℕ) (f g : PowerSeries F) (hρ : 0 ≤ ρ) :
    Nr σ ρ n (f + g) ≤ Nr σ ρ n f + Nr σ ρ n g := by
  rw [Nr, Nr, Nr, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [map_add, map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hρ _)

lemma Nr_zero (n : ℕ) : Nr σ ρ n (0 : PowerSeries F) = 0 := by
  simp [Nr]

lemma Nr_sum (n : ℕ) {ι : Type} (s : Finset ι) (f : ι → PowerSeries F) (hρ : 0 ≤ ρ) :
    Nr σ ρ n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Nr σ ρ n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nr_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nr_add σ n _ _ hρ).trans (add_le_add le_rfl ih)

lemma Nr_mul (n : ℕ) (f g : PowerSeries F) (hρ : 0 ≤ ρ) :
    Nr σ ρ n (f * g) ≤ Nr σ ρ n f * Nr σ ρ n g := by
  rw [Nr, Nr, Nr, Finset.sum_mul_sum]
  calc ∑ l ∈ Finset.range n, ‖σ (coeff l (f * g))‖ * ρ ^ l
      ≤ ∑ l ∈ Finset.range n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal l,
          (‖σ (coeff p.1 f)‖ * ρ ^ p.1) * (‖σ (coeff p.2 g)‖ * ρ ^ p.2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [coeff_mul, map_sum]
        calc ‖∑ p ∈ Finset.HasAntidiagonal.antidiagonal l, σ (coeff p.1 f * coeff p.2 g)‖ * ρ ^ l
            ≤ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal l, ‖σ (coeff p.1 f * coeff p.2 g)‖) * ρ ^ l :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hρ _)
          _ = _ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, map_mul, norm_mul, pow_add]; ring
    _ = ∑ p ∈ (Finset.range n).sigma (fun l => Finset.HasAntidiagonal.antidiagonal l),
          (‖σ (coeff p.2.1 f)‖ * ρ ^ p.2.1) * (‖σ (coeff p.2.2 g)‖ * ρ ^ p.2.2) := by
        rw [Finset.sum_sigma]
    _ ≤ ∑ p ∈ Finset.range n ×ˢ Finset.range n,
          (‖σ (coeff p.1 f)‖ * ρ ^ p.1) * (‖σ (coeff p.2 g)‖ * ρ ^ p.2) := by
        classical
        refine Finset.sum_le_sum_of_injOn (fun p => p.2) ?_ ?_ ?_ ?_
        · rintro ⟨l, p⟩ hp ⟨l', p'⟩ hp' (h : p = p')
          have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).2
          have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp').2
          subst h
          have : l = l' := by simp only at h1 h2; omega
          subst this; rfl
        · intro q hq
          obtain ⟨⟨l, p⟩, hp, rfl⟩ := Finset.mem_image.mp hq
          have h0 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).1
          have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_sigma.mp hp).2
          simp only at h0 h1
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        · intro i _; exact le_rfl
        · intro a _ _
          exact mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ _))
            (mul_nonneg (norm_nonneg _) (pow_nonneg hρ _))
    _ = _ := by rw [Finset.sum_product]

lemma Nr_one (n : ℕ) : Nr σ ρ n (1 : PowerSeries F) ≤ 1 := by
  rw [Nr]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have : ∑ l ∈ Finset.range n, ‖σ (coeff (l + 1) (1 : PowerSeries F))‖ * ρ ^ (l + 1) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [coeff_one, if_neg (by omega)]; simp
    rw [this]; simp

lemma Nr_pow (n : ℕ) (f : PowerSeries F) (hρ : 0 ≤ ρ) (b : ℕ) :
    Nr σ ρ n (f ^ b) ≤ Nr σ ρ n f ^ b := by
  induction b with
  | zero => simpa using Nr_one σ n
  | succ b ih =>
    rw [pow_succ, pow_succ]
    exact (Nr_mul σ n _ _ hρ).trans
      (mul_le_mul_of_nonneg_right ih (Nr_nonneg σ hρ n f))

lemma Nr_X (n : ℕ) (f : PowerSeries F) :
    Nr σ ρ (n + 1) (X * f) = ρ * Nr σ ρ n f := by
  rw [Nr, Nr, Finset.sum_range_succ', Finset.mul_sum]
  simp only [coeff_succ_X_mul, coeff_zero_X_mul, map_zero, norm_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_succ]; ring

/-- 多项式的 ℓ¹ 范数 -/
def L1 (P : Polynomial F) : ℝ := ∑ l ∈ Finset.range (P.natDegree + 1), ‖σ (P.coeff l)‖

lemma Nr_poly (n : ℕ) (P : Polynomial F) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    Nr σ ρ n (P : PowerSeries F) ≤ L1 σ P := by
  have h1 : Nr σ ρ n (P : PowerSeries F) ≤ ∑ l ∈ Finset.range n, ‖σ (P.coeff l)‖ := by
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Polynomial.coeff_coe]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hρ0 hρ1)
  refine h1.trans ?_
  calc ∑ l ∈ Finset.range n, ‖σ (P.coeff l)‖
      ≤ ∑ l ∈ Finset.range (P.natDegree + 1 + n), ‖σ (P.coeff l)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
          (fun _ _ _ => norm_nonneg _)
    _ = L1 σ P := by
        rw [Finset.sum_range_add, L1]
        have : ∑ x ∈ Finset.range n, ‖σ (P.coeff (P.natDegree + 1 + x))‖ = 0 :=
          Finset.sum_eq_zero fun x _ => by
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
        rw [this, add_zero]

lemma L1_nonneg (P : Polynomial F) : 0 ≤ L1 σ P := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- 不动点方程的几何增长 -/
theorem fix_growth (w : PowerSeries F) (A : Polynomial F) (G : ℕ → Polynomial F) (d : ℕ)
    (hw : w = (A : PowerSeries F) + X * ∑ b ∈ Finset.range (d + 1), (G b : PowerSeries F) * w ^ b) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ m, ‖σ (coeff m w)‖ ≤ C * R ^ m := by
  set M : ℝ := L1 σ A + 1 with hM
  have hM0 : 0 ≤ M := by have := L1_nonneg σ A; linarith
  set Bs : ℝ := ∑ b ∈ Finset.range (d + 1), L1 σ (G b) * M ^ b with hBs
  have hBs0 : 0 ≤ Bs := Finset.sum_nonneg fun b _ => mul_nonneg (L1_nonneg σ _) (pow_nonneg hM0 _)
  set r : ℝ := 1 / (Bs + 1) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by linarith)]; linarith
  have hrB : r * Bs ≤ 1 := by
    rw [hr, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith
  have key : ∀ n, Nr σ r n w ≤ M := by
    intro n
    induction n with
    | zero => simp [Nr]; exact hM0
    | succ n ih =>
      have e := congrArg (Nr σ r (n + 1)) hw
      rw [e]
      refine (Nr_add σ _ _ _ hr0.le).trans ?_
      rw [Nr_X]
      have h2 : Nr σ r n (∑ b ∈ Finset.range (d + 1), (G b : PowerSeries F) * w ^ b) ≤ Bs := by
        refine (Nr_sum σ n _ _ hr0.le).trans (Finset.sum_le_sum fun b _ => ?_)
        refine (Nr_mul σ n _ _ hr0.le).trans ?_
        exact mul_le_mul (Nr_poly σ n _ hr0.le hr1) ((Nr_pow σ n w hr0.le b).trans
          (pow_le_pow_left₀ (Nr_nonneg σ hr0.le n w) ih b)) (Nr_nonneg σ hr0.le _ _)
          (L1_nonneg σ _)
      have h3 := Nr_poly σ (n + 1) A hr0.le hr1
      have h4 : r * Nr σ r n (∑ b ∈ Finset.range (d + 1), (G b : PowerSeries F) * w ^ b) ≤ 1 :=
        (mul_le_mul_of_nonneg_left h2 hr0.le).trans hrB
      linarith
  refine ⟨M, Bs + 1, hM0, by linarith, fun m => ?_⟩
  have h1 : ‖σ (coeff m w)‖ * r ^ m ≤ M := by
    refine le_trans ?_ (key (m + 1))
    rw [Nr, Finset.sum_range_succ]
    have := Finset.sum_nonneg (s := Finset.range m) fun l _ =>
      mul_nonneg (norm_nonneg (σ (coeff l w))) (pow_nonneg hr0.le l)
    linarith
  have hrm : r ^ m * (Bs + 1) ^ m = 1 := by
    rw [← mul_pow, hr, one_div, inv_mul_cancel₀ (by linarith), one_pow]
  calc ‖σ (coeff m w)‖ = ‖σ (coeff m w)‖ * r ^ m * (Bs + 1) ^ m := by
        rw [mul_assoc, hrm, mul_one]
    _ ≤ M * (Bs + 1) ^ m := mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

end Growth

section Hensel

variable {F : Type} [Field F]

lemma Xpow_dvd_of_coe (P : Polynomial F) (n : ℕ)
    (h : (X : PowerSeries F) ^ n ∣ (P : PowerSeries F)) : (Polynomial.X : Polynomial F) ^ n ∣ P := by
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [← Polynomial.coeff_coe]
  exact (PowerSeries.X_pow_dvd_iff.mp h) d hd

lemma cc_apply (P : Polynomial F) :
    Polynomial.coeToPowerSeries.ringHom P = (P : PowerSeries F) := rfl

/-- Hensel 化归：代数幂级数化成不动点方程 -/
theorem hensel (s : PowerSeries F) (P : Polynomial (Polynomial F))
    (h0 : (P.map Polynomial.coeToPowerSeries.ringHom).eval s = 0)
    (h1 : (P.derivative.map Polynomial.coeToPowerSeries.ringHom).eval s ≠ 0) :
    ∃ (r : ℕ) (S A : Polynomial F) (G : ℕ → Polynomial F) (d : ℕ) (w : PowerSeries F),
      s = (S : PowerSeries F) + X ^ (r + 1) * w ∧
      w = (A : PowerSeries F) + X * ∑ b ∈ Finset.range (d + 1), (G b : PowerSeries F) * w ^ b := by
  set cc := (Polynomial.coeToPowerSeries.ringHom : Polynomial F →+* PowerSeries F) with hcc
  set Qs := (P.derivative.map cc).eval s with hQs
  set r := Qs.order.toNat with hr
  set u := divXPowOrder Qs with hu
  have hQu : X ^ r * u = Qs := X_pow_order_mul_divXPowOrder
  have hu0 : constantCoeff u ≠ 0 := by
    rw [hu, constantCoeff_divXPowOrder]; exact coeff_order h1
  set S := trunc (r + 1) s with hS
  have hdvd : (X : PowerSeries F) ^ (r + 1) ∣ s - (S : PowerSeries F) := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, Polynomial.coeff_coe, hS, coeff_trunc, if_pos hm, sub_self]
  obtain ⟨w, hw⟩ := hdvd
  set h := s - (S : PowerSeries F) with hh
  have hsh : s = (S : PowerSeries F) + X ^ (r + 1) * w := by rw [← hw, hh]; ring
  set T := Polynomial.taylor S P with hT
  -- T(h) = 0
  have hT0 : (T.map cc).eval h = 0 := by
    rw [hT, Polynomial.map_taylor, Polynomial.taylor_eval, cc_apply, hh, sub_add_cancel, h0]
  -- T_1 = X^r q
  have hT1 : cc (T.coeff 1) = (P.derivative.map cc).eval (cc S) := by
    rw [hT, Polynomial.taylor_coeff_one, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  have hSs : (X : PowerSeries F) ^ (r + 1) ∣ cc S - s := by
    have : cc S - s = -(X ^ (r + 1) * w) := by rw [← hw, hh, cc_apply]; ring
    rw [this]; exact (dvd_neg).mpr (dvd_mul_right _ _)
  have hdiff : (X : PowerSeries F) ^ (r + 1) ∣ cc (T.coeff 1) - Qs := by
    have := Polynomial.sub_dvd_eval_sub (cc S) s (P.derivative.map cc)
    rw [← hT1, ← hQs] at this
    exact dvd_trans hSs this
  have hT1' : (X : PowerSeries F) ^ r ∣ cc (T.coeff 1) := by
    have h4 : cc (T.coeff 1) = (cc (T.coeff 1) - Qs) + Qs := by ring
    rw [h4]
    exact dvd_add (dvd_trans (pow_dvd_pow _ (Nat.le_succ r)) hdiff) (hQu ▸ dvd_mul_right _ _)
  obtain ⟨q, hq⟩ := Xpow_dvd_of_coe (T.coeff 1) r hT1'
  have hq0 : q.coeff 0 ≠ 0 := by
    obtain ⟨e, he⟩ := hdiff
    have hc := congrArg (coeff r) he
    rw [map_sub, ← hQu, hq, cc_apply, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      coeff_X_pow_mul', if_pos le_rfl, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      pow_succ, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_X_mul] at hc
    intro h0
    apply hu0
    rw [← coeff_zero_eq_constantCoeff_apply]
    have : coeff 0 (q : PowerSeries F) = 0 := by rw [Polynomial.coeff_coe]; exact h0
    rw [this] at hc
    linear_combination -hc
  -- V(Y) = T(X^(r+1) Y)
  set V := T.comp (Polynomial.C ((Polynomial.X : Polynomial F) ^ (r + 1)) * Polynomial.X) with hV
  have hVc : ∀ i, V.coeff i = T.coeff i * ((Polynomial.X : Polynomial F) ^ (r + 1)) ^ i := by
    intro i; rw [hV, Polynomial.comp_C_mul_X_coeff]
  have hVe : (V.map cc).eval w = 0 := by
    rw [hV, Polynomial.map_comp, Polynomial.eval_comp]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    rw [map_pow, show cc Polynomial.X = PowerSeries.X from Polynomial.coe_X, ← hw]; exact hT0
  have hVi : ∀ i, 1 ≤ i → (Polynomial.X : Polynomial F) ^ (2 * r + 1) ∣ V.coeff i := by
    intro i hi
    rw [hVc]
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · obtain rfl : i = 1 := by omega
      rw [hq, pow_one, show 2 * r + 1 = r + (r + 1) by ring, pow_add]
      exact mul_dvd_mul (dvd_mul_right _ _) dvd_rfl
    · rw [← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by nlinarith)) _
  have hV0 : (Polynomial.X : Polynomial F) ^ (2 * r + 1) ∣ V.coeff 0 := by
    apply Xpow_dvd_of_coe
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ'] at hVe
    have : (V.coeff 0 : PowerSeries F) = -∑ i ∈ Finset.range (V.map cc).natDegree,
        (V.map cc).coeff (i + 1) * w ^ (i + 1) := by
      rw [Polynomial.coeff_map, pow_zero, mul_one, cc_apply] at hVe
      linear_combination hVe
    rw [this, dvd_neg]
    refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left ?_ _
    rw [Polynomial.coeff_map, cc_apply]
    obtain ⟨z, hz⟩ := hVi (i + 1) (by omega)
    rw [hz, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    exact dvd_mul_right _ _
  have hCV : Polynomial.C ((Polynomial.X : Polynomial F) ^ (2 * r + 1)) ∣ V := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hV0
    · exact hVi i hi
  obtain ⟨W, hW⟩ := hCV
  have hXne : ((Polynomial.X : Polynomial F) ^ (2 * r + 1)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hWc : ∀ i, V.coeff i = Polynomial.X ^ (2 * r + 1) * W.coeff i := by
    intro i; rw [hW, Polynomial.coeff_C_mul]
  have hWe : (W.map cc).eval w = 0 := by
    rw [hW, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at hVe
    rcases mul_eq_zero.mp hVe with h | h
    · exfalso
      rw [cc_apply, Polynomial.coe_pow, Polynomial.coe_X] at h
      exact pow_ne_zero _ X_ne_zero h
    · exact h
  have hW1 : W.coeff 1 = q := by
    have := hWc 1
    rw [hVc, hq, pow_one, show 2 * r + 1 = r + (r + 1) by ring, pow_add] at this
    have h' : (Polynomial.X : Polynomial F) ^ r * Polynomial.X ^ (r + 1) * W.coeff 1 =
        Polynomial.X ^ r * Polynomial.X ^ (r + 1) * q := by linear_combination -this
    exact (mul_left_cancel₀ (by rw [← pow_add]; exact pow_ne_zero _ Polynomial.X_ne_zero) h')
  have hW2 : ∀ i, 2 ≤ i → (Polynomial.X : Polynomial F) ∣ W.coeff i := by
    intro i hi
    have := hWc i
    rw [hVc, ← pow_mul, show (r + 1) * i = (2 * r + 1) + ((r + 1) * i - (2 * r + 1)) by
      have : 2 * r + 1 ≤ (r + 1) * i := by nlinarith
      omega, pow_add] at this
    have h' : W.coeff i = T.coeff i * Polynomial.X ^ ((r + 1) * i - (2 * r + 1)) := by
      apply mul_left_cancel₀ hXne
      linear_combination -this
    rw [h']
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by
      have : 2 * r + 1 < (r + 1) * i := by nlinarith
      omega)) _
  set q0 := q.coeff 0 with hq0def
  set W' := W - Polynomial.C (W.coeff 0) - Polynomial.C (Polynomial.C q0) * Polynomial.X with hW'
  have hW'd : Polynomial.C (Polynomial.X : Polynomial F) ∣ W' := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [hW', Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_C_mul_X]
    rcases Nat.lt_or_ge i 2 with h2 | h2
    · interval_cases i
      · simp
      · simp only [one_ne_zero, if_false, if_true, sub_zero, hW1]
        exact Polynomial.X_dvd_sub_C
    · rw [if_neg (by omega), if_neg (by omega), sub_zero, sub_zero]
      exact hW2 i h2
  obtain ⟨H, hH⟩ := hW'd
  have hWeq : W = Polynomial.C (W.coeff 0) + Polynomial.C (Polynomial.C q0) * Polynomial.X +
      Polynomial.C Polynomial.X * H := by rw [← hH, hW']; ring
  have hE : (W.coeff 0 : PowerSeries F) + PowerSeries.C q0 * w +
      X * (H.map cc).eval w = 0 := by
    rw [hWeq] at hWe
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      hcc, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X] using hWe
  set a := q0⁻¹ with ha
  have hinv : PowerSeries.C a * PowerSeries.C q0 = (1 : PowerSeries F) := by
    rw [← map_mul, ha, inv_mul_cancel₀ hq0, map_one]
  refine ⟨r, S, -(Polynomial.C a) * W.coeff 0, fun b => -(Polynomial.C a) * H.coeff b,
    (H.map cc).natDegree, w, hsh, ?_⟩
  have hsum : ∑ b ∈ Finset.range ((H.map cc).natDegree + 1),
      (((-(Polynomial.C a) * H.coeff b : Polynomial F)) : PowerSeries F) * w ^ b =
      -(PowerSeries.C a) * (H.map cc).eval w := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Polynomial.coeff_map, cc_apply, Polynomial.coe_mul, Polynomial.coe_neg, Polynomial.coe_C]
    ring
  rw [hsum, Polynomial.coe_mul, Polynomial.coe_neg, Polynomial.coe_C]
  linear_combination (PowerSeries.C a) * hE - w * hinv

end Hensel

section Eis

open NumberField Classical

variable {F : Type} [Field F] [NumberField F]

/-- Eisenstein 性质 -/
def Eis (s : PowerSeries F) : Prop :=
  ∃ (D : 𝓞 F) (C R : ℝ), D ≠ 0 ∧ 0 ≤ C ∧ 1 ≤ R ∧
    (∀ m, IsIntegral ℤ (((D : F)) ^ (m + 1) * coeff m s)) ∧
    ∀ (σ : F →+* ℂ) m, ‖σ (coeff m s)‖ ≤ C * R ^ m

lemma exists_D (t : Finset F) : ∃ D : 𝓞 F, D ≠ 0 ∧ ∀ x ∈ t, IsIntegral ℤ ((D : F) * x) := by
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ (L := F) t
  refine ⟨(y : 𝓞 F), ?_, fun x hx => ?_⟩
  · intro h
    have : ((y : 𝓞 F) : F) = 0 := by rw [h]; rfl
    push_cast at this
    exact hy0 (by exact_mod_cast this)
  · have := hy x hx
    rw [zsmul_eq_mul] at this
    push_cast
    exact this

lemma uniform_bound (s : PowerSeries F)
    (h : ∀ σ : F →+* ℂ, ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ m, ‖σ (coeff m s)‖ ≤ C * R ^ m) :
    ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧ ∀ (σ : F →+* ℂ) m, ‖σ (coeff m s)‖ ≤ C * R ^ m := by
  choose C R hC hR hb using h
  refine ⟨∑ σ, C σ, ∑ σ, R σ + 1, Finset.sum_nonneg fun σ _ => hC σ,
    by have := Finset.sum_nonneg (s := Finset.univ) fun σ _ => (zero_le_one.trans (hR σ)); linarith,
    fun σ m => (hb σ m).trans ?_⟩
  have h1 : C σ ≤ ∑ σ, C σ := Finset.single_le_sum (fun σ _ => hC σ) (Finset.mem_univ σ)
  have h2 : R σ ≤ ∑ σ, R σ + 1 := by
    have := Finset.single_le_sum (f := R) (fun σ _ => (zero_le_one.trans (hR σ))) (Finset.mem_univ σ)
    linarith
  exact mul_le_mul h1 (pow_le_pow_left₀ (zero_le_one.trans (hR σ)) h2 m)
    (pow_nonneg (zero_le_one.trans (hR σ)) m) ((hC σ).trans h1)

lemma coeff_mem_or_zero (P : Polynomial F) (i : ℕ) :
    P.coeff i ∈ (Finset.range (P.natDegree + 1)).image P.coeff ∨ P.coeff i = 0 := by
  by_cases hi : i ≤ P.natDegree
  · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  · exact Or.inr (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))

lemma int_of_mem {D : F} {t : Finset F} (h : ∀ x ∈ t, IsIntegral ℤ (D * x)) (P : Polynomial F)
    (hP : (Finset.range (P.natDegree + 1)).image P.coeff ⊆ t) (i : ℕ) :
    IsIntegral ℤ (D * P.coeff i) := by
  rcases coeff_mem_or_zero P i with hi | hi
  · exact h _ (hP hi)
  · rw [hi, mul_zero]; exact isIntegral_zero

lemma Eis_fix (w : PowerSeries F) (A : Polynomial F) (G : ℕ → Polynomial F) (d : ℕ)
    (hw : w = (A : PowerSeries F) + X * ∑ b ∈ Finset.range (d + 1), (G b : PowerSeries F) * w ^ b) :
    Eis w := by
  classical
  set t := (Finset.range (A.natDegree + 1)).image A.coeff ∪
    (Finset.range (d + 1)).biUnion (fun b => (Finset.range ((G b).natDegree + 1)).image (G b).coeff)
  obtain ⟨D0, hD0, hD⟩ := exists_D t
  have hA := int_of_mem hD A Finset.subset_union_left
  have hG : ∀ b < d + 1, ∀ i, IsIntegral ℤ ((D0 : F) * (G b).coeff i) := fun b hb =>
    int_of_mem hD (G b) (fun x hx => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨b, Finset.mem_range.mpr hb, hx⟩))
  have hDi : IsIntegral ℤ (D0 : F) := (D0.2 : _)
  have hint := fix_integral (D0 : F) hDi w A G d hw hA hG
  obtain ⟨C, R, hC, hR, hb⟩ := uniform_bound w fun σ => fix_growth σ w A G d hw
  refine ⟨D0 ^ (d + 1), C, R, pow_ne_zero _ hD0, hC, hR, fun m => ?_, hb⟩
  have := hint m
  push_cast
  rwa [← pow_mul]

lemma Eis_poly (P : Polynomial F) : Eis (P : PowerSeries F) := by
  obtain ⟨D, hD0, hD⟩ := exists_D ((Finset.range (P.natDegree + 1)).image P.coeff)
  have hDi : IsIntegral ℤ (D : F) := (D.2 : _)
  obtain ⟨C, R, hC, hR, hb⟩ := uniform_bound (P : PowerSeries F) fun σ =>
    ⟨L1 σ P, 1, L1_nonneg σ P, le_rfl, fun m => by
      rw [one_pow, mul_one, Polynomial.coeff_coe]
      rcases coeff_mem_or_zero P m with hm | hm
      · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
        have : P.coeff m = P.coeff i := he.symm
        rw [this]
        exact Finset.single_le_sum (f := fun l => ‖σ (P.coeff l)‖) (fun _ _ => norm_nonneg _) hi
      · rw [hm, map_zero, norm_zero]; exact L1_nonneg σ P⟩
  refine ⟨D, C, R, hD0, hC, hR, fun m => ?_, hb⟩
  rw [Polynomial.coeff_coe, pow_succ, mul_assoc]
  exact (hDi.pow _).mul (int_of_mem hD P subset_rfl m)

lemma Eis_add {f g : PowerSeries F} (hf : Eis f) (hg : Eis g) : Eis (f + g) := by
  obtain ⟨D1, C1, R1, hD1, hC1, hR1, hi1, hb1⟩ := hf
  obtain ⟨D2, C2, R2, hD2, hC2, hR2, hi2, hb2⟩ := hg
  refine ⟨D1 * D2, C1 + C2, max R1 R2, mul_ne_zero hD1 hD2, by linarith,
    hR1.trans (le_max_left _ _), fun m => ?_, fun σ m => ?_⟩
  · have e : ((D1 * D2 : 𝓞 F) : F) ^ (m + 1) * coeff m (f + g) =
        (D2 : F) ^ (m + 1) * ((D1 : F) ^ (m + 1) * coeff m f) +
        (D1 : F) ^ (m + 1) * ((D2 : F) ^ (m + 1) * coeff m g) := by
      push_cast; rw [map_add]; ring
    rw [e]
    exact (((D2.2 : IsIntegral ℤ (D2 : F)).pow _).mul (hi1 m)).add
      (((D1.2 : IsIntegral ℤ (D1 : F)).pow _).mul (hi2 m))
  · rw [map_add, map_add]
    refine (norm_add_le _ _).trans ?_
    have h1 : R1 ^ m ≤ (max R1 R2) ^ m :=
      pow_le_pow_left₀ (zero_le_one.trans hR1) (le_max_left _ _) m
    have h2 : R2 ^ m ≤ (max R1 R2) ^ m :=
      pow_le_pow_left₀ (zero_le_one.trans hR2) (le_max_right _ _) m
    have := hb1 σ m
    have := hb2 σ m
    nlinarith [mul_le_mul_of_nonneg_left h1 hC1, mul_le_mul_of_nonneg_left h2 hC2]

lemma Eis_shift {w : PowerSeries F} (hw : Eis w) (n : ℕ) : Eis (X ^ n * w) := by
  obtain ⟨D, C, R, hD, hC, hR, hi, hb⟩ := hw
  refine ⟨D, C, R, hD, hC, hR, fun m => ?_, fun σ m => ?_⟩
  · rw [coeff_X_pow_mul']
    split_ifs with h
    · have e : (D : F) ^ (m + 1) * coeff (m - n) w =
          (D : F) ^ n * ((D : F) ^ (m - n + 1) * coeff (m - n) w) := by
        rw [← mul_assoc, ← pow_add]; congr 2; omega
      rw [e]; exact (((D.2 : IsIntegral ℤ (D : F))).pow _).mul (hi _)
    · rw [mul_zero]; exact isIntegral_zero
  · rw [coeff_X_pow_mul']
    split_ifs with h
    · exact (hb σ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hR (Nat.sub_le m n)) hC)
    · rw [map_zero, norm_zero]; exact mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _)

/-- 代数幂级数满足 Eisenstein 性质 -/
theorem Eis_of_alg (s : PowerSeries F) (P : Polynomial (Polynomial F))
    (h0 : (P.map Polynomial.coeToPowerSeries.ringHom).eval s = 0)
    (h1 : (P.derivative.map Polynomial.coeToPowerSeries.ringHom).eval s ≠ 0) : Eis s := by
  obtain ⟨r, S, A, G, d, w, hs, hw⟩ := hensel s P h0 h1
  rw [hs]
  exact Eis_add (Eis_poly S) (Eis_shift (Eis_fix w A G d hw) _)

end Eis

end

end DEX

namespace DEX

open PowerSeries

noncomputable section

section Assemble

variable {F K : Type} [Field F] [Field K] [Algebra F K]

lemma jR_alg (O : ValuationSubring K) (S : PAdic F O)
    (hι : ∀ c : F, ((S.ι c : O) : K) = algebraMap F K c) (c : F) :
    jR O S (algebraMap F K c) = algebraMap F (LaurentSeries F) c := by
  rw [← hι, jR_O, S.φ_ι, HahnSeries.ofPowerSeries_C]
  exact Eq.symm (LaurentSeries.algebraMap_apply F c)

lemma single_one_zpow (z : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ z = HahnSeries.single z 1 := by
  have hpos : ∀ n : ℕ, (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ^ n =
      HahnSeries.single (n : ℤ) 1 := by
    intro n; rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  cases z with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, hpos]
  | negSucc n =>
    rw [zpow_negSucc, hpos]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, one_mul]
    rw [show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega]
    rfl

/-- π 在 F 上超越 -/
lemma π_transc (hK : PluriRank.FFHyp F K) (O : ValuationSubring K) (S : PAdic F O)
    (hι : ∀ c : F, ((S.ι c : O) : K) = algebraMap F K c) : Transcendental F (S.π : K) := by
  intro halg
  obtain ⟨c, hc⟩ := hK.const _ halg.isIntegral
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply S.π0
    apply Subtype.ext
    rw [← hc, map_zero]; rfl
  apply S.πnu
  have : S.π = S.ι c := Subtype.ext (by rw [hι, hc])
  rw [this]
  exact (isUnit_iff_ne_zero.mpr hc0).map S.ι

/-- K 在 F[π] 上代数 -/
lemma alg_over_π (hK : PluriRank.FFHyp F K) (π : K) (hπ : Transcendental F π) :
    Algebra.IsAlgebraic (Algebra.adjoin F {π}) K := by
  obtain ⟨t, ht, _, hfin⟩ := hK.sep
  have h1 : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range fun _ : Unit => t)) K := by
    rw [Set.range_const]; exact Algebra.IsAlgebraic.of_finite _ _
  rw [IntermediateField.isAlgebraic_adjoin_iff_top] at h1
  have hb : IsTranscendenceBasis F (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_iff_isAlgebraic.mpr h1
  have htr := hb.cardinalMk_eq_trdeg
  have hb2 : IsTranscendenceBasis F (fun _ : Unit => π) :=
    (algebraicIndependent_unique_type_iff.mpr hπ).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [← htr])
  have := hb2.isAlgebraic
  rwa [Set.range_const] at this

/-- 极小次数的可分零化多项式 -/
lemma exists_sep_poly [CharZero F] (π : K) (hπ : Transcendental F π)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin F {π}) K) (g : K) :
    ∃ P : Polynomial (Polynomial F),
      (P.map (Polynomial.aeval π).toRingHom).eval g = 0 ∧
      (P.derivative.map (Polynomial.aeval π).toRingHom).eval g ≠ 0 := by
  classical
  set ev := (Polynomial.aeval π : Polynomial F →ₐ[F] K).toRingHom with hev
  have hinj : Function.Injective ev := (transcendental_iff_injective.mp hπ)
  have hex : ∃ n, ∃ P : Polynomial (Polynomial F), P.natDegree = n ∧ P ≠ 0 ∧
      (P.map ev).eval g = 0 := by
    obtain ⟨Q, hQ0, hQ⟩ := halg.isAlgebraic g
    let ψ : Polynomial F →+* Algebra.adjoin F {π} :=
      ev.codRestrict (Algebra.adjoin F {π}) fun p => by
        rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
    have hψ : Function.Surjective ψ := by
      rintro ⟨a, ha⟩
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨p, hp⟩ := ha
      exact ⟨p, Subtype.ext hp⟩
    obtain ⟨P, hP⟩ := Polynomial.map_surjective ψ hψ Q
    refine ⟨P.natDegree, P, rfl, ?_, ?_⟩
    · rintro rfl; apply hQ0; rw [← hP, Polynomial.map_zero]
    · have hcomp : ev = (algebraMap (Algebra.adjoin F {π}) K).comp ψ :=
        RingHom.ext fun p => rfl
      rw [hcomp, ← Polynomial.map_map, hP, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hQ
  set n := Nat.find hex with hn
  obtain ⟨P, hPd, hP0, hPe⟩ := Nat.find_spec hex
  refine ⟨P, hPe, fun hd => ?_⟩
  have hdeg : P.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.map_C, Polynomial.eval_C] at hPe
    apply hP0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, (map_eq_zero_iff ev hinj).mp hPe, map_zero]
  have hD0 : P.derivative ≠ 0 := by
    intro h0
    apply hdeg
    have := Polynomial.eq_C_of_derivative_eq_zero h0
    rw [this, Polynomial.natDegree_C]
  have hlt := Polynomial.natDegree_derivative_lt hdeg
  have := Nat.find_min hex (m := P.derivative.natDegree) (by rw [← hPd]; exact hlt)
  exact this ⟨P.derivative, rfl, hD0, hd⟩

end Assemble

end

end DEX

namespace DEX

open PowerSeries

noncomputable section

section Final

variable {F K : Type} [Field F] [Field K] [Algebra F K]

lemma poly_of [CharZero F] (hK : PluriRank.FFHyp F K) (O : ValuationSubring K) (S : PAdic F O)
    (hι : ∀ c : F, ((S.ι c : O) : K) = algebraMap F K c) (g : O) :
    ∃ P : Polynomial (Polynomial F),
      (P.map Polynomial.coeToPowerSeries.ringHom).eval (S.φ g) = 0 ∧
      (P.derivative.map Polynomial.coeToPowerSeries.ringHom).eval (S.φ g) ≠ 0 := by
  have hπt := π_transc hK O S hι
  obtain ⟨P, h0, h1⟩ := exists_sep_poly (S.π : K) hπt (alg_over_π hK _ hπt) (g : K)
  set evO : Polynomial F →+* O := Polynomial.eval₂RingHom S.ι S.π with hevO
  have hK' : (algebraMap O K).comp evO = (Polynomial.aeval (S.π : K)).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · show algebraMap O K (Polynomial.eval₂ S.ι S.π (Polynomial.C c)) =
        Polynomial.aeval (S.π : K) (Polynomial.C c)
      rw [Polynomial.eval₂_C, Polynomial.aeval_C]
      exact hι c
    · show algebraMap O K (Polynomial.eval₂ S.ι S.π Polynomial.X) =
        Polynomial.aeval (S.π : K) Polynomial.X
      rw [Polynomial.eval₂_X, Polynomial.aeval_X]
      rfl
  have hφ : S.φ.comp evO = Polynomial.coeToPowerSeries.ringHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · show S.φ (Polynomial.eval₂ S.ι S.π (Polynomial.C c)) =
        Polynomial.coeToPowerSeries.ringHom (Polynomial.C c)
      rw [Polynomial.eval₂_C, S.φ_ι, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
    · show S.φ (Polynomial.eval₂ S.ι S.π Polynomial.X) =
        Polynomial.coeToPowerSeries.ringHom Polynomial.X
      rw [Polynomial.eval₂_X, S.φ_π, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  have e1 : ∀ Q : Polynomial (Polynomial F),
      (Q.map Polynomial.coeToPowerSeries.ringHom).eval (S.φ g) = S.φ ((Q.map evO).eval g) := by
    intro Q
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hφ]
  have e2 : ∀ Q : Polynomial (Polynomial F),
      (Q.map (Polynomial.aeval (S.π : K)).toRingHom).eval (g : K) =
        algebraMap O K ((Q.map evO).eval g) := by
    intro Q
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hK']
    rfl
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  refine ⟨P, ?_, ?_⟩
  · rw [e1]
    have : (P.map evO).eval g = 0 := by
      apply hinj; rw [← e2, h0, map_zero]
    rw [this, map_zero]
  · rw [e1]
    intro h
    apply h1
    rw [e2, (map_eq_zero_iff _ S.φ_injective).mp h, map_zero]

end Final

end

end DEX

namespace DLExp

noncomputable section

theorem exists_good_expansion (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : PluriRank.FFHyp F K) (O : ValuationSubring K)
    (hO : (∀ a : F, algebraMap F K a ∈ O) ∧ O ≠ ⊤ ∧
      ∀ z ∈ O, ∃ c : F, z - algebraMap F K c ∈ O.nonunits) :
    ∃ j : K →ₐ[F] LaurentSeries F,
      ((∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ O) ∧
      ∀ f : K, ∃ (D : NumberField.RingOfIntegers F) (C R : ℝ), D ≠ 0 ∧
        (∀ m : ℤ, IsIntegral ℤ (((D : F)) ^ (m - (j f).order + 1).toNat * (j f).coeff m)) ∧
        ∀ (σ : F →+* ℂ) (m : ℤ), ‖σ ((j f).coeff m)‖ ≤ C * R ^ (m - (j f).order).toNat := by
  obtain ⟨algR, tower, hS⟩ := PluriRank.FF0 hK
  haveI hdvr : IsDiscreteValuationRing O := PluriRank.FFP_dvr hS O ⟨hO.1, hO.2.1⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  set S := DEX.padicOf O hO.1 hO.2.2 π hπ with hSdef
  have hι : ∀ c : F, ((S.ι c : O) : K) = algebraMap F K c := fun c => rfl
  let j : K →ₐ[F] LaurentSeries F := { DEX.jR O S with commutes' := DEX.jR_alg O S hι }
  have hj : ∀ f, j f = DEX.jR O S f := fun f => rfl
  refine ⟨j, ⟨⟨(S.π : K), DEX.jR_π O S⟩, fun f => DEX.jR_order_iff O S f⟩, fun f => ?_⟩
  by_cases hf : f = 0
  · refine ⟨1, 0, 1, one_ne_zero, fun m => ?_, fun σ m => ?_⟩
    · rw [hf, map_zero, HahnSeries.coeff_zero, mul_zero]; exact isIntegral_zero
    · rw [hf, map_zero, HahnSeries.coeff_zero, map_zero, norm_zero, zero_mul]
  have hx0 : j f ≠ 0 := by
    intro h; apply hf
    exact (map_eq_zero_iff (DEX.jR O S) (DEX.jR O S).injective).mp h
  set x := j f with hx
  set o := x.order with ho
  set g : K := f * (S.π : K) ^ (-o) with hg
  have hjπ : j (S.π : K) = HahnSeries.single (1 : ℤ) (1 : F) := by
    rw [hj, DEX.jR_O, S.φ_π, HahnSeries.ofPowerSeries_X]
  have hjg : j g = HahnSeries.ofPowerSeries ℤ F x.powerSeriesPart := by
    rw [LaurentSeries.ofPowerSeries_powerSeriesPart, hg, map_mul, map_zpow₀, hjπ,
      DEX.single_one_zpow, mul_comm]
  have hgO : g ∈ O := (DEX.jR_order_iff O S g).mp (by
    rw [← hj, hjg]; exact DEX.ofPS_order_nonneg _)
  have hφg : S.φ ⟨g, hgO⟩ = x.powerSeriesPart := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← DEX.jR_O]; exact hjg
  obtain ⟨P, h0, h1⟩ := DEX.poly_of hK O S hι ⟨g, hgO⟩
  rw [hφg] at h0 h1
  obtain ⟨D, C, R, hD, hC, hR, hi, hb⟩ := DEX.Eis_of_alg _ P h0 h1
  refine ⟨D, C, R, hD, fun m => ?_, fun σ m => ?_⟩
  · by_cases hm : m < o
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hm, mul_zero]; exact isIntegral_zero
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = o + n := ⟨(m - o).toNat, by omega⟩
      have hc : x.coeff m = PowerSeries.coeff n x.powerSeriesPart := by
        rw [LaurentSeries.powerSeriesPart_coeff, hn]
      rw [hc, show (m - o + 1).toNat = n + 1 by omega]
      exact hi n
  · by_cases hm : m < o
    · rw [HahnSeries.coeff_eq_zero_of_lt_order hm, map_zero, norm_zero]
      exact mul_nonneg hC (pow_nonneg (zero_le_one.trans hR) _)
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, m = o + n := ⟨(m - o).toNat, by omega⟩
      have hc : x.coeff m = PowerSeries.coeff n x.powerSeriesPart := by
        rw [LaurentSeries.powerSeriesPart_coeff, hn]
      rw [hc, show (m - o).toNat = n by omega]
      exact hb σ n

end

end DLExp
