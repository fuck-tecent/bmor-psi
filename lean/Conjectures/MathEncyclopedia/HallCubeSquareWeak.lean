import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

-- The abc bound is the verified OpenAI/math port by aeterrno-amora,
-- commit c469840e89ce740127b60b95baaa5e2647665487, Apache-2.0.

private def BeeHallABC : Prop := (by
  classical
  exact
    let radical := fun n : ℕ => n.primeFactors.prod id
    ∀ (ε : ℝ) (hε : 0 < ε), ∃ K,
        ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        c < K * (radical <| a * b * c : ℝ)^(1 + ε))

-- Reduce the smaller power u and the gap d by their common divisor.
private theorem bee_hall_reduce (x y d u v : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (hu : 0 < u) (hs : u + d = v) (hp : u * v = x^3 * y^2) :
    ∃ a b g : ℕ, 0 < a ∧ 0 < b ∧ 0 < g ∧
      ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime ∧ v = (a+b) * g ∧
      (a*b*(a+b)).primeFactors.prod id * g ≤ x*y*d := by
  let g := Nat.gcd u d
  obtain ⟨a,b,hab,(ha : u = a*g),(hb : d = b*g)⟩ := Nat.exists_coprime u d
  have hvg : v = (a+b)*g := by rw [add_mul, ← ha, ← hb, hs]
  have hag : 0 < a*g := ha ▸ hu
  have hbg : 0 < b*g := hb ▸ hd
  have hag' := Nat.pos_of_mul_pos_right hag
  have hbg' := Nat.pos_of_mul_pos_right hbg
  have hg := Nat.pos_of_mul_pos_left hag
  refine ⟨a,b,g,hag',hbg',hg,?_,hvg,?_⟩
  · have hac := Nat.coprime_self_add_right.mpr hab
    have hbc := Nat.coprime_add_self_right.mpr hab.symm
    intro s h₁ t h₂ hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
    rcases h₁ with h₁ | h₁ | h₁ <;> rcases h₂ with h₂ | h₂ | h₂ <;>
      subst s <;> subst t <;>
      first | exact hab | exact hab.symm | exact hac | exact hac.symm
            | exact hbc | exact hbc.symm | exact (hne rfl).elim
  · have hxy : x*y*b ≠ 0 := by positivity
    have hp' : a*b*(a+b) ∣ (x*y*b)^3 := by
      refine ⟨y*b^2*g^2, ?_⟩
      calc
        (x*y*b)^3 = (x^3*y^2)*y*b^3 := by ring
        _ = a*b*(a+b) * (y*b^2*g^2) := by rw [← hp, ha, hvg]; ring
    have hdiv : (a*b*(a+b)).primeFactors.prod id ∣ x*y*b :=
      (Nat.prod_primeFactors_dvd_iff hxy).mpr
        ((Nat.exists_dvd_pow_iff (by positivity) hxy).mp ⟨3,hp'⟩)
    rw [hb, ← mul_assoc]
    exact Nat.mul_le_mul_right g (Nat.le_of_dvd (Nat.pos_of_ne_zero hxy) hdiv)

-- The radical of the coprime triple loses the full common factor of the gap.
private theorem bee_hall_abc (abc : BeeHallABC) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y d : ℕ, 0 < x → 0 < y → 0 < d →
      (x^3 + d = y^2 ∨ y^2 + d = x^3) →
      (x : ℝ)^3 < K * ((x : ℝ)*y*d) * (((x : ℝ)*y*d)^δ) := by
  obtain ⟨k, hk⟩ := abc δ hδ
  let K := max 1 k
  have hK : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := le_trans zero_le_one hK
  refine ⟨K, hK, ?_⟩
  intro x y d hx hy hd h
  let u := min (x^3) (y^2)
  let v := max (x^3) (y^2)
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hs : u + d = v := by
    rcases h with h | h
    · have hm : x^3 ≤ y^2 := by omega
      simpa only [u,v,min_eq_left hm,max_eq_right hm] using h
    · have hm : y^2 ≤ x^3 := by omega
      simpa only [u,v,min_eq_right hm,max_eq_left hm] using h
  have hp : u * v = x^3 * y^2 := by
    rcases le_total (x^3) (y^2) with hxy | hxy
    · simp only [u,v,min_eq_left hxy,max_eq_right hxy]
    · simp only [u,v,min_eq_right hxy,max_eq_left hxy,mul_comm]
  obtain ⟨a,b,g,ha,hb,hg,hab,hv,hr⟩ := bee_hall_reduce x y d u v hx hy hd hu hs hp
  let R := (a*b*(a+b)).primeFactors.prod id
  have hsmall : R ≤ x*y*d := le_trans (Nat.le_mul_of_pos_right R hg) hr
  have hr' : (R : ℝ) * g ≤ (x : ℝ)*y*d := by exact_mod_cast hr
  have hsmall' : (R : ℝ) ≤ (x : ℝ)*y*d := by exact_mod_cast hsmall
  have ha' : ((a+b : ℕ) : ℝ) < K * (R : ℝ)^(1+δ) :=
    lt_of_lt_of_le (hk a b (a+b) ha hb (by omega) hab rfl)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
  rw [Real.rpow_one_add' (by positivity) (by positivity)] at ha'
  have hle : x^3 ≤ (a+b)*g := hv ▸ (show x^3 ≤ v from le_max_left _ _)
  calc
    (x : ℝ)^3 ≤ ((a+b : ℕ) : ℝ) * g := by exact_mod_cast hle
    _ < K * ((R : ℝ) * (R : ℝ)^δ) * g :=
      mul_lt_mul_of_pos_right ha' (by positivity)
    _ = K * ((R : ℝ) * g) * (R : ℝ)^δ := by ring
    _ ≤ K * ((x : ℝ)*y*d) * (((x : ℝ)*y*d)^δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hr' hK0)
        (Real.rpow_le_rpow (by positivity) hsmall' hδ.le)
        (Real.rpow_nonneg (by positivity) _) (by positivity)

-- In the near case, the product x*y*d is at most x^4. This is why
-- the abc exponent can be chosen to be one plus a quarter of ε.
private theorem bee_hall_real (x y d K ε : ℝ) (hε : 0 < ε) (hK : 1 ≤ K)
    (hx : 2 ≤ x) (hy : 0 ≤ y) (hd : 0 < d) (hdx : d < x)
    (hs : y^2 ≤ x^3+d) (h : x^3 < K * (x*y*d) * ((x*y*d)^(ε/4))) :
    (2*K)⁻¹ * x ^ (2⁻¹-ε : ℝ) < d := by
  have hx0 : 0 < x := hd.trans hdx
  have hK0 : 0 < K := by linarith
  have hx3 : x ≤ x^3 := by nlinarith [mul_nonneg hx0.le (show 0 ≤ x^2-1 by nlinarith)]
  have hysq : y^2 ≤ 2*x^3 := by linarith
  have hy' : y ≤ x^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (pow_nonneg hx0.le 3)]
  have hhalf : (x ^ (2⁻¹ : ℝ))^2 = x := by
    rw [← Real.rpow_mul_natCast hx0.le]
    norm_num
  have hyhalf : y * x ^ (2⁻¹ : ℝ) ≤ 2*x^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hhalf]
    nlinarith [mul_le_mul_of_nonneg_right hysq hx0.le, pow_nonneg hx0.le 4]
  have hxy : x*y*d ≤ x^4 := by
    calc
      x*y*d ≤ x*x^2*x := by gcongr
      _ = x^4 := by ring
  have hrpow : (x*y*d)^(ε/4) ≤ x^ε := by
    calc
      (x*y*d)^(ε/4) ≤ (x^4)^(ε/4) := Real.rpow_le_rpow (by positivity) hxy (by positivity)
      _ = x^ε := by rw [← Real.rpow_natCast_mul hx0.le]; congr 1; push_cast; ring
  by_contra! hbad
  apply h.not_ge
  calc
    K * (x*y*d) * ((x*y*d)^(ε/4)) ≤ K * (x*y*((2*K)⁻¹ * x ^ (2⁻¹-ε : ℝ))) * x^ε := by
      gcongr
    _ = x/2 * (y * (x ^ (2⁻¹-ε : ℝ) * x^ε)) := by field_simp
    _ = x/2 * (y * x ^ (2⁻¹ : ℝ)) := by rw [← Real.rpow_add hx0, sub_add_cancel]
    _ ≤ x/2 * (2*x^2) := mul_le_mul_of_nonneg_left hyhalf (by positivity)
    _ = x^3 := by ring

private theorem bee_hall_finish (abc : BeeHallABC) : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℤ, y^2 ≠ x^3 → |(y : ℝ)^2 - (x : ℝ)^3| > C * |(x : ℝ)| ^ (2⁻¹-ε : ℝ)) := by
  intro ε hε
  obtain ⟨K,hK,hA⟩ := bee_hall_abc abc (ε/4) (by positivity)
  have hK0 : 0 < K := by linarith
  let C := (2*K)⁻¹
  have hC : 0 < C := by unfold C; positivity
  have hC1 : C < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨C,hC,?_⟩
  intro x y hneq
  let X := x.natAbs
  let Y := y.natAbs
  let d := (y^2-x^3).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hneq)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  have hd0 : (0 : ℝ) < d := by positivity
  have hdc : (d : ℝ) = |(y : ℝ)^2 - (x : ℝ)^3| := by
    unfold d
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_pow, Int.cast_pow]
  have hxc : (X : ℝ) = |(x : ℝ)| := by rw [show X = x.natAbs from rfl, Nat.cast_natAbs, Int.cast_abs]
  have hyc : (Y : ℝ)^2 = (y : ℝ)^2 := by
    unfold Y
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  rw [← hdc, ← hxc]
  change C * (X : ℝ) ^ (2⁻¹ - ε : ℝ) < (d : ℝ)
  by_cases hsmall : X ≤ 1
  · have hle : (X : ℝ) ^ (2⁻¹ - ε : ℝ) ≤ 1 := by
      rcases (show X = 0 ∨ X = 1 by omega) with hx | hx
      · rw [hx, Nat.cast_zero]; exact Real.zero_rpow_le_one _
      · rw [hx, Nat.cast_one, Real.one_rpow]
    exact lt_of_le_of_lt ((mul_le_mul_of_nonneg_left hle hC.le).trans_eq (mul_one C))
      (lt_of_lt_of_le hC1 hd1)
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hx1 : (1 : ℝ) ≤ X := by linarith
  have hx0 : (0 : ℝ) < X := by linarith
  by_cases hfar : (X : ℝ) ≤ d
  · calc
      C * (X : ℝ) ^ (2⁻¹ - ε : ℝ) ≤ C * X := mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_one_le hx1 (by linarith)) hC.le
      _ < (X : ℝ) := (mul_lt_mul_of_pos_right hC1 hx0).trans_eq (one_mul _)
      _ ≤ (d : ℝ) := hfar
  have hdx : (d : ℝ) < X := lt_of_not_ge hfar
  have hx3 : (X : ℝ) ≤ (X : ℝ)^3 := by
    nlinarith [mul_nonneg hx0.le (show 0 ≤ (X : ℝ)^2-1 by nlinarith)]
  have hpos : (0 : ℝ) ≤ x := by
    by_contra! hn
    have hle := le_abs_self ((y : ℝ)^2 - (x : ℝ)^3)
    have hx' : (x : ℝ) = -(X : ℝ) := by rw [hxc, abs_of_neg hn, neg_neg]
    rw [← hdc, hx'] at hle
    nlinarith [sq_nonneg (y : ℝ)]
  have hgap : (d : ℝ) = |(Y : ℝ)^2 - (X : ℝ)^3| := by
    rw [hyc,hxc,abs_of_nonneg hpos,hdc]
  have hpair : (X : ℝ)^3 + d = (Y : ℝ)^2 ∨ (Y : ℝ)^2 + d = (X : ℝ)^3 := by
    rcases le_total ((X : ℝ)^3) ((Y : ℝ)^2) with hxy | hxy
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hgap
      left; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hgap
      right; linarith
  have hY : 0 < Y := by
    by_contra! h
    have hz : (Y : ℝ) = 0 := by simp [show Y = 0 by omega]
    rw [hz] at hpair
    rcases hpair with h | h <;> linarith
  have hnat : X^3+d = Y^2 ∨ Y^2+d = X^3 := by exact_mod_cast hpair
  have hs : (Y : ℝ)^2 ≤ (X : ℝ)^3 + d := by rcases hpair with h | h <;> linarith
  exact bee_hall_real X Y d K ε hε hK hx (by positivity) hd0 hdx hs
    (hA X Y d (by omega) hY hd hnat)

theorem Conjectures.MathEncyclopedia.HallCubeSquareWeak : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x y : ℤ, y^2 ≠ x^3 → |(y : ℝ)^2 - (x : ℝ)^3| > C * |(x : ℝ)| ^ (2⁻¹-ε : ℝ)) := by
  exact bee_hall_finish Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
