import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul

-- Project theorem submitted by Aeterrno-Amora (c469840e89ce740127b60b95baaa5e2647665487).
-- Port of OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).

/- The common divisor of the smaller power and c divides c. The radical
   of the reduced triple divides a*b*c*x*y, even with repeated factors. -/
private theorem bee_pillai_reduce (a b c x y m n : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : 1 < x) (hy : 1 < y) (hm : 1 < m) (hn : 1 < n)
    (he : b*y^m + c = a*x^n) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ ({u,v,u+v} : Set ℕ).Pairwise Nat.Coprime ∧
      a*x^n ≤ c*(u+v) ∧ (u*v*(u+v)).primeFactors.prod id ≤ (a*b*c)*(x*y) := by
  let g := Nat.gcd (b*y^m) c
  obtain ⟨u,v,huv,(hu : b*y^m = u*g),(hv : c = v*g)⟩ := Nat.exists_coprime (b*y^m) c
  have hw : a*x^n = (u+v)*g := by rw [add_mul, ← hu, ← hv, he]
  have h₁ : 0 < u*g := by rw [← hu]; positivity
  have h₂ : 0 < v*g := hv ▸ hc
  have hup := Nat.pos_of_mul_pos_right h₁
  have hvp := Nat.pos_of_mul_pos_right h₂
  have hg : g ≤ c := by rw [hv]; exact Nat.le_mul_of_pos_left _ hvp
  refine ⟨u, v, hup, hvp, ?_, ?_, ?_⟩
  · have h₃ := Nat.coprime_self_add_right.mpr huv
    have h₄ := Nat.coprime_add_self_right.mpr huv.symm
    intro s hs t ht hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
    rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
      first | exact huv | exact huv.symm | exact h₃ | exact h₃.symm
            | exact h₄ | exact h₄.symm | exact (hne rfl).elim
  · rw [hw, mul_comm (u+v)]
    exact Nat.mul_le_mul_right _ hg
  · have hd : u*v*(u+v) ∣ b*y^m*c*(a*x^n) :=
      mul_dvd_mul (mul_dvd_mul ⟨g, hu⟩ ⟨g, hv⟩) ⟨g, hw⟩
    have hpos : 0 < (a*b*c)*(x*y) := by positivity
    apply Nat.le_of_dvd hpos
    apply (Nat.prod_primeFactors_dvd_iff hpos.ne').mpr
    refine (Nat.primeFactors_mono hd (by positivity)).trans ?_
    have hx0 : x ≠ 0 := by omega
    have hy0 : y ≠ 0 := by omega
    have hmn : m ≠ 0 := by omega
    have hnn : n ≠ 0 := by omega
    simp only [Nat.primeFactors_mul (show b*y^m*c ≠ 0 by positivity) (show a*x^n ≠ 0 by positivity),
      Nat.primeFactors_mul (show b*y^m ≠ 0 by positivity) hc.ne',
      Nat.primeFactors_mul hb.ne' (pow_ne_zero m hy0),
      Nat.primeFactors_mul ha.ne' (pow_ne_zero n hx0),
      Nat.primeFactors_pow x hnn, Nat.primeFactors_pow y hmn,
      Nat.primeFactors_mul (show a*b*c ≠ 0 by positivity) (show x*y ≠ 0 by positivity),
      Nat.primeFactors_mul (show a*b ≠ 0 by positivity) hc.ne',
      Nat.primeFactors_mul ha.ne' hb.ne', Nat.primeFactors_mul hx0 hy0]
    intro p hp
    simp only [Finset.mem_union] at hp ⊢
    tauto

/- One exponent is at least three and the other at least two. -/
private theorem bee_pillai_power (x y m n M : ℕ)
    (hx : 1 < x) (hy : 1 < y) (hm : 1 < m) (hn : 1 < n)
    (hp : (m,n) ≠ (2,2)) (hxM : x^n ≤ M) (hyM : y^m ≤ M) :
    (x*y)^6 ≤ M^5 := by
  have hx2 := (pow_le_pow_right₀ hx.le (show 2 ≤ n by omega)).trans hxM
  have hy2 := (pow_le_pow_right₀ hy.le (show 2 ≤ m by omega)).trans hyM
  by_cases h : 3 ≤ n
  · have hx3 := (pow_le_pow_right₀ hx.le h).trans hxM
    calc
      _ = (x^3)^2 * (y^2)^3 := by ring
      _ ≤ M^2 * M^3 := Nat.mul_le_mul (Nat.pow_le_pow_left hx3 _) (Nat.pow_le_pow_left hy2 _)
      _ = M^5 := by ring
  · have hm3 : 3 ≤ m := by
      by_contra h'
      exact hp (Prod.ext (show m = 2 by omega) (show n = 2 by omega))
    have hy3 := (pow_le_pow_right₀ hy.le hm3).trans hyM
    calc
      _ = (x^2)^3 * (y^3)^2 := by ring
      _ ≤ M^3 * M^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hx2 _) (Nat.pow_le_pow_left hy3 _)
      _ = M^5 := by ring

/- Raising the abc bound at epsilon = 1/6 to the 36th power gives M^36 on
   the left, while the variable factors on the right contribute at most M^35. -/
private theorem bee_pillai_bound {M C R D X : ℝ} (hM : 0 < M) (hR : 0 ≤ R)
    (h : M ≤ C * R ^ (1 + 1/6 : ℝ)) (hr : R ≤ D*X) (hx : X^6 ≤ M^5) :
    M ≤ C^36 * D^42 := by
  have hpow : (R^(1 + 1/6 : ℝ))^(36 : ℕ) = R^(42 : ℕ) := by
    rw [← Real.rpow_mul_natCast hR, show (1 + 1/6 : ℝ) * ((36 : ℕ) : ℝ) = ((42 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hx' : X^42 ≤ M^35 := by
    calc
      _ = (X^6)^7 := by ring
      _ ≤ (M^5)^7 := pow_le_pow_left₀ (by positivity) hx _
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (show 0 < M^35 by positivity)
  calc
    _ = M^36 := by ring
    _ ≤ (C*R^(1 + 1/6 : ℝ))^36 := pow_le_pow_left₀ hM.le h _
    _ = C^36 * R^42 := by rw [mul_pow, hpow]
    _ ≤ C^36 * (D*X)^42 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hr _) (by positivity)
    _ = C^36 * D^42 * X^42 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hx' (by positivity)

private theorem bee_pillai_from_abc
    (abc : (by
  classical
  exact
    let radical := fun n : ℕ => n.primeFactors.prod id
    ∀ (ε : ℝ) (hε : 0 < ε), ∃ K,
        ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        c < K * (radical <| a * b * c : ℝ)^(1 + ε))) : (by
  classical
  exact
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Set.Finite { (x,y,m,n) : ℕ × ℕ × ℕ × ℕ | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m,n) ≠ (2,2) ∧ a*x^n - b*y^m = c }) := by
  intro a b c ha hb hc
  obtain ⟨K, hK⟩ := abc (1/6) (by norm_num)
  let C : ℝ := (c : ℝ)*|K|
  let D : ℝ := ((a*b*c : ℕ) : ℝ)
  let N : ℕ := ⌈C^36 * D^42⌉₊
  have hfin : Set.Finite {w : ℕ × ℕ × ℕ × ℕ | w ≤ (N,N,N,N)} :=
    (Set.finite_Icc (0,0,0,0) (N,N,N,N)).subset
      fun _ hw => ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, hw⟩
  apply hfin.subset
  rintro ⟨x,y,m,n⟩ ⟨hx,hy,hm,hn,hp,he⟩
  have he' : b*y^m + c = a*x^n := by omega
  let M := a*x^n
  have hM : 0 < M := by unfold M; positivity
  have hxM : x^n ≤ M := Nat.le_mul_of_pos_left _ ha
  have hyM : y^m ≤ M := (Nat.le_mul_of_pos_left _ hb).trans (by unfold M; omega)
  obtain ⟨u,v,hu,hv,hpair,hM',hr⟩ := bee_pillai_reduce a b c x y m n ha hb hc hx hy hm hn he'
  let R : ℕ := (u*v*(u+v)).primeFactors.prod id
  have hABC : ((u+v : ℕ) : ℝ) < K * (R : ℝ)^(1+(1/6 : ℝ)) :=
    hK u v (u+v) hu hv (by omega) hpair rfl
  have hbound : (M : ℝ) ≤ C * (R : ℝ)^(1+(1/6 : ℝ)) := by
    calc
      _ ≤ (c : ℝ) * ((u+v : ℕ) : ℝ) := by exact_mod_cast hM'
      _ ≤ (c : ℝ) * (|K| * (R : ℝ)^(1+(1/6 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hABC.le.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity))
      _ = _ := by rw [← mul_assoc]
  have hrad : (R : ℝ) ≤ D * ((x*y : ℕ) : ℝ) := by unfold D; exact_mod_cast hr
  have hpw : ((x*y : ℕ) : ℝ)^6 ≤ (M : ℝ)^5 := by
    exact_mod_cast bee_pillai_power x y m n M hx hy hm hn hp hxM hyM
  have hupp := bee_pillai_bound (by exact_mod_cast hM : 0 < (M : ℝ))
    (by positivity : 0 ≤ (R : ℝ)) hbound hrad hpw
  have hMN : M ≤ N := by
    exact_mod_cast hupp.trans (Nat.le_ceil (C^36 * D^42))
  have hxn : x ≤ x^n := by simpa using pow_le_pow_right₀ hx.le hn.le
  have hym : y ≤ y^m := by simpa using pow_le_pow_right₀ hy.le hm.le
  exact ⟨hxn.trans (hxM.trans hMN), hym.trans (hyM.trans hMN),
    (Nat.lt_pow_self hy).le.trans (hyM.trans hMN),
    (Nat.lt_pow_self hx).le.trans (hxM.trans hMN)⟩

theorem Conjectures.MathEncyclopedia.PillaiCoefficientPowers : (by
  classical
  exact
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → Set.Finite { (x,y,m,n) : ℕ × ℕ × ℕ × ℕ | 1 < x ∧ 1 < y ∧ 1 < m ∧ 1 < n ∧ (m,n) ≠ (2,2) ∧ a*x^n - b*y^m = c }) := by
  exact bee_pillai_from_abc Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul
