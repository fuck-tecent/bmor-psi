import Conjectures.Goldbach.QuarticSquareSlice

-- PairBound
section
namespace Energy44

def GoodCoeff (c : Fin 3 → ℚ) (r : ℕ) : Prop :=
  (∀ i j : Fin 3, i ≠ j → c i ≠ 0 ∨ c j ≠ 0) ∧
  (r = 17 → ∀ i j, i ≠ j → c i ≠ c j)

noncomputable section

namespace Fibre

open Finset Polynomial

theorem count {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) {B : ℕ}
    (hB : ∀ b ∈ t, (s.filter fun a => f a = b).card ≤ B) :
    s.card ≤ t.card * B := by
  have hs : Set.MapsTo f (↑s) (↑t) := fun _ ha => hf _ ha
  rw [card_eq_sum_card_fiberwise hs]
  simpa only [sum_const, smul_eq_mul] using sum_le_sum hB

theorem countR {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) {B : ℝ}
    (hB : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ B) :
    (s.card : ℝ) ≤ (t.card : ℝ) * B := by
  have hs : Set.MapsTo f (↑s) (↑t) := fun _ ha => hf _ ha
  rw [card_eq_sum_card_fiberwise hs, Nat.cast_sum]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hB

theorem rootBound {α : Type*} (s : Finset α) (f : α → ℤ) (Q : ℤ[X])
    (hQ : Q ≠ 0) (he : ∀ u ∈ s, Q.eval (f u) = 0)
    (hi : Set.InjOn f (↑s)) : s.card ≤ Q.natDegree := by
  refine le_trans (card_le_card_of_injOn (t := Q.roots.toFinset) f ?_ hi)
    ((Multiset.toFinset_card_le _).trans (card_roots' _))
  intro u hu
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ).mpr (he u hu))

def divs (n : ℤ) : Finset ℤ :=
  (n.natAbs.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (n.natAbs.divisors.image fun d : ℕ => -(d : ℤ))

theorem memDivs {n d : ℤ} (hn : n ≠ 0) (hd : d ∣ n) : d ∈ divs n := by
  have hv : d.natAbs ∈ n.natAbs.divisors :=
    Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd, Int.natAbs_ne_zero.mpr hn⟩
  rcases Int.natAbs_eq d with h | h
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨_, hv, h.symm⟩))
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨_, hv, h.symm⟩))

theorem neDivs {n d : ℤ} (hd : d ∈ divs n) : d ≠ 0 := by
  have hh : ∀ t ∈ n.natAbs.divisors, t ≠ (0 : ℕ) :=
    fun _ ht => (Nat.pos_of_mem_divisors ht).ne'
  rcases mem_union.mp hd with h | h
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact_mod_cast hh t ht
  · obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    simpa using hh t ht

theorem divsBound (A d : ℕ) (hd : 0 < d) (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (K : ℕ) (n : ℤ),
      n.natAbs ≤ A * K^d → ((divs n).card : ℝ) ≤ B * (K:ℝ)^ε := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨C, hC, ht⟩ :=
    Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (ε/d) (by positivity)
  refine ⟨2*C*((A:ℝ)+1)^(ε/d), by positivity, ?_⟩
  intro K n hn
  have hD : (divs n).card ≤ 2 * n.natAbs.divisors.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  have hb : (n.natAbs : ℝ) ≤ ((A:ℝ)+1)*(K:ℝ)^d := by
    exact le_trans (by exact_mod_cast hn : (n.natAbs : ℝ) ≤ (A:ℝ)*(K:ℝ)^d)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  calc
    ((divs n).card : ℝ) ≤ 2*(n.natAbs.divisors.card : ℝ) := by exact_mod_cast hD
    _ ≤ 2*(C*(((A:ℝ)+1)*(K:ℝ)^d)^(ε/d)) := by
      exact mul_le_mul_of_nonneg_left
        ((ht _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
          hb (by positivity)) hC.le)) (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (Nat.cast_nonneg K), mul_div_cancel₀ _ hd'.ne']
      ring

def gap (d : ℤ) (r : ℕ) : ℤ[X] := X^r - (X - C d)^r

theorem gapDegree {d : ℤ} (hd : d ≠ 0) {r : ℕ} (hr : 0 < r) :
    (gap d r).natDegree = r - 1 := by
  obtain _ | r := r
  · exact absurd hr (Nat.lt_irrefl _)
  rw [Nat.add_sub_cancel]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [gap, coeff_sub, coeff_X_pow, sub_eq_add_neg (X : ℤ[X]),
      ← C_neg, coeff_X_add_C_pow]
    rcases Nat.eq_or_lt_of_le hN with e | h
    · subst N
      simp
    · simp [h.ne', Nat.choose_eq_zero_of_lt h]
  · rw [gap, coeff_sub, coeff_X_pow, sub_eq_add_neg (X : ℤ[X]),
      ← C_neg, coeff_X_add_C_pow]
    simp [Nat.choose_succ_self_right, hd]
    omega

end Fibre
open Finset Polynomial Fibre

private def signedY (b : Bool) (t : ℕ) : ℤ := if b then -(t:ℤ) else t

private theorem pairEq {b : Bool} {x y : ℕ} {n : ℤ}
    (e : (x:ℤ)^17 + (if b then (y:ℤ)^17 else -(y:ℤ)^17) = n) :
    (x:ℤ)^17 - (signedY b y)^17 = n := by
  cases b <;> simpa [signedY, (by decide : Odd 17).neg_pow, sub_eq_add_neg] using e

private theorem pairFinite (P : Finset ℕ) (n : ℤ) (b : Bool) (hn : n ≠ 0) :
    ((P.product P).filter (fun xy => (xy.1:ℤ)^17 +
        (if b then (xy.2:ℤ)^17 else -(xy.2:ℤ)^17) = n)).card ≤
      (divs n).card * 16 := by
  refine Fibre.count (fun xy : ℕ × ℕ => (xy.1:ℤ) - signedY b xy.2) ?_ ?_
  · intro a ha
    apply memDivs hn
    have ea := pairEq (mem_filter.mp ha).2
    exact ea ▸ sub_dvd_pow_sub_pow (a.1:ℤ) (signedY b a.2) 17
  intro d hd
  let Q : ℤ[X] := gap d 17 - C n
  have hq : Q.natDegree = 16 := by
    dsimp only [Q]
    rw [natDegree_sub_C, gapDegree (neDivs hd) (by decide)]
  have hq0 : Q ≠ 0 := ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega)
  refine (rootBound _ (fun xy : ℕ × ℕ => (xy.1:ℤ)) Q hq0 ?_ ?_).trans hq.le
  · intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    have eq : (a.1:ℤ) - d = signedY b a.2 := by omega
    have hv := pairEq (mem_filter.mp ha).2
    simp only [Q, gap, eval_sub, eval_pow, eval_X, eval_C, eq, hv, sub_self]
  · intro u hu v hv he
    have hu' := (mem_filter.mp hu).2
    have hv' := (mem_filter.mp hv).2
    change (u.1 : ℤ) = v.1 at he
    apply Prod.ext (Int.natCast_inj.mp he)
    have hs : signedY b u.2 = signedY b v.2 := by omega
    cases b <;> simpa [signedY] using hs

theorem pairBound (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (P : Finset ℕ), 2 ≤ K →
      (∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2*K) →
      ∀ (n : ℤ) (b : Bool), n ≠ 0 →
        (((P.product P).filter (fun xy => (xy.1:ℤ)^17 +
          (if b then (xy.2:ℤ)^17 else -(xy.2:ℤ)^17) = n)).card : ℝ) ≤ C * (K:ℝ)^ε := by
  obtain ⟨B,hB,h⟩ := divsBound (2 * 2^17) 17 (by decide) ε he
  refine ⟨B*16, by positivity, ?_⟩
  intro K P hK hP n b hn
  let S := (P.product P).filter (fun xy => (xy.1:ℤ)^17 +
        (if b then (xy.2:ℤ)^17 else -(xy.2:ℤ)^17) = n)
  change (S.card : ℝ) ≤ _
  by_cases hs : S.Nonempty
  · obtain ⟨u,hu⟩ := hs
    obtain ⟨hm,heq⟩ := mem_filter.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have hz : n.natAbs ≤ 2 * 2^17 * K^17 := by
      rw [← pairEq heq]
      refine (Int.natAbs_sub_le _ _).trans ?_
      have hy : (signedY b u.2).natAbs = u.2 := by cases b <;> simp [signedY]
      rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, hy,
        mul_assoc, ← mul_pow, two_mul]
      exact Nat.add_le_add (Nat.pow_le_pow_left (hP _ ha).2.2 _)
        (Nat.pow_le_pow_left (hP _ hb).2.2 _)
    calc
      (S.card:ℝ) ≤ ((divs n).card:ℝ) * 16 := by exact_mod_cast pairFinite P n b hn
      _ ≤ (B * (K:ℝ)^ε)*16 := mul_le_mul_of_nonneg_right (h K n hz) (by norm_num)
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    positivity

end
end Energy44
end

-- RootEnergy
section
noncomputable section
namespace Energy44.Fibre
open Polynomial

private theorem cSubDeg {R : ℤ[X]} (s : ℤ) :
    (C s - R).natDegree = R.natDegree := by
  rw [sub_eq_add_neg, natDegree_C_add, natDegree_neg]

theorem principalRoot (r : ℕ) (hr : 0 < r) (a b M N d : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hab : r = 17 → a ≠ b) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ 17*r ∧
      ∀ x u : ℤ, b*u^r = N - a*(x^r - (x-d)^r) →
        u^17 = M - (x^17 - (x-d)^17) → Q.eval x = 0 := by
  by_cases h : r = 17
  · subst r
    let Q : ℤ[X] := C (N - b*M) - C (a-b)*gap d 17
    have deg : Q.natDegree = 16 := by
      dsimp only [Q]
      rw [cSubDeg, natDegree_C_mul (sub_ne_zero.mpr (hab rfl)), gapDegree hd (by decide)]
    refine ⟨Q, ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega), by omega, ?_⟩
    intro x u e f
    simp only [Q, gap, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    generalize x^17 - (x-d)^17 = w at e f ⊢
    linear_combination b*f - e
  let F := (C N - C a * gap d r)^17
  let G := C (b^17)*(C M - gap d 17)^r
  have df : F.natDegree = 17 * (r - 1) := by
    dsimp only [F]
    rw [natDegree_pow, cSubDeg, natDegree_C_mul ha, gapDegree hd hr]
  have dg : G.natDegree = r * 16 := by
    dsimp only [G]
    rw [natDegree_C_mul (pow_ne_zero _ hb), natDegree_pow, cSubDeg, gapDegree hd (by decide)]
  have h0 : F - G ≠ 0 := by
    intro e
    have e' := congrArg Polynomial.natDegree (sub_eq_zero.mp e)
    omega
  have hu : (F - G).natDegree ≤ 17*r :=
    (natDegree_sub_le _ _).trans (max_le (by omega) (by omega))
  refine ⟨F-G, h0, hu, ?_⟩
  intro x u e f
  simp only [F, G, gap, eval_sub, eval_pow, eval_mul, eval_C, eval_X, ← e, ← f]
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r 17, sub_self]

private theorem scaledDerivative (a A : ℤ) {r : ℕ} (hr : 0 < r) :
    X * derivative (C a * X^r + C A) = C (r:ℤ) * C a * (X^r : ℤ[X]) := by
  rw [derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X_pow]
  calc
    _ = C (r:ℤ) * C a * (X^(r-1) * X) := by ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hr]

private theorem forceExponent (r : ℕ) (hr : 0 < r) (b A B : ℤ) (hb : b ≠ 0)
    (hB : B ≠ 0)
    (h : (C b * X^r + C A)^17 =
      C (b^17) * (X^17 + C B)^r) : r = 17 ∧ A = b*B := by
  let f : ℤ[X] := C b * X^r + C A
  let g : ℤ[X] := X^17 + C B
  have hf : f ≠ 0 := by
    have hdf : f.natDegree = r := by
      dsimp only [f]
      rw [natDegree_add_C, natDegree_C_mul hb, natDegree_X_pow]
    exact ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)
  have df : X * derivative f = C (r:ℤ)*C b*X^r := scaledDerivative _ _ hr
  have dg : X * derivative g = C ((17:ℕ):ℤ)*X^17 := by
    simpa only [C_1, one_mul, mul_one] using scaledDerivative 1 B (show 0 < 17 by decide)
  change f^17 = C (b^17)*g^r at h
  have de := congrArg derivative h
  rw [derivative_pow, derivative_C_mul, derivative_pow] at de
  have rg : g^(r-1)*g = g^r := by rw [← pow_succ, Nat.sub_add_cancel hr]
  have hcancel : C ((17:ℕ):ℤ)*C (r:ℤ)*f^16 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (C_ne_zero.mpr (by decide))
      (C_ne_zero.mpr (by exact_mod_cast hr.ne'))) (pow_ne_zero _ hf)
  have he : C b * X^r * g = f * X^17 := by
    apply mul_left_cancel₀ hcancel
    calc
      _ = (C ((17:ℕ):ℤ)*f^16*(X * derivative f))*g := by rw [df]; ring
      _ = (C ((17:ℕ):ℤ)*f^(17-1)*derivative f)*X*g := by ring
      _ = (C (b^17)*(C (r:ℤ)*g^(r-1)*derivative g))*X*g := by rw [de]
      _ = C (r:ℤ)*(C (b^17)*(g^(r-1)*g))*(X*derivative g) := by ring
      _ = _ := by rw [rg, ← h, dg]; ring
  have e : C (b*B)*X^r = C A * X^17 := by
    rw [C_mul]
    dsimp only [f,g] at he
    linear_combination he
  have en := congrArg Polynomial.natDegree e
  rw [natDegree_C_mul (mul_ne_zero hb hB), natDegree_X_pow] at en
  have hA : A ≠ 0 := by
    intro eA
    rw [eA, C_0, zero_mul, natDegree_zero] at en
    omega
  rw [natDegree_C_mul hA, natDegree_X_pow] at en
  refine ⟨en, ?_⟩
  rw [en] at e
  exact C_injective (mul_right_cancel₀ (pow_ne_zero _ X_ne_zero) e.symm)

theorem exceptionalRoot (r : ℕ) (hr : 0 < r) (b A B : ℤ)
    (hb : b ≠ 0) (hB : B ≠ 0) (hAB : r = 17 → A ≠ b*B) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ 17*r ∧
      ∀ y : ℤ, (b*y^r + A)^17 - b^17*(y^17 + B)^r = 0 → Q.eval y = 0 := by
  let F := (C b * X^r + C A)^17
  let G := C (b^17)*(X^17 + C B)^r
  have h0 : F - G ≠ 0 := by
    intro e
    have h := forceExponent r hr b A B hb hB (sub_eq_zero.mp e)
    exact hAB h.1 h.2
  have df : F.natDegree = 17*r := by
    dsimp only [F]
    rw [natDegree_pow, natDegree_add_C, natDegree_C_mul hb, natDegree_X_pow]
  have dg : G.natDegree = 17*r := by
    dsimp only [G]
    rw [natDegree_C_mul (pow_ne_zero _ hb), natDegree_pow,
      natDegree_add_C, natDegree_X_pow, Nat.mul_comm]
  refine ⟨F - G, h0, (natDegree_sub_le _ _).trans (max_le df.le dg.le), ?_⟩
  intro y hy
  simpa only [F, G, eval_sub, eval_pow, eval_mul, eval_add, eval_C, eval_X] using hy

end Energy44.Fibre
end
end

-- DataEnergy
section
noncomputable section
namespace Energy44.Fibre
open Finset

structure Six where
  u : ℕ
  v : ℕ
  w : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

theorem Six.ext {s t : Six} (a : s.u = t.u) (b : s.v = t.v)
    (c : s.w = t.w) (d : s.x = t.x) (e : s.y = t.y) (f : s.z = t.z) : s = t := by
  cases s
  cases t
  simp_all

structure Valid (P : Finset ℕ) (a b c : ℤ) (r : ℕ) (s : Six) : Prop where
  hu : s.u ∈ P
  hv : s.v ∈ P
  hw : s.w ∈ P
  hx : s.x ∈ P
  hy : s.y ∈ P
  hz : s.z ∈ P
  sum : (s.u:ℤ)^17 + (s.v:ℤ)^17 + (s.w:ℤ)^17 =
    (s.x:ℤ)^17 + (s.y:ℤ)^17 + (s.z:ℤ)^17
  wgt : a*(s.u:ℤ)^r + b*(s.v:ℤ)^r + c*(s.w:ℤ)^r =
    a*(s.x:ℤ)^r + b*(s.y:ℤ)^r + c*(s.z:ℤ)^r

def principal (w y z : ℕ) : ℤ := (y:ℤ)^17 + ((z:ℤ)^17 - (w:ℤ)^17)

def weighted (b c : ℤ) (r w y z : ℕ) : ℤ := b*(y:ℤ)^r + c*((z:ℤ)^r - (w:ℤ)^r)

def obstruction (b c : ℤ) (r w y z : ℕ) : ℤ :=
  (weighted b c r w y z)^17 - b^17*(principal w y z)^r

def diff (s : Six) : ℤ := (s.u:ℤ) - (s.x:ℤ)

theorem powInj {x y : ℕ} (h : (x:ℤ)^17 = (y:ℤ)^17) : x = y :=
  Int.natCast_inj.mp ((by decide : Odd 17).pow_inj.mp h)

variable {P : Finset ℕ} {a b c : ℤ} {r : ℕ} {s : Six}

theorem Valid.pMajor (h : Valid P a b c r s) :
    (s.v:ℤ)^17 = principal s.w s.y s.z - ((s.u:ℤ)^17 - (s.x:ℤ)^17) := by
  unfold principal
  have := h.sum
  omega

theorem Valid.pMinor (h : Valid P a b c r s) :
    b*(s.v:ℤ)^r = weighted b c r s.w s.y s.z - a*((s.u:ℤ)^r - (s.x:ℤ)^r) := by
  unfold weighted
  rw [mul_sub, mul_sub]
  have := h.wgt
  omega

theorem Valid.divides (h : Valid P a b c r s) :
    diff s ∣ obstruction b c r s.w s.y s.z := by
  let M := principal s.w s.y s.z
  let N := weighted b c r s.w s.y s.z
  have h₁ : diff s ∣ M - (s.v:ℤ)^17 := by
    rw [h.pMajor]
    dsimp only [M, diff]
    rw [sub_sub_cancel]
    exact sub_dvd_pow_sub_pow _ _ _
  have h₂ : diff s ∣ N - b*(s.v:ℤ)^r := by
    rw [h.pMinor]
    dsimp only [N, diff]
    rw [sub_sub_cancel]
    exact dvd_mul_of_dvd_right (sub_dvd_pow_sub_pow _ _ _) _
  have h₃ := h₂.trans (sub_dvd_pow_sub_pow _ _ 17)
  have h₄ := dvd_mul_of_dvd_right (h₁.trans (sub_dvd_pow_sub_pow _ _ r)) (b^17)
  have ht := dvd_sub h₃ h₄
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r 17, mul_sub,
    sub_sub_sub_cancel_right] at ht
  exact ht

def height (b c : ℤ) (r : ℕ) : ℕ :=
  (b.natAbs*2^r + c.natAbs*(2^r + 2^r))^17 +
    b.natAbs^17 * (2^17 + (2^17+2^17))^r

theorem obstructionHeight {K w y z : ℕ} (b c : ℤ) (r : ℕ)
    (hw : w ≤ 2*K) (hy : y ≤ 2*K) (hz : z ≤ 2*K) :
    (obstruction b c r w y z).natAbs ≤ height b c r * K^(17*r) := by
  have hi (x : ℕ) (hx : x ≤ 2*K) (k : ℕ) : ((x:ℤ)^k).natAbs ≤ 2^k*K^k := by
    rw [Int.natAbs_pow, Int.natAbs_natCast, ← mul_pow]
    exact Nat.pow_le_pow_left hx _
  have hS (k : ℕ) : ((z:ℤ)^k - (w:ℤ)^k).natAbs ≤ (2^k+2^k)*K^k := by
    rw [add_mul]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hi _ hz _) (hi _ hw _))
  have hM : (principal w y z).natAbs ≤ (2^17 + (2^17+2^17))*K^17 := by
    rw [add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hi _ hy _) (hS _))
  have hN : (weighted b c r w y z).natAbs ≤
      (b.natAbs*2^r + c.natAbs*(2^r + 2^r))*K^r := by
    unfold weighted
    rw [add_mul, mul_assoc, mul_assoc]
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hi _ hy _)) (Nat.mul_le_mul_left _ (hS _))
  unfold obstruction height
  rw [add_mul, mul_assoc (b.natAbs^17)]
  refine (Int.natAbs_sub_le _ _).trans ?_
  rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
  apply Nat.add_le_add
  · simpa only [mul_pow, ← pow_mul, Nat.mul_comm r 17] using Nat.pow_le_pow_left hN 17
  · apply Nat.mul_le_mul_left
    simpa only [mul_pow, ← pow_mul] using Nat.pow_le_pow_left hM r

end Energy44.Fibre
end
end

-- CountEnergy
section
noncomputable section
namespace Energy44.Fibre
open Finset

def PairCap (P : Finset ℕ) (B : ℝ) : Prop :=
  ∀ (n : ℤ) (b : Bool), n ≠ 0 →
    (((P.product P).filter (fun xy => (xy.1:ℤ)^17 +
      (if b then (xy.2:ℤ)^17 else -(xy.2:ℤ)^17) = n)).card : ℝ) ≤ B

theorem splitCount (s : Finset Six) (p : Six → Prop) {X Y : ℝ}
    (h : ∀ t ⊆ s, (∀ u ∈ t, p u) → (t.card:ℝ) ≤ X)
    (g : ∀ t ⊆ s, (∀ u ∈ t, ¬p u) → (t.card:ℝ) ≤ Y) :
    (s.card:ℝ) ≤ X + Y := by
  classical
  let A := s.filter p
  let B := s.filter fun u => ¬p u
  have hu : A ∪ B = s := Finset.filter_union_filter_not_eq _ _
  have hw : s.card ≤ A.card + B.card := hu ▸ card_union_le A B
  refine le_trans (show (s.card:ℝ) ≤ (A.card:ℝ) + (B.card:ℝ) by exact_mod_cast hw) ?_
  exact add_le_add (h A (filter_subset ..) (fun _ hi => (mem_filter.mp hi).2))
    (g B (filter_subset ..) (fun _ hi => (mem_filter.mp hi).2))

theorem groupCount {β : Type} [DecidableEq β] (s : Finset Six) (t : Finset β)
    (f : Six → β) (hf : ∀ u ∈ s, f u ∈ t) (B : ℝ)
    (h : ∀ b ∈ t, ∀ a ⊆ s, (∀ u ∈ a, f u = b) → (a.card:ℝ) ≤ B) :
    (s.card:ℝ) ≤ (t.card:ℝ) * B := by
  refine countR f hf ?_
  intro b hb
  exact h b hb _ (filter_subset ..) (fun _ hu => (mem_filter.mp hu).2)

theorem pairCount {P : Finset ℕ} {B : ℝ} (h : PairCap P B) (s : Finset Six)
    (f : Six → ℕ × ℕ) (n : ℤ) (b : Bool) (hn : n ≠ 0)
    (hf : ∀ u ∈ s, (f u).1 ∈ P ∧ (f u).2 ∈ P ∧
       ((f u).1:ℤ)^17 + (if b then ((f u).2:ℤ)^17 else -((f u).2:ℤ)^17) = n)
    (hi : Set.InjOn f (↑s)) : (s.card:ℝ) ≤ B := by
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn f ?_ hi)) (h n b hn)
  intro u hu
  obtain ⟨h1, h2, h3⟩ := hf u hu
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩, h3⟩

variable {P : Finset ℕ} {a b c : ℤ} {r : ℕ} {B : ℝ}

theorem threeCard (P : Finset ℕ) : ((P ×ˢ (P ×ˢ P)).card : ℝ) = (P.card:ℝ)^3 := by
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  ring

theorem diagonal (s : Finset Six) (hp : ∀ p ∈ P, 0 < p)
    (h : ∀ u ∈ s, Valid P a b c r u) (cap : PairCap P B) (i : Bool)
    (hdiag : ∀ u ∈ s, if i then u.u = u.x else u.w = u.z) :
    (s.card:ℝ) ≤ (P.card:ℝ)^3 * B := by
  rw [← threeCard]
  refine groupCount _ _ (fun u => (u.u,u.v,u.w)) ?_ _ ?_
  · intro u hu
    have hv := h u hu
    exact mem_product.mpr ⟨hv.hu, mem_product.mpr ⟨hv.hv, hv.hw⟩⟩
  rintro ⟨u,v,w⟩ hm t ht hk
  simp only [mem_product] at hm
  have pu := hp u hm.1
  have pv := hp v hm.2.1
  have pw := hp w hm.2.2
  simp only [Prod.mk.injEq] at hk
  cases i
  · refine pairCount cap t (fun l => (l.x,l.y)) ((u:ℤ)^17 + (v:ℤ)^17) true
      (by positivity) ?_ ?_
    · intro l hl
      have hv := h _ (ht hl)
      refine ⟨hv.hx,hv.hy,?_⟩
      have he := hv.sum
      have hz : l.w = l.z := hdiag _ (ht hl)
      rw [(hk l hl).1, (hk l hl).2.1, hz] at he
      exact (add_right_cancel he).symm
    · intro l hl k hk' he
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
      have hl0 := hk l hl
      have hk0 := hk k hk'
      have hl1 : l.w = l.z := hdiag _ (ht hl)
      have hk1 : k.w = k.z := hdiag _ (ht hk')
      apply Six.ext <;> grind
  · refine pairCount cap t (fun l => (l.y,l.z)) ((v:ℤ)^17 + (w:ℤ)^17) true
      (by positivity) ?_ ?_
    · intro l hl
      have hv := h _ (ht hl)
      refine ⟨hv.hy,hv.hz,?_⟩
      have he := hv.sum
      have hx : l.u = l.x := hdiag _ (ht hl)
      rw [(hk l hl).2.1, (hk l hl).2.2, hx, add_assoc, add_assoc] at he
      exact (add_left_cancel he).symm
    · intro l hl k hk' he
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
      have hl0 := hk l hl
      have hk0 := hk k hk'
      have hl1 : l.u = l.x := hdiag _ (ht hl)
      have hk1 : k.u = k.x := hdiag _ (ht hk')
      apply Six.ext <;> grind

end Energy44.Fibre
end
end

-- PrimaryEnergy
section
noncomputable section
namespace Energy44.Fibre
open Finset

variable {P : Finset ℕ} {a b c : ℤ} {r : ℕ} {B : ℝ}

theorem principalFibre (hr : 0 < r) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : r = 17 → a ≠ b) (s : Finset Six) (w y z : ℕ)
    (h : ∀ u ∈ s, Valid P a b c r u)
    (hk : ∀ u ∈ s, u.w = w ∧ u.y = y ∧ u.z = z)
    (hne : obstruction b c r w y z ≠ 0) :
    s.card ≤ (divs (obstruction b c r w y z)).card * (17*r) := by
  refine count diff ?_ ?_
  · intro i hi
    obtain ⟨e,f,g⟩ := hk i hi
    exact memDivs hne (by simpa only [e, f, g] using (h i hi).divides)
  intro d hd
  obtain ⟨Q,h0,hdeg,hroot⟩ := principalRoot r hr a b (principal w y z)
    (weighted b c r w y z) d ha hb (neDivs hd) hab
  refine (rootBound _ (fun i : Six => (i.u:ℤ)) Q h0 ?_ ?_).trans hdeg
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨e,f,g⟩ := hk i hi
    have ed : (i.u:ℤ) - d = i.x := by rw [← he, diff, sub_sub_cancel]
    apply hroot _ (i.v:ℤ)
    · simpa only [e,f,g,ed] using (h i hi).pMinor
    · simpa only [e,f,g,ed] using (h i hi).pMajor
  · intro i hi j hj he
    obtain ⟨hi,di⟩ := mem_filter.mp hi
    obtain ⟨hj,dj⟩ := mem_filter.mp hj
    obtain ⟨ei,fi,gi⟩ := hk i hi
    obtain ⟨ej,fj,gj⟩ := hk j hj
    have eu : i.u = j.u := Int.natCast_inj.mp he
    have ex : i.x = j.x := by unfold diff at di dj; omega
    have ev : i.v = j.v := by
      apply powInj
      rw [(h i hi).pMajor, (h j hj).pMajor, ei, fi, gi, ej, fj, gj, eu, ex]
    apply Six.ext <;> grind

theorem principalCount {K : ℕ} (hr : 0 < r) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : r = 17 → a ≠ b) (s : Finset Six)
    (h : ∀ u ∈ s, Valid P a b c r u)
    (hp : ∀ p ∈ P, p ≤ 2*K) (hB : 0 ≤ B)
    (hdiv : ∀ n : ℤ, n.natAbs ≤ height b c r * K^(17*r) → ((divs n).card:ℝ) ≤ B)
    (hne : ∀ u ∈ s, obstruction b c r u.w u.y u.z ≠ 0) :
    (s.card:ℝ) ≤ (P.card:ℝ)^3 * (B * (17*(r:ℝ))) := by
  rw [← threeCard]
  refine groupCount _ _ (fun i => (i.w,i.y,i.z)) ?_ _ ?_
  · intro i hi
    have hv := h i hi
    exact mem_product.mpr ⟨hv.hw, mem_product.mpr ⟨hv.hy,hv.hz⟩⟩
  rintro ⟨w,y,z⟩ hm t ht hk
  simp only [Prod.mk.injEq] at hk
  simp only [mem_product] at hm
  rcases t.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hn : obstruction b c r w y z ≠ 0 := by
    obtain ⟨e,f,g⟩ := hk i hi
    simpa only [e,f,g] using hne i (ht hi)
  have hf := principalFibre hr ha hb hab t w y z (fun u hu => h u (ht hu)) hk hn
  have hc := hdiv _ (obstructionHeight b c r (hp _ hm.1) (hp _ hm.2.1) (hp _ hm.2.2))
  calc
    (t.card:ℝ) ≤ ((divs (obstruction b c r w y z)).card:ℝ) * (17*(r:ℝ)) :=
      by exact_mod_cast hf
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end Energy44.Fibre
end
end

-- ExceptionalEnergy
section
noncomputable section
namespace Energy44.Fibre
open Finset

variable {P : Finset ℕ} {a b c : ℤ} {r : ℕ} {B : ℝ}

theorem remainingPair (s : Finset Six) (w y z : ℕ)
    (h : ∀ u ∈ s, Valid P a b c r u)
    (hk : ∀ u ∈ s, u.w = w ∧ u.y = y ∧ u.z = z)
    (cap : PairCap P B) :
    (s.card:ℝ) ≤ (P.card:ℝ) * (B+1) := by
  let M := principal w y z
  have aux (i : Six) (hi : i ∈ s) : (i.v:ℤ)^17 + -(i.x:ℤ)^17 = M - (i.u:ℤ)^17 := by
    obtain ⟨e,f,g⟩ := hk i hi
    have hmajor := (h i hi).pMajor
    rw [e,f,g] at hmajor
    dsimp only [M]
    omega
  rw [mul_add, mul_one]
  refine splitCount _ (fun i => M - (i.u:ℤ)^17 ≠ 0) ?_ ?_
  · intro t ht hn
    refine groupCount _ _ Six.u (fun i hi => (h i (ht hi)).hu) _ ?_
    intro u _ t' ht' hu
    rcases t'.eq_empty_or_nonempty with hempty | ⟨i,hi⟩
    · rw [hempty, card_empty, Nat.cast_zero]
      exact le_trans (Nat.cast_nonneg _) (cap 1 true (by decide))
    have hne : M - (u:ℤ)^17 ≠ 0 := by rw [← hu i hi]; exact hn i (ht' hi)
    refine pairCount cap t' (fun j => (j.v,j.x)) (M - (u:ℤ)^17) false hne ?_ ?_
    · intro j hj
      have hj' := ht (ht' hj)
      have hv := h j hj'
      exact ⟨hv.hv,hv.hx,by rw [← hu j hj]; exact aux j hj'⟩
    · intro j hj k hk' he
      obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
      have aj := hk j (ht (ht' hj))
      have ak := hk k (ht (ht' hk'))
      have bj := hu j hj
      have bk := hu k hk'
      apply Six.ext <;> grind
  · intro t ht hn
    have huniq (i : Six) (hi : i ∈ t) :
        M = (i.u:ℤ)^17 ∧ i.v = i.x := by
      have e : M - (i.u:ℤ)^17 = 0 := not_ne_iff.mp (hn i hi)
      have eq := aux i (ht hi)
      exact ⟨sub_eq_zero.mp e, powInj (by omega)⟩
    refine Nat.cast_le.mpr (card_le_card_of_injOn Six.v (fun i hi => (h i (ht hi)).hv) ?_)
    intro i hi j hj he
    have ai := hk i (ht hi)
    have aj := hk j (ht hj)
    have bi := huniq i hi
    have bj := huniq j hj
    have eu := powInj (bi.1.symm.trans bj.1)
    apply Six.ext <;> grind

theorem exceptionalCount (hr : 0 < r) (hb : b ≠ 0)
    (hbc : r = 17 → c ≠ b) (s : Finset Six)
    (h : ∀ u ∈ s, Valid P a b c r u)
    (hneq : ∀ u ∈ s, u.w ≠ u.z)
    (heq : ∀ u ∈ s, obstruction b c r u.w u.y u.z = 0)
    (cap : PairCap P B) (hB : 0 ≤ B) :
    (s.card:ℝ) ≤ (P.card:ℝ)^3 * ((17*(r:ℝ)) * (B+1)) := by
  have eq : (P.card:ℝ)^3 * ((17*(r:ℝ)) * (B+1)) =
      ((P ×ˢ P).card:ℝ) * ((17*(r:ℝ)) * ((P.card:ℝ) * (B+1))) := by
    rw [card_product, Nat.cast_mul]
    ring
  rw [eq]
  refine groupCount _ _ (fun i => (i.w,i.z)) ?_ _ ?_
  · intro i hi
    exact mem_product.mpr ⟨(h i hi).hw, (h i hi).hz⟩
  rintro ⟨w,z⟩ _ t ht hk
  simp only [Prod.mk.injEq] at hk
  rcases t.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  let A := c*((z:ℤ)^r - (w:ℤ)^r)
  let D := (z:ℤ)^17 - (w:ℤ)^17
  have hd : D ≠ 0 := by
    intro e
    have hz := powInj (sub_eq_zero.mp e)
    have hw := hk i hi
    exact hneq i (ht hi) (by grind)
  have had : r = 17 → A ≠ b*D := by
    intro e
    dsimp only [A]
    rw [e]
    exact fun h' => hbc e (mul_right_cancel₀ hd h')
  obtain ⟨Q,h0,hdeg,hroot⟩ := exceptionalRoot r hr b A D hb hd had
  let Y := t.image Six.y
  have hY : Y.card ≤ 17*r := by
    refine (rootBound Y (fun x : ℕ => (x:ℤ)) Q h0 ?_ ?_).trans hdeg
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨ew,ez⟩ := hk j hj
      apply hroot
      have hh := heq j (ht hj)
      rw [ew,ez] at hh
      exact hh
    · exact fun _ _ _ _ e => Int.natCast_inj.mp e
  have hs : (t.card:ℝ) ≤ (Y.card:ℝ) * ((P.card:ℝ)*(B+1)) := by
    refine groupCount t Y Six.y (fun _ hx => mem_image_of_mem _ hx) _ ?_
    intro y _ t' ht' hy
    refine remainingPair t' w y z (fun j hj => h j (ht (ht' hj))) ?_ cap
    intro j hj
    exact ⟨(hk j (ht' hj)).1, hy j hj, (hk j (ht' hj)).2⟩
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hY) (by positivity))

end Energy44.Fibre
end
end

-- SameBound
section
noncomputable section
namespace Energy44.Fibre
open Finset

theorem sixBound (r : ℕ) (hr : 0 < r) (a b c : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : r = 17 → a ≠ b) (hcb : r = 17 → c ≠ b)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (P : Finset ℕ), 2 ≤ K →
      (∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2*K) →
      ∀ s : Finset Six, (∀ u ∈ s, Valid P a b c r u) →
        (s.card:ℝ) ≤ C * (K:ℝ)^ε * (P.card:ℝ)^3 := by
  obtain ⟨B,hB,hpair⟩ := pairBound ε he
  obtain ⟨D,hD,hdiv⟩ := divsBound (height b c r) (17*r) (by positivity) ε he
  let A := 17*(r:ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨B + D*A + A*(B+1), by positivity, ?_⟩
  intro K P hK hP s hs
  let W := (K:ℝ)^ε
  let L := (P.card:ℝ)^3
  have hW : 1 ≤ W := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ K by omega)) he.le
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hcap : PairCap P (B * W) := hpair K P hK hP
  have hp : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hpart : (s.card:ℝ) ≤ L*(B*W) + (L*(D*W*A) + L*(A*(B*W+1))) := by
    refine splitCount s (fun i => i.w = i.z) ?_ ?_
    · intro t ht hk
      exact diagonal t hp (fun i hi => hs i (ht hi)) hcap false hk
    intro t ht hk
    refine splitCount t (fun i => obstruction b c r i.w i.y i.z ≠ 0) ?_ ?_
    · intro t' ht' hn
      exact principalCount (K := K) hr ha hb hab t' (fun i hi => hs i (ht (ht' hi)))
        (fun p h => (hP _ h).2.2) (by positivity) (hdiv K) hn
    · intro t' ht' hn
      exact exceptionalCount hr hb hcb t' (fun i hi => hs i (ht (ht' hi)))
        (fun i hi => hk i (ht' hi)) (fun i hi => not_ne_iff.mp (hn i hi)) hcap (by positivity)
  refine hpart.trans ?_
  calc
    _ ≤ L*(B*W) + (L*(D*W*A) + L*(A*(B*W+W))) :=
      by exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hW) hA.le) hL))
    _ = (B + D*A + A*(B+1)) * W * L := by ring

theorem reorder (c : Fin 3 → ℚ) (r : ℕ) (hc : GoodCoeff c r) :
    ∃ e : Equiv.Perm (Fin 3), c (e 0) ≠ 0 ∧ c (e 1) ≠ 0 := by
  by_cases h : c 0 = 0
  · have h1 := (hc.1 0 1 (by decide)).resolve_left (not_not.mpr h)
    have h2 := (hc.1 0 2 (by decide)).resolve_left (not_not.mpr h)
    exact ⟨Equiv.swap 0 2, by simpa using h2, by simpa [Equiv.swap_apply_def] using h1⟩
  by_cases g : c 1 = 0
  · have h2 := (hc.1 1 2 (by decide)).resolve_left (not_not.mpr g)
    exact ⟨Equiv.swap 1 2, by simpa [Equiv.swap_apply_def] using h, by simpa using h2⟩
  exact ⟨Equiv.refl _, h, g⟩

theorem normalize (c : Fin 3 → ℚ) :
    ∃ (D : ℕ) (z : Fin 3 → ℤ), D ≠ 0 ∧ ∀ i, (z i:ℚ) = (D:ℚ) * c i := by
  let D := ∏ i, (c i).den
  have hn : D ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => Rat.den_nz _)
  have h (i : Fin 3) : ∃ z : ℤ, (z:ℚ) = (D:ℚ)*c i := by
    have hd : (c i).den ∣ D := dvd_prod_of_mem (fun j => (c j).den) (mem_univ i)
    obtain ⟨d,hd⟩ := hd
    refine ⟨(c i).num * (d:ℤ), ?_⟩
    rw [hd, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← Rat.den_mul_eq_num]
    ring
  choose z hz using h
  exact ⟨D,z,hn,hz⟩

abbrev Triple (P : Finset ℕ) := Fin 3 → ↥P

def record {P : Finset ℕ} (e : Equiv.Perm (Fin 3)) (s : Triple P × Triple P) : Six :=
  ⟨s.1 (e 0), s.1 (e 1), s.1 (e 2), s.2 (e 0), s.2 (e 1), s.2 (e 2)⟩

theorem recordInj {P : Finset ℕ} (e : Equiv.Perm (Fin 3)) :
    Function.Injective (record (P := P) e) := by
  intro u v he
  apply Prod.ext
  · funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    apply Subtype.ext
    fin_cases j
    · exact congrArg Six.u he
    · exact congrArg Six.v he
    · exact congrArg Six.w he
  · funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    apply Subtype.ext
    fin_cases j
    · exact congrArg Six.x he
    · exact congrArg Six.y he
    · exact congrArg Six.z he

theorem recordValid {P : Finset ℕ} (e : Equiv.Perm (Fin 3)) {D : ℕ}
    {z : Fin 3 → ℤ} {c : Fin 3 → ℚ} {r : ℕ}
    (hz : ∀ i, (z i:ℚ) = (D:ℚ)*c i)
    (uv : Triple P × Triple P)
    (he : (∑ i : Fin 3, (uv.1 i : ℕ)^17) = ∑ i : Fin 3, (uv.2 i : ℕ)^17)
    (hw : (∑ i : Fin 3, c i * (↑(uv.1 i : ℕ):ℚ)^r) =
      ∑ i : Fin 3, c i * (↑(uv.2 i : ℕ):ℚ)^r) :
    Valid P (z (e 0)) (z (e 1)) (z (e 2)) r (record e uv) := by
  refine ⟨(uv.1 _).property, (uv.1 _).property, (uv.1 _).property,
    (uv.2 _).property, (uv.2 _).property, (uv.2 _).property, ?_, ?_⟩
  · have h := (Equiv.sum_comp e (fun i => (uv.1 i:ℕ)^17)).trans
      (he.trans (Equiv.sum_comp e (fun i => (uv.2 i:ℕ)^17)).symm)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    dsimp only [record]
    exact_mod_cast h
  · have h' : (∑ i : Fin 3, (z i:ℚ) * (↑(uv.1 i:ℕ):ℚ)^r) =
        ∑ i : Fin 3, (z i:ℚ) * (↑(uv.2 i:ℕ):ℚ)^r := by
      simp only [hz, mul_assoc, ← Finset.mul_sum, hw]
    have h := (Equiv.sum_comp e (fun i => (z i:ℚ) * (↑(uv.1 i:ℕ):ℚ)^r)).trans
      (h'.trans (Equiv.sum_comp e (fun i => (z i:ℚ) * (↑(uv.2 i:ℕ):ℚ)^r)).symm)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
    dsimp only [record]
    exact_mod_cast h

end Energy44.Fibre

namespace Energy44
open Fibre
theorem sameBound (r : ℕ) (hr : 0 < r) (c : Fin 3 → ℚ) (hc : GoodCoeff c r)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) (P : Finset ℕ), 2 ≤ K →
      (∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2*K) →
      let T := Finset.univ (α := Fin 3 → ↥P)
      (((T.product T).filter (fun uv =>
        (∑ i : Fin 3, (uv.1 i : ℕ)^17) = ∑ i : Fin 3, (uv.2 i : ℕ)^17 ∧
        (∑ i : Fin 3, c i * (↑(uv.1 i : ℕ):ℚ)^r) =
          ∑ i : Fin 3, c i * (↑(uv.2 i : ℕ):ℚ)^r)).card : ℝ)
        ≤ C * (K:ℝ)^ε * (P.card:ℝ)^3 := by
  obtain ⟨e,h0,h1⟩ := reorder c r hc
  obtain ⟨D,z,hD,hz⟩ := Fibre.normalize c
  have hd : (D:ℚ) ≠ 0 := by exact_mod_cast hD
  have ha : z (e 0) ≠ 0 := by
    intro h
    have eq := hz (e 0)
    rw [h,Int.cast_zero] at eq
    exact mul_ne_zero hd h0 eq.symm
  have hb : z (e 1) ≠ 0 := by
    intro h
    have eq := hz (e 1)
    rw [h,Int.cast_zero] at eq
    exact mul_ne_zero hd h1 eq.symm
  have hi (i j : Fin 3) (hij : i ≠ j) (ht : r = 17) : z (e i) ≠ z (e j) := by
    intro h
    have h' := hz (e i)
    rw [h,hz] at h'
    exact hc.2 ht _ _ (e.injective.ne hij) (mul_left_cancel₀ hd h'.symm)
  obtain ⟨B,hB,H⟩ := sixBound r hr _ _ _ ha hb (hi 0 1 (by decide)) (hi 2 1 (by decide)) ε he
  refine ⟨B,hB,?_⟩
  intro K P hK hP T
  let S := (T.product T).filter (fun uv =>
    (∑ i : Fin 3, (uv.1 i : ℕ)^17) = ∑ i : Fin 3, (uv.2 i : ℕ)^17 ∧
    (∑ i : Fin 3, c i * (↑(uv.1 i : ℕ):ℚ)^r) =
      ∑ i : Fin 3, c i * (↑(uv.2 i : ℕ):ℚ)^r)
  change (S.card:ℝ) ≤ _
  rw [← Finset.card_image_of_injective S (recordInj e)]
  refine H K P hK hP _ ?_
  intro s hs
  obtain ⟨uv,hu,rfl⟩ := Finset.mem_image.mp hs
  have hw := (Finset.mem_filter.mp hu).2
  exact recordValid e hz uv hw.1 hw.2

end Energy44
end
end

-- Row
section
noncomputable section
namespace Energy44
open Finset

abbrev Slot := Fin 6
abbrev Row := Slot → ℕ
abbrev Order6 := Equiv.Perm Slot
def sign (i : Slot) : ℚ := if i.val < 3 then 1 else -1
def term (x : Row) (i : Slot) : ℚ := sign i * (x i : ℚ)^17
def zterm (x : Row) (i : Slot) : ℤ :=
  if i.val < 3 then (x i:ℤ)^17 else -(x i:ℤ)^17

lemma sign_ne (i : Slot) : sign i ≠ 0 := by unfold sign;split <;> norm_num

lemma term_z (x : Row) (i : Slot) : term x i = (zterm x i : ℚ) := by
  unfold term zterm sign
  split <;> simp

lemma term_inj {x y : Row} {i : Slot} (h : term x i = term y i) : x i = y i := by
  have he : (x i:ℚ)^17 = (y i:ℚ)^17 := mul_left_cancel₀ (sign_ne i) h
  exact_mod_cast (show Odd 17 by decide).pow_injective he

structure Band (K : ℕ) (P : Finset ℕ) : Prop where
  hk : 2 ≤ K
  hp : ∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2*K

def rows (P : Finset ℕ) : Finset Row :=
  (Fintype.piFinset fun _ : Slot => P).filter
    (fun x => Function.Injective x ∧ ∑ i, term x i = 0)

variable {K : ℕ} {P : Finset ℕ} {x y : Row}

lemma row_iff : x ∈ rows P ↔ (∀ i, x i ∈ P) ∧ Function.Injective x ∧ ∑ i, term x i = 0 := by
  rw [rows,mem_filter,Fintype.mem_piFinset]

lemma zsum (h : x ∈ rows P) : ∑ i, zterm x i = 0 := by
  have hh := (row_iff.mp h).2.2
  simp only [term_z] at hh
  exact_mod_cast hh

lemma zorder (e : Order6) (h : x ∈ rows P) :
    zterm x (e 0) + zterm x (e 1) + zterm x (e 2) + zterm x (e 3) +
    zterm x (e 4) + zterm x (e 5) = 0 := by
  have hh := (Equiv.sum_comp e (zterm x)).trans (zsum h)
  simpa only [Fin.sum_univ_succ, Fintype.sum_empty,add_zero,add_assoc] using! hh

lemma ordered {A : Type} [AddCommMonoid A] {f : Slot → A}
    (e : Order6) (h : ∑ i, f i = 0) :
    f (e 0) + f (e 1) + f (e 2) + f (e 3) + f (e 4) + f (e 5) = 0 := by
  have hh := (Equiv.sum_comp e f).trans h
  simpa only [Fin.sum_univ_succ, Fintype.sum_empty,add_zero,add_assoc] using! hh

lemma six {A : Type} {f g : Slot → A} (e : Order6) (h0 : f (e 0) = g (e 0))
    (h1 : f (e 1) = g (e 1)) (h2 : f (e 2) = g (e 2)) (h3 : f (e 3) = g (e 3))
    (h4 : f (e 4) = g (e 4)) (h5 : f (e 5) = g (e 5)) : f=g := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j <;> assumption

lemma extend4 (i j k l : Slot) (a : i ≠ j) (b : i ≠ k) (c : i ≠ l)
    (d : j ≠ k) (e : j ≠ l) (f : k ≠ l) :
    ∃ u : Order6, u 0=i ∧ u 1=j ∧ u 2=k ∧ u 3=l := by
  let S := ({i,j,k,l} : Finset Slot)
  have h : Sᶜ.card = 2 := by rw [card_compl];simp [S,a,b,c,d,e,f,Slot]
  obtain ⟨m,n,hmn,hm⟩ := Finset.card_eq_two.mp h
  have hl : m ∉ S := mem_compl.mp (by rw [hm];simp)
  have hn : n ∉ S := mem_compl.mp (by rw [hm];simp)
  have hin : Function.Injective (![i,j,k,l,m,n] : Slot → Slot) := by
    simp only [S,mem_insert,mem_singleton,not_or] at hl hn
    intro x y
    fin_cases x <;> fin_cases y <;> simp <;> grind
  exact ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hin,rfl⟩),rfl,rfl,rfl,rfl⟩

def first3 (e : Order6) (x : Row) : Fin 3 → ℕ := ![x (e 0),x (e 1),x (e 2)]
def first4 (e : Order6) (x : Row) : Fin 4 → ℚ :=
  ![term x (e 0),term x (e 1),term x (e 2),term x (e 3)]

open scoped Classical
def restrict (P : Finset ℕ) (R : Row → Prop) : Finset Row := (rows P).filter R

def Sparse (R : Row → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ K P, Band K P →
    ((restrict P R).card : ℝ) ≤ C * (K:ℝ)^ε * (P.card:ℝ)^3

lemma mem_restrict {R : Row → Prop} : x ∈ restrict P R ↔ x ∈ rows P ∧ R x := mem_filter

lemma Sparse.mono {R Q : Row → Prop} (h : Sparse R) (h' : ∀ x, Q x → R x) : Sparse Q := by
  intro ε he
  obtain ⟨C,hC,b⟩ := h ε he
  refine ⟨C,hC,fun K P hB => le_trans (Nat.cast_le.mpr (card_le_card ?_)) (b K P hB)⟩
  intro x hx
  exact mem_restrict.mpr ⟨(mem_restrict.mp hx).1,h' x (mem_restrict.mp hx).2⟩

lemma Sparse.union {R Q : Row → Prop} (h : Sparse R) (g : Sparse Q) :
    Sparse (fun x => R x ∨ Q x) := by
  intro ε he
  obtain ⟨C,hC,b⟩ := h ε he
  obtain ⟨D,hD,d⟩ := g ε he
  refine ⟨C+D,add_pos hC hD,?_⟩
  intro K P hB
  rw [show restrict P (fun x => R x ∨ Q x) = restrict P R ∪ restrict P Q by
    ext x; simp only [mem_restrict,mem_union];tauto,add_mul,add_mul]
  exact le_trans (by exact_mod_cast card_union_le (restrict P R) (restrict P Q))
    (add_le_add (b K P hB) (d K P hB))

lemma sparse_any {I : Type} (s : Finset I) {R : I → Row → Prop}
    (h : ∀ a ∈ s, Sparse (R a)) : Sparse (fun x => ∃ a ∈ s, R a x) := by
  induction s using Finset.induction_on with
  | empty =>
    intro ε _
    refine ⟨1,one_pos,fun K P _ => ?_⟩
    have h0 : restrict P (fun x => ∃ a ∈ (∅:Finset I), R a x) = ∅ := by
      ext x; simp [mem_restrict]
    rw [h0,card_empty,Nat.cast_zero]
    positivity
  | @insert a s has ih =>
    refine ((h a (by simp)).union (ih (fun i hi => h i (mem_insert_of_mem hi)))).mono ?_
    intro x hx
    simpa only [exists_mem_insert] using hx

end Energy44

end
end

-- MixedBound
section
noncomputable section
namespace Energy44.Mix
open Finset
open Fibre (Triple)

def cross {α β : Type*} [DecidableEq β] (T : Finset α) (f g : α → β) : Finset (α × α) :=
  (T ×ˢ T).filter fun xy => f xy.1 = g xy.2

theorem crossCount {α β : Type*} [DecidableEq β] (T : Finset α) (f g : α → β)
    (Y : Finset β) (h : ∀ a ∈ T, f a ∈ Y) :
    (cross T f g).card =
      ∑ y ∈ Y, (T.filter fun u => f u = y).card * (T.filter fun u => g u = y).card := by
  have hm : Set.MapsTo (fun uv : α × α => f uv.1) (↑(cross T f g)) (↑Y) := by
    intro uv hu
    exact h _ (mem_product.mp (mem_filter.mp hu).1).1
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl ?_
  intro y _
  rw [← card_product]
  apply congrArg Finset.card
  ext u
  simp only [cross, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hu,hv⟩,e⟩,g⟩
    exact ⟨⟨hu,g⟩,⟨hv,e.symm.trans g⟩⟩
  · rintro ⟨⟨hu,g⟩,⟨hv,e⟩⟩
    exact ⟨⟨⟨hu,hv⟩, g.trans e.symm⟩,g⟩

theorem crossLe {α β : Type*} [DecidableEq β] (T : Finset α) (f g : α → β) :
    (cross T f g).card ≤ (cross T f f).card + (cross T g g).card := by
  let Y := T.image f ∪ T.image g
  have hf : ∀ a ∈ T, f a ∈ Y := fun _ ha => mem_union.mpr (Or.inl (mem_image_of_mem _ ha))
  have hg : ∀ a ∈ T, g a ∈ Y := fun _ ha => mem_union.mpr (Or.inr (mem_image_of_mem _ ha))
  rw [crossCount T f g Y hf, crossCount T f f Y hf, crossCount T g g Y hg,
    ← sum_add_distrib]
  refine sum_le_sum ?_
  intro y _
  have aux (a b : ℕ) : a*b ≤ a*a + b*b := by
    rcases le_total a b with h | h
    · exact (Nat.mul_le_mul_right b h).trans (Nat.le_add_left _ _)
    · exact (Nat.mul_le_mul_left a h).trans (Nat.le_add_right _ _)
  exact aux _ _

def left (i : Fin 3) : Slot := ⟨i.val, by omega⟩
def right (i : Fin 3) : Slot := ⟨i.val + 3, by omega⟩

theorem leftInj : Function.Injective left := by
  intro i j h
  exact Fin.ext (congrArg (fun t : Slot => t.val) h)

theorem rightInj : Function.Injective right := by
  intro i j h
  have hh := congrArg Fin.val h
  exact Fin.ext (Nat.add_right_cancel hh)

theorem leftSign (i : Fin 3) : sign (left i) = 1 := by simp [sign,left,i.isLt]
theorem rightSign (i : Fin 3) : sign (right i) = -1 := by simp [sign,right]

def sideL (c : Slot → ℚ) (i : Fin 3) : ℚ := c (left i)
def sideR (c : Slot → ℚ) (i : Fin 3) : ℚ := -c (right i)

theorem sides {r : ℕ} {c : Slot → ℚ}
    (hc : ∀ i j : Slot, i ≠ j → c i ≠ 0 ∨ c j ≠ 0)
    (hd : r = 17 → ∀ i j : Slot, i ≠ j → c i * sign j ≠ c j * sign i) :
    GoodCoeff (sideL c) r ∧ GoodCoeff (sideR c) r := by
  refine ⟨⟨fun i j h => hc _ _ (leftInj.ne h), ?_⟩,⟨?_,?_⟩⟩
  · intro hr i j h
    simpa only [sideL, leftSign,mul_one] using hd hr _ _ (leftInj.ne h)
  · intro i j h
    simpa [sideR] using hc _ _ (rightInj.ne h)
  · intro hr i j h
    simpa only [sideR,rightSign,mul_neg_one] using hd hr _ _ (rightInj.ne h)

def index : Slot → Fin 3 ⊕ Fin 3 :=
  ![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2]

theorem indexInj : Function.Injective index := by
  change ∀ i j, index i = index j → i = j
  decide

def pack {P : Finset ℕ} (uv : Triple P × Triple P) (i : Slot) : ℕ :=
  (Sum.elim uv.1 uv.2 (index i) : ↥P)

theorem packLeft {P : Finset ℕ} (uv : Triple P × Triple P) (i : Fin 3) :
    pack uv (left i) = (uv.1 i:ℕ) := by fin_cases i <;> rfl

theorem packRight {P : Finset ℕ} (uv : Triple P × Triple P) (i : Fin 3) :
    pack uv (right i) = (uv.2 i:ℕ) := by fin_cases i <;> rfl

theorem packInj {P : Finset ℕ} : Function.Injective (pack (P := P)) := by
  intro u v h
  apply Prod.ext
  · funext i
    apply Subtype.ext
    simpa only [packLeft] using congrFun h (left i)
  · funext i
    apply Subtype.ext
    simpa only [packRight] using congrFun h (right i)

theorem sixSum {A : Type} [AddCommMonoid A] (f : Slot → A) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp only [Slot, Fin.sum_univ_succ, Fintype.sum_empty, add_zero,add_assoc]
  rfl

theorem balance (x : Row) : (∑ i, term x i) = 0 ↔
    (∑ i : Fin 3, (x (left i))^17) = ∑ i : Fin 3, (x (right i))^17 := by
  simp only [term_z, ← Int.cast_sum, Int.cast_eq_zero]
  rw [sixSum, Fin.sum_univ_three, Fin.sum_univ_three]
  change (x 0:ℤ)^17 + (x 1:ℤ)^17 + (x 2:ℤ)^17 +
      -(x 3:ℤ)^17 + -(x 4:ℤ)^17 + -(x 5:ℤ)^17 = 0 ↔
    x 0^17 + x 1^17 + x 2^17 = x 3^17 + x 4^17 + x 5^17
  rw [← Int.natCast_inj (m := x 0^17 + x 1^17 + x 2^17)]
  simp only [Nat.cast_add, Nat.cast_pow]
  omega

theorem balanceWeighted (x : Row) (r : ℕ) (c : Slot → ℚ)
    (h : (∑ i, c i * (x i:ℚ)^r) = 0) :
    (∑ i : Fin 3, sideL c i * (x (left i):ℚ)^r) =
      ∑ i : Fin 3, sideR c i * (x (right i):ℚ)^r := by
  rw [sixSum] at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change c 0 * (x 0:ℚ)^r + c 1 * (x 1:ℚ)^r + c 2 * (x 2:ℚ)^r =
    -c 3 * (x 3:ℚ)^r + -c 4 * (x 4:ℚ)^r + -c 5 * (x 5:ℚ)^r
  linear_combination h


def score {P : Finset ℕ} (r : ℕ) (d : Fin 3 → ℚ) (u : Triple P) : ℕ × ℚ :=
  (∑ i : Fin 3, (u i:ℕ)^17, ∑ i : Fin 3, d i * (↑(u i:ℕ):ℚ)^r)

theorem crossRows (r : ℕ) (c : Slot → ℚ) (P : Finset ℕ) :
    (restrict P (fun x => ∑ i, c i * (x i : ℚ)^r = 0)).card ≤
      (cross (univ : Finset (Triple P)) (score r (sideL c)) (score r (sideR c))).card := by
  refine Finset.card_le_card_of_surjOn pack ?_
  intro x hx
  obtain ⟨hm,hw⟩ := mem_restrict.mp hx
  obtain ⟨hp,_,he⟩ := row_iff.mp hm
  let U : Triple P := fun i => ⟨x (left i), hp _⟩
  let V : Triple P := fun i => ⟨x (right i), hp _⟩
  refine ⟨(U,V),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_⟩, ?_⟩
  · exact Prod.ext ((balance x).mp he) (balanceWeighted x r c hw)
  · funext i
    fin_cases i <;> rfl

theorem sameCross (r : ℕ) (hr : 0 < r) (c : Fin 3 → ℚ) (hc : GoodCoeff c r)
    (ε : ℝ) (he : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ K P, Band K P →
      let T := (univ : Finset (Triple P))
      ((cross T (score r c) (score r c)).card:ℝ) ≤ B * (K:ℝ)^ε * (P.card:ℝ)^3 := by
  obtain ⟨B,hB,h⟩ := sameBound r hr c hc ε he
  refine ⟨B,hB,?_⟩
  intro K P hp T
  simpa only [cross,score,Prod.mk.injEq,T] using! h K P hp.hk hp.hp

end Energy44.Mix

namespace Energy44
open Mix Finset
open Fibre (Triple)

theorem sparseWeighted (r : ℕ) (hr : 0 < r) (c : Slot → ℚ)
    (hc : ∀ i j : Slot, i ≠ j → c i ≠ 0 ∨ c j ≠ 0)
    (hd : r = 17 → ∀ i j : Slot, i ≠ j → c i * sign j ≠ c j * sign i) :
    Sparse (fun x => ∑ i, c i * (x i : ℚ)^r = 0) := by
  intro ε he
  obtain ⟨hl,hr'⟩ := sides hc hd
  obtain ⟨B,hB,hleft⟩ := sameCross r hr (sideL c) hl ε he
  obtain ⟨D,hD,hright⟩ := sameCross r hr (sideR c) hr' ε he
  refine ⟨B+D,add_pos hB hD,?_⟩
  intro K P hp
  have h := (crossRows r c P).trans (crossLe _ _ _)
  rw [add_mul,add_mul]
  exact le_trans (by exact_mod_cast h) (add_le_add (hleft K P hp) (hright K P hp))

theorem reduce (h : Sparse (fun _ => True)) : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℕ) (P : Finset ℕ), 2 ≤ K →
        (∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2*K) →
        let T := (Finset.univ : Finset (Fin 3 → ↥P))
        (((T.product T).filter (fun uv =>
          Function.Injective (Sum.elim uv.1 uv.2) ∧
            (∑ i : Fin 3, (uv.1 i : ℕ)^17) = ∑ i : Fin 3, (uv.2 i : ℕ)^17)).card : ℝ)
             ≤ C*(K:ℝ)^ε*(P.card:ℝ)^3) := by
  classical
  intro ε he
  obtain ⟨C,hC,hbound⟩ := h ε he
  refine ⟨C,hC,?_⟩
  intro K P hK hP T
  refine le_trans (Nat.cast_le.mpr ?_) (hbound K P ⟨hK,hP⟩)
  refine Finset.card_le_card_of_injOn pack ?_ packInj.injOn
  intro uv hu
  obtain ⟨hi,hs⟩ := (mem_filter.mp hu).2
  refine mem_restrict.mpr ⟨row_iff.mpr ⟨?_,?_,?_⟩,trivial⟩
  · intro i
    exact (Sum.elim uv.1 uv.2 (index i)).property
  · intro i j hij
    exact indexInj (hi (Subtype.ext hij))
  · rw [balance]
    simpa only [packLeft,packRight] using hs

end Energy44
end
end
