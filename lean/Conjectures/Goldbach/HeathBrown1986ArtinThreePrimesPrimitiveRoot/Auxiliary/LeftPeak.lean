import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part053

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LeftPeak.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure
(Apache 2.0, ff8607e35d06ec684a7780f05b7d294d93a72f90).
-/

noncomputable section
open Finset MeasureTheory Filter
open scoped UpperHalfPlane
open Goldbach.Dyadic2k.HighModulus
open BilateralLocal BilateralLocal.Petersson BilateralLocal.Petersson.Window
open R15 R15Gram R13Mass

namespace HBFixedSieve.Left


/- The full height restriction forces |x| ≤ K/q on every double coset.
This saves a factor when the exceptional spectrum is tested down to height
1/(P J) with J the smooth frequency scale and P the level. -/

variable {q e l τ : ℕ} [NeZero q] {a b K C D H U V : ℝ} {s t : ℍ → ℂ}

def window (q e : ℕ) [NeZero q] (K C D H : ℝ) (i : Idx)
    (u : (ZMod q)ˣ) (x v : ℝ) : Prop :=
  ∃ p ∈ spots e e q K C D i, u ∈ lifts q q q e e (p,p) ∧
    |x - 0| ≤ K/q ∧ v ≤ H / grow i

def windowCost (K C D H : ℝ) (q e l τ : ℕ) :=
  ((grids l).card:ℝ) * (countCost K C D τ * q.gcd e * (2 * (K/q) * H))

theorem window_cover (hs : Scale q q 1 e e l a b K C D)
    (hτ : divisorBudget e e q l K C D τ) (hh : 0 ≤ H) :
    Cover (fun u x v => ∃ i ∈ grids l, window q e K C D H i u x v)
      (windowCost K C D H q e l τ) := by
  refine Cover.batch (S:=grids l) (R:=window q e K C D H) (fun i hi => ?_) (fun _ _ _ h => h)
  have hd := zero_lt_one.trans_le hs.d1
  have hc := (Nat.cast_nonneg e).trans hs.aC
  have hg (p : ℤ × ℤ) : (lifts q q q e e (p,p)).card ≤ q.gcd e := by
    simpa using lift_card (q:=q) (M:=q) (N:=q) (z:=1) (by simp) e e (p,p)
  have hx : 0 ≤ K/q := div_nonneg (zero_le_one.trans hs.k1) (Nat.cast_nonneg _)
  have hv : 0 ≤ H / grow i := div_nonneg hh (zero_le_one.trans (grow_one i))
  have h := Cover.grid (P:=window q e K C D H i) (spots e e q K C D i)
    (fun p => lifts q q q e e (p,p)) _ _ (q.gcd e) (fun _ => 0) hx hv
    (fun p _ => Nat.cast_le.mpr (hg p)) (fun _ _ _ h' => h')
  apply h.cost
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (spots_card hs.modpos hτ hc hd hi) (by positivity : 0 ≤ (q.gcd e:ℝ))) (by positivity)) ?_
  have hi' := zero_lt_one.trans_le (grow_one i)
  exact le_of_eq (by field_simp)

theorem window_cost (hs : Scale q q 1 e e l a b K C D)
    (hτ : divisorBudget e e q l K C D τ)
    (h : Bound s (single e D) a b U) (h' : Bound t (fun x => single e D (-x)) a b V) :
    costAt s t a b q ≤ b * (a^2)⁻¹ * windowCost K C D (16*(U*V)) q e l τ := by
  classical
  have hH := mul_nonneg h.nn h'.nn
  have hd := zero_lt_one.trans_le hs.d1
  have hc := (Nat.cast_nonneg e).trans hs.aC
  have hK := zero_lt_one.trans_le hs.k1
  refine by_height h h' hs.lo hs.hi (by unfold windowCost countCost; positivity) ?_
  intro y hy f hf hp
  apply (window_cover hs hτ (by positivity : 0 ≤ 16*(U*V))).charge hf
  intro u x hx
  obtain ⟨hy',hv⟩ := hp u x hx
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hr := return_of_band hs.lo hq hs.k1 hs.ratio hy hy'
  obtain ⟨i,hi,j,hj,p,hp,hp',_,h₁,h₂⟩ := hs.hit hr hy.2 u
  have hu : u ∈ lifts q q q e e (p,p) := mem_filter.mpr ⟨mem_univ _,hp',hp'⟩
  have hspan : |x - 0| ≤ K/q := by
    rw [sub_zero,le_div_iff₀ hq,mul_comm,← abs_of_pos hq,← abs_mul]
    exact hr.hx
  refine ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,p,hp,hu,hspan,hv.trans ?_⟩
  simp only [angle,Nat.cast_one,mul_one] at h₁ h₂
  simp only [single,neg_sub,grow]
  calc
    _ ≤ U*V*(2/(2:ℝ)^i)^2*(2/(2:ℝ)^j)^2 := by
      have h₁' := pow_le_pow_left₀ (peak_pos _ _).le h₁ 2
      have h₂' := pow_le_pow_left₀ (peak_pos _ _).le h₂ 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h₁' hH) h₂' (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      have hu : (1:ℝ) ≤ 2^i * 2^j := grow_one (i,j)
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hu hH]

omit [NeZero q] in
private theorem unit_nz (he : 0 < e) (heq : e < q) (u : (ZMod q)ˣ) {x : ℤ}
    (hx : x ≡ (e:ℤ) * (u : ZMod q).val [ZMOD (q:ℤ)]) : x ≠ 0 := by
  rintro rfl
  have hd := Int.modEq_iff_dvd.mp hx
  rw [sub_zero] at hd
  have h : q ∣ e*(u : ZMod q).val := by exact_mod_cast hd
  exact heq.not_ge (Nat.le_of_dvd he ((ZMod.val_coe_unit_coprime u).symm.dvd_of_dvd_mul_right h))

theorem window_scale (he : 0 < e) (heq : e < q) (hd : 1 ≤ D) (hl : D ≤ (2:ℝ)^l)
    (hk : 1 ≤ K) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ K^2*a) (hs : e*b*D ≤ K) :
    Scale q q 1 e e l a b K (e+q/D) D := by
  have he' : (e:ℝ) ≤ e+q/D := le_add_of_nonneg_right (div_nonneg
    (Nat.cast_nonneg _) (zero_le_one.trans hd))
  refine ⟨by simp,one_pos,NeZero.pos q,he,he,he',he',hd,hl,hk,?_,by simpa using hs,?_,ha,hab,hb⟩
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg e)).trans
      (le_mul_of_one_le_left ((Nat.cast_nonneg e).trans he') hk)
  · intro p u h
    exact mul_ne_zero (unit_nz he heq u h.1) (unit_nz he heq u⁻¹ h.2)


variable {P : ℕ} [NeZero P] {J Z : ℝ}

theorem window_sum (hZ : 1 ≤ Z) (hz : 1/(a*P) ≤ Z) :
    ∑ q ∈ moduli P a, (1/(q.val:ℝ) + 1/J^2) ≤ (1+Real.log Z)/P + Z/J^2 := by
  let X := ⌊Z⌋₊
  have hp := NeZero.pos P
  have hp' : 0 < (P:ℝ) := by exact_mod_cast hp
  let k := fun q : EisensteinDenominator P => q.val / P
  have hq (q : EisensteinDenominator P) : P*k q = q.val := Nat.mul_div_cancel' q.property.2
  have hmem (q : EisensteinDenominator P) (h : q ∈ moduli P a) : k q ∈ Icc 1 X := by
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd q.property.1 q.property.2) hp,?_⟩
    apply Nat.le_floor
    refine le_trans ?_ hz
    rw [div_mul_eq_div_div]
    rw [le_div_iff₀' hp',← Nat.cast_mul,hq]
    exact mem_moduli q |>.mp h
  have hi : Set.InjOn k (↑(moduli P a) : Set (EisensteinDenominator P)) := by
    intro q _ r _ h
    exact Subtype.ext (by rw [← hq q,h, hq r])
  calc
    _ = ∑ c ∈ (moduli P a).image k, (1/((P*c:ℕ):ℝ) + 1/J^2) := by
      rw [sum_image hi]
      exact sum_congr rfl fun q _ => by rw [hq]
    _ ≤ ∑ c ∈ Icc 1 X, (1/((P*c:ℕ):ℝ) + 1/J^2) :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmem) (by intros; positivity)
    _ = (harmonic X:ℝ)/P + (X:ℝ)/J^2 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,harmonic_eq_sum_Icc]
      push_cast
      rw [Finset.sum_div]
      congr 1
      · exact sum_congr rfl fun c _ => by simp [mul_comm,div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    _ ≤ _ := by
      have hx : (X:ℝ) ≤ Z := Nat.floor_le (zero_le_one.trans hZ)
      have hx' : 0 < (X:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr hZ)
      exact add_le_add (div_le_div_of_nonneg_right ((harmonic_le_one_add_log X).trans
        (add_le_add_right (Real.log_le_log hx' hx) _)) hp'.le)
        (div_le_div_of_nonneg_right hx (sq_nonneg _))

theorem window_one (he : 0 < e) (hJ : (e:ℝ) ≤ J) (hK : 0 ≤ K) (hH : 0 ≤ H) :
    windowCost K (e+q/(J/e)) (J/e) H q e l τ ≤
    ((grids l).card:ℝ) * ((8*K^2+3)*(2*τ)*e^3*(2*K*H)) * (1/q+1/J^2) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have he' : 1 ≤ (e:ℝ) := by exact_mod_cast he
  have he0 := zero_lt_one.trans_le he'
  have hJ' := he'.trans hJ
  have hj := he0.trans_le hJ
  have hv : (8*K^2*(e+q/(J/e))/(J/e)+3)/q ≤ (8*K^2+3)*e^2*(1/q+1/J^2) := by
    calc
      _ = 8*K^2*e^2*(1/q/J+1/J^2)+3*(1/q) := by field_simp
      _ ≤ 8*K^2*e^2*(1/q+1/J^2)+3*e^2*(1/q+1/J^2) := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add_left (div_le_self (by positivity) hJ') _) (by positivity)) ?_
        exact mul_le_mul (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ he'))
          (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  unfold windowCost countCost
  calc
    _ = ((grids l).card:ℝ) * ((8*K^2*(e+q/(J/e))/(J/e)+3)/q * (2*τ) * q.gcd e * (2*K*H)) := by ring
    _ ≤ ((grids l).card:ℝ) * ((8*K^2+3)*e^2*(1/q+1/J^2) * (2*τ) * e * (2*K*H)) := by
      have hg : (q.gcd e:ℝ) ≤ (e:ℝ) := Nat.cast_le.mpr (Nat.gcd_le_right _ he)
      gcongr
    _ = _ := by ring

theorem off_bound (ha : 0 < a) (hab : a ≤ b) (hK : 0 ≤ K) (he : 0 < e) (hJ : (e:ℝ) ≤ J)
    (hZ : 1 ≤ Z) (hz : 1/(a*P) ≤ Z)
    (h : Bound s (single e (J/e)) a b U)
    (hg : ∀ q ∈ moduli P a, Scale q.val q.val 1 e e l a b K (e+q.val/(J/e)) (J/e) ∧
      divisorBudget e e q.val l K (e+q.val/(J/e)) (J/e) τ) :
    off P s s a b ≤ b*(a^2)⁻¹ * ((grids l).card * ((8*K^2+3)*(2*τ)*e^3*(2*K*(16*(U*U))))) *
      ((1+Real.log Z)/P + Z/J^2) := by
  have hb := ha.trans_le hab
  have hu := h.nn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (window_sum (J:=J) hZ hz) (by positivity))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro q hq
  obtain ⟨h₁,h₂⟩ := hg q hq
  refine (window_cost h₁ h₂ h h.single_neg).trans ?_
  rw [mul_assoc (b * _)]
  exact mul_le_mul_of_nonneg_left (window_one he hJ hK (by positivity)) (by positivity)

end HBFixedSieve.Left
