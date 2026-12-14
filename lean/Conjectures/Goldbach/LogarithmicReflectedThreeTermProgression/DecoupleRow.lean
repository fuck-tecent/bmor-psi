import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Fiber

/-! A signed row estimate with a bounded test after conditional averaging. -/
noncomputable section
namespace ShortAP.Decouple
open Finset
open scoped BigOperators Classical

structure Input (E J Y : Finset ℤ) (Z δ : ℝ) (g B : ℤ → ℝ) where
  V : ℤ → ℝ
  U : ℤ → ℝ
  nice : ℤ → Prop
  M : ℝ
  m0 : 1 ≤ M
  jmax : (J.card : ℝ) ≤ 100*Z
  gV : ∀ x ∈ J, |g x| ≤ V x
  V0 : ∀ n ∈ E, ∀ y ∈ Y, 0 ≤ V (n-y)
  Vmax : ∀ x ∈ J, V x ≤ M
  BU : ∀ y ∈ Y, 0 ≤ B y ∧ B y ≤ U y
  Umax : ∀ y ∈ Y, U y ≤ M
  Umass : ∑ y ∈ Y, U y ≤ 100*Z
  Vvar : ∑ y ∈ Y, (𝔼 n ∈ E, (V (n-y) - 2))^2 ≤ δ^2 * Z
  unfit : (𝔼 n ∈ E, 𝔼 m ∈ E, if nice (m-n) then 0 else (1:ℝ)) * (100*M^3) ≤ δ^2
  VVmass : ∀ h, nice h → ∑ x ∈ pairs J h, V x * V (x+h) ≤ 100*Z
  VVvar : ∀ h, nice h → ∑ x ∈ pairs J h, V x * V (x+h) *
    (𝔼 n ∈ pairs E h, (U (n-x) - 1))^2 ≤ δ^4 * Z

variable {E J Y : Finset ℤ} {Z δ : ℝ} {g B : ℤ → ℝ}

namespace Input

variable (p : Input E J Y Z δ g B)

private theorem vv_nn {h x : ℤ} (hx : x ∈ pairs J h) :
    0 ≤ p.V x * p.V (x+h) := by
  obtain ⟨hx,hx'⟩ := mem_pairs.mp hx
  exact mul_nonneg ((abs_nonneg _).trans (p.gV x hx))
    ((abs_nonneg _).trans (p.gV (x+h) hx'))

private theorem good_fiber (hδ : 0 < δ) (hZ : 0 < Z) {h : ℤ} (hh : p.nice h) :
    (∑ x ∈ pairs J h, g x * g (x+h) *
      (𝔼 n ∈ pairs E h, (p.U (n-x) - 1))) ≤ 51 * δ^2 * Z := by
  let q (x : ℤ) := 𝔼 n ∈ pairs E h, (p.U (n-x)-1)
  have hv := p.VVvar h hh
  have hm := p.VVmass h hh
  apply le_of_mul_le_mul_left _ (show 0 < 2*δ^2 by positivity)
  calc
    _ ≤ ∑ x ∈ pairs J h, (δ^4 * (p.V x * p.V (x+h)) +
          p.V x * p.V (x+h) * q x ^ 2) := by
        rw [mul_sum]
        refine sum_le_sum fun x hx => ?_
        obtain ⟨ha,hb⟩ := mem_pairs.mp hx
        have hu : |g x * g (x+h)| ≤ p.V x * p.V (x+h) := by
          rw [abs_mul]
          exact mul_le_mul (p.gV _ ha) (p.gV _ hb) (abs_nonneg _) ((abs_nonneg _).trans (p.gV _ ha))
        have h1 := mul_le_mul_of_nonneg_right hu (abs_nonneg (q x))
        rw [← abs_mul] at h1
        have h2 : 2*δ^2*|q x| ≤ δ^4 + q x^2 := by
          nlinarith only [sq_nonneg (δ^2 - |q x|), sq_abs (q x)]
        have h3 := mul_le_mul_of_nonneg_left h2 (p.vv_nn hx)
        change 2*δ^2 * (g x * g (x+h) * q x) ≤ _
        exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1)
          (by positivity : 0 ≤ 2*δ^2)).trans (by linarith only [h3])
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        change (∑ x ∈ pairs J h, p.V x * p.V (x+h) * q x ^ 2) ≤ _ at hv
        linarith only [hv, mul_le_mul_of_nonneg_left hm (show 0 ≤ δ^4 by positivity),
          show 0 < δ^4 * Z by positivity]

private theorem any_fiber (hY : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y)
    {h : ℤ} (hh : (pairs E h).Nonempty) :
    (∑ x ∈ pairs J h, g x * g (x+h) *
      (𝔼 n ∈ pairs E h, (p.U (n-x) - 1))) ≤ 100 * p.M^3 * Z := by
  have hm := le_trans zero_le_one p.m0
  calc
    _ ≤ ∑ _x ∈ pairs J h, p.M^3 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨ha,hb⟩ := mem_pairs.mp hx
      have h1 := (p.gV x ha).trans (p.Vmax x ha)
      have h2 := (p.gV _ hb).trans (p.Vmax _ hb)
      have h3 : |𝔼 n ∈ pairs E h, (p.U (n-x)-1)| ≤ p.M := by
        apply (abs_expect_le _ _).trans
        apply expect_le hh
        intro n hn
        have hy := hY n (mem_pairs.mp hn).1 x ha
        obtain ⟨hn0,hnu⟩ := p.BU _ hy
        rw [abs_le]
        constructor <;> linarith only [p.m0,p.Umax _ hy,hn0,hnu]
      apply (le_abs_self _).trans
      rw [abs_mul, abs_mul, pow_succ, sq]
      gcongr
    _ ≤ _ := by
      have hc : ((pairs J h).card : ℝ) ≤ 100 * Z :=
        (Nat.cast_le.mpr (card_le_card (pairs_subset J h))).trans p.jmax
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ p.M^3)).trans_eq (by ring)

theorem excess (hE : E.Nonempty) (hδ : 0 < δ) (hZ : 0 < Z)
    (hY : ∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) :
    (∑ y ∈ Y, (p.U y - 1) * row E J g y ^ 2) ≤ 52 * δ^2 * Z := by
  rw [row_sq_sum hY g (fun y => p.U y - 1)]
  let loss (h : ℤ) := if p.nice h then (0:ℝ) else 1
  calc
    _ ≤ 𝔼 n ∈ E, 𝔼 m ∈ E, (51 * δ^2 * Z + loss (m-n)*(100*p.M^3)*Z) := by
      refine expect_le_expect fun n hn => expect_le_expect fun m hm => ?_
      by_cases h : p.nice (m-n)
      · simpa only [loss,h,ite_true,zero_mul,add_zero] using p.good_fiber hδ hZ h
      · have hp : (pairs E (m-n)).Nonempty := ⟨n,mem_pairs.mpr ⟨hn,by simpa using hm⟩⟩
        simp only [loss,h,ite_false,one_mul]
        exact (p.any_fiber hY hp).trans (le_add_of_nonneg_left (by positivity : 0 ≤ 51*δ^2*Z))
    _ ≤ _ := by
      simp only [expect_add_distrib, expect_const hE, ← expect_mul]
      have h := mul_le_mul_of_nonneg_right p.unfit hZ.le
      unfold loss
      linarith only [h]

end Input

end ShortAP.Decouple
