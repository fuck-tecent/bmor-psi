import Conjectures.TriangleLogSaving.A05b.PrimeGap186Data.CapData09
import Conjectures.TriangleLogSaving.A05b.PrimeGap186Data.CapData10
import Conjectures.TriangleLogSaving.A05b.PrimeGap186Data.CapData11
import Mathlib

namespace TriangleArc

open Finset

variable {A B C h : ℝ} {V M : ℝ → ℝ}

theorem mass_bound (hh : 2 ≤ h) (hc : 0 ≤ C)
    (hv : ∀ H : ℝ, 1 ≤ H → H ≤ h/2 → V H ≤ A*H + B*H^2)
    (hm : ∀ d : ℝ, 0 < d → d ≤ 1/2 → 1 ≤ 1/(2*d) → 1/(2*d) ≤ h/2 →
      M d ≤ C*(2*d)^2 * V (1/(2*d)))
    {d : ℝ} (hd : 1/h ≤ d) (hd' : d ≤ 1/2) :
    M d ≤ C*(2*d*A + B) := by
  have h0 : 0 < h := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have h1 : 1 ≤ 1/(2*d) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have h2 : 1/(2*d) ≤ h/2 := (div_le_iff₀ (by positivity)).mpr (by
    linarith [(div_le_iff₀ h0).mp hd])
  refine (hm d hd0 hd' h1 h2).trans ?_
  refine (mul_le_mul_of_nonneg_left (hv _ h1 h2) (by positivity : 0 ≤ C*(2*d)^2)).trans_eq ?_
  field_simp

theorem central (hh : 2 ≤ h) (hc : 0 ≤ C)
    (hv : ∀ H : ℝ, 1 ≤ H → H ≤ h/2 → V H ≤ A*H + B*H^2)
    (hm : ∀ d : ℝ, 0 < d → d ≤ 1/2 → 1 ≤ 1/(2*d) → 1/(2*d) ≤ h/2 →
      M d ≤ C*(2*d)^2 * V (1/(2*d))) :
    h/2*M (1/h) ≤ C*(A+h*B/2) := by
  have h0 : 0 < h := by linarith
  have h1 := mass_bound hh hc hv hm (le_refl (1/h))
    (one_div_le_one_div_of_le (by norm_num) hh)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ h/2)).trans_eq ?_
  field_simp

theorem shell (hh : 2 ≤ h) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hv : ∀ H : ℝ, 1 ≤ H → H ≤ h/2 → V H ≤ A*H + B*H^2)
    (hm : ∀ d : ℝ, 0 < d → d ≤ 1/2 → 1 ≤ 1/(2*d) → 1/(2*d) ≤ h/2 →
      M d ≤ C*(2*d)^2 * V (1/(2*d)))
    (k : ℕ) (hk : (2:ℝ)^(k+2) ≤ h) :
    h/(8*4^k) * M (2^(k+1)/h) ≤ C*(A/2 + h*B/8) * (1/2:ℝ)^k := by
  have h0 : 0 < h := by linarith
  have hd : 1/h ≤ (2:ℝ)^(k+1)/h :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) h0.le
  have hd' : (2:ℝ)^(k+1)/h ≤ 1/2 := by
    rw [div_le_div_iff₀ h0 (by norm_num),one_mul,← pow_succ]
    exact hk
  have hbig := mass_bound hh hc hv hm hd hd'
  refine (mul_le_mul_of_nonneg_left hbig (by positivity : 0 ≤ h/(8*4^k))).trans ?_
  have he : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [he,pow_succ _ k,div_pow,one_pow]
  field_simp
  have hn : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hn (by positivity : (0:ℝ) ≤ C*h*B)]

theorem all_shells (hh : 2 ≤ h) (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (f : ℕ → ℝ) (m : ℕ)
    (hf : ∀ k : ℕ, f k ≤ C*(A/2 + h*B/8) * (1/2:ℝ)^k) :
    (∑ k ∈ range m, f k) ≤ C*(A+h*B/4) := by
  have h0 : 0 < h := by linarith
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (C*(A/2+h*B/8))
  refine (sum_le_sum (fun k _ => hf k)).trans ?_
  refine (hg.sum_le_tsum (range m) (fun k _ => by positivity)).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  ring

open MeasureTheory

noncomputable def clip (E : ℝ → ℝ) (d x : ℝ) : ℝ := if |x - (round x : ℝ)| ≤ d then E x else 0

theorem restrict (E : ℝ → ℝ) (hE : ∀ t, 0 ≤ E t)
    (u v : ℝ) (huv : u ≤ v)
    (hu : IntervalIntegrable (clip E u) volume 0 1)
    (hv : IntervalIntegrable (clip E v) volume 0 1) :
    (∫ x in (0:ℝ)..1, if u < |x - (round x : ℝ)| ∧ |x - (round x : ℝ)| ≤ v then E x else 0) ≤
      ∫ x in (0:ℝ)..1, clip E v x := by
  have he (x : ℝ) : (if u < |x - (round x : ℝ)| ∧ |x - (round x : ℝ)| ≤ v then E x else 0) =
      clip E v x - clip E u x := by
    unfold clip
    split_ifs <;> first | ring1 | grind
  simp_rw [he]
  rw [intervalIntegral.integral_sub hv hu, sub_le_self_iff]
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => by unfold clip; split <;> simp [hE]

end TriangleArc

theorem Conjectures.TriangleLogSaving.A05b : (∀ (N : ℝ) (h : ℕ) (cG C1 C2 : ℝ) (V E : ℝ → ℝ),
  3 ≤ N → 2 ≤ h → (h : ℝ) ≤ N / 2 →
  0 ≤ cG → 0 ≤ C1 → 0 ≤ C2 →
  (∀ H : ℝ, 1 ≤ H → H ≤ (h : ℝ) / 2 →
    0 ≤ V H ∧ V H ≤ C1 * H * N * Real.log N + C2 * H ^ 2 * (Real.log N) ^ 4) →
  (∀ α : ℝ, 0 ≤ E α) →
  (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → 1 ≤ 1 / (2 * δ) → 1 / (2 * δ) ≤ (h : ℝ) / 2 →
    IntervalIntegrable (fun α : ℝ =>
      if |α - (round α : ℝ)| ≤ δ then E α else 0) MeasureTheory.volume 0 1 ∧
    (∫ α in (0 : ℝ)..1, if |α - (round α : ℝ)| ≤ δ then E α else 0)
      ≤ cG * (2 * δ) ^ 2 * V (1 / (2 * δ))) →
  let central : ℝ := ((h : ℝ) / 2) *
    ∫ α in (0 : ℝ)..1, if |α - (round α : ℝ)| ≤ 1 / (h : ℝ) then E α else 0
  let shell : ℕ → ℝ := fun k =>
    if (2 : ℝ) ^ (k + 2) ≤ (h : ℝ) then
      ((h : ℝ) / (8 * (4 : ℝ) ^ k)) *
        ∫ α in (0 : ℝ)..1,
          if (2 : ℝ) ^ k / (h : ℝ) < |α - (round α : ℝ)| ∧
             |α - (round α : ℝ)| ≤ (2 : ℝ) ^ (k + 1) / (h : ℝ)
          then E α else 0
    else 0
  central + ∑ k ∈ Finset.range h, shell k
    ≤ cG * (3 * C1 * N * Real.log N + 2 * C2 * (h : ℝ) * (Real.log N) ^ 4)) := by
  intro N h cG C1 C2 V E hN hh _ hc h1 h2 hv hE hm central shell
  let A := C1 * N * Real.log N
  let B := C2 * (Real.log N)^4
  let M := fun d => ∫ x in (0:ℝ)..1, TriangleArc.clip E d x
  have hh' : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have hpos : 0 < (h:ℝ) := by linarith
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hn : 0 < N := by linarith
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have HV (H : ℝ) (hu : 1 ≤ H) (hd : H ≤ (h:ℝ)/2) : V H ≤ A*H + B*H^2 := by
    exact (hv H hu hd).2.trans_eq (by unfold A B; ring)
  have HM (d : ℝ) (hd : 0 < d) (hd' : d ≤ 1/2) (he : 1 ≤ 1/(2*d))
      (he' : 1/(2*d) ≤ (h:ℝ)/2) :
      M d ≤ cG*(2*d)^2 * V (1/(2*d)) := (hm d hd hd' he he').2
  have hi (d : ℝ) (hd : 1/(h:ℝ) ≤ d) (hd' : d ≤ 1/2) :
      IntervalIntegrable (TriangleArc.clip E d) MeasureTheory.volume 0 1 := by
    have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
    have hu : 1 ≤ 1/(2*d) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hl : 1/(2*d) ≤ (h:ℝ)/2 := (div_le_iff₀ (by positivity)).mpr (by
      linarith [(div_le_iff₀ hpos).mp hd])
    exact (hm d hd0 hd' hu hl).1
  have hcenter : central ≤ cG*(A+(h:ℝ)*B/2) :=
    TriangleArc.central hh' hc HV HM
  have he (k : ℕ) : shell k ≤ cG*(A/2 + (h:ℝ)*B/8) * (1/2:ℝ)^k := by
    unfold shell
    split
    · rename_i hk
      have hu : 1/(h:ℝ) ≤ (2:ℝ)^k/h :=
        div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) hpos.le
      have huv : (2:ℝ)^k/h ≤ (2:ℝ)^(k+1)/h :=
        div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hpos.le
      have hv' : (2:ℝ)^(k+1)/h ≤ 1/2 := by
        rw [div_le_div_iff₀ hpos (by norm_num),one_mul,← pow_succ]
        exact hk
      have hsub := TriangleArc.restrict E hE _ _ huv
        (hi _ hu (huv.trans hv')) (hi _ (hu.trans huv) hv')
      exact (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (h:ℝ)/(8*4^k))).trans
        (TriangleArc.shell hh' hc hb HV HM k hk)
    · positivity
  refine (add_le_add hcenter (TriangleArc.all_shells hh' hc ha hb shell h he)).trans ?_
  change cG*(A+(h:ℝ)*B/2) + cG*(A+(h:ℝ)*B/4) ≤ _
  have heq : cG * (3 * C1 * N * Real.log N + 2 * C2 * (h : ℝ) * (Real.log N) ^ 4) =
      cG*(3*A + 2*h*B) := by unfold A B; ring
  rw [heq]
  linarith only [mul_nonneg hc ha, mul_nonneg (mul_nonneg hc hpos.le) hb]
