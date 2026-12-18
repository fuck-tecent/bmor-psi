import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.CapFiber
import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.StepRows
import Conjectures.Cuts.Refuteb4039d9492594af3980ee694.PrimeGap186.PalmCore

import Mathlib
import Main
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.EmberEdisonNumberTheory.OeisErdos291KroneckerApproximation

namespace TriangleZeroN05a
open Real

theorem short_zeros (rh : RiemannHypothesis) {T : ℝ} (ht : Real.exp 20 ≤ T) :
    ∃ t : ℝ, T ≤ t ∧ t ≤ T+100 ∧ riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) = 0 := by
  have hT : 21 ≤ T := by linarith [add_one_le_exp 20]
  have hp : 0 < T := by linarith
  have hlog : 20 ≤ log T := by simpa using log_le_log (exp_pos _) ht
  have hl' : log (T+100) ≤ log T + 5 := by
    have h := log_le_log (by positivity : 0 < T + 100) (show T + 100 ≤ T*6 by linarith)
    rw [log_mul hp.ne' (by norm_num)] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have hπ : log (2*π) ≤ 3 := by
    have h := log_le_log (show 0 < 2*π by positivity)
      (show 2*π ≤ (2:ℝ)^3 by linarith [pi_lt_four])
    rw [log_pow] at h
    norm_num at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : 0 < 2*π*exp 1 := by positivity
  have h1 : log T - 4 ≤ log (T/(2*π*exp 1)) := by
    rw [log_div hp.ne' he.ne',log_mul (by positivity) (by positivity),log_exp]
    linarith
  have h2 := log_le_log (div_pos hp he)
    (div_le_div_of_nonneg_right (by linarith : T ≤ T+100) he.le)
  have h3 := mul_le_mul_of_nonneg_left h2
    (by positivity : 0 ≤ (T+100)/(2*π))
  have h4 := mul_le_mul (show (12:ℝ) ≤ 100/(2*π) from
    (le_div_iff₀ (by positivity)).mpr (by linarith [pi_lt_four])) h1 (by linarith)
    (by positivity)
  rw [add_div,add_mul] at h3
  obtain ⟨A,hA,ha⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T (by linarith)
  obtain ⟨B,hB,hb⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit (T+100) (by linarith)
  by_contra! h
  have hsub : B ⊆ A := by
    intro ρ hρ
    obtain ⟨hpos,hlt,hi,hi',hz⟩ := (hB ρ).mp hρ
    refine (hA ρ).mpr ⟨hpos,hlt,hi,?_,hz⟩
    have hρ' := rh ρ hz (by
      rintro ⟨n, hn⟩
      rw [hn] at hi
      simp at hi) (by rintro rfl; simp at hi)
    have hc : (1 / 2 : ℂ) + Complex.I * (ρ.im : ℂ) = ρ := by
      simpa only [hρ', Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, mul_comm]
        using Complex.re_add_im ρ
    by_contra! hle
    exact h ρ.im hle.le hi' (hc.symm ▸ hz)
  have hba : ((∑ ρ ∈ B, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) ≤
      ((∑ ρ ∈ A, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
  rw [add_div,add_mul] at hb
  linarith only [h3,h4,(abs_le.mp ha).2,(abs_le.mp hb).1,hba,hl',hlog]

end TriangleZeroN05a

namespace TriangleN05a

noncomputable section

def E (n : ℕ) : ℝ := ∑ b ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt b - 1)

def main (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧
    (N:ℝ)*3/4 ≤ (p:ℝ) ∧ (p:ℝ) ≤ (N:ℝ)*751/1000)

def start (N : ℕ) : ℝ := ((N:ℝ)/2) * (1 - Real.rpow (N:ℝ) (-1 / 10 : ℝ))

def window (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun a : ℕ => start N ≤ (a : ℝ))

def support (N : ℕ) : Finset ℕ :=
  (window N).filter (fun a => IsPrimePow a ∧ 2 < a.minFac)

def phase (t : ℝ) (a : ℕ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (Real.log (a:ℝ) : ℂ))

def angle (N : ℕ) (x : ℝ) : ℝ :=
  2 * Real.pi / Real.log ((N:ℝ)/2) * Real.log x

def aM (N : ℕ) (x : ℝ) (r : ℤ) : ℝ :=
  if angle N x + 2 * Real.pi * (r : ℝ) = 0 then 1
  else Real.sin ((angle N x + 2 * Real.pi * (r : ℝ)) / 2) /
    ((angle N x + 2 * Real.pi * (r : ℝ)) / 2)

def ratio (N : ℕ) (x : ℝ) : ℝ :=
  (angle N x - 4 * Real.pi)/(angle N x + 4 * Real.pi)

def amp (N a : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt a * E (N-a) *
    (Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ)) * aM N a (-2)

def kernel (N : ℕ) (t : ℝ) (a : ℕ) : ℂ :=
  phase t a + (ratio N a : ℂ) * star (phase t a)

def total (N : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ window N, (amp N a : ℂ) * kernel N t a

end
end TriangleN05a

namespace TriangleN05a

private theorem log_data {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    0 < (N:ℝ)/2 ∧ 999 ≤ Real.log ((N:ℝ)/2) ∧
      Real.log ((N:ℝ)/2) ≤ Real.log N := by
  have hn : 0 < (N:ℝ) := (Real.exp_pos 1000).trans_le hN
  have hlog := (Real.le_log_iff_exp_le hn).mpr hN
  have hl₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have h₂ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have he := Real.log_div hn.ne' (by norm_num : (2:ℝ) ≠ 0)
  exact ⟨by positivity, by linarith, by linarith⟩

private theorem angle_center {N : ℕ} {x : ℝ} (hd : 0 < (N:ℝ)/2) (hx : 0 < x)
    (hl : 0 < Real.log ((N:ℝ)/2)) :
    angle N x / 2 - Real.pi = Real.pi * Real.log (x / ((N:ℝ)/2)) / Real.log ((N:ℝ)/2) := by
  rw [angle, Real.log_div hx.ne' hd.ne']
  field_simp

private theorem angle_range {N : ℕ} {x : ℝ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (hx : (N:ℝ)/3 ≤ x) (hx' : x ≤ N) :
    3*Real.pi/2 ≤ angle N x ∧ angle N x ≤ 5*Real.pi/2 := by
  obtain ⟨hd, hlog, _⟩ := log_data hN
  have hl : 0 < Real.log ((N:ℝ)/2) := by linarith
  have hp := Real.pi_pos
  have hx0 : 0 < x := (show 0 < (N:ℝ)/3 by linarith).trans_le hx
  have hy₀ : 2/3 ≤ x / ((N:ℝ)/2) := (le_div_iff₀ hd).mpr (by linarith)
  have hy₁ : x / ((N:ℝ)/2) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  have inv_le : (x / ((N:ℝ)/2))⁻¹ ≤ 3/2 := by
    rw [← one_div, div_le_iff₀ (div_pos hx0 hd)]
    linarith
  have ha : -1 ≤ Real.log (x / ((N:ℝ)/2)) := by
    linarith [Real.one_sub_inv_le_log_of_pos (div_pos hx0 hd)]
  have hb : Real.log (x / ((N:ℝ)/2)) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (div_pos hx0 hd)]
  have h₁ : -Real.pi/4 ≤ Real.pi * Real.log (x / ((N:ℝ)/2)) / Real.log ((N:ℝ)/2) :=
    (le_div_iff₀ hl).mpr (by nlinarith only [mul_le_mul_of_nonneg_left ha hp.le,
      mul_le_mul_of_nonneg_left hlog hp.le, hp])
  have h₂ : Real.pi * Real.log (x / ((N:ℝ)/2)) / Real.log ((N:ℝ)/2) ≤ Real.pi/4 :=
    (div_le_iff₀ hl).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hb hp.le,
      mul_le_mul_of_nonneg_left hlog hp.le, hp])
  rw [← angle_center hd hx0 hl] at h₁ h₂
  constructor <;> linarith

theorem theta {N : ℕ} {x : ℝ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (hx : (N:ℝ)/3 ≤ x) (hx' : x ≤ N) :
    aM N x 2 = ratio N x * aM N x (-2) ∧
      |ratio N x| ≤ 1/2 ∧ |aM N x (-2)| ≤ 1 := by
  obtain ⟨ha, hb⟩ := angle_range hN hx hx'
  have hp := Real.pi_pos
  have hplus : 0 < angle N x + 4 * Real.pi := by linarith
  have hminus : angle N x - 4 * Real.pi < 0 := by linarith
  have hsin : Real.sin ((angle N x + 4*Real.pi)/2) =
      Real.sin ((angle N x - 4*Real.pi)/2) := by
    rw [show (angle N x + 4*Real.pi)/2 = angle N x/2+2*Real.pi by ring,
      show (angle N x - 4*Real.pi)/2 = angle N x/2-2*Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_sub_two_pi]
  have h₀ : angle N x + 2 * Real.pi * (2:ℝ) = angle N x + 4*Real.pi := by ring
  have h₁ : angle N x + 2 * Real.pi * (-2:ℝ) = angle N x - 4*Real.pi := by ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [aM, Int.cast_ofNat, Int.cast_neg, h₀, h₁, ite_eq_right hplus.ne', ite_eq_right hminus.ne, hsin, ratio]
    field_simp [hplus.ne', hminus.ne]
  · rw [ratio, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg hminus.le hplus.le)]
    have hh : -(angle N x - 4*Real.pi) / (angle N x + 4*Real.pi) ≤ 1/2 :=
      (div_le_iff₀ hplus).mpr (by linarith)
    simpa only [neg_div] using hh
  · simp only [aM, Int.cast_ofNat, Int.cast_neg, h₁, ite_eq_right hminus.ne]
    simpa only [Real.sinc_of_ne_zero (div_ne_zero hminus.ne (by norm_num : (2:ℝ) ≠ 0))]
      using Real.abs_sinc_le_one ((angle N x - 4*Real.pi)/2)

theorem theta_mono {N : ℕ} {x y : ℝ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (hx : (N:ℝ)/3 ≤ x) (hxy : x ≤ y) (hy : y ≤ N) : ratio N x ≤ ratio N y := by
  obtain ⟨hd, hl, _⟩ := log_data hN
  have hxp : 0 < x := (show 0 < (N:ℝ)/3 by linarith).trans_le hx
  have hangle : angle N x ≤ angle N y :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hxp hxy) (by
      have : 0 < Real.log ((N:ℝ)/2) := by linarith
      positivity)
  have hax := (angle_range hN hx (hxy.trans hy)).1
  have hp := Real.pi_pos
  have hx₀ : 0 < angle N x + 4*Real.pi := by linarith
  have hy₀ : 0 < angle N y + 4*Real.pi := by linarith
  have hratio (t : ℝ) (ht : 0 < t + 4*Real.pi) :
      (t - 4*Real.pi)/(t + 4*Real.pi) = 1 - (8*Real.pi)/(t + 4*Real.pi) := by
    field_simp
    ring
  rw [ratio, ratio, hratio _ hx₀, hratio _ hy₀]
  have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8*Real.pi)
    hx₀ (by linarith : angle N x + 4*Real.pi ≤ angle N y + 4*Real.pi)
  linarith

theorem theta_main {N : ℕ} {x : ℝ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (hx : (N:ℝ)*3/4 ≤ x) (hx' : x ≤ (N:ℝ)*751/1000) :
    1/(100*Real.log N) ≤ |aM N x (-2)| := by
  obtain ⟨hd, hlog, hlog'⟩ := log_data hN
  have hl : 0 < Real.log ((N:ℝ)/2) := by linarith
  have hln : 0 < Real.log (N:ℝ) := hl.trans_le hlog'
  have hx0 : 0 < x := (show 0 < (N:ℝ)*3/4 by linarith).trans_le hx
  let u := angle N x/2-Real.pi
  have hue : u = Real.pi * Real.log (x / ((N:ℝ)/2)) / Real.log ((N:ℝ)/2) :=
    angle_center hd hx0 hl
  have hy₀ : 3/2 ≤ x / ((N:ℝ)/2) := (le_div_iff₀ hd).mpr (by linarith)
  have hy₁ : x / ((N:ℝ)/2) ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  have inv_le : (x / ((N:ℝ)/2))⁻¹ ≤ 2/3 := by
    rw [← one_div, div_le_iff₀ (div_pos hx0 hd)]
    linarith
  have ha : 1/3 ≤ Real.log (x / ((N:ℝ)/2)) := by
    linarith [Real.one_sub_inv_le_log_of_pos (div_pos hx0 hd)]
  have hb : Real.log (x / ((N:ℝ)/2)) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (div_pos hx0 hd)]
  have hp := Real.pi_pos
  have hp₃ := Real.pi_gt_three
  have hp₄ := Real.pi_lt_four
  have hul : 1 / Real.log ((N:ℝ)/2) ≤ u := by
    rw [hue]
    exact div_le_div_of_nonneg_right
      (by nlinarith only [mul_le_mul_of_nonneg_left ha hp.le, hp₃]) hl.le
  have hu0 : 0 < u := (one_div_pos.mpr hl).trans_le hul
  have hu1 : u ≤ 1 := by
    rw [hue]
    apply (div_le_iff₀ hl).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb hp.le, hp₄, hlog]
  have hcube : u^3 ≤ u := calc
    u^3 = u * u^2 := by ring
    _ ≤ u * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hu0.le hu1) hu0.le
    _ = u := by ring
  have hsin : u/2 ≤ Real.sin u := by
    linarith [Real.sin_ge_sub_cube hu0.le]
  have hsin0 : 0 ≤ Real.sin u := by linarith
  have hneg : u - Real.pi < 0 := by linarith
  have haM : aM N x (-2) = Real.sin (u-Real.pi)/(u-Real.pi) := by
    have hs : angle N x + 2 * Real.pi * (-2:ℝ) = 2*(u-Real.pi) := by
      dsimp only [u]
      ring
    simp only [aM, Int.cast_neg, Int.cast_ofNat, hs, mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hneg.ne,
      ite_false]
    rw [show 2*(u-Real.pi)/2 = u-Real.pi by ring]
  rw [haM, Real.sin_sub_pi, abs_div, abs_neg, abs_of_nonneg hsin0, abs_of_neg hneg,
    show -(u-Real.pi) = Real.pi-u by ring]
  calc
    1/(100*Real.log N) ≤ 1/(8*Real.log ((N:ℝ)/2)) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith
    _ = (1 / Real.log ((N:ℝ)/2)) / 2 / 4 := by ring
    _ ≤ Real.sin u / 4 :=
      div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hul (by norm_num)).trans hsin)
        (by norm_num)
    _ ≤ Real.sin u / (Real.pi-u) :=
      div_le_div_of_nonneg_left hsin0 (by linarith) (by linarith)

end TriangleN05a

namespace TriangleN05a

theorem pp_prime {a p : ℕ} (ha : IsPrimePow a) (hp : Nat.Prime p) (hd : p ∣ a) :
    p = a.minFac := by
  have hm := Nat.minFac_prime ha.ne_one
  obtain ⟨q,k,hq,_,eq⟩ := (isPrimePow_nat_iff a).mp ha
  have hq' : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow (eq.symm ▸ hd))
  have hd' : a.minFac ∣ q^k := by rw [eq]; exact Nat.minFac_dvd a
  exact hq'.trans ((Nat.prime_dvd_prime_iff_eq hm hq).mp (hm.dvd_of_dvd_pow hd')).symm

theorem pp_power {a : ℕ} (ha : IsPrimePow a) : ∃ k : ℕ, 0 < k ∧ a.minFac ^ k = a := by
  obtain ⟨p,k,hp,hk,eq⟩ := (isPrimePow_nat_iff a).mp ha
  have hd : p ∣ a := eq ▸ dvd_pow_self p hk.ne'
  exact ⟨k,hk,(pp_prime ha hp hd) ▸ eq⟩

theorem logs_li {ι : Type} [Fintype ι] (u : ι → ℕ) (hp : ∀ i, IsPrimePow (u i))
    (hinj : Function.Injective (fun i => (u i).minFac)) :
    LinearIndependent ℤ (fun i => Real.log (u i : ℝ)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g h i
  let a := fun j => (g j).toNat
  let b := fun j => (-g j).toNat
  have level (f : ι → ℕ) :
      Real.log ((∏ j, u j ^ f j : ℕ) : ℝ) = ∑ j, (f j:ℝ) * Real.log (u j : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · simp only [Nat.cast_pow, Real.log_pow]
    · exact fun j _ => Nat.cast_ne_zero.mpr (pow_ne_zero _ (hp j).ne_zero)
  have hprod : (∏ j, u j ^ a j) = ∏ j, u j ^ b j := by
    apply (Nat.cast_injective (R := ℝ))
    apply Real.log_injOn_pos
    · rw [Set.mem_Ioi, Nat.cast_pos]
      exact Finset.prod_pos (fun j _ =>
        pow_pos (Nat.pos_of_ne_zero (hp j).ne_zero) _)
    · rw [Set.mem_Ioi, Nat.cast_pos]
      exact Finset.prod_pos (fun j _ =>
        pow_pos (Nat.pos_of_ne_zero (hp j).ne_zero) _)
    rw [level, level, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← sub_mul, zsmul_eq_mul]
    have he := congrArg (Int.cast (R := ℝ)) (Int.toNat_sub_toNat_neg (g j))
    simpa only [a, b, Int.cast_sub, Int.cast_natCast] using
      congrArg (fun x : ℝ => x * Real.log (u j : ℝ)) he
  let p := (u i).minFac
  have hprime : Nat.Prime p := Nat.minFac_prime (hp i).ne_one
  have test (f : ι → ℕ) : p ∣ (∏ j, u j ^ f j) ↔ f i ≠ 0 := by
    rw [hprime.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨j, _, hj⟩
      have hij := hinj (show (u i).minFac = (u j).minFac from
        pp_prime (hp j) hprime (hprime.dvd_of_dvd_pow hj))
      subst j
      intro he
      rw [he, pow_zero] at hj
      exact hprime.not_dvd_one hj
    · intro hf
      exact ⟨i, Finset.mem_univ _, dvd_trans (Nat.minFac_dvd _) (dvd_pow_self _ hf)⟩
  have hiff : a i ≠ 0 ↔ b i ≠ 0 := (test a).symm.trans (hprod ▸ test b)
  unfold a b at hiff
  omega

theorem logs_option (S : Finset ℕ)
    (hs : ∀ a ∈ S, IsPrimePow a ∧ 2 < a.minFac)
    (hinj : Set.InjOn Nat.minFac (S : Set ℕ)) :
    LinearIndependent ℚ (fun j : Option ↥S =>
      match j with
      | none => (1 : ℝ)
      | some i => Real.log (i.val : ℝ) / Real.log 2) := by
  classical
  let u : Option ↥S → ℕ := fun j => match j with
    | none => 2
    | some i => i.val
  have hp (j) : IsPrimePow (u j) := by
    cases j with
    | none => exact (isPrimePow_nat_iff 2).mpr ⟨2,1,Nat.prime_two,by decide,pow_one _⟩
    | some a => exact (hs a.val a.property).1
  have hi : Function.Injective (fun i => (u i).minFac) := by
    rintro (_|a) (_|b) he
    · rfl
    · exact False.elim ((hs b b.property).2.ne
        ((show (2:ℕ) = Nat.minFac 2 by decide).trans he))
    · exact False.elim ((hs a a.property).2.ne
        ((show (2:ℕ) = Nat.minFac 2 by decide).trans he.symm))
    · exact congrArg some (Subtype.ext (hinj a.property b.property he))
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro f hf
  refine Fintype.linearIndependent_iff.mp (logs_li u hp hi) f ?_
  have hm := congrArg (fun y : ℝ => y * Real.log 2) hf
  rw [zero_mul, Finset.sum_mul] at hm
  refine Eq.trans ?_ hm
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_assoc]
  cases i with
  | none => simp [u]
  | some a =>
    exact congrArg (_ * ·) (div_mul_cancel₀ (Real.log (a.val:ℝ))
      (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne').symm

end TriangleN05a

namespace TriangleN05a

theorem start_strong {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    16 ≤ N ∧ (N:ℝ)/3 < start N ∧ start N ≤ (N:ℝ)/2 := by
  have hn : 0 < (N:ℝ) := (Real.exp_pos 1000).trans_le hN
  have hlog := (Real.le_log_iff_exp_le hn).mpr hN
  have hsmall : Real.rpow (N:ℝ) (-1/10 : ℝ) < 1/3 := by
    change (N:ℝ) ^ (-1/10 : ℝ) < 1/3
    rw [Real.rpow_def_of_pos hn, ← Real.log_lt_log_iff (Real.exp_pos _) (by norm_num)]
    rw [Real.log_exp, Real.log_div (by norm_num) (by norm_num), Real.log_one]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  refine ⟨by exact_mod_cast (show (16:ℝ) ≤ N by linarith [Real.add_one_le_exp 1000]), ?_, ?_⟩
  · unfold start
    nlinarith
  · unfold start
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show 1 - Real.rpow (N:ℝ) (-1/10 : ℝ) ≤ 1 from sub_le_self _ (Real.rpow_nonneg hn.le _))
      (show 0 ≤ (N:ℝ)/2 by positivity)

theorem start_bounds {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    16 ≤ N ∧ (N:ℝ)/3 ≤ start N ∧ start N ≤ (N:ℝ)/2 :=
  ⟨(start_strong hN).1,(start_strong hN).2.1.le,(start_strong hN).2.2⟩

theorem win_range {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    {a : ℕ} (ha : a ∈ window N) : (N:ℝ)/3 ≤ a ∧ (a:ℝ) ≤ N := by
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp ha
  exact ⟨(start_bounds hN).2.1.trans hs, by exact_mod_cast (Finset.mem_Icc.mp hi).2⟩

theorem win_lt {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    {a b : ℕ} (ha : a ∈ window N) (hb : b ∈ window N) : b < 3*a := by
  have hx := (start_strong hN).2.1.trans_le (Finset.mem_filter.mp ha).2
  have hy := (win_range hN hb).2
  exact_mod_cast (show (b:ℝ) < 3*a by linarith)

theorem main_subset {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) : main N ⊆ support N := by
  intro a ha
  obtain ⟨hi,hp,hx,_⟩ := Finset.mem_filter.mp ha
  have hh := start_bounds hN
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hi, by linarith [hh.2.2]⟩, ?_, ?_⟩
  · exact (isPrimePow_nat_iff a).mpr ⟨a,1,hp,by decide,pow_one _⟩
  · rw [hp.minFac_eq]
    have hn : (16:ℝ) ≤ N := by exact_mod_cast hh.1
    exact_mod_cast (show (2:ℝ) < a by linarith)

theorem support_good {N a : ℕ} (ha : a ∈ support N) : IsPrimePow a ∧ 2 < a.minFac :=
  (Finset.mem_filter.mp ha).2

theorem support_inj {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    Set.InjOn Nat.minFac (support N : Set ℕ) := by
  have lower {a b : ℕ} (ha : a ∈ support N) (hb : b ∈ support N)
      (he : a.minFac = b.minFac) : b ≤ a := by
    obtain ⟨k, _, ea⟩ := pp_power (support_good ha).1
    obtain ⟨l, _, eb⟩ := pp_power (support_good hb).1
    rw [← he] at eb
    have hp := (support_good ha).2
    by_cases h : l ≤ k
    · have hh := Nat.pow_le_pow_right (by omega : 0 < a.minFac) h
      rwa [eb,ea] at hh
    have hh : 3*a ≤ b := calc
      _ ≤ a.minFac * a := Nat.mul_le_mul_right a hp
      _ = a.minFac ^ (k+1) := by rw [pow_succ', ea]
      _ ≤ a.minFac ^ l := Nat.pow_le_pow_right (by omega) (by omega)
      _ = b := eb
    exact False.elim ((win_lt hN (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1).not_ge hh)
  intro a ha b hb he
  exact le_antisymm (lower hb ha he.symm) (lower ha hb he)

noncomputable def bad (N : ℕ) := (window N).filter (fun a => IsPrimePow a ∧ a.minFac = 2)

theorem bad_small {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    (bad N).card ≤ 2 := by
  classical
  rcases (bad N).eq_empty_or_nonempty with he | he
  · simp [he]
  let a := (bad N).min' he
  have ha : a ∈ bad N := Finset.min'_mem _ he
  obtain ⟨ha', hp, hf⟩ := Finset.mem_filter.mp ha
  obtain ⟨k, _, ea⟩ := pp_power hp
  rw [hf] at ea
  have hsub : bad N ⊆ {a, 2*a} := by
    intro b hb
    have hab : a ≤ b := Finset.min'_le _ _ hb
    obtain ⟨hb', hpb, hfb⟩ := Finset.mem_filter.mp hb
    obtain ⟨l, _, eb⟩ := pp_power hpb
    rw [hfb] at eb
    have lt := win_lt hN ha' hb'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hl : l ≤ k
    · left
      exact le_antisymm (eb ▸ ea ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hl) hab
    by_cases hl' : l = k+1
    · right
      rw [← eb, hl', pow_succ', ea]
    have hh : 4*a ≤ b := calc
      _ = 2^(k+2) := by rw [pow_add, ea]; ring
      _ ≤ 2^l := Nat.pow_le_pow_right (by decide) (by omega)
      _ = b := eb
    omega
  exact (Finset.card_le_card hsub).trans (by apply Finset.card_le_two)

end TriangleN05a

namespace TriangleN05a

theorem wave_size (t : ℝ) (a : ℕ) : ‖phase t a‖ = 1 := by
  rw [phase, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

theorem approximate (S : Finset ℕ)
    (hs : ∀ a ∈ S, IsPrimePow a ∧ 2 < a.minFac)
    (hinj : Set.InjOn Nat.minFac (S : Set ℕ)) (s : ℕ → ℝ)
    (hsign : ∀ a ∈ S, |s a| = 1) (L ε : ℝ) (he : 0 < ε) :
    ∃ T : ℝ, L ≤ T ∧ ∀ a ∈ S, ‖phase T a - (s a:ℂ)‖ ≤ ε := by
  classical
  let α := fun i : ↥S => Real.log (i.val : ℝ) / Real.log 2
  let θ := fun i : ↥S => if s i.val = 1 then (0:ℝ) else 1/2
  have hp : 0 < Real.pi := Real.pi_pos
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨q,z,hq,hz⟩ :=
    Conjectures.EmberEdisonNumberTheory.OeisErdos291KroneckerApproximation
      α θ (by convert logs_option S hs hinj using 1; funext j; cases j <;> rfl) (ε/(2*Real.pi)) (by positivity)
      ⌈L * Real.log 2 / (2*Real.pi)⌉₊
  let T := q * (2*Real.pi) / Real.log 2
  refine ⟨T, ?_, ?_⟩
  · apply (le_div_iff₀ hl).mpr
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hq.le)
  intro a ha
  let i : ↥S := ⟨a,ha⟩
  let x := (q * α i - z i - θ i) * (2*Real.pi)
  have hx : |x| ≤ ε := by
    dsimp only [x]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact ((lt_div_iff₀ (by positivity)).mp (hz i)).le
  have hθ : Complex.exp (Complex.I * (θ i : ℂ) * (2*Real.pi)) = (s a:ℂ) := by
    by_cases h : s a = 1
    · simp [θ,i,h]
    have ha' : s a = -1 := by
      have h' := hsign a ha
      rw [abs_eq (by norm_num)] at h'
      exact h'.resolve_left h
    have he' : θ i = 1/2 := ite_eq_right h
    rw [he', ha']
    push_cast
    rw [show Complex.I * (1/2) * (2*Real.pi) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have heq : phase T a = Complex.exp (Complex.I * (x : ℂ)) * (s a:ℂ) := by
    rw [phase, ← hθ, ← Complex.exp_add]
    conv => rhs; rw [← mul_one (Complex.exp _), ← Complex.exp_int_mul_two_pi_mul_I (z i),
      ← Complex.exp_add]
    congr 1
    dsimp only [x,T,α,i]
    push_cast
    ring
  rw [heq, ← sub_one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsign a ha, mul_one]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)).trans (by simpa using hx)

theorem shifted (rh : RiemannHypothesis) (S : Finset ℕ)
    (hs : ∀ a ∈ S, IsPrimePow a ∧ 2 < a.minFac)
    (hinj : Set.InjOn Nat.minFac (S : Set ℕ)) (s : ℕ → ℝ)
    (hsign : ∀ a ∈ S, |s a| = 1) (L ε : ℝ) (he : 0 < ε) :
    ∃ t h : ℝ, L ≤ t ∧ 0 ≤ h ∧ h ≤ 100 ∧
      riemannZeta ((1/2:ℂ)+Complex.I*(t:ℂ))=0 ∧
      ∀ a ∈ S, ‖phase t a - (s a:ℂ)*phase h a‖ ≤ ε := by
  obtain ⟨T,hT,hm⟩ := approximate S hs hinj s hsign (max L (Real.exp 20)) ε he
  obtain ⟨t,ht,ht',hz⟩ := TriangleZeroN05a.short_zeros rh ((le_max_right _ _).trans hT)
  refine ⟨t,t-T,((le_max_left _ _).trans hT).trans ht,sub_nonneg.mpr ht,by linarith,hz,?_⟩
  intro a ha
  have heq : phase t a = phase T a * phase (t-T) a := by
    unfold phase
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  rw [heq, ← sub_mul, norm_mul, wave_size, mul_one]
  exact hm a ha

end TriangleN05a

namespace TriangleN05a

theorem center_kernel {N : ℕ} (hN : 16 ≤ N) (hr : ∀ i∈main N, |ratio N i| ≤ 1/2)
    (A : ℕ → ℝ) : ∃ s : ℕ → ℝ, (∀ a, |s a|=1) ∧ ∀ h : ℝ, 0≤h → h≤100 →
      (∑ i∈main N, |A i|)/5 ≤ ‖∑ i∈main N, ((s i * A i : ℝ):ℂ)*kernel N h i‖ := by
  let s := fun a => if A a < 0 then (-1:ℝ) else 1
  have hs (a) : |s a| = 1 := by dsimp [s]; split <;> norm_num
  have ha (a) : s a * A a = |A a| := by
    dsimp [s]
    split
    · rename_i hn
      rw [neg_one_mul, abs_of_neg hn]
    · rename_i hn
      rw [one_mul, abs_of_nonneg (le_of_not_gt hn)]
  refine ⟨s,hs,?_⟩
  intro h hh hh'
  let c := (N:ℝ)*3/4
  have hn : (16:ℝ) ≤ N := by exact_mod_cast hN
  have hc : 0 < c := by dsimp [c]; linarith
  let u := Complex.exp (Complex.I * (h:ℂ) * Real.log c)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
  have hk (a) (hmem : a ∈ main N) : 1/5 ≤ (kernel N h a / u).re := by
    obtain ⟨_,_,hl,ht⟩ := Finset.mem_filter.mp hmem
    have hl' : c ≤ a := hl
    have hp := hc.trans_le hl'
    have hlg : Real.log a - Real.log c ≤ 1/750 := by
      rw [← Real.log_div hp.ne' hc.ne']
      have he : (a:ℝ) / c ≤ 751/750 := (div_le_iff₀ hc).mpr (by dsimp [c]; linarith)
      linarith [Real.log_le_sub_one_of_pos (div_pos hp hc)]
    let x := h * (Real.log a - Real.log c)
    have hx : |x| ≤ 2/15 := by
      dsimp only [x]
      rw [abs_of_nonneg (mul_nonneg hh (sub_nonneg.mpr (Real.log_le_log hc hl')))]
      exact (mul_le_mul hh' hlg (sub_nonneg.mpr (Real.log_le_log hc hl')) (by norm_num)).trans
        (by norm_num)
    have he : phase h a / u = Complex.exp (Complex.I * (x:ℂ)) := by
      dsimp only [u]
      rw [phase, ← Complex.exp_sub]
      dsimp [x]
      push_cast
      congr 1
      ring
    have hp' : ‖1 - phase h a / u‖ ≤ 2/15 := by
      rw [norm_sub_rev, he]
      exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x)).trans (by simpa using hx)
    have ha' := (Complex.re_le_norm _).trans hp'
    rw [Complex.sub_re, Complex.one_re] at ha'
    have hn' : ‖-((ratio N a:ℂ) * star (phase h a) / u)‖ ≤ 1/2 := by
      rw [norm_neg, norm_div, hu, div_one, norm_mul, norm_star, wave_size, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
      exact hr a hmem
    have hb := (Complex.re_le_norm _).trans hn'
    rw [Complex.neg_re] at hb
    rw [kernel, add_div, Complex.add_re]
    linarith
  set z := ∑ i∈main N, ((s i * A i : ℝ):ℂ)*kernel N h i
  have hle := Complex.re_le_norm (z / u)
  rw [norm_div, hu, div_one] at hle
  refine le_trans ?_ hle
  dsimp only [z]
  rw [Finset.sum_div, Finset.sum_div, Complex.re_sum]
  refine Finset.sum_le_sum (fun a hmem => ?_)
  rw [ha, mul_div_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact (show |A a|/5 = |A a| * (1/5) by ring).le.trans
    (mul_le_mul_of_nonneg_left (hk a hmem) (abs_nonneg _))

end TriangleN05a

namespace TriangleN05a
open ArithmeticFunction

theorem log_large {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) : 1000 ≤ Real.log (N:ℝ) :=
  (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hN)).mpr hN

theorem E_bound {N m : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (hm : m ≤ N) :
    |E m| ≤ 2*N*Real.log N := by
  have hl := log_large hN
  have hs (a : ℕ) (ha : a ∈ Finset.Icc 1 m) :
      |vonMangoldt a - 1| ≤ 2 * Real.log N := by
    obtain ⟨hn,hx⟩ := Finset.mem_Icc.mp ha
    have ha' : 0 < (a:ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
    have hb := (vonMangoldt_le_log (n := a)).trans
      (Real.log_le_log ha' (Nat.cast_le.mpr (hx.trans hm)))
    exact abs_le.mpr ⟨by linarith [vonMangoldt_nonneg (n := a)], by linarith⟩
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 m, |vonMangoldt a - 1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Finset.Icc 1 m, 2 * Real.log N := Finset.sum_le_sum hs
    _ = m * (2 * Real.log N) := by simp [Nat.card_Icc]
    _ ≤ N * (2 * Real.log N) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by linarith)
    _ = _ := by ring

theorem sqrt_ratio {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) :
    1 ≤ Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) ∧ Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) ≤ 2 := by
  obtain ⟨hx,hy⟩ := win_range hN ha
  have hn := (Real.exp_pos _).trans_le hN
  have hp : 0 < (a:ℝ) := by linarith
  have hs := Real.sqrt_pos.mpr hp
  refine ⟨(one_le_div hs).mpr (Real.sqrt_le_sqrt hy), (div_le_iff₀ hs).mpr ?_⟩
  nlinarith [Real.sq_sqrt hn.le, Real.sq_sqrt hp.le, Real.sqrt_nonneg (N:ℝ)]

theorem amp_bound {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) :
    |amp N a| ≤ 4*N*(Real.log N)^2 := by
  have hl := log_large hN
  have hn := (Real.exp_pos _).trans_le hN
  obtain ⟨hx,hy⟩ := win_range hN ha
  have hp : 0 < (a:ℝ) := by linarith
  have hv := (vonMangoldt_le_log (n := a)).trans (Real.log_le_log hp hy)
  have hs := sqrt_ratio hN ha
  have ht := (theta hN hx hy).2.2
  rw [amp, abs_mul, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
    abs_of_nonneg (show 0 ≤ Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) by linarith [hs.1])]
  have hx' : 0 < Real.log (N:ℝ) := by linarith
  calc
    _ ≤ Real.log N * (2*N*Real.log N) * 2 * 1 :=
      mul_le_mul (mul_le_mul (mul_le_mul hv (E_bound hN (Nat.sub_le N a))
        (abs_nonneg _) hx'.le) hs.2 (by positivity) (by positivity)) ht
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem main_mass {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ main N) :
    vonMangoldt a * |E (N-a)| ≤ 100 * Real.log N * |amp N a| := by
  have hl := log_large hN
  have hp : 0 < 100*Real.log (N:ℝ) := by linarith
  have hw := (Finset.mem_filter.mp (main_subset hN ha)).1
  have hs := sqrt_ratio hN hw
  obtain ⟨_,_,hx,hy⟩ := Finset.mem_filter.mp ha
  have ht := theta_main hN hx hy
  have hv := mul_nonneg (vonMangoldt_nonneg (n:=a)) (abs_nonneg (E (N-a)))
  rw [amp, abs_mul, abs_mul, abs_mul, abs_of_nonneg vonMangoldt_nonneg,
    abs_of_nonneg (show 0 ≤ Real.sqrt (N:ℝ) / Real.sqrt (a:ℝ) by linarith [hs.1])]
  calc
    _ = 100 * Real.log N *
        (vonMangoldt a * |E (N-a)| * 1 * (1 / (100 * Real.log N))) := by
          field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hs.1 hv) ht (by positivity)
        (mul_nonneg hv (by linarith [hs.1]))) hp.le

theorem main_amp_large {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (hb : (10:ℝ)^8 * N * (Real.log N)^4 ≤
      ∑ p ∈ main N, vonMangoldt p * |E (N-p)|) :
    (10:ℝ)^6 * N * (Real.log N)^3 ≤ ∑ p ∈ main N, |amp N p| := by
  have hl := log_large hN
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 100 * Real.log N)
  rw [show 100 * Real.log N * (10^6 * N * (Real.log N)^3) =
    10^8 * N * (Real.log N)^4 by ring, Finset.mul_sum]
  exact hb.trans (Finset.sum_le_sum (fun _ ha => main_mass hN ha))

end TriangleN05a

namespace TriangleN05a

theorem ratio_win {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) :
    |ratio N a| ≤ 1/2 :=
  (theta hN (win_range hN ha).1 (win_range hN ha).2).2.1

theorem kernel_bound {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N) (t : ℝ) :
    ‖kernel N t a‖ ≤ 2 := by
  unfold kernel
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_star, wave_size, mul_one, Complex.norm_real, Real.norm_eq_abs]
  linarith [ratio_win hN ha]

theorem kernel_error {N a : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : a ∈ window N)
    (t h s ε : ℝ) (he : ‖phase t a - (s:ℂ) * phase h a‖ ≤ ε) :
    ‖kernel N t a - (s:ℂ)*kernel N h a‖ ≤ 2*ε := by
  let z := phase t a - (s:ℂ)*phase h a
  have he' : ‖z‖ ≤ ε := he
  have h₀ : kernel N t a - (s:ℂ)*kernel N h a =
      z + (ratio N a:ℂ)*star z := by
    dsimp only [kernel,z]
    rw [star_sub,star_mul,Complex.star_def,Complex.conj_ofReal]
    ring
  rw [h₀]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
  linarith [mul_le_mul_of_nonneg_right (ratio_win hN ha) (norm_nonneg z), norm_nonneg z]

theorem total_restrict {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) (t : ℝ) :
    ‖∑ a ∈ support N, (amp N a : ℂ) * kernel N t a‖ ≤
      ‖total N t‖ + 4*(4*N*(Real.log N)^2) := by
  let w := fun a => (amp N a : ℂ) * kernel N t a
  have split : total N t = (∑ a ∈ support N, w a) + ∑ a ∈ bad N, w a := by
    have hd : Disjoint (support N) (bad N) := by
      refine Finset.disjoint_left.mpr ?_
      intro a ha hb
      exact (support_good ha).2.ne (Finset.mem_filter.mp hb).2.2.symm
    rw [← Finset.sum_union hd, total]
    symm
    apply Finset.sum_subset
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (fun h => (Finset.mem_filter.mp h).1)
        (fun h => (Finset.mem_filter.mp h).1)
    intro a ha hb
    have hv : ArithmeticFunction.vonMangoldt a = 0 := by
      apply ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      intro hp
      apply hb
      have hg := (Nat.minFac_prime hp.ne_one).two_le
      rcases hg.eq_or_lt with he | he
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha,hp,he.symm⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hp,he⟩)
    simp [w,amp,hv]
  have herr : ‖∑ a ∈ bad N, w a‖ ≤ 4*(4*N*(Real.log N)^2) := by
    calc
      _ ≤ ∑ a ∈ bad N, ‖w a‖ := norm_sum_le _ _
      _ ≤ ∑ _a ∈ bad N, (4*N*(Real.log N)^2)*2 := by
        apply Finset.sum_le_sum
        intro a ha
        have hw := (Finset.mem_filter.mp ha).1
        dsimp only [w]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (amp_bound hN hw) (kernel_bound hN hw t) (norm_nonneg _) (by positivity)
      _ = (↑(bad N).card : ℝ) * ((4*N*(Real.log N)^2)*2) := by simp
      _ ≤ (2:ℝ) * ((4*N*(Real.log N)^2)*2) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast bad_small hN) (by positivity)
      _ = _ := by ring
  change ‖∑ a ∈ support N, w a‖ ≤ _
  rw [show (∑ a ∈ support N, w a) = total N t - ∑ a ∈ bad N, w a by rw [split, add_sub_cancel_right]]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl herr)

theorem shifted_error {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (t h ε : ℝ) (s : ℕ → ℝ)
    (he : ∀ a ∈ support N, ‖phase t a - (s a:ℂ)*phase h a‖ ≤ ε) :
    ‖∑ a ∈ support N, ((s a * amp N a : ℝ):ℂ) * kernel N h a‖ ≤
      ‖total N t‖ + 4*(4*N*(Real.log N)^2) + (∑ a ∈ support N, |amp N a|)*(2*ε) := by
  let A := ∑ a ∈ support N, (amp N a:ℂ)*kernel N t a
  let B := ∑ a ∈ support N, ((s a * amp N a : ℝ):ℂ)*kernel N h a
  have herr : ‖A-B‖ ≤ (∑ a ∈ support N, |amp N a|)*(2*ε) := by
    dsimp only [A,B]
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
    rw [Complex.ofReal_mul, mul_comm (s a:ℂ), mul_assoc, ← mul_sub,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (kernel_error hN (Finset.mem_filter.mp ha).1 t h _ _ (he a ha)) (abs_nonneg _)
  change ‖B‖ ≤ _
  calc
    _ = ‖A-(A-B)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (total_restrict hN t) herr)

end TriangleN05a

namespace TriangleN05a

private theorem choose_step {M t a : ℝ} (ht : |t| ≤ M) (ha : |a| ≤ M) :
    ∃ e : ℝ, |e| = 1 ∧ |e*a+t| ≤ M := by
  rw [abs_le] at ht ha
  rcases le_total 0 a with h₁ | h₁ <;> rcases le_total 0 t with h₂ | h₂
  · exact ⟨-1, by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨1, by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨1, by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨-1, by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem greedy_anchor (S : Finset ℕ) (A : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hA : ∀ a ∈ S, |A a| ≤ M) :
    ∃ s : ℕ → ℝ, (∀ a, |s a| = 1) ∧ |∑ i ∈ S, s i * A i| ≤ M ∧
      ∀ (w : ℕ → ℂ) (V : ℕ → ℝ) (D : ℝ) (z : ℂ),
        0 ≤ D → (∀ i ∈ S, 0 ≤ V i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≤ j → ‖w j - w i‖ ≤ V j - V i) →
        (∀ i ∈ S, ‖z - w i‖ ≤ D - V i) →
        ‖(∑ i ∈ S, ((s i * A i : ℝ) : ℂ) * w i) -
          ((∑ i ∈ S, s i * A i : ℝ) : ℂ) * z‖ ≤ M * D := by
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨fun _ => 1, by simp, by simpa using hM, ?_⟩
    intro w V D z hD _ _ _
    simpa using mul_nonneg hM hD
  | insert a S hmax ih =>
    have hsa : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
    have sub : ∀ i ∈ S, i ∈ insert a S := fun _ hi => Finset.mem_insert_of_mem hi
    have ha : a ∈ insert a S := Finset.mem_insert_self _ _
    obtain ⟨s, hs, ht, hsum⟩ := ih (fun i hi => hA i (sub i hi))
    obtain ⟨e, he, het⟩ := choose_step ht (hA _ ha)
    let u := fun i => if i = a then e else s i
    have hstep : ∀ i ∈ S, u i = s i :=
      fun i hi => ite_eq_right (ne_of_lt (hmax i hi))
    have hsplit : (∑ i ∈ insert a S, u i * A i) = e * A a + ∑ i ∈ S, s i * A i := by
      rw [Finset.sum_insert hsa, show u a = e from ite_eq_left rfl]
      exact congrArg (e*A a + ·)
        (Finset.sum_congr rfl fun i hi => by rw [hstep i hi])
    refine ⟨u, fun i => ?_, hsplit ▸ het, ?_⟩
    · dsimp only [u]
      split
      · exact he
      · exact hs _
    intro w V D z _ hV hw hzw
    have hp := hsum w V (V a) (w a) (hV a ha)
      (fun i hi => hV i (sub i hi))
      (fun i hi j hj => hw i (sub i hi) j (sub j hj))
      (fun i hi => hw i (sub i hi) a ha (hmax i hi).le)
    have hsplit' : (∑ i ∈ S, ((u i * A i : ℝ) : ℂ) * w i) =
        ∑ i ∈ S, ((s i * A i : ℝ) : ℂ) * w i :=
      Finset.sum_congr rfl fun i hi => by rw [hstep i hi]
    rw [hsplit, Finset.sum_insert hsa, hsplit', show u a = e from ite_eq_left rfl]
    let T := ∑ i ∈ S, s i * A i
    let W := ∑ i ∈ S, ((s i * A i : ℝ) : ℂ) * w i
    have hid : (↑(e * A a) : ℂ) * w a + W - ↑(e * A a + T) * z =
        (W - (T : ℂ) * w a) + ↑(e * A a + T) * (w a - z) := by
      rw [Complex.ofReal_add]
      ring
    change ‖(↑(e * A a) : ℂ) * w a + W - ↑(e * A a + T) * z‖ ≤ _
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (w a)]
    exact (add_le_add hp (mul_le_mul het (hzw a ha) (norm_nonneg _) hM)).trans
      (by linarith)

theorem greedy (S : Finset ℕ) (A : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ a ∈ S, |A a| ≤ M) :
    ∃ s : ℕ → ℝ, (∀ a, |s a| = 1) ∧
      ∀ (w : ℕ → ℂ) (V : ℕ → ℝ) (D : ℝ), 0 ≤ D → (∀ i ∈ S, ‖w i‖ ≤ 1) →
        (∀ i ∈ S, 0 ≤ V i ∧ V i ≤ D) →
        (∀ i ∈ S, ∀ j ∈ S, i ≤ j → ‖w j - w i‖ ≤ V j - V i) →
        ‖∑ i ∈ S, ((s i * A i : ℝ) : ℂ) * w i‖ ≤ M * (1+D) := by
  obtain ⟨s, hs, _, hsum⟩ := greedy_anchor S A M hM hA
  refine ⟨s, hs, ?_⟩
  intro w V D hD hw hV hdiff
  have hb := hsum w V (1+D) 0 (by linarith) (fun i hi => (hV i hi).1) hdiff
    (fun i hi => by rw [zero_sub, norm_neg]; linarith [(hV i hi).2, hw i hi])
  simpa using hb


private theorem phase_unit (t : ℝ) (a : ℕ) : ‖phase t a‖ = 1 := by
  rw [phase, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

private theorem phase_lip {a b : ℕ} {h : ℝ}
    (ha : 0 < (a:ℝ)) (hab : a ≤ b) (hh : 0 ≤ h) (hh' : h ≤ 100) :
    ‖phase h b - phase h a‖ ≤ 100 * (Real.log b - Real.log a) := by
  let x := h * (Real.log b - Real.log a)
  have hx : 0 ≤ Real.log (b : ℝ) - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log ha (by exact_mod_cast hab))
  have hid : phase h b - phase h a =
      (Complex.exp (Complex.I * (x:ℂ)) - 1) * phase h a := by
    rw [sub_mul, one_mul, phase, phase, ← Complex.exp_add]
    dsimp [x]
    push_cast
    congr 2
    ring
  rw [hid, norm_mul, phase_unit, mul_one]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hh hx)]
  exact mul_le_mul_of_nonneg_right hh' hx

theorem greedy_kernel {N : ℕ} (hN : 16 ≤ N) (S : Finset ℕ)
    (hw : ∀ a ∈ S, N / (3:ℝ) ≤ a ∧ (a:ℝ) ≤ N)
    (hr : ∀ a ∈ S, |ratio N a| ≤ 1/2)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a ≤ b → ratio N a ≤ ratio N b)
    (A : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hA : ∀ a ∈ S, |A a| ≤ M) :
    ∃ s : ℕ → ℝ, (∀ a, |s a| = 1) ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 100 →
      ‖∑ i ∈ S, ((s i * A i : ℝ) : ℂ) * kernel N h i‖ ≤ 405 * M := by
  have hN' : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN3 : (0:ℝ) < N / (3:ℝ) := by positivity
  have hpos : ∀ i ∈ S, 0 < (i:ℝ) := fun i hi => hN3.trans_le (hw i hi).1
  let V := fun i : ℕ => 100 * (Real.log i - Real.log ((N:ℝ)/3))
  have hV : ∀ i ∈ S, 0 ≤ V i ∧ V i ≤ 200 := by
    intro i hi
    constructor
    · exact mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.log_le_log hN3 (hw i hi).1))
    · dsimp only [V]
      rw [Real.log_div hN'.ne' (by norm_num)]
      linarith [Real.log_le_log (hpos i hi) (hw i hi).2,
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  obtain ⟨s, hs, hsum⟩ := greedy S A M hM hA
  refine ⟨s, hs, ?_⟩
  intro h hh hh'
  have hdiff : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → ‖phase h j - phase h i‖ ≤ V j - V i := by
    intro i hi j _ hij
    exact (phase_lip (hpos i hi) hij hh hh').trans (by dsimp [V]; linarith)
  have hp := hsum (phase h) V 200 (by norm_num)
    (fun i _ => (phase_unit h i).le) hV hdiff
  let w := fun i : ℕ => (ratio N i : ℂ) * star (phase h i)
  have hw' : ∀ i ∈ S, ‖w i‖ ≤ 1 := by
    intro i hi
    dsimp only [w]
    rw [norm_mul, norm_star, phase_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (hr i hi).trans (by norm_num)
  have hn := hsum w (fun i => V i + ratio N i + 1) 202 (by norm_num) hw'
    (fun i hi => by
      rcases abs_le.mp (hr i hi) with ⟨h₁, h₂⟩
      constructor <;> linarith [(hV i hi).1, (hV i hi).2]) (by
        intro i hi j hj hij
        have eq : w j - w i =
            ((ratio N j : ℂ) - (ratio N i : ℂ)) * star (phase h j) +
              (ratio N i : ℂ) * star (phase h j - phase h i) := by
          dsimp only [w]
          rw [star_sub]
          ring
        rw [eq]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_star, norm_star, phase_unit, mul_one,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hm i hi j hj hij)), Complex.norm_real,
          Real.norm_eq_abs]
        linarith [hdiff i hi j hj hij, mul_le_mul_of_nonneg_right
          ((hr i hi).trans (by norm_num : (1:ℝ)/2 ≤ 1)) (norm_nonneg (phase h j - phase h i))])
  simp only [kernel, mul_add, Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add hp hn).trans (by linarith))

end TriangleN05a

namespace TriangleN05a

open Finset

noncomputable def singleZ (t m y : ℝ) : ℂ :=
  (m:ℂ) * Complex.exp (Complex.I * (t:ℂ) * (Real.log y:ℂ))

noncomputable def basePhase (N : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((-2 * t : ℝ):ℂ) * (Real.log ((N:ℝ)/2):ℂ))

noncomputable def singleX (N : ℕ) (t m : ℝ) : ℂ :=
  2 * ∑ a ∈ window N, (ArithmeticFunction.vonMangoldt a : ℂ) *
    ((-(1 / (Real.sqrt (a:ℝ) : ℂ))) *
      ((aM N a (-2):ℂ) * singleZ t m ((a:ℝ) * Real.rpow ((N:ℝ)/2) (-2:ℝ)) +
       (aM N a 2:ℂ) * star (singleZ t m ((a:ℝ) * Real.rpow ((N:ℝ)/2) (2:ℝ)))) -
      (1/((a:ℝ):ℂ)) * ((aM N a (-2) + aM N a 2:ℝ):ℂ) * ((m:ℂ)^2 * basePhase N t)) *
    (E (N-a):ℂ)

private theorem exp_shift {N a : ℕ} (hN : 0 < (N:ℝ)) (ha : 0 < (a:ℝ))
    (t r : ℝ) :
    Complex.exp (Complex.I * (t:ℂ) * (Real.log ((a:ℝ) * Real.rpow ((N:ℝ)/2) r):ℂ)) =
      phase t a * Complex.exp (Complex.I * ((r*t:ℝ):ℂ) * (Real.log ((N:ℝ)/2):ℂ)) := by
  have hd : 0 < (N:ℝ)/2 := by positivity
  change Complex.exp (Complex.I * (t:ℂ) * (Real.log ((a:ℝ) * (((N:ℝ)/2) ^ r)):ℂ)) = _
  rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hd r).ne', Real.log_rpow hd]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  unfold phase
  rw [mul_add, Complex.exp_add, show Complex.I * (t:ℂ) *
      ((r:ℂ) * (Real.log ((N:ℝ)/2):ℂ)) =
        Complex.I * ((r:ℂ)*(t:ℂ)) * (Real.log ((N:ℝ)/2):ℂ) by ring]

private theorem star_positive_shift (N : ℕ) (t : ℝ) :
    star (Complex.exp (Complex.I * ((2*t:ℝ):ℂ) * (Real.log ((N:ℝ)/2):ℂ))) = basePhase N t := by
  rw [Complex.star_def, ← Complex.exp_conj, basePhase]
  push_cast
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring_nf

private theorem basePhase_norm (N : ℕ) (t : ℝ) : ‖basePhase N t‖ = 1 := by
  rw [basePhase, show Complex.I * ((-2*t:ℝ):ℂ) * (Real.log ((N:ℝ)/2):ℂ) =
      ((-2*t*Real.log ((N:ℝ)/2):ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem weighted_difference {N a : ℕ} (t m : ℝ)
    (hN : Real.exp 1000 ≤ (N:ℝ)) (ha : 0 < (a:ℝ))
    (ha0 : (N:ℝ)/3 ≤ (a:ℝ)) (ha1 : (a:ℝ) ≤ N) :
    let w (m : ℝ) : ℂ := (ArithmeticFunction.vonMangoldt a : ℂ) *
      ((-(1 / (Real.sqrt (a:ℝ) : ℂ))) *
        ((aM N a (-2):ℂ) * singleZ t m ((a:ℝ) * Real.rpow ((N:ℝ)/2) (-2:ℝ)) +
         (aM N a 2:ℂ) * star (singleZ t m ((a:ℝ) * Real.rpow ((N:ℝ)/2) (2:ℝ)))) -
        (1/((a:ℝ):ℂ)) * ((aM N a (-2) + aM N a 2:ℝ):ℂ) * ((m:ℂ)^2 * basePhase N t)) *
      (E (N-a):ℂ)
    w m - 4 * w (m/2) =
      (m:ℂ) / (Real.sqrt (N:ℝ):ℂ) * basePhase N t *
        ((amp N a:ℂ) * kernel N t a) := by
  dsimp only
  have hn : 0 < (N:ℝ) := (Real.exp_pos 1000).trans_le hN
  have hn' : (Real.sqrt (N:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hn).ne'
  have hm := (theta hN ha0 ha1).1
  have hm' : (aM N a 2:ℂ) = (ratio N a:ℂ) * (aM N a (-2):ℂ) := by exact_mod_cast hm
  have ep := exp_shift hn ha t 2
  have en : Complex.exp (Complex.I * (t:ℂ) *
      (Real.log ((a:ℝ) * Real.rpow ((N:ℝ)/2) (-2:ℝ)):ℂ)) = phase t a * basePhase N t :=
    exp_shift hn ha t (-2)
  have star_real (u : ℝ) : star (u:ℂ) = (u:ℂ) := by simp
  simp only [singleZ, en, ep, star_mul, star_real, star_positive_shift, hm']
  simp only [amp, kernel, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hn']
  ring

theorem singleX_cancel {N : ℕ} (t m : ℝ) (hN : Real.exp 1000 ≤ (N:ℝ))
    (hstart : (N:ℝ)/3 ≤ start N) :
    singleX N t m - 4 * singleX N t (m/2) =
      2 * ((m:ℂ) / (Real.sqrt (N:ℝ):ℂ)) * basePhase N t * total N t := by
  unfold singleX total
  rw [show ∀ (x y : ℂ), 2*x-4*(2*y)=2*(x-4*y) by intros; ring]
  simp only [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_filter.mp ha
  have ha₀ := (mem_Icc.mp ha'.1).1
  have ha₁ : (a:ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp ha'.1).2
  have hap : (0:ℝ) < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hw := weighted_difference t m hN hap (hstart.trans ha'.2) ha₁
  dsimp only at hw
  linear_combination 2 * hw

theorem singleX_cancel_norm {N : ℕ} (t : ℝ) (hN : Real.exp 1000 ≤ (N:ℝ))
    (hstart : (N:ℝ)/3 ≤ start N) :
    ‖singleX N t (Real.sqrt (N:ℝ)/16) -
      4 * singleX N t ((Real.sqrt (N:ℝ)/16)/2)‖ = ‖total N t‖ / 8 := by
  rw [singleX_cancel t _ hN hstart]
  have hn : 0 < (N:ℝ) := (Real.exp_pos 1000).trans_le hN
  have hn' : (Real.sqrt (N:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hn).ne'
  rw [show 2 * (((Real.sqrt (N:ℝ)/16:ℝ):ℂ)/(Real.sqrt (N:ℝ):ℂ)) = 1/8 by
    push_cast
    field_simp [hn']; norm_num]
  rw [norm_mul, norm_mul, basePhase_norm, mul_one]
  norm_num
  ring

end TriangleN05a

namespace TriangleN05a

open Filter Finset

noncomputable def Target : Prop :=
RiemannHypothesis →
  ∀ (Nseq : ℕ → ℕ) (nseq : ℕ → ℕ) (γseq mseq : ∀ j : ℕ, Fin (nseq j) → ℝ),
    Filter.Tendsto Nseq Filter.atTop Filter.atTop →
    (∀ j : ℕ, 16 ≤ Nseq j) →
    (∀ j : ℕ, ∀ idx : Fin (nseq j), 0 ≤ mseq j idx ∧
      Real.rpow (Nseq j : ℝ) (1 / 4 : ℝ) < γseq j idx ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γseq j idx : ℂ)) = 0) →
    (∀ j : ℕ,
      let x0 : ℝ := ((Nseq j : ℝ) / 2) * (1 - Real.rpow (Nseq j : ℝ) (-1 / 10 : ℝ))
      (∑ idx : Fin (nseq j), mseq j idx) ≤ Real.sqrt x0 / 4) →
    let E : ℕ → ℝ := fun n => ∑ b ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt b - 1)
    let Xterm : ℕ → ℂ := fun j =>
      let N : ℕ := Nseq j
      let Nr : ℝ := (N : ℝ)
      let x0 : ℝ := (Nr / 2) * (1 - Real.rpow Nr (-1 / 10 : ℝ))
      let δgrid : ℝ := 2 * Real.pi / Real.log (Nr / 2)
      let Z : ℝ → ℂ := fun y =>
        ∑ idx : Fin (nseq j), (mseq j idx : ℂ) *
          Complex.exp (Complex.I * (γseq j idx : ℂ) * (Real.log y : ℂ))
      let aM : ℝ → ℤ → ℝ := fun a r =>
        let θ : ℝ := δgrid * Real.log a
        if θ + 2 * Real.pi * (r : ℝ) = 0 then 1
        else Real.sin ((θ + 2 * Real.pi * (r : ℝ)) / 2) / ((θ + 2 * Real.pi * (r : ℝ)) / 2)
      let δhat2 : ℕ → ℂ := fun a =>
        let ar : ℝ := (a : ℝ)
        (-(1 / (Real.sqrt ar : ℂ))) *
          ((aM ar (-2) : ℂ) * Z (ar * Real.rpow (Nr / 2) (-2 : ℝ)) +
           (aM ar 2 : ℂ) * star (Z (ar * Real.rpow (Nr / 2) (2 : ℝ)))) -
        (1 / (ar : ℂ)) * (((aM ar (-2) + aM ar 2 : ℝ) : ℂ)) *
          (∑ idx : Fin (nseq j), ((mseq j idx : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((-2 * γseq j idx : ℝ) : ℂ) * (Real.log (Nr / 2) : ℂ)))
      2 * ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
        (ArithmeticFunction.vonMangoldt a : ℂ) * δhat2 a * (E (N - a) : ℂ)
    Filter.Tendsto
      (fun j : ℕ => ‖Xterm j‖ / ((Nseq j : ℝ) * (Real.log (Nseq j : ℝ)) ^ 3))
      Filter.atTop (nhds 0)

theorem refute_total_from_start (rh : RiemannHypothesis)
    (start_bounds : ∀ {N : ℕ}, Real.exp 1000 ≤ (N:ℝ) →
      16 ≤ N ∧ (N:ℝ)/3 ≤ start N ∧ start N ≤ (N:ℝ)/2)
    (hc : ∀ L : ℕ, ∃ (N : ℕ) (t : ℝ), L ≤ N ∧ Real.exp 1000 ≤ (N:ℝ) ∧
      Real.rpow (N:ℝ) (1/4) < t ∧ riemannZeta ((1/2:ℂ)+Complex.I*(t:ℂ))=0 ∧
      40*N*(Real.log N)^3 ≤ ‖total N t‖) : ¬ Target := by
  classical
  intro hP
  have hBase := hP rh
  choose N t hNj hExp ht hζ hlarge using hc
  let m (j : ℕ) : ℝ := Real.sqrt (N j : ℝ)/16
  have hNlim : Tendsto N atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop b).mono fun _ hj => hj.trans (hNj _)
  have h16 (j : ℕ) : 16 ≤ N j := (start_bounds (hExp j)).1
  have hm (j : ℕ) : 0 ≤ m j := by dsimp [m]; positivity
  have hmass (j : ℕ) : m j ≤ Real.sqrt (start (N j))/4 := by
    have hstart := (start_bounds (hExp j)).2.1
    have hle : (N j:ℝ) ≤ 16*start (N j) := by
      have hn : 0 ≤ (N j:ℝ) := by positivity
      linarith
    have hs := Real.sqrt_le_sqrt hle
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num] at hs
    dsimp [m]
    linarith
  have hlim (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j ∧ g j ≤ Real.sqrt (start (N j))/4) :
      Tendsto (fun j => ‖singleX (N j) (t j) (g j)‖ /
        ((N j : ℝ) * (Real.log (N j : ℝ))^3)) atTop (nhds 0) := by
    have hs :=
      hBase N (fun _ => 1) (fun j _ => t j) (fun j _ => g j) hNlim h16
        (fun j _ => ⟨(hg j).1, ht j, hζ j⟩)
        (fun j => by simpa only [Fin.sum_univ_one, start] using (hg j).2)
    convert hs using 1
    funext j
    simp only [singleX, singleZ, basePhase, window, E, aM, angle, start, Fin.sum_univ_one]
    congr 1
  have h₁ := hlim m (fun j => ⟨hm j, hmass j⟩)
  have h₂ := hlim (fun j => m j/2) (fun j => ⟨by positivity, by linarith [hmass j, hm j]⟩)
  have h₁' := (tendsto_order.1 h₁).2 1 zero_lt_one
  have h₂' := (tendsto_order.1 h₂).2 1 zero_lt_one
  obtain ⟨j, hj₁, hj₂⟩ := (h₁'.and h₂').exists
  have hNp : 0 < (N j : ℝ) := (Real.exp_pos 1000).trans_le (hExp j)
  have hln : 0 < Real.log (N j : ℝ) :=
    (show (0:ℝ) < 1000 by norm_num).trans_le ((Real.le_log_iff_exp_le hNp).mpr (hExp j))
  let d : ℝ := (N j:ℝ) * Real.log (N j:ℝ)^3
  have hd : 0 < d := by dsimp [d]; positivity
  have hh₁ : ‖singleX (N j) (t j) (m j)‖ < d := by
    simpa only [one_mul] using (div_lt_iff₀ hd).mp hj₁
  have hh₂ : ‖singleX (N j) (t j) (m j/2)‖ < d := by
    simpa only [one_mul] using (div_lt_iff₀ hd).mp hj₂
  have ht' := norm_sub_le (singleX (N j) (t j) (m j))
    (4 * singleX (N j) (t j) (m j/2))
  rw [singleX_cancel_norm (t j) (hExp j) (start_bounds (hExp j)).2.1,
    norm_mul, show ‖(4:ℂ)‖ = 4 by norm_num] at ht'
  have hbig : 40*d ≤ ‖total (N j) (t j)‖ := by
    dsimp [d]
    simpa only [mul_assoc] using hlarge j
  linarith


private theorem terminal_start_bounds {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    16 ≤ N ∧ (N:ℝ)/3 ≤ start N ∧ start N ≤ (N:ℝ)/2 := by
  have hn : 0 < (N:ℝ) := (Real.exp_pos 1000).trans_le hN
  have hlog := (Real.le_log_iff_exp_le hn).mpr hN
  have hsmall : Real.rpow (N:ℝ) (-1/10 : ℝ) ≤ 1/3 := by
    change (N:ℝ) ^ (-1/10 : ℝ) ≤ 1/3
    rw [Real.rpow_def_of_pos hn]
    have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    have hneg : -(2:ℝ) ≤ Real.log (1/3) := by
      rw [Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0), Real.log_one]
      linarith
    calc
      _ ≤ Real.exp (Real.log (1/3)) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := Real.exp_log (by norm_num)
  refine ⟨by exact_mod_cast (show (16:ℝ) ≤ N by linarith [Real.add_one_le_exp 1000]), ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left
      (show (2:ℝ)/3 ≤ 1 - Real.rpow (N:ℝ) (-1/10 : ℝ) by linarith) (show 0 ≤ (N:ℝ)/2 by positivity)
    unfold start
    linarith
  · unfold start
    have h := mul_le_mul_of_nonneg_left
      (show 1 - Real.rpow (N:ℝ) (-1/10 : ℝ) ≤ 1 from sub_le_self _ (Real.rpow_nonneg hn.le _))
      (show 0 ≤ (N:ℝ)/2 by positivity)
    simpa only [mul_one] using h

theorem refute_total (rh : RiemannHypothesis)
    (hc : ∀ L : ℕ, ∃ (N : ℕ) (t : ℝ), L ≤ N ∧ Real.exp 1000 ≤ (N:ℝ) ∧
      Real.rpow (N:ℝ) (1/4) < t ∧ riemannZeta ((1/2:ℂ)+Complex.I*(t:ℂ))=0 ∧
      40*N*(Real.log N)^3 ≤ ‖total N t‖) : ¬ Target :=
  refute_total_from_start rh terminal_start_bounds hc

end TriangleN05a

namespace TriangleN05a

theorem viable_signs {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ)) :
    ∃ s : ℕ → ℝ, (∀ a ∈ support N, |s a|=1) ∧ ∀ h : ℝ, 0≤h → h≤100 →
      (∑ a ∈ main N, |amp N a|)/5 ≤
        ‖∑ a ∈ support N, ((s a * amp N a:ℝ):ℂ)*kernel N h a‖ +
        405*(4*N*(Real.log N)^2) := by
  let S := support N \ main N
  have han : ∀ a ∈ S, a ∈ window N :=
    fun _ ha => (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).1
  have hw := fun a ha => win_range hN (han a ha)
  have hm : ∀ a ∈ S, ∀ b ∈ S, a≤b → ratio N a ≤ ratio N b :=
    fun a ha b hb hab => theta_mono hN (hw a ha).1 (Nat.cast_le.mpr hab) (hw b hb).2
  obtain ⟨v,hv,hrest⟩ := greedy_kernel (start_bounds hN).1 S hw
    (fun a ha => ratio_win hN (han a ha)) hm (amp N) (4*N*(Real.log N)^2)
    (by positivity) (fun a ha => amp_bound hN (han a ha))
  obtain ⟨u,hu,hcenter⟩ := center_kernel (start_bounds hN).1
    (fun _ ha => ratio_win hN (Finset.mem_filter.mp (main_subset hN ha)).1) (amp N)
  let s := fun a => if a ∈ main N then u a else v a
  refine ⟨s,fun a _ => ?_,?_⟩
  · dsimp only [s]
    split
    · exact hu _
    · exact hv _
  intro h hh hh'
  let f := fun a => ((s a * amp N a:ℝ):ℂ)*kernel N h a
  have hb : ‖∑ a ∈ S, f a‖ ≤ 405*(4*N*(Real.log N)^2) := by
    have he : ∑ a ∈ S, f a = ∑ a ∈ S, ((v a * amp N a:ℝ):ℂ)*kernel N h a :=
      Finset.sum_congr rfl fun a ha => by simp only [f,s,ite_eq_right (Finset.mem_sdiff.mp ha).2]
    rw [he]
    exact hrest h hh hh'
  have hc : (∑ a ∈ main N, |amp N a|)/5 ≤ ‖∑ a ∈ main N, f a‖ := by
    have he : ∑ a ∈ main N, f a = ∑ a ∈ main N, ((u a * amp N a:ℝ):ℂ)*kernel N h a :=
      Finset.sum_congr rfl fun a ha => by simp only [f,s,ite_eq_left ha]
    rw [he]
    exact hcenter h hh hh'
  have he : (∑ a ∈ main N, f a) = (∑ a ∈ support N, f a) - ∑ a ∈ S, f a :=
    eq_sub_of_add_eq' (Finset.sum_sdiff (main_subset hN))
  rw [he] at hc
  exact hc.trans ((norm_sub_le _ _).trans (add_le_add le_rfl hb))

theorem large_zero (rh : RiemannHypothesis) {N : ℕ} (hN : Real.exp 1000 ≤ (N:ℝ))
    (hb : (10:ℝ)^8 * N * (Real.log N)^4 ≤
      ∑ p ∈ main N, ArithmeticFunction.vonMangoldt p * |E (N-p)|) :
    ∃ t : ℝ, Real.rpow (N:ℝ) (1/4) < t ∧ riemannZeta ((1/2:ℂ)+Complex.I*(t:ℂ))=0 ∧
      40*N*(Real.log N)^3 ≤ ‖total N t‖ := by
  obtain ⟨s,hs,hstage⟩ := viable_signs hN
  let m := ∑ a ∈ support N, |amp N a|
  have hm : 0 ≤ m := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let ε := 1/(m+1)
  have he : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨t,h,ht,hh,hh',hz,hphase⟩ := shifted rh (support N) (fun _ => support_good)
    (support_inj hN) s hs (Real.rpow (N:ℝ) (1/4)+1) ε he
  refine ⟨t, by linarith,hz,?_⟩
  have hbig := main_amp_large hN hb
  have h₀ := hstage h hh hh'
  have h₁ := shifted_error hN t h ε s hphase
  have h₂ : (∑ a ∈ support N, |amp N a|)*(2*ε) ≤ 2 := by
    change m * (2 * (1 / (m+1))) ≤ 2
    have hp : 0 < m+1 := by positivity
    field_simp
    linarith
  have hn : (16:ℝ) ≤ N := by exact_mod_cast (start_bounds hN).1
  have hl := log_large hN
  have hc : 1 ≤ Real.log N := by linarith
  have hm₁ : 1 ≤ (N:ℝ)*(Real.log N)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hc)
  have hm₂ : (N:ℝ)*(Real.log N)^2 ≤ N*(Real.log N)^3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc (by decide : 2 ≤ 3)) (by positivity)
  linarith only [hbig,h₀,h₁,h₂,hm₁,hm₂]

theorem refute_of_large (rh : RiemannHypothesis)
    (large : ∀ B : ℝ, 0 < B → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧ B*N*(Real.log N)^4 ≤
      ∑ p ∈ main N, ArithmeticFunction.vonMangoldt p * |E (N-p)|) :
    ¬ Target := by
  apply refute_total rh
  intro L
  obtain ⟨N,hN,hb⟩ := large (10^8) (by norm_num) (max L ⌈Real.exp 1000⌉₊)
  have hn := (Nat.le_ceil (Real.exp 1000)).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  obtain ⟨t,ht,hz,hh⟩ := large_zero rh hn hb
  exact ⟨N,t,(le_max_left _ _).trans hN,hn,ht,hz,hh⟩

end TriangleN05a

namespace TriangleN05a

open Finset Filter Topology

private noncomputable def block (m : ℕ) : Finset ℕ :=
  Nat.primesLE ⌊301/100 * (m:ℝ)⌋₊ \ Nat.primesLE ⌊3 * (m:ℝ)⌋₊

private theorem block_large :
    ∀ᶠ m : ℕ in atTop, (m:ℝ) / 200 ≤ ∑ p ∈ block m, Real.log p := by
  have hpnt (c : ℝ) (hc : 0 < c) :
      Tendsto (fun m : ℕ => Chebyshev.theta (c * m) / (c * m)) atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  filter_upwards [(hpnt (301/100) (by norm_num)).eventually_const_lt
    (by norm_num : (9999 / 10000 : ℝ) < 1),
    (hpnt 3 (by norm_num)).eventually_lt_const (by norm_num : (1:ℝ) < 10001/10000),
    eventually_gt_atTop 0] with m hu hl hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : Nat.primesLE ⌊3 * (m:ℝ)⌋₊ ⊆ Nat.primesLE ⌊301/100 * (m:ℝ)⌋₊ :=
    Nat.primesLE_mono (Nat.floor_mono (by linarith : 3 * (m:ℝ) ≤ 301/100 * (m:ℝ)))
  have hc : (∑ p ∈ block m, Real.log p) =
      Chebyshev.theta (301/100 * m) - Chebyshev.theta (3 * m) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    exact eq_sub_of_add_eq (sum_sdiff hs)
  rw [hc]
  have hlu := (lt_div_iff₀ (by positivity : 0 < 301/100 * (m:ℝ))).mp hu
  have hll := (div_lt_iff₀ (by positivity : 0 < 3 * (m:ℝ))).mp hl
  linarith

private theorem block_mem {m p : ℕ} (hp : p ∈ block m) :
    p ∈ main (m+p) ∧ (↑(m+p) : ℝ) ≤ 5 * m := by
  obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
  obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp1
  have hlt : 3 * (m:ℝ) < p :=
    Nat.lt_of_floor_lt (lt_of_not_ge (fun h => hp2 (Nat.mem_primesLE.mpr ⟨h, hprime⟩)))
  have hhi : (p:ℝ) ≤ 301/100 * m :=
    (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
  have hm : (0:ℝ) ≤ m := by positivity
  constructor
  · refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, by omega⟩, hprime, ?_, ?_⟩ <;>
      push_cast <;> linarith
  · push_cast
    linarith

private noncomputable def avTerm (x : ℕ × ℕ) : ℝ :=
  if x.2 ∈ main x.1 then
    ArithmeticFunction.vonMangoldt x.2 * |E (x.1 - x.2)| / (x.1 : ℝ) ^ (9/4:ℝ)
  else 0

private theorem avTerm_pos : 0 ≤ avTerm := by
  intro x
  change 0 ≤ avTerm x
  unfold avTerm
  split
  · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
      (by positivity)
  · exact le_rfl

private theorem avTerm_summable {B : ℝ} (hB : 0 < B) {L : ℕ}
    (hh : ∀ N ≥ L, (∑ p ∈ main N, ArithmeticFunction.vonMangoldt p * |E (N-p)|) <
      B * N * (Real.log N)^4) : Summable avTerm := by
  rw [summable_prod_of_nonneg avTerm_pos]
  have hzero (N p : ℕ) (hp : p ∉ main N) : avTerm (N,p) = 0 := by simp [avTerm, hp]
  refine ⟨fun n => summable_of_ne_finset_zero (hzero n), ?_⟩
  have hbase := (Real.summable_nat_rpow (p := -9/8)).mpr (by norm_num)
  refine (hbase.mul_left (B*32^4)).of_norm_bounded_eventually_nat ?_
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop 1] with N hL hN
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0 : ℝ) < N := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg (fun p => avTerm_pos (N,p))),
    tsum_eq_sum (hzero N)]
  have he : (∑ p ∈ main N, avTerm (N,p)) =
      (∑ p ∈ main N, ArithmeticFunction.vonMangoldt p * |E (N-p)|) /
        (N:ℝ) ^ (9/4:ℝ) := by
    rw [sum_div]
    exact sum_congr rfl fun i hi => by simp [avTerm, hi]
  rw [he]
  refine (div_le_div_of_nonneg_right (hh N hL).le (by positivity)).trans ?_
  have hlog : Real.log N ≤ (N:ℝ) ^ (1/32:ℝ) * 32 := by
    linarith [Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/32)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hn) hlog 4) (by positivity))
    (by positivity)).trans ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hp.le, div_le_iff₀ (by positivity)]
  rw [mul_assoc (B * 32 ^ 4), ← Real.rpow_add hp,
    show (-9/8:ℝ)+9/4 = 1 + 1/32 * (4:ℕ) by norm_num, Real.rpow_add hp, Real.rpow_one]
  exact le_of_eq (by ring)


theorem large_of_E (hu : ¬ Summable (fun m : ℕ => |E m| / (m:ℝ) ^ (5/4:ℝ))) :
    ∀ B : ℝ, 0 < B → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
      B * N * (Real.log N)^4 ≤ ∑ p ∈ main N, ArithmeticFunction.vonMangoldt p * |E (N-p)| := by
  intro B hB L
  by_contra hnone
  push Not at hnone
  have hav := avTerm_summable hB hnone
  let f := fun x : ℕ × ℕ => (x.1+x.2, x.2)
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [f] at h
    exact Prod.ext (show a = c by omega) h.2
  have hfpos : 0 ≤ avTerm ∘ f := fun x => avTerm_pos (f x)
  obtain ⟨hr, ht⟩ := (summable_prod_of_nonneg hfpos).mp (hav.comp_injective hf)
  apply hu
  refine (ht.mul_left (200 * (5 : ℝ) ^ (9/4:ℝ))).of_norm_bounded_eventually_nat ?_
  filter_upwards [block_large, eventually_gt_atTop 0] with m hblock hm
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hbound : (∑ p ∈ block m, Real.log p) * |E m| / (5 * (m:ℝ)) ^ (9/4:ℝ) ≤
      ∑' p : ℕ, (avTerm ∘ f) (m,p) := by
    refine le_trans ?_ ((hr m).sum_le_tsum (block m) (fun p _ => hfpos (m,p)))
    rw [sum_mul, sum_div]
    refine sum_le_sum fun p hmp => ?_
    obtain ⟨hmem,hpm⟩ := block_mem hmp
    have hpr : Nat.Prime p := (mem_filter.mp hmem).2.1
    simp only [Function.comp_apply, f, avTerm, ite_eq_left hmem, Nat.add_sub_cancel,
      ← ArithmeticFunction.vonMangoldt_apply_prime hpr]
    exact div_le_div_of_nonneg_left
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _))
      (by positivity) (Real.rpow_le_rpow (by positivity) hpm (by norm_num))
  have hbound' := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hblock (abs_nonneg (E m)))
    (by positivity : (0:ℝ) ≤ (5 * (m:ℝ)) ^ (9/4:ℝ))).trans hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbound'
    (by positivity : (0:ℝ) ≤ 200 * (5 : ℝ) ^ (9/4:ℝ)))
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) hp.le,
    show (9/4:ℝ) = 1 + 5/4 by norm_num, Real.rpow_add hp, Real.rpow_one]
  have h5 : 0 < (5:ℝ) ^ (1 + 5/4:ℝ) := by positivity
  have hrp : 0 < (m:ℝ) ^ (5/4:ℝ) := by positivity
  exact le_of_eq (by field_simp)

end TriangleN05a

namespace TriangleN05a

open Filter Topology

theorem no_extension (F : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ F {s : ℂ | 1/4 < s.re ∧ 0 < s.im})
    (he : ∀ s : ℂ, 1 < s.re → F s = -deriv riemannZeta s / riemannZeta s - riemannZeta s)
    {ρ : ℂ} (hre : ρ.re = 1/2) (hi : 0 < ρ.im) (hz : riemannZeta ρ = 0) : False := by
  let U := {s : ℂ | 1/4 < s.re ∧ 0 < s.im}
  let a : ℂ := 2 + Complex.I
  have ha : a ∈ U := by simp [a, U]; norm_num
  have hre' : 1 < a.re := by norm_num [a]
  have hr : ρ ∈ U := ⟨by linarith, hi⟩
  have hU : IsOpen U := (Complex.isOpen_re_gt (1/4)).inter
    (isOpen_lt (continuous_const (y := (0:ℝ))) Complex.continuous_im)
  have hcv : Convex ℝ U :=
    (convex_halfSpace_gt Complex.reCLM.isLinear (1/4)).inter
      (convex_halfSpace_gt Complex.imCLM.isLinear 0)
  have hc : IsPreconnected U := hcv.isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta U := by
    intro s hs
    apply analyticOn_riemannZeta
    have hpos : 0 < s.im := hs.2
    rintro (rfl : s = 1)
    simp at hpos
  have hfinite : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro h
    have heq : riemannZeta =ᶠ[𝓝 ρ] fun _ => 0 := analyticOrderAt_eq_top.mp h
    have hzero : riemannZeta a = 0 :=
      hζ.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hr heq ha
    exact riemannZeta_ne_zero_of_one_le_re hre'.le hzero
  let G := fun s => -(F s + riemannZeta s)
  have hg : AnalyticOnNhd ℂ G U := fun s hs => ((hf s hs).add (hζ s hs)).neg
  have hd : AnalyticOnNhd ℂ (deriv riemannZeta) U := fun s hs => (hζ s hs).deriv
  have haeq : deriv riemannZeta =ᶠ[𝓝 a] riemannZeta * G := by
    filter_upwards [(Complex.isOpen_re_gt 1).mem_nhds hre'] with s hs
    change 1 < s.re at hs
    have hn := riemannZeta_ne_zero_of_one_le_re hs.le
    change deriv riemannZeta s = riemannZeta s * -(F s + riemannZeta s)
    rw [he s hs, sub_add_cancel, neg_div, neg_neg]
    exact (mul_div_cancel₀ _ hn).symm
  have heq : deriv riemannZeta =ᶠ[𝓝 ρ] riemannZeta * G := by
    filter_upwards [hU.mem_nhds hr] with s hs
    exact hd.eqOn_of_preconnected_of_eventuallyEq (hζ.mul hg) hc ha haeq hs
  have ho : analyticOrderAt (deriv riemannZeta) ρ + 1 = analyticOrderAt riemannZeta ρ := by
    simpa only [hz, sub_zero] using (hζ ρ hr).analyticOrderAt_deriv_add_one
  have ho' : analyticOrderAt riemannZeta ρ ≤ analyticOrderAt (deriv riemannZeta) ρ := by
    rw [analyticOrderAt_congr heq, analyticOrderAt_mul (hζ ρ hr) (hg ρ hr)]
    exact le_self_add
  have hne : analyticOrderAt (deriv riemannZeta) ρ ≠ ⊤ := by
    intro h
    apply hfinite
    rw [← ho, h, top_add]
  exact (lt_irrefl _) (((ENat.add_one_le_iff hne).mp ho.le).trans_le ho')

end TriangleN05a

namespace TriangleN05a
open Set Filter ArithmeticFunction
open scoped Topology
noncomputable section

def Wstep (n : ℕ) (s : ℂ) := (E n : ℂ) *
    ((n:ℂ)^(-s) - ((n:ℂ)+1)^(-s))

def Wsum (s : ℂ) := ∑' n : ℕ, Wstep n s

theorem Wstep_bound {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 1/4 < s.re) :
    ‖Wstep n s‖ ≤ (|E n| / (n:ℝ)^(5/4:ℝ)) * ‖s‖ := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hz : -s ≠ 0 := neg_ne_zero.mpr (by intro h; rw [h] at hs; norm_num at hs)
  let f : ℝ → ℂ := fun t => (t:ℂ)^(-s)
  let f' : ℝ → ℂ := fun t => -s * (t:ℂ)^(-s-1)
  have hdiff (t : ℝ) (ht : t ∈ Icc (n:ℝ) (n+1)) :
      HasDerivWithinAt f (f' t) (Icc (n:ℝ) (n+1)) t :=
    (hasDerivAt_ofReal_cpow_const (hn0.trans_le ht.1).ne' hz).hasDerivWithinAt
  have hb (t : ℝ) (ht : t ∈ Ico (n:ℝ) (n+1)) : ‖f' t‖ ≤ ‖s‖ / (n:ℝ)^(5/4:ℝ) := by
    unfold f'
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (hn0.trans_le ht.1),
      Complex.sub_re,Complex.neg_re,Complex.one_re, div_eq_mul_inv, ← Real.rpow_neg hn0.le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le (hn1.trans ht.1)
      (show -s.re-1 ≤ -(5/4:ℝ) by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hn0 ht.1 (by norm_num))
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hdiff hb ((n:ℝ)+1)
    ⟨by linarith,le_rfl⟩
  simp only [f,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one, add_sub_cancel_left, mul_one] at h
  rw [Wstep,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq ?_
  ring

theorem Wsum_analytic (hu : Summable (fun m : ℕ => |E m| / (m:ℝ)^(5/4:ℝ))) :
    AnalyticOnNhd ℂ Wsum {s : ℂ | 1/4 < s.re ∧ 0 < s.im} := by
  intro s hs
  let R := ‖s‖ + 1
  let U := {z : ℂ | 1/4 < z.re ∧ ‖z‖ < R}
  have ho : IsOpen U :=
    (isOpen_lt (continuous_const (y := (1/4:ℝ))) Complex.continuous_re).inter (isOpen_lt (continuous_norm (E := ℂ)) (continuous_const (y := R)))
  have ht : s ∈ U := ⟨hs.1, by unfold R; linarith⟩
  have hd (n : ℕ) : DifferentiableOn ℂ (Wstep n) U := by
    by_cases hn : n = 0
    · subst n
      have hzero : Wstep 0 = fun _ => 0 := by funext w; simp [Wstep,E]
      rw [hzero]
      exact differentiableOn_const _
    intro z _
    have h1 : (n:ℂ) ≠ 0 := by exact_mod_cast hn
    have h2 : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (differentiableAt_const _).mul
      (((differentiableAt_id.neg).const_cpow (Or.inl h1)).sub
       ((differentiableAt_id.neg).const_cpow (Or.inl h2))) |>.differentiableWithinAt
  have hF : DifferentiableOn ℂ Wsum U := by
    apply Complex.differentiableOn_tsum_of_summable_norm (hu.mul_right R) hd ho
    intro n z hz
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Wstep,E]
    exact (Wstep_bound hn hz.1).trans (mul_le_mul_of_nonneg_left hz.2.le (by positivity))
  exact hF.analyticOnNhd ho s ht

end
end TriangleN05a

namespace TriangleN05a
open ArithmeticFunction Filter Finset Real
open scoped Topology
noncomputable section

def centred : ℕ → ℂ := (fun n : ℕ => (vonMangoldt n : ℂ)) - 1

theorem step_summable {s : ℂ} (hs : 1 < s.re)
    (hu : Summable (fun m : ℕ => |E m| / (m:ℝ)^(5/4:ℝ))) :
    Summable (fun n : ℕ => Wstep n s) := by
  refine Summable.of_norm_bounded (hu.mul_right ‖s‖) ?_
  rintro (_ | n)
  · simp [Wstep, E]
  exact Wstep_bound (by omega) (by linarith)

theorem summation (s : ℂ) (m : ℕ) :
    (∑ n ∈ range (m+1), LSeries.term centred s n) =
      (∑ n ∈ range (m+1), Wstep n s) + (E m:ℂ) * ((m:ℂ)+1)^(-s) := by
  induction m with
  | zero => simp [Wstep,E]
  | succ m ih =>
    have step : E (m+1) = E m + (vonMangoldt (m+1) - 1) := by
      unfold E
      rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    rw [sum_range_succ, sum_range_succ (f := fun n => Wstep n s),ih,LSeries.term_of_ne_zero (Nat.succ_ne_zero m)]
    rw [Wstep,step]
    simp only [centred,Pi.sub_apply,Pi.one_apply,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
      Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one, Complex.cpow_neg]
    ring

theorem error_psi (m : ℕ) : |E m| ≤ (Real.log 4 + 5) * m := by
  have he : E m = Chebyshev.psi m - m := by
    unfold E
    rw [sum_sub_distrib,Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast,
      ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le m)]
    have eq : Icc 1 m = Ioc 0 m := by ext; simp; omega
    simp [eq, Nat.card_Ioc]
  rw [he]
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg m)
  have hl := log_pos (show (1:ℝ)<4 by norm_num)
  have hmul := mul_nonneg hl.le (Nat.cast_nonneg (α:=ℝ) m)
  exact abs_le.mpr ⟨by linarith [Chebyshev.psi_nonneg m, Nat.cast_nonneg (α:=ℝ) m],by linarith⟩

theorem tail_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ => (E n:ℂ)*((n:ℂ)+1)^(-s)) atTop (𝓝 0) := by
  have base : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1) ^ (1-s.re)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_sub] using (tendsto_rpow_neg_atTop (by linarith : 0 < s.re-1)).comp base
  refine squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n : ℕ => (Real.log 4+5) *
    (((n:ℝ)+1) ^ (1-s.re))) atTop (𝓝 0) from by simpa using ht.const_mul (Real.log 4+5))
  have hn : 0 < (n:ℝ)+1 := by positivity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    show (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos hn,Complex.neg_re,
    sub_eq_add_neg, rpow_add hn, rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((error_psi n).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) (by positivity)

end
end TriangleN05a

namespace TriangleN05a

open Filter Finset ArithmeticFunction
open scoped Topology

theorem Wsum_on_right (hu : Summable (fun m : ℕ => |E m| / (m:ℝ)^(5/4:ℝ))) (s : ℂ)
    (hs : 1 < s.re) : Wsum s = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
  have hf : LSeriesSummable centred s :=
    (LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  have hc : HasSum (LSeries.term centred s) (LSeries centred s) := hf.LSeriesHasSum
  have hd : HasSum (fun n : ℕ => Wstep n s) (Wsum s) := (step_summable hs hu).hasSum
  have hl : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have he : Tendsto (fun n : ℕ => ∑ i ∈ range (n+1), LSeries.term centred s i)
      atTop (𝓝 (Wsum s)) := by
    simpa only [Function.comp_def,add_zero,← summation] using
      (hd.tendsto_sum_nat.comp hl).add (tail_zero hs)
  have hv := tendsto_nhds_unique he (hc.tendsto_sum_nat.comp hl)
  rw [hv,centred,LSeries_sub (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_one_iff.mpr hs),
    LSeries_one_eq_riemannZeta hs, LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]

theorem unbounded_E : ¬ Summable (fun m : ℕ => |E m| / (m:ℝ)^(5/4:ℝ)) := by
  intro hu
  obtain ⟨t,ht,_,hz⟩ := TriangleZeroN05a.short_zeros riemannHypothesis (le_refl (Real.exp 20))
  apply no_extension Wsum (Wsum_analytic hu) (Wsum_on_right hu) _ _ hz
  · norm_num
  · simpa using (Real.exp_pos 20).trans_le ht

theorem large : ∀ B : ℝ, 0 < B → ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    B * N * (Real.log N)^4 ≤ ∑ p ∈ main N, ArithmeticFunction.vonMangoldt p * |E (N-p)| :=
  large_of_E unbounded_E

end TriangleN05a

theorem Conjectures.Cuts.Refuteb4039d9492594af3980ee694 : ¬ (RiemannHypothesis →
  ∀ (Nseq : ℕ → ℕ) (nseq : ℕ → ℕ) (γseq mseq : ∀ j : ℕ, Fin (nseq j) → ℝ),
    Filter.Tendsto Nseq Filter.atTop Filter.atTop →
    (∀ j : ℕ, 16 ≤ Nseq j) →
    (∀ j : ℕ, ∀ idx : Fin (nseq j), 0 ≤ mseq j idx ∧
      Real.rpow (Nseq j : ℝ) (1 / 4 : ℝ) < γseq j idx ∧
      riemannZeta ((1 / 2 : ℂ) + Complex.I * (γseq j idx : ℂ)) = 0) →
    (∀ j : ℕ,
      let x0 : ℝ := ((Nseq j : ℝ) / 2) * (1 - Real.rpow (Nseq j : ℝ) (-1 / 10 : ℝ))
      (∑ idx : Fin (nseq j), mseq j idx) ≤ Real.sqrt x0 / 4) →
    let E : ℕ → ℝ := fun n => ∑ b ∈ Finset.Icc 1 n, (ArithmeticFunction.vonMangoldt b - 1)
    let Xterm : ℕ → ℂ := fun j =>
      let N : ℕ := Nseq j
      let Nr : ℝ := (N : ℝ)
      let x0 : ℝ := (Nr / 2) * (1 - Real.rpow Nr (-1 / 10 : ℝ))
      let δgrid : ℝ := 2 * Real.pi / Real.log (Nr / 2)
      let Z : ℝ → ℂ := fun y =>
        ∑ idx : Fin (nseq j), (mseq j idx : ℂ) *
          Complex.exp (Complex.I * (γseq j idx : ℂ) * (Real.log y : ℂ))
      let aM : ℝ → ℤ → ℝ := fun a r =>
        let θ : ℝ := δgrid * Real.log a
        if θ + 2 * Real.pi * (r : ℝ) = 0 then 1
        else Real.sin ((θ + 2 * Real.pi * (r : ℝ)) / 2) / ((θ + 2 * Real.pi * (r : ℝ)) / 2)
      let δhat2 : ℕ → ℂ := fun a =>
        let ar : ℝ := (a : ℝ)
        (-(1 / (Real.sqrt ar : ℂ))) *
          ((aM ar (-2) : ℂ) * Z (ar * Real.rpow (Nr / 2) (-2 : ℝ)) +
           (aM ar 2 : ℂ) * star (Z (ar * Real.rpow (Nr / 2) (2 : ℝ)))) -
        (1 / (ar : ℂ)) * (((aM ar (-2) + aM ar 2 : ℝ) : ℂ)) *
          (∑ idx : Fin (nseq j), ((mseq j idx : ℂ) ^ 2) *
            Complex.exp (Complex.I * ((-2 * γseq j idx : ℝ) : ℂ) * (Real.log (Nr / 2) : ℂ)))
      2 * ∑ a ∈ (Finset.Icc 1 N).filter (fun a : ℕ => x0 ≤ (a : ℝ)),
        (ArithmeticFunction.vonMangoldt a : ℂ) * δhat2 a * (E (N - a) : ℂ)
    Filter.Tendsto
      (fun j : ℕ => ‖Xterm j‖ / ((Nseq j : ℝ) * (Real.log (Nseq j : ℝ)) ^ 3))
      Filter.atTop (nhds 0)) := by
  exact TriangleN05a.refute_of_large riemannHypothesis TriangleN05a.large
