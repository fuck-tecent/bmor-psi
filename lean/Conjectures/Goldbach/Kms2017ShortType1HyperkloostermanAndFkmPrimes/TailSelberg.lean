import Conjectures.Goldbach.Fkm2014KloostermanSumOverPrimesCancellation.KloostermanBounds

/- Logarithmic differentiation of Dirichlet convolution gives the Selberg
and Vaughan identities. For a centered function of period p that vanishes
at zero we split the Mobius sum at Y / p^2. The first range uses complete
periods and Abel summation. In the second range the logarithm only
sees arguments at most p^2. The loss is independent of log Y. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace KmsFkm.Elementary

noncomputable def logD (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n * Real.log n, by simp⟩

lemma logD_apply (f : ArithmeticFunction ℝ) (n : ℕ) : logD f n = f n * Real.log n := rfl

lemma logD_mul (f g : ArithmeticFunction ℝ) :
    logD (f*g) = logD f * g + f * logD g := by
  ext n
  simp only [logD_apply, add_apply,
    ArithmeticFunction.mul_apply, sum_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hz
  have ha : z.1 ≠ 0 := left_ne_zero_of_mul (he.symm ▸ hn : z.1 * z.2 ≠ 0)
  have hb : z.2 ≠ 0 := right_ne_zero_of_mul (he.symm ▸ hn : z.1 * z.2 ≠ 0)
  rw [← he, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  ring

lemma logD_zeta : logD ζ = ArithmeticFunction.log := by
  ext n
  by_cases h : n = 0
  · subst n
    simp
  simp [logD,h]

noncomputable def twiceΛ := logD Λ + Λ * Λ

lemma log_sq_id : (μ : ArithmeticFunction ℝ) * logD ArithmeticFunction.log = twiceΛ := by
  have hh := logD_mul Λ ζ
  rw [vonMangoldt_mul_zeta, logD_zeta] at hh
  rw [hh,mul_add,← mul_assoc, mul_comm (μ : ArithmeticFunction ℝ) (logD Λ), mul_assoc,
    coe_moebius_mul_coe_zeta, mul_one, mul_comm Λ ArithmeticFunction.log, ← mul_assoc, moebius_mul_log_eq_vonMangoldt]
  rfl

noncomputable def headPart (u : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ u then f n else 0, by simp⟩

noncomputable def remPart (u : ℕ) := 1 - headPart u μ * (ζ : ArithmeticFunction ℝ)

lemma vaughan (u : ℕ) :
    Λ = headPart u ArithmeticFunction.moebius * ArithmeticFunction.log + headPart u Λ -
          headPart u ArithmeticFunction.moebius * headPart u Λ * (ζ : ArithmeticFunction ℝ) +
          (Λ - headPart u Λ) * remPart u := by
  rw [remPart, ← vonMangoldt_mul_zeta]
  ring

lemma divisors_grid {R : Type*} [AddCommMonoid R] (Y : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 Y, ∑ z ∈ n.divisorsAntidiagonal, f z.1 z.2) =
      ∑ d ∈ Icc 1 Y, ∑ m ∈ Icc 1 (Y/d), f d m := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun z _ => ⟨z.2.1,z.2.2⟩) (fun z _ => ⟨z.1*z.2,(z.1,z.2)⟩)
    ?_ ?_ ?_ (by intros; rfl) (by intros; rfl)
  · rintro ⟨n,d,m⟩ h
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal] at h
    rcases h with ⟨⟨hn,hy⟩,he,_⟩
    subst n
    have hd : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.ne_of_gt hn))
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hn))
    simp only [mem_sigma, mem_Icc, Nat.le_div_iff_mul_le hd]
    exact ⟨⟨hd,(Nat.le_mul_of_pos_right _ hm).trans hy⟩,hm,by rwa [Nat.mul_comm]⟩
  · rintro ⟨d,m⟩ h
    simp only [mem_sigma, mem_Icc] at h
    obtain ⟨⟨hd,_⟩,hm,h⟩ := h
    have hp := Nat.mul_pos hd hm
    simp only [mem_sigma, mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨hp,by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h⟩, trivial,
      hp.ne'⟩
  · rintro ⟨n,d,m⟩ h
    simp only [mem_sigma, Nat.mem_divisorsAntidiagonal] at h
    exact congrArg (fun a => (⟨a, (d,m)⟩ : Σ _ : ℕ, ℕ × ℕ)) h.2.1

noncomputable def S (Y : ℕ) (f : ArithmeticFunction ℝ) (g : ℕ → ℂ) :=
  ∑ n ∈ Icc 1 Y, (f n : ℂ) * g n

lemma S_mul (Y : ℕ) (f h : ArithmeticFunction ℝ) (g : ℕ → ℂ) :
    S Y (f*h) g = ∑ d ∈ Icc 1 Y, (f d : ℂ) * ∑ m ∈ Icc 1 (Y/d), (h m : ℂ) * g (d*m) := by
  simp only [S, ArithmeticFunction.mul_apply, Complex.ofReal_sum,
    sum_mul, Complex.ofReal_mul, mul_sum, ← mul_assoc]
  rw [← divisors_grid Y (fun d m => (f d : ℂ) * (h m : ℂ) * g (d*m))]
  refine sum_congr rfl fun n _ => sum_congr rfl fun z hz => ?_
  rw [(Nat.mem_divisorsAntidiagonal.mp hz).1]

open Real

lemma cast_quot (a b : ℕ) : (↑(a / b) : ℝ) ≤ a / (b : ℝ) := by
  rw [← Nat.floor_natCast (R := ℝ) a, ← Nat.floor_div_natCast, Nat.floor_natCast]
  exact Nat.floor_le (by positivity)

lemma i_harmonic (X : ℕ) : ∑ d ∈ Icc 1 X, (1:ℝ) / d ≤ 2 + Real.log X := by
  by_cases hx : X = 0
  · simp [hx]
  have hX : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  rw [← Ico_add_one_right_eq_Icc]
  apply (Fkm2014Kl.sum_inv_Ico_le _ (by omega)).trans
  have hl := Real.log_le_log (show 0 < ((X+1:ℕ):ℝ) by positivity)
    (show ((X+1:ℕ):ℝ) ≤ 2 * X by push_cast; linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at hl
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma root_harmonic (D : ℕ) :
    (∑ d ∈ Icc 1 D, (√(d:ℝ))⁻¹) ≤ 2 * √(D:ℝ) := by
  induction D with
  | zero => simp
  | succ d ih =>
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    have hp : 0 < √((d:ℝ)+1) := by positivity
    have hle : √(d:ℝ) ≤ √((d:ℝ)+1) := sqrt_le_sqrt (by linarith)
    have h : (√((d:ℝ)+1))⁻¹ ≤ 2 * (√((d:ℝ)+1) - √(d:ℝ)) := by
      rw [inv_le_iff_one_le_mul₀ hp]
      nlinarith [sq_sqrt (show 0 ≤ (d:ℝ)+1 by positivity), sq_sqrt (Nat.cast_nonneg (α := ℝ) d),
        sq_nonneg (√((d:ℝ)+1) - √(d:ℝ))]
    linarith

lemma log_sq_root {x : ℝ} (h : 1 ≤ x) : Real.log x ^ 2 ≤ 16 * √x := by
  have hl := Fkm2014Kl.log_le_inv_mul_rpow (ε := 1/4) (by norm_num) h
  calc
    _ ≤ (1 / (1/4 : ℝ) * x ^ (1/4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Real.log_nonneg h) hl 2
    _ = 16 * √x := by
      rw [mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ x), Real.sqrt_eq_rpow]
      norm_num

lemma log_sq_quotients (Y D p : ℕ) (hp : 0 < p) (hD : D*p^2 ≤ Y) :
    (∑ d ∈ Icc 1 D, Real.log (↑(Y/d) : ℝ) ^ 2) ≤ 32 * Y / (p:ℝ) := by
  have hDY : D ≤ Y := le_trans (Nat.le_mul_of_pos_right _ (pow_pos hp 2)) hD
  calc
    _ ≤ ∑ d ∈ Icc 1 D, 16 * √(Y:ℝ) * (√(d:ℝ))⁻¹ := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
      have hy : 1 ≤ (↑(Y/d):ℝ) := by exact_mod_cast (Nat.div_pos (hd'.trans hDY) hd)
      apply (log_sq_root hy).trans
      rw [mul_assoc, ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (cast_quot Y d)) (by norm_num)
    _ ≤ 16 * √(Y:ℝ) * (2 * √(D:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (root_harmonic D) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < p)]
      have h' : √(D:ℝ) * p ≤ √(Y:ℝ) := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) p), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hD)
      nlinarith [mul_le_mul_of_nonneg_left h' (sqrt_nonneg (Y:ℝ)),
        Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) Y)]

variable {p : ℕ} [Fact p.Prime]

lemma period_sum {R : Type*} [AddCommMonoid R] (f : ZMod p → R) (a : ZMod p) :
    (∑ n ∈ Icc 1 p, f (a + (n : ZMod p))) = ∑ z, f z := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  rw [← Equiv.sum_comp (Equiv.addLeft (a+1)) f]
  symm
  refine sum_bij (fun z _ => z.val) ?_ ?_ ?_ ?_
  · exact fun z _ => mem_range.mpr (ZMod.val_lt z)
  · exact fun _ _ _ _ h => ZMod.val_injective p h
  · exact fun x hx => ⟨(x : ZMod p), mem_univ _, ZMod.val_natCast_of_lt (mem_range.mp hx)⟩
  · intro z _
    simp

lemma each_period {R : Type*} [AddCommMonoid R] (f : ZMod p → R) (q r : ℕ) :
    (∑ n ∈ Icc 1 (p*q+r), f (n : ZMod p)) =
    q • (∑ z, f z) + ∑ n ∈ Icc 1 r, f (n : ZMod p) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_right_comm, ← Ico_add_one_right_eq_Icc,
      ← sum_Ico_consecutive _ (by omega : 1 ≤ p*q+r+1) (by omega : p*q+r+1 ≤ p*q+r+p+1),
      Ico_add_one_right_eq_Icc, ih, sum_Ico_eq_sum_range,
      show p*q+r+p+1-(p*q+r+1) = p by omega, succ_nsmul, add_right_comm]
    congr 2
    have ht := period_sum f (↑(p*q+r))
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel] at ht
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using ht

lemma residue_unweighted {g : ZMod p → ℝ} {P : ℝ} (hg : ∀ z, 0 ≤ g z)
    (ht : (∑ z, g z) ≤ P) (T : ℕ) :
    ∑ n ∈ Icc 1 T, g (n : ZMod p) ≤ P * (1 + T / (p:ℝ)) := by
  have hp := (Fact.out : p.Prime).pos
  have h := each_period g (T/p) (Nat.mod T p)
  rw [show p*(T/p) + Nat.mod T p = T from Nat.div_add_mod T p, nsmul_eq_mul] at h
  rw [h]
  have hh : (∑ n ∈ Icc 1 (Nat.mod T p), g (n : ZMod p)) ≤ P := by
    have hs := period_sum g 0
    simp only [zero_add] at hs
    apply le_trans _ (hs.le.trans ht)
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.mod_lt _ hp).le) fun _ _ _ => hg _
  calc
    _ ≤ T / (p:ℝ) * P + P :=
      by
        have bound := mul_le_mul (cast_quot T p) ht (sum_nonneg fun _ _ => hg _) (by positivity)
        exact add_le_add bound hh
    _ = _ := by ring

structure Centered (g : ZMod p → ℂ) (P : ℝ) : Prop where
  zero : g 0 = 0
  mean : ∑ z, g z = 0
  mass : ∑ z, ‖g z‖ ≤ P

namespace Centered

variable {g : ZMod p → ℂ} {P : ℝ} (hg : Centered g P)
include hg

lemma nonneg : 0 ≤ P := (sum_nonneg fun _ _ => norm_nonneg _).trans hg.mass

lemma scaled (d : ZMod p) : Centered (fun z => g (d*z)) P := by
  by_cases hd : d = 0
  · constructor <;> simp [hd,hg.zero,hg.nonneg]
  constructor
  · simpa using hg.zero
  · exact (Equiv.sum_comp (Equiv.mulLeft₀ d hd) g).trans hg.mean
  · exact (Equiv.sum_comp (Equiv.mulLeft₀ d hd) (fun z => ‖g z‖)).le.trans hg.mass

lemma partial_sum (T : ℕ) :
    ‖∑ n ∈ Icc 1 T, g (n : ZMod p)‖ ≤ P := by
  have h := each_period g (T/p) (Nat.mod T p)
  rw [show p*(T/p) + Nat.mod T p = T from Nat.div_add_mod T p, hg.mean, smul_zero, zero_add] at h
  rw [h]
  apply (norm_sum_le _ _).trans
  have hs := period_sum (fun z => ‖g z‖) 0
  simp only [zero_add] at hs
  apply le_trans _ (hs.le.trans hg.mass)
  exact sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (Nat.mod_lt _ (Fact.out : p.Prime).pos).le) fun _ _ _ => norm_nonneg _

end Centered

lemma abel_monotone (f : ℕ → ℝ) (g : ℕ → ℂ) (P : ℝ) (T : ℕ)
    (hf : ∀ t, 1 ≤ t → 0 ≤ f t)
    (hm : ∀ t, 1 ≤ t → f t ≤ f (t+1))
    (hg : ∀ t, ‖∑ n ∈ Icc 1 t, g n‖ ≤ P)
    (hT : 1 ≤ T) :
    ‖∑ n ∈ Icc 1 T, (f n : ℂ) * g n‖ ≤ 2 * f T * P := by
  rw [← Ico_add_one_right_eq_Icc, Fkm2014Kl.abel_sum_identity 1 _ _ _ (by omega),
    Nat.add_sub_cancel, Ico_add_one_right_eq_Icc]
  simp only [Ico_add_one_right_eq_Icc]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf T hT)]
  have hP := (norm_nonneg _).trans (hg 0)
  have hl : (∑ t ∈ Ico 1 T, ‖((f (t+1)-f t : ℝ):ℂ) * ∑ n ∈ Icc 1 t, g n‖)
      ≤ f T * P := by
    calc
      _ ≤ ∑ t ∈ Ico 1 T, (f (t+1)-f t) * P := by
        refine sum_le_sum fun t ht => ?_
        have hn := sub_nonneg.mpr (hm t (mem_Ico.mp ht).1)
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg hn]
        exact mul_le_mul_of_nonneg_left (hg t) hn
      _ ≤ _ := by
        rw [← sum_mul, sum_Ico_sub f hT]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ (hf _ le_rfl)) hP
  rw [mul_assoc, two_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hg T) (hf _ hT))
    ((norm_sum_le _ _).trans hl)

lemma log2_mono (t : ℕ) (ht : 1 ≤ t) :
    Real.log (t:ℝ) ^ 2 ≤ Real.log ((t+1:ℕ):ℝ) ^ 2 := by
  exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast ht))
    (Real.log_le_log (by positivity) (by exact_mod_cast t.le_succ)) 2

lemma head_selberg {p : ℕ} [Fact p.Prime] {g : ZMod p → ℂ} {P : ℝ}
    (hg : Centered g P) (Y : ℕ) :
    ‖∑ d ∈ Icc 1 (Y/p^2), ((μ d : ℤ):ℂ) *
      ∑ m ∈ Icc 1 (Y/d), ((Real.log (m:ℝ)^2 : ℝ) : ℂ) * g ((d:ZMod p)*m)‖
      ≤ 64 * P * Y / p := by
  have hp := (Fact.out : p.Prime).pos
  have hP := hg.nonneg
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 (Y/p^2), 2 * P * (Real.log (↑(Y/d):ℝ))^2 := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
      have hY := Nat.div_pos (hd'.trans (Nat.div_le_self _ _)) hd
      rw [norm_mul]
      have hμ : ‖((μ d : ℤ):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (abs_moebius_le_one (n := d))
      apply (mul_le_of_le_one_left (norm_nonneg _) hμ).trans
      have hh := abel_monotone (fun m => Real.log (m:ℝ)^2) (fun m => g ((d:ZMod p)*m)) P
        (Y/d) (fun _ _ => sq_nonneg _) log2_mono (hg.scaled d).partial_sum hY
      exact hh.trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left
        (log_sq_quotients Y _ p hp (Nat.div_mul_le_self Y (p^2))) (by positivity : 0 ≤ 2*P)).trans
      exact le_of_eq (by ring)

lemma grid_split {R : Type*} [AddCommMonoid R] (Y B : ℕ) (hB : 0 < B) (f : ℕ → ℕ → R) :
    (∑ d ∈ Icc 1 Y, ∑ m ∈ Icc 1 (Y/d), f d m) =
    (∑ d ∈ Icc 1 (Y/B), ∑ m ∈ Icc 1 (Y/d), f d m) +
    ∑ m ∈ Icc 1 B, ∑ d ∈ Icc (Y/B+1) (Y/m), f d m := by
  have hD := Nat.div_le_self Y B
  rw [← Ico_add_one_right_eq_Icc 1 Y,
    ← sum_Ico_consecutive _ (show 1 ≤ Y/B+1 from Nat.succ_pos (Y/B)) (by omega : Y/B+1 ≤ Y+1),
    Ico_add_one_right_eq_Icc, Ico_add_one_right_eq_Icc]
  congr 1
  apply sum_comm'
  intro d m
  simp only [mem_Icc]
  constructor
  · rintro ⟨⟨hd,_⟩,hm,hm'⟩
    have hdp : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) hd
    have hdm := (Nat.le_div_iff_mul_le hdp).mp hm'
    have hlt := (Nat.div_lt_iff_lt_mul hB).mp (show Y/B < d by omega)
    have hmb : m ≤ B := by
      rw [mul_comm d] at hlt
      exact (Nat.lt_of_mul_lt_mul_right (hdm.trans_lt hlt)).le
    exact ⟨⟨hd,(Nat.le_div_iff_mul_le hm).mpr (by rwa [mul_comm])⟩,hm,hmb⟩
  · rintro ⟨⟨hd,hd'⟩,hm,_⟩
    have hdp : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) hd
    have hdm := (Nat.le_div_iff_mul_le hm).mp hd'
    exact ⟨⟨hd, hd'.trans (Nat.div_le_self Y m)⟩,hm,
      (Nat.le_div_iff_mul_le hdp).mpr (by rwa [mul_comm])⟩

lemma scaled_counts {p : ℕ} [Fact p.Prime] {g : ZMod p → ℂ} {P : ℝ}
    (hg : Centered g P) {Y m : ℕ} (hY : p^3 ≤ Y) (hm : m ∈ Icc 1 (p^2)) :
    (∑ d ∈ Icc (Y/p^2+1) (Y/m), ‖g ((d:ZMod p)*m)‖) ≤
      2 * P * Y / p * (1 / (m:ℝ)) := by
  obtain ⟨hm,hm'⟩ := mem_Icc.mp hm
  have hp := (Fact.out : p.Prime).pos
  have hP := hg.nonneg
  have hmy : (m:ℝ) * p ≤ Y := by
    exact_mod_cast (Nat.mul_le_mul_right p hm').trans (show p^2 * p ≤ Y by rwa [← pow_succ])
  have hh := residue_unweighted (g := fun z => ‖g ((m:ZMod p)*z)‖)
    (fun _ => norm_nonneg _) (hg.scaled m).mass (Y/m)
  simp_rw [mul_comm (m:ZMod p)] at hh
  apply le_trans (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (Nat.succ_pos (Y/p^2)))
    (fun _ _ _ => norm_nonneg _)) (hh.trans _)
  have hon : 1 ≤ (Y:ℝ) / m / p := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < p),le_div_iff₀ (by positivity : (0:ℝ) < m)]
    simpa [mul_comm] using hmy
  calc
    _ ≤ P * (Y / (m:ℝ) / p + Y / (m:ℝ) / p) :=
      mul_le_mul_of_nonneg_left (add_le_add hon (div_le_div_of_nonneg_right Nat.cast_div_le
        (Nat.cast_nonneg p))) hP
    _ = _ := by ring

lemma log_pos_nat (t : ℕ) : 0 ≤ Real.log (t:ℝ) := by
  by_cases ht : t = 0
  · simp [ht]
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ t by omega))

noncomputable def L (t : ℕ) := 1 + Real.log (t:ℝ)

lemma L_ge_one (t : ℕ) : 1 ≤ L t := le_add_of_nonneg_right (log_pos_nat t)

lemma L_pos (t : ℕ) : 0 < L t := zero_lt_one.trans_le (L_ge_one t)

lemma tail_selberg {p : ℕ} [Fact p.Prime] {g : ZMod p → ℂ} {P : ℝ}
    (hg : Centered g P) {Y : ℕ} (hY : p^3 ≤ Y) :
    ‖∑ m ∈ Icc 1 (p^2), ∑ d ∈ Icc (Y/p^2+1) (Y/m), ((μ d : ℤ):ℂ) *
      (((Real.log (m:ℝ)^2 : ℝ) : ℂ) * g ((d:ZMod p)*m))‖
    ≤ 16 * P * Y / p * (L p)^3 := by
  have hp := (Fact.out : p.Prime).pos
  have hP := hg.nonneg
  have hL := L_pos p
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ Icc 1 (p^2), (2 * L p)^2 * (2 * P * Y / p) * (1 / (m:ℝ)) := by
      refine sum_le_sum fun m hm => ?_
      apply (norm_sum_le _ _).trans
      rw [mul_assoc ((2*L p)^2)]
      apply le_trans _ (mul_le_mul_of_nonneg_left (scaled_counts hg hY hm) (sq_nonneg _))
      rw [mul_sum]
      have hmp := (mem_Icc.mp hm).1
      have hl : Real.log (m:ℝ) ≤ 2 * L p := by
        have h := Real.log_le_log (by positivity : (0:ℝ) < m)
          (show (m:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast (mem_Icc.mp hm).2)
        rw [Real.log_pow] at h
        norm_num [L] at h ⊢
        linarith
      refine sum_le_sum fun d hd => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hμ : ‖((μ d : ℤ):ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast (abs_moebius_le_one (n := d))
      exact (mul_le_of_le_one_left (by positivity) hμ).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (log_pos_nat _) hl 2) (norm_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum]
      have hh : (∑ m ∈ Icc 1 (p^2), (1:ℝ)/m) ≤ 2 * L p := by
        apply (i_harmonic _).trans
        rw [Nat.cast_pow, Real.log_pow]
        norm_num [L]
        linarith
      apply (mul_le_mul_of_nonneg_left hh (by positivity :
        0 ≤ (2 * L p)^2 * (2 * P * Y / p))).trans
      exact le_of_eq (by ring)

lemma selberg {p : ℕ} [Fact p.Prime] {g : ZMod p → ℂ} {P : ℝ}
    (hg : Centered g P) {Y : ℕ} (hY : p^3 ≤ Y) :
    ‖S Y twiceΛ (fun n => g n)‖ ≤ 80 * P * Y / p * (L p)^3 := by
  rw [← log_sq_id, S_mul]
  simp only [ArithmeticFunction.intCoe_apply,logD_apply,ArithmeticFunction.log_apply,← sq,
    Complex.ofReal_intCast, Nat.cast_mul, mul_sum]
  rw [grid_split Y (p^2) (pow_pos (Fact.out : p.Prime).pos 2)]
  apply (norm_add_le _ _).trans
  have hh := head_selberg hg Y
  simp only [mul_sum] at hh
  apply (add_le_add hh (tail_selberg hg hY)).trans
  have h1 : 1 ≤ L p ^ 3 := one_le_pow₀ (L_ge_one p)
  have hP := hg.nonneg
  have hh' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 64 * P * Y / p)
  simp only [div_eq_mul_inv] at hh' ⊢
  linarith

end KmsFkm.Elementary
