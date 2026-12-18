import Mathlib
import Conjectures.Goldbach.GrhProgressionError

noncomputable section
namespace BG53
namespace Hit
open Finset Filter ArithmeticFunction

def mass (H q : ℕ) : ℝ :=
  ∑ n ∈ Ioo 0 H, if q ∣ n-1 then vonMangoldt n else 0

def w (q : ℕ) : ℝ := (q.totient : ℝ)⁻¹

def AP (H : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q^4 < H →
   999/1000 * (H-1:ℝ) * w q ≤ mass H q ∧
    mass H q ≤ 1001/1000 * (H-1:ℝ) * w q

theorem small (C X R : ℝ) (hc : 0 < C) (hx : 2 ≤ X) (hr : 1 ≤ R)
    (hq : R^4 ≤ X) (hl : 9000*C*(Real.log X)^2 ≤ X^((1:ℝ)/4)) :
    C * Real.sqrt X * (Real.log (2*R*X))^2 ≤ (X / R) / 1000 := by
  have xr : 1 ≤ X := by linarith
  have xp : 0 < X := by linarith
  have rp : 0 < R := by linarith
  have hs : R ≤ X^((1:ℝ)/4) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
    rw [← Real.rpow_mul_natCast xp.le]
    norm_num
    exact hq
  have hrx : R ≤ X := by
    simpa using hs.trans (Real.rpow_le_rpow_of_exponent_le xr (by norm_num : (1:ℝ)/4 ≤ 1))
  have hlog : (Real.log (2*R*X))^2 ≤ (3 * Real.log X)^2 := by
    have harg : 2*R*X ≤ X^3 := by
      calc
        _ ≤ X*X*X := by gcongr
        _ = _ := by ring
    have h := Real.log_le_log (by positivity) harg
    rw [Real.log_pow] at h
    norm_num at h
    exact pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) h _
  have hsq : X^((1:ℝ)/4) * X^((1:ℝ)/4) = Real.sqrt X := by
    rw [← Real.rpow_add xp, Real.sqrt_eq_rpow]
    norm_num
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000)).2
  apply (le_div_iff₀ rp).2
  calc
    _ ≤ C * Real.sqrt X * (3 * Real.log X)^2 * 1000 * R := by gcongr
    _ = R * (9000*C*(Real.log X)^2) * Real.sqrt X := by ring
    _ ≤ X^((1:ℝ)/4) * X^((1:ℝ)/4) * Real.sqrt X := by gcongr
    _ = X := by rw [hsq, Real.mul_self_sqrt xp.le]

theorem mass_eq {H : ℕ} (hH : 3 ≤ H) (q : ℕ) : mass H q =
    ∑ n ∈ (range (H - 1 + 1)).filter (fun n => n % q = 1 % q), vonMangoldt n := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ H), sum_filter]
  have sub : Ioo 0 H ⊆ range H := fun n hn => mem_range.mpr (mem_Ioo.mp hn).2
  calc
    _ = ∑ n ∈ Ioo 0 H, if n % q = 1 % q then vonMangoldt n else 0 := by
      apply sum_congr rfl
      intro n hn
      have ht : 1 ≤ n := (mem_Ioo.mp hn).1
      have hiff : q ∣ n-1 ↔ n % q = 1 % q := by
        rw [← Nat.modEq_iff_dvd' ht]
        exact eq_comm
      simp only [hiff]
    _ = _ := by
      refine sum_subset sub ?_
      intro n hn hh
      have : n = 0 := by simp only [mem_range,mem_Ioo] at hn hh; omega
      simp [this]

theorem eventually_ap (hg : Goldbach.GRH) : ∀ᶠ H : ℕ in atTop, AP H := by
  obtain ⟨C,hC,hap⟩ := Conjectures.Goldbach.GrhProgressionError hg
  have hu : Tendsto (fun n : ℕ => ((n-1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)
  have he := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/4)).bound
    (show 0 < (9000*C)⁻¹ by positivity)
  filter_upwards [hu.eventually he, eventually_ge_atTop 3] with H herr hH q hq hq4
  let X := ((H-1:ℕ):ℝ)
  have hx : 2 ≤ X := by unfold X; exact_mod_cast (by omega : 2 ≤ H-1)
  have hw : 9000*C*(Real.log X)^2 ≤ X^((1:ℝ)/4) := by
    change ‖Real.log X ^ (2:ℝ)‖ ≤ (9000*C)⁻¹ * ‖X^((1:ℝ)/4)‖ at herr
    simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log X)),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ X ^ ((1:ℝ)/4))] at herr
    exact (le_inv_mul_iff₀ (by positivity : 0 < 9000 * C)).mp herr
  have hr : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have err := small C X q hC hx hr (by unfold X; exact_mod_cast (by omega : q^4 ≤ H-1)) hw
  have h := hap q 1 (H-1) hq (Nat.coprime_one_left _) (by omega)
  rw [← mass_eq hH] at h
  have hh : X / q ≤ X / q.totient := by
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (Nat.totient_pos.mpr hq))
      (by exact_mod_cast Nat.totient_le q)
  have r := abs_le.mp (h.trans (err.trans (div_le_div_of_nonneg_right hh (by norm_num))))
  have heq : (H:ℝ)-1 = X := by unfold X; rw [Nat.cast_sub (by omega : 1 ≤ H)]; simp
  rw [heq,w]
  rw [div_eq_mul_inv X (q.totient:ℝ)] at r
  constructor <;> linarith only [r.1,r.2]

def hit (A : Finset ℕ) (n : ℕ) : Prop := ∃ q ∈ A, q ∣ n-1

def count (A : Finset ℕ) (n : ℕ) : ℝ := ∑ q ∈ A, if q ∣ n-1 then 1 else 0

def ok (H : ℕ) (A : Finset ℕ) := ∀ q ∈ A, Nat.Prime q ∧ 2 < q ∧ q^100 ≤ H

theorem small_q {q H : ℕ} (hq : 2 < q) (hx : q^100 ≤ H) : q^4 < H := by
  exact lt_of_lt_of_le (pow_lt_pow_right₀ (by omega : 1 < q) (by decide : 4 < 100)) hx

theorem small_pair {q r H : ℕ} (hq : 2 < q) (hr : 2 < r)
    (hx : q^100 ≤ H) (hy : r^100 ≤ H) : (q*r)^4 < H := by
  rcases le_total q r with h|h
  · have he : (q*r)^4 ≤ r^8 := by
      rw [show 8 = 2*4 by rfl, pow_mul, sq]
      gcongr
    exact lt_of_le_of_lt he ((pow_lt_pow_right₀ (by omega : 1 < r)
      (by decide : 8 < 100)).trans_le hy)
  · have he : (q*r)^4 ≤ q^8 := by
      rw [show 8 = 2*4 by rfl, pow_mul, sq]
      gcongr
    exact lt_of_le_of_lt he ((pow_lt_pow_right₀ (by omega : 1 < q)
      (by decide : 8 < 100)).trans_le hx)

theorem first {H : ℕ} (hap : AP H) {A : Finset ℕ} (ha : ok H A) :
    999/1000 * (H-1:ℝ) * (∑ q ∈ A, w q) ≤
      ∑ n ∈ Ioo 0 H, count A n * vonMangoldt n := by
  simp only [count, sum_mul, ite_mul, one_mul, zero_mul]
  rw [mul_sum, sum_comm (s := Ioo 0 H)]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,hb,hx⟩ := ha q hq
  exact (hap q hp.pos (small_q hb hx)).1

theorem pair_le {H : ℕ} (hh : 3 ≤ H) (hap : AP H) {A : Finset ℕ} (ha : ok H A)
    (q r : ℕ) (hq : q ∈ A) (hr : r ∈ A) :
    (∑ n ∈ Ioo 0 H, (if q ∣ n-1 then (1:ℝ) else 0) *
        (if r ∣ n-1 then (1:ℝ) else 0) * vonMangoldt n) ≤
      1001/1000 * (H-1:ℝ) * (w q*w r + if q=r then w q else 0) := by
  obtain ⟨hp,hb,hx⟩ := ha q hq
  obtain ⟨hp',hb',hy⟩ := ha r hr
  by_cases h : q = r
  · subst r
    have hz : 0 ≤ 1001/1000 * (H-1:ℝ) := by
      have hl : 3 ≤ (H:ℝ) := by exact_mod_cast hh
      linarith
    have hlt := (hap q hp.pos (small_q hb hx)).2
    have he : (∑ n ∈ Ioo 0 H, (if q ∣ n-1 then (1:ℝ) else 0) *
        (if q ∣ n-1 then (1:ℝ) else 0) * vonMangoldt n) = mass H q := by
      apply sum_congr rfl
      intro n _
      by_cases h : q ∣ n-1 <;> simp [h]
    rw [he]; simp only [↓reduceIte]
    exact hlt.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_self_nonneg _)) hz)
  · have hc := (Nat.coprime_primes hp hp').mpr h
    have he : (∑ n ∈ Ioo 0 H, (if q ∣ n-1 then (1:ℝ) else 0) *
        (if r ∣ n-1 then (1:ℝ) else 0) * vonMangoldt n) = mass H (q*r) := by
      apply sum_congr rfl
      intro n _
      have hi : q*r ∣ n-1 ↔ q ∣ n-1 ∧ r ∣ n-1 :=
        ⟨fun hv => ⟨(dvd_mul_right _ _).trans hv,(dvd_mul_left _ _).trans hv⟩,
         fun ⟨hv,hw⟩ => hc.mul_dvd_of_dvd_of_dvd hv hw⟩
      simp only [hi]
      by_cases hn : q ∣ n-1 <;> by_cases hm : r ∣ n-1 <;> simp [hn,hm]
    rw [he]; simp only [h, ↓reduceIte, add_zero]
    have ht := (hap (q*r) (Nat.mul_pos hp.pos hp'.pos) (small_pair hb hb' hx hy)).2
    rwa [show w (q*r) = w q*w r by simp [w, Nat.totient_mul hc, mul_comm]] at ht

theorem second {H : ℕ} (hh : 3 ≤ H) (hap : AP H) {A : Finset ℕ} (ha : ok H A) :
    (∑ n ∈ Ioo 0 H, count A n ^ 2 * vonMangoldt n) ≤
      1001/1000 * (H-1:ℝ) * ((∑ q ∈ A, w q)^2 + ∑ q ∈ A, w q) := by
  let f (q r n : ℕ) := (if q ∣ n-1 then (1:ℝ) else 0) *
    (if r ∣ n-1 then (1:ℝ) else 0) * vonMangoldt n
  let C := 1001/1000 * (H-1:ℝ)
  calc
    _ = ∑ n ∈ Ioo 0 H, ∑ q ∈ A, ∑ r ∈ A, f q r n := by
      simp only [count, sq, sum_mul, mul_sum, f]
      exact sum_congr rfl fun n _ => sum_comm
    _ = ∑ q ∈ A, ∑ r ∈ A, ∑ n ∈ Ioo 0 H, f q r n := by
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_comm
    _ ≤ ∑ q ∈ A, ∑ r ∈ A, C * (w q * w r + if q = r then w q else 0) := by
      exact sum_le_sum fun q hq => sum_le_sum fun r hr => pair_le hh hap ha q r hq hr
    _ = _ := by
      simp only [← mul_sum, sum_add_distrib]
      congr 1
      rw [sq, sum_mul]
      apply congrArg₂ (· + ·)
      · rfl
      · exact sum_congr rfl fun q hq => by simp [hq]

theorem ratio_bound (u z t X : ℝ) (hu : 1/8 ≤ u) (hx : 0 ≤ X)
    (hz : (997/1000) * X * u * (u+1) ≤ (u+1)^2 * z) (ht : t = X / 9 * (997/1000)) :
    t ≤ z := by
  have h0 : 0 < u + 1 := by linarith
  rw [ht]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos h0)).mp
  refine le_trans ?_ hz
  have h := mul_nonneg (mul_nonneg hx h0.le) (show 0 ≤ 8*u-1 by linarith)
  linarith only [h]

open scoped Classical

theorem single {H : ℕ} (hh : 3 ≤ H) (hap : AP H) {A : Finset ℕ} (ha : ok H A)
    (hw : 1/8 ≤ ∑ q ∈ A, (q:ℝ)⁻¹) :
    (H-1:ℝ)/9 * (997/1000) ≤
      ∑ n ∈ Ioo 0 H, if hit A n then vonMangoldt n else 0 := by
  let u := ∑ q ∈ A, w q
  have hu : 1/8 ≤ u := by
    apply hw.trans
    apply sum_le_sum
    intro q hq
    simp only [w, ← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast (Nat.totient_pos.mpr (ha q hq).1.pos))
      (by exact_mod_cast Nat.totient_le q)
  have h0 : 0 ≤ (H-1:ℝ) := by
    have : 3 ≤ (H:ℝ) := by exact_mod_cast hh
    linarith
  apply ratio_bound u _ _ _ hu h0 _ rfl
  have h₁ := mul_le_mul_of_nonneg_left (first hap ha) (show 0 ≤ 2*(u+1) by linarith)
  have h₂ := second hh hap ha
  calc
    _ ≤ 2*(u+1) * (∑ n ∈ Ioo 0 H, count A n * vonMangoldt n) -
        (∑ n ∈ Ioo 0 H, count A n ^ 2 * vonMangoldt n) := by
      unfold u at *
      linarith only [h₁,h₂]
    _ ≤ _ := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      apply sum_le_sum
      intro n _
      by_cases hn : hit A n
      · simp only [hn, ↓reduceIte]
        linarith only [mul_nonneg (sq_nonneg (u+1-count A n))
          (vonMangoldt_nonneg (n := n))]
      · have he : count A n = 0 := sum_eq_zero fun q hq =>
          ite_eq_right (fun h => hn ⟨q,hq,h⟩)
        simp [hn,he]

theorem aggregate {H M k : ℕ} (P : ℕ → Finset ℕ)
    (hh : 20 ≤ H) (hk : 1 ≤ k) (he : M = 10000000*k) (hap : AP H)
    (ho : ∀ i ∈ range M, ok H (P i))
    (hw : ∀ i ∈ range M, (1:ℝ)/8 ≤ ∑ q ∈ P i, (q:ℝ)⁻¹) :
    (H:ℝ)/10 ≤ ∑ n ∈ (Ioo 0 H).filter (fun n =>
      3*k ≤ ((range M).filter fun i => hit (P i) n).card), vonMangoldt n := by
  let F := fun n => ((range M).filter fun i => hit (P i) n).card
  let total := ∑ n ∈ Ioo 0 H, vonMangoldt n
  let Z := ∑ n ∈ (Ioo 0 H).filter (fun n => 3*k ≤ F n), vonMangoldt n
  have ht : total ≤ 1001/1000 * (H-1:ℝ) := by
    have h := (hap 1 (by simp) (by simp; omega)).2
    simpa [total,mass,w] using h
  have hlo : (M:ℝ) * ((H-1:ℝ)/9 * (997/1000)) ≤
      ∑ n ∈ Ioo 0 H, (F n:ℝ) * vonMangoldt n := by
    calc
      _ = ∑ _ ∈ range M, (H-1:ℝ)/9 * (997/1000) := by simp
      _ ≤ ∑ i ∈ range M, ∑ n ∈ Ioo 0 H,
          if hit (P i) n then vonMangoldt n else 0 :=
        sum_le_sum fun i hi => single (by omega) hap (ho i hi) (hw i hi)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n _
        simp only [F, ← sum_filter, sum_const, nsmul_eq_mul]
  have hup : (∑ n ∈ Ioo 0 H, (F n:ℝ) * vonMangoldt n) ≤
      M*Z + (3*(k:ℝ))*total := by
    unfold Z total
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    have lo := vonMangoldt_nonneg (n := n)
    split
    · have hb : F n ≤ M := (card_filter_le _ _).trans_eq (card_range M)
      exact (mul_le_mul_of_nonneg_right (show (F n:ℝ) ≤ M by exact_mod_cast hb) lo).trans
        (le_add_of_nonneg_right (by positivity))
    · rename_i hf
      have hhh : (F n:ℝ) ≤ 3*(k:ℝ) := by exact_mod_cast le_of_not_ge hf
      rw [mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right hhh lo
  have hkl : 0 < (k:ℝ) := by exact_mod_cast hk
  have hkH : 20 ≤ (H:ℝ) := by exact_mod_cast hh
  have hv := (hlo.trans hup).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3*(k:ℝ))) _)
  rw [he,Nat.cast_mul,Nat.cast_ofNat] at hv
  change (H:ℝ)/10 ≤ Z
  apply (mul_le_mul_iff_right₀ hkl).mp
  linarith only [hv,mul_le_mul_of_nonneg_left hkH hkl.le,hkl]

end Hit

open Finset Filter
open scoped Classical
theorem hit_many (hg : Goldbach.GRH) (k : ℕ) (hk : 1 ≤ k)
    (P : ℕ → ℕ → Finset ℕ) (hP : ∀ᶠ H : ℕ in atTop,
      let B := Finset.range (10000000*k)
      (∀ i ∈ B, ∀ q ∈ P H i, Nat.Prime q ∧ 2<q ∧ q^100 ≤ H) ∧
      (∀ i ∈ B, ∀ j ∈ B, i ≠ j → Disjoint (P H i) (P H j)) ∧
      (∀ i ∈ B, (1:ℝ)/8 ≤ ∑ q ∈ P H i, (q:ℝ)⁻¹) ∧
      (∀ i ∈ B, (∑ q ∈ P H i, (q:ℝ)⁻¹) ≤ 3)) :
    ∀ᶠ H : ℕ in atTop,
      (H:ℝ)/10 ≤ ∑ n ∈ (Finset.Ioo 0 H).filter (fun n =>
        3*k ≤ ((Finset.range (10000000*k)).filter
          (fun i => ∃ q ∈ P H i, q ∣ n-1)).card), ArithmeticFunction.vonMangoldt n := by
  filter_upwards [hP, Hit.eventually_ap hg, eventually_ge_atTop 20] with H hp hap hh
  refine le_trans (Hit.aggregate (P H) hh hk rfl hap hp.1 hp.2.2.1) ?_
  apply le_of_eq
  apply sum_congr _ fun _ _ => rfl
  ext n
  simp only [mem_filter]
  have e : ((range (10000000*k)).filter (fun i => Hit.hit (P H i) n)) =
      ((range (10000000*k)).filter (fun i => ∃ q ∈ P H i, q ∣ n-1)) := by
    ext i
    exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h),
      fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩
  rw [e]

end BG53
