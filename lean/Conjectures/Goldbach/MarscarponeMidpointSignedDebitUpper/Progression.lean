import Mathlib
import Main
import Conjectures.Goldbach.FrontierGrhMediumZones
import Conjectures.EmberEdisonNumberTheory.MarscarponeMidpointMarkedSharp.MidpointTimofeev

namespace SignedDebit
open Finset Filter MidpointSeed
open scoped Classical
noncomputable section

def psi (m : ℕ) (a : ZMod m) (t : ℝ) : ℝ :=
  ∑ k ∈ (range (⌊t⌋₊ + 1)).filter (fun k : ℕ => (k : ZMod m) = a),
    ArithmeticFunction.vonMangoldt k

theorem psi_sub (m : ℕ) (a : ZMod m) (u v : ℝ) (hv : 0 ≤ v) :
    intervalPsi u v m a = psi m a (u+v) - psi m a u := by
  have h := Nat.floor_mono (le_add_of_nonneg_right hv : u ≤ u+v)
  have he : Ioc ⌊u⌋₊ ⌊u+v⌋₊ = Ico (⌊u⌋₊+1) (⌊u+v⌋₊+1) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  unfold intervalPsi psi
  rw [he, sum_filter, sum_Ico_eq_sub _ (by omega), sum_filter, sum_filter]

theorem uniform_psi :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 4 ≤ x → 1 ≤ Real.log x →
      ∀ m : ℕ, 0 < m → m ≤ x → ∀ a : ZMod m, IsUnit a →
        ∀ t : ℝ, 2 ≤ t → t ≤ 2*x →
          |psi m a t - t / m.totient| ≤ C * Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨C, hC, h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨18*C+1, by positivity, ?_⟩
  intro x hx hL m hm hmx a ha t ht htx
  let : NeZero m := ⟨hm.ne'⟩
  have hc : Nat.Coprime a.val m := (ZMod.isUnit_iff_coprime _ _).mp (by
    rw [ZMod.natCast_zmod_val]; exact ha)
  have hx' : (4:ℝ) ≤ x := by exact_mod_cast hx
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmx' : (m:ℝ) ≤ x := by exact_mod_cast hmx
  have hT : 2 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hT' : (2:ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hT
  have hu := Nat.floor_le (by linarith : 0 ≤ t)
  have ha' : ∀ k : ℕ, (k : ZMod m) = a ↔ k % m = a.val % m := by
    intro k
    rw [Nat.mod_eq_of_lt (ZMod.val_lt a), ← ZMod.val_natCast, (ZMod.val_injective m).eq_iff]
  have he : psi m a t =
      ∑ k ∈ (range (⌊t⌋₊+1)).filter (fun k : ℕ => k % m = a.val % m),
        ArithmeticFunction.vonMangoldt k := by
    unfold psi
    congr 1
    ext k
    simp only [mem_filter,ha']
  have hprod : 2 * (m:ℝ) * ⌊t⌋₊ ≤ (x:ℝ)^3 := by
    calc
      _ ≤ 2 * (x:ℝ) * (2*x) := by gcongr; exact hu.trans htx
      _ = 4 * (x:ℝ)^2 := by ring
      _ ≤ (x:ℝ) * x^2 := by gcongr
      _ = _ := by ring
  have hl : Real.log (2 * (m:ℝ) * ⌊t⌋₊) ≤ 3 * Real.log x := by
    simpa using Real.log_le_log (by positivity) hprod
  have hl' : 0 ≤ Real.log (2 * (m:ℝ) * ⌊t⌋₊) := Real.log_nonneg (by nlinarith)
  have hs : Real.sqrt ⌊t⌋₊ ≤ 2 * Real.sqrt x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg x)]
    linarith
  have h₁ : |psi m a t - (⌊t⌋₊:ℝ) / m.totient| ≤
      C * (2*Real.sqrt x) * (3 * Real.log x)^2 := by
    rw [he]
    exact (h m a.val _ hm hc hT).trans (by gcongr)
  have hφ : (1:ℝ) ≤ m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have h₂ : |(⌊t⌋₊:ℝ) / m.totient - t / m.totient| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos (by linarith : (0:ℝ) < m.totient),
      abs_of_nonpos (sub_nonpos.mpr hu)]
    exact (div_le_one (by linarith)).mpr (by linarith [Nat.lt_floor_add_one t])
  have h₃ : 1 ≤ Real.sqrt x * Real.log x ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) (one_le_pow₀ hL)
  exact (abs_sub_le _ ((⌊t⌋₊:ℝ) / m.totient) _).trans (by linarith only [h₁,h₂,h₃])

theorem timofeev : TimofeevEstimate := by
  obtain ⟨C,hC,h⟩ := uniform_psi
  intro A hA
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with x hx hL
  change 1 ≤ Real.log x at hL
  intro y _ hy Q hQ
  have hx' : (4:ℝ) ≤ x := by exact_mod_cast hx
  have hlog : 0 < Real.log x := by linarith
  have hS : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hpow : 1 ≤ (Real.log x)^(A+64) := Real.one_le_rpow hL (by linarith)
  have hb := (le_div_iff₀ (by positivity)).mp hQ
  have hqx : Q ≤ x := by
    have hh : (Q:ℝ) ≤ x := (le_mul_of_one_le_right (Nat.cast_nonneg Q)
      (one_le_mul_of_one_le_of_one_le hS hpow)).trans (hb.trans hy)
    exact_mod_cast hh
  refine ⟨fun _ => 2*C*Real.sqrt x*Real.log x ^ 2, fun _ => by positivity, ?_, ?_⟩
  · intro m hm hmq a ha u v hu hux hv hvy
    have hp := h x hx hL m hm (hmq.trans hqx) a ha
    have hl := hp u (by linarith) (by linarith)
    have hr := hp (u+v) (by linarith) (by linarith)
    rw [psi_sub _ _ _ _ hv, show psi m a (u+v) - psi m a u - v / m.totient =
      (psi m a (u+v) - (u+v) / m.totient) - (psi m a u - u / m.totient) by ring]
    exact (abs_sub _ _).trans (by linarith only [hl,hr])
  · rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    have hr : Real.log x ^ 2 * (Real.log x)^A ≤ (Real.log x)^(A+64) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hlog]
      apply Real.rpow_le_rpow_of_exponent_le hL
      norm_num
      linarith
    calc
      _ = 2*C * (Q * (Real.sqrt x * (Real.log x ^ 2 * (Real.log x)^A))) := by ring
      _ ≤ 2*C * (Q * (Real.sqrt x * (Real.log x)^(A+64))) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

end
end SignedDebit
