import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanHit
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41

/-! Heath-Brown's uniform rectangular estimate with an arbitrary multiplier.
The scale of the rectangle only uses the bound on its side product. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh
namespace Raw

variable {a : ℤ} {x F G v : ℕ}

private theorem isolate (ha : v.Coprime a.natAbs) (hv : 0 < v) (hG : G.Coprime v) :
    ∃ r : ℕ, r.Coprime v ∧ ∀ n : ℕ,
      err a v (n * G) = (if n % v = r % v then 1 else 0) -
        (if n.Coprime v then 1 else 0) / (v.totient : ℝ) := by
  let _ : NeZero v := ⟨hv.ne'⟩
  let r : ZMod v := (a : ZMod v) * (G : ZMod v)⁻¹
  have hu : IsUnit (a : ZMod v) := by
    rw [ZMod.isUnit_intCast_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact ha
  have hi : IsUnit ((G : ZMod v)⁻¹) :=
    isUnit_of_mul_isUnit_right ((ZMod.coe_mul_inv_eq_one G hG).symm ▸ isUnit_one)
  refine ⟨r.val, ?_, ?_⟩
  · rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hu.mul hi
  intro n
  have hh : hit a v (n * G) = if n % v = r.val % v then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    rw [Mean.hit_residue a hG, ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_zmod_val]
  rw [err, hh, atom]
  by_cases hn : n.Coprime v
  · rw [ite_eq_left (hn.mul_left hG), ite_eq_left hn]
    simp [hit]
  · have ht : ¬ (n*G).Coprime v := fun h => hn h.coprime_mul_right
    rw [ite_eq_right ht, ite_eq_right hn, zero_div]

private theorem nonunit (ha : v.Coprime a.natAbs) (hv : 0 < v) (hG : ¬ G.Coprime v)
    (i j k : ℕ) : err a v (G*i*j*k) = 0 := by
  have hn : ¬ (G*i*j*k).Coprime v := by simp [Nat.coprime_mul_iff_left, hG]
  rw [err, Mean.hit_eq_atom hv ha]
  simp [atom, hn]

private theorem principal_sum (hv : 0 < v) (n : ℕ) :
    (∑ b ∈ (range v).filter v.Coprime, if n % v = b % v then (1:ℝ) else 0) =
      if n.Coprime v then 1 else 0 := by
  let U := (range v).filter v.Coprime
  have hm : n % v ∈ U ↔ n.Coprime v := by
    rw [mem_filter, mem_range, and_iff_right (Nat.mod_lt n hv), Nat.coprime_comm,
      Nat.Coprime, Nat.Coprime, (Nat.mod_modEq n v).gcd_eq]
  calc
    _ = ∑ b ∈ U, if n % v = b then (1:ℝ) else 0 := by
      exact sum_congr rfl fun b hb => by rw [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)]
    _ = _ := by
      rw [sum_ite_eq U (n % v) (fun _ => (1:ℝ))]
      exact if_congr hm rfl rfl

private theorem unit_bound (ha : v.Coprime a.natAbs) (hv : 0 < v) (hG : G.Coprime v)
    {I J K : Finset ℕ} {B : ℝ}
    (h : ∀ r b : ℕ, r.Coprime v → b.Coprime v →
      |Dwork.Tau.N v r I J K - Dwork.Tau.N v b I J K| ≤ B) :
    |∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, err a v (G*i*j*k)| ≤ B := by
  let U := (range v).filter v.Coprime
  have hcard : U.card = v.totient := (Nat.totient_eq_card_coprime v).symm
  have hφ : (0:ℝ) < v.totient := by exact_mod_cast Nat.totient_pos.mpr hv
  obtain ⟨r,hr,he⟩ := isolate ha hv hG
  have havg (i j k : ℕ) : err a v (G*i*j*k) * (v.totient : ℝ) =
      ∑ b ∈ U, ((if i*j*k % v = r % v then (1:ℝ) else 0) -
        (if i*j*k % v = b % v then 1 else 0)) := by
    rw [show G*i*j*k = i*j*k*G by ac_rfl, he, sum_sub_distrib, sum_const, nsmul_eq_mul,
      hcard, principal_sum hv, sub_mul, div_mul_cancel₀ _ hφ.ne', mul_comm]
  have hav : (∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, err a v (G*i*j*k)) * (v.totient : ℝ) =
      ∑ b ∈ U, (Dwork.Tau.N v r I J K - Dwork.Tau.N v b I J K) := by
    simp only [sum_mul, havg, Dwork.Tau.N, ← sum_sub_distrib]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  apply le_of_mul_le_mul_right _ hφ
  rw [← abs_of_pos hφ, ← abs_mul, hav, abs_of_pos hφ]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _b ∈ U, B := sum_le_sum fun b hb => h r b hr (mem_filter.mp hb).2.symm
    _ = _ := by rw [sum_const, nsmul_eq_mul, hcard, mul_comm]

private theorem scale (h : TriRange x F v a) (h₂ : 2 ≤ L x) :
    2 ≤ x / F ∧ (x:ℝ) ^ (0.991:ℝ) ≤ (↑(x / F : ℕ) : ℝ) ∧
      (v:ℝ) ≤ (↑(x / F : ℕ) : ℝ) ^ ((21:ℝ) / 41 - 0.004) := by
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h.hx)
  have hxp : (0:ℝ) < x := zero_lt_one.trans_le hx
  have hb : 2 ≤ (x:ℝ) ^ (0.001:ℝ) :=
    h₂.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hbig : 2 ≤ (x:ℝ) ^ (0.991:ℝ) :=
    hb.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have hf : (0:ℝ) < F := by exact_mod_cast h.hf
  have he : 2 * (x:ℝ) ^ (0.991:ℝ) < (↑(x / F : ℕ) : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_right _ hf.le
    calc
      _ ≤ (x:ℝ) ^ (0.001:ℝ) * (x:ℝ) ^ (0.991:ℝ) * (x:ℝ) ^ (0.008:ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hb (by positivity)) h.small
          (by positivity) (by positivity)
      _ = x := by
        rw [← Real.rpow_add hxp, ← Real.rpow_add hxp,
          show (0.001:ℝ) + 0.991 + 0.008 = 1 by norm_num, Real.rpow_one]
      _ < _ := by
        rw [mul_comm]
        exact_mod_cast Nat.lt_mul_div_succ x h.hf
  have hX : (x:ℝ) ^ (0.991:ℝ) ≤ (↑(x / F : ℕ) : ℝ) := by linarith
  refine ⟨by exact_mod_cast hbig.trans hX, hX, h.cap.trans ?_⟩
  calc
    _ ≤ (x:ℝ) ^ (0.001:ℝ) * (Real.sqrt x * L x ^ 500) :=
      mul_le_mul_of_nonneg_right hb (by unfold L; positivity)
    _ ≤ ((x:ℝ) ^ (0.991:ℝ)) ^ ((21:ℝ) / 41 - 0.004) := by
      rw [Real.sqrt_eq_rpow, l_pow, ← Real.rpow_add hxp, ← Real.rpow_add hxp,
        ← Real.rpow_mul hxp.le]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hX (by norm_num)

private theorem pay (h : TriRange x F v a)
    (hX : (x:ℝ) ^ (0.991:ℝ) ≤ (↑(x / F : ℕ) : ℝ)) {C : ℝ} (hc : 0 < C) (hC : C ≤ L x) :
    C * ((↑(x / F : ℕ) : ℝ) / v) * (↑(x / F : ℕ) : ℝ) ^ (-(0.002:ℝ)) ≤
      (x:ℝ) / F / v / L x ^ 20000 := by
  have hx : (1:ℝ) ≤ x := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) h.hx)
  have hf : (0:ℝ) < F := by exact_mod_cast h.hf
  have hl : 0 < L x := zero_lt_one.trans_le (one_le_L (Nat.one_le_of_lt h.hx))
  have hX' : (0:ℝ) < (↑(x / F : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hX
  have hd : C * L x ^ 20000 ≤ (↑(x / F : ℕ) : ℝ) ^ (0.002:ℝ) := by
    calc
      _ ≤ L x * L x ^ 20000 := mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ ((x:ℝ) ^ (0.991:ℝ)) ^ (0.002:ℝ) := by
        rw [← pow_succ', l_pow, ← Real.rpow_mul (Nat.cast_nonneg x)]
        exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hX (by norm_num)
  have hq : (↑(x / F : ℕ) : ℝ) ≤ (x:ℝ) / F := by
    rw [le_div_iff₀ hf]
    exact_mod_cast Nat.div_mul_le_self x F
  rw [Real.rpow_neg hX'.le, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm C, mul_comm (C * _)]
  exact mul_le_mul (div_le_div_of_nonneg_right hq (by positivity)) hd
    (by positivity) (by positivity)

end Raw

open Dwork.Tau in
theorem tri_raw : TriRaw := by
  have hb : BoxSaving (21 / 41 - 0.004) 0.002 := by
    have h := hb_uniform_box (principal_of_cubic cubic) small large_hb
      (ε := 0.004) (by norm_num)
    rwa [show min (0.004 : ℝ) (1 / 10) / 2 = 0.002 by norm_num] at h
  obtain ⟨C,hC,hbox⟩ := hb
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop C),
    tendsto_L.eventually (eventually_ge_atTop 2)] with x hc h₂
  intro F v a h G l₁ u₁ l₂ u₂ l₃ u₃ hu
  have hl : 0 < L x := lt_of_lt_of_le (by norm_num) h₂
  have hv := h.hv
  by_cases hv' : 2 ≤ v
  case neg =>
    have hone : v = 1 := by omega
    subst v
    have hz (n : ℕ) : err a 1 n = 0 := by
      rw [err, Mean.hit_eq_atom hv h.unit, sub_self]
    simp only [hz, sum_const_zero, abs_zero]
    positivity
  by_cases hG : G.Coprime v
  case neg =>
    simp only [Raw.nonunit h.unit hv hG, sum_const_zero, abs_zero]
    positivity
  obtain ⟨hX, hlarge, hcap⟩ := Raw.scale h h₂
  have hprod : u₁ * u₂ * u₃ ≤ x / F := by
    apply (Nat.le_div_iff_mul_le h.hf).mpr
    rwa [mul_comm, ← mul_assoc, ← mul_assoc]
  exact (Raw.unit_bound h.unit hv hG
    (hbox _ _ l₁ u₁ l₂ u₂ l₃ u₃ hX hv' hcap hprod)).trans (Raw.pay h hlarge hC hc)

end TDAP.Mesh
end
