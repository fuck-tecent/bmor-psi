import Conjectures.Goldbach.Anon16Fermat5p7.Part030
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
namespace Fermat57.Dyadic
open Polynomial IntermediateField
local instance twoA : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {L : Type*} [NormedField L] [NormedAlgebra ℚ_[2] L]

def Approx (H : IntermediateField ℚ_[2] L) (u : L) : Prop :=
  ∃ z ∈ H, ‖z‖ ≤ 1 ∧ ‖u-z^2‖ ≤ 1/2

def Near (H : IntermediateField ℚ_[2] L) (u : L) : Prop :=
  ∃ z ∈ H, z ≠ 0 ∧ ‖u/z^2-1‖ ≤ 1/2

theorem int_idem (c : ℤ_[2]) : ‖c-c^2‖ ≤ 1/2 := by
  have hmem : c-c^2 ∈ RingHom.ker (PadicInt.toZMod (p:=2)) := by
    rw [RingHom.mem_ker, map_sub, map_pow]
    exact (by decide : ∀ d : ZMod 2, d-d^2=0) _
  rw [PadicInt.ker_toZMod] at hmem
  have hlt := (PadicInt.not_isUnit_iff (z:=c-c^2)).mp hmem
  have h := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (c-c^2) 0).mp
    (by rw [zpow_zero]; exact hlt)
  norm_num at h
  exact h

theorem padic_idem (a : ℚ_[2]) (ha : ‖a‖ ≤ 1) : ‖a-a^2‖ ≤ 1/2 := by
  let c : ℤ_[2] := ⟨a,ha⟩
  have h := int_idem c
  rw [PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_pow] at h
  exact h

variable {H : IntermediateField ℚ_[2] L} {u v : L}

theorem Approx.coeff (H : IntermediateField ℚ_[2] L) (a : ℚ_[2]) (ha : ‖a‖ ≤ 1) :
    Approx H (algebraMap ℚ_[2] L a) := by
  refine ⟨_, H.algebraMap_mem a, ?_, ?_⟩
  · rw [norm_algebraMap,norm_one,mul_one]; exact ha
  · rw [← map_pow, ← map_sub, norm_algebraMap,norm_one,mul_one]
    exact padic_idem a ha

theorem Approx.sq {u : L} (h : u ∈ H) (hv : ‖u‖ ≤ 1) : Approx H (u^2) :=
  ⟨u,h,hv,by rw [sub_self,norm_zero]; norm_num⟩

variable [IsUltrametricDist L]

omit [NormedAlgebra ℚ_[2] L] in
theorem small_add {a b : L} (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1/2) :
    ‖a+b‖ ≤ 1/2 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

omit [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L] in
theorem small_mul {a b : L} (ha : ‖a‖ ≤ 1/2) (hb : ‖b‖ ≤ 1) :
    ‖a*b‖ ≤ 1/2 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans ha

theorem Approx.add (hu : Approx H u) (hv : Approx H v) : Approx H (u+v) := by
  obtain ⟨a,ha,h1,h2⟩ := hu
  obtain ⟨b,hb,h3,h4⟩ := hv
  refine ⟨a+b, add_mem ha hb, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h3), ?_⟩
  rw [show u+v-(a+b)^2 = (u-a^2)+(v-b^2)-2*a*b by ring]
  exact small_diff (small_add h2 h4) (small_mul (small_mul norm_two.le h1) h3)

theorem Approx.mul (hu : Approx H u) (hv : Approx H v) : Approx H (u*v) := by
  obtain ⟨a,ha,h1,h2⟩ := hu
  obtain ⟨b,hb,h3,h4⟩ := hv
  have hv' : ‖v‖ ≤ 1 := by
    have he := IsUltrametricDist.norm_add_le_max (v-b^2) (b^2)
    rw [sub_add_cancel,norm_pow] at he
    exact he.trans (max_le (by linarith) (pow_le_one₀ (norm_nonneg _) h3))
  refine ⟨a*b, mul_mem ha hb, ?_, ?_⟩
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) h3).trans h1
  · rw [show u*v-(a*b)^2 = (u-a^2)*v+(v-b^2)*a^2 by ring]
    exact small_add (small_mul h2 hv') (small_mul h4 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h1))

theorem Approx.range_sum {f : ℕ → L} (n : ℕ) (h : ∀ i < n, Approx H (f i)) :
    Approx H (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero =>
      simp only [Finset.range_zero,Finset.sum_empty]
      exact ⟨0,zero_mem H,by simp,by norm_num⟩
  | succ n ih =>
      rw [Finset.sum_range_succ]
      exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

omit [NormedAlgebra ℚ_[2] L] [IsUltrametricDist L] in
theorem unscale {a b : L} (hb : b ≠ 0) (hv : ‖b‖ = 1) (h : ‖a-b^2‖ ≤ 1/2) :
    ‖a/b^2-1‖ ≤ 1/2 := by
  rw [div_sub_one (pow_ne_zero _ hb),norm_div,norm_pow,hv,one_pow,div_one]
  exact h

theorem Approx.near (hu : Approx H u) (h : ‖u‖ = 1) : Near H u := by
  obtain ⟨a,ha,h1,h2⟩ := hu
  have hb : ‖a‖ = 1 := by
    by_contra hx
    have hlt := pow_lt_one₀ (norm_nonneg a) (lt_of_le_of_ne h1 hx) (by decide : 2 ≠ 0)
    have hb := IsUltrametricDist.norm_add_le_max (u-a^2) (a^2)
    rw [sub_add_cancel,h,norm_pow] at hb
    exact hb.not_gt (max_lt (by linarith) hlt)
  have hn : a ≠ 0 := norm_pos_iff.mp (by rw [hb]; norm_num)
  exact ⟨a,ha,hn,unscale hn hb h2⟩

end Fermat57.Dyadic
