import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshEdge
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APNearSum

/-! Sum the estimates for individual moduli over the smooth window. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

open TDAP.Complete

private theorem transpose (I J K S : Finset ℕ) (w : ℕ → ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, w i j k * ∑ q ∈ S, c q * g q i j k) =
    ∑ q ∈ S, c q * ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, w i j k * g q i j k := by
  simp_rw [mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext j
    rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun q _ => mul_left_comm _ _ _

private theorem cop_cap {x c b Q : ℕ} {a : ℤ} (p : Basic x a c b) (hQ : Near x Q)
    (q : ℕ) (hq : q ≤ 2 * Q) : 1 ≤ cop a c ∧ cop a c * q ≤ x ^ 10 := by
  have hx := p.hx
  have ht : Q ≤ x := by
    exact_mod_cast hQ.2.trans (sqrt_le_X (by omega))
  obtain ⟨hp,hu⟩ := cop_size p
  have hu' : cop a c ≤ x^4 := by exact_mod_cast hu
  refine ⟨hp, ?_⟩
  calc
    _ ≤ x^4 * (x*x) := Nat.mul_le_mul hu' (hq.trans (Nat.mul_le_mul hx ht))
    _ = x^6 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

theorem tri_pay (h : TriKer) : ∀ᶠ x : ℕ in atTop, ∀ {Q c b : ℕ} {a : ℤ},
    Basic x a c b → Near x Q → ∀ r : ℝ, SmoothTriple x (cop a c) (kernel x Q c b a r) := by
  filter_upwards [h, tendsto_L.eventually_ge_atTop 2] with x ht hL
  intro Q c b a p hQ r F l₁ u₁ l₂ u₂ l₃ u₃ hf hs hx b₁ b₂ b₃
  let S := mods a c b Q (2*Q)
  let aux := fun q => ∑ i ∈ piece (cop a c) l₁ u₁, ∑ j ∈ piece (cop a c) l₂ u₂,
    ∑ k ∈ piece (cop a c) l₃ u₃,
    wt (some b₁) i * wt (some b₂) j * wt (some b₃) k *
      ker (Z x) a q (F * i * j * k)
  have hq0 : 0 < Q := (hQ.bounds p.hx).1
  have hl : 1 ≤ L x := by linarith
  have hl0 := zero_lt_one.trans_le hl
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hq0
  have hc : (S.card:ℝ) ≤ 2 * Q := by
    have hs' : S ⊆ Icc Q (2*Q) := filter_subset _ _
    have hsc : S.card ≤ 2*Q := (card_le_card hs').trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast hsc
  have hb (q : ℕ) (hm : q ∈ S) : |aux q| ≤ (x:ℝ) / F / Q / L x ^ 10000 := by
    obtain ⟨hq',hp,ha,_⟩ := mem_filter.mp hm
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hq'
    have htq : TriRange x F q a := ⟨p.hx,hf,hs,hp,by
      exact (show (q:ℝ) ≤ 2 * Q by exact_mod_cast hhi).trans
        (mul_le_mul_of_nonneg_left hQ.2 (by norm_num)),ha⟩
    obtain ⟨hd,hdq⟩ := cop_cap p hQ q hhi
    refine (ht htq _ hd hdq l₁ u₁ l₂ u₂ l₃ u₃ hx b₁ b₂ b₃).trans ?_
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hq
      (Nat.cast_le.mpr hlo)) (by positivity)
  unfold kernel
  rw [transpose]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul S _
    ((x:ℝ) / F / Q / L x ^ 10000) (fun q hm => ?_)).trans ?_)
  · rw [abs_mul]
    have hcut := cut_bound (L x ^ 10000) r ((q:ℝ)/Q)
    rw [abs_of_nonneg hcut.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hcut.2).trans (hb q hm)
  rw [nsmul_eq_mul]
  calc
    _ ≤ L x * Q * ((x:ℝ) / F / Q / L x ^ 10000) :=
      mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_right hL hq.le)) (by positivity)
    _ = (x:ℝ) / F / L x ^ 9999 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ hl (by decide))


end TDAP.Mesh
end
