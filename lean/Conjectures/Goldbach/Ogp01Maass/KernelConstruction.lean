import Conjectures.Goldbach.Ogp01Maass.KernelWeights
import Conjectures.Goldbach.Ogp01Maass.KernelScales

noncomputable section
namespace MaassReduction.Harcos.KernelAux
open Finset Filter MaassMode
open scoped Topology ContDiff

lemma size_bound {f : ℂ → ℂ} (w : Window f) {m i : ℕ} (hi : i ∈ range m)
    {R : ℝ} (h : Real.sqrt (w.b^m) ≤ 2*w.b*R^215) :
    Real.sqrt (w.size i) ≤ 2*w.b*R^215 :=
  (Real.sqrt_le_sqrt (pow_le_pow_right₀ w.hb.le (mem_range.mp hi))).trans h

-- After multiplying by the square root of the scale, the cusp cost loses
-- only one of the two powers of decay from the second difference.
lemma height_weight {f : ℂ → ℂ} (w : Window f) {m i : ℕ} (hi : i ∈ range m)
    {R K P : ℝ} (hr : 1 ≤ R) (hk : 0 < K)
    (hp : K*(2*w.b + heightConst w.z) ≤ P)
    (h : Real.sqrt (w.b^m) ≤ 2*w.b*R^215)
    {r q : ℕ} (hd : 0 < r) (hq : (q:ℝ) ≤ R^257) (t : ℝ) :
    Real.sqrt (w.size i)*(K * cost q r ((w.node i+t)/r)) ≤
      P*R^257*(1+w.size i*|t|) := by
  have hb := zero_lt_one.trans w.hb
  have hy := w.size_pos i
  have hh : 0 ≤ heightConst w.z := by unfold heightConst; positivity
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (height_bound w.hz (w.size_ge i) hd t) hk.le).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ K*(2*w.b*R^257+R^257*heightConst w.z) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        ((size_bound w hi h).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hr (by decide)) (by positivity)))
        (mul_le_mul_of_nonneg_right hq hh)) hk.le
    _ = K*(2*w.b+heightConst w.z)*R^257 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp (by positivity)

lemma plain_weight {f : ℂ → ℂ} (w : Window f) {m i : ℕ} (hi : i ∈ range m)
    {R J P : ℝ} (hr : 1 ≤ R) (hj : 0 < J)
    (hp : J*(2*w.b) ≤ P)
    (h : Real.sqrt (w.b^m) ≤ 2*w.b*R^215) (t : ℝ) :
    Real.sqrt (w.size i)*J ≤ P*R^215*(1+w.size i*|t|) := by
  have hy := w.size_pos i
  have hb := zero_lt_one.trans w.hb
  have hp' : 0 ≤ P := le_trans (by positivity) hp
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
    (by simp; positivity : 1 ≤ 1+w.size i*|t|))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (size_bound w hi h) hj.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp (by positivity))

lemma finish_sum {A M P R m : ℝ} (h : 2*A*P*(m+1)^2*M^2 ≤ R) (hr : 2 ≤ R) (k : ℕ) :
    1 + A*(m+1)^2*M^2*(P*R^k) ≤ R^(k+1) := by
  have h₁ : 1 ≤ R := by linarith
  have he := mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans h₁) k)
  have hh := one_le_pow₀ h₁ (n := k)
  have hl := mul_le_mul hr hh zero_le_one (zero_le_one.trans h₁)
  rw [pow_succ R k]
  linarith only [he,hl]


end MaassReduction.Harcos.KernelAux
end

namespace MaassReduction
open Harcos Harcos.KernelAux Filter Finset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem construct_all :
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
    Form χ f a → Normalized f a → MaassMode.LinearSecond a →
    ∀ D : ℕ → ℝ, ∀ J K : ℝ, 0 < J → 0 < K → ∃ k L : ℕ, ∀ R : ℕ, L ≤ R →
    ∀ U M : ℝ, (R:ℝ)^430 ≤ U → U ≤ 2*(R:ℝ)^430 → 1 ≤ M → M^k ≤ U →
    ∀ T r : ℕ, 0 < r → (r:ℝ) ≤ M → (r:ℝ)*T ≤ U → ∀ W : ℝ → ℝ, Test D M U W →
    (∀ n : ℕ, T < n → W (r*n) = 0) →
    N*r ≤ R^254 ∧ KernelBudget f r R T J K W := by
  intro N χ f a H hn _ D J K hj hk
  obtain ⟨w⟩ := window_exists H hn
  obtain ⟨C,hc,hd⟩ := w.decay_all D
  -- A pays for both geometric sums. P bounds the two weights after
  -- extracting the powers of R belonging to the height and the modulus.
  let A := 48*w.b*C
  let P := max (J*(2*w.b)) (K*(2*w.b+heightConst w.z))
  have hb := zero_lt_one.trans w.hb
  have hA : 0 < A := by unfold A; positivity
  have hp : 0 < P := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨L,hL⟩ := KernelAux.scales w.hb (show 0 < 2*A*P by positivity) N
  refine ⟨1724,L,?_⟩
  intro R hR U M hu hv hm hm' T r hr hrM hrU W ht hend
  obtain ⟨m,h₂,hN,hM,hcover,hsize,hcost⟩ := hL R hR M hm (hm'.trans hv)
  have h₁ : 1 ≤ (R:ℝ) := by linarith
  have hu' : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hnr : (N:ℝ)*r ≤ (R:ℝ)^254 := by
    refine (mul_le_mul hN (hrM.trans hM) (by positivity) (by positivity)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ h₁ (by decide)
  refine ⟨by exact_mod_cast hnr,range m,w.node,w.seq W r,fun i _ => w.node_pos i,?_,?_⟩
  · intro n hn'
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn'
    have hnU : (n:ℝ) ≤ U := (Nat.cast_le.mpr hhi).trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg T) hr').trans hrU)
    exact w.reconstruct W r m n hlo
      ((mul_le_mul_of_nonneg_left (hnU.trans hv) hb.le).trans hcover)
  -- One mesh threshold serves every scale and every allowed q.
  have hdec := hd ht hm hu' hr hend
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (w.b^m)] with l hl
  constructor
  · have hplain := w.weighted (F := fun _ => J) (X := P*(R:ℝ)^215) hc
      (by positivity) hl hdec (fun i hi j => ⟨hj.le,
        plain_weight w hi h₁ hj (le_max_left _ _) hsize (mesh l j)⟩)
    exact (add_le_add_right hplain 1).trans (finish_sum hcost h₂ 215)
  · intro q _ hq
    have hweight := w.weighted
      (F := fun v => K * Harcos.cost q r (sampleZ r l w.node v))
      (X := P*(R:ℝ)^257) hc (by positivity) hl hdec (fun i hi j => by
        refine ⟨?_,height_weight w hi h₁ hk (le_max_right _ _) hsize
          hr (by exact_mod_cast hq : (q:ℝ) ≤ (R:ℝ)^257) (mesh l j)⟩
        unfold Harcos.cost
        positivity)
    refine hweight.trans (le_trans ?_ (pow_le_pow_right₀ h₁ (by decide : 258 ≤ 259)))
    exact (le_add_of_nonneg_left zero_le_one).trans (finish_sum hcost h₂ 257)

theorem construct_kernel : Harcos.KernelInput := by
  intro N χ f a H hn ha D J K hj hk
  obtain ⟨k,L,h⟩ := construct_all H hn ha D J K hj hk
  refine ⟨k,L,?_⟩
  intro R hR U M hu hv hm hm' T r hr
  exact h R hR U M hu hv hm hm' T r hr.1.pos hr.2.2.2.1 hr.2.2.2.2

end MaassReduction
