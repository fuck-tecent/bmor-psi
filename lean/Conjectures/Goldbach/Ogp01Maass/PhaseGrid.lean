import Conjectures.Goldbach.Ogp01Maass.PhaseClasses
import Conjectures.Goldbach.Ogp01Maass.GridBudget

noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift MaassMode
open scoped ComplexConjugate

def phaseProduct (P : ℝ → ℂ) (d b c q m : ℕ) : ℂ :=
  (P (-((m:ℝ)/q + (b:ℝ)/d)) - P (-((m:ℝ)/q + (c:ℝ)/d))) * conj (P (-((m:ℝ)/q)))

def packetWeight (a : ℕ → ℂ) (W : ℝ → ℝ) (n : ℕ) := W n ^ 2 * ‖a n‖^2

lemma packet_translate (a : ℕ → ℂ) (T : ℕ) (W : ℝ → ℝ) (q m d b : ℕ) :
    packet a T 1 W (-((m:ℝ)/q + (b:ℝ)/d)) =
      ∑ n ∈ Icc 1 T, ((W n:ℂ)*a n*phase d ((n:ℤ)*b)) * phase q ((n:ℤ)*m) := by
  refine sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_one,one_mul,grid_phase,Int.cast_natCast]
  rw [show (n:ℝ)* -(m/q+b/d) = n*(-(b:ℝ)/d) + n*(-(m:ℝ)/q) by ring,e_add]
  ring

lemma packet_at (a : ℕ → ℂ) (T : ℕ) (W : ℝ → ℝ) (q m : ℕ) :
    packet a T 1 W (-((m:ℝ)/q)) =
      ∑ n ∈ Icc 1 T, ((W n:ℂ)*a n) * phase q ((n:ℤ)*m) := by
  simpa only [Nat.cast_zero,div_one,zero_div,add_zero,mul_zero,phase_zero,mul_one]
    using packet_translate a T W q m 1 0

set_option maxHeartbeats 800000 in
lemma phase_grid (a : ℕ → ℂ) (T : ℕ) (W : ℝ → ℝ) (d b c D : ℕ) (hD : T ≤ D) :
    ∃ t : ℤ → ℂ,
      fourierMass (Icc 1 T) (packetWeight a W) d b -
      fourierMass (Icc 1 T) (packetWeight a W) d c = t 0 ∧
      ∀ q : ℕ, evaluate D t q = phaseProduct (packet a T 1 W) d b c q := by
  let S := Icc 1 T ×ˢ Icc 1 T
  let k := fun v : ℕ × ℕ => (v.1:ℤ) - v.2
  let A := fun n : ℕ => (W n:ℂ) * a n
  let B := fun n : ℕ => A n * phase d ((n:ℤ)*b) - A n * phase d ((n:ℤ)*c)
  let w := fun v : ℕ × ℕ => B v.1 * conj (A v.2)
  have hm (v) (hv : v ∈ S) : k v ∈ spectrum D := by
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    have h₁ := (mem_Icc.mp hi).2
    have h₂ := (mem_Icc.mp hj).2
    rw [DeltaShift.spectrum,mem_Icc]
    unfold k
    omega
  refine ⟨fun j => ∑ v ∈ S.filter (fun v => k v = j), w v, ?_, ?_⟩
  · dsimp only [S]
    rw [fourierMass,fourierMass,← sum_sub_distrib,sum_filter,sum_product]
    refine sum_congr rfl fun n hn => ?_
    rw [sum_eq_single_of_mem n hn]
    · simp only [k,sub_self,ite_true,w,B,A,packetWeight,Complex.ofReal_mul,Complex.ofReal_pow,
        map_mul,Complex.conj_ofReal,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
      ring
    · intro j _ hj
      exact (ite_eq_right (show ¬ k (n,j) = 0 from fun he =>
        hj (Int.ofNat_inj.mp (sub_eq_zero.mp he)).symm))
  intro q
  funext m
  rw [phaseProduct,packet_translate,packet_translate,packet_at,← sum_sub_distrib,map_sum,
    sum_mul_sum,evaluate]
  let F := fun v : ℕ × ℕ =>
    (A v.1 * phase d ((v.1:ℤ)*b) * phase q ((v.1:ℤ)*m) -
      A v.1 * phase d ((v.1:ℤ)*c) * phase q ((v.1:ℤ)*m)) *
      conj (A v.2 * phase q ((v.2:ℤ)*m))
  refine Eq.trans (b := ∑ v ∈ S, F v) ?_ (by rw [sum_product])
  rw [← sum_fiberwise_of_maps_to hm F]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun v hv => ?_
  rw [← (mem_filter.mp hv).2]
  rw [show k v * (m:ℤ) = (v.1:ℤ)*m + -((v.2:ℤ)*m) by unfold k; ring,phase_add,phase_neg]
  simp only [F,w,B,map_mul,A]
  ring

end MaassReduction.Harcos
end
