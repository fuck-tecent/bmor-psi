import Conjectures.Goldbach.Ogp01Maass.CuspSpectrum
import Conjectures.Goldbach.Ogp01Maass.GridIdentity

noncomputable section
namespace MaassReduction.Harcos
open DeltaShift Finset
open scoped ComplexConjugate

-- Mixed version of DeltaShift.dual_sum_le from
-- Conjectures.Goldbach.Anon01Shift.Modular by lovelytoady.
theorem mixed_sum {q : ℕ} {b : ℤ} (hq : q.Prime) (hb : ¬(q:ℤ) ∣ b)
    {B : ℝ} (hB : 0 ≤ B) {u v : ℕ → ℂ} (hsu : Spectrum q u B) (hsv : Spectrum q v B) :
    ‖∑ m ∈ Icc 1 (q-1), phase q (-b*m) * (u m * conj (v m))‖ ≤
      2 * Real.sqrt q * B * B := by
  obtain ⟨c,hc,huc⟩ := hsu
  obtain ⟨d,hd,hvd⟩ := hsv
  let E (i j m : ℕ) := phase q (-b*m + ((i:ℤ)-j)*invLift q m)
  have hex (m : ℕ) (hm : m ∈ Icc 1 (q-1)) :
      phase q (-b*m) * (u m * conj (v m)) =
      ∑ i ∈ range q, ∑ j ∈ range q, c i * conj (d j) * E i j m := by
    obtain ⟨hm1,hmq⟩ := mem_Icc.mp hm
    have hm' : m < q := by omega
    rw [huc m hm1 hm',hvd m hm1 hm',map_sum,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold E
    rw [map_mul, ← phase_neg,phase_add,sub_mul,sub_eq_add_neg,phase_add]
    ring
  rw [sum_congr rfl hex,mul_assoc (2*Real.sqrt q)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul hc hd
    (sum_nonneg fun _ _ => norm_nonneg _) hB) (by positivity : 0 ≤ 2 * Real.sqrt q))
  rw [sum_comm,sum_mul_sum,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [sum_comm,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sum,norm_mul,norm_mul,Complex.norm_conj,mul_comm (2 * Real.sqrt q)]
  exact mul_le_mul_of_nonneg_left (kloosterman hq hb ((i:ℤ)-j)) (by positivity)

theorem mixed_average {q : ℕ} {b : ℤ} (hq : q.Prime) (hb : ¬(q:ℤ) ∣ b)
    {A B : ℝ} (ha : 1 ≤ A) (hB : 0 ≤ B) {u v u' v' : ℕ → ℂ}
    (hu : ∀ m, ‖u m‖ ≤ A) (hv : ∀ m, ‖v m‖ ≤ A)
    (heu : ∀ m, ‖u m - u' m‖ ≤ 1) (hev : ∀ m, ‖v m - v' m‖ ≤ 1)
    (hsu : Spectrum q u' B) (hsv : Spectrum q v' B) :
    ‖average q (fun m : ℕ => phase q (-b*m) * (u m * conj (v m)))‖ ≤
      A*A/q + (2 * Real.sqrt q * B * B)/q + 3*A := by
  have hA := zero_lt_one.trans_le ha
  refine average_bound hq.pos _ (fun m => phase q (-b*m) * (u' m * conj (v' m)))
    ?_ (mixed_sum hq hb hB hsu hsv) (by positivity) ?_
  · rw [norm_mul,phase_norm,one_mul,norm_mul,Complex.norm_conj]
    exact mul_le_mul (hu _) (hv _) (norm_nonneg _) hA.le
  intro m _ _
  rw [← mul_sub,norm_mul,phase_norm,one_mul]
  have hv' : ‖v' m‖ ≤ A + 1 := by
    have h := norm_sub_le (v m) (v m - v' m)
    rw [sub_sub_cancel] at h
    exact h.trans (add_le_add (hv m) (hev m))
  rw [show u m * conj (v m) - u' m * conj (v' m) =
    u m * conj (v m - v' m) + (u m - u' m) * conj (v' m) by rw [map_sub]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  exact (add_le_add (mul_le_mul (hu m) (hev m) (norm_nonneg _) hA.le)
    (mul_le_mul (heu m) hv' (norm_nonneg _) zero_le_one)).trans (by linarith)

end MaassReduction.Harcos
end
