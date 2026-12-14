import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigChi
import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigNormBasic

/-!
The centered error E is the sum of its punctured version G and one atom at zero.
We expand before dividing by μ so that the coarse bound remains valid at μ = 0.
-/
noncomputable section
namespace TFI.Rig

open Finset
variable {q : ℕ} [Fact q.Prime] {a : ZMod q} {μ H : ℝ} {C : ZMod q → ℝ}

private def E (a : ZMod q) (μ : ℝ) (C : ZMod q → ℝ) (z : ZMod q) :=
  C z - μ * D a z

private theorem E_split (a : ZMod q) (μ : ℝ) (C : ZMod q → ℝ) (z : ZMod q) :
    E a μ C z = G a μ C z + E a μ C 0 * δ 0 z := by
  by_cases h : z = 0 <;> simp [E, G, δ, h]

private theorem D_at (h : Data a μ H C) : D a a = 0 := by
  rcases h.sq with h'|h'
  · simp [h', D, dwt, δ]
  · have hn : a ≠ 0 := by intro ha; simp [ha] at h'
    norm_num [D, dwt, δ, hn, h']

private theorem E_at (h : Data a μ H C) : E a μ C a = C a := by
  simp [E, D_at h]

private theorem supp_G (h : Data a μ H C) : supp (G a μ C) := by
  intro z hz
  by_cases h0 : z = 0
  · simp [G, h0]
  have ha : z ≠ a := by
    rintro rfl
    exact h.sq.elim h0 hz
  have hχ : χ z = -1 := by
    have hsq := χ_sq_nonzero h0
    rcases sq_eq_one_iff.mp hsq with h1|h1
    · exact (hz h1).elim
    · exact h1
  simp [G, h0, h.supp z h0 hz, D, δ, ha, hχ]

private theorem sum_E (h : Data a μ H C) : ∑ z, E a μ C z = 0 := by
  simp only [E, sum_sub_distrib, ← mul_sum, h.mass, sub_self]

private theorem sum_G (h : Data a μ H C) : ∑ z, G a μ C z = - E a μ C 0 := by
  have ht := sum_E h
  conv_lhs at ht =>
    arg 2
    ext z
    rw [E_split]
  simp [sum_add_distrib, δ, mul_ite] at ht
  linarith

private theorem L_zero (h : Data a μ H C) : L (G a μ C) 0 = -2 * E a μ C 0 := by
  calc
    _ = 2 * ∑ z, G a μ C z := by
      rw [L, mul_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : χ z = 1
      · norm_num [Y, hz, mul_comm]
      · simp [supp_G h z hz]
    _ = _ := by rw [sum_G h]; ring

private theorem sum_A (f : ZMod q → ℝ) : (∑ h, A f h) = (∑ z, f z) ^ 2 := by
  unfold A
  rw [sum_comm, sq, sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_sum]
  exact congrArg (f z * ·) ((Equiv.subLeft z).sum_comp f)

private theorem mix_A (f g : ZMod q → ℝ) (c : ℝ) (h : ZMod q) :
    A (fun z => f z + c * g z) h = A f h + c ^ 2 * A g h +
      c * ∑ z, f z * (g (z + h) + g (z - h)) := by
  have htr : (∑ z, f z * g (z+h)) = ∑ z, g z * f (z-h) := by
    refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun z => ?_
    simp [mul_comm]
  simp only [A, mul_add, sum_add_distrib, htr]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by ring

private theorem mix_D (h : Data a μ H C) (h8 : q % 8 = 3) (b : ZMod q) :
    (∑ z, E a μ C z * (D a (z+b) + D a (z-b))) =
    L (G a μ C) b - dwt a * (E a μ C (a+b) + E a μ C (a-b)) := by
  have hy : (∑ z, E a μ C z * Y z b) = L (G a μ C) b := by
    refine sum_congr rfl fun z _ => ?_
    by_cases h0 : z = 0
    · simp [Y, h0, χ_neg h8]
    · simp [E, G, h0]
  have hp : (∑ z, E a μ C z * δ a (z + b)) = E a μ C (a-b) := by
    simp [δ, ← eq_sub_iff_add_eq, mul_ite]
  have hn : (∑ z, E a μ C z * δ a (z - b)) = E a μ C (a+b) := by
    simp [δ, sub_eq_iff_eq_add, mul_ite]
  calc
    _ = 2 * (∑ z, E a μ C z) + (∑ z, E a μ C z * Y z b) -
        dwt a * ((∑ z, E a μ C z * δ a (z - b)) + ∑ z, E a μ C z * δ a (z + b)) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      unfold D Y
      ring
    _ = _ := by rw [sum_E h, hy, hp, hn, mul_zero, zero_add]

private theorem atom_A (t : ℝ) (g : ZMod q → ℝ) (b : ZMod q) :
    A (fun z => g z + t * δ 0 z) b =
      A g b + t ^ 2 * δ 0 b + t * (g b + g (-b)) := by
  have hi : A (fun z => t * δ (0:ZMod q) z) b = t ^ 2 * δ 0 b := by
    rw [A, Fintype.sum_eq_single (0:ZMod q)]
    · simp [δ, sq]
    · intro z hz
      simp [δ, hz]
  have hj : (∑ z, t * δ 0 z * (g (z + b) + g (z - b))) = t * (g b + g (-b)) := by
    simp [δ, mul_ite, ite_mul]
  have hx := mix_A (fun z => t * δ 0 z) g 1 b
  rw [hi, hj] at hx
  simpa only [one_mul, one_pow, add_comm] using hx

private theorem delta_A (h : Data a μ H C) (h8 : q % 8 = 3) (b : ZMod q) :
    A C b - μ ^ 2 * A (D a) b =
      A (G a μ C) b + E a μ C 0 ^ 2 * δ 0 b +
      E a μ C 0 * (G a μ C b + G a μ C (-b)) +
      μ * (L (G a μ C) b - dwt a * (E a μ C (a+b) + E a μ C (a-b))) := by
  have hx := mix_A (E a μ C) (D a) μ b
  rw [show (fun z => E a μ C z + μ * D a z) = C by funext z; simp [E],
    mix_D h h8 b] at hx
  have he : A (E a μ C) b = A (fun z => G a μ C z + E a μ C 0 * δ 0 z) b :=
    congrArg (fun f => A f b) (funext (E_split a μ C))
  rw [he, atom_A] at hx
  linarith only [hx]

private theorem delta_zero (h : Data a μ H C) :
    A C 0 - μ ^ 2 * A (D a) 0 ≤ (q:ℝ) * H := by
  let Δ := fun b => A C b - μ ^ 2 * A (D a) b
  have hz : ∑ b, Δ b = 0 := by
    simp only [Δ, sum_sub_distrib, ← mul_sum, sum_A, h.mass, mul_pow, sub_self]
  have he := add_sum_erase univ Δ (mem_univ (0:ZMod q))
  rw [hz] at he
  change Δ 0 ≤ _
  calc
    _ = - ∑ b ∈ univ.erase 0, Δ b := by linarith only [he]
    _ ≤ ∑ _b ∈ (univ : Finset (ZMod q)).erase 0, H := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun b hb => (neg_le_abs (Δ b)).trans (h.err b (mem_erase.mp hb).1)
    _ ≤ ∑ _b : ZMod q, H := sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => le_trans zero_le_one h.one)
    _ = _ := by simp [ZMod.card]

private theorem coarse_raw (h : Data a μ H C) (h8 : q % 8 = 3) :
    (∑ z, G a μ C z ^ 2) + (E a μ C 0 - μ) ^ 2 ≤ μ ^ 2 + ((q:ℝ) + 8) * H := by
  have h0 := delta_zero h
  have ha : A (G a μ C) 0 = ∑ z, G a μ C z ^ 2 := by simp [A, sq]
  rw [delta_A h h8, ha, L_zero h, add_zero a, sub_zero a, E_at h] at h0
  have hz : G a μ C 0 = 0 := by simp [G]
  simp only [neg_zero, hz, δ, ite_true] at h0
  have hg : dwt a * (C a + C a) ≤ 8 := by
    have hmiss := (abs_le.mp h.miss).2
    unfold dwt
    split <;> linarith
  linarith only [h0, mul_le_mul_of_nonneg_left hg h.mu, h.mu_le]

theorem Data.rough (h : Data a μ H C) (h8 : q % 8 = 3) :
    (∑ z, G a μ C z ^ 2) ≤ μ ^ 2 + ((q : ℝ) + 8) * H :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (coarse_raw h h8)

private theorem shift_atom (a : ZMod q) (μ : ℝ) (C : ZMod q → ℝ)
    (b : ZMod q) (hb : b ≠ 0) :
    dwt a * (E a μ C (a+b) + E a μ C (a-b)) =
      dwt a * (G a μ C (a+b) + G a μ C (a-b)) +
        2 * E a μ C 0 * (δ a b + δ (-a) b) := by
  have hp : δ 0 (a+b) = δ (-a) b := by
    simp only [δ, add_eq_zero_iff_neg_eq, eq_comm (a := -a) (b := b)]
  have hn : δ 0 (a-b) = δ a b := by
    simp only [δ, sub_eq_zero, eq_comm (a := a) (b := b)]
  rw [E_split a μ C (a+b), E_split a μ C (a-b), hp, hn]
  by_cases ha : a = 0
  · simp [ha, δ, hb]
  · rw [dwt, ite_eq_right ha]
    ring

private theorem normalized_shift (h : Data a μ H C) (h8 : q % 8 = 3) (hm : 0 < μ)
    (b : ZMod q) (hb : b ≠ 0) :
    let t := E a μ C 0 / μ
    let g := fun z => G a μ C z / μ
    |R a t g b - dwt a * (g (a+b) + g (a-b)) + t * (g b + g (-b)) + A g b| ≤ H / μ ^ 2 := by
  have ha : A (fun z => G a μ C z / μ) b = A (G a μ C) b / μ ^ 2 := by
    simp only [A, sum_div, div_mul_div_comm, sq]
  have hl : L (fun z => G a μ C z / μ) b = L (G a μ C) b / μ := by
    simp only [L, sum_div, div_mul_eq_mul_div]
  have hd := h.err b hb
  rw [delta_A h h8, shift_atom a μ C b hb] at hd
  have hz : δ 0 b = 0 := by simp [δ, hb]
  rw [hz, mul_zero, add_zero] at hd
  dsimp only
  rw [R, spike, ite_eq_right hb, hl, ha]
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hd (sq_nonneg μ))
  rw [← abs_of_pos (pow_pos hm 2), ← abs_div]
  congr 1
  rw [abs_of_pos (pow_pos hm 2)]
  field_simp
  ring

theorem Data.normalize (h : Data a μ H C) (h8 : q % 8 = 3) (hm : 0 < μ) :
    Normal a ((C 0 - μ * D a 0) / μ) (H / μ ^ 2) (fun z => G a μ C z / μ) := by
  have hp : 0 < H := zero_lt_one.trans_le h.one
  have he : |E a μ C a / μ| ≤ 2 * (H / μ ^ 2) := by
    rw [E_at h, abs_div, abs_of_pos hm]
    apply le_trans (div_le_div_of_nonneg_right h.miss hm.le)
    field_simp
    linarith only [h.mu_le]
  refine ⟨by positivity, h.sq, ?_, ?_, ?_, ?_, ?_, ?_, normalized_shift h h8 hm⟩
  · exact fun z hz => by rw [supp_G h z hz, zero_div]
  · rw [← sum_div, sum_G h, neg_div]
    rfl
  · by_cases ha : a = 0
    · simpa only [ha, G, ite_true, zero_div, abs_zero] using
        (show (0:ℝ) ≤ 2 * (H / μ ^ 2) by positivity)
    · simpa only [G, ite_eq_right ha, E] using he
  · intro ha
    subst a
    exact he
  · have hraw := div_le_div_of_nonneg_right (coarse_raw h h8) (sq_nonneg μ)
    rw [nrm_sq]
    simp only [div_pow, ← sum_div]
    unfold E at hraw
    convert hraw using 1 <;> field_simp
  · have hl : L (fun z => G a μ C z / μ) 0 = L (G a μ C) 0 / μ := by
      simp only [L, sum_div, div_mul_eq_mul_div]
    rw [hl, L_zero h, mul_div_assoc]
    rfl

end TFI.Rig
