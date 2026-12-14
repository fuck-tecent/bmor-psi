import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.EnergyDefs

/-!
The lower endpoint of the shortest interval can be included in the
coefficient array before taking the quadratic mean. On the middle
interval we enlarge only the sum of nonnegative squares.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Packet

def cut (u : ℕ) (β : ℕ → ℂ) (t x : ℕ) : ℂ :=
  if u < x then β t else 0

lemma cut_le (u : ℕ) {β : ℕ → ℂ} (hβ : ∀ t, ‖β t‖ ≤ 1) (t x : ℕ) :
    ‖cut u β t x‖ ≤ 1 := by
  unfold cut
  split
  · exact hβ t
  · simp

private lemma restrict_sum {u U : ℕ} (hu : U / 2 ≤ u) (q : ℕ)
    (β : ℕ → ℂ) (t : ℕ) (f : ℕ → ℂ) :
    (∑ x ∈ Recip.units q (U / 2) U, cut u β t x * f x) =
      β t * ∑ x ∈ Recip.units q u U, f x := by
  have hs : (Recip.units q (U / 2) U).filter (fun x => u < x) = Recip.units q u U := by
    ext x
    simp only [mem_filter, Recip.mem_units]
    omega
  rw [mul_sum, ← hs, sum_filter]
  exact sum_congr rfl fun x _ => by simp only [cut, ite_mul, zero_mul]

private lemma row_eq (a : ℤ) {u U : ℕ} (hu : U / 2 ≤ u) (q v V H : ℕ)
    (β : ℕ → ℂ) :
    (∑ t ∈ Icc 1 H, β t * row a q u U v V t) =
      ∑ d ∈ Recip.units q v V, ∑ t ∈ Icc 1 H, ∑ x ∈ Recip.units q (U / 2) U,
        cut u β t x * wave a q d t x := by
  rw [sum_comm (s := Recip.units q v V)]
  refine sum_congr rfl fun t _ => ?_
  unfold row
  rw [mul_sum]
  exact sum_congr rfl fun d _ => (restrict_sum hu q β t (wave a q d t)).symm

private lemma sq_sum {ι : Type} (I : Finset ι) {K : ℕ} (hK : I.card ≤ K)
    (f : ι → ℝ) : (∑ i ∈ I, f i) ^ 2 ≤ (K : ℝ) * ∑ i ∈ I, f i ^ 2 := by
  have hs : (∑ i ∈ I, f i) ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, f i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) f
  exact hs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity))

private lemma sq_inner (q v V : ℕ) (f : ℕ → ℂ) :
    ‖∑ d ∈ Recip.units q v V, f d‖ ^ 2 ≤
      (V : ℝ) * ∑ d ∈ Recip.units q 0 V, ‖f d‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ f) 2).trans ?_
  refine (sq_sum _ (Recip.units_card_le q v V) (fun d => ‖f d‖)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨⟨hd₁,hd₂⟩,hc⟩ := Recip.mem_units.mp hd
  exact Recip.mem_units.mpr ⟨⟨by omega,hd₂⟩,hc⟩

lemma quadratic (a : ℤ) {u U : ℕ} (hu : U / 2 ≤ u) (Q v V H : ℕ) (β : ℕ → ℂ) :
    (∑ q ∈ Ioc (Q / 2) Q, ‖∑ t ∈ Icc 1 H, β t * row a q u U v V t‖) ^ 2 ≤
      (Q : ℝ) * V * energy a Q V H U (cut u β) := by
  have hq : (Ioc (Q / 2) Q).card ≤ Q := by rw [Nat.card_Ioc]; omega
  refine (sq_sum _ hq _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold energy
  rw [mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [row_eq a hu]
  exact sq_inner q v V _

private lemma norm_wave_le (a : ℤ) (q d h x : ℕ) : ‖wave a q d h x‖ ≤ 1 := by
  unfold wave
  split
  · simp
  · rename_i hq
    let : NeZero q := ⟨hq⟩
    exact (norm_phase _).le

private lemma norm_units_le (q u U : ℕ) (f : ℕ → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, ‖f x‖ ≤ B) : ‖∑ x ∈ Recip.units q u U, f x‖ ≤ (U : ℝ) * B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun x _ => hf x)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Recip.units_card_le q u U) hB

lemma crude (a : ℤ) (Q u U v V H : ℕ) {β : ℕ → ℂ} (hβ : ∀ t, ‖β t‖ ≤ 1) :
    (∑ q ∈ Ioc (Q / 2) Q, ‖∑ t ∈ Icc 1 H, β t * row a q u U v V t‖) ≤
      (Q : ℝ) * (H * (V * (U : ℝ))) := by
  have hr (q t : ℕ) : ‖β t * row a q u U v V t‖ ≤ (V : ℝ) * U := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hβ t)).trans ?_
    refine norm_units_le q v V _ (by positivity) fun d => ?_
    simpa only [mul_one] using norm_units_le q u U (wave a q d t) zero_le_one
      (norm_wave_le a q d t)
  have ht (q : ℕ) : ‖∑ t ∈ Icc 1 H, β t * row a q u U v V t‖ ≤
      (H : ℝ) * (V * (U : ℝ)) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => hr q t)).trans ?_)
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  refine (sum_le_sum fun q _ => ht q).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le Q (Q / 2)) (by positivity)

end Dwork.Tau.Mean.Packet
