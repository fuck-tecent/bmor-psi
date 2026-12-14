import Mathlib

open Finset Real

private noncomputable def delta (i j x : ℝ) := 1/x - log ((x+j)/(x+i)) / (j-i)

private theorem dec_delta {i j x y : ℝ} (hi : 0 ≤ i) (hj : i < j)
    (hx : 0 < x) (hy : x ≤ y) : delta i j y ≤ delta i j x := by
  have hj' := hi.trans_lt hj
  have hy' := hx.trans_le hy
  have hd := sub_pos.mpr hj
  unfold delta
  suffices log ((x+j)/(x+i)) / (j-i) - log ((y+j)/(y+i)) / (j-i) ≤ 1/x - 1/y by linarith
  rw [← sub_div, ← log_div (by positivity) (by positivity)]
  calc
    _ ≤ (((x+j)/(x+i))/((y+j)/(y+i))-1)/(j-i) :=
      div_le_div_of_nonneg_right (log_le_sub_one_of_pos (by positivity)) hd.le
    _ = (y-x)/((x+i)*(y+j)) := by field_simp; ring
    _ ≤ (y-x)/(x*y) := by gcongr <;> linarith
    _ = _ := by field_simp

private theorem bounds_delta {i j x : ℝ} (hi : 0 ≤ i) (hj : i < j)
    (hx : 0 < x) : 0 ≤ delta i j x ∧ delta i j x ≤ j/x^2 := by
  have hj' := hi.trans_lt hj
  have hd := sub_pos.mpr hj
  unfold delta
  constructor
  · rw [sub_nonneg]
    calc
      _ ≤ ((x+j)/(x+i)-1)/(j-i) :=
        div_le_div_of_nonneg_right (log_le_sub_one_of_pos (by positivity)) hd.le
      _ = 1/(x+i) := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  · have h := log_le_sub_one_of_pos (show 0 < ((x+j)/(x+i))⁻¹ by positivity)
    rw [log_inv, inv_div] at h
    calc
      _ ≤ 1/x - (1-(x+i)/(x+j))/(j-i) := by gcongr; linarith
      _ = j/(x*(x+j)) := by field_simp; ring
      _ ≤ _ := by rw [sq]; gcongr; linarith

private theorem abelBound (a b : ℕ) (hab : a ≤ b) (F G : ℕ → ℂ)
    (D : ℕ → ℝ) (K : ℝ) (_hK : 0 ≤ K)
    (hF : ∀ t ∈ Icc a b, ‖∑ n ∈ Icc a t, F n‖ ≤ K)
    (hG : ∀ n, a ≤ n → ‖G n - G (n+1)‖ ≤ D n - D (n+1)) :
    ‖(∑ n ∈ Icc a b, F n * G n) - (∑ n ∈ Icc a b, F n) * G b‖ ≤ (D a - D b) * K := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    specialize ih (fun t ht => hF t (mem_Icc.mpr ⟨(mem_Icc.mp ht).1, by
      have := (mem_Icc.mp ht).2; omega⟩))
    rw [sum_Icc_succ_top (by omega : a ≤ b+1), sum_Icc_succ_top (by omega : a ≤ b+1)]
    generalize ∑ n ∈ Icc a b, F n * G n = u at *
    have hp := hF b (mem_Icc.mpr ⟨hb, by omega⟩)
    generalize ∑ n ∈ Icc a b, F n = v at *
    rw [show u + F (b+1) * G (b+1) - (v + F (b+1)) * G (b+1) =
      (u-v*G b) + (G b-G (b+1))*v by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact (add_le_add ih (mul_le_mul (hG b hb) hp (norm_nonneg _) ((norm_nonneg _).trans
      (hG b hb)))).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.GranvilleUniformReciprocalPhaseWindowBound : (by
  classical
  exact ∀ (a b i j H : ℕ) (Y Q K : ℝ) (f : ℕ → ℂ),
    a ≤ b → i < j → j ≤ H → 0 < Y → Y ≤ (a : ℝ) → 0 ≤ K →
    let I := Finset.Icc a b
    (∀ n ∈ I, ‖f n‖ ≤ 1) →
    let e : ℝ → ℂ := fun x => Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
    let P : ℕ → ℝ := fun n => Q / ((j : ℝ) - (i : ℝ)) *
      Real.log (((n + j : ℕ) : ℝ) / ((n + i : ℕ) : ℝ))
    (∀ t ∈ I, ‖∑ n ∈ Finset.Icc a t, f n * e (P n)‖ ≤ K) →
    ‖∑ n ∈ I, f n * e (Q / (n : ℝ))‖ ≤
      (1 + 2 * Real.pi * |Q| * (H : ℝ) / Y ^ 2) * K +
      2 * Real.pi * (I.card : ℝ) * |Q| * (H : ℝ) ^ 2 / Y ^ 3) := by
  intro a b i j H Y Q K f hab hij hjH hY hYa hK I hf e P hp
  have hi : 0 ≤ (i : ℝ) := by positivity
  have hj : (i : ℝ) < j := by exact_mod_cast hij
  have hx (n : ℕ) (hn : a ≤ n) : 0 < (n : ℝ) := hY.trans_le (hYa.trans (by exact_mod_cast hn))
  let d := fun n : ℕ => delta i j n
  let G := fun n : ℕ => e (Q * d n)
  let F := fun n : ℕ => f n * e (P n)
  let D := fun n : ℕ => 2 * π * |Q| * d n
  have he (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have headd (x y : ℝ) : e (x+y) = e x * e y := by
    unfold e
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hg (n : ℕ) (hn : a ≤ n) : ‖G n - G (n+1)‖ ≤ D n - D (n+1) := by
    have hd : d (n+1) ≤ d n := dec_delta hi hj (hx n hn) (by push_cast; linarith)
    set z := Q * d n - Q * d (n+1)
    rw [show G n - G (n+1) = (e z - 1)*e (Q*d (n+1)) by
      rw [sub_mul, ← headd, sub_add_cancel, one_mul], norm_mul, he, mul_one]
    dsimp only [e]
    rw [mul_comm _ Complex.I]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < 2*π by positivity),
      show z = Q*(d n - d (n+1)) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hd)]
    unfold D; exact le_of_eq (by ring)
  have hD : D a ≤ 2*π*|Q| *(H:ℝ)/Y^2 := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (bounds_delta hi hj (hx a le_rfl)).2.trans
    gcongr
  have hDb : 0 ≤ D b := mul_nonneg (by positivity) (bounds_delta hi hj (hx b hab)).1
  have h := abelBound a b hab F G D K hK hp hg
  have eq : (∑ n ∈ I, f n * e (Q / (n : ℝ))) = ∑ n ∈ Icc a b, F n * G n := by
    refine sum_congr rfl fun n _ => ?_
    dsimp only [F,G,d,delta,P]
    rw [mul_assoc, ← headd]
    push_cast
    congr 2
    ring
  rw [eq]
  have hb := hp b (mem_Icc.mpr ⟨hab,le_rfl⟩)
  change ‖∑ n ∈ Icc a b, F n‖ ≤ K at hb
  apply (norm_le_norm_sub_add _ ((∑ n ∈ Icc a b, F n) * G b)).trans
  rw [norm_mul, show ‖G b‖ = 1 from he _, mul_one]
  apply (add_le_add h hb).trans
  apply le_add_of_le_of_nonneg _ (by positivity)
  nlinarith
