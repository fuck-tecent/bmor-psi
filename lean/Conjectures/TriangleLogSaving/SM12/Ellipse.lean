import Conjectures.TriangleLogSaving.SM12.EllipseBody

open Finset

noncomputable section

namespace Mesh12

private def step (K : ℕ) : ℝ := Real.log (1 + 1/(K:ℝ))

private theorem step_pos {K : ℕ} (hK : 0 < K) : 0 < step K := by
  apply Real.log_pos
  have hp : (0:ℝ) < K := by exact_mod_cast hK
  linarith [one_div_pos.mpr hp]

private theorem step_le {K p q : ℕ} (hp : 0 < p) (hpq : p < q) (hq : q ≤ K) :
    step K ≤ Real.log q - Real.log p := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hq' : (0:ℝ) < q := by exact_mod_cast (hp.trans hpq)
  have hK' : (0:ℝ) < K := hq'.trans_le (by exact_mod_cast hq)
  have hdiff : (p:ℝ)+1 ≤ q := by exact_mod_cast (show p+1 ≤ q by omega)
  have hd := one_div_le_one_div_of_le hp' (show (p:ℝ) ≤ K by exact_mod_cast hpq.le.trans hq)
  have hr : 1+1/(K:ℝ) ≤ (q:ℝ)/p := by
    have hd' : 1 + 1/(K:ℝ) ≤ 1 + 1/(p:ℝ) := by linarith
    refine hd'.trans ?_
    calc
      1+1/(p:ℝ) = ((p:ℝ)+1)/p := by rw [add_div, div_self hp'.ne']
      _ ≤ (q:ℝ)/p := div_le_div_of_nonneg_right hdiff hp'.le
  have h := Real.log_le_log (by positivity) hr
  simpa only [step, Real.log_div hq'.ne' hp'.ne'] using h

private theorem abs_log_gap {K p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpK : p ≤ K) (hqK : q ≤ K) (hne : p ≠ q) :
    step K ≤ |Real.log p - Real.log q| := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (step_le hp h hqK).trans (by simpa only [abs_sub_comm] using le_abs_self (Real.log q - Real.log p))
  · exact (step_le hq h hpK).trans (le_abs_self _)

private theorem abs_drift_gap {K p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hpK : p ≤ K) (hqK : q ≤ K) (hne : p ≠ q) (G : ℂ → ℂ) (z : ℂ) :
    step K * |z.im| ≤ |drift G z p| + |drift G z q| := by
  let y : ℝ := z.im
  have hgap : step K ≤ |Real.log p - Real.log q| := abs_log_gap hp hq hpK hqK hne
  have hmul : step K * |y| ≤ |Real.log p - Real.log q| * |y| :=
    mul_le_mul_of_nonneg_right hgap (abs_nonneg y)
  have hd : drift G z p - drift G z q = y*(Real.log p - Real.log q) := by
    change y*Real.log p - (SM23.th G z).im - (y*Real.log q - (SM23.th G z).im) = _
    ring
  have hs : |drift G z p - drift G z q| ≤ |drift G z p| + |drift G z q| :=
    abs_sub_le (drift G z p) 0 (drift G z q) |>.trans_eq (by rw [sub_zero, zero_sub, abs_neg])
  rw [hd, abs_mul, mul_comm |y|] at hs
  exact hmul.trans hs

private def side (i : Fin 14) (a : Bool) : Fin 28 :=
  ⟨2*i.val + a.toNat, by
    have hi := i.isLt
    cases a <;> simp <;> omega⟩

private theorem side_inj {i j : Fin 14} {a b : Bool} (h : side i a = side j b) : i = j := by
  have h := congrArg Fin.val h
  have hi : i.val = j.val := by
    change 2*i.val + a.toNat = 2*j.val+b.toNat at h
    cases a <;> cases b <;> simp at h <;> omega
  exact Fin.ext hi

private theorem side_ne (i : Fin 14) : side i false ≠ side i true := by
  intro h
  have h := congrArg Fin.val h
  change 2*i.val+0 = 2*i.val+1 at h
  omega

private def select {K : ℕ} (s : Fin 28 ↪ Fin (K+1)) (G : ℂ → ℂ) (z : ℂ) (i : Fin 14) : Bool :=
  if |drift G z (s (side i false)).val| ≤ |drift G z (s (side i true)).val| then true else false

private theorem select_large {K : ℕ} (s : Fin 28 ↪ Fin (K+1)) (G : ℂ → ℂ) (z : ℂ)
    (i : Fin 14) :
    |drift G z (s (side i false)).val| + |drift G z (s (side i true)).val| ≤
      2*|drift G z (s (side i (select s G z i))).val| := by
  unfold select
  split
  · linarith
  · linarith

private theorem cosh_axis {p K : ℕ} (hp : 0 < p) (hpK : p ≤ K)
    (G : ℂ → ℂ) (z : ℂ) : 2 * amp K ≤ ellipseA G z p := by
  calc
    _ ≤ 2*amp p := by linarith [amp_anti hp hpK]
    _ ≤ _ := le_mul_of_one_le_right (by positivity [amp_pos p]) (Real.one_le_cosh _)

private theorem sinh_axis {p K : ℕ} (hp : 0 < p) (hpK : p ≤ K)
    (G : ℂ → ℂ) (z : ℂ) : (2 * amp K) * |drift G z p| ≤ |ellipseB G z p| := by
  have hf : 0 < 2*amp p := mul_pos (by norm_num) (amp_pos p)
  have hle : 2*amp K ≤ 2*amp p := mul_le_mul_of_nonneg_left (amp_anti hp hpK) (by norm_num)
  rw [ellipseB, abs_mul, abs_of_pos hf]
  refine (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans ?_
  rw [Real.abs_sinh]
  exact mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr (abs_nonneg _)) hf.le

theorem ellipses (K : ℕ) (hK : 1000 ≤ K)
    (hP : ∃ e : Fin 28 ↪ Fin (K+1), ∀ i, Nat.Prime (e i).val ∧ K < 2*(e i).val) (G : ℂ → ℂ) :
    ∃ c : ℝ, 0<c ∧ ∀ z : ℂ, Ellipses c z.im (fun x => Y G K x z) := by
  obtain ⟨e, he⟩ := hP
  let c := min (2*amp K) (amp K*step K)
  have hc : 0 < c := lt_min (mul_pos (by norm_num) (amp_pos K)) (mul_pos (amp_pos K) (step_pos (by omega)))
  refine ⟨c, hc, fun z => ?_⟩
  let s : Fin 14 ↪ Fin (K+1) :=
    ⟨fun i => e (side i (select e G z i)), fun _ _ h => side_inj (e.injective h)⟩
  have hp (i : Fin 28) : (e i).val ≤ K := Nat.lt_succ_iff.mp (e i).isLt
  apply ellipses_of_basis K G z c s
  · intro j
    exact he _
  intro j
  let p := (s j).val
  have ha : (s j).val ≤ K := Nat.lt_succ_iff.mp (s j).isLt
  have hb : 0 < p := (he (side j (select e G z j))).1.pos
  refine ⟨(min_le_left _ _).trans (cosh_axis hb ha G z), ?_⟩
  have hdiff : (e (side j false)).val ≠ (e (side j true)).val :=
    fun h => side_ne j (e.injective (Fin.ext h))
  have h₁ := abs_drift_gap ((he _).1.pos) ((he _).1.pos) (hp (side j false)) (hp (side j true)) hdiff G z
  have h₂ := h₁.trans (select_large e G z j)
  change step K * |z.im| ≤ 2*|drift G z p| at h₂
  calc
    _ ≤ (amp K * step K)*|z.im| := mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
    _ ≤ (2*amp K)*|drift G z p| := by
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (amp_pos K).le]
    _ ≤ _ := sinh_axis hb ha G z

end Mesh12
