import Conjectures.Goldbach.Ogp12ErdosDistinct.NormClasses
import Conjectures.Goldbach.Ogp12ErdosDistinct.DiskSamples

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

structure Packet (X R Y T D : ℝ) (Q : Finset ℕ) (c : ℕ → ℕ) (W : Finset (ℤ × ℤ))
    (f : ℤ × ℤ → ℂ) : Prop where
  size : 1 ≤ X
  radius : 0 < R
  norm : 0 ≤ Y
  cutoff : 0 ≤ T
  width : 0 < D
  norms : BoundedNorms W Y T
  moduli : ∀ q ∈ Q, (R / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ R) ∧ (c q).Coprime q ∧ tau q ≤ T
  normal : ∀ q ∈ Q, ∀ w ∈ W, NormalKernel X q w (bandKernel X D)
  support : Function.support f ⊆ disc X
  maskBound : ∀ q ∈ Q, ∀ w ∈ W, boundedMask X q (c q) w (mask q (c q) w f)

structure LongRange (R Y D N P M E V ρ : ℝ) : Prop where
  side : 4 * Real.sqrt Y ≤ R * N
  loss : 1 ≤ P
  length : 4 * P < N
  density : 2 * P ≤ M
  width : 64 * P ^ 2 * D ≤ 1
  error : 24 * P ^ 2 * D ≤ N * E
  dispersion : 98304 * M ^ 5 * E ≤ 1
  order : (1024 * M ^ 5) ^ 2 ≤ V
  displacement : 36864 * M ^ 5 * E / R ^ 2 ≤ ρ

def capWeight (R Y T : ℝ) := 4 * T * (2 * Y / R + 1)

def rareWeight (X R T N P : ℝ) (W : Finset (ℤ × ℤ)) :=
  T ^ 3 * R * (N + 1) * N / P + W.card * (1 / X ^ 16) ^ 2

def longWeight (X R Y T D N P : ℝ) (W : Finset (ℤ × ℤ)) (q : ℕ) (t : ℝ × ℝ) :=
  rareWeight X R T N P W + (if longCluster q N P D t.1 t.2 then capWeight R Y T else 0)

def totalEnergy (Q : Finset ℕ) (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) :=
  ∑ q ∈ Q, ∑ w ∈ W, packetEnergy q (c q) w p f

variable {X R Y T D N P M E V ρ : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ} {W : Finset (ℤ × ℤ)}
  {f : ℤ × ℤ → ℂ}

lemma Packet.pos (h : Packet X R Y T D Q c W f) (q : ℕ) (hq : q ∈ Q) : 0 < q :=
  Nat.cast_pos.mp (by linarith [h.radius, (h.moduli q hq).1.1] : 0 < (q : ℝ))

lemma Packet.card (h : Packet X R Y T D Q c W f) : (Q.card : ℝ) ≤ R := by
  have hs : Q ⊆ Icc 1 ⌊R⌋₊ := fun q hq => mem_Icc.mpr ⟨h.pos q hq, Nat.le_floor (h.moduli q hq).1.2⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le h.radius.le

lemma turn_coords {w : ℤ × ℤ} (hw : (rad w : ℝ) ≤ Y) :
    |((turn w).1 : ℝ)| ≤ Real.sqrt Y ∧ |((turn w).2 : ℝ)| ≤ Real.sqrt Y := by
  rw [← rad_turn, rad_real] at hw
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact ⟨Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans hw),
    Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans hw)⟩

lemma long_nonneg (h : Packet X R Y T D Q c W f) (l : LongRange R Y D N P M E V ρ) :
    0 ≤ capWeight R Y T ∧ 0 ≤ rareWeight X R T N P W := by
  have hx := h.size
  have hr := h.radius
  have hy := h.norm
  have ht := h.cutoff
  have hp := l.loss
  have hn : 0 < N := by linarith [l.length]
  unfold capWeight rareWeight; constructor <;> positivity

lemma long_sheet (h : Packet X R Y T D Q c W f) (l : LongRange R Y D N P M E V ρ)
    {q : ℕ} (hq : q ∈ Q) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetWeight q (c q) W (bandKernel X D) t i ≤ longWeight X R Y T D N P W q t := by
  have hq' := h.pos q hq
  have hr := h.radius
  have hp : 0 < P := by linarith [l.loss]
  have hn : 0 < N := by linarith [l.length]
  obtain ⟨⟨h₁, h₂⟩, hc, ht⟩ := h.moduli q hq
  rw [longWeight]; split
  · refine (weight_all h.norm h.cutoff h.norms hq' hc (h.normal q hq) t i).trans
      (le_add_of_nonneg_of_le (long_nonneg h l).2 ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add_left ((div_le_div_iff₀ (by positivity) hr).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left h₁ h.norm])) _) (by linarith [h.cutoff])
  next hh =>
    have hside : Real.sqrt Y + Real.sqrt Y ≤ q * N := by
      linarith only [mul_le_mul_of_nonneg_right h₁ hn.le, l.side]
    have hu (w : ℤ × ℤ) (hw : w ∈ W) := turn_coords (h.norms w hw).2.1
    have hcount := resonance_bound hn.le hp.le hq' hc t i
      (fun w hw z hz => (abs_sub _ _).trans ((add_le_add (hu w hw).1 (hu z hz).1).trans hside))
      (fun w hw z hz => (abs_sub _ _).trans ((add_le_add (hu w hw).2 (hu z hz).2).trans hside)) hh
    refine (weight_near h.size h.width q (c q) (h.normal q hq) t i).trans ?_
    rw [add_zero, rareWeight]
    apply add_le_add_left
    rw [le_div_iff₀ hp, mul_comm]
    refine hcount.trans ?_
    have ht' : 0 ≤ tau q := by unfold tau; positivity
    have ht₀ := h.cutoff
    gcongr

def longMinor (X R Y T N P M : ℝ) (W : Finset (ℤ × ℤ)) :=
  R * rareWeight X R T N P W + (2 * P * R / M) * capWeight R Y T

lemma long_sum (h : Packet X R Y T D Q c W f) (l : LongRange R Y D N P M E V ρ)
    {t : ℝ × ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    ∑ q ∈ Q, longWeight X R Y T D N P W q t ≤ longMinor X R Y T N P M W +
      (if t ∈ diskCover V ρ then R * capWeight R Y T else 0) := by
  let S := Q.filter fun q => longCluster q N P D t.1 t.2
  obtain ⟨hcap, hrare⟩ := long_nonneg h l
  have hr := h.radius
  have hp : 0 < P := by linarith [l.loss]
  have hm : 0 < M := by linarith [l.density]
  simp only [longWeight, sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold longMinor
  rw [add_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right h.card hrare) ?_
  split
  · have hsub : (S.card : ℝ) ≤ R := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h.card
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right hsub hcap)
  next hnot =>
    rw [add_zero]
    apply mul_le_mul_of_nonneg_right _ hcap
    change (S.card : ℝ) ≤ _
    rw [le_div_iff₀ hm, mul_comm]
    by_contra! hbig
    obtain ⟨u, hu, hu', a, b, ha, hb⟩ := long_covering hr l.loss l.length l.density h.width.le
      l.width l.error l.dispersion (fun q hq => (h.moduli q (mem_filter.mp hq).1).1)
      hbig.le (fun _ hq => (mem_filter.mp hq).2)
    exact hnot (mem_diskCover ht hu (hu'.trans l.order) (ha.trans l.displacement) (hb.trans l.displacement))

theorem long_energy (h : Packet X R Y T D Q c W f) (l : LongRange R Y D N P M E V ρ)
    (hv : 1 ≤ V) (hρ : 0 < ρ) {U A : ℝ} (hs : diskSaving V ρ U f)
    (ha : (∑' z, ‖f z‖ ^ 2) ≤ A) :
    totalEnergy Q c W (bandKernel X D) f ≤
      longMinor X R Y T N P M W * A + R * capWeight R Y T * (36 * V ^ 3 * ρ ^ 2 * U ^ 2) := by
  obtain ⟨m, hm, hmd, hdiv⟩ := grid_exists Q h.pos (4 * X) hρ
  have hm' : 0 < m := by omega
  have hmX : 2 * ⌊X⌋₊ < m := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.floor_mono
    (by linarith [h.size] : X ≤ 4 * X))) hm
  have hf := (disc X).finite_toSet.subset h.support
  have hr := h.radius
  have hp : 0 < P := by linarith [l.loss]
  have hm₀ : 0 < M := by linarith [l.density]
  obtain ⟨hcap, hrare⟩ := long_nonneg h l
  have hpos : 0 ≤ longMinor X R Y T N P M W := by unfold longMinor; positivity
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m : ℝ) ^ 2)).mp
  rw [totalEnergy, mul_sum]
  refine (sum_le_sum fun q hq => packet_weight hm (h.pos q hq) (hdiv q hq) (c q)
    (fun w hw => (h.norms w hw).1) (h.normal q hq) hf (h.maskBound q hq)
    (longWeight X R Y T D N P W q) (fun t i _ => long_sheet h l hq t i)).trans ?_
  rw [sum_comm]
  simp only [← sum_mul]
  refine (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (long_sum h l (grid_point hj))
    (sq_nonneg (‖sample f (point m j)‖))).trans ?_
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter, ← mul_sum]
  rw [sample_parseval hmX h.support, mul_add, mul_left_comm ((m : ℝ) ^ 2) (longMinor X R Y T N P M W)]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) hpos
  · rw [mul_left_comm ((m : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (sampled_major hm' hv hρ hmd hs) (by positivity)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
