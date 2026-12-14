import Conjectures.Goldbach.Ogp12ErdosDistinct.SheetPairing

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset ComplexConjugate
open scoped Classical
noncomputable section

variable {X R Y T D θ L K : ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {keep : ℝ × ℝ → Prop}

def boxUnit := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

def incident (Q : Finset ℕ) (D : ℝ) (w : ℤ × ℤ) (t : ℝ × ℝ) :=
  ∃ q ∈ Q, NearInteger D (lineArg q w t)

def scarce (K D : ℝ) (Q : Finset ℕ) (W : Finset (ℤ × ℤ)) (keep : ℝ × ℝ → Prop) :=
  ∀ t ∈ boxUnit, ¬keep t → ((W.filter fun w => incident Q D w t).card : ℝ) ≤ K

lemma bracket_young (x y : ℂ) {L : ℝ} (hl : 0 < L) :
    2 * bracket x y ≤ L * ‖x‖ ^ 2 + ‖y‖ ^ 2 / L := by
  have he : bracket x y ≤ ‖x‖ * ‖y‖ := by
    simpa only [bracket, norm_mul, RCLike.norm_conj] using Complex.re_le_norm (x * conj y)
  rw [← sub_le_iff_le_add', le_div_iff₀ hl]
  nlinarith only [mul_le_mul_of_nonneg_right he hl.le, sq_nonneg (L * ‖x‖ - ‖y‖)]

def offCost (Q : Finset ℕ) (c : ℕ → ℕ) (w : ℤ × ℤ) (f : ℤ × ℤ → ℂ) (t : ℝ × ℝ) :=
  ∑ q ∈ Q, (‖sample f t‖ ^ 2 + ‖sample (mask q (c q) w f) t‖ ^ 2)

lemma residual_one (p : Packet X R Y T D Q c W f) {w : ℤ × ℤ} (hw : w ∈ W) (hl : 0 < L)
    (t : ℝ × ℝ) : 2 * bracket (sample f t) (sample (packetAggregate X D Q c f w) t) ≤
      (if incident Q D w t then L * ‖sample f t‖ ^ 2 else 0) +
      ‖sample (packetAggregate X D Q c f w) t‖ ^ 2 / L + (1 / X ^ 16) ^ 2 * offCost Q c w f t := by
  split
  · exact le_add_of_le_of_nonneg (bracket_young _ _ hl)
      (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by positivity))
  next hn =>
    apply le_add_of_nonneg_of_le (by positivity)
    unfold packetAggregate offCost
    rw [sample_aggregate c (fun q hq => p.normal q hq w hw) ((disc X).finite_toSet.subset p.support),
      bracket_sum, mul_sum, mul_sum]
    refine sum_le_sum fun q hq => ?_
    rw [bracket_real, mul_left_comm]
    have hn' : ¬ NearInteger D (lineArg q w t) := fun h => hn ⟨q, hq, h⟩
    have hresp : response q w (bandKernel X D) t ≤ (1 / X ^ 16) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (bandKernel_decay p.size p.width hn') 2
    have h := bracket_young (sample f t) (sample (mask q (c q) w f) t) zero_lt_one
    rw [one_mul, div_one] at h
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right hresp (by positivity))

lemma residual_one_site (p : Packet X R Y T D Q c W f) (hl : 0 < L) (hk : 0 ≤ K)
    (hs : scarce K D Q W keep) {t : ℝ × ℝ} (ht : t ∈ boxUnit) :
    2 * sheetResidual X D Q c W f keep t ≤ K * L * ‖sample f t‖ ^ 2 +
    (∑ w ∈ W, ‖sample (packetAggregate X D Q c f w) t‖ ^ 2) / L +
    (1 / X ^ 16) ^ 2 * ∑ w ∈ W, offCost Q c w f t := by
  unfold sheetResidual removed
  by_cases h : keep t
  · simp only [ite_eq_left h, bracket, zero_mul, Complex.zero_re, sum_const_zero, mul_zero]
    unfold offCost; positivity
  simp only [ite_eq_right h, mul_sum]
  refine (sum_le_sum fun w hw => residual_one p hw hl t).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul,
    ← mul_assoc]
  exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hs t ht h) hl.le) (sq_nonneg _)) _) _

lemma mask_norm_cost (p : Packet X R Y T D Q c W f) (q a : ℕ) (w : ℤ × ℤ) :
    ∑' z, ‖mask q a w f z‖ ^ 2 ≤ ∑' z, ‖f z‖ ^ 2 := by
  have h (g : ℤ × ℤ → ℂ) (hs : Function.support g ⊆ disc X) :
      ∑' z, ‖g z‖ ^ 2 = ∑ z ∈ disc X, ‖g z‖ ^ 2 := by
    apply tsum_eq_sum; intro z hz
    simp [show g z = 0 from not_ne_iff.mp (fun h => hz (hs h))]
  rw [h _ (mask_support p.support _ _ _), h _ p.support]
  refine sum_le_sum fun z _ => ?_; unfold mask; split <;> simp

lemma off_grid (p : Packet X R Y T D Q c W f) {m : ℕ} (hm : 2 * ⌊X⌋₊ < m) (w : ℤ × ℤ) :
    ∑ j ∈ grid m, offCost Q c w f (point m j) ≤
      R * (2 * (m : ℝ) ^ 2 * ∑' z, ‖f z‖ ^ 2) := by
  unfold offCost; rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.card (by positivity))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun q _ => ?_
  rw [sum_add_distrib, sample_parseval hm p.support, sample_parseval hm (mask_support p.support _ _ _)]
  linarith only [mul_le_mul_of_nonneg_left (mask_norm_cost p q (c q) w) (sq_nonneg (m : ℝ))]

structure Block (X θ R Y T D : ℝ) (Q : Finset ℕ) (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℂ)
    : Prop extends Packet X R Y T D Q c W f where
  exponent : θ < 1 / 8
  upper : R ≤ X
  units : Q ⊆ unitModuli X θ c
  dirs : W ⊆ directions X θ
  coeff : ∀ z, ‖f z‖ ≤ 1
  range : ∀ w ∈ W, ∀ z, f z ≠ 0 → (rad w : ℝ) * rad z ≤ X

lemma grid_mono {Y Z : ℝ} {m : ℕ} (hm : 2 * ⌊Y⌋₊ < m) (hz : Z ≤ Y) : 2 * ⌊Z⌋₊ < m :=
  lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.floor_mono hz)) hm

def physLoss (X : ℝ) := 540 * X * (1 + Real.log (10 * X)) ^ 64

lemma aggregate_grid (p : Block X θ R Y T D Q c W f) {m : ℕ} (hm : 2 * ⌊10 * X⌋₊ < m) :
    ∑ j ∈ grid m, ∑ w ∈ W, ‖sample (packetAggregate X D Q c f w) (point m j)‖ ^ 2 ≤
      (m : ℝ) ^ 2 * physLoss X := by
  have hb (w : ℤ × ℤ) (hw : w ∈ W) : Function.support (packetAggregate X D Q c f w) ⊆ disc (10 * X) := by
    intro z hz
    obtain ⟨q, hq, hn⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact bounded_support (p.norms w hw).1 (bounded_gram (p.pos q hq) (c q) (p.normal q hq w hw)
      p.coeff (p.range w hw)) hn
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (physical_space p.size p.exponent p.units p.dirs
    (p := fun _ _ => bandKernel X D) (f := fun _ => f) p.normal (fun _ _ => p.coeff) p.range) (sq_nonneg _))
  rw [mul_sum]
  exact sum_le_sum fun w hw => (sample_parseval hm (hb w hw)).le

theorem residual_cost (p : Block X θ R Y T D Q c W f) (hl : 0 < L) (hk : 0 ≤ K)
    (hs : scarce K D Q W keep) {m : ℕ} (hm : 2 * ⌊10 * X⌋₊ < m) :
    2 * ∑ j ∈ grid m, sheetResidual X D Q c W f keep (point m j) ≤
      (m : ℝ) ^ 2 * ((K * L + 2 * R * W.card * (1 / X ^ 16) ^ 2) * (∑' z, ‖f z‖ ^ 2) + physLoss X / L) := by
  have hm' := grid_mono hm (by linarith [p.size] : X ≤ 10 * X)
  rw [mul_sum]
  refine (sum_le_sum fun j hj => residual_one_site p.toPacket hl hk hs (grid_point hj)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, ← mul_sum, ← mul_sum,
    sample_parseval hm' p.support, sum_comm (s := grid m) (t := W) (f := fun j w => offCost Q c w f (point m j))]
  have ho := sum_le_sum (s := W) (fun w _ => off_grid p.toPacket hm' w)
  rw [sum_const, nsmul_eq_mul] at ho
  refine (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (aggregate_grid p hm) hl.le))
    (mul_le_mul_of_nonneg_left ho (sq_nonneg _))).trans_eq ?_
  ring

variable {U E F Z V ρ : ℝ}

lemma cut_grid (p : Packet X R Y T D Q c W f) (hz : 0 < Z) (hg : Captured Y D U E Z V ρ Q W keep)
    {m q : ℕ} (hm : 2 * ⌊4 * X⌋₊ < m) (hq : q ∈ Q) (hd : q ∣ m) :
    (m : ℝ) ^ 2 * ∑ w ∈ W, packetEnergy q (c q) w (bandKernel X D) f ≤
      (∑ j ∈ grid m, freqWeight X R Y T U E Z V ρ W q (point m j) * ‖sample f (point m j)‖ ^ 2) +
      2 * ∑ j ∈ grid m, crossCost q (c q) W (bandKernel X D) f (removed keep f) (point m j) := by
  have hq' := p.pos q hq
  have hm' : 0 < m := by omega
  calc
    _ = ∑ j ∈ grid m, maskCost q (c q) W (bandKernel X D) f (point m j) := by
      unfold maskCost; rw [mul_sum, sum_comm (s := grid m)]
      exact sum_congr rfl fun w hw => packet_samples hq' (c q) (p.norms w hw).1 (p.normal q hq w hw)
        (p.maskBound q hq w hw) hm
    _ ≤ _ := by
      rw [grid_partition hm' hq' hd, grid_partition hm' hq' hd
        (fun t => freqWeight X R Y T U E Z V ρ W q t * ‖sample f t‖ ^ 2),
        grid_partition hm' hq' hd (crossCost _ _ _ _ _ _), mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun i _ => sheet_cut p hz hq hg _

def blockMinor (X R Y T U E F Z K L : ℝ) (W : Finset (ℤ × ℤ)) :=
  freqMinor X R Y T U E F Z W + (K * L + 2 * R * W.card * (1 / X ^ 16) ^ 2)

lemma freqMinor_nonneg (p : Packet X R Y T D Q c W f) (b : Crowd R U E F Z) :
    0 ≤ freqMinor X R Y T U E F Z W := by
  have := p.norm; have := p.cutoff; have := b.rate; have := b.radius; have := b.order
  have := b.saving; have := b.error; have := b.divisors; have := Real.log_nonneg p.size
  unfold freqMinor crowdLoss; positivity

theorem cut_energy (p : Block X θ R Y T D Q c W f) (b : Crowd R U E F Z)
    (hg : Captured Y D U E Z V ρ Q W keep) (hl : 0 < L) (hk : 0 ≤ K) (hs : scarce K D Q W keep)
    (hv : 1 ≤ V) (hρ : 0 < ρ) {M A : ℝ} (hdisk : diskSaving V ρ M f)
    (ha : (∑' z, ‖f z‖ ^ 2) ≤ A) :
    totalEnergy Q c W (bandKernel X D) f ≤
      blockMinor X R Y T U E F Z K L W * A + 8 * T ^ 5 * Y * (36 * V ^ 3 * ρ ^ 2 * M ^ 2) + physLoss X / L := by
  obtain ⟨m, hm, hmd, hdiv⟩ := grid_exists Q p.pos (10 * X) hρ
  have hm' : 0 < m := by omega
  have hmX := grid_mono hm (by linarith [p.size] : X ≤ 10 * X)
  have hm4 := grid_mono hm (by linarith [p.size] : 4 * X ≤ 10 * X)
  have ht := p.cutoff
  have hy := p.norm
  have hr := p.radius
  have hn := freqMinor_nonneg p.toPacket b
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m : ℝ) ^ 2)).mp
  rw [totalEnergy, mul_sum]
  refine (sum_le_sum fun q hq => cut_grid p.toPacket b.saving hg hm4 hq (hdiv q hq)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_comm, sum_comm (s := Q)]
  simp only [← sum_mul, residual_eq p.toPacket]
  have hr' := residual_cost p hl hk hs hm
  refine (add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (freq_sum (V := V) (ρ := ρ)
    p.toPacket b p.upper (point m j)) (sq_nonneg (‖sample f (point m j)‖))) hr').trans ?_
  rw [show (∑ j ∈ grid m, (freqMinor X R Y T U E F Z W +
      (if point m j ∈ diskCover V ρ then 8 * T ^ 5 * Y else 0)) * ‖sample f (point m j)‖ ^ 2) =
      freqMinor X R Y T U E F Z W * ((m : ℝ) ^ 2 * ∑' z, ‖f z‖ ^ 2) +
      8 * T ^ 5 * Y * ∑ j ∈ majorSites m V ρ, ‖sample f (point m j)‖ ^ 2 by
        simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, ← sum_filter, ← mul_sum,
          sample_parseval hmX p.support, majorSites]]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha
    (sq_nonneg _)) hn) (mul_le_mul_of_nonneg_left (sampled_major hm' hv hρ hmd hdisk) (by positivity :
    0 ≤ 8 * T ^ 5 * Y))) (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ K * L + 2 * R * W.card * (1 / X ^ 16) ^ 2)) (physLoss X / L))
    (sq_nonneg (m : ℝ)))).trans_eq ?_
  unfold blockMinor; ring

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
