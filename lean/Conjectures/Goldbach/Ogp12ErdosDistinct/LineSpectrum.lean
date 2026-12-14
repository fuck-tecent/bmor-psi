import Conjectures.Goldbach.Ogp12ErdosDistinct.GridSamples

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset ComplexConjugate
noncomputable section

def lineArg (q : ℕ) (w : ℤ × ℤ) (t : ℝ × ℝ) := -((q : ℝ) * phaseDot (turn w) t)

def response (q : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (t : ℝ × ℝ) :=
  ‖multiplier p (lineArg q w t)‖ ^ 2

lemma response_le {X : ℝ} {q : ℕ} {w : ℤ × ℤ} {p : ℤ → ℂ} (hp : NormalKernel X q w p)
    (t : ℝ × ℝ) : response q w p t ≤ 1 := pow_le_one₀ (norm_nonneg _) (multiplier_norm hp _)

lemma response_sheet {q : ℕ} (hq : 0 < q) (w : ℤ × ℤ) (p : ℤ → ℂ) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    response q w p (t + point q i) = response q w p t := by
  have he (k : ℤ) : (k : ℝ) * lineArg q w (t + point q i) = (k : ℝ) * lineArg q w t +
      ↑(-k * ((turn w).1 * (i.1 : ℤ) + (turn w).2 * (i.2 : ℤ))) := by
    simp only [lineArg, phaseDot, point, Prod.fst_add, Prod.snd_add]
    push_cast; field_simp; ring
  simp only [response, multiplier, he, wave_add, wave_integer, mul_one]

lemma shifted_wave (q : ℕ) (w : ℤ × ℤ) (t : ℝ × ℝ) (k : ℤ) (z : ℤ × ℤ) :
    wave (phaseDot z t) = wave (k * lineArg q w t) * wave (phaseDot (shift q w k z) t) := by
  rw [← wave_add]; congr 1
  simp only [lineArg, shift, phaseDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  ring

lemma sample_summable {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (t : ℝ × ℝ) :
    Summable fun z => f z * wave (phaseDot z t) := by
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  intro z hz
  exact mul_eq_zero_of_left (not_ne_iff.mp fun h => hz (hf.mem_toFinset.mpr h)) _

theorem sample_line (q : ℕ) (w : ℤ × ℤ) {p : ℤ → ℂ} (hp : (Function.support p).Finite)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (t : ℝ × ℝ) :
    sample (lineOp q w p f) t = multiplier p (lineArg q w t) * sample f t := by
  let K := hp.toFinset
  let F (z : ℤ × ℤ) := f z * wave (phaseDot z t)
  let P (k : ℤ) := p k * wave (k * lineArg q w t)
  have hp₀ (k : ℤ) (hk : k ∉ K) : p k = 0 := not_ne_iff.mp fun h => hk (hp.mem_toFinset.mpr h)
  have he (z : ℤ × ℤ) : lineOp q w p f z * wave (phaseDot z t) = ∑ k ∈ K, P k * F (shift q w k z) := by
    rw [lineOp, tsum_eq_sum (s := K) (fun k hk => by rw [hp₀ k hk, zero_mul]), sum_mul]
    refine sum_congr rfl fun k _ => ?_
    rw [shifted_wave q w t k z]; unfold P F; ring
  have hfin : ∀ k ∈ K, Summable fun z => P k * F (shift q w k z) := fun k _ =>
    ((sample_summable hf t).comp_injective (Equiv.addRight ((k * (q : ℤ)) • turn w)).injective).mul_left _
  change (∑' z, lineOp q w p f z * wave (phaseDot z t)) = (∑' k, P k) * ∑' z, F z
  simp_rw [he]
  rw [Summable.tsum_finsetSum hfin, tsum_eq_sum (s := K) (fun k hk => by unfold P; rw [hp₀ k hk, zero_mul]),
    sum_mul]
  exact sum_congr rfl fun k _ => by
    rw [tsum_mul_left]; exact congrArg (P k * ·) ((Equiv.addRight ((k * (q : ℤ)) • turn w)).tsum_eq F)

lemma dual_multiplier (p : ℤ → ℂ) (s : ℝ) : multiplier (dualKernel p) s = conj (multiplier p s) := by
  rw [multiplier, multiplier, ← (Equiv.neg ℤ).tsum_eq, starRingEnd_apply, tsum_star]
  refine tsum_congr fun k => ?_
  simp [dualKernel, ← wave_neg, mul_comm]

lemma line_finite {p : ℤ → ℂ} (hp : (Function.support p).Finite)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (q : ℕ) (w : ℤ × ℤ) :
    (Function.support (lineOp q w p f)).Finite := by
  apply (hp.biUnion (fun k _ => hf.preimage (Equiv.addRight ((k * (q : ℤ)) • turn w)).injective.injOn)).subset
  intro z hz
  have hex : ∃ k, p k * f (shift q w k z) ≠ 0 := by
    by_contra! h; exact hz (by simp [lineOp, h])
  obtain ⟨k, hk⟩ := hex
  exact Set.mem_iUnion₂.mpr ⟨k, (mul_ne_zero_iff.mp hk).1, (mul_ne_zero_iff.mp hk).2⟩

theorem sample_gram {X : ℝ} {q : ℕ} (c : ℕ) {w : ℤ × ℤ} {p : ℤ → ℂ} (hp : NormalKernel X q w p)
    {f : ℤ × ℤ → ℂ} (hf : (Function.support f).Finite) (t : ℝ × ℝ) :
    sample (gram q c w p f) t = response q w p t * sample (mask q c w f) t := by
  have hm : (Function.support (mask q c w f)).Finite := hf.subset (mask_support (Set.Subset.rfl) q c w)
  rw [gram, sample_line q w (dual_normal hp).1.1 (line_finite hp.1.1 hm q w),
    sample_line q w hp.1.1 hm, dual_multiplier, ← mul_assoc, mul_comm (conj _),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, response]

theorem sample_aggregate {X : ℝ} {Q : Finset ℕ} (c : ℕ → ℕ) {w : ℤ × ℤ}
    {p : ℕ → ℤ × ℤ → ℤ → ℂ} (hp : ∀ q ∈ Q, NormalKernel X q w (p q w))
    {f : ℤ × ℤ → ℤ × ℤ → ℂ} (hf : (Function.support (f w)).Finite) (t : ℝ × ℝ) :
    sample (aggregate Q c p f w) t =
      ∑ q ∈ Q, (response q w (p q w) t : ℂ) * sample (mask q (c q) w (f w)) t := by
  let G := fun q => gram q (c q) w (p q w) (f w)
  have hg (q : ℕ) (hq : q ∈ Q) : (Function.support (G q)).Finite := by
    have hm : (Function.support (mask q (c q) w (f w))).Finite :=
      hf.subset (mask_support Set.Subset.rfl q (c q) w)
    exact line_finite (dual_normal (hp q hq)).1.1 (line_finite (hp q hq).1.1 hm q w) q w
  change (∑' z, (∑ q ∈ Q, G q z) * wave (phaseDot z t)) = _
  simp_rw [sum_mul]
  rw [Summable.tsum_finsetSum (fun q hq => sample_summable (hg q hq) t)]
  exact sum_congr rfl fun q hq => sample_gram (c q) (hp q hq) hf t

def packetEnergy (q c : ℕ) (w : ℤ × ℤ) (p : ℤ → ℂ) (f : ℤ × ℤ → ℂ) :=
  ∑' z, ‖lineOp q w p (mask q c w f) z‖ ^ 2

lemma energy_packet {X : ℝ} {q : ℕ} (hq : 0 < q) (c : ℕ) {w : ℤ × ℤ} (hw : 0 < rad w)
    {p : ℤ → ℂ} (hp : Kernel X q w p) :
    energy X q c w p = packetEnergy q c w p (amplitude X w) := (energy_eq hq c hw hp).symm

lemma bounded_support {q c : ℕ} {w : ℤ × ℤ} {Y : ℝ} (hw : 0 < rad w) {f : ℤ × ℤ → ℂ}
    (hf : boundedMask Y q c w f) : Function.support f ⊆ disc Y := by
  intro z hz
  apply mem_disc.mpr
  exact (Nat.le_mul_of_pos_left _ hw).trans (Nat.le_floor (by rw [Nat.cast_mul]; exact (hf.2 z hz).1))

theorem packet_samples {X : ℝ} {q m : ℕ} (hq : 0 < q) (c : ℕ) {w : ℤ × ℤ} (hw : 0 < rad w)
    {p : ℤ → ℂ} (hp : NormalKernel X q w p) {f : ℤ × ℤ → ℂ} (hf : boundedMask X q c w (mask q c w f))
    (hm : 2 * ⌊4 * X⌋₊ < m) :
    (m : ℝ) ^ 2 * packetEnergy q c w p f =
      ∑ j ∈ grid m, response q w p (point m j) * ‖sample (mask q c w f) (point m j)‖ ^ 2 := by
  have hb := bounded_line hq hp hf
  rw [show 2 * X + 2 * X = 4 * X by ring] at hb
  have hfin := (disc X).finite_toSet.subset (bounded_support hw hf)
  rw [packetEnergy, ← sample_parseval hm (bounded_support hw hb)]
  exact sum_congr rfl fun j _ => by rw [sample_line q w hp.1.1 hfin, norm_mul, mul_pow, response]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
