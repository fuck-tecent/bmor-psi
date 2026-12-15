import Conjectures.Goldbach.Ogp01Maass.CuspSpectrum

noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift

def CuspLipschitz (f : ℂ → ℂ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ z : ℂ, 0 < z.im → ∀ t : ℝ,
    ‖f (-1/(z+t))-f (-1/z)‖ ≤ L * |t| / z.im

def GridFourier : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, q.Prime → ∀ M y : ℝ, 0 < M → 0 < y →
    ∀ g : ℝ → ℂ, Function.Periodic g 1 → (∀ x, ‖g x‖ ≤ M) →
    (∀ x, ‖g (x+1/(q:ℝ))-g x‖ ≤ M / ((q:ℝ)*y)) →
    ∃ c : ℕ → ℂ, (∑ n ∈ range q, ‖c n‖) ≤ C*M*(1+Real.sqrt (1/y)) ∧
      ∀ j : ℤ, g ((j:ℝ)/q) = ∑ n ∈ range q, c n * phase q (n*j)

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

lemma phase_congr {q : ℕ} (hq : 0 < q) {u v : ℤ}
    (h : (u:ZMod q) = (v:ZMod q)) : phase q u = phase q v := by
  have hd := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff v u q).mp h.symm)
  have he := (phase_iff hq (u-v)).mpr hd
  rw [← sub_add_cancel u v,phase_add,he,one_mul]

lemma spectrum_reindex {q : ℕ} (hq : 0 < q) (A : ℤ) {c : ℕ → ℂ} {B : ℝ}
    (hb : (∑ n ∈ range q, ‖c n‖) ≤ B) :
    Spectrum q (fun m => ∑ n ∈ range q, c n * phase q (n*(A*invLift q m))) B := by
  let : NeZero q := ⟨hq.ne'⟩
  let idx (n : ℕ) := ((n:ZMod q)*A).val
  have hi (n : ℕ) (_ : n ∈ range q) : idx n ∈ range q := mem_range.mpr (ZMod.val_lt _)
  refine ⟨fun i => ∑ n ∈ (range q).filter (fun n => idx n = i), c n, ?_,?_⟩
  · refine le_trans (sum_le_sum fun _ _ => norm_sum_le _ _) ?_
    rw [sum_fiberwise_of_maps_to hi]
    exact hb
  intro m _ _
  dsimp only
  rw [← sum_fiberwise_of_maps_to hi (fun n => c n * phase q (n*(A*invLift q m)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun n hn => ?_
  rw [← (mem_filter.mp hn).2]
  apply congrArg (c n * ·)
  apply phase_congr hq
  simp only [Int.cast_mul,Int.cast_natCast]
  unfold idx
  rw [ZMod.natCast_val,ZMod.cast_id,mul_assoc]

lemma cusp_period (H : Form χ f a) {w : ℂ} (hw : 0 < w.im) :
    f (-1/(w+N)) = f (-1/w) := by
  have hw' : w ≠ 0 := by rintro rfl; simp at hw
  have h := (H.modular 1 0 (-N) 1 (by ring)).1 (dvd_neg.mpr (dvd_refl _))
    _ (negative_inverse_pos hw)
  have hc := cusp_compose (-1) 0 (-N) 1 hw'
  simp only [neg_neg,one_mul,add_zero,zero_mul,zero_add] at hc
  simpa only [Int.cast_neg,Int.cast_natCast,Int.cast_one,Int.cast_zero,one_mul,add_zero,
    map_one,hc] using h

def horocycle (N : ℕ) (f : ℂ → ℂ) (w : ℂ) (x : ℝ) := f (-1 / (w + N*(x:ℂ)))

lemma horocycle_periodic (H : Form χ f a) {w : ℂ} (hw : 0 < w.im) :
    Function.Periodic (horocycle N f w) 1 := by
  intro x
  unfold horocycle
  rw [Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,← add_assoc]
  exact cusp_period H (by simpa using hw)

lemma horocycle_diff {L : ℝ} (hl : ∀ z : ℂ, 0 < z.im → ∀ t : ℝ,
    ‖f (-1/(z+t))-f (-1/z)‖ ≤ L * |t| / z.im) {w : ℂ} (hw : 0 < w.im)
    {q : ℕ} (hq : 0 < q) (N : ℕ) (x : ℝ) :
    ‖horocycle N f w (x+1/(q:ℝ)) - horocycle N f w x‖ ≤ L*N / ((q:ℝ)*w.im) := by
  have h := hl (w+N*(x:ℂ)) (by simpa using hw) ((N:ℝ)/q)
  rw [abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/q)] at h
  have he : (w+N*(x:ℂ)).im = w.im := by simp
  rw [he,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at h
  unfold horocycle
  rw [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
    mul_add,← add_assoc,← mul_div_assoc,mul_one]
  exact h.trans_eq (by field_simp)

theorem cusp_of_grid (H : Form χ f a) (hl : CuspLipschitz f) (hg : GridFourier) :
    ∃ K : ℝ, 0 < K ∧ CuspSpectrum N f K := by
  obtain ⟨C,hC,hg⟩ := hg
  obtain ⟨L,hL,hl⟩ := hl
  obtain ⟨R,hR⟩ := MaassMode.globalBound H.level H.smooth.continuousOn H.modular
  let M := max R (L*N)
  have hN := H.level
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < L*N) (le_max_right _ _)
  refine ⟨C*M,by positivity,?_⟩
  intro q r hq _ hr z hz A
  let w := cuspZero q r 0 z
  have hw : 0 < w.im := cuspZero_pos _ hq.pos hr hz
  obtain ⟨c,hc,he⟩ := hg q hq M w.im hM hw (horocycle N f w) (horocycle_periodic H hw)
    (fun x => (hR _ (negative_inverse_pos (show 0 < (w+N*(x:ℂ)).im by simpa using hw))).trans
      (le_max_left _ _))
    (fun x => (horocycle_diff hl hw hq.pos N x).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hfun : (fun m : ℕ => f (-1 / cuspZero q r (N * (A * invLift q m)) z)) =
      fun m : ℕ => ∑ n ∈ range q, c n * phase q (n*(A*invLift q m)) := by
    funext m
    rw [← he (A*invLift q m)]
    unfold horocycle w cuspZero
    push_cast
    congr 3
    ring
  rw [hfun]
  exact spectrum_reindex hq.pos A hc

end MaassReduction.Harcos
end
