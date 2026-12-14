import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part001Poisson
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part049Disc
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part052Basic
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part053NormalRegister
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part055StepArrow
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part058DiskProducts
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part063MatrixAction
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part065Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part103Amplification
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part112Equivariance

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Potential
section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence

noncomputable section
open Metric Filter Topology InnerProductSpace Real

def knot (n i : ℕ) : ℂ :=
  1 / 2 + ((i : ℂ) / n) * Complex.I

@[simp] public theorem re_knot (n i : ℕ) : (knot n i).re = 1 / 2 := by simp [knot]
@[simp] public theorem im_knot (n i : ℕ) : (knot n i).im = (i : ℝ) / n := by simp [knot]

variable {n i : ℕ}

theorem norm_knot (hi : i < n) : ‖knot n i‖ ≤ 2 := by
  unfold knot
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast,
    Complex.norm_ofNat]
  have : (i : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi.le) (by positivity)
  linarith

private def g (n x : ℝ) : ℝ := x * (log (x / n) - 1)

private theorem x_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * log y ≤ x * log x + y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at h
  linarith

private theorem g_min {n x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) : -n ≤ g n x := by
  unfold g
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx, zero_mul]; linarith
  · rw [log_div hx.ne' hn.ne']
    linarith [x_log hx hn]

private theorem g_step {n x : ℝ} (hn : 0 < n) (hx : 1 ≤ x) :
    g n x - g n (x - 1) ≤ log (x / n) := by
  unfold g
  rcases hx.eq_or_lt with rfl | hx
  · simp only [one_mul, sub_self, zero_mul]; linarith
  · rw [log_div (by linarith) hn.ne', log_div (by linarith) hn.ne']
    linarith [x_log (show 0 < x - 1 by linarith) (show 0 < x by linarith)]

open Finset

private theorem fence_log (hn : 0 < n) {z : ℂ}
    (hz : ∀ i < n, exp (-(n : ℝ)) ≤ ‖z - knot n i‖) :
    -5 * n ≤ ∑ i ∈ range n, log ‖z - knot n i‖ := by
  obtain ⟨j, hj, hmin⟩ := exists_min_image (range n) (fun i => ‖z - knot n i‖)
    ⟨0, mem_range.mpr hn⟩
  have hj' := mem_range.mp hj
  let p (i : ℕ) := if i ≤ j then -g (2 * n) ((j : ℝ) - i) else g (2 * n) ((i : ℝ) - j - 1) - n
  have hn' : 0 < 2 * (n : ℝ) := by positivity
  refine le_trans ?_ (sum_le_sum (f := fun i => p (i+1) - p i) ?_)
  · rw [sum_range_sub p n]
    dsimp only [p]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj'
    linarith [g_min hn' (show 0 ≤ (n : ℝ) - j - 1 by linarith),
      g_min hn' (show 0 ≤ (j : ℝ) - ((0:ℕ) : ℝ) by simp)]
  intro i hi
  have b := Complex.abs_im_le_norm (knot n j - knot n i)
  rw [Complex.sub_im, im_knot, im_knot, ← sub_div] at b
  have b' := b.trans (norm_sub_le_norm_sub_add_norm_sub (knot n j) z (knot n i))
  rw [norm_sub_rev (knot n j) z] at b'
  dsimp only [p]
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), Nat.cast_add, Nat.cast_one, neg_sub_neg,
      ← sub_sub]
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    refine (g_step hn' (by linarith)).trans (log_le_log (div_pos (by linarith) hn') ?_)
    rw [mul_comm 2, ← div_div]
    linarith [(abs_le.mp b').2, hmin i hi]
  · subst i
    simpa [g] using log_le_log (exp_pos _) (hz j hj')
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.cast_add, Nat.cast_one,
      sub_sub_sub_cancel_right, show (i : ℝ) + 1 - j - 1 = i - j by ring]
    have hi' : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    refine (g_step hn' (by linarith)).trans (log_le_log (div_pos (by linarith) hn') ?_)
    rw [mul_comm 2, ← div_div, ← neg_sub (j : ℝ), neg_div]
    linarith [(abs_le.mp b').1, hmin i hi]

/-- Maximum estimate with controlling values on outer circle and the fence. -/
theorem estimate (hn : 0 < n) {R L C B : ℝ}
    (hL : 0 ≤ L) (hR : 2 + exp L ≤ R)
    (hC : 0 ≤ C)
    {f : ℂ → ℝ} (hf : Subharmonic f (closedBall 0 R))
    (outer : ∀ z, ‖z‖ = R → f z ≤ B+C)
    (fence : ∀ z, ‖z‖ ≤ R → ∀ i < n, ‖z - knot n i‖ ≤ exp (-(n : ℝ)) → f z ≤ B) :
    L * (f 0 - B) ≤ 6 * C := by
  let score (z : ℂ) := ∑ i ∈ range n, -log ‖z - knot n i‖
  let clear := {z : ℂ | ∀ i < n, exp (-(n : ℝ)) ≤ ‖z - knot n i‖}
  let s := closedBall (0 : ℂ) R ∩ clear
  have hs : IsCompact s := by
    refine (isCompact_closedBall ..).inter_right ?_
    dsimp only [clear]
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have test : Subharmonic (fun z => (n * L) * f z + C * score z) s := by
    refine ((hf.mono Set.inter_subset_left).nonneg_mul (by positivity)).add
      ((Subharmonic.sum ?_).nonneg_mul hC)
    intro i hi
    refine Subharmonic.harmonicOnNhd ?_
    intro z hz
    exact ((analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
      (norm_pos_iff.mp ((exp_pos _).trans_le (hz.2 i (mem_range.mp hi))))).neg
  have edge (z) (hz : z ∈ frontier s) :
      (n * L) * f z + C * score z ≤ n * L * B + (5*n) * C := by
    have hz' : z ∈ s := hs.isClosed.frontier_subset hz
    have hnz : ‖z‖ ≤ R := by simpa using hz'.1
    rcases hnz.eq_or_lt with h | h
    · have sc : score z ≤ n * -L := by
        simpa using (show score z ≤ ∑ _i ∈ range n, -L from sum_le_sum fun i hi => by
          have hlow : exp L ≤ ‖z - knot n i‖ := by
            linarith [norm_sub_norm_le z (knot n i), norm_knot (mem_range.mp hi)]
          simpa using neg_le_neg (log_le_log (exp_pos _) hlow))
      linear_combination (n*L) * outer z h + C * sc + 5*n * hC
    · have low : f z ≤ B := by
        by_contra! hh
        have all : ∀ i ∈ range n, ∀ᶠ w in 𝓝 z, exp (-(n : ℝ)) ≤ ‖w - knot n i‖ := by
          intro i hi
          have hhi : exp (-(n : ℝ)) < ‖z - knot n i‖ :=
            lt_of_not_ge fun hno => hh.not_ge (fence z hnz i (mem_range.mp hi) hno)
          exact (show ContinuousAt (fun w => ‖w - knot n i‖) z by fun_prop).eventually
            (le_mem_nhds hhi)
        apply hz.2
        apply mem_interior_iff_mem_nhds.mpr
        refine inter_mem (closedBall_mem_nhds_of_mem (by simpa)) ?_
        filter_upwards [(eventually_all_finset _).mpr all] with z hz
        exact fun i hi => hz i (mem_range.mpr hi)
      have sc : score z ≤ 5*n := by
        rw [show score z = _ from sum_neg_distrib ..]
        linarith [fence_log hn hz'.2]
      linear_combination (n*L)*low + C*sc
  by_cases h : (0 : ℂ) ∈ clear
  · have hs0 := test.le_const hs edge 0 ⟨by
      simpa using (show 0 ≤ R by linarith [exp_pos L]), h⟩
    have sc : -(n : ℝ) ≤ score 0 := by
      simpa using (show ∑ _i ∈ range n, (-1:ℝ) ≤ score 0 from sum_le_sum fun i hi => by
        have hp := log_le_sub_one_of_pos ((exp_pos _).trans_le (h i (mem_range.mp hi)))
        rw [zero_sub, norm_neg] at hp ⊢
        linarith [norm_knot (mem_range.mp hi)])
    refine le_of_mul_le_mul_left ?_ (show 0 < (n : ℝ) by positivity)
    linear_combination hs0 + C*sc
  · simp only [clear, Set.mem_ofPred, not_forall, not_le] at h
    obtain ⟨i, hi, hh⟩ := h
    exact (mul_nonpos_of_nonneg_of_nonpos hL (sub_nonpos.mpr
      (fence 0 (by simp; linarith [exp_pos L]) i hi hh.le))).trans (by positivity)

end
end OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence

end

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Maximum
section

open OAI.Analysis

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence

open Metric Set Filter Real Growth

private theorem choose_max {n : ℕ} (hn : 0 < n) {L R : ℝ} (hL : 0 ≤ L)
    (hR : 2 + exp L ≤ R)
    {p : ℂ → ℝ} (hp : Subharmonic p (closedBall 0 1)) :
    ∃ (w z : ClosedUnitDisc) (j : ℕ), j < n ∧ ‖(R:ℂ) * z - knot n j‖ ≤ exp (-(n : ℝ)) ∧
      L * (p 0 - p z) ≤ 6 * (p w - p z) := by
  have hR' : 0 < R := by linarith [exp_pos L]
  let f (z : ℂ) := p (z / R)
  have hm : MapsTo (fun z : ℂ => z / R) (closedBall 0 R) (closedBall 0 1) := by
    intro z hz
    simpa [norm_div, abs_of_pos hR', div_le_one hR'] using hz
  have hf : Subharmonic f (closedBall 0 R) :=
    hp.comp_analytic (fun _ _ => analyticAt_id.div_const) hm
  let t := closedBall (0 : ℂ) R
  let s := t ∩ ⋃ i : Fin n, closedBall (knot n i) (exp (-(n : ℝ)))
  have ht : IsCompact t := isCompact_closedBall ..
  have hs : IsCompact s := ht.inter_right (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  have ne : s.Nonempty := by
    refine ⟨knot n 0, ?_, mem_iUnion.mpr ⟨⟨0, hn⟩, mem_closedBall_self (exp_pos _).le⟩⟩
    simpa [t] using (norm_knot hn).trans (show 2 ≤ R by linarith [exp_pos L])
  obtain ⟨w, hw, mw⟩ := ht.exists_isMaxOn (ne.mono inter_subset_left) hf.continuousOn
  obtain ⟨z, hz, mz⟩ := hs.exists_isMaxOn ne (hf.continuousOn.mono inter_subset_left)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hz.2
  refine ⟨⟨_,hm hw⟩, ⟨_,hm hz.1⟩, j, j.isLt, ?_, ?_⟩
  · have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR'.ne'
    simpa [mul_div_cancel₀ _ hr, dist_eq_norm] using hj
  rw [show p 0 = f 0 by simp [f]]
  refine estimate hn hL hR (sub_nonneg.mpr (mw hz.1)) hf ?_ ?_
  · intro w' hw'
    rw [add_sub_cancel]
    exact mw (by simpa [t] using hw'.le)
  · intro z' hz' j' hj' hh'
    apply mz
    exact ⟨by simpa [t], mem_iUnion.mpr ⟨⟨j', hj'⟩, by simpa [dist_eq_norm]⟩⟩

variable {ι : Type*}

theorem estimate_subharmonicProfile {u : Ultrafilter ι} {X Y C : RealGerm u}
    {n : ι → ℕ} (hn : ∀ i, 0 < n i)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 2 + exp L ≤ R)
    {f : (ι → ClosedUnitDisc) → RealGerm u}
    (hf : SubharmonicProfile f)
    (center : f (fun _ => ⟨0,by simp⟩) = X)
    (global : ∀ w, 0 ≤ f w ∧ f w ≤ C)
    (fence : ∀ (z : ι → ClosedUnitDisc) (j : ι → ℕ), (∀ i, j i < n i) →
        (∀ i, ‖(R:ℂ) * z i - knot (n i) (j i)‖ ≤ exp (-(n i : ℝ))) → f z ≤ Y) :
    algebraMap ℝ _ L * (X - Y) ≤ 6 * C := by
  obtain ⟨p,hp,he⟩ := hf
  choose w z j hj hj' hj'' using fun i => choose_max (hn i) hL hR (hp i)
  have : algebraMap ℝ _ L * (X - f z) ≤ 6 * (f w - f z) := by
    rw [← center, ← he, ← he, ← he, ← trim_sub, ← trim_sub, ← trim_const_mul,
      ← map_ofNat (algebraMap ℝ (RealGerm u)) 6, ← trim_const_mul]
    exact trim_mono (.of_forall hj'')
  refine le_trans ?_ (this.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (global z).1).trans (global w).2) (by norm_num)))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (fence z j hj hj') _) (by positivity)

theorem estimate_end {u : Ultrafilter ι} {X Y C : RealGerm u}
    (hC : ∃ c : ℝ, C ≤ algebraMap ℝ _ c)
    (h : ∀ L : ℝ, 0 ≤ L → algebraMap ℝ _ L * (X - Y) ≤ 6 * C) :
    ∀ ε > (0 : ℝ), X ≤ Y + algebraMap ℝ _ ε := by
  obtain ⟨c, hc⟩ := hC
  intro ε hε
  let L := (6 * |c| + 1) / ε
  have hL : 0 < L := by dsimp only [L]; positivity
  have hLE : 6*c ≤ L*ε := by
    dsimp only [L]
    rw [div_mul_cancel₀ _ hε.ne']
    linarith [le_abs_self c]
  rw [← sub_le_iff_le_add']
  refine le_of_mul_le_mul_left ((h L hL.le).trans ?_) (by positivity)
  rw [← map_mul]
  refine le_trans ?_ ((algebraMap_strictMono _).monotone hLE)
  rw [map_mul, map_ofNat]
  gcongr

end OAI.NumberTheory.Transcendence.Schanuel.Signs.Fence

end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Permutation
section

/-!
# Circuit identity for the full spark, and a bus identity
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

open StateSpace Circuit

theorem spark_eq_run : W.spark s L =
    StateFamily.run (fun i => (bitsChart Unit (show L + M.N = _ from rfl) i).symm)
      (((W.rawTest s L).run (fun i => (ComplexDigits.unit (L i)).symm.toEquiv)).pack (StateFamily.anchor _ _ 1)) := by
  funext i
  rw [spark, MatrixAction.spark, StateFamily.run, StateFamily.pack, StateFamily.run, StateFamily.anchor, rawTest]
  rw [← run_seq, ← (M.arena i).run_anchor (ComplexDigits.unit (M.N i)).symm.toEquiv,
    ← run_par, ← run_seq]
  exact congrArg (run · _) (Equiv.ext fun _ => rfl)

end ScalarTest

theorem ComplexDigits.low_high_cross {α : Type} {m n k : ℕ} (h : m ≤ n) (x : ComplexDigits (m+k) α) :
    ComplexDigits.low (Nat.le_add_right n k) (ComplexDigits.high (Nat.add_le_add_right h k) x) =
      ComplexDigits.high h (ComplexDigits.low (Nat.le_add_right m k) x) := by
  suffices ∀ y : Bits (m+k),
      Bits.low (Nat.le_add_right n k) (Bits.high (Nat.add_le_add_right h k) y) =
        Bits.high h (Bits.low (Nat.le_add_right m k) y) from
    funext fun _ => Prod.ext (this _) (this _)
  intro y
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective y
  rw [Bits.high_intCast, map_mul, map_pow, map_ofNat, map_intCast,
    map_intCast, Bits.high_intCast, show n+k-(m+k)=n-m by omega]

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Binary
section

/-!
# Losing bits with a dyadic matrix

If the low `b` bits of `x` are known, that determines
the low `a` bits after applying a rounded matrix
with at most `b-a` dyadic digits in the denominator.
This is literal bit compatibility, not merely up to thin maps.
Used in diamond resolution at fence knots.
-/

section
namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register Growth MovingFlags Filter
open scoped Alphabet

def Binary (d : ℕ) (z : ℂ) : Prop :=
  2 ^ d * z.re ∈ (⊥ : Subring ℝ) ∧ 2 ^ d * z.im ∈ (⊥ : Subring ℝ)

namespace Binary

variable {d : ℕ} {z : ℂ}

theorem mono {e} (h : Binary d z) (he : d ≤ e) : Binary e z := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [add_comm, Binary, pow_add, mul_assoc, mul_assoc]
  exact ⟨mul_mem (pow_mem (ofNat_mem ..) _) h.1, mul_mem (pow_mem (ofNat_mem ..) _) h.2⟩

theorem neg (h : Binary d z) : Binary d (-z) := by simpa [Binary] using h

theorem zero (d) : Binary d 0 := by simp [Binary]
theorem one (d) : Binary d 1 := by
  simp [Binary]
  exact pow_mem (ofNat_mem ..) d

theorem rise_entries (h : Binary d z) (i j) : Binary d (rise z i j) := by
  rcases i with ⟨⟩|⟨⟩ <;> rcases j with ⟨⟩|⟨⟩
  · exact one _
  · exact h
  · exact zero _
  · exact one _

end Binary

variable {a b n : ℕ} {ι α β : Type}

private theorem bits_rd_eq {r s : ℝ} (h : (r - s) / 2^a ∈ (⊥ : Subring ℝ)) :
    Bits.rd a r = Bits.rd a s := by
  obtain ⟨k,hk⟩ := Subring.mem_bot.mp h
  rw [eq_div_iff (by positivity)] at hk
  rw [show r = s + ↑(k * 2 ^ a) by push_cast; linarith,
    Bits.rd, Bits.rd, Int.floor_add_intCast]
  push_cast
  rw [show (2 : Bits a) ^ a = 0 by exact_mod_cast ZMod.natCast_self (2^a), mul_zero, add_zero]

private theorem chip_low (ha : a ≤ b) (hb : b ≤ n)
    [Fintype α] (g : Matrix β α ℝ)
    (hg : ∀ i j, 2 ^ (b-a) * g i j ∈ (⊥ : Subring ℝ))
    (x : Chip n α) (i : β) :
    Bits.low (ha.trans hb) (Chip.round g x i) =
      Bits.low ha (Chip.round g (fun j => Bits.low hb (x j)) i) := by
  rw [Chip.round_apply, Chip.round_apply, Bits.rd, Bits.rd, map_intCast, map_intCast]
  apply bits_rd_eq
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine sum_mem fun j _ => ?_
  let k := (x j).val / 2^b
  have hv : ((x j).val : ℝ) = (Bits.low hb (x j)).val + 2^b * (k:ℝ) := by
    rw [Bits.low_val]
    exact_mod_cast (Nat.mod_add_div _ _).symm
  rw [hv, mul_add, add_sub_cancel_left, show _ / _ = 2^(b-a) * g i j * k by
    rw [pow_sub₀ _ (by norm_num) ha]; ring]
  exact mul_mem (hg i j) (natCast_mem ..)

private theorem bits_low (ha : a ≤ n) (x : ComplexDigits n α) :
    ComplexDigits.bits a α (ComplexDigits.low ha x) = fun i => Bits.low ha (ComplexDigits.bits n α x i) :=
  funext fun | .inl _ => rfl | .inr _ => rfl

theorem low_round_of_binary (ha : a ≤ b) (hb : b ≤ n)
    [Fintype α] (g : Matrix β α ℂ)
    (hg : ∀ i j, Binary (b-a) (g i j))
    (x : ComplexDigits n α) :
    ComplexDigits.low (ha.trans hb) (ComplexDigits.round g x) =
      ComplexDigits.low ha (ComplexDigits.round g (ComplexDigits.low hb x)) := by
  apply (ComplexDigits.bits a β).injective
  rw [bits_low, bits_low, ComplexDigits.bits_round, ComplexDigits.bits_round, bits_low]
  refine funext (chip_low ha hb _ ?_ _)
  rintro (i|i) (j|j)
  · exact (hg i j).1
  · change 2^(b-a) * -(g i j).im ∈ _
    rw [mul_neg]
    exact neg_mem (hg i j).2
  · exact (hg i j).2
  · exact (hg i j).1

open LimitState
variable [StateSpace.Facts] {B : ScaledFamily ι} {a b n : ι → ℕ}

section
variable [Fintype β] [Finite α]

private theorem le_lowBits_pull (ha : a ≤ n)
    {g : Matrix β α (UltraGerm B.U ℂ)} (hq : B.QuasiAdditive (q n g))
    {x : Register B n β} {y : Register B a α} :
    y ≤ lowBits a (pull g x) ↔
      Map (fun i z => ComplexDigits.low (ha i) (q n g i z)) x y ∧ y ≤ anchor B _ 1 := by
  rw [le_lowBits ha, pull, map_from_forward hq, ← le_lowBits ha, lowBits_anchor ha]

theorem lowBits_pull_of_binary (ha : a ≤ b) (hb : b ≤ n)
    {g : ι → Matrix β α ℂ}
    (hg : ∀ᶠ i in B.U, ∀ j k, Binary (b i - a i) (g i j k))
    (hq : B.QuasiAdditive (q n (matrixGerm B.U g))) (hq' : B.QuasiAdditive (q b (matrixGerm B.U g)))
    (x : Register B n β) :
    lowBits a (pull (matrixGerm B.U g) x) =
      lowBits a (pull (matrixGerm B.U g) (lowBits b x)) := by
  refine eq_of_forall_le_iff (fun y => ?_)
  rw [le_lowBits_pull (ha.trans hb) hq, le_lowBits_pull ha hq', map_lowBits hb]
  refine and_congr_left' (map_near (.of_eventually ?_))
  filter_upwards [q_flicker B.U n g, q_flicker B.U b g, hg] with i h h' hg
  intro z
  rw [h, h']
  exact low_round_of_binary (ha i) (hb i) _ (fun j k => hg k j) z

end

end OAI.NumberTheory.Transcendence.Schanuel.Signs

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Growth.DigitGrading
section

/-!
# Low and high digit gradings on discs
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open scoped Alphabet
open Growth Register

variable {ι : Type*} [StateSpace.Facts] {B : ScaledFamily ι}
variable {n m : ι → ℕ} {α : Type} [Finite α]

variable {K : Type*} [TopologicalSpace K] {x : (ι → K) → LimitState B (fun i => ComplexDigits (n i) α)}
variable {y : (ι → ClosedUnitDisc) → LimitState B (fun i => ComplexDigits (n i) α)}

theorem Growth.HasContinuousRep.lowBits (hx : HasContinuousRep x) (h : m ≤ n) :
    HasContinuousRep (fun z => Register.lowBits m (x z)) := by
  simp_rw [lowBits_grade h]
  exact hx.gradeQuotient (tile_bitsChart _)

theorem Growth.SuperDisc.lowBits (hy : SuperDisc y) (h : m ≤ n) :
    SuperDisc (fun z => Register.lowBits m (y z)) := by
  simp_rw [lowBits_grade h]
  exact hy.gradeQuotient (tile_bitsChart _)

theorem Growth.Disc.lowBits (hy : Disc y) (h : m ≤ n)
    {a : RealGerm B.U} (hl : ∀ z, (Register.lowBits m (y z)).length = a) :
    Disc (fun z => Register.lowBits m (y z)) :=
  (hy.superDisc.lowBits h).disc hl

theorem Register.discContraction_lowBits (h : m ≤ n) :
    DiscContraction (fun a : LimitState B (fun i => ComplexDigits (n i) α) => lowBits m a) := by
  simp_rw [lowBits_grade h]
  exact (tile_bitsChart _).discContraction_gradeQuotient

theorem Growth.HasContinuousRep.highBits (hx : HasContinuousRep x) (h : m ≤ n) :
    HasContinuousRep (fun z => Register.highBits m (x z)) := by
  simp_rw [highBits_grade h]
  exact hx.gradeKernel (tile_bitsChart _)

theorem Growth.SubDisc.highBits (hy : SubDisc y) (h : m ≤ n) :
    SubDisc (fun z => Register.highBits m (y z)) := by
  simp_rw [highBits_grade h]
  exact hy.gradeKernel (tile_bitsChart _)

theorem Growth.Disc.highBits (hy : Disc y) (h : m ≤ n)
    {a : RealGerm B.U} (hl : ∀ z, (Register.highBits m (y z)).length = a) :
    Disc (fun z => Register.highBits m (y z)) :=
  (hy.subDisc.highBits h).disc hl

theorem Register.discContraction_highBits (h : m ≤ n) :
    DiscContraction (fun a : LimitState B (fun i => ComplexDigits (n i) α) => highBits m a) := by
  simp_rw [highBits_grade h]
  exact (tile_bitsChart _).discContraction_gradeKernel

end OAI.NumberTheory.Transcendence.Schanuel
end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Crossing
section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Growth LimitState MovingFlags Metric Real Filter
open scoped Alphabet

variable {ι : Type}

private theorem count (M : DigitScale ι) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ i in M.U, M.k i ^ 2 ≤ (2:ℝ) ^ (cut M (c+6) i - cut M c i) := by
  filter_upwards [cut_eventually M c, cut_eventually M (c+6),
    M.K.log.grows.eventually (eventually_ge_atTop 1)] with i e e' hr
  have hc' := Nat.ceil_lt_add_one (mul_nonneg hc (M.r_pos i).le)
  have hb := Nat.le_ceil ((c+6)*M.r i)
  rw [← log_le_log_iff (by have := M.k_pos i; positivity) (by positivity),
    log_pow, log_pow, Nat.cast_sub (cut_mono M (by linarith : c ≤ c+6) i),
    e', e, Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub, Nat.cast_ofNat]
  change 2 * M.r i ≤ _
  change 1 ≤ M.r i at hr
  have hlog : (1:ℝ)/2 ≤ log 2 := by
    linarith [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  nlinarith

open Fence

private theorem knot_binary {d : ℕ} (hd : d ≠ 0) (j : ℕ) :
    Binary d (knot (2^d) j) := by
  obtain _|d := d
  · exact (hd rfl).elim
  rw [Binary, re_knot, im_knot, Nat.cast_pow, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by positivity), pow_succ, mul_assoc, mul_one_div, div_self (by norm_num),
    mul_one]
  exact ⟨pow_mem (ofNat_mem ..) _, natCast_mem ..⟩

private theorem fence_flip (z : ℂ) (n j : ℕ) :
    ‖star (1 - z) - knot n j‖ = ‖z - knot n j‖ := by
  rw [show star (1 - z) - knot n j = - star (z - knot n j) by
    apply Complex.ext <;> simp <;> ring, norm_neg, norm_star]

variable {M : DigitScale ι}

private theorem tiny_of_close {z w : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ᶠ i in M.U, M.k i ^ 2 ≤ (n i : ℝ))
    (h : ∀ i, ‖z i - w i‖ ≤ exp (-(n i : ℝ))) :
    M.K.Tiny (seqGerm M.U z - seqGerm M.U w) := by
  apply (M.K.tiny_seqGerm (fun i => z i - w i)).mpr
  intro c _
  filter_upwards [hn, M.K.grows.eventually (eventually_ge_atTop c)] with i hi hi'
  exact (h i).trans (exp_le_exp.mpr (by
    change _ ≤ - c * M.k i
    change c ≤ M.k i at hi'
    nlinarith [M.k_pos i]))

variable [StateSpace.Facts] {X : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

/--
Fence principle. `F` accepts a holomorphic slope; `G` an
antiholomorphic slope. Both ignore tiny changes in slope.
To bound D between the values at 0 and 1, suffice:
* overall bound by some finite value;
* target bound when slopes coincide and are dyadic of limited denominator.

Outputs the ε-weakened inequality since an arbitrary RealGerm target bound
needn't be trimmed.
-/
theorem crossing {c : ℝ} (hc : 0 ≤ c)
    (F G : UltraGerm M.U ℂ → LimitState M.toScaledFamily X)
    (hF : ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
      (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
      Disc (fun z => F (seqGerm M.U fun i => f i (z i))))
    (hG : ∀ f : ι → ℂ → ℂ, (∀ i, DiffContOnCl ℂ (f i) (ball 0 1)) →
      (∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) →
      Disc (fun z => G (seqGerm M.U fun i => star (f i (z i)))))
    (tF : ∀ z w, M.K.log.Sub z → M.K.log.Sub w → M.K.Tiny (z-w) → F z = F w)
    (tG : ∀ z w, M.K.log.Sub z → M.K.log.Sub w → M.K.Tiny (z-w) → G z = G w)
    {Y : RealGerm M.U}
    (global : ∃ C : ℝ, ∀ z w, M.K.log.Sub z → M.K.log.Sub w →
      D (F z) (G w) ≤ algebraMap ℝ _ C)
    (match_bound : ∀ z : ι → ℂ, M.K.log.Sub (seqGerm M.U z) →
      (∀ᶠ i in M.U, Binary (cut M (c+6) i - cut M c i) (z i)) →
      D (F (seqGerm M.U z)) (G (seqGerm M.U z)) ≤ Y) :
    ∀ ε > (0 : ℝ), D (F 0) (G 1) ≤ Y + algebraMap ℝ _ ε := by
  obtain ⟨C, hC⟩ := global
  apply estimate_end ⟨C, le_rfl⟩
  intro L hL
  let R := 2 + exp L
  let f (_ : ι) (z : ℂ) := (R:ℂ) * z
  let g (i : ι) (z : ℂ) := 1 - f i z
  have hf i z (h : ‖z‖ ≤ 1) : ‖f i z‖ ≤ ‖(R:ℂ)‖ := by
    simp only [f, norm_mul]
    exact mul_le_of_le_one_right (by positivity) h
  have hg i z (h : ‖z‖ ≤ 1) : ‖g i z‖ ≤ ‖(1:ℂ)‖ + ‖(R:ℂ)‖ :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hf i z h))
  have df := hF f (fun _ => (differentiable_const _ |>.mul differentiable_id).diffContOnCl) ⟨_,hf⟩
  have dg := hG g (fun _ => diffContOnCl_const.sub
    ((differentiable_const _ |>.mul differentiable_id).diffContOnCl))
    ⟨_,hg⟩
  have sf := small_slope M (f := f) ⟨_,hf⟩
  have sg := small_star_slope M (f := g) ⟨_,hg⟩
  let n i := 2 ^ (cut M (c+6) i - cut M c i)
  have hn : ∀ᶠ i in M.U, M.k i ^ 2 ≤ (n i : ℝ) := by simpa [n] using count M hc
  refine estimate_subharmonicProfile (n := n) (fun i => pow_pos (by decide) _) hL (show 2 + exp L ≤ R from le_rfl)
    (df.subharmonicProfile_D dg) ?_ (fun z => ⟨D_nonneg .., hC _ _ (sf z) (sg z)⟩) ?_
  · simp only [f,g, mul_zero, sub_zero, star_one]
    rfl
  intro z j hj hj'
  let w i := knot (n i) (j i)
  have sw : M.K.log.Sub (seqGerm M.U w) :=
    M.K.log.sub_of_bounded 2 (.of_forall fun i => norm_knot (hj i))
  rw [tF _ _ (sf z) sw (tiny_of_close hn hj'),
      tG _ _ (sg z) sw (tiny_of_close hn (fun i => (fence_flip _ _ _).trans_le (hj' i)))]
  apply match_bound w sw
  filter_upwards [count M hc] with i hi
  refine knot_binary ?_ _
  intro e
  rw [e, pow_zero] at hi
  have : 2 ≤ M.k i := M.two_le i
  nlinarith

end OAI.NumberTheory.Transcendence.Schanuel.Signs

end

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Opening
section

/-!
# Graph opening

Taking a join with a graph opens the window along the scalar slope.
This determines defects and activity exactly.
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register MovingFlags Growth LimitState Filter
open scoped Alphabet

variable {ι : Type}
variable [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι}

variable {n : ι → ℕ}
variable {x y a b : Register M.toScaledFamily n Unit} {z w : UltraGerm M.U ℂ}

omit [StateSpace.Facts] [DigitScale.Facts] in
theorem small_sl (hz : M.K.log.Sub z) : M.Small (z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) := by
  rintro ⟨⟩ ⟨⟩
  simpa using hz

theorem band_graph (hx : Band 0 1 x) (hy : Band 0 1 y) (z : (UltraGerm M.U ℂ)) : Band 0 1 (graph x y z) :=
  band_push _ (band_pair.mpr ⟨hx,hy⟩)

theorem graph_mono (hx : x ≤ a) (hy : y ≤ b) (z : (UltraGerm M.U ℂ)) : graph x y z ≤ graph a b z :=
  push_mono _ (pair_mono hx hy)

theorem graph_conj (x y : Register M.toScaledFamily n Unit) (z : (UltraGerm M.U ℂ)) :
    conj (graph x y z) = graph (conj x) (conj y) (germConj M.U z) := by
  rw [graph, graph, conj_push, map_rise, conj_pair]

theorem arrow_rise :
    Arrow (rise z) (pair x y) (pair a b) ↔ x ≤ a ∧ Arrow (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) y a ∧ y ≤ b := by
  rw [arrow_from_pair, arrow_to_pair_aux (M.quasi_q ..), arrow_to_pair_aux (M.quasi_q ..),
    rise_fromBlocks]
  change (Arrow 1 x a ∧ Arrow 0 x b) ∧ Arrow (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) y a ∧ Arrow 1 y b ↔ _
  simp

theorem graph_le (hx : x ≤ a) (hy : y ≤ b) (ha : Band 0 1 a) (hb : Band 0 1 b)
    (hz : Arrow (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) y a) :
    graph x y z ≤ pair a b :=
  (arrow_rise.mpr ⟨hx,hz,hy⟩).push_le (band_pair.mpr ⟨ha,hb⟩).lower

private theorem lower (hx : Band 0 1 x) (hy : Band 0 1 y)
    (k : Register M.toScaledFamily n (Unit ⊕ Unit)) (hp : pair x y ≤ k) (hg : graph a y z ≤ k)
    (hz : M.K.log.Sub z) :
    pair (x ⊔ a ⊔ push (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) y) y ≤ k := by
  have hk := (band_pair.mpr ⟨hx,hy⟩).lower.trans hp
  obtain ⟨hx', hy'⟩ := arrow_from_pair.mp (arrow_one.mpr hp)
  obtain ⟨ha', hf'⟩ := arrow_from_pair.mp ((push_le hk).mp hg)
  let l := (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (UltraGerm M.U ℂ)).submatrix id Sum.inl
  have hl : M.Small l := by
    rintro (_|_) ⟨⟩
    · exact M.K.log.sub_one
    · exact M.K.log.good_zero
  have same : (rise z).submatrix id Sum.inl = l := by
    ext (_|_) _ <;> rfl
  have same' : l * (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) = (rise z).submatrix id Sum.inr -
      (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) (UltraGerm M.U ℂ)).submatrix id Sum.inr := by
    ext (i|i) j <;> cases i <;> cases j <;> simp [l, Matrix.mul_apply, rise, Matrix.one_apply]
  rw [same] at ha'
  rw [← arrow_one, arrow_from_pair]
  refine ⟨?_,hy'⟩
  have hw : Arrow l (push (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) y) k :=
    (arrow_from_push (small_sl hz) hl hk).mpr (by rw [same']; exact hf'.sub hy')
  simpa only [sup_idem] using (hx'.sup ha').sup hw

/-- The opening formula: joining an edge product with a graph. -/
theorem opening (hx : Band 0 1 x) (ha : Band 0 1 a) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) :
    pair x y ⊔ graph a y z = pair (x ⊔ a ⊔ push (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) y) y :=
  le_antisymm
    (sup_le (pair_mono (le_sup_left.trans le_sup_left) le_rfl)
      (graph_le (le_sup_right.trans le_sup_left) le_rfl
        ((hx.sup ha).sup (band_push _ hy)) hy
        ((arrow_push _ y).weaken le_rfl le_sup_right)))
    (lower hx hy _ le_sup_left le_sup_right hz)

/-- Activity as a D-test within the edge packet. -/
theorem D_graph_pair (hx : Band 0 1 x) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) :
    D (graph x y z) (pair x y) = active x y z := by
  rw [D_via_sup, sup_comm, opening hx hx hy hz, sup_idem,
    length_pair, length_pair, active, D_via_sup, sup_comm]
  ring

theorem active_swap (hx : Band 0 1 x) (hy : Band 0 1 y)
    (mx : Maxwell M x) (my : Maxwell M y) (hz : M.K.log.Sub z) :
    active (x ⊓ y) y z = active x (x ⊔ y) z := by
  have ax := (mx z hz).push_le hx.lower
  have ay := (my z hz).push_le hy.lower
  rw [active, active, D_inf_right_of_le ay]
  have e : push (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) (x ⊔ y) = push (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) x ⊔ push (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) y :=
    back_sup (M.quasi_q ..) _ _ _
  rw [e, sup_comm, D_sup_left_of_le ax]

theorem active_conj :
    active (conj x) (conj y) (germConj M.U z) = active x y z := by
  rw [active, active]
  conv => rhs; rw [← D_conj, conj_push]
  have e : (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))).map (germConj M.U) = ((((germConj M.U z) • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) := by
    ext i j
    cases i; cases j
    simp
  rw [e]

theorem graph_zero (hx : Band 0 1 x) (hy : Band 0 1 y) : graph x y 0 = pair x y := by
  rw [graph, rise_zero]
  exact push_one (band_pair.mpr ⟨hx,hy⟩).lower

omit [DigitScale.Facts] in
theorem diamond_of_crossing {x y a : FullRegister M Unit}
    (hx : x ≤ a) (hy : y ≤ a) (rx : Resolved x a)
    {c : ℝ}
    (cross : ∀ ε > (0:ℝ), D a y ≤
      D (lowBits (cut M c) x) (lowBits (cut M c) y) + algebraMap ℝ _ ε) :
    x ⊔ y = a ∧ Resolved (x ⊓ y) a := by
  let X := lowBits (cut M c) x
  let Y := lowBits (cut M c) y
  have hc : D a y ≤ D X Y := by
    rw [← a.represents.D_eq y.represents, ← X.represents.D_eq Y.represents]
    apply trim_gap
    intro ε he
    exact (a.represents.D_eq y.represents).trans_le ((cross ε he).trans
      (add_le_add (X.represents.D_eq Y.represents).ge le_rfl))
  have hl : D X Y ≤ D x y := D_lowBits (cut_le M _) x y
  constructor
  · apply eq_of_length_le (sup_le hx hy)
    have h := hc.trans hl
    rw [D_of_le hy, D_via_sup] at h
    exact (sub_le_sub_iff_right _).mp h
  · refine Resolved.trans ?_ rx inf_le_left hx
    refine ⟨c, ?_⟩
    rw [lowBits_inf (cut_le M _), inf_comm, inf_comm x y,
      D_inf_right_of_le le_rfl, D_inf_right_of_le le_rfl]
    exact le_antisymm hl ((D_mono_left hx y).trans hc)

end OAI.NumberTheory.Transcendence.Schanuel.Signs

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Register.UnitScalars
section

/-!
# Checking Maxwell on unit-ball scalars
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter LimitState MovingFlags
open scoped Alphabet

namespace Register

variable {ι α : Type} {M : DigitScale ι} {n : ι → ℕ} [Finite α] [DecidableEq α]
  [StateSpace.Facts] [DigitScale.Facts]
  {x : Register M.toScaledFamily n α}

private lemma arrow_inverse_self (hx : anchor _ _ 0 ≤ x)
    {z w : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) (hw : M.K.log.Sub w)
    (hm : z * w = 1) (h : Arrow (w • (1 : Matrix α α (UltraGerm M.U ℂ))) x x) :
    Arrow (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x x := by
  let := Fintype.ofFinite α
  let g := z • (1 : Matrix α α (UltraGerm M.U ℂ))
  have he : push g (anchor _ _ 0 : Register M.toScaledFamily n α) = anchor _ _ 0 :=
    le_antisymm ((push_le le_rfl).mpr (map_anchor (M.quasi_q ..) _)) (push_lower ..)
  rw [← push_le hx]
  suffices x = push g x from this.ge
  apply eq_of_length_le
  · have t := push_mono (z • (1 : Matrix α α (UltraGerm M.U ℂ))) (h.push_le hx)
    rwa [← push_mul hz.smul_one hw.smul_one, smul_mul_assoc, one_mul, smul_smul, hm, one_smul,
      push_one hx] at t
  · have t := D_push g x (anchor _ _ 0)
    rwa [he, D_of_le (push_lower ..), D_of_le hx, sub_le_sub_iff_right] at t

lemma maxwell_of_unit_ball (hx : anchor _ _ 0 ≤ x)
    (h : ∀ t : ι → ℂ, (∀ᶠ i in M.U, ‖t i‖ ≤ 1) →
      Arrow (seqGerm M.U t • (1 : Matrix α α (UltraGerm M.U ℂ))) x x) :
    Maxwell M x := by
  apply maxwell_iff.mpr
  intro z
  induction z using Germ.inductionOn with
  | _ t =>
    intro hz
    by_cases ht : ∀ᶠ i in M.U, ‖t i‖ ≤ 1
    · exact h t ht
    have ht' := Ultrafilter.eventually_not.mpr ht
    have hu : ∀ᶠ i in M.U, ‖(t i)⁻¹‖ ≤ 1 := by
      filter_upwards [ht'] with i hi
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hi)
    apply arrow_inverse_self hx hz (M.K.log.sub_of_bounded 1 hu) _ (h _ hu)
    apply Germ.coe_eq (f := fun i => t i * (t i)⁻¹) (g := fun _ => 1) |>.mpr
    filter_upwards [ht'] with i hi
    exact mul_inv_cancel₀ (norm_pos_iff.mp (one_pos.trans (not_le.mp hi)))

end Register

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Signs.Diamond
section

/-!
# Signed diamonds

A corner of opposite-signed intervals closes up (top = join), and
resolution is propagated across the corner. This combines the G7
barrier with exact arithmetic of dyadic widening.

Also sign propagation through taking meets.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Signs

open Register MovingFlags Growth LimitState Filter
open scoped Alphabet

variable {ι : Type}
variable [StateSpace.Facts] [DigitScale.Facts] {M : DigitScale ι}

variable {z w : UltraGerm M.U ℂ}

section

variable {n : ι → ℕ} {x y a b : Register M.toScaledFamily n Unit}

theorem length_graph (hx : Band 0 1 x) (hy : Band 0 1 y) (hz : M.K.log.Sub z) :
    length (graph x y z) = length x + length y :=
  (length_push (gl_rise hz) (band_pair.mpr ⟨hx,hy⟩).lower).trans (length_pair ..)

theorem graph_pull (hx : Band 0 1 x) (hy : Band 0 1 y) (hz : M.K.log.Sub z) :
    graph x y z = pull (rise (-z)) (pair x y) :=
  push_eq_pull (gl_rise hz) (band_pair.mpr ⟨hx,hy⟩)

theorem graph_self (hx : Band 0 1 x) (mx : Maxwell M x) (hz : M.K.log.Sub z) :
    graph x x z = pair x x :=
  eq_of_length_le (graph_le le_rfl le_rfl hx hx (mx z hz))
    (by rw [length_graph hx hx hz, length_pair])

theorem graph_between (hx : Band 0 1 x) (hy : Band 0 1 y)
    (mx : Maxwell M x) (my : Maxwell M y)
    (hxy : x ≤ y) (hz : M.K.log.Sub z) :
    graph x y z ∈ Set.Icc (pair x x) (pair y y) := by
  rw [← graph_self hx mx hz, ← graph_self hy my hz]
  exact ⟨graph_mono le_rfl hxy _, graph_mono hxy le_rfl _⟩

/-- Fixed point graph for slopes not witnessed. -/
theorem graph_constant (hx : Band 0 1 x) (hy : Band 0 1 y)
    (hz : M.K.log.Sub z) (h : Arrow (((z • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) y x) : graph x y z = pair x y :=
  eq_of_length_le (graph_le le_rfl le_rfl hx hy h) (by rw [length_graph hx hy hz, length_pair])

theorem graph_inf (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (hb : Band 0 1 b) (hz : M.K.log.Sub z) :
    graph (x ⊓ a) (y ⊓ b) z = graph x y z ⊓ graph a b z := by
  rw [graph_pull (hx.inf ha) (hy.inf hb) hz,
    graph_pull hx hy hz, graph_pull ha hb hz, pair_inf]
  exact forward_inf (M.quasi_q ..) _ _ _

theorem clouded_graph (hx : Band 0 1 x) (hy : Band 0 1 y)
    (f : ι → ℂ → ℂ) (hf : ∀ i, ContinuousOn (f i) (Metric.closedBall 0 1)) :
    HasContinuousRep (fun z : ι → ClosedUnitDisc => graph x y (seqGerm M.U fun i => f i (z i))) := by
  simp_rw [graph, ← flicker_rise]
  exact (HasContinuousRep.const (band_pair.mpr ⟨hx,hy⟩)).push_vary
    (g := fun i (z : ClosedUnitDisc) => rise (f i z)) (.of_forall fun i => continuous_rise.comp (hf i).domRestrict)

theorem Pos.self (hx : Band 0 1 x) (mx : Maxwell M x) : Pos x x := by
  intro f _ hf
  simp_rw [fun z => graph_self hx mx (small_slope M hf z)]
  exact .const (band_pair.mpr ⟨hx,hx⟩)

theorem Pos.inf (px : Pos x y) (pa : Pos a b) (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (hb : Band 0 1 b) :
    Pos (x ⊓ a) (y ⊓ b) := by
  intro f hd hf
  refine SuperDisc.disc ?_ (fun z =>
    length_graph (hx.inf ha) (hy.inf hb) (small_slope M hf z))
  simp_rw [fun z => graph_inf hx hy ha hb (small_slope M hf z)]
  exact (px f hd hf).superDisc.inf (pa f hd hf).superDisc

theorem Pos.swap (px : Pos x a) (hx : Band 0 1 x) (ha : Band 0 1 a)
    (hy : Band 0 1 y) (my : Maxwell M y) (le : y ≤ a) : Pos (x ⊓ y) y := by
  simpa only [inf_eq_right.mpr le] using px.inf (.self hy my) hx ha hy hy

theorem Pos.conj (h : Pos x y) : Minus (Register.conj x) (Register.conj y) := by
  intro f hd hf
  change Disc (fun z => graph _ _ (germConj M.U (seqGerm M.U fun i => f i (z i))))
  simp_rw [← graph_conj]
  exact (h f hd hf).relabel (.addEquiv _)

theorem Minus.conj (h : Minus x y) : Pos (Register.conj x) (Register.conj y) := by
  intro f hd hf
  suffices d : Disc (fun z => Register.conj (graph x y (germConj M.U (seqGerm M.U fun i => f i (z i))))) by
    simpa [graph_conj] using d
  exact (h f hd hf).relabel (.addEquiv _)

/-! ## The two crossings -/

private theorem center (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (lx : x ≤ a) (ly : y ≤ a) :
    D (pair x a) (graph y a 1) = D a y := by
  have push1 : push ((((1 : (UltraGerm M.U ℂ)) • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) a = a := by rw [one_smul, push_one ha.lower]
  rw [D_via_sup, opening hx hy ha M.K.log.sub_one, push1,
    sup_eq_right.mpr (sup_le lx ly), length_pair,
    length_graph hy ha M.K.log.sub_one, D_of_le ly]
  ring

variable {m p : ι → ℕ}

private theorem widen (hx : Band 0 1 x) (hy : Band 0 1 y)
    (e : p ≤ m) (h : m ≤ n)
    (f : ι → ℂ) (hf : M.K.log.Sub (seqGerm M.U f))
    (hb : ∀ᶠ i in M.U, Binary (m i - p i) (f i)) :
    lowBits p (graph x y (seqGerm M.U f)) =
      lowBits p (graph (lowBits m x) (lowBits m y) (seqGerm M.U f)) := by
  have hz : matrixGerm M.U (fun i => rise (-f i)) = rise (-seqGerm M.U f) :=
    flicker_rise M.U _
  rw [graph_pull hx hy hf, graph_pull (hx.lowBits h) (hy.lowBits h) hf, ← hz, ← lowBits_pair h]
  exact lowBits_pull_of_binary e h (hb.mono fun _ hi => hi.neg.rise_entries)
    (M.quasi_q ..) (M.quasi_q ..) _

private theorem matched (hx : Band 0 1 x) (hy : Band 0 1 y) (ha : Band 0 1 a)
    (e : p ≤ m) (h : m ≤ n)
    (f : ι → ℂ) (hf : M.K.log.Sub (seqGerm M.U f))
    (hb : ∀ᶠ i in M.U, Binary (m i - p i) (f i)) :
    D (lowBits p (graph x a (seqGerm M.U f))) (lowBits p (graph y a (seqGerm M.U f))) ≤
      D (lowBits m x) (lowBits m y) := by
  rw [widen hx ha e h f hf hb, widen hy ha e h f hf hb]
  exact (D_lowBits e ..).trans ((D_push ..).trans (by rw [D_pair, D_self, add_zero]))

private theorem center_low (hx : Band 0 1 x) (hy : Band 0 1 y)
    (ha : Band 0 1 a) (lx : x ≤ a) (ly : y ≤ a) (e : p ≤ n) :
    D (lowBits p (graph x a 0)) (lowBits p (graph y a 1)) =
      D (lowBits p a) (lowBits p y) := by
  have hy' : lowBits p (graph y a 1) = graph (lowBits p y) (lowBits p a) 1 :=
    (widen hy ha le_rfl e (fun _ => 1) M.K.log.sub_one
      (.of_forall fun _ => Binary.one _)).trans (lowBits_self _)
  rw [graph_zero hx ha, lowBits_pair e, hy']
  exact center (hx.lowBits e) (hy.lowBits e) (ha.lowBits e)
    (lowBits_mono e lx) (lowBits_mono e ly)

private theorem discContraction (hx : Band 0 1 x) (ha : Band 0 1 a)
    (mx : Maxwell M x) (ma : Maxwell M a) (lx : x ≤ a)
    (e : p ≤ n) (h : D (lowBits p a) (lowBits p x) = D a x)
    {f : (ι → ClosedUnitDisc) → (UltraGerm M.U ℂ)} (hf : Disc (fun w => graph x a (f w)))
    (hf' : ∀ w, M.K.log.Sub (f w)) :
    Disc (fun w => lowBits p (graph x a (f w))) := by
  rw [D_of_le lx, D_of_le (lowBits_mono e lx)] at h
  refine (discContraction_lowBits e).disc ?_ hf (fun w => graph_between hx ha mx ma lx (hf' w))
  rw [lowBits_pair e, lowBits_pair e, length_pair, length_pair, length_pair, length_pair]
  linear_combination 2 * h

end

variable {x y a : FullRegister M Unit}

theorem graph_tiny (hx : FullRegister.Tight x) (hy : FullRegister.Tight y)
    (hz : M.K.log.Sub z) (hw : M.K.log.Sub w) (ht : M.K.Tiny (z-w)) :
    graph x y z = graph x y w := by
  have g := graph_constant hx.band hy.band (hz.sub hw) (FullRegister.arrow_tiny hy hx (by rintro ⟨⟩ ⟨⟩; simpa using ht))
  have eq : rise z = rise w * rise (z-w) := by rw [rise_mul, add_sub_cancel]
  rw [graph, eq, push_mul (small_rise hw) (small_rise (hz.sub hw)), ← graph, g, graph]

omit [DigitScale.Facts] in
theorem Resolved.conj {α : Type} [Finite α] {x y : FullRegister M α} (h : Resolved x y) :
    Resolved (Register.conj x) (Register.conj y) :=
  h.imp fun c hc => by rwa [lowBits_conj (cut_le M _), lowBits_conj (cut_le M _), D_conj, D_conj]

/-- Corner closure for tight intervals of opposite signs. -/
theorem corner
    (tx : FullRegister.Tight x) (ty : FullRegister.Tight y) (ta : FullRegister.Tight a)
    (mx : Maxwell M x) (my : Maxwell M y) (ma : Maxwell M a)
    (lx : x ≤ a) (ly : y ≤ a)
    (px : Pos x a) (ny : Minus y a)
    (rx : Resolved x a) (ry : Resolved y a)
    (fin : ∃ C : ℝ, D a y ≤ algebraMap ℝ _ C) :
    x ⊔ y = a ∧ Resolved (x ⊓ y) a := by
  have hx := tx.band
  have hy := ty.band
  have ha := ta.band
  obtain ⟨c, hc, ex, ey⟩ := ((eventually_ge_atTop 0).and (rx.eventually.and ry.eventually)).exists
  apply diamond_of_crossing lx ly rx (c := c+6)
  have e := cut_le M c
  rw [← ey, ← center_low hx hy ha lx ly e]
  refine crossing hc (fun z => lowBits _ (graph x a z)) (fun z => lowBits _ (graph y a z))
    (fun f hd hf => discContraction hx ha mx ma lx e ex (px f hd hf) (small_slope M hf))
    (fun f hd hf => discContraction hy ha my ma ly e ey (ny f hd hf) (small_star_slope M hf))
    (fun _ _ hz hw ht => congrArg _ (graph_tiny tx ta hz hw ht))
    (fun _ _ hz hw ht => congrArg _ (graph_tiny ty ta hz hw ht)) ?_
    (matched hx hy ha (cut_mono M (by linarith)) (cut_le M _))
  refine fin.imp fun _ h z w hz hw => (D_lowBits e ..).trans ?_
  have e₁ := (graph_between hx ha mx ma lx hz).2
  have e₂ := (graph_between hy ha my ma ly hw).2
  refine (D_mono_left e₁ _).trans (le_trans ?_ h)
  rw [D_of_le e₂, length_pair, length_graph hy ha hw, D_of_le ly, add_sub_add_right_eq_sub]

end OAI.NumberTheory.Transcendence.Schanuel.Signs

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.IntegerBand
section

/-!
# Appending the integer band
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

omit [DigitPhase.DecodingBounds] in
theorem split_day : relabel (bitsChart Unit rfl) (W.day s L) =
    pack (W.bandTest s L) (anchor _ (fun i => ComplexDigits (M.N i) Unit) 1) :=
  relabel_symm_cancel ((qIso_bitsChart M Unit (Eq.refl (L + M.N)))).symm _

omit [DigitPhase.DecodingBounds] in
theorem day_le {y : Register M.toScaledFamily (L + M.N) Unit}
    (hy : y.Band 0 1) (hy' : (step M.toScaledFamily (L + M.N) Unit L) ≤ y) :
    W.day s L ≤ y ↔ W.bandTest s L ≤ lowBits L y := by
  rw [← relabel_le_relabel (qIso_bitsChart M Unit (Eq.refl (L + M.N))), split_day, split_above rfl hy hy', pack_le_iff,
    and_iff_left le_rfl]

variable (hL : Broad M L)
include hL

theorem day_band : (W.day s L).Band 0 1 :=
  ((W.bandTest_band s hL).pack (band_anchor _ _ zero_le_one le_rfl)).relabel ((qIso_bitsChart M Unit (Eq.refl (L + M.N)))).symm

theorem day_above : (step M.toScaledFamily (L + M.N) Unit L) ≤ W.day s L := by
  rw [← relabel_le_relabel (qIso_bitsChart M Unit (Eq.refl (L + M.N))), split_day, split_step]
  exact pack_mono (W.bandTest_band s hL).lower le_rfl

theorem day_low : lowBits L (W.day s L) = W.bandTest s L := by
  have h := split_above (show L + M.N = _ from rfl) (W.day_band s hL) (W.day_above s hL)
  rw [split_day, pack_inj] at h
  exact h.1.symm

theorem day_length : (W.day s L).length = ((step M.toScaledFamily (L + M.N) Unit L)).length + 1 := by
  rw [← sub_eq_iff_eq_add', ← length_above_step le_self_add (W.day_band s hL) (W.day_above s hL),
    W.day_low s hL, W.bandTest_length s hL]

theorem day_conj : conj (W.day s L) = W.day (!s) L := by
  symm
  apply eq_of_length_le
  · have h : (step M.toScaledFamily (L + M.N) Unit L) ≤ conj (W.day s L) := by
      rw [← conj_step]
      exact conj_mono (W.day_above s hL)
    rw [day_le _ _ (band_conj (W.day_band s hL)) h, lowBits_conj le_self_add,
      W.day_low s hL, W.bandTest_conj s hL]
  · rw [length_conj, W.day_length _ hL, W.day_length _ hL]

theorem day_inf : W.day true L ⊓ W.day false L = (step M.toScaledFamily (L + M.N) Unit L) := by
  rw [day, day, ← relabel_inf ((qIso_bitsChart M Unit (Eq.refl (L + M.N)))).symm, ← pack_inf, W.bandTest_inf hL, inf_idem,
    ← split_step _ _ rfl, relabel_symm_cancel (qIso_bitsChart M Unit (Eq.refl (L + M.N)))]

theorem day_sup_length : (W.day true L ⊔ W.day false L).length = ((step M.toScaledFamily (L + M.N) Unit L)).length + 2 := by
  have h := valuation (W.day true L) (W.day false L)
  rw [W.day_inf hL, W.day_length _ hL, W.day_length _ hL] at h
  linarith

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Metric
section

/-!
# Metric realization by spark
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

variable (hL : Broad M L)
include hL

omit [DigitScale.Facts] in
theorem bandTest_sq : (W.bandTest s L).sq (anchor _ _ 0) = 1 := by
  rw [bandTest, ← relabel_anchor (.addEquiv (fun i => (ComplexDigits.unit (L i)).symm)),
    sq_relabel (.addEquiv _), ← (W.wick_represents s hL).sq_eq (StateFamily.represents_anchor ..)]
  exact W.rawTest_sq s hL

theorem day_sq : (W.day s L).sq (step M.toScaledFamily (L + M.N) Unit L) = 1 := by
  rw [← sq_relabel (qIso_bitsChart M Unit (Eq.refl (L + M.N))), split_day, split_step, sq_pack, sq_self, add_zero, W.bandTest_sq s hL]

theorem day_glint : (W.day s L).rep.sq (W.spark s L) = 0 := by
  rw [spark_eq_run, StateFamily.sq_comm]
  have h := ((W.wick_represents s hL).run (fun i => (ComplexDigits.unit (L i)).symm)).pack
    (StateFamily.represents_anchor _ (fun i => ComplexDigits (M.N i) Unit) 1)
  exact h.close_run ((qIso_bitsChart M Unit (Eq.refl (L + M.N)))).symm (W.day s L).represents

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.HighBits
section

/-!
# Recovering high bits and losing none
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

omit [DigitPhase.DecodingBounds] in
private theorem boundary_length :
    ((step M.toScaledFamily (L + M.N) Unit L)).length = (step M.toScaledFamily (M.N + M.N) Unit M.N).length := by
  rw [length_step, length_step]
  simp

variable (h : L ≤ M.N) (hL : Broad M L)
include h hL

private theorem sunrise_le :
    W.day s L ≤ highBits (L + M.N) (W.day s M.N) := by
  have ha : L + M.N ≤ M.N + M.N := add_le_add h le_rfl
  have hb := (W.day_band s (broad_N M)).highBits ha
  have hk := highBits_mono ha (W.day_above s (broad_N M))
  rw [highBits_step ha,
    show M.N - (M.N + M.N - (L + M.N)) = L by ext i; have : L i ≤ M.N i := h i; simp; omega] at hk
  rw [W.day_le s hb hk,
    ← W.map_high_bandTest s (broad_N M) h hL (hb.lowBits le_self_add),
    ← W.day_low s (broad_N M)]
  exact (map_high ha _).lowBits le_self_add le_self_add
    (.of_eventually (.of_forall fun i => ComplexDigits.low_high_cross (h i)))

theorem sunrise : highBits (L + M.N) (W.day s M.N) = W.day s L := by
  symm
  apply eq_of_length_le (W.sunrise_le s h hL)
  rw [W.day_length s hL, boundary_length, ← W.day_length s (broad_N M)]
  have e := eq_sub_add_bits (show L + M.N ≤ M.N + M.N from add_le_add h le_rfl)
  rw [← length_bits e]
  refine le_add_of_nonneg_left ?_
  have t := length_mono ((W.day_band s (broad_N M)).lowBits (le_self_add.trans e.ge)).lower
  rwa [length_anchor, map_zero, zero_mul] at t

theorem low_dark :
    lowBits (M.N - L) (W.day true M.N ⊔ W.day false M.N) = anchor _ _ 0 := by
  have e : M.N + M.N = (M.N - L) + (L + M.N) := by
    rw [← add_assoc, show M.N - L + L = M.N from funext fun i => Nat.sub_add_cancel (h i)]
  symm
  apply eq_of_length_le (((W.day_band true (broad_N M)).sup (W.day_band false (broad_N M))).lowBits
    (le_self_add.trans e.ge)).lower
  rw [length_anchor, map_zero, zero_mul]
  have t := length_bits e (W.day true M.N ⊔ W.day false M.N)
  rw [highBits_sup (le_add_self.trans e.ge), W.sunrise _ h hL, W.sunrise _ h hL,
    W.day_sup_length hL, boundary_length, W.day_sup_length (broad_N M)] at t
  exact le_of_eq ((add_eq_right).mp t)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Scalar
section

/-!
# Scalar arrow decoder
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

open MovingFlags DigitPhase

variable [StateSpace.Facts] [MatrixAction.LocalBound] [DecodingBounds] {t : ι → ℂ}

private theorem lamp_iff (hq : M.QuasiAdditive (q M.N (seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ)))))
    {x : StateFamily M.toScaledFamily (fun i => ComplexDigits (M.N i) Unit)} {a}
    (hc : x.Caps 0 1) (hx : x.Represents a) (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ 1) :
    Arrow (seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (W.bandTest s M.N) a ↔ W.Wave x (fun i y => twist s (t i) * color s (y ())) := by
  rw [← matrixGerm_one, ← matrixGerm_smul] at hq ⊢
  rw [W.arrow_bandTest s hc hx (B := 1) _ hq]
  · simp only [Fintype.sum_unique, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  · exact ht.mono fun i hi => by simpa

theorem steady_bandTest (hq : M.QuasiAdditive (q M.N (seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))))) (ht : ∀ᶠ i in M.U, ‖t i‖ ≤ 1) :
    Arrow (seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (W.bandTest s M.N) (W.bandTest s M.N) := by
  obtain ⟨x,hx,hc⟩ := (W.bandTest_band s (broad_N M)).exists_rep
  rw [W.lamp_iff s hq hc hx ht]
  exact ((W.bandTest_le s (broad_N M) hc hx).mp le_rfl).smul (t := fun i => twist s (t i)) 1
    (by simpa only [norm_twist])

theorem edge_bandTest (hq : M.QuasiAdditive (q M.N (seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ)))))
    {a : Register M.toScaledFamily M.N Unit} (ha : a.Band 0 1) (h : Arrow (seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))) (W.bandTest s M.N) a)
    {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 2) ≤ a.length := by
  obtain ⟨x,hx,hc⟩ := ha.exists_rep
  rw [← hx.length_eq]
  rw [W.lamp_iff s hq hc hx (ht.mono fun _ => And.right)] at h
  exact W.edge_length_bus s (broad_N M) hc hb (by simpa only [norm_twist]) h

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Holomorphic
section

/-!
# A varying arrow from the seed propagates holomorphically
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter DigitPhase
open scoped Alphabet

variable {ι : Type} {M : DigitScale ι}

namespace ScalarTest

variable {X : ι → Type} [∀ i, Alphabet (X i)]

open Metric

variable (W : ScalarTest M) [MatrixAction.LocalBound]

private theorem rim_wave [StateSpace.Facts] [∀ i, AddCommGroup (X i)]
    {a : (ι → ClosedUnitDisc) → LimitState M.toScaledFamily X} (ha : Disc a)
    {f : ∀ i, ℂ → X i → ℂ}
    (hc : ∀ i y, ContinuousOn (fun z => f i z y) (closedBall 0 1))
    (hd : ∀ i y, DifferentiableOn ℂ (fun z => f i z y) (ball 0 1))
    {P : (ι → ClosedUnitDisc) → Prop}
    (h : ∀ z {x : StateFamily M.toScaledFamily X}, x.Caps 0 1 → x.Represents (a z) →
      (P z ↔ W.Wave x (fun i => f i (z i))))
    (hr : ∀ ζ, P (rim ζ)) (z) : P z := by
  obtain ⟨p,hp,hcap,hs⟩ := ha
  let x (z : ι → ClosedUnitDisc) : StateFamily M.toScaledFamily X := fun i => p i (z i)
  have hh (z) : P z ↔ W.Wave (x z) (fun i => f i (z i)) :=
    h z (.of_forall fun i => hcap i _ (z i).property) (hs z)
  choose ζ hζ using fun i => (W.actionFamily i).pay_rim (hp i) (fun t _ =>
    MatrixAction.LocalBound.soft _ (by norm_num) (by norm_num) (StateSpace.Lower.switchable
      (hcap i _ (sphere_subset_closedBall t.property)).lower))
    (hc i) (hd i) (z i).property
  exact (hh z).mpr (wave (((hh _).mp (hr ζ)).negligible.add (negligible_const M 1)) (.of_forall hζ))

variable [StateSpace.Facts] [DecodingBounds] {α : Type} [Fintype α]
open Register MovingFlags

/-- Arrow propagation for a bounded holomorphic column.
Explicit quasi proviso here to separate expenses from the digit arithmetic. -/
theorem bandTest_iridescent
    {g : ι → ℂ → Matrix α Unit ℂ}
    (hd : ∀ i j, DiffContOnCl ℂ (fun z => g i z j ()) (ball 0 1))
    {B : ℝ} (hb : ∀ z : ι → ClosedUnitDisc, ∀ᶠ i in M.U, ∀ j, ‖g i (z i) j ()‖ ≤ B)
    {a : (ι → ClosedUnitDisc) → Register M.toScaledFamily M.N α} (ha : Disc a) :
    let G (z : ι → ClosedUnitDisc) := matrixGerm M.U (fun i => g i (z i))
    let P z := Arrow (G z) (W.bandTest true M.N) (a z)
    (∀ z, M.QuasiAdditive (q M.N (G z))) → (∀ ζ, P (rim ζ)) → ∀ z, P z := by
  intro G P hq
  refine W.rim_wave ha (f := fun i z y => ∑ j, g i z j () * color true (y j)) ?_ ?_ ?_
  · intro i y
    exact continuousOn_finsetSum _ fun j _ => ((hd i j).continuousOn_ball).mul_const _
  · intro i y
    exact DifferentiableOn.fun_sum fun j _ => ((hd i j).differentiableOn).mul_const _
  · intro z _ hc hx
    exact W.arrow_bandTest true hc hx (hb z) (hq z)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Endpoints
section

/-!
# End stops for the day
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

open Growth.LimitState

private theorem color_place {n a b : ℕ} (e : n = a+b) (x : ComplexDigits a Unit) :
    ‖DigitPhase.color s (ComplexDigits.place 0 n x ())‖ ≤ 2 / 2^b := by
  rw [← ComplexDigits.chart_symm_low_place e]
  change ‖DigitPhase.color s ((Line.chart _ _ e).symm (x (), 0))‖ ≤ _
  rw [DigitPhase.color_chart_symm, DigitPhase.color_zero, add_zero, norm_div, norm_pow,
    Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right (DigitPhase.color_le ..) (by positivity)

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

theorem fenced [MatrixAction.LocalBound] : FullRegister.Tight (W.fullTest s) := by
  let d := fun i => ⌈10 * M.k i⌉₊
  have hd : M.Slack d := M.slack_ceil (by norm_num)
  have hb := broad_N M
  refine ⟨d, hd, le_trans (step_anti _ _ _ (.of_forall fun _ => Nat.le_add_right ..))
    (W.day_above s hb), ?_⟩
  change W.day s M.N ≤ step _ (M.N + M.N) _ _
  rw [W.day_le s (band_step _ _ _ (M.N - d))
      (step_anti _ _ _ (.of_forall fun _ => Nat.sub_le ..)),
    lowBits_step le_self_add]
  refine le_step.mpr ⟨?_, (W.bandTest_band s hb).upper⟩
  have hc := StateFamily.caps_anchor M.toScaledFamily (fun i => ComplexDigits ((M.N - d) i) Unit) le_rfl zero_le_one
  apply (W.map_bandTest s hb hc (StateFamily.represents_anchor ..)
    (M.quasi_place _ 0 _ Unit)).mpr
  apply W.wave_tiny hc
  filter_upwards [hd.fringe.le_N] with i hi x
  have e : M.N i = (M.N - d) i + d i := (Nat.sub_add_cancel hi).symm
  exact (color_place s e x).trans (dyadic_tiny (M.two_le _) (Nat.le_ceil _))

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Active
section

/-!
# Active and Maxwell
-/

section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

open FullRegister MovingFlags

theorem seed_band : (W.fullTest s).Band 0 1 := W.day_band s (broad_N M)

theorem seed_above : marker _ _ ≤ W.fullTest s := W.day_above s (broad_N M)

theorem seed_low : lowBits M.N (W.fullTest s) = W.bandTest s M.N :=
  W.day_low s (broad_N M)

theorem arrow_fullTest {α : Type} [Finite α] {g : Matrix α Unit (UltraGerm M.U ℂ)} (hg : M.Small g)
    {y : FullRegister M α} (hy : y.Band 0 1) (hy' : marker _ _ ≤ y) :
    Arrow g (W.fullTest s) y ↔ Arrow g (W.bandTest s M.N) (lowBits M.N y) := by
  rw [arrow_low_iff (show M.N ≤ M.width from fun i => Nat.le_add_right ..) hg (W.seed_band s) hy
    (W.seed_above s) hy', seed_low]

variable [MatrixAction.LocalBound]

theorem seed_maxwell : Maxwell M (W.fullTest s) := by
  refine maxwell_of_unit_ball (W.seed_band s).lower fun t ht => ?_
  rw [arrow_fullTest _ _ (M.K.log.sub_of_bounded 1 ht).smul_one (W.seed_band s) (W.seed_above s),
    seed_low]
  exact W.steady_bandTest s (M.quasi_q ..) ht

theorem seed_edge {β : ℝ} (hp : 0 < β) (hb : β < 1) {t : ι → ℂ}
    (ht : ∀ᶠ i in M.U, Real.exp (-(M.k i ^ β)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ 1) :
    algebraMap ℝ (RealGerm M.U) ((1 - β) / 3) ≤ Signs.active (marker M Unit) (W.fullTest s) (seqGerm M.U t) := by
  let g := seqGerm M.U t • (1 : Matrix Unit Unit (UltraGerm M.U ℂ))
  have hg : M.Small g := (M.K.log.sub_of_bounded 1 (ht.mono fun _ => And.right)).smul_one
  have hk : M.N ≤ M.width := fun _ => Nat.le_add_right ..
  let y := push g (W.fullTest s) ⊔ marker M Unit
  have hy : y.Band 0 1 := (band_push g (W.seed_band s)).sup (band_marker ..)
  have ha := (W.arrow_fullTest s hg hy le_sup_right).mp
    ((arrow_push g (W.fullTest s)).weaken le_rfl le_sup_left)
  rw [Signs.active, D_via_sup]
  change _ ≤ y.length - (marker M Unit).length
  refine le_trans ?_ (le_of_eq (length_above_step hk hy le_sup_right))
  refine le_trans ?_ (W.edge_bandTest s (M.quasi_q ..) (hy.lowBits hk) ha ⟨hp.le,hb.le⟩ ht)
  exact algebraMap_mono _ (by linarith)

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Positivity
section

/-!
# Rim criterion for positivity
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

variable [StateSpace.Facts] [DigitScale.Facts] [DigitPhase.DecodingBounds]

open Growth.LimitState

open Signs FullRegister Metric MovingFlags

variable [MatrixAction.LocalBound]

/-- Graph positivity by reinterpolating the rim.
Here the generic facts about graph are explicit. -/
theorem rosy {f : ι → ℂ → ℂ}
    (hd : ∀ i, DiffContOnCl ℂ (f i) (ball 0 1))
    (hb : ∃ C, ∀ i z, ‖z‖ ≤ 1 → ‖f i z‖ ≤ C) :
    let G (z : ι → ClosedUnitDisc) := graph (marker _ _) (W.fullTest true) (seqGerm M.U (fun i => f i (z i)))
    HasContinuousRep G →
    (∀ z, (G z).length = ((pair (marker M Unit) (W.fullTest true))).length) →
    (∀ z, marker _ _ ≤ G z) →
    Disc G := by
  intro G hc hl ha
  have hj := hc.disc_discExtension
  have he := hj.length_of_rim (a := ((pair (marker M Unit) (W.fullTest true))).length) fun ζ => by rw [hc.discExtension_rim, hl]
  have hg := (Disc.const (band_marker ..)).le_of_rim hj fun ζ => by rw [hc.discExtension_rim]; exact ha _
  refine SubDisc.disc ⟨hc, ?_⟩ hl
  have hN : M.N ≤ M.width := fun _ => Nat.le_add_right ..
  have hb' := hj.lowBits hN (a := ((pair (marker M Unit) (W.fullTest true))).length - (marker M (Unit ⊕ Unit)).length) (fun z =>
    (length_above_step hN (hj.band z) (hg z)).trans (by rw [he]; rfl))
  let g (i : ι) (w : ℂ) := (rise (f i w)).submatrix id Sum.inr

  have iff (z : ι → ClosedUnitDisc) : G z ≤ discExtension G z ↔
      Arrow (matrixGerm M.U (fun i => g i (z i))) (W.bandTest true M.N) (lowBits M.N (discExtension G z)) := by
    have hr := small_rise (small_slope M hb z)
    rw [← flicker_rise] at hr
    change push (rise (seqGerm M.U fun i => f i (z i))) (pair (marker M Unit) (W.fullTest true)) ≤ _ ↔ _
    rw [← flicker_rise, push_le (hj.band z).lower, arrow_from_pair]
    refine (and_iff_right ((arrow_marker M ?_).weaken le_rfl (hg z))).trans
      (W.arrow_fullTest true ?_ (hj.band z) (hg z))
    · exact fun i j => hr i (.inl j)
    · exact fun i j => hr i (.inr j)
  intro z
  obtain ⟨C,hC⟩ := hb
  apply (iff z).mpr
  refine W.bandTest_iridescent (g := g) (B := max C 1) ?_ ?_ hb' (fun _ => M.quasi_q ..) ?_ z
  · rintro i (a|a)
    · exact hd i
    · exact diffContOnCl_const
  · exact fun y => .of_forall fun i => by
      rintro (a|a)
      · exact le_max_of_le_left (hC i _
          (by simpa only [mem_closedBall, dist_zero_right] using (y i).property))
      · change ‖(1:ℂ)‖ ≤ _
        rw [norm_one]; exact le_max_right _ _
  · exact fun ζ => (iff _).mp (hc.discExtension_rim ζ).ge

end ScalarTest

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Bounds
section

/-!
# The activations, assembled
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open ScalarTest

theorem ScalarTest.Bounds.of_estimates [DigitScale.Facts] [DigitPhase.DecodingBounds] [MatrixAction.LocalBound] : ScalarTest.Bounds where
  fullTest_maxwell W s := W.seed_maxwell s
  fullTest_tight W s := W.fenced s
  marker_le_fullTest W s := W.seed_above s
  fullTest_conj W s := W.day_conj s (broad_N _)
  fullTest_length W s := W.day_length s (broad_N _)
  fullTest_sq W s := W.day_sq s (broad_N _)
  fullTest_inf W := W.day_inf (broad_N _)
  fullTest_band W s := W.seed_band s
  fullTest_edge W s := W.seed_edge s
  fullTest_glint W s := W.day_glint s (broad_N _)
  high_fullTest_glint {_} {M} _ W s L h hL := by
    change (Register.highBits (L + M.N) (W.day s M.N)).rep.sq _ = _
    rw [W.sunrise s h (broad hL)]
    exact W.day_glint s (broad hL)
  low_fullTest W _ h hL := W.low_dark h (broad hL)
  fullTest_pos {ι} {M} _ W := by
    intro f hd hb
    have hx := FullRegister.band_marker M Unit
    have hy := W.seed_band true
    apply W.rosy hd hb
    · exact Signs.clouded_graph hx hy f fun i => (hd i).continuousOn_ball
    · intro z; rw [Signs.length_graph hx hy (Signs.small_slope M hb z), Register.length_pair]
    · intro z
      rw [← FullRegister.pair_marker]
      exact (Signs.graph_between hx hy (FullRegister.maxwell_marker M Unit) (W.seed_maxwell true)
        (W.seed_above true) (Signs.small_slope M hb z)).1

theorem ScalarTest.Lift.of_estimates [Microstates.Seed] [ScalarTest.Bounds] [DigitPhase.DecodingBounds] (h : PhaseTest.PhaseAttainment) :
    ScalarTest.Lift where
  fullTest_liftable W s := by
    have hs := W.fullTest_glint s
    rw [spark_eq_run] at hs
    exact FullRegister.liftable_of_low (W.fullTest_band s) _ (W.rawTest_caps s _) hs (W.unitary_disp h s)

end OAI.NumberTheory.Transcendence.Schanuel

end
end
end
