import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.IterBound
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.IterODE
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.IterTrace.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Trace of the ordered product at Teichmüller lifts.
The scalar evaluation and roots-of-unity filter below are adapted from
DiskFrobenius.lean in Deligne1977HyperKloostermanKl3PrimeBound.
Original by Google DeepMind, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DiskFrobenius.lean
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE -/

noncomputable section
namespace Dwork.Birch.Iter
open Filter Topology
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime]

section OrderedEval

variable (m : ℕ → Matrix I9 I9 (TateDisk p (rc p))) (s : ℂ_[p]) (hs : ‖s‖ ≤ 1)

def evalM (z : ℂ_[p]) : Matrix I9 I9 ℂ_[p] := ∑' n : ℕ, z ^ n • atS m s hs n

def evalH : ℕ → ℂ_[p] → Matrix I9 I9 ℂ_[p]
  | 0, _ => 1
  | r + 1, z => evalM m (s ^ (p ^ r)) (norm_pow_le s hs _) (z ^ (p ^ r)) * evalH r z

theorem evalH_zero (z : ℂ_[p]) : evalH m s hs 0 z = 1 := by rw [evalH]

theorem evalH_succ (r : ℕ) (z : ℂ_[p]) :
    evalH m s hs (r + 1) z =
      evalM m (s ^ (p ^ r)) (norm_pow_le s hs _) (z ^ (p ^ r)) * evalH m s hs r z := by
  rw [evalH]

end OrderedEval

lemma eval_frob {r : PosReal} (k : ℕ) (hk : 0 < k)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ r.1) (f : TateDisk p (PosReal.pow r k)) :
    TateDisk.eval z hz (TateDisk.frob k hk f) =
      TateDisk.eval (z ^ k) (by
        rw [norm_pow, PosReal.pow_val]
        exact pow_le_pow_left₀ (norm_nonneg z) hz k) f := by
  change ∑' n : ℕ, (TateDisk.frob k hk f).coeff n * z ^ n = ∑' m : ℕ, f.coeff m * (z ^ k) ^ m
  have hinj : Function.Injective (fun m : ℕ => k * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hk h
  rw [← hinj.tsum_eq (f := fun n : ℕ => (TateDisk.frob k hk f).coeff n * z ^ n)]
  · refine tsum_congr fun m => ?_
    rw [TateDisk.coeff_frob, ite_eq_left (dvd_mul_right k m),
      Nat.mul_div_cancel_left m hk, pow_mul]
  · intro n hn
    by_cases hd : k ∣ n
    · obtain ⟨m, rfl⟩ := hd; exact ⟨m, rfl⟩
    · simp [TateDisk.coeff_frob, hd] at hn

lemma eval_restrict {r₁ r₂ : PosReal} (h : r₁.1 ≤ r₂.1)
    (z : ℂ_[p]) (hz : ‖z‖ ≤ r₁.1) (f : TateDisk p r₂) :
    TateDisk.eval z hz (TateDisk.restrict h f) = TateDisk.eval z (hz.trans h) f := rfl

variable {m : ℕ → Matrix I9 I9 (TateDisk p (rc p))}
    (hm : Tendsto (fun n => ‖m n‖ * (rd p).1 ^ n) atTop (𝓝 0))
    (s : ℂ_[p]) (hs : ‖s‖ ≤ 1)

lemma hasSum_evalM (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    HasSum (fun n : ℕ => z ^ n • atS m s hs n)
      ((diskM hm s hs).map (TateDisk.eval z (hz.trans (rd_gt p).le))) := by
  refine Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => ?_
  have ht := (TateDisk.summable_eval z (hz.trans (rd_gt p).le) (diskM hm s hs i j)).hasSum
  change HasSum (fun n : ℕ => z ^ n * atS m s hs n i j) _
  have he : (fun n : ℕ => z ^ n * atS m s hs n i j) =
      fun n => (diskM hm s hs i j).coeff n * z ^ n :=
    funext fun n => by rw [coeff_diskM, mul_comm]
  rw [he]
  exact ht

lemma eval_diskM (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (i j : I9) :
    TateDisk.eval z (hz.trans (rd_gt p).le) (diskM hm s hs i j) = evalM m s hs z i j := by
  rw [evalM, (hasSum_evalM hm s hs z hz).tsum_eq]
  rfl

lemma eval_diskH (r : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) (i j : I9) :
    TateDisk.eval z (hz.trans (one_lt_iterRadius (rd_gt p) (Fact.out : p.Prime).pos r).le)
      (diskH hm s hs r i j) = evalH m s hs r z i j := by
  induction r generalizing i j with
  | zero =>
    rw [diskH_zero, evalH_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ r ih =>
    rw [diskH_succ, evalH_succ, Matrix.mul_apply, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Matrix.map_apply, Matrix.map_apply, AlgHom.comp_apply,
      eval_frob, eval_restrict, eval_restrict, ih l j,
      eval_diskM hm (s ^ (p ^ r)) (norm_pow_le s hs _) _ (norm_pow_le z hz _) i l]
private lemma sum_eval_primitiveRoot {r₁ : PosReal} (hr₁ : 1 < r₁.1) {K : ℕ} (hK : 1 ≤ K)
    {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ K) (f : TateDisk p r₁) :
    ∑ t : Fin K, TateDisk.eval (ζ ^ t.1)
        ((norm_pow_le_one_of_isPrimitiveRoot hK hζ t.1).trans hr₁.le) f =
      (K : ℂ_[p]) * ∑' k : ℕ, f.coeff (K * k) := by
  have hsum : ∀ t : Fin K, Summable fun n : ℕ => f.coeff n * (ζ ^ t.1) ^ n := fun t =>
    TateDisk.summable_eval (ζ ^ t.1) ((norm_pow_le_one_of_isPrimitiveRoot hK hζ t.1).trans hr₁.le) f
  have hswap : (∑ t : Fin K, ∑' n : ℕ, f.coeff n * (ζ ^ t.1) ^ n) =
      ∑' n : ℕ, ∑ t : Fin K, f.coeff n * (ζ ^ t.1) ^ n :=
    (Summable.tsum_finsetSum fun t _ => hsum t).symm
  change (∑ t : Fin K, ∑' n : ℕ, f.coeff n * (ζ ^ t.1) ^ n) = _
  rw [hswap]
  have hgeom : ∀ n : ℕ, (∑ t : Fin K, f.coeff n * (ζ ^ t.1) ^ n) =
      if K ∣ n then (K : ℂ_[p]) * f.coeff n else 0 := by
    intro n
    rw [← Finset.mul_sum]
    have hpow : (∑ t : Fin K, (ζ ^ t.1) ^ n) = ∑ j ∈ Finset.range K, (ζ ^ n) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (ζ ^ j) ^ n)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm, pow_mul]
    rw [hpow]
    by_cases hd : K ∣ n
    · rw [ite_eq_left hd]
      have hzn : ζ ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr hd
      simp [hzn, mul_comm]
    · rw [ite_eq_right hd]
      have hne : ζ ^ n - 1 ≠ 0 := sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd n).mp hd)
      have hmul : (∑ j ∈ Finset.range K, (ζ ^ n) ^ j) * (ζ ^ n - 1) = 0 := by
        rw [geom_sum_mul, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      rw [(mul_eq_zero.mp hmul).resolve_right hne, mul_zero]
  simp_rw [hgeom]
  have hinj : Function.Injective (fun k : ℕ => K * k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < K) h
  rw [← hinj.tsum_eq (f := fun n : ℕ => if K ∣ n then (K : ℂ_[p]) * f.coeff n else 0)]
  · rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [ite_eq_left (dvd_mul_right K k)]
  · intro n hn
    by_cases hd : K ∣ n
    · obtain ⟨k, rfl⟩ := hd; exact ⟨k, rfl⟩
    · simp [hd] at hn

private lemma coeff_trace_diskH (r i : ℕ) :
    (Matrix.trace (diskH hm s hs r)).coeff ((p ^ r - 1) * i) =
      Matrix.trace (T m s hs r i i) := by
  have hi : i ≤ p ^ r * i := Nat.le_mul_of_pos_left i (Nat.pow_pos (Fact.out : p.Prime).pos)
  simp only [Matrix.trace, Matrix.diag_apply, TateDisk.coeff_sum, T, ite_eq_left hi,
    Nat.sub_mul, Nat.one_mul, coeff_diskH]

private lemma eval_trace_diskH (r : ℕ) (z : ℂ_[p]) (hz : ‖z‖ ≤ 1) :
    TateDisk.eval z (hz.trans (one_lt_iterRadius (rd_gt p) (Fact.out : p.Prime).pos r).le)
      (Matrix.trace (diskH hm s hs r)) = Matrix.trace (evalH m s hs r z) := by
  simp only [Matrix.trace, Matrix.diag_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => eval_diskH hm s hs r z hz i i

include hm in
theorem trace_teich {r : ℕ} (hr : 1 ≤ r) :
    ((p ^ r - 1 : ℕ) : ℂ_[p]) * (∑' i : ℕ, Matrix.trace (T m s hs r i i)) =
      ∑ j : (FqSubfield p 1 r)ˣ, Matrix.trace (evalH m s hs r (teichLift p (j : FqSubfield p 1 r).1)) := by
  have hK : 1 ≤ p ^ r - 1 := one_le_pow_sub_one (Fact.out : p.Prime).two_le hr
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicComplex (p := p) hK
  obtain ⟨e, he⟩ := exists_teichLift_units_equiv (d := 1) (m := r) le_rfl hr
    (show IsPrimitiveRoot ζ (p ^ (1 * r) - 1) by simpa only [one_mul] using hζ)
  have hsum := sum_eval_primitiveRoot
    (one_lt_iterRadius (rd_gt p) (Fact.out : p.Prime).pos r)
    hK hζ (Matrix.trace (diskH hm s hs r))
  simp_rw [coeff_trace_diskH] at hsum
  rw [← hsum]
  let e' := e.trans (finCongr (show p ^ (1 * r) - 1 = p ^ r - 1 by rw [one_mul]))
  have he' (j : (FqSubfield p 1 r)ˣ) : teichLift p (j : FqSubfield p 1 r).1 = ζ ^ (e' j).1 :=
    he j
  symm
  refine Fintype.sum_equiv e' _ _ fun j => ?_
  rw [he']
  exact (eval_trace_diskH hm s hs r _ (norm_pow_le_one_of_isPrimitiveRoot hK hζ _)).symm

end Dwork.Birch.Iter
