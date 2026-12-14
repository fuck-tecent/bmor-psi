import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RShiftAverage

/-!
Complete averages on a progression for Ramanujan expansions. The unconditioned
orthogonality is from GBLin.ShiftSel, BlueLinnikSubpowerTripleVariance.ShiftAverage
(ShiftRam and ShiftRamEnergyCore in the original sources). The averaging over
classes uses an additional period relatively prime to the progression step.
-/

noncomputable section
namespace Five.AP
open Finset GBLin.ShiftDisp GBLin.ShiftSel

private theorem ram_period {q d : ℕ} (hd : q ∣ d) (n : ℤ) :
    ramSum q (n + d).natAbs = ramSum q n.natAbs := by
  have eq : q.gcd (n+d).natAbs = q.gcd n.natAbs := by
    apply Nat.dvd_antisymm
    · have h := Nat.gcd_dvd_left q (n+d).natAbs
      refine Nat.dvd_gcd h ?_
      rw [← Int.natCast_dvd, ← dvd_add_left (Int.natCast_dvd_natCast.mpr (h.trans hd)),
        Int.natCast_dvd]
      exact Nat.gcd_dvd_right _ _
    · have h := Nat.gcd_dvd_left q n.natAbs
      refine Nat.dvd_gcd h ?_
      rw [← Int.natCast_dvd, dvd_add_left (Int.natCast_dvd_natCast.mpr (h.trans hd)),
        Int.natCast_dvd]
      exact Nat.gcd_dvd_right _ _
  rw [ramSum, ramSum, eq]

private theorem shift_sum (T : ℕ) (f : ℕ → ℝ) (hf : ∀ j, f (j+T) = f j) (b : ℕ) :
    (∑ j ∈ range T, f (j+b)) = ∑ j ∈ range T, f j := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := sum_range_succ' (fun j : ℕ => f (j+b)) T
    rw [sum_range_succ, add_comm T b, hf] at h
    simp only [zero_add, show ∀ j : ℕ, j+1+b = j+b.succ by intro j; omega] at h
    exact (add_right_cancel h).symm.trans ih

theorem class_sum {T M s Q : ℕ} (hM : 0 < M) (hMT : M ∣ T) (hQ : Q.Coprime M)
    (f : ℕ → ℝ) (hf : ∀ j, f (j+T) = f j) (hp : ∀ j, f (j+Q) = f j) :
    (M:ℝ) * (∑ j ∈ range T, if (j:ZMod M) = s then f j else 0) =
      ∑ j ∈ range T, f j := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let F := fun j : ℕ => if (j:ZMod M) = s then f j else 0
  have ht (j : ℕ) : F (j+T) = F j := by
    have h0 : (T:ZMod M) = 0 := (ZMod.natCast_eq_zero_iff T M).mpr hMT
    simp [F, hf, h0]
  have hk (j k : ℕ) : f (j+k*Q) = f j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hp, ih]
  have eq (j : ℕ) : (∑ k ∈ range M, F (j+k*Q)) = f j := by
    have hU := (ZMod.isUnit_iff_coprime Q M).mpr hQ
    let t := ((s:ZMod M) - j) * (Q:ZMod M)⁻¹
    have e : (j:ZMod M) + (t.val:ZMod M)*Q = s := by
      rw [ZMod.natCast_zmod_val]
      unfold t
      rw [mul_assoc, mul_comm ((Q:ZMod M)⁻¹), ZMod.mul_inv_of_unit _ hU, mul_one]
      abel
    rw [sum_eq_single_of_mem t.val (mem_range.mpr (ZMod.val_lt _))]
    · simp only [F, Nat.cast_add, Nat.cast_mul, e, ite_true, hk]
    intro k hk' hke
    have hne : (j:ZMod M) + (k:ZMod M)*Q ≠ s := by
      intro he
      have hh : (k:ZMod M) = (t.val:ZMod M) :=
        hU.mul_right_cancel (add_left_cancel (he.trans e.symm))
      apply hke
      simpa only [ZMod.val_natCast_of_lt (mem_range.mp hk'),
        ZMod.natCast_zmod_val] using congrArg ZMod.val hh
    simp [F,hne]
  calc
    _ = ∑ _k ∈ range M, ∑ j ∈ range T, F j := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ = ∑ k ∈ range M, ∑ j ∈ range T, F (j+k*Q) :=
      sum_congr rfl fun k _ => (shift_sum T F ht _).symm
    _ = _ := by rw [sum_comm]; exact sum_congr rfl fun j _ => eq j

theorem class_kernel {T M s : ℕ} (hM : 0 < M) (hMT : M ∣ T)
    (S : Finset ℕ) (w : ℕ → ℝ) (hS : ∀ q ∈ S, q ∣ T ∧ q.Coprime M)
    (f : ℝ → ℝ → ℝ) (a b : ℤ) :
    let g := fun x : ℤ => ∑ q ∈ S, w q * (ramSum q x.natAbs:ℝ)
    (M:ℝ) * (∑ j ∈ range T, if (j:ZMod M) = s then
       f (g (j+a)) (g (j+b)) else 0) = ∑ j ∈ range T, f (g (j+a)) (g (j+b)) := by
  intro g
  have per {d : ℕ} (hd : ∀ q ∈ S, q ∣ d) (j : ℕ) (a : ℤ) :
      g ((↑(j+d) : ℤ)+a) = g (j+a) := by
    rw [Nat.cast_add, add_right_comm]
    exact sum_congr rfl fun q hq => by rw [ram_period (hd q hq)]
  apply class_sum (Q := ∏ q ∈ S, q) hM hMT (Nat.coprime_prod_left_iff.mpr
    (fun q hq => (hS q hq).2)) (fun j => f (g (j+a)) (g (j+b)))
  · intro j
    rw [per (d := T) (fun q hq => (hS q hq).1), per (d := T) (fun q hq => (hS q hq).1)]
  · intro j
    have hd : ∀ q ∈ S, q ∣ ∏ q ∈ S, q := fun q hq => dvd_prod_of_mem (fun x => x) hq
    rw [per hd, per hd]

theorem class_pair {T M s : ℕ} (hT : 0 < T) (hM : 0 < M) (hMT : M ∣ T)
    (a b : ℤ) (S : Finset ℕ) (w : ℕ → ℝ) (hS : ∀ q ∈ S, q ∣ T ∧ q.Coprime M) :
    (M:ℝ) * ((∑ j ∈ range T, if (j:ZMod M) = s then
        (∑ q ∈ S, w q * (ramSum q ((j:ℤ)+a).natAbs:ℝ)) *
        (∑ q ∈ S, w q * (ramSum q ((j:ℤ)+b).natAbs:ℝ)) else 0) / T) =
      ∑ q ∈ S, (w q)^2 * (ramSum q (a-b).natAbs:ℝ) := by
  let g := fun x : ℤ => ∑ q ∈ S, w q * (ramSum q x.natAbs:ℝ)
  rw [← mul_div_assoc, class_kernel hM hMT S w hS (· * ·) a b,
    ← RamEnergy.diagonalize hT (fun q hq => (hS q hq).1) w
      (g := g) (fun _ => rfl) a b, RamEnergy.corr, one_div, inv_mul_eq_div]


theorem ram_one (n : ℕ) : ramSum 1 n = 1 := by simp [ramSum]

theorem class_mean {T M s : ℕ} (hT : 0 < T) (hM : 0 < M) (hMT : M ∣ T)
    (S : Finset ℕ) (w : ℕ → ℝ) (hS : ∀ q ∈ S, q ∣ T ∧ q.Coprime M) (h1 : 1 ∈ S) :
    (M:ℝ) * ((∑ j ∈ range T, if (j:ZMod M) = s then
        (∑ q ∈ S, w q * (ramSum q j:ℝ)) else 0) / T) = w 1 := by
  have eq := class_kernel (s:=s) hM hMT S w hS (fun x _ => x) 0 0
  simp only [add_zero, Int.natAbs_natCast] at eq
  rw [← mul_div_assoc, eq, sum_comm, sum_div]
  have mean (q : ℕ) (hq : q ∈ S) :
      (∑ j ∈ range T, w q * (ramSum q j:ℝ)) / T =
        w q * (if q = 1 then (ramSum q 0:ℝ) else 0) := by
    have e := ram_pair_dvd hT (hS q hq).1 (one_dvd T) 0 0
    simp only [add_zero, Int.natAbs_natCast, ram_one, Int.cast_one, mul_one,
      sub_self, Int.natAbs_zero, one_div, inv_mul_eq_div] at e
    rw [← mul_sum, mul_div_assoc, e]
  rw [sum_eq_single_of_mem 1 h1, mean _ h1, ite_eq_left rfl, ram_one, Int.cast_one, mul_one]
  intro q hq hne
  rw [mean q hq, ite_eq_right hne, mul_zero]

end Five.AP
