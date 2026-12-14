import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutLabels
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.Marks
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailBinCore
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.RosserAllocation

/- MarkDefs -/
section

/-! Marked weights at a fixed pair of dyadic bins. The split into high and
low levels is on the tuple of sieve factors, before convolution with the seed. -/

open Finset WangSieve Goldbach.Dyadic2k.HighModulus
open scoped Classical
noncomputable section
namespace BB.Mark

def up (k p : ℕ) : ℝ := Wang2.Sort.bin k p + 1 / (k : ℝ)

def large (k : ℕ) (s t : ℝ) (d : ℕ) : Prop :=
  0.495 ≤ s + t + (d.primeFactors.val.map (Wang2.Sort.bin k)).sum

def sift (u : Bool) (k D : ℕ) (s t : ℝ) (P : Finset ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if large k s t d ↔ u = true then
    Wang2.Sort.outer (Fee.pass s t) false k D P d else 0, by simp⟩

def tags (A : Finset ℕ) : ArithmeticFunction ℝ := ∑ p ∈ A, mark p

def line (u : Bool) (k D : ℕ) (s t : ℝ) (A B P : Finset ℕ)
    (seed : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  seed * ((tags A * tags B) * sift u k D s t P)

structure Data (k D : ℕ) (s t : ℝ) (A B P : Finset ℕ) : Prop where
  f : Wang2.Sort.Frame (0.59495 - s - t) k D P
  cap : ∀ p ∈ P, (p : ℝ) ≤ (2^k:ℝ)^(0.09:ℝ)
  rough : ∀ p ∈ A ∪ B ∪ P, p ∉ r3Primes (2^k)
  lo : 0.155 ≤ s
  st : s ≤ t
  hi : t ≤ 0.19532
  left : ∀ p ∈ A, p.Prime ∧ (p : ℝ) ≤ (2^k:ℝ)^(0.201:ℝ) ∧ up k p = s
  right : ∀ p ∈ B, p.Prime ∧ (p : ℝ) ≤ (2^k:ℝ)^(0.201:ℝ) ∧ up k p = t
  ab : Disjoint A B
  ap : Disjoint A P
  bp : Disjoint B P

end BB.Mark
end

end

/- MarkLabel -/
section

/-! A single dyadic-step correction makes each mark label
an upper bound for the exponent with base N. -/

open Finset Filter WangS4
namespace BB.Mark

theorem up_mono (k : ℕ) : Monotone (up k) :=
  fun _ _ h => add_le_add_left (JointTenth.Sort.bin_mono k h) _

theorem mark_cap {k N p : ℕ} (hN : 2 ≤ N) (hu : N ≤ 2^k)
    (hp : p ∈ marks N (31/200) (25/128)) :
    (p:ℝ) ≤ (2^k:ℝ)^(201/1000:ℝ) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact (mem_marks.mp hp).2.2.2.2.2.le.trans
    ((Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (25/128:ℝ) ≤ 201/1000)).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))

theorem up_bounds :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ p ∈ marks N (31/200) (25/128),
        Real.log p / Real.log N ≤ up k p ∧ up k p ≤ Real.log p / Real.log N + 1/10^6 := by
  filter_upwards [eventually_ge_atTop 2000000] with k hk N hN hl hu p hp
  have hp0 := (mem_marks.mp hp).2.1.pos
  have hh := abs_le.mp (Wang2.Tail.bin_close (by omega : 0 < k) hN hl hu hp0
    (mark_cap hN hu hp))
  have hstep : 1/(k:ℝ) ≤ 1/2000000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  unfold up
  constructor <;> linarith

theorem up_range :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ p ∈ marks N (31/200) (25/128), 0.155 ≤ up k p ∧ up k p ≤ 0.19532 := by
  filter_upwards [up_bounds] with k hu N hN hl hh p hp
  obtain ⟨h₁,h₂⟩ := hu N hN hl hh p hp
  obtain ⟨_,hpr,_,_,hm,hm'⟩ := mem_marks.mp hp
  have hN' : (1:ℝ) < N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
  have ha := Real.log_le_log (by positivity) hm
  have hb := Real.log_le_log hp0 hm'.le
  rw [Real.log_rpow hN0] at ha hb
  have hlog := Real.log_pos hN'
  rw [div_le_iff₀ hlog] at h₁
  rw [← sub_le_iff_le_add,le_div_iff₀ hlog] at h₂
  exact ⟨le_of_mul_le_mul_right (by linarith only [ha,h₁]) hlog,
    le_of_mul_le_mul_right (by linarith only [hb,h₂,hlog]) hlog⟩

end BB.Mark

end

/- MarkFourierDefs -/
section

/-! Attach two distinguished, disjoint sets of primes to a Rosser box. -/

noncomputable section
open Finset Dyadic2k.RI

namespace BB.Mark
variable {r : ℕ}

def S (A B P : Finset ℕ) (j : Fin r → ℕ) : Fin (r+2) → Finset ℕ :=
  Fin.cons A (Fin.cons B (fun i => primeBin P (j i)))

def count (A B P : Finset ℕ) (j : Fin r → ℕ) (D n : ℕ) : ℂ :=
  ∑ p ∈ A, ∑ q ∈ B, if p*q ∣ n then rosserBoxCount P j D false (n / (p*q)) else 0

end BB.Mark
end

end

/- MarkFourier -/
section

/-!
Two marked primes and a pointwise Fourier factorization of the Rosser mask.
The row construction follows WangS1.Split.fourier_tuple in
PortWangSieveS1BaseCountLowerPremise/Expansion.lean (goldbach-proofs,
d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0).
The mask uses Dyadic2k.RI.rosser_rows_iff and multiple_box_cuts.
-/

noncomputable section
open Finset Dyadic2k.RI WangS1.Split Goldbach.Dyadic2k.HighModulus
open scoped Classical
namespace BB.Mark

variable {r k D : ℕ} {A B P : Finset ℕ} {θ : ℝ}

private def rest (x : Fin (r+2) → ℕ) (i : Fin r) := x i.succ.succ

private theorem sum_cons (A : Finset ℕ) (T : Fin r → Finset ℕ)
    (F : (Fin (r+1) → ℕ) → ℂ) :
    (∑ x ∈ Fintype.piFinset (Fin.cons A T), F x) =
      ∑ p ∈ A, ∑ x ∈ Fintype.piFinset T, F (Fin.cons p x) := by
  let pair := fun z : ℕ × (Fin r → ℕ) => F (Fin.cons z.1 z.2)
  rw [← sum_product A (Fintype.piFinset T) pair]
  refine sum_bij' (fun x _ => (x 0, Fin.tail x)) (fun z _ => Fin.cons z.1 z.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := Fintype.mem_piFinset.mp hx
    exact mem_product.mpr ⟨by simpa using h 0, Fintype.mem_piFinset.mpr fun i => by
      simpa [Fin.tail] using h i.succ⟩
  · intro z hz
    have h := mem_product.mp hz
    refine Fintype.mem_piFinset.mpr ?_
    intro i
    cases i using Fin.cases with
    | zero => simpa using h.1
    | succ i => simpa using Fintype.mem_piFinset.mp h.2 i
  · exact fun x _ => Fin.cons_self_tail x
  · intro z _
    simp
  · intro x _
    simp [pair]

private theorem count_eq (j : Fin r → ℕ) (D n : ℕ) (P : Finset ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (hB : ∀ p ∈ B, Nat.Prime p) :
    count A B P j D n =
      ∑ x ∈ Fintype.piFinset (S A B P j), (if tupleRosserCut D false (rest x) then 1 else 0) *
        (if n = ∏ i, x i then 1 else 0) := by
  rw [count, S, sum_cons]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_cons]
  refine sum_congr rfl fun q hq => ?_
  have hpq := Nat.mul_pos (hA _ hp).pos (hB _ hq).pos
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← mul_assoc]
  by_cases hd : p * q ∣ n
  · rw [ite_eq_left hd, rosserBoxCount]
    refine sum_congr rfl fun x _ => ?_
    have hr : rest (Fin.cons p (Fin.cons q x)) = x := by
      funext i
      simp [rest]
    have heq : ((∏ i, x i) = n / (p*q)) ↔ n = p*q * ∏ i, x i := by
      rw [eq_comm, Nat.div_eq_iff_eq_mul_left hpq hd, mul_comm _ (p*q)]
    rw [hr]
    simp only [heq, ite_and, ite_mul, one_mul, zero_mul]
  · rw [ite_eq_right hd]
    symm
    refine sum_eq_zero fun x _ => ?_
    rw [ite_eq_right (show n ≠ p*q * ∏ i, x i from fun h => hd ⟨_, h⟩), mul_zero]

private theorem tuple_inj (j : Fin r → ℕ) (hab : Disjoint A B) (hap : Disjoint A P)
    (hbp : Disjoint B P) (x : Fin (r+2) → ℕ) (hx : x ∈ Fintype.piFinset (S A B P j))
    (ht : StrictAnti (rest x)) : Function.Injective x := by
  have h := Fintype.mem_piFinset.mp hx
  have hA : x 0 ∈ A := by simpa [S] using h 0
  have hB : x (Fin.succ 0) ∈ B := by simpa [S] using h (Fin.succ 0)
  have hP (i : Fin r) : rest x i ∈ P := by
    have hb : rest x i ∈ primeBin P (j i) := by simpa [S, rest] using h i.succ.succ
    exact (mem_filter.mp hb).1
  have hin : Function.Injective (Fin.cons (x 0) (Fin.cons (x (Fin.succ 0)) (rest x))) := by
    refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, ht.injective⟩⟩
    · rintro ⟨i, hi⟩
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero] at hi
        exact disjoint_left.mp hab hA (hi ▸ hB)
      | succ i =>
        rw [Fin.cons_succ] at hi
        exact disjoint_left.mp hap hA (hi ▸ hP i)
    · rintro ⟨i, hi⟩
      exact disjoint_left.mp hbp hB (hi ▸ hP i)
  have he : Fin.cons (x 0) (Fin.cons (x (Fin.succ 0)) (rest x)) = x := by
    change Fin.cons (x 0) (Fin.cons (Fin.tail x 0) (Fin.tail (Fin.tail x))) = x
    rw [Fin.cons_self_tail, Fin.cons_self_tail]
  rwa [he] at hin

theorem support {s t : ℝ} (f : Data k D s t A B P) (hk : 0 < k) (j : Fin r → ℕ) :
    let v : Fin (r+2) → ℝ := Fin.cons (s - 1/(k:ℝ)) (Fin.cons (t - 1/(k:ℝ))
      (fun i => Wang2.Sort.tagWeight k (j i)))
    ∀ i p, p ∈ S A B P j i → Nat.Prime p ∧ p ∉ r3Primes (2^k) ∧
      (p:ℝ) ≤ (2^k:ℝ)^(v i) ∧ v i * Real.log (2^k:ℝ) ≤ Real.log (p:ℝ) + Real.log 2 := by
  intro v i p hp
  have hd : Nat.Prime p ∧ p ∈ A ∪ B ∪ P ∧ (p : ℝ) ≤ (2^k:ℝ)^(201/1000:ℝ) ∧
      v i = JointTenth.Sort.bin k p := by
    cases i using Fin.cases with
    | zero =>
      have h : p ∈ A := by simpa [S] using hp
      obtain ⟨hpr, hcap, he⟩ := f.left p h
      refine ⟨hpr, mem_union_left _ (mem_union_left _ h), ?_, ?_⟩
      · convert hcap using 2
        norm_num
      · simp [v, ← he, up, Wang2.Sort.bin]
    | succ i =>
      cases i using Fin.cases with
      | zero =>
        have h : p ∈ B := by simpa [S] using hp
        obtain ⟨hpr, hcap, he⟩ := f.right p h
        refine ⟨hpr, mem_union_left _ (mem_union_right _ h), ?_, ?_⟩
        · convert hcap using 2
          norm_num
        · simp [v, ← he, up, Wang2.Sort.bin]
      | succ i =>
        have h : p ∈ primeBin P (j i) := by simpa [S] using hp
        obtain ⟨hm,he⟩ := mem_filter.mp h
        refine ⟨f.f.prime _ hm, mem_union_right _ hm, (f.cap _ hm).trans ?_, ?_⟩
        · exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)
        · simp [v, JointTenth.Sort.bin, Wang2.Sort.tagWeight, JointTenth.Sort.tagWeight, he]
  rw [hd.2.2.2]
  exact ⟨hd.1, f.rough _ hd.2.1, JointTenth.Sort.bin_covers hk hd.2.2.1,
    JointTenth.Sort.bin_log hk hd.1.pos⟩

private def picked (S : Finset ℕ) (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n ∈ S ∧ n ≠ 0 then f n else 0, by simp⟩

private theorem picked_apply (S : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) :
    picked S f n = if n ∈ S ∧ n ≠ 0 then f n else 0 := rfl

private theorem raw (f : Wang2.Sort.Frame θ k D P) (j : Fin r → ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (hB : ∀ p ∈ B, Nat.Prime p) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin (r+2) → ArithmeticFunction ℂ),
      (8 * ∑ a, ‖w a‖) ≤ WangS1.Split.cost k r ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S A B P j i)) ∧
      ∀ x ∈ Fintype.piFinset (S A B P j), (∑ a, w a * ∏ i, g a i (x i)) =
        if tupleRosserCut D false (rest x) then 1 else 0 := by
  let H := 2^k
  let U := rosserGridScale H r
  let T := rowCutoff H D U (r := r)
  let v := rowCoordinate H U false (r := r)
  obtain ⟨ht,hv⟩ := rosser_grid_size (r := r) (f.level₂.trans f.level_cap)
    f.level₂ f.level_cap false
  obtain ⟨w,hw,he⟩ := multiple_box_cuts (ι := Fin r) T ht
  let c (a : Grid k r) (i : Fin r) (p : ℕ) := ∏ t, boxPhase (a t) (v t i p)
  let ext (a : Grid k r) : Fin (r+2) → ℕ → ℂ :=
    Fin.cons (fun _ => 1) (Fin.cons (fun _ => 1) (c a))
  let g (a : Grid k r) (i : Fin (r+2)) := picked (S A B P j i) (ext a i)
  refine ⟨w, g, mul_le_mul_of_nonneg_left hw (by norm_num), ?_, ?_⟩
  · intro a i n
    rw [show g a i = _ from rfl, picked_apply]
    split
    · rename_i h
      refine ⟨?_, fun _ => h.1⟩
      cases i using Fin.cases with
      | zero => simp [ext]
      | succ i =>
        cases i using Fin.cases with
        | zero => simp [ext]
        | succ i => simp [ext, c, norm_prod, boxPhase, ZMod.stdAddChar_apply]
    · exact ⟨by simp, fun h => False.elim (h rfl)⟩
  intro x hx
  have hm := Fintype.mem_piFinset.mp hx
  have hp (i : Fin r) : rest x i ∈ P := by
    have hi : rest x i ∈ primeBin P (j i) := by simpa [rest, S] using hm i.succ.succ
    exact (mem_filter.mp hi).1
  have hb (i : Fin r) : 0 < rest x i ∧ rest x i ≤ H :=
    ⟨(f.prime _ (hp i)).pos, f.cap' _ (hp i)⟩
  have hpos (i : Fin (r+2)) : x i ≠ 0 := by
    cases i using Fin.cases with
    | zero => exact (hA _ (by simpa [S] using hm 0)).ne_zero
    | succ i =>
      cases i using Fin.cases with
      | zero => exact (hB _ (by simpa [S] using hm (Fin.succ 0))).ne_zero
      | succ i => exact (hb i).1.ne'
  have hprod (a : Grid k r) : (∏ i, g a i (x i)) = ∏ i, c a i (rest x i) := by
    have hval (i : Fin (r+2)) : g a i (x i) = ext a i (x i) := by
      rw [show g a i = _ from rfl, picked_apply, ite_eq_left ⟨hm i,hpos i⟩]
    simp only [hval, Fin.prod_univ_succ, ext, Fin.cons_zero, Fin.cons_succ, one_mul, rest]
  simp only [hprod]
  have hmasks := he (fun t i => v t i (rest x i)) (hv (rest x) hb)
  have hu : (r + 4) * D ≤ U := Nat.mul_le_mul_left _ (f.level_cap.trans (Nat.le_succ _))
  have hiff := rosser_rows_iff (by unfold H; positivity) f.level₂ hu false (rest x) hb
  refine hmasks.symm.trans ?_
  split
  · rename_i h
    exact prod_eq_one (fun t _ => ite_eq_left (hiff.mp h t))
  · rename_i h
    obtain ⟨t, ht⟩ := not_forall.mp (fun h' => h (hiff.mpr h'))
    exact prod_eq_zero (mem_univ t) (ite_eq_right ht)

theorem fourier (f : Wang2.Sort.Frame θ k D P) (j : Fin r → ℕ)
    (hA : ∀ p ∈ A, Nat.Prime p) (hB : ∀ p ∈ B, Nat.Prime p)
    (hab : Disjoint A B) (hap : Disjoint A P) (hbp : Disjoint B P) :
    ∃ (w : Grid k r → ℂ) (g : Grid k r → Fin (r+2) → ArithmeticFunction ℂ),
      (8 * ∑ a, ‖w a‖) ≤ WangS1.Split.cost k r ∧
      (∀ a i n, ‖g a i n‖ ≤ 1 ∧ (g a i n ≠ 0 → n ∈ S A B P j i)) ∧
      (∀ x ∈ Fintype.piFinset (S A B P j),
        (∑ a, w a * ∏ i, g a i (x i)) ≠ 0 → Function.Injective x) ∧
      ∀ n, count A B P j D n = ∑ x ∈ Fintype.piFinset (S A B P j),
        (∑ a, w a * ∏ i, g a i (x i)) * (if n = ∏ i, x i then 1 else 0) := by
  obtain ⟨w,g,hw,hg,he⟩ := raw f j hA hB
  refine ⟨w,g,hw,hg,?_,?_⟩
  · intro x hx hne
    rw [he x hx] at hne
    exact tuple_inj j hab hap hbp x hx (of_not_not fun h => hne (ite_eq_right h)).1
  · intro n
    rw [count_eq j D n P hA hB]
    refine sum_congr rfl fun x hx => ?_
    rw [he x hx]

end BB.Mark
end

end
