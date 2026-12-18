import Mathlib
import Conjectures.TriangleLogSaving.W17

namespace SignPacket
noncomputable section
open Finset
abbrev Coins (m : ℕ) := Fin m → Bool
def bit {m : ℕ} (w : Coins m) (i : ℕ) : ℝ :=
  if h : i/2 < m then (if w ⟨i/2,h⟩ then 1 else -1) else 1
def seq {m : ℕ} (w : Coins m) (i : ℕ) : ℝ := (-1:ℝ)^i * bit w i
def term {m : ℕ} (w : Coins m) (r i : ℕ) : ℝ := seq w i * seq w (i+r)
def auto (m : ℕ) (w : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range (2*m-r), w i * w (i+r)
def total (m : ℕ) (w : ℕ → ℝ) : ℝ := ∑ r ∈ range (2*m), |auto m w r|
def paired (m : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ j < m, |w (2*j)| = 1 ∧ w (2*j+1) = -w (2*j)
def count (m : ℕ) : ℝ := Fintype.card (Coins m)

private lemma coinUnit {m : ℕ} (w : Coins m) (i : ℕ) : |seq w i| = 1 := by
  have hb : |bit w i| = 1 := by
    unfold bit
    split_ifs <;> norm_num
  rw [seq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, hb, one_mul]

lemma unitTerm {m : ℕ} (w : Coins m) (r i : ℕ) : |term w r i| = 1 := by
  rw [term, abs_mul, coinUnit, coinUnit, one_mul]

lemma pairedSeq {m : ℕ} (w : Coins m) : paired m (seq w) := by
  intro j hj
  refine ⟨coinUnit w _, ?_⟩
  have hb (i : ℕ) (hi : i/2 = j) :
      bit w i = if w ⟨j,hj⟩ then (1:ℝ) else -1 := by
    have hlt : i/2 < m := by omega
    rw [bit, dif_pos hlt, show (⟨i/2,hlt⟩ : Fin m) = ⟨j,hj⟩ from Fin.ext hi]
  rw [seq, seq, hb (2*j+1) (by omega), hb (2*j) (by omega), pow_succ]
  ring

private def coinFlip {m : ℕ} (p : ℕ) (w : Coins m) : Coins m :=
  fun k => if k.val = p then !(w k) else w k

private lemma coinFlipSeq {m : ℕ} (w : Coins m) (i : ℕ) (hi : i/2 < m) :
    seq (coinFlip (i/2) w) i = -seq w i := by
  simp only [seq, bit, dif_pos hi, coinFlip, ite_true]
  cases he : w ⟨i/2,hi⟩ <;> simp [he]

private lemma coinKeep {m : ℕ} (w : Coins m) (p i : ℕ) (hi : i/2 ≠ p) :
    seq (coinFlip p w) i = seq w i := by
  by_cases hm : i/2 < m <;> simp [seq, bit, hm, coinFlip, hi]

private lemma coinCancel {m r i j : ℕ} (hr : 2 ≤ r) (hi : i < 2*m-r)
    (hlt : i/2 < j/2) :
    (∑ w : Coins m, term w r i * term w r j) = 0 := by
  have hp : i/2 < m := by omega
  refine Finset.sum_ninvolution (coinFlip (i/2)) ?_ ?_ (fun _ => mem_univ _) ?_
  · intro w
    unfold term
    rw [coinFlipSeq w i hp, coinKeep w (i/2) (i+r) (by omega),
      coinKeep w (i/2) j (by omega), coinKeep w (i/2) (j+r) (by omega)]
    ring
  · intro w _ he
    have hn := congrFun he ⟨i/2,hp⟩
    simp only [coinFlip, ite_true] at hn
    cases hv : w ⟨i/2,hp⟩ <;> simp [hv] at hn
  · intro w
    funext k
    by_cases hk : k.val = i/2 <;> simp [coinFlip, hk]

lemma crossZero {m r i j : ℕ} (hr : 2 ≤ r) (hi : i < 2*m-r) (hj : j < 2*m-r)
    (hne : i/2 ≠ j/2) : (∑ w : Coins m, term w r i * term w r j) = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact coinCancel hr hi h
  · calc
      _ = ∑ w : Coins m, term w r j * term w r i :=
        Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
      _ = 0 := coinCancel hr hj h


lemma second (m r : ℕ) (hr : 2 ≤ r) :
    (∑ w : Coins m, (auto m (seq w) r)^2) ≤ 4 * (m:ℝ) * SignPacket.count m := by
  let I := range (2*m-r)
  let A (i j : ℕ) := ∑ w : Coins m, term w r i * term w r j
  have cp : 0 ≤ SignPacket.count m := by unfold SignPacket.count; positivity
  have one (i j : ℕ) : A i j ≤ SignPacket.count m := by
    calc
      _ ≤ ∑ _w : Coins m, (1:ℝ) := by
        apply sum_le_sum
        intro w _
        exact (le_abs_self _).trans_eq (by rw [abs_mul,unitTerm,unitTerm,one_mul])
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,mul_one,SignPacket.count]
  have row (i : ℕ) (hi : i ∈ I) : (∑ j ∈ I, A i j) ≤ 2 * SignPacket.count m := by
    let J := I.filter fun j => i/2 = j/2
    have sub : J ⊆ ({2*(i/2),2*(i/2)+1} : Finset ℕ) := by
      intro j hj
      have he := (mem_filter.mp hj).2
      simp only [mem_insert,mem_singleton]
      omega
    have hc : J.card ≤ 2 := by
      refine (card_le_card sub).trans ?_
      rw [card_pair (by omega : 2*(i/2) ≠ 2*(i/2)+1)]
    calc
      _ = ∑ j ∈ J, A i j := by
        symm
        refine sum_subset (filter_subset _ _) ?_
        intro j hj hn
        exact crossZero (m := m) hr (mem_range.mp hi) (mem_range.mp hj)
          (fun eq => hn (mem_filter.mpr ⟨hj,eq⟩))
      _ ≤ ∑ _j ∈ J, SignPacket.count m := sum_le_sum fun j _ => one i j
      _ = (J.card:ℝ) * SignPacket.count m := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) cp
  calc
    _ = ∑ w : Coins m, ∑ i ∈ I, ∑ j ∈ I, term w r i * term w r j := by
      apply sum_congr rfl
      intro w _
      change (∑ i ∈ I, term w r i)^2 = _
      rw [sq,sum_mul_sum]
    _ = ∑ i ∈ I, ∑ j ∈ I, A i j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    _ ≤ ∑ _i ∈ I, 2 * SignPacket.count m := sum_le_sum row
    _ = (I.card:ℝ) * (2 * SignPacket.count m) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*(m:ℝ)) * (2 * SignPacket.count m) := by
      have hI : I.card ≤ 2*m := by unfold I; rw [card_range]; exact Nat.sub_le _ _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hI) (by positivity)
    _ = _ := by ring



lemma lagEst (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    (∑ w : Coins m, |auto m (seq w) r|) ≤
      (if r < 2 then 2 * (m:ℝ) * SignPacket.count m else 0) +
        2 * Real.sqrt m * SignPacket.count m := by
  have hc : 0 ≤ SignPacket.count m := Nat.cast_nonneg _
  by_cases hr : r < 2
  · rw [ite_eq_left hr]
    have h1 (w : Coins m) : |auto m (seq w) r| ≤ 2 * (m:ℝ) := by
      change |∑ i ∈ range (2*m-r), term w r i| ≤ _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      simp only [unitTerm, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast (Nat.sub_le (2*m) r)
    refine (sum_le_sum (s := univ) (fun w _ => h1 w)).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right hr, zero_add]
    have h2 := second m r (by omega)
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    let t := Real.sqrt (m:ℝ)
    have ht : 0 < t := Real.sqrt_pos.mpr hm'
    have he : t^2 = (m:ℝ) := Real.sq_sqrt hm'.le
    have hpt (w : Coins m) : 4*t*|auto m (seq w) r| ≤
        (auto m (seq w) r)^2 + 4*(m:ℝ) := by
      have H := sq_nonneg (|auto m (seq w) r| - 2*t)
      nlinarith only [H, sq_abs (auto m (seq w) r), he]
    have H := sum_le_sum (s := univ) fun w _ => hpt w
    rw [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at H
    apply le_of_mul_le_mul_left _ (show 0 < 4*t by positivity)
    refine H.trans ((add_le_add h2 (le_refl _)).trans_eq ?_)
    change 4 * (m:ℝ) * SignPacket.count m + SignPacket.count m * (4 * m) =
      4*t*(2*t*SignPacket.count m)
    rw [show 4*t*(2*t*SignPacket.count m) = 8*t^2*SignPacket.count m by ring, he]
    ring

lemma smallSeq (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, paired m v ∧ total m v ≤ 8 * (m:ℝ) * Real.sqrt m := by
  have h2 : ((range (2*m)).filter fun r => r < 2) = range 2 := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  have hc : 0 ≤ SignPacket.count m := Nat.cast_nonneg _
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hroot : 1 ≤ Real.sqrt (m:ℝ) := by
    simpa using Real.sqrt_le_sqrt hm'
  have hsum : (∑ w : Coins m, total m (seq w)) ≤ ∑ _ : Coins m, 8 * (m:ℝ) * Real.sqrt m := by
    unfold total
    rw [sum_comm]
    refine (sum_le_sum (s := range (2*m)) fun r _ => lagEst m hm r).trans ?_
    rw [sum_add_distrib, ← sum_filter, h2, sum_const, sum_const, sum_const, card_univ]
    simp only [card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    change 2 * (2 * (m:ℝ) * SignPacket.count m) + 2 * (m:ℝ) * (2 * Real.sqrt m * SignPacket.count m)
      ≤ SignPacket.count m * (8 * m * Real.sqrt m)
    linarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ (m:ℝ) * SignPacket.count m by positivity)]
  by_contra! bad
  exact (not_lt_of_ge hsum) (sum_lt_sum_of_nonempty univ_nonempty fun w _ =>
    bad (seq w) (pairedSeq w))


lemma largeSeq (m : ℕ) : ∃ u, paired m u ∧ (m:ℝ)^2 ≤ total m u := by
  let u : ℕ → ℝ := fun i => (-1:ℝ)^i
  refine ⟨u, ?_, ?_⟩
  · intro j _
    simp [u, abs_pow, pow_succ]
  · have hmul (i r : ℕ) : u i * u (i+r) = (-1:ℝ)^r := by
      unfold u
      calc
        _ = ((-1:ℝ)*(-1))^i * (-1:ℝ)^r := by rw [mul_pow, pow_add, mul_assoc]
        _ = _ := by simp
    have hab (r : ℕ) : |auto m u r| = ((2*m-r:ℕ) : ℝ) := by
      unfold auto
      simp only [hmul, sum_const, card_range, nsmul_eq_mul, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
    unfold total
    calc
      _ = ∑ _r ∈ range m, (m:ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, sq]
      _ ≤ ∑ r ∈ range m, |auto m u r| := by
        apply Finset.sum_le_sum
        intro r hr
        rw [hab]
        have hr' := mem_range.mp hr
        exact_mod_cast (show m ≤ 2*m-r by omega)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun _ _ _ => abs_nonneg _)

lemma pairPrefix (m : ℕ) (w : ℕ → ℝ) (hw : paired m w) :
    (∑ i ∈ range (2*m), w i) = 0 ∧ ∀ r ≤ 2*m, |∑ i ∈ range r, w i| ≤ 1 := by
  have he (j : ℕ) (hj : j ≤ m) : (∑ i ∈ range (2*j), w i) = 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 2*(j+1) = 2*j+1+1 by omega, sum_range_succ, sum_range_succ,
        ih (by omega), (hw j (by omega)).2, zero_add, add_neg_cancel]
  refine ⟨he m le_rfl, ?_⟩
  intro r hr
  obtain h|h : r = 2*(r/2) ∨ r = 2*(r/2)+1 := by omega
  · have hs := he (r/2) (by omega)
    rw [← h] at hs
    rw [hs, abs_zero]
    exact zero_le_one
  · have hs : (∑ i ∈ range r, w i) = w (2*(r/2)) := by
      calc
        _ = ∑ i ∈ range (2*(r/2)+1), w i := congrArg (fun n => ∑ i ∈ range n, w i) h
        _ = _ := by rw [sum_range_succ, he (r/2) (by omega), zero_add]
    rw [hs]
    exact (hw (r/2) (by omega)).1.le



lemma control (m N : ℕ) (hm : 1 ≤ m) (hN : N = 2^(24*m)) (w : ℕ → ℝ) (hw : paired m w) :
    (∑ i ∈ range (2*m), (Real.log N)^(5/4:ℝ) * w i) = 0 ∧
      ∀ r ≤ 2*m, |∑ i ∈ range r, (Real.log N)^(5/4:ℝ) * w i| ≤ (Real.log N)^2 := by
  obtain ⟨h0,h1⟩ := pairPrefix m w hw
  have hL : 1 ≤ Real.log (N:ℝ) := by
    have hn : (N:ℝ) = (2:ℝ)^(24*m) := by exact_mod_cast hN
    rw [hn, Real.log_pow]
    have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have hh : (2:ℝ) ≤ ((24*m:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ 24*m by omega)
    norm_num at ht
    nlinarith
  constructor
  · rw [← mul_sum, h0, mul_zero]
  · intro r hr
    have hnn : 0 ≤ Real.log (N:ℝ) := by linarith
    rw [← mul_sum, abs_mul, abs_of_nonneg (Real.rpow_nonneg hnn _)]
    refine (mul_le_of_le_one_right (Real.rpow_nonneg hnn _) (h1 r hr)).trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

lemma unclip (N : ℕ) (a : ℕ → ℝ) (ha : ∀ n, n < N/4 ∨ 3*N/4 < n → a n = 0) (h x : ℕ) :
    (∑ j ∈ Ioc (x-h) (min x N), a j) = ∑ j ∈ Ioc (x-h) x, a j := by
  apply sum_subset
  · intro j hj
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2.trans (min_le_left _ _)⟩
  · intro j hj hnot
    apply ha
    simp only [mem_Ioc, le_min_iff] at hj hnot
    omega

end
end SignPacket

open Finset SignPacket



theorem Conjectures.TriangleLogSaving.Mx7 : (open scoped Classical in
let Q := fun (m : ℕ) (w : ℕ → ℝ) =>
  ∑ r ∈ Finset.range m, |∑ i ∈ Finset.range (m-r), w i*w (i+r)|
let pair := fun (m : ℕ) (w : ℕ → ℝ) =>
  ∀ j < m, |w (2*j)| = 1 ∧ w (2*j+1) = -w (2*j)
let D := fun (a : ℕ → ℝ) (N h x : ℕ) =>
  ∑ j ∈ Finset.Ioc (x-h) (min x N), a j
let Energy := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  ∀ h : ℕ, 1 ≤ h → h ≤ N →
  (∑ x ∈ Finset.Icc 1 (2*N), (D a N h x)^2) ≤ B*h*N*Real.log (2*(N:ℝ)/h)^2
let Good := fun (a : ℕ → ℝ) (N : ℕ) (B : ℝ) =>
  Energy a N B ∧ (∀ i ∈ Finset.Icc 1 N, |a i| ≤ 1) ∧ (∑ i ∈ Finset.Icc 1 N, a i) = 0
let A := fun (a : ℕ → ℝ) (N h t : ℕ) =>
  (∑ x ∈ Finset.Ico 1 t, D a N h x * D a N h (t-x)) / ((h:ℝ)*N)
let I := fun N : ℕ => (Finset.range N).filter fun i =>
  4*2^i ≤ N ∧ Real.log N ≤ (2:ℝ)^i ∧ (2:ℝ)^i*Real.log N^2 ≤ N
∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ m₀ ≥ 1, ∀ m ≥ m₀,
let N : ℕ := 2^(24*m)
let realize := fun w : ℕ → ℝ =>
  ∃ a : ℕ → ℝ, Good a N B ∧
  (∀ i ∈ Finset.Icc 1 N, i < N/4 ∨ 3*N/4 < i → a i = 0) ∧
  (∀ j < 2*m, 16*m+j ∈ I N) ∧
  ∀ i ∈ I N, A a N (2^i) N =
    if 16*m ≤ i ∧ i < 18*m then (Real.log N)^(5/4:ℝ)*w (i-16*m) else 0
∃ u v : ℕ → ℝ, pair m u ∧ pair m v ∧ realize u ∧ realize v ∧
Q (2*m) u ≥ (m:ℝ)^2 ∧ Q (2*m) v ≤ C*m*Real.sqrt m) := by
  intro Q pair D Energy Good A I
  obtain ⟨B,hB,k,hk,main⟩ := Conjectures.TriangleLogSaving.W17
  refine ⟨B,8,hB,by norm_num,k,hk,?_⟩
  intro m hm N realize
  have hm1 : 1 ≤ m := hk.trans hm
  specialize main (2*m) (by omega)
  dsimp only at main
  rw [show 12*(2*m) = 24*m by omega, show 8*(2*m) = 16*m by omega,
    show 9*(2*m) = 18*m by omega] at main
  have produce (w : ℕ → ℝ) (hw : paired m w) : realize w := by
    obtain ⟨h0,h1⟩ := control m N hm1 rfl w hw
    obtain ⟨a,ha,hmid,hs,he,hidx,hall⟩ :=
      main (fun i => (Real.log N)^(5/4:ℝ) * w i) h0 h1
    have hD (h x : ℕ) : D a N h x = ∑ j ∈ Ioc (x-h) x, a j := unclip N a hmid h x
    refine ⟨a, ⟨?_,fun i _ => ha i,hs⟩,fun i _ => hmid i,hidx,?_⟩
    · intro h hh hn
      simp only [hD]
      exact he h hh hn
    · intro i hi
      dsimp only [A]
      simp only [hD]
      exact hall i hi
  obtain ⟨u,hu,ul⟩ := largeSeq m
  obtain ⟨v,hv,vs⟩ := smallSeq m hm1
  exact ⟨u,v,hu,hv,produce u hu,produce v hv,ul,vs⟩
