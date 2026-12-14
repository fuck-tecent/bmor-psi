import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Bins

/-!
We use the tuple and histogram identities of
`Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Bins`, based on the work
of lzauony and `Conjectures.Cuts.Taskce118ba595c8acdefcfb4802`.
At a strict exponential cut, both moment sums can omit one ambiguous bin
between them.  A tuple with index i and k positive factors has logarithm
in [i/R, (i+k)/R), and its product is an integer.
-/

noncomputable section
namespace QuadAP.Strict

open Finset PrimePowerAP PrimePowerAP.BinTransfer

def node (R : ℕ+) (J : ℕ) : ℕ :=
  ⌈Real.exp ((J : ℝ) / (R : ℕ))⌉₊ - 1

theorem node_bounds (R : ℕ+) {J : ℕ} (hJ : 0 < J) :
    0 < node R J ∧ Real.log (node R J) < (J : ℝ) / (R : ℕ) ∧
      (J : ℝ) / (R : ℕ) ≤ Real.log ((node R J : ℝ) + 1) := by
  let t := (J : ℝ) / (R : ℕ)
  have ht : 1 < Real.exp t := Real.one_lt_exp_iff.mpr (by unfold t; positivity)
  have hg : 1 < ⌈Real.exp t⌉₊ := Nat.lt_ceil.mpr (by rw [Nat.cast_one]; exact ht)
  have hn : 0 < node R J := by change 0 < ⌈Real.exp t⌉₊ - 1; omega
  have he : node R J + 1 = ⌈Real.exp t⌉₊ := by change ⌈Real.exp t⌉₊ - 1 + 1 = _; omega
  have hl : (node R J : ℝ) < Real.exp t := Nat.lt_ceil.mp (by omega)
  have hu : Real.exp t ≤ (node R J : ℝ) + 1 := by
    rw [← Nat.cast_add_one, he]
    exact Nat.le_ceil _
  exact ⟨hn, (Real.log_lt_iff_lt_exp (by positivity)).2 hl,
    (Real.le_log_iff_exp_le (by positivity)).2 hu⟩

theorem node_mono (R : ℕ+) : Monotone (node R) := by
  intro i j hij
  unfold node
  exact Nat.sub_le_sub_right (Nat.ceil_mono (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)))) _

/-- The moment before the strict cut, for an arbitrary histogram. -/
def moment (k J : ℕ) (f : ℕ → ℕ) (upper : Bool) : ℕ :=
  ∑ i ∈ range (if upper then J else J + 1 - k), (i + (if upper then k else 0)) * f i

def part (minus : Bool) (f : Fin 7 → ℕ) : ℕ :=
  if minus then 420 * f 1 + 210 * f 3 + 140 * f 5
  else 840 * f 0 + 280 * f 2 + 168 * f 4 + 120 * f 6

def signed (row : Fin 7 → Bool → ℕ) (u : Bool) : ℤ :=
  (part false (fun m => row m u) : ℤ) - part true (fun m => row m (!u))

def natRow (R : ℕ+) (q B k a J : ℕ) (upper : Bool) : ℕ :=
  moment k J (count q B (logBin R) k a) upper

def side (R : ℕ+) (q B a J : ℕ) (u : Bool) : ℤ :=
  signed (fun m => natRow R q B (m.val + 1) a J) u

/-- The log cutoff for each individual product. -/
theorem product_bounds {R : ℕ+} {k : ℕ} (hk : 0 < k) (v : Fin k → ℕ)
    (hv : ∀ i, 0 < v i) :
    (∑ i, logBin R (v i) : ℕ) ≤ ((R : ℕ) : ℝ) * Real.log (∏ i, v i : ℕ) ∧
      ((R : ℕ) : ℝ) * Real.log (∏ i, v i : ℕ) < (∑ i, logBin R (v i) : ℕ) + (k : ℝ) := by
  have hr : 0 < ((R : ℕ) : ℝ) := by exact_mod_cast R.2
  have hl := Finset.sum_le_sum (s := univ) fun i _ =>
    (div_le_iff₀ hr).mp (logBin_bounds R (hv i)).1
  have hu := Finset.sum_lt_sum_of_nonempty (show (univ : Finset (Fin k)).Nonempty from
    ⟨⟨0, hk⟩, mem_univ _⟩) fun i _ => (lt_div_iff₀ hr).mp (logBin_bounds R (hv i)).2
  rw [Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hv i).ne'), mul_comm]
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hl hu
  simp only [Nat.cast_sum]
  exact ⟨hl, hu⟩

/-- Only the tuple identities are needed here, so the wheel and its cap
may be chosen independently of the logarithm grid. -/
theorem tuple_bounds {R : ℕ+} {q k x a L U : ℕ} (hk : 0 < k) (hx : 0 < x)
    (hl : (L : ℝ) / (R : ℕ) ≤ Real.log ((x : ℝ) + 1))
    (hu : Real.log x < (U : ℝ) / (R : ℕ))
    {A : Type*} [Fintype A] (v : A → ℕ) (hv : ∀ i, 0 < v i)
    {f : ℕ → ℕ} {mass : ℝ}
    (hc : ∀ S : Finset ℕ, ∀ w : ℕ → ℝ,
      (∑ i ∈ S, w i * (f i : ℝ)) = ∑ t : Fin k → A,
        if (∑ j, logBin R (v (t j))) ∈ S ∧ (∏ j, v (t j)) % q = a % q
        then w (∑ j, logBin R (v (t j))) else 0)
    (hm : mass = ∑ t : Fin k → A,
      if (∏ j, v (t j)) ≤ x ∧ (∏ j, v (t j)) % q = a % q
      then Real.log (∏ j, v (t j) : ℕ) else 0) :
    (moment k L f false : ℝ) ≤ ((R : ℕ) : ℝ) * mass ∧
      ((R : ℕ) : ℝ) * mass ≤ (moment k U f true : ℝ) := by
  have hr : 0 < ((R : ℕ) : ℝ) := by exact_mod_cast R.2
  have hl' := (div_le_iff₀ hr).mp hl
  have hu' := (lt_div_iff₀ hr).mp hu
  rw [mul_comm] at hl' hu'
  have transfer (t : Fin k → A) :
      let i := ∑ j, logBin R (v (t j))
      let n := ∏ j, v (t j)
      ((i : ℝ) ≤ (R : ℕ) * Real.log n ∧ (R : ℕ) * Real.log n < (i : ℝ) + k) ∧
      (i < L + 1 - k → n ≤ x) ∧ (n ≤ x → i < U) := by
    intro i n
    have hn : 0 < (n : ℝ) := by
      exact_mod_cast (Finset.prod_pos (s := univ) (fun j _ => hv (t j)))
    have h := product_bounds (R := R) hk (fun j => v (t j)) (fun j => hv (t j))
    refine ⟨h, ?_, ?_⟩
    · intro hi
      have hi' : (i : ℝ) + k ≤ L := by exact_mod_cast (show i + k ≤ L by omega)
      have hh := lt_of_lt_of_le h.2 (hi'.trans hl')
      have hm' : (n : ℝ) < (x : ℝ) + 1 :=
        (Real.log_lt_log_iff hn (by positivity)).mp ((mul_lt_mul_iff_right₀ hr).mp hh)
      exact Nat.le_of_lt_succ (by exact_mod_cast hm')
    · intro hn'
      have hh := (h.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hn
        (show (n : ℝ) ≤ x by exact_mod_cast hn')) hr.le)).trans_lt hu'
      exact_mod_cast hh
  simp only [moment, Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_add, hm, Finset.mul_sum]
  rw [hc _ (fun i => (i : ℝ)), hc _ (fun i => (i : ℝ) + k)]
  constructor <;> apply Finset.sum_le_sum <;> intro t _
  · simp only [Finset.mem_range, mul_ite, mul_zero]
    split_ifs with h h' h'
    · exact (transfer t).1.1
    · exact (h' ⟨(transfer t).2.1 h.1,h.2⟩).elim
    · have hp : 1 ≤ (∏ j, v (t j) : ℕ) := Finset.prod_pos (fun j _ => hv (t j))
      exact mul_nonneg hr.le (Real.log_nonneg (by exact_mod_cast hp))
    · rfl
  · simp only [Finset.mem_range, mul_ite, mul_zero]
    split_ifs with h h' h'
    · exact (transfer t).1.2.le
    · exact (h' ⟨(transfer t).2.2 h.1,h.2⟩).elim
    · positivity
    · rfl

/-- Use one lower and one upper moment for each of the seven orders.
The even orders have negative signs, so their endpoints must be swapped. -/
theorem seven_bounds {R : ℕ+} {row : Fin 7 → Bool → ℕ} {mass : ℕ → ℝ}
    (h : ∀ m : Fin 7, (row m false : ℝ) ≤ ((R : ℕ) : ℝ) * mass m.val ∧
      ((R : ℕ) : ℝ) * mass m.val ≤ (row m true : ℝ)) :
    let s := 840 * ((R : ℕ) : ℝ) * ∑ m ∈ range 7, (-1 : ℝ)^m / ((m : ℝ) + 1) * mass m
    (signed row false : ℝ) ≤ s ∧ s ≤ (signed row true : ℝ) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  norm_num [signed, part, Finset.sum_range_succ] at *
  constructor <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2,
    h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]

theorem row_bounds {R : ℕ+} {q B k x a J : ℕ}
    (hk : 0 < k) (hB : 1 ≤ B) (hx : 0 < x)
    (hl : Real.log x < (J : ℝ) / (R : ℕ))
    (hu : (J : ℝ) / (R : ℕ) ≤ Real.log ((x : ℝ) + 1)) :
    let mass := ∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q),
      Real.log n * (LogShort.atoms B ^ k) n
    (natRow R q B k a J false : ℝ) ≤ ((R : ℕ) : ℝ) * mass ∧
      ((R : ℕ) : ℝ) * mass ≤ (natRow R q B k a J true : ℝ) :=
  tuple_bounds (R := R) (q := q) (a := a) (f := count q B (logBin R) k a)
    hk hx hu hl (@AtomTuples.value B) AtomTuples.value_pos
    (weighted_counts q B (logBin R) k a) (AtomTuples.weighted_power_as_tuples q B k x a hB)

theorem short_bounds {R : ℕ+} {q B x a J : ℕ}
    (hB : 1 ≤ B) (hx : 0 < x)
    (hl : Real.log x < (J : ℝ) / (R : ℕ))
    (hu : (J : ℝ) / (R : ℕ) ≤ Real.log ((x : ℝ) + 1)) :
    let mass := ∑ n ∈ (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q),
      WheelCertificate.short B n
    (side R q B a J false : ℝ) ≤ 840 * ((R : ℕ) : ℝ) * mass ∧
      840 * ((R : ℕ) : ℝ) * mass ≤ (side R q B a J true : ℝ) := by
  let s := (range (x + 1)).filter (fun n => Nat.mod n q = Nat.mod a q)
  let v (m : ℕ) := ∑ n ∈ s, Real.log n * (LogShort.atoms B ^ (m + 1)) n
  have he : ∑ n ∈ s, WheelCertificate.short B n =
      ∑ m ∈ range 7, (-1 : ℝ)^m / ((m : ℝ) + 1) * v m := by
    simp only [v, WheelCertificate.short, LogShort.terms, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  change (side R q B a J false : ℝ) ≤ 840 * ((R : ℕ) : ℝ) *
      (∑ n ∈ s, WheelCertificate.short B n) ∧ 840 * ((R : ℕ) : ℝ) *
      (∑ n ∈ s, WheelCertificate.short B n) ≤ (side R q B a J true : ℝ)
  rw [he]
  exact seven_bounds (R := R) (mass := v) (row := fun m => natRow R q B (m.val + 1) a J)
    (fun m => row_bounds (Nat.succ_pos m.val) hB hx hl hu)

theorem short_bounds_node {R : ℕ+} {q B a J : ℕ} (hB : 1 ≤ B) (hJ : 0 < J) :
    let mass := ∑ n ∈ (range (node R J + 1)).filter (fun n => Nat.mod n q = Nat.mod a q),
      WheelCertificate.short B n
    (side R q B a J false : ℝ) ≤ 840 * ((R : ℕ) : ℝ) * mass ∧
      840 * ((R : ℕ) : ℝ) * mass ≤ (side R q B a J true : ℝ) := by
  obtain ⟨hx, hl, hu⟩ := node_bounds R hJ
  exact short_bounds hB hx hl hu

end QuadAP.Strict
end
