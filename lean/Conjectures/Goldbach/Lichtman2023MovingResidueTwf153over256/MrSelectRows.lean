import Conjectures.Goldbach.Lichtman2023MovingResidueTwf153over256.MrPeelDefs

/-! Select one convolution for each outer modulus before estimating quadratically. -/
noncomputable section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 FIGold
open scoped Classical
namespace MR.Peel

private theorem test_mul_le {p q : ℝ} (hp : p ≤ 1) (h : 0 ≤ q) (hq : q ≤ 1) : p*q ≤ 1 :=
  (mul_le_mul_of_nonneg_right hp h).trans (by simpa only [one_mul] using hq)

variable {ε : ℝ} {H M N Q R A K : ℕ} {x : Shell} {g j v w : ℕ → ℝ}

def candidate (H R A K : ℕ) (x : Shell) (g j v w : ℕ → ℝ) (i : ℕ × ℕ) : Right :=
  fun d r => if d = 1 ∧ r ∈ r4Rs H R then
    (divisorConvolution (aw A H x i.2 g * v) (ak K H x (i.1/i.2) j * w) r : ℂ)
  else 0

theorem candidate_conv (H R A K : ℕ) (x : Shell) (g j v w : ℕ → ℝ)
    (i : ℕ × ℕ) (r : ℕ) (hr : r ∈ r4Rs H R) :
    candidate H R A K x g j v w i 1 r =
      (divisorConvolution (aw A H x i.2 g * v) (ak K H x (i.1/i.2) j * w) r : ℂ) :=
  ite_eq_left ⟨rfl, hr⟩

theorem candidate_split (H R A K : ℕ) (x : Shell) (hg : ∀ n, |g n| ≤ 1) (hj : ∀ n, |j n| ≤ 1)
    (hv : ∀ n, |v n| ≤ 1) (hw : ∀ n, |w n| ≤ 1) (i : ℕ × ℕ) :
    Split H R A K x (candidate H R A K x g j v w i) := by
  let a := aw A H x i.2 g * v
  let b := ak K H x (i.1/i.2) j * w
  have ha (n : ℕ) (hne : a n ≠ 0) :
      PrimeSupport H n ∧ x.L.Coprime n ∧ n ∈ Ico A (2*A) := by
    by_contra h
    exact hne (by simp only [a, Pi.mul_apply, aw, ite_eq_right h, zero_mul])
  have hb (n : ℕ) (hne : b n ≠ 0) :
      PrimeSupport H n ∧ x.L.Coprime n ∧ n ∈ Ico K (2*K) ∧ Squarefree n := by
    by_contra h
    exact hne (by simp only [b, Pi.mul_apply, ak, ite_eq_right h, zero_mul])
  have hsizea (n : ℕ) : |a n| ≤ (n.divisors.card : ℝ)^0 := by
    rw [pow_zero]
    by_cases hn : a n = 0
    · simp [hn]
    simp only [a, Pi.mul_apply, aw, ite_eq_left (ha _ hn), abs_mul]
    exact test_mul_le (hg _) (abs_nonneg _) (hv _)
  have hsizeb (n : ℕ) : |b n| ≤ (n.divisors.card : ℝ)^0 := by
    rw [pow_zero]
    by_cases hn : b n = 0
    · simp [hn]
    simp only [b, Pi.mul_apply, ak, ite_eq_left (hb _ hn), abs_mul]
    exact test_mul_le (hj _) (abs_nonneg _) (hw _)
  let z : BB.Rates.Shape H 0 R A K (candidate H R A K x g j v w i) :=
    ⟨a, b, hsizea, hsizeb, fun n hn => (ha n hn).1, fun n hn => (hb n hn).1,
     fun n hn => mem_Ico.mp (ha n hn).2.2, fun n hn => mem_Ico.mp (hb n hn).2.2.1,
     candidate_conv H R A K x g j v w i⟩
  exact ⟨z, fun n hn => (hb n hn).2.2.2, fun n hn => (hb n hn).2.1,
    fun n hn => (ha n hn).2.1⟩

private theorem split_size {ell : Right} (h : Split H R A K x ell)
    (r : ℕ) (hr : r ∈ r4Rs H R) : ‖ell 1 r‖ ≤ (r.divisors.card : ℝ) := by
  obtain ⟨y, _, _, _⟩ := h
  rw [y.conv r hr, Complex.norm_real, Real.norm_eq_abs, divisorConvolution]
  calc
    _ ≤ ∑ n ∈ r.divisors, (1:ℝ) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => by
        rw [abs_mul]
        exact test_mul_le (by simpa only [pow_zero] using y.c n) (abs_nonneg _)
          (by simpa only [pow_zero] using y.d (r/n)))
    _ = _ := by simp

private theorem split_unit {ell : Right} (h : Split H R A K x ell)
    (r : ℕ) (hr : r ∈ r4Rs H R) (hne : ell 1 r ≠ 0) : x.L.Coprime r := by
  obtain ⟨y, _, hb, ha⟩ := h
  have hc : divisorConvolution y.a y.b r ≠ 0 := by
    intro hzero
    exact hne (by rw [y.conv r hr, hzero, Complex.ofReal_zero])
  obtain ⟨n, hn, hne'⟩ := exists_ne_zero_of_sum_ne_zero (show
    (∑ n ∈ r.divisors, y.a n * y.b (r / n)) ≠ 0 from hc)
  have h1 := ha n (left_ne_zero_of_mul hne')
  have h2 := hb (r/n) (right_ne_zero_of_mul hne')
  simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hn)] using h1.mul_right h2

theorem qr_small (hs : Site ε H x) (hp : Params ε H M N Q R A K) : Q ≤ H ∧ R ≤ H := by
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by have := hs.big; omega)
  have hqr : Q*R ≤ H := by
    exact_mod_cast hp.total.trans (Real.rpow_le_self_of_one_le hH (by norm_num))
  exact ⟨(Nat.le_mul_of_pos_right _ hp.fit.rp).trans hqr,
    (Nat.le_mul_of_pos_left _ hp.fit.qp).trans hqr⟩

private theorem small_unit (hs : Site ε H x) {n : ℕ} (h : 0 < n) (h' : n ≤ 2*H)
    (hL : x.L.Coprime n) : x.J.Coprime n := by
  have hH : 8 ≤ H := hs.big
  have hh : 2*H ≤ H^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  exact (hs.unit n h (h'.trans (hh.trans (Nat.pow_le_pow_right (by omega) (by decide))))).mpr hL

private theorem candidate_family (hs : Site ε H x) (hp : Params ε H M N Q R A K)
    (hg : ∀ n, |g n| ≤ 1) (hj : ∀ n, |j n| ≤ 1)
    (hv : ∀ n, |v n| ≤ 1) (hw : ∀ n, |w n| ≤ 1) (pick : ℕ → ℕ × ℕ) :
    Family H Q R x (bs Q x) (fun b => candidate H R A K x g j v w (pick b)) := by
  have hc := candidate_split H R A K x hg hj hv hw
  obtain ⟨hq, hr⟩ := qr_small hs hp
  constructor
  · exact fun _ hb => (mem_filter.mp hb).1
  · intro b hb
    obtain ⟨hb', hbu⟩ := mem_filter.mp hb
    obtain ⟨h1,h2⟩ := mem_Ico.mp hb'
    exact small_unit hs (hp.fit.qp.trans_le h1) (by omega) hbu
  · intro b _ d r hne
    have hm : d = 1 ∧ r ∈ r4Rs H R := by
      by_contra h
      exact hne (by simp only [candidate, ite_eq_right h])
    obtain ⟨rfl,hm⟩ := hm
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hm).1).1
    exact small_unit hs (hp.fit.rp.trans_le h1) (by omega) (split_unit (hc (pick b)) r hm hne)
  · exact fun b _ => split_size (hc (pick b))

private def choices (H : ℕ) :=
  (Icc 1 ⌊r3Y H⌋₊) ×ˢ (Icc 1 ⌊r3Y H⌋₊)

private theorem choices_size (hH : 1 ≤ (H:ℝ)) :
    ((choices H).card : ℝ) ≤ (H:ℝ)^(0.000002:ℝ) := by
  have hy : 0 ≤ r3Y H := by unfold r3Y; positivity
  have h : r3Y H * r3Y H = (H:ℝ)^(0.000002:ℝ) := by
    unfold r3Y
    rw [← Real.rpow_add (zero_lt_one.trans_le hH)]
    norm_num
  simp only [choices, card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
  exact (mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.floor_le hy)).trans_eq h

private theorem choices_mem {b d s : ℕ} (hd : d ∈ ds H b) (hs : s ∈ d.divisors) :
    (d,s) ∈ choices H := by
  obtain ⟨hd',hsize,_⟩ := mem_filter.mp hd
  have h := Nat.le_floor hsize
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd', h⟩,
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hs, (Nat.divisor_le hs).trans h⟩⟩

def mass (H R b : ℕ) (P : ℕ → ℝ) (ell : Right) :=
  ∑ r ∈ r4Rs H R, ell 1 r * (P (b*r) : ℂ)

private theorem row_bound (H b : ℕ) (c : ℕ → ℂ) (hc : ∀ d, ‖c d‖ ≤ 1)
    (F : ℕ × ℕ → ℂ) (i : ℕ × ℕ) (hmax : ∀ t ∈ choices H, ‖F t‖ ≤ ‖F i‖) :
    ‖∑ d ∈ ds H b, ∑ s ∈ d.divisors, c d * F (d,s)‖ ≤
      (b.divisors.card : ℝ)^2 * ‖F i‖ := by
  have hrow (d : ℕ) (hd : d ∈ ds H b) :
      ‖∑ s ∈ d.divisors, c d * F (d,s)‖ ≤ (b.divisors.card : ℝ) * ‖F i‖ := by
    have hd' := Nat.mem_divisors.mp (mem_filter.mp hd).1
    have hdle : (d.divisors.card : ℝ) ≤ b.divisors.card := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hd'.2 hd'.1)
    calc
      _ ≤ ∑ _s ∈ d.divisors, ‖F i‖ := (norm_sum_le _ _).trans (sum_le_sum fun s hs => by
        rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right (hc d) (norm_nonneg _)).trans ?_
        rw [one_mul]
        exact hmax _ (choices_mem hd hs))
      _ = (d.divisors.card : ℝ) * ‖F i‖ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hdle (norm_nonneg _)
  have hcard : ((ds H b).card : ℝ) ≤ b.divisors.card := by
    exact_mod_cast card_filter_le b.divisors (fun d => (d:ℝ) ≤ r3Y H ∧
      smoothMask (r3Primes H : Set ℕ) d = 1)
  calc
    _ ≤ ∑ _d ∈ ds H b, (b.divisors.card : ℝ) * ‖F i‖ :=
      (norm_sum_le _ _).trans (sum_le_sum hrow)
    _ = ((ds H b).card : ℝ) * ((b.divisors.card : ℝ) * ‖F i‖) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)

theorem select_rows (hs : Site ε H x) (hp : Params ε H M N Q R A K)
    {f : ℕ → ℝ} {u : ℕ → ℂ} (hf : ∀ n, |f n| ≤ 1)
    (hg : ∀ n, |g n| ≤ 1) (hj : ∀ n, |j n| ≤ 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hv : ∀ n, |v n| ≤ 1) (hw : ∀ n, |w n| ≤ 1) (P : ℕ → ℝ) {C : ℝ}
    (hcost : ∀ (S : Finset ℕ) (z : Rows), Family H Q R x S z →
      Selected H R A K x S z → cellCost H R S z P ≤ C) :
    ‖∑ b ∈ bs Q x, ∑ d ∈ ds H b, ∑ s ∈ d.divisors,
      (f (b/d) : ℂ) * u b * mass H R b P (candidate H R A K x g j v w (d,s))‖ ≤ C := by
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (show 1 ≤ H by have := hs.big; omega)
  have hne : (choices H).Nonempty := by
    have h1 : 1 ≤ ⌊r3Y H⌋₊ := Nat.le_floor (by
      rw [Nat.cast_one]
      exact Real.one_le_rpow hH (by norm_num))
    have hmem := mem_Icc.mpr (And.intro le_rfl h1)
    exact ⟨(1,1), mem_product.mpr ⟨hmem, hmem⟩⟩
  let z := candidate H R A K x g j v w
  let F (b : ℕ) (i : ℕ × ℕ) := mass H R b P (z i)
  have hm (b : ℕ) := exists_max_image (choices H) (fun i => ‖F b i‖) hne
  choose pick hpick hmax using hm
  have hsel : Selected H R A K x (bs Q x) (fun b => z (pick b)) :=
    ⟨choices H, pick, z, choices_size hH, fun b _ => hpick b, fun _ _ => rfl,
      fun i _ => candidate_split H R A K x hg hj hv hw i⟩
  refine (norm_sum_le _ _).trans (le_trans ?_
    (hcost _ _ (candidate_family hs hp hg hj hv hw pick) hsel))
  apply sum_le_sum
  intro b _
  refine row_bound H b (fun d => (f (b/d) : ℂ) * u b) ?_ (F b) (pick b) (hmax b)
  intro d
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact test_mul_le (hf _) (norm_nonneg _) (hu _)

end MR.Peel
end
