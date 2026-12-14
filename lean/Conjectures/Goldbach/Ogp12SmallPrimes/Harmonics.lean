import Conjectures.Goldbach.Ogp12SmallPrimes.Waves

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (tau center shiftedCenter rowShift angleTerm angleTerm_variation sawBand sawAmp sawAmp_bound fejerBand fejerAmp fejerAmp_bound fourierCost phase_move rangeCost)
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
open Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
noncomputable section

def seriesCost (q T m Y : ℕ) (L : ℝ) := 4 * packetCost q T (2 * m) Y * fourierCost q T Y L

lemma packetCost_sq {q T m Y : ℕ} {A : ℝ} (ha : 1 ≤ A) (hm : (m : ℝ) * Y ≤ 2 * A * q * T) :
    packetCost q T (2 * m) Y ^ 2 ≤ 12000 * A ^ 2 * q ^ 3 * T ^ 3 * tau q ^ 2 := by
  have ha0 : 0 < A := by linarith
  have hm' : ((2 * m : ℕ) : ℝ) * Y ≤ 4 * A * q * T := by push_cast; linarith
  have hh : 4 * (q : ℝ) * T + 4 * Real.pi * (((2 * m : ℕ) : ℝ) * Y) ≤ 68 * A * q * T := by
    have h1 := mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 4 * Real.pi)
    have h2 := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (by positivity : 0 ≤ A * q * T)
    have h3 := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (q : ℝ) * T)
    linarith only [h1, h2, h3]
  have h2 : 2 * (q : ℝ) * ((2 * m : ℕ) : ℝ) * Y ≤ 8 * A * q ^ 2 * T := by
    linarith only [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
  rw [packetCost, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hh (mul_le_mul_of_nonneg_right h2 (sq_nonneg (tau q)))
    (by positivity) (by positivity)) (by positivity : 0 ≤ 20 * (T : ℝ))).trans ?_
  linarith only [show 0 ≤ A ^ 2 * q ^ 3 * T ^ 3 * tau q ^ 2 by positivity]

lemma seriesCost_bound {q T m Y : ℕ} (hq : 0 < q) (ht : 0 < T) {L A : ℝ} (hl : 0 ≤ L) (ha : 1 ≤ A)
    (hm : (m : ℝ) * Y ≤ 2 * A * q * T) (hpow : (q : ℝ) ^ 3 * T * A ^ 4 ≤ (Y : ℝ) ^ 2) :
    seriesCost q T m Y L ≤ 10000 * rangeCost q Y A L := by
  have htau : 0 ≤ tau q := by unfold tau; positivity
  have ha0 : 0 < A := by linarith
  have he : packetCost q T (2 * m) Y * A ≤ 125 * T * tau q * Y := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_right (packetCost_sq ha hm) (sq_nonneg A)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (T : ℝ) ^ 2 * tau q ^ 2),
      show (0 : ℝ) ≤ (T : ℝ) ^ 2 * tau q ^ 2 * Y ^ 2 by positivity]
  rw [seriesCost, fourierCost, rangeCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L * Y)]

variable {β color : ℕ}

def rowFunctional (β q c : ℕ) (P : Finset ℕ) (f : ℕ → ℕ → ℝ) :=
  ∑ n ∈ P, ∑ v ∈ conicSection β q c n, Real.log n * f n v

lemma angleTerm_eq (q c : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) (z : ℝ)
    (A : Finset ℤ) (a : ℤ → ℂ) (u : ℂ) :
    signedPacket β q c P p A (angleTerm q t z a u) =
      ∑ n ∈ P, ∑ v ∈ conicSection β q c n, (Real.log n : ℂ) *
        ∑ h ∈ A, a h * (ePhase (h * (shiftedCenter q p t n v + z)) - u * ePhase (h * center q p n v)) := by
  rw [signedPacket, sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [angleTerm, shiftedCenter, add_assoc, mul_add (h : ℝ) (center q p n v), ePhase_add]
  ring

def smoothPacket (β q c m : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) := rowFunctional β q c P
  fun n v => sawSmooth m (shiftedCenter q p t n v) - sawSmooth m (center q p n v)

def fejerPacket (β q c m : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) (z : ℝ) := rowFunctional β q c P
  fun n v => (fejerK m (shiftedCenter q p t n v + z) - 1) / m

lemma smoothPacket_eq (q c : ℕ) {m : ℕ} (hm : 0 < m) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) :
    (smoothPacket β q c m P p t : ℂ) = signedPacket β q c P p (sawBand m) (angleTerm q t 0 (sawAmp m) 1) := by
  rw [angleTerm_eq, smoothPacket, rowFunctional]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sub, sawSmooth_eq_fourier hm,
    sawBand, sawAmp, add_zero, one_mul, mul_sub, sum_sub_distrib]

lemma fejerPacket_eq (q c : ℕ) {m : ℕ} (hm : 0 < m) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) (z : ℝ) :
    (fejerPacket β q c m P p t z : ℂ) = signedPacket β q c P p (fejerBand m) (angleTerm q t z (fejerAmp m) 0) := by
  rw [angleTerm_eq, fejerPacket, rowFunctional]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one, zero_mul, sub_zero]
  refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => congrArg ((Real.log n : ℂ) * ·) ?_
  have h0 : (0 : ℤ) ∈ Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) := mem_Icc.mpr (by omega)
  rw [fejerK_eq_fourier hm, ← add_sum_erase _ _ h0]
  simp only [Int.cast_zero, abs_zero, zero_div, sub_zero, Complex.ofReal_one, zero_mul,
    ePhase_zero, one_mul, add_sub_cancel_left, sum_div, fejerBand]
  refine sum_congr rfl fun h _ => ?_
  rw [fejerAmp, Complex.ofReal_div, Complex.ofReal_natCast]; ring

theorem smoothPacket_bound {q c T m Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) :
    (∑ p ∈ S, |smoothPacket β q c m P p t|) ≤ seriesCost q T m Y L := by
  have ha : ∀ h ∈ sawBand m, h ≠ 0 ∧ h.natAbs ≤ 2 * m := by
    intro h hh
    obtain ⟨hi, h0⟩ := mem_filter.mp hh
    exact ⟨h0, by have := mem_Icc.mp hi; omega⟩
  simp_rw [← Real.norm_eq_abs, ← Complex.norm_real, smoothPacket_eq (β := β) q c hm]
  refine signed_variation hq ht hs (by omega) hy hc hp ha (by unfold fourierCost; positivity) ?_ ?_
  · intro h hh n hn
    rw [angleTerm, add_zero, ← ePhase_zero, ← mul_zero (h : ℝ), ← mul_one (fourierCost q T Y L)]
    apply phase_move hq ht hl (hlog n hn) (sawAmp_bound hm (ha h hh).1) zero_le_one
    rw [sub_zero, rowShift, abs_div, abs_of_nonneg (by positivity : 0 ≤ q * (T : ℝ)), mul_one]
    exact div_le_div_of_nonneg_right (htn n hn) (by positivity)
  · intro d hd h hh n hn
    exact angleTerm_variation hq ht hl (hlog n hn) (sawAmp_bound hm (ha h hh).1) (htn n hn)
      _ _ (mem_Ico.mp hd).1

theorem fejerPacket_bound {q c T m Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    (hmy : (q : ℝ) * T ≤ (m : ℝ) * Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) (z : ℝ) :
    (∑ p ∈ S, |fejerPacket β q c m P p t z|) ≤ seriesCost q T m Y L := by
  have ha : ∀ h ∈ fejerBand m, h ≠ 0 ∧ h.natAbs ≤ 2 * m := by
    intro h hh
    obtain ⟨h0, hi⟩ := mem_erase.mp hh
    exact ⟨h0, by have := mem_Icc.mp hi; omega⟩
  simp_rw [← Real.norm_eq_abs, ← Complex.norm_real, fejerPacket_eq (β := β) q c hm]
  refine signed_variation hq ht hs (by omega) hy hc hp ha (by unfold fourierCost; positivity) ?_ ?_
  · intro h hh n hn
    rw [angleTerm, sub_zero, norm_mul, norm_ePhase, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hlog n hn) (fejerAmp_bound hm hh).1 (norm_nonneg _) hl).trans ?_
    unfold fourierCost
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hmy hl, mul_nonneg hl (by positivity : 0 ≤ (m : ℝ) * Y)]
  · intro d hd h hh n hn
    exact angleTerm_variation hq ht hl (hlog n hn) (fejerAmp_bound hm hh).2 (htn n hn)
      _ _ (mem_Ico.mp hd).1

def sawRow (β q c : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) :=
  rowFunctional β q c P fun n v => saw (shiftedCenter q p t n v)

def smoothRow (β q c m : ℕ) (P : Finset ℕ) (p : ℕ × ℕ) (t : ℕ → ℝ) :=
  rowFunctional β q c P fun n v => sawSmooth m (shiftedCenter q p t n v)

lemma rowFunctional_bound {q c Y : ℕ} (hq : 0 < q) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n ≤ Y) {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {f : ℕ → ℕ → ℝ} (hf : ∀ n ∈ P, ∀ v ∈ conicSection β q c n, |f n v| ≤ 1) :
    |rowFunctional β q c P f| ≤ 2 * Y * tau q * L := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (conicSection_sum (β := β) hq hy hc hp) hl))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf n hn v hv)).trans (hlog n hn)

lemma sawRow_trivial {q c Y : ℕ} (hq : 0 < q) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n ≤ Y) {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    (p : ℕ × ℕ) (t : ℕ → ℝ) : |sawRow β q c P p t| ≤ 2 * Y * tau q * L := by
  refine rowFunctional_bound (β := β) hq hy hc hp hl hlog ?_
  intro n _ v _
  generalize shiftedCenter q p t n v = x
  rw [saw, abs_le]
  constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]

lemma sawRow_error {q c m Y : ℕ} (hq : 0 < q) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    (p : ℕ × ℕ) (t : ℕ → ℝ) :
    |sawRow β q c P p t - smoothRow β q c m P p t| ≤ 150 *
      (|fejerPacket β q c m P p t 0| + |fejerPacket β q c m P p t (1 / (2 * m))| +
        2 * (2 * Y * tau q * L) / m) := by
  let R := rowFunctional β q c P
  let x := shiftedCenter q p t
  let u := 1 / (2 * (m : ℝ))
  have he : R (fun n v => twoShiftFejer m (x n v)) = fejerPacket β q c m P p t 0 +
      fejerPacket β q c m P p t u + 2 * R (fun _ _ => 1) / m := by
    unfold R fejerPacket rowFunctional
    simp only [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => ?_
    rw [twoShiftFejer, add_zero]
    unfold x u; ring
  have hπ : 9 * Real.pi ^ 2 ≤ 150 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  refine le_trans (b := 150 * R (fun n v => twoShiftFejer m (x n v))) ?_ ?_
  · unfold sawRow smoothRow R rowFunctional
    simp only [← sum_sub_distrib, mul_sum, ← mul_sub]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_))
    have hnn := Real.log_nonneg (Nat.one_le_cast.mpr (hp n hn).1.pos)
    rw [abs_mul, abs_of_nonneg hnn, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((saw_sub_sawSmooth_le hm _).trans
      (mul_le_mul_of_nonneg_right hπ (twoShiftFejer_nonneg _ _))) hnn
  · rw [he]
    have hh := rowFunctional_bound (β := β) hq hy hc (fun n hn => (hp n hn).2.2) hl hlog
      (f := fun _ _ => 1) (by simp)
    have h1 : R (fun _ _ => 1) ≤ 2 * Y * tau q * L := (le_abs_self _).trans hh
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_abs_self _) (le_abs_self _))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity))) (by norm_num)

lemma sawRow_deviation {q c T m Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    (hmy : (q : ℝ) * T ≤ (m : ℝ) * Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) :
    (∑ p ∈ S, |sawRow β q c P p t - smoothRow β q c m P p (fun _ => 0)|) ≤
      301 * seriesCost q T m Y L + 600 * S.card * Y * tau q * L / m := by
  have he (p : ℕ × ℕ) : smoothRow β q c m P p t - smoothRow β q c m P p (fun _ => 0) =
      smoothPacket β q c m P p t := by
    simp only [smoothRow, smoothPacket, rowFunctional, mul_sub, sum_sub_distrib, shiftedCenter,
      rowShift, zero_div, add_zero]
  have h1 := smoothPacket_bound hq ht hs hm hy hc hp hl hlog htn
  have h2 := fejerPacket_bound hq ht hs hm hy hc hmy hp hl hlog htn
  refine (sum_le_sum fun p _ => (abs_sub_le _ (smoothRow β q c m P p t) _).trans
    (add_le_add (sawRow_error (β := β) hq hm hy hc hp hl hlog p t) (le_of_eq (congrArg abs (he p))))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h2 0)
    (h2 (1 / (2 * m)))) le_rfl) (by norm_num : (0 : ℝ) ≤ 150)) h1).trans_eq ?_
  ring

def rowError (β q c : ℕ) (P : Finset ℕ) (t u : ℕ → ℝ) (p : ℕ × ℕ) :=
  |sawRow β q c P p t - sawRow β q c P p u|

theorem rowError_block {q c T m Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hm : 0 < m) (hy : q ≤ Y) (hc : c.Coprime q)
    (hmy : (q : ℝ) * T ≤ (m : ℝ) * Y)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 2 * m < n ∧ n ≤ Y)
    {L : ℝ} (hl : 0 ≤ L) (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t u : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) (hun : ∀ n ∈ P, |u n| ≤ 2 * Y) :
    (∑ p ∈ S, rowError β q c P t u p) ≤ 602 * seriesCost q T m Y L +
      1200 * S.card * Y * tau q * L / m := by
  have h1 := sawRow_deviation hq ht hs hm hy hc hmy hp hl hlog htn
  have h2 := sawRow_deviation hq ht hs hm hy hc hmy hp hl hlog hun
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [rowError, abs_sub_comm (sawRow β q c P p u) (smoothRow β _ _ _ _ _ _)]
  exact abs_sub_le _ _ _

lemma dyadic_cover {q D : ℕ} (_hD : 0 < D) {S : Finset (ℕ × ℕ)}
    (hs : ∀ p ∈ S, p.1 ∈ Icc 1 D ∧ p.2 < p.1 ∧ p.1 ∣ β * (q * p.2) ^ 2 + 1 ∧ p.1 % β = color)
    (f : ℕ × ℕ → ℝ) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ T : ℕ, 0 < T → T ≤ D → ∀ R ⊆ S, RootBlock β color T q R → ∑ p ∈ R, f p ≤ B) :
    ∑ p ∈ S, f p ≤ ((Nat.log 2 D : ℝ) + 1) * B := by
  have hi (j : ℕ) (R : Finset (ℕ × ℕ)) (hr : R ⊆ S) (ht : ∀ p ∈ R, p.1 < 2 ^ j) :
      ∑ p ∈ R, f p ≤ j * B := by
    induction j generalizing R with
    | zero =>
      have he : R = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp =>
        (ht p hp).not_ge (by simpa using (mem_Icc.mp (hs p (hr hp)).1).1))
      simp [he]
    | succ j ih =>
      rw [← sum_filter_add_sum_filter_not R (fun p => p.1 < 2 ^ j), Nat.cast_succ, add_mul, one_mul]
      refine add_le_add (ih _ (Subset.trans (filter_subset _ _) hr) fun p hp => (mem_filter.mp hp).2) ?_
      rcases le_or_gt (2 ^ j) D with hle | hgt
      · refine h _ (by positivity) hle _ (Subset.trans (filter_subset _ _) hr) ?_
        intro p hp
        obtain ⟨hp, hn⟩ := mem_filter.mp hp
        refine ⟨mem_Icc.mpr ⟨le_of_not_gt hn, ?_⟩, (hs p (hr hp)).2⟩
        simpa only [pow_succ'] using (ht p hp).le
      · refine le_trans (le_of_eq (sum_eq_zero fun p hp => ?_)) hb
        obtain ⟨hp, hn⟩ := mem_filter.mp hp
        exact (hn ((mem_Icc.mp (hs p (hr hp)).1).2.trans_lt hgt)).elim
  simpa using hi (Nat.log 2 D + 1) S Subset.rfl (fun p hp =>
    (mem_Icc.mp (hs p hp).1).2.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D))

set_option maxHeartbeats 500000 in
lemma range_block {q c T Y : ℕ} (hq : 0 < q) (ht : 0 < T)
    [NeZero β] {S : Finset (ℕ × ℕ)} (hs : RootBlock β color T q S) (hy : q ≤ Y) (hc : c.Coprime q)
    {A L : ℝ} (ha : 1 ≤ A) (hl : 0 ≤ L) (hpow : (q : ℝ) ^ 3 * T * A ^ 4 ≤ (Y : ℝ) ^ 2)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * T < (n : ℝ) * Y ∧ n ≤ Y)
    (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t u : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) (hun : ∀ n ∈ P, |u n| ≤ 2 * Y) :
    (∑ p ∈ S, rowError β q c P t u p) ≤ 6100000 * rangeCost q Y A L := by
  have ha0 : 0 < A := by linarith
  have htau : 0 ≤ tau q := by unfold tau; positivity
  have hy0 := hq.trans_le hy
  have hy' : 0 < (Y : ℝ) := Nat.cast_pos.mpr hy0
  have hnn : 0 ≤ rangeCost q Y A L := by unfold rangeCost; positivity
  have hcard := hs.card ht
  rcases le_total (A * q * T) (Y : ℝ) with hsmall | hbig
  · have hh := sawRow_trivial (β := β) hq hy hc (fun n hn => (hp n hn).2.2) hl hlog
    refine (sum_le_sum fun p _ => (abs_sub _ _).trans (add_le_add (hh p t) (hh p u))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
      (le_trans (b := 80 * rangeCost q Y A L) ?_ (mul_le_mul_of_nonneg_right (by norm_num) hnn))
    unfold rangeCost; field_simp
    linarith only [mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ tau q * L)]
  let m := ⌈A * q * T / Y⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hml : A * q * T ≤ (m : ℝ) * Y := (div_le_iff₀ hy').mp (Nat.le_ceil _)
  have hmu : (m : ℝ) * Y ≤ 2 * A * q * T := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ A * q * T / Y)
    have hh := mul_le_mul_of_nonneg_right h.le hy'.le
    rw [add_mul, div_mul_cancel₀ _ hy'.ne'] at hh
    unfold m; linarith only [hh, hbig]
  have hqT : (q : ℝ) * T ≤ m * (Y : ℝ) := le_trans (by
    linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (q : ℝ) * T)]) hml
  have hp' (n : ℕ) (hn : n ∈ P) : n.Prime ∧ 2 * m < n ∧ n ≤ Y := by
    obtain ⟨hn, he, hle⟩ := hp n hn
    refine ⟨hn, Nat.cast_lt (α := ℝ) |>.mp ?_, hle⟩
    push_cast; apply lt_of_mul_lt_mul_right _ hy'.le; linarith only [he, hmu]
  refine (rowError_block hq ht hs hm hy hc hqT hp' hl hlog htn hun).trans ?_
  have he : 1200 * S.card * Y * tau q * L / m ≤ 24000 * rangeCost q Y A L := by
    unfold rangeCost; field_simp
    linarith only [mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ q * A * tau q * L),
      mul_le_mul_of_nonneg_right hml (by positivity : 0 ≤ tau q * L)]
  linarith only [seriesCost_bound hq ht hl ha hmu hpow, he, hnn]

theorem rowError_total [NeZero β] {q c D Y : ℕ} (hq : 0 < q) (hD : 0 < D) {S : Finset (ℕ × ℕ)}
    (hs : ∀ p ∈ S, p.1 ∈ Icc 1 D ∧ p.2 < p.1 ∧ p.1 ∣ β * (q * p.2) ^ 2 + 1 ∧ p.1 % β = color)
    (hy : q ≤ Y) (hc : c.Coprime q)
    {A L : ℝ} (ha : 1 ≤ A) (hl : 0 ≤ L) (hpow : (q : ℝ) ^ 3 * D * A ^ 4 ≤ (Y : ℝ) ^ 2)
    {P : Finset ℕ} (hp : ∀ n ∈ P, n.Prime ∧ 4 * A * q * D < (n : ℝ) * Y ∧ n ≤ Y)
    (hlog : ∀ n ∈ P, |Real.log n| ≤ L)
    {t u : ℕ → ℝ} (htn : ∀ n ∈ P, |t n| ≤ 2 * Y) (hun : ∀ n ∈ P, |u n| ≤ 2 * Y) :
    (∑ p ∈ S, rowError β q c P t u p) ≤ ((Nat.log 2 D : ℝ) + 1) *
      (6100000 * rangeCost q Y A L) := by
  have ha0 : 0 < A := by linarith
  apply dyadic_cover hD hs _ (by unfold rangeCost tau; positivity)
  intro T ht htd R _ hr
  refine range_block hq ht hr hy hc ha hl (le_trans (by gcongr) hpow) ?_ hlog htn hun
  intro n hn
  obtain ⟨hp, hlt, hle⟩ := hp n hn
  exact ⟨hp, lt_of_le_of_lt (by gcongr) hlt, hle⟩

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
