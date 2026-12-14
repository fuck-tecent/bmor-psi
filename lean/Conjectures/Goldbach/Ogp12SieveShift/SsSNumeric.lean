import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLinearSieve

namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open GaussianChen Finset
noncomputable section

/- Integer polynomial certificates on the centered coordinate [-1,1]. -/
def ssEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, x => (a : ℝ) + x * ssEval l x

def ssSum : List ℤ → List ℤ → List ℤ
  | [], l => l
  | l, [] => l
  | a :: l, b :: r => (a + b) :: ssSum l r

def ssMul (a b : ℤ) (l : List ℤ) :=
  ssSum (l.map (a * ·)) (0 :: l.map (b * ·))

def ssSubP (l r : List ℤ) := ssSum l (r.map (-1 * ·))

def ssDer : List ℤ → List ℤ
  | [] => []
  | _ :: l => ssSum l (0 :: ssDer l)

def ssAbs : List ℤ → ℤ
  | [] => 0
  | a :: l => |a| + ssAbs l

def ssAt (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: l => a + x * ssAt x l

lemma ss_eval_sum (l r : List ℤ) (x : ℝ) :
    ssEval (ssSum l r) x = ssEval l x + ssEval r x := by
  induction l generalizing r with
  | nil => simp [ssSum, ssEval]
  | cons a l ih =>
    cases r with
    | nil => simp [ssSum, ssEval]
    | cons b r =>
      simp only [ssSum, ssEval, ih, Int.cast_add]
      ring

lemma ss_eval_map (l : List ℤ) (a : ℤ) (x : ℝ) :
    ssEval (l.map (a * ·)) x = a * ssEval l x := by
  induction l with
  | nil => simp [ssEval]
  | cons b r ih =>
    simp only [List.map_cons, ssEval, ih, Int.cast_mul]
    ring

lemma ss_eval_mul (l : List ℤ) (a b : ℤ) (x : ℝ) :
    ssEval (ssMul a b l) x = (a + b * x) * ssEval l x := by
  simp only [ssMul, ss_eval_sum, ssEval, ss_eval_map, Int.cast_zero]
  ring

lemma ss_eval_sub (l r : List ℤ) (x : ℝ) :
    ssEval (ssSubP l r) x = ssEval l x - ssEval r x := by
  rw [ssSubP, ss_eval_sum, ss_eval_map]
  simp [sub_eq_add_neg]

lemma ss_eval_at (l : List ℤ) (x : ℤ) :
    ssEval l x = ssAt x l := by
  induction l <;> simp_all [ssEval, ssAt]

lemma ss_eval_abs (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |ssEval l x| ≤ (ssAbs l : ℝ) := by
  induction l with
  | nil => simp [ssEval, ssAbs]
  | cons a l ih =>
    rw [ssEval, ssAbs, Int.cast_add, Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add le_rfl ((mul_le_of_le_one_left (abs_nonneg _) hx).trans ih)

lemma ss_eval_der (l : List ℤ) (x : ℝ) :
    HasDerivAt (ssEval l) (ssEval (ssDer l) x) x := by
  induction l with
  | nil => exact hasDerivAt_const x 0
  | cons a l ih =>
    rw [ssDer, ss_eval_sum, ssEval, Int.cast_zero, zero_add]
    have h := ((hasDerivAt_id' x).mul ih).const_add (a : ℝ)
    rw [one_mul] at h
    exact h

lemma ss_eval_cont (l : List ℤ) : Continuous (ssEval l) :=
  continuous_iff_continuousAt.2 fun x => (ss_eval_der l x).continuousAt


def ssJ (U : ℝ → ℝ) (s : ℝ) := 5000000000 * buchstabLimit * (s * U s)

def ssApprox (k E : ℤ) (U : ℝ → ℝ) (P : List ℤ) : Prop :=
  ∀ s : ℝ, (k : ℝ) ≤ s → s ≤ k + 1 →
    |ssJ U s - ssEval P (2*(s-k)-1)| ≤ E

lemma ss_inc {k s E B : ℝ} (f g : ℝ → ℝ) (hk : k ≤ s) (hs : s ≤ k+1)
    (hc : ContinuousOn f (Set.Icc k s)) (he : |f k| ≤ E)
    (hd : ∀ x ∈ Set.Ioo k s, HasDerivAt f (g x) x ∧ |g x| ≤ B) :
    |f s| ≤ E + max B 0 := by
  rcases eq_or_lt_of_le hk with h | h
  · rw [← h]
    exact he.trans (le_add_of_nonneg_right (le_max_right _ _))
  obtain ⟨x,hx,hg⟩ := exists_hasDerivAt_eq_slope f g h hc (fun x hx => (hd x hx).1)
  have hm := (eq_div_iff (sub_pos.mpr h).ne').mp hg
  have hu : |f s - f k| ≤ B := by
    rw [← hm, abs_mul, abs_of_pos (sub_pos.mpr h)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hs])).trans (hd x hx).2
  calc
    |f s| = |f k + (f s - f k)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add he (hu.trans (le_max_left _ _)))

lemma ss_step {U V : ℝ → ℝ} (hc : ContinuousOn U (Set.Ici 1))
    (hd : ∀ {s : ℝ}, 2 < s → HasDerivAt U ((V (s-1)-U s)/s) s)
    {k E : ℤ} {P Q : List ℤ} (hk : 2 ≤ k)
    (hu : ssApprox (k-1) E U P) (hv : ssApprox (k-1) E V Q)
    (A : List ℤ) (he : ssAt 1 P = ssAt (-1) A)
    (hb : ssAbs (ssSubP (ssMul (2*k-1) 1 (ssDer A)) Q) ≤ 3000) :
    ssApprox k (2*E+3000) U A := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  let t (s : ℝ) := 2*(s-k)-1
  let f (s : ℝ) := ssJ U s - ssEval A (t s)
  let g (s : ℝ) := 5000000000 * buchstabLimit * V (s-1) - ssEval (ssDer A) (t s) * 2
  have ht : ∀ s : ℝ, HasDerivAt t 2 s := by
    intro s
    simpa only [mul_one] using (((hasDerivAt_id' s).sub_const (k : ℝ)).const_mul 2).sub_const 1
  have h0 : |f k| ≤ E := by
    have h0 := hu k (by push_cast; linarith) (by push_cast; linarith)
    rw [show 2*((k:ℝ)-(↑(k-1:ℤ)))-1 = ((1:ℤ):ℝ) by push_cast; ring,
      ss_eval_at, he] at h0
    dsimp only [f, t]
    rw [show 2*((k:ℝ)-k)-1 = ((-1:ℤ):ℝ) by push_cast; ring, ss_eval_at]
    exact h0
  intro s hs hs'
  have hN : 0 ≤ (E:ℝ)+3000 := by linarith only [h0, abs_nonneg (f k)]
  push_cast
  rw [show 2*(E:ℝ)+3000 = E + max ((E:ℝ)+3000) 0 by rw [max_eq_left hN]; ring]
  apply ss_inc f g hs hs' _ h0
  · intro y hy
    have hy' : 2 < y := hk'.trans_lt hy.1
    have hxy : y ≤ (k:ℝ)+1 := hy.2.le.trans hs'
    refine ⟨?_, ?_⟩
    · have hd' := (hasDerivAt_id' y).mul (hd hy')
      rw [show 1*U y + y*((V (y-1)-U y)/y) = V (y-1) by
        field_simp [show y ≠ 0 by linarith only [hy']]
        ring] at hd'
      exact (hd'.const_mul _).sub ((ss_eval_der A (t y)).comp y (ht y))
    · have h1 := hv (y-1) (by push_cast; linarith only [hy.1]) (by push_cast; linarith only [hxy])
      rw [show 2*(y-1-↑(k-1:ℤ))-1 = t y by unfold t; push_cast; ring] at h1
      have h2 := (ss_eval_abs (ssSubP (ssMul (2*k-1) 1 (ssDer A)) Q)
        (show |t y| ≤ 1 by unfold t; rw [abs_le]; constructor <;> linarith only [hy.1,hxy])).trans
        (show (ssAbs (ssSubP (ssMul (2*k-1) 1 (ssDer A)) Q) : ℝ) ≤ 3000 by exact_mod_cast hb)
      rw [ss_eval_sub, ss_eval_mul, show (↑(2*k-1:ℤ):ℝ) + (↑(1:ℤ):ℝ)*t y = 2*(y-1) by
        unfold t; push_cast; ring] at h2
      have h3 : |(y-1)*g y| ≤ (E:ℝ)+3000 := by
        rw [show (y-1)*g y = (ssJ V (y-1)-ssEval Q (t y)) -
          (2*(y-1)*ssEval (ssDer A) (t y) - ssEval Q (t y)) by unfold ssJ g; ring]
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      rw [abs_mul, abs_of_pos (by linarith only [hy'] : 0 < y-1)] at h3
      exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hy'] : 1 ≤ y-1)).trans h3
  · exact (continuousOn_const.mul (continuousOn_id.mul
      (hc.mono (fun x h => show (1:ℝ) ≤ x from by linarith only [hk',h.1])))).sub
      ((ss_eval_cont A).comp (continuous_iff_continuousAt.mpr (fun y => (ht y).continuousAt))).continuousOn





def ssUpper1 : List ℤ := [10000000000]
def ssLower1 : List ℤ := [0]

def ssUpper2 : List ℤ := [10000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def ssLower2 : List ℤ := [4054651060, 3333333333, -555555556, 123456790, -30864198, 8230453, -2286237, 653211, -190520, 56450, -16935, 5132, -1568, 482, -149, 46]

def ssUpper3 : List ℤ := [10466102936, 810930212, 252240312, -70669079, 16773201, -3918280, 927395, -224303, 55583, -14115, 3670, -975, 264, -73, 20, -6]
def ssLower3 : List ℤ := [9162907308, 2000000000, -200000000, 26666667, -4000000, 640000, -106667, 18286, -3200, 569, -102, 19, -3, 1, 0, 0]

def ssUpper4 : List ℤ := [12714662877, 1308986758, 49358089, -14224580, 2476443, -397308, 62537, -9834, 1556, -248, 40, -7, 1, 0, 0, 0]
def ssLower4 : List ℤ := [12552366945, 1495157562, -48873382, 16666051, -4309544, 971754, -208977, 44515, -9570, 2098, -471, 109, -26, 6, -2, 0]

def ssUpper5 : List ℤ := [15446977952, 1394707438, 5580562, -2223500, 648238, -153389, 32198, -6384, 1239, -241, 47, -10, 2, 0, 0, 0]
def ssLower5 : List ℤ := [15433276778, 1412740320, -5764087, 2255047, -583048, 106859, -17252, 2636, -393, 58, -9, 1, 0, 0, 0, 0]

def ssUpper6 : List ℤ := [18247862675, 1403025162, 441598, -201433, 64985, -15327, 2780, -441, 65, -9, 1, 0, 0, 0, 0, 0]
def ssLower6 : List ℤ := [18247002493, 1404270723, -434695, 195453, -63860, 16431, -3569, 696, -128, 23, -4, 1, 0, 0, 0, 0]

def ssUpper7 : List ℤ := [21054751900, 1403615576, 25198, -12438, 4476, -1258, 291, -58, 11, -2, 0, 0, 0, 0, 0, 0]
def ssLower7 : List ℤ := [21054709401, 1403681744, -25253, 12618, -4602, 1283, -279, 49, -8, 1, 0, 0, 0, 0, 0, 0]

lemma ss_upper1 : ssApprox 1 0 sieveF ssUpper1 := by
  intro s hs ht
  push_cast at hs ht ⊢
  have hb : 0 < buchstabLimit := by linarith only [buchstabLimit_bounds.1]
  rw [ssJ, sieveF_Icc_one_three hs (by linarith), sieveConst]
  simp only [ssUpper1, ssEval, mul_zero, add_zero, Int.cast_ofNat]
  rw [mul_div_cancel₀ _ (by linarith : s ≠ 0)]
  rw [show 5000000000 * buchstabLimit * (2 / buchstabLimit) = 10000000000 by
    field_simp
    ring]
  norm_num

lemma ss_lower1 : ssApprox 1 0 sievef ssLower1 := by
  intro s hs ht
  push_cast at hs ht ⊢
  rw [ssJ, sievef_Icc_one_two hs (by linarith)]
  simp [ssLower1, ssEval]

set_option maxHeartbeats 1000000 in
lemma ss_upper2 : ssApprox 2 3000 sieveF ssUpper2 :=
  ss_step (k := 2) (E := 0) sieveF_continuousOn sieveF_hasDerivAt (by decide)
    ss_upper1 ss_lower1 ssUpper2 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_lower2 : ssApprox 2 3000 sievef ssLower2 :=
  ss_step (k := 2) (E := 0) sievef_continuousOn sievef_hasDerivAt (by decide)
    ss_lower1 ss_upper1 ssLower2 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_upper3 : ssApprox 3 9000 sieveF ssUpper3 :=
  ss_step (k := 3) (E := 3000) sieveF_continuousOn sieveF_hasDerivAt (by decide)
    ss_upper2 ss_lower2 ssUpper3 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_lower3 : ssApprox 3 9000 sievef ssLower3 :=
  ss_step (k := 3) (E := 3000) sievef_continuousOn sievef_hasDerivAt (by decide)
    ss_lower2 ss_upper2 ssLower3 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_upper4 : ssApprox 4 21000 sieveF ssUpper4 :=
  ss_step (k := 4) (E := 9000) sieveF_continuousOn sieveF_hasDerivAt (by decide)
    ss_upper3 ss_lower3 ssUpper4 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_lower4 : ssApprox 4 21000 sievef ssLower4 :=
  ss_step (k := 4) (E := 9000) sievef_continuousOn sievef_hasDerivAt (by decide)
    ss_lower3 ss_upper3 ssLower4 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_upper5 : ssApprox 5 45000 sieveF ssUpper5 :=
  ss_step (k := 5) (E := 21000) sieveF_continuousOn sieveF_hasDerivAt (by decide)
    ss_upper4 ss_lower4 ssUpper5 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_lower5 : ssApprox 5 45000 sievef ssLower5 :=
  ss_step (k := 5) (E := 21000) sievef_continuousOn sievef_hasDerivAt (by decide)
    ss_lower4 ss_upper4 ssLower5 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_upper6 : ssApprox 6 93000 sieveF ssUpper6 :=
  ss_step (k := 6) (E := 45000) sieveF_continuousOn sieveF_hasDerivAt (by decide)
    ss_upper5 ss_lower5 ssUpper6 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_lower6 : ssApprox 6 93000 sievef ssLower6 :=
  ss_step (k := 6) (E := 45000) sievef_continuousOn sievef_hasDerivAt (by decide)
    ss_lower5 ss_upper5 ssLower6 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_upper7 : ssApprox 7 189000 sieveF ssUpper7 :=
  ss_step (k := 7) (E := 93000) sieveF_continuousOn sieveF_hasDerivAt (by decide)
    ss_upper6 ss_lower6 ssUpper7 (by decide) (by decide)

set_option maxHeartbeats 1000000 in
lemma ss_lower7 : ssApprox 7 189000 sievef ssLower7 :=
  ss_step (k := 7) (E := 93000) sievef_continuousOn sievef_hasDerivAt (by decide)
    ss_lower6 ss_upper6 ssLower7 (by decide) (by decide)

theorem ss_buchstab : 0.56145 ≤ buchstabLimit ∧ buchstabLimit ≤ 0.56147 := by
  have hu := ss_upper7 8 (by norm_num) (by norm_num)
  have hl := ss_lower7 8 (by norm_num) (by norm_num)
  have he : 2*((8:ℝ)-(7:ℤ))-1 = ((1:ℤ):ℝ) := by norm_num
  rw [he, ss_eval_at, show ssAt 1 ssUpper7 = 22458383696 by decide] at hu
  rw [he, ss_eval_at, show ssAt 1 ssLower7 = 22458374954 by decide] at hl
  norm_num [abs_le] at hu hl
  have hw := abs_buchstabOmega_sub_limit_le (s:=8) (by norm_num)
  norm_num [Nat.factorial, abs_le] at hw
  have hb : 0 < buchstabLimit := by linarith only [buchstabLimit_bounds.1]
  have hj : ssJ sieveF 8 + ssJ sievef 8 = 80000000000 * buchstabOmega 8 := by
    unfold ssJ sieveF sievef
    field_simp
    ring
  constructor <;> linarith only [hw.1,hw.2,hj,hu.1,hu.2,hl.1,hl.2]





/- Positive polynomial test for the scaled derivative of an upper primitive. -/
def ssMargin : List ℤ → ℤ
  | [] => 0
  | a :: l => a - ssAbs l

lemma ss_margin (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) (hm : 0 ≤ ssMargin l) :
    0 ≤ ssEval l x := by
  cases l with
  | nil => simp [ssEval]
  | cons a l =>
    rw [ssMargin, sub_nonneg] at hm
    have h : |x * ssEval l x| ≤ (a:ℝ) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans
        ((ss_eval_abs l hx).trans (by exact_mod_cast hm))
    rw [ssEval]
    linarith only [(abs_le.mp h).1]

def ssGap (k E : ℤ) (F P : List ℤ) : List ℤ :=
  ssSubP (ssMul (16184*(2*k+1)) 16184 (ssMul (13-2*k) (-1) (ssDer P)))
    (ssMul (18368+1000*(2*k+1)) 1000 (ssSum F [E]))

def ssNumericT (t : ℝ) := (1/8-t)*56
def ssNumericW (t : ℝ) := (1-t/0.289)*sieveF (ssNumericT t)/t
def ssX (k : ℤ) (t : ℝ) := 2*(ssNumericT t - k)-1

set_option maxHeartbeats 600000 in
lemma ss_gap {k E : ℤ} {F P : List ℤ} (hf : ssApprox k E sieveF F)
    (hp : 0 ≤ ssMargin (ssGap k E F P)) {t : ℝ}
    (ht : 0 < t) (hy : 1 ≤ ssNumericT t) (hk : k ≤ ssNumericT t) (hk' : ssNumericT t ≤ k+1) :
    5000000000 * buchstabLimit * ssNumericW t ≤ 112 * ssEval (ssDer P) (ssX k t) := by
  have hx : |ssX k t| ≤ 1 := by
    unfold ssX
    rw [abs_le]
    constructor <;> linarith only [hk,hk']
  have ha := ss_margin _ hx hp
  rw [ssGap, ss_eval_sub, ss_eval_mul, ss_eval_mul, ss_eval_mul, ss_eval_sum, ssEval,
    ssEval, mul_zero, add_zero, sub_nonneg] at ha
  have hs : 0 < ssNumericT t := by linarith only [hy]
  have hu : ssJ sieveF (ssNumericT t) ≤ ssEval F (ssX k t) + (E:ℝ) := by
    unfold ssX
    linarith only [(abs_le.mp (hf _ hk hk')).2]
  have hb : 0 ≤ (↑(18368+1000*(2*k+1) : ℤ):ℝ)+(1000:ℤ)*ssX k t := by
    unfold ssX
    push_cast
    linarith only [hs]
  have hm := (mul_le_mul_of_nonneg_left hu hb).trans ha
  apply (mul_le_mul_iff_right₀ hs).mp
  apply (mul_le_mul_iff_right₀ ht).mp
  rw [ssNumericW, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel₀ _ ht.ne']
  simp only [ssJ, ssX, ssNumericT] at hm ⊢
  push_cast at hm
  rw [show t/0.289 = 1000*t/289 by ring]
  linear_combination (1/32368) * hm

lemma ss_integrable {a b : ℝ} (ha : 0 < a) (hb : b ≤ 0.102) (hab : a ≤ b) :
    IntervalIntegrable ssNumericW MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  have h1 : ContinuousOn (fun t => sieveF (ssNumericT t)) (Set.Icc a b) :=
    sieveF_continuousOn.comp (show ContinuousOn ssNumericT (Set.Icc a b) by unfold ssNumericT; fun_prop) fun x h => by
      change 1 ≤ ssNumericT x
      unfold ssNumericT
      linarith only [h.2,hb]
  exact ((show ContinuousOn (fun t => 1-t/0.289) (Set.Icc a b) by fun_prop).mul h1).div
    continuousOn_id (fun _ h => (ha.trans_le h.1).ne')

set_option maxHeartbeats 600000 in
lemma ss_piece {k E : ℤ} {F P : List ℤ} (hf : ssApprox k E sieveF F)
    (hp : 0 ≤ ssMargin (ssGap k E F P)) {a b : ℝ}
    (ha : 0 < a) (hb : b ≤ 0.102) (hab : a ≤ b)
    (hk : k ≤ ssNumericT b) (hk' : ssNumericT a ≤ k+1) :
    5000000000 * buchstabLimit * (∫ t in a..b, ssNumericW t) ≤
      ssEval P (ssX k a) - ssEval P (ssX k b) := by
  let d := fun t => 112 * ssEval (ssDer P) (ssX k t)
  have hd : ∀ t : ℝ, HasDerivAt (fun y => -ssEval P (ssX k y)) (d t) t := by
    intro t
    have hx : HasDerivAt (ssX k) (-112) t := by
      have h := (((((hasDerivAt_id' t).const_sub (1/8)).mul_const 56).sub_const
        (k:ℝ)).const_mul 2).sub_const 1
      rw [show 2*((-1:ℝ)*56) = -112 by norm_num] at h
      exact h
    have h := ((ss_eval_der P (ssX k t)).comp t hx).neg
    rw [show -(ssEval (ssDer P) (ssX k t)*(-112)) = d t by unfold d; ring] at h
    exact h
  have hi : IntervalIntegrable d MeasureTheory.volume a b :=
    (continuous_const.mul ((ss_eval_cont (ssDer P)).comp
      (show Continuous (ssX k) by unfold ssX ssNumericT; fun_prop))).intervalIntegrable a b
  rw [← intervalIntegral.integral_const_mul]
  apply (intervalIntegral.integral_mono_on hab ((ss_integrable ha hb hab).const_mul _) hi ?_).trans
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
    exact le_of_eq (by ring)
  · intro t ht
    apply ss_gap hf hp (ha.trans_le ht.1)
    all_goals simp only [ssNumericT] at hk hk' ⊢
    all_goals linarith only [ht.1,ht.2,hb,hk,hk']


def ssPrim5 : List ℤ := [0, 849414021, 155767485, 34727257, 8646205, 2314541, 641051, 183516, 53461, 15852, 4754, 1441, 440, 135, 42, 13]

set_option maxHeartbeats 1200000 in
lemma ss_piece5 :
    5000000000 * buchstabLimit * (∫ t in (1/56:ℝ)..(2/56), ssNumericW t) ≤ 1773313553 := by
  apply (ss_piece (a := 1/56) (b := 2/56) (P:=ssPrim5) ss_upper5 (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ssNumericT]) (by norm_num [ssNumericT])).trans
  norm_num [ssX, ssNumericT, ssPrim5, ssEval]

def ssPrim4 : List ℤ := [0, 477804533, 54560187, 7989887, 1022191, 193927, 27587, 5438, 847, 166, 28, 5, 1, 0, 0, 0]

set_option maxHeartbeats 1200000 in
lemma ss_piece4 :
    5000000000 * buchstabLimit * (∫ t in (2/56:ℝ)..(3/56), ssNumericW t) ≤ 971987913 := by
  apply (ss_piece (a := 2/56) (b := 3/56) (P:=ssPrim4) ss_upper4 (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ssNumericT]) (by norm_num [ssNumericT])).trans
  norm_num [ssX, ssNumericT, ssPrim4, ssEval]

def ssPrim3 : List ℤ := [0, 334803266, 19569460, 5308097, -285955, 154487, -21256, 5784, -1076, 258, -56, 13, -3, 1, 0, 0]

set_option maxHeartbeats 1200000 in
lemma ss_piece3 :
    5000000000 * buchstabLimit * (∫ t in (3/56:ℝ)..(4/56), ssNumericW t) ≤ 680543813 := by
  apply (ss_piece (a := 3/56) (b := 4/56) (P:=ssPrim3) ss_upper3 (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ssNumericT]) (by norm_num [ssNumericT])).trans
  norm_num [ssX, ssNumericT, ssPrim3, ssEval]

def ssPrim2 : List ℤ := [0, 320865724, -7395204, 2815017, -269837, 56722, -8199, 1525, -255, 47, -8, 2, 0, 0, 0, 0]

set_option maxHeartbeats 1200000 in
lemma ss_piece2 :
    5000000000 * buchstabLimit * (∫ t in (4/56:ℝ)..(5/56), ssNumericW t) ≤ 647478075 := by
  apply (ss_piece (a := 4/56) (b := 5/56) (P:=ssPrim2) ss_upper2 (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ssNumericT]) (by norm_num [ssNumericT])).trans
  norm_num [ssX, ssNumericT, ssPrim2, ssEval]

def ssPrim1 : List ℤ := [0, 400095926, -39134435, 10366130, -2477697, 668998, -185206, 52965, -15444, 4576, -1373, 416, -127, 39, -12, 4]

set_option maxHeartbeats 1200000 in
lemma ss_piece1 :
    5000000000 * buchstabLimit * (∫ t in (5/56:ℝ)..(0.102), ssNumericW t) ≤ 546931494 := by
  apply (ss_piece (a := 5/56) (b := 0.102) (P:=ssPrim1) ss_upper1 (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [ssNumericT]) (by norm_num [ssNumericT])).trans
  norm_num [ssX, ssNumericT, ssPrim1, ssEval]

theorem ss_weighted_integral :
    (∫ t in (1/56:ℝ)..0.102, (1-t/0.289)*sieveF ((1/8-t)*56)/t) ≤ 1.646 := by
  change (∫ t in (1/56:ℝ)..0.102, ssNumericW t) ≤ _
  have hb := ss_buchstab.1
  have hj : 0 < 5000000000 * buchstabLimit := by linarith only [hb]
  apply (mul_le_mul_iff_right₀ hj).mp
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=(5/56:ℝ))
    (ss_integrable (by norm_num) (by norm_num) (by norm_num))
    (ss_integrable (by norm_num) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=(4/56:ℝ))
    (ss_integrable (by norm_num) (by norm_num) (by norm_num))
    (ss_integrable (by norm_num) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=(3/56:ℝ))
    (ss_integrable (by norm_num) (by norm_num) (by norm_num))
    (ss_integrable (by norm_num) (by norm_num) (by norm_num))]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=(2/56:ℝ))
    (ss_integrable (by norm_num) (by norm_num) (by norm_num))
    (ss_integrable (by norm_num) (by norm_num) (by norm_num))]
  linarith only [hb,ss_piece1,ss_piece2,ss_piece3,ss_piece4,ss_piece5]


end
end Conjectures.Goldbach.Ogp12SieveShift_aux
