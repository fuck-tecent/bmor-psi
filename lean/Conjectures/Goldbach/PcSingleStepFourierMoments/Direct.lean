import Conjectures.Goldbach.PcSingleStepFourierMoments.Fourier
import Conjectures.Goldbach.PcSingleStepFourierMoments.DirectCalc

open Real Finset
namespace PCMom

theorem fl (x : ℕ) {y : ℕ} (hy : 0 < y) : val (x/y) ≤ val x / y := by
  have h := divfloor x y
  have := dpos
  have hy' : (0:ℝ) < y := by positivity
  unfold val
  field_simp
  exact h
theorem ce (x : ℕ) {y : ℕ} (hy : 0 < y) : val x / y ≤ val (x/y+1) := by
  have h := divceil x hy
  have := dpos
  have hy' : (0:ℝ) < y := by positivity
  unfold val
  rw [Nat.cast_add,Nat.cast_one]
  field_simp
  linarith only [h]

theorem sFloor {x : ℝ} {l : ℕ} (hx : val l ≤ x) (hx' : x ≤ 1/2) :
    val (sinL l) ≤ S x := by
  refine (sinBounds l).1.trans ?_
  have h := nn l
  have h1 : 0 ≤ π * val l := by positivity
  rw [S,S,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h1 (by nlinarith [pi_pos]))]
  exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
    (by nlinarith [pi_pos]) (mul_le_mul_of_nonneg_left hx pi_pos.le)).trans (le_abs_self _)

theorem target_le {R l : ℕ} {x T : ℝ} (hr : val R ≤ T)
    (hl : val l ≤ x) (hu : x ≤ 1/2) : val (target R l) ≤ T*w x := by
  apply mulLo hr
  rw [va,vd,w]
  exact add_le_add le_rfl ((fl _ (by decide : 0 < 5)).trans (by
    rw [one_div,inv_mul_eq_div]
    push_cast
    exact div_le_div_of_nonneg_right ((powLo _).trans (pm (nn _) (sFloor hl hu))) (by norm_num)))

theorem topBounds {b : ℕ} (hb : 0 < b) (m : ℕ) {x : ℝ} {l u : ℕ}
    (hl : val l ≤ x) (hu : x ≤ val u) :
    val (m*l/b) ≤ m*(x/b) ∧ m*(x/b) ≤ val (m*u/b+1) := by
  rw [← mul_div_assoc]
  constructor
  · refine (fl _ hb).trans ?_
    rw [vm]
    gcongr
  · refine le_trans ?_ (ce _ hb)
    rw [vm]
    gcongr

theorem directHi {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    {x : ℝ} {l u n : ℕ} (hl : val l ≤ x) (hu : x ≤ val u)
    (hG : G m (x/b) ≤ val n) :
    W m (x/b) ≤ val (powU n + powU (topN b m l u/m+1)/5+1) := by
  have h := topBounds hb m hl hu
  have hs : S (m*(x/b)) ≤ val (topN b m l u) := (sBox h.1 h.2).2
  rw [Wsplit,add_assoc,va]
  refine add_le_add (powHi (gn _ _) hG) ?_
  refine le_trans ?_ (ce _ (by decide : 0 < 5))
  push_cast
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply powHi (mul_nonneg (by positivity) (sn _))
  rw [inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right hs (by positivity)).trans (ce _ hm)

theorem outHi {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    {x : ℝ} {l u : ℕ} (hl : val l ≤ x) (hu : x ≤ val u) (hx : x/b ≤ 1/2) :
    W m (x/b) ≤ val (directTerm b m l u) := by
  apply directHi hb hm hl hu
  apply quotHi (gn _ _) (gu _ _)
  have h := topBounds hb m hl hu
  have hs := sFloor ((fl l hb).trans (div_le_div_of_nonneg_right hl (by positivity))) hx
  rw [vm,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (gn _ _))
    (Nat.cast_nonneg (α := ℝ) m)).trans ?_
  rw [sineK,mul_inv_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]
  exact (sBox h.1 h.2).2

theorem centerEq {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 1/2) (hx' : (m:ℝ)*x ≤ 1) :
    G m x * sinc (π*x) = sinc (π*(m*x)) := by
  by_cases he : x = 0
  · rw [he,gz hm]
    simp
  have h1 : 0 ≤ sin (π*x) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [pi_pos])
  have hp := lt_of_le_of_ne hx (Ne.symm he)
  have hs := sineK m x
  rw [S,abs_of_nonneg h1] at hs
  rw [S,abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by positivity)
    (mul_le_of_le_one_right pi_pos.le hx'))] at hs
  rw [sinc_of_ne_zero (by positivity),sinc_of_ne_zero (by positivity)]
  field_simp at hs ⊢
  linarith only [hs]

theorem centerHi {b m : ℕ} (hb : 0 < b) (hm : 0 < m) (hmb : m ≤ b)
    {x : ℝ} {l u : ℕ} (hl : val l ≤ x) (hu : x ≤ val u) (ht : x ≤ 1/2) :
    W m (x/b) ≤ val (centerN b m l u) := by
  have hp := (nn _).trans hl
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ht' : x/b ≤ 1/2 := (div_le_self hp hb').trans ht
  have hx : 0 ≤ x/b := by positivity
  have h1 := (div_le_div_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) b)).trans (ce _ hb)
  have h2 : (m:ℝ)*(x/b) ≤ 1/2 := by
    have hmb' : (m:ℝ) ≤ b := by exact_mod_cast hmb
    exact (mul_le_mul_of_nonneg_right hmb' hx).trans
      (by rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)]; exact ht)
  have h3 := topBounds hb m hl hu
  apply directHi hb hm hl hu
  apply quotHi (gn _ _) (gu _ _)
  have hs := sclReal 0 _ (by rw [vz]; exact mul_nonneg pi_pos.le hx)
    (mulHi pu_ge h1 hx) (by nlinarith [pi_pos])
  refine (mul_le_mul_of_nonneg_left hs (gn _ _)).trans ?_
  rw [centerEq hm hx ht' (by linarith)]
  exact scuReal _ _ (mulLo pl_le h3.1) (mulHi pu_ge h3.2 (by positivity))
    (by nlinarith [pi_pos])

def ends (J : ℕ) (f : ℕ → ℕ → ℕ) (l u : ℕ) :=
  total (fun i => f ((i+1)*D+l) ((i+1)*D+u)) J +
  total (fun i => f ((i+1)*D-u) ((i+1)*D-l)) J

theorem posPair {x : ℝ} {l u : ℕ} (hl : val l ≤ x) (hu : x ≤ val u) (i : ℕ) :
    val ((i+1)*D+l) ≤ (i:ℝ)+1+x ∧ (i:ℝ)+1+x ≤ val ((i+1)*D+u) := by
  rw [va,va,vm,vd,Nat.cast_add,Nat.cast_one,mul_one]
  exact ⟨by linarith,by linarith⟩
theorem negPair {x : ℝ} {l u : ℕ} (hl : val l ≤ x) (hu : x ≤ val u)
    (ht : x ≤ 1/2) (i : ℕ) :
    val ((i+1)*D-u) ≤ (i:ℝ)+1-x ∧ (i:ℝ)+1-x ≤ val ((i+1)*D-l) := by
  have hi := Nat.cast_nonneg (α := ℝ) i
  constructor
  · apply subLo (by linarith)
    rw [vm,vd,Nat.cast_add,Nat.cast_one,mul_one]
    linarith
  · refine le_trans ?_ (subHi _ _)
    rw [vm,vd,Nat.cast_add,Nat.cast_one,mul_one]
    linarith

theorem directSound {b m R l u : ℕ} (hb : 0 < b) (hm : 0 < m) (hmb : m ≤ b)
    (hr : val R ≤ (b:ℝ)^(8/625:ℝ)) (hc : directOK b m R l u = true)
    (x : ℝ) (hl : val l ≤ x) (hu : x ≤ val u) (ht : x ≤ 1/2) :
    samples b x (W m) ≤ (b:ℝ)^(8/625:ℝ)*w x := by
  rw [directOK,decide_eq_true_eq] at hc
  refine le_trans ?_ ((vle hc).trans (target_le hr hl ht))
  rw [sample_split (J := (b-1)/2) (L := b/2) hb (by omega) (Wper m),direct,va,va,
    val_total,val_total]
  have hb' : (0:ℝ) < b := by positivity
  refine add_le_add (add_le_add (centerHi hb hm hmb hl hu ht) (sum_le_sum ?_)) (sum_le_sum ?_)
  · intro i hi
    rw [mem_range] at hi
    have h : 2*(i+1)+1 ≤ b := by omega
    have he : 2*((i:ℝ)+1)+1 ≤ b := by exact_mod_cast h
    exact outHi hb hm (posPair hl hu i).1 (posPair hl hu i).2
      ((div_le_iff₀ hb').mpr (by linarith))
  · intro i hi
    rw [mem_range] at hi
    have he : 2*((i:ℝ)+1) ≤ b := by exact_mod_cast (show 2*(i+1) ≤ b by omega)
    rw [← neg_sub ((i:ℝ)+1) x,neg_div,Wneg]
    exact outHi hb hm (negPair hl hu ht i).1 (negPair hl hu ht i).2
      ((div_le_iff₀ hb').mpr (by linarith [(nn _).trans hl]))

theorem rateS {b R : ℕ} (hc : R^625 ≤ b^8 * D^625) : val R ≤ (b:ℝ)^(8/625:ℝ) := by
  apply le_of_pow_le_pow_left₀ (by decide : (625:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),show (8/625:ℝ)*↑(625:ℕ) = ↑(8:ℕ) by norm_num,
    Real.rpow_natCast,val,div_pow,div_le_iff₀ (pow_pos dpos _)]
  exact_mod_cast hc

end PCMom
