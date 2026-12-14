import Conjectures.Goldbach.PcSingleStepFourierMoments.Bounds

noncomputable section
open Real Finset
namespace PCMom

theorem Kabs (m : ℕ) (x : ℝ) : G m |x| = G m x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,gneg]

theorem Cmono {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : C y ≤ C x :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

theorem Sabs (x : ℝ) : S |x| = S x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,sneg]

theorem sinCos (x : ℝ) : S (x+1/2) = |cos (π*x)| := by
  rw [S,mul_add,mul_one_div,sin_add_pi_div_two]

theorem farCos {x : ℝ} (hx : |x| ≤ 1/14) :
    S x < S (x+1/2) ∧ 1 ≤ val 10300000000 * S (x+1/2) := by
  have ht : π*|x| ≤ 23/100 := by
    nlinarith [abs_nonneg x,pi_lt_d20]
  have hu : S x ≤ 23/100 := by
    apply (Real.abs_sin_le_abs (x := π*x)).trans
    rwa [abs_mul,abs_of_pos pi_pos]
  rw [sinCos]
  have h := tr2 (π*|x|) (by positivity)
  rw [← abs_of_pos pi_pos,← abs_mul,Real.cos_abs] at h
  have hh := pow_le_pow_left₀ (show 0 ≤ π*|x| by positivity) ht 2
  rw [← abs_of_pos pi_pos,← abs_mul] at hh
  have he : val 10300000000 = 103/100 := by norm_num [val,D]
  rw [he]
  constructor <;> linarith [le_abs_self (cos (π*x))]

theorem otherOdd {m : ℕ} (hm : Odd m) (x : ℝ) :
    S (m*(x+1/2)) = S (m*|x| + 1/2) := by
  have hs : S (m*(x+1/2)) = S (m*x+1/2) := by
    obtain ⟨n,rfl⟩ := hm
    rw [show (↑(2*n+1:ℕ):ℝ)*(x+1/2) = (↑(2*n+1:ℕ):ℝ)*x+1/2+((↑n:ℤ):ℝ)
      by push_cast; ring,speriod]
  rw [hs,sinCos,sinCos,← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),← abs_mul,
    ← abs_of_pos pi_pos,← abs_mul,Real.cos_abs]
  simp [abs_of_pos pi_pos]

theorem centerFlow {m a A l u : ℕ} {x : ℝ} (hm : 0 < m)
    (h : val (md a l) ≤ m*|x|) (h' : m*|x| ≤ val (mu A u)) (ht : m*|x| ≤ 1/2) :
    val (centerF a A l u) ≤ G m x := by
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx : |x| ≤ 1/2 := by nlinarith [abs_nonneg x]
  have hs := sclReal _ _ (mulLo pl_le h) (mulHi pu_ge h' (by positivity))
    (show π*(m*|x|) ≤ π/2 by nlinarith [pi_pos])
  rw [← centerEq hm (abs_nonneg _) hx (by linarith),Kabs] at hs
  exact hs.trans (mul_le_of_le_one_right (gn _ _) (sinc_le_one _))

theorem sideFlow {m a A l u : ℕ} {x : ℝ} (hm : 0 < m)
    (h : val (md a l) ≤ m*|x|) (h' : m*|x| ≤ val (mu A u)) (hx : 0 < |x|) :
    val (sideF a A l u) ≤ G m x := by
  have hp : (0:ℝ) < m := by positivity
  have hu := mulHi pu_ge h' (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < π*((m:ℝ)*|x|) by positivity)
  refine (mul_le_mul_of_nonneg_left hu (nn _)).trans
    ((ddl _ _).trans ((sBox h h').1.trans ?_))
  have hz : S |x| ≤ π*|x| := by
    rw [S]
    exact abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
  have he := mul_le_mul_of_nonneg_left hz (gn m |x|)
  rw [sineK,Kabs] at he
  rw [inv_mul_le_iff₀ hp] at he
  linarith only [he]

theorem otherBound {m a A M l u : ℕ} {x : ℝ} (hm : Odd m)
    (hp : 0 < M) (hm' : M ≤ m) (h : val (md a l) ≤ m*|x|)
    (h' : m*|x| ≤ val (mu A u)) (ht : |x| ≤ 1/14) :
    G m (x+1/2) ≤ val (otherG a A M l u) := by
  have hl : val (md a l+5000000000) ≤ m*|x|+1/2 := by
    rw [va,show val 5000000000 = 1/2 by norm_num [val,D]]
    linarith
  have hu : m*|x|+1/2 ≤ val (mu A u+5000000000) := by
    rw [va,show val 5000000000 = 1/2 by norm_num [val,D]]
    linarith
  have hh := mul_le_mul_of_nonneg_left (farCos ht).2 (gn m (x+1/2))
  rw [mul_one,mul_left_comm,sineK,otherOdd hm,inv_mul_eq_div] at hh
  refine hh.trans (mulHi le_rfl ?_ (div_nonneg (sn _) (by positivity)))
  exact (div_le_div_of_nonneg_right (sBox hl hu).2 (by positivity)).trans
    ((div_le_div_of_nonneg_left (nn _) (by positivity : (0:ℝ) < M)
      (by exact_mod_cast hm')).trans (ce _ hp))

def bill (M q k F G' : ℕ) := if M = 0 then fee q k F else charge q k F G'

theorem benefit_ok {q : ℕ} (k F : ℕ) (hq : 0 < q) :
    val (benefit q k F) ≤ (C (val q)-C (val (param q k F))) * val F ^ 2 := by
  have hr : q ≤ param q k F := le_max_left _ _
  rw [sq]
  apply mulLo _ (mdl _ _)
  exact subLo (sub_nonneg.mpr (Cmono (vp hq) (vle hr)))
    (sub_le_sub (slope_ok hq).1 (slope_ok (hq.trans_le hr)).2)

theorem bill_ok {M q : ℕ} (k F G' : ℕ) (hq : 0 < q) {H : ℝ}
    (_hh : 0 ≤ H) (hh' : H ≤ 1011/1000) (hz : M = 0 → H = 0) :
    cap (val (param q k F)) +
      H*((C (val q)-C (val (param q k F)))*(val F*val G')) ≤ val (bill M q k F G') := by
  have hr : q ≤ param q k F := le_max_left _ _
  unfold bill
  split
  · rename_i h
    rw [hz h,zero_mul,add_zero]
    exact capU_ok _
  · rw [charge,va]
    have hp := sub_nonneg.mpr (Cmono (vp hq) (vle hr))
    refine add_le_add (capU_ok _) (mulHi ?_ ?_
      (mul_nonneg hp (mul_nonneg (nn _) (nn _))))
    · rwa [show val 10110000000 = 1011/1000 by norm_num [val,D]]
    · exact mulHi ((sub_le_sub (slope_ok hq).2 (slope_ok (hq.trans_le hr)).1).trans
        (subHi _ _)) (muh _ _) (mul_nonneg (nn _) (nn _))

end PCMom
