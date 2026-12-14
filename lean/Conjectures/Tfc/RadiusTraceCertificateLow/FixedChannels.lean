import Conjectures.Tfc.RadiusTraceCertificateLow.FixedGeom

namespace LowFixed
open CertBox

def AQ (r : Row) := Q r.u-303/1000*(Q r.v)^2-0*(Q r.w)^2
def JQ (r : Row) := Q r.e-303/1000*Q r.v*Q r.f-0*Q r.w*Q r.g
def HQ (r : Row) (p q k : I) :=
  add (add (bin (-(303/1000)*Q r.v) p) (bin (-0*Q r.w) q)) (bin (-1) k)
def V1 (r : Row) (p i j : I) := absMax (add (add p (bin (Q r.v) i)) (bin (Q r.f) j))
def V2 (r : Row) (q i j : I) := absMax (add (add q (bin (Q r.w) i)) (bin (Q r.g) j))
def V0 (r : Row) (p q k i j : I) :=
  absMax (add (add (HQ r p q k) (bin (AQ r) i)) (bin (JQ r) j))

lemma AQ_eq (r : Row) : AQ r = (r.A : ℚ)/(1000*10000000^2) := by
  unfold AQ Q Row.A Row.delta S
  push_cast
  ring
lemma JQ_eq (r : Row) : JQ r = (r.J : ℚ)/(1000*10000000^2) := by
  unfold JQ Q Row.J S
  push_cast
  ring
lemma delta_eq (r : Row) : D (vec r) (303/1000) 0 = (r.delta : ℚ)/(1000*10000000^2) := by
  simp only [D,vec,Q,Row.delta,S]
  push_cast
  ring

lemma abs_pair {i : I} {l h : ℤ} {s : ℚ} (hs : 0 < s)
    (hl : i.1 = (l : ℚ)/s) (hh : i.2 = (h : ℚ)/s) :
    absMax i = ((max |l| |h| : ℤ) : ℚ)/s := by
  unfold absMax
  rw [hl,hh,abs_div,abs_div,abs_of_pos hs,max_div_div_right hs.le]
  push_cast
  rfl

lemma V1_eq (r : Row) (t : Bounds) (b : BoxZ) (hv : r.v < 0) (hf : r.f < 0) :
    V1 r (Q t.pl,Q t.ph) (Q (loA b),Q (hiA b)) (Q (loJ r b),Q (hiJ r b)) =
      (g1 r t b : ℚ)/10000000^2 := by
  unfold V1 g1
  apply abs_pair (by norm_num)
  all_goals
    simp only [add, bin, ite_eq_right (not_le.mpr (Q_neg hv)), ite_eq_right (not_le.mpr (Q_neg hf))]
    unfold Q S
    push_cast
    ring

lemma V0_eq (r : Row) (t : Bounds) (b : BoxZ) (q : I) (hv : r.v < 0)
    (ha : 0 < r.A) (hj : r.J < 0) :
    V0 r (Q t.pl,Q t.ph) q (Q t.kl,Q t.kh)
      (Q (loA b),Q (hiA b)) (Q (loJ r b),Q (hiJ r b)) =
      (g0 r t b : ℚ)/(1000*10000000^3) := by
  have lv : 0 ≤ -(303/1000)*Q r.v := mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Q_neg hv).le
  have lw : 0 ≤ -(0:ℚ)*Q r.w := by simp
  have ap : 0 ≤ AQ r := by
    rw [AQ_eq]
    exact div_nonneg (by exact_mod_cast ha.le) (by norm_num)
  have jn : JQ r < 0 := by
    rw [JQ_eq]
    exact div_neg_of_neg_of_pos (by exact_mod_cast hj) (by norm_num)
  unfold V0 g0
  apply abs_pair (by norm_num)
  all_goals
    simp only [HQ, add, bin, ite_eq_left lv, ite_eq_left lw, ite_eq_left ap,
      ite_eq_right (not_le.mpr jn), ite_eq_right (by norm_num : ¬ (0:ℚ) ≤ -1)]
    simp only [AQ_eq, JQ_eq, Q, lowH, highH, S]
    push_cast
    ring

lemma up_from_ratio (z : ℚ) (n j U : ℤ) (hj : 0 < j)
    (hz : 10000000*z = (n : ℚ)/(j : ℚ)) (hu : n ≤ U*j) : up z ≤ Q U := by
  rw [up_exact z n j hj.le hz]
  apply Q_le
  unfold ce
  rw [neg_le, Int.le_ediv_iff_mul_le hj, neg_mul, neg_le_neg_iff]
  exact hu

lemma scaled_total (a c e d₀ : ℤ) (he : 0 < e) (hd : 0 < d₀) :
    10000000*((303/1000*((a : ℚ)/10000000^2)^2+
      ((c : ℚ)/(1000*10000000^3))^2/((d₀ : ℚ)/(1000*10000000^2))) / Q e)
      = (((303*a^2)*d₀+c^2 : ℤ) : ℚ) / ((1000*S*S*d₀*e : ℤ) : ℚ) := by
  have he' : 0 < (e : ℚ) := by exact_mod_cast he
  have hd' : 0 < (d₀ : ℚ) := by exact_mod_cast hd
  unfold Q S
  push_cast
  field_simp
  ring

end LowFixed
