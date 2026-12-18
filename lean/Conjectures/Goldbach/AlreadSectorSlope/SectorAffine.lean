import Conjectures.Goldbach.AlreadSectorSlope.SectorChart
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Interval

/-!
# 排除沿子格射线的仿射取值

设当前区域含每条正横坐标竖线的上端，且多项式在固定子格内非负且单射。
若某条整格射线给出等差值列，公差必为正。在同余的另一条竖线上，
多项式值与首项同余且无界，于是某个值也出现在原射线上，违反单射性。
-/

namespace Conjectures.Goldbach.SectorPacking.Newton

open Filter MvPolynomial

/-- 在正步长子格与区域的交集内，多项式非负且单射。 -/
structure Packed (P : Poly) (S : Set Pt) (m : ℤ) : Prop where
  /-- 子格步长为正。 -/
  pos : 0 < m
  /-- 子格上指定区域内的值非负。 -/
  nn : ∀ z ∈ S, Grid m z → 0 ≤ value P z
  /-- 区域内的两个子格点同值时必须相等。 -/
  inj : ∀ z ∈ S, Grid m z → ∀ w ∈ S, Grid m w → value P z = value P w → z = w

/-- 每条正整数横坐标对应的竖线，从某个高度起都在指定区域中。 -/
def Upward (S : Set Pt) : Prop :=
  ∀ u : ℤ, 0 < u → ∀ᶠ v : ℤ in atTop, (u,v) ∈ S

/-- 以 z 为起点、以 w 为步长的整数参数直线。 -/
def ray (z w : Pt) (t : ℤ) : Pt := (z.1 + t * w.1, z.2 + t * w.2)

/-- 整系数多项式保持逐坐标的整数同余关系。 -/
theorem value_congr (P : Poly) {n : ℤ} {z w : Pt}
    (h₀ : z.1 ≡ w.1 [ZMOD n]) (h₁ : z.2 ≡ w.2 [ZMOD n]) :
    value P z ≡ value P w [ZMOD n] := by
  unfold value
  -- 同余关系对加法和乘法封闭，按多项式构造归纳。
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add,map_add]
    exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,map_mul,eval_X,eval_X]
    apply hp.mul
    fin_cases i
    · exact h₀
    · exact h₁

variable {P Q : Poly} {S : Set Pt} {m : ℤ}

/-- 原区域取像后，可以缩小到一个新的正步长子格，保留非负性和单射性。 -/
theorem Packed.transformed (h : Packed P S m) {f : Pt → Pt}
    (hf : Chart f) {A : ℕ} (ha : 0 < A)
    (he : ∀ z, value Q (f z) = (A : ℤ) * value P z) :
    ∃ d : ℤ, Packed Q (f '' S) d := by
  obtain ⟨d,hd,hgrid⟩ := hf.grid m h.pos
  -- 目标子格的任一像点由原子格中的点取得，单射性保证该原像唯一。
  have ht (z : Pt) (hz : Grid d (f z)) : Grid m z := by
    obtain ⟨w,hw,eq⟩ := hgrid (f z) hz
    rwa [← hf.inj eq]
  have ha' : (0 : ℤ) < A := by exact_mod_cast ha
  refine ⟨d,hd,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩ hg
    rw [he]
    exact mul_nonneg ha'.le (h.nn z hz (ht z hg))
  -- 比较相同函数值，消去正倍数后调用原子格上的单射性。
  · rintro _ ⟨z,hz,rfl⟩ hg _ ⟨w,hw,rfl⟩ hg' eq
    rw [he,he] at eq
    exact congrArg f (h.inj z hz (ht z hg) w hw (ht w hg') (mul_left_cancel₀ ha'.ne' eq))

/-- 正步长等差数列显式超过给定界，且后续各项一直超过该界。 -/
private theorem large_progression (p a b t : ℤ) (hp : 0 < p) (ht : 0 ≤ t) :
    b < a + p * (|b-a| + 1 + t) := by
  have hi : 1 ≤ p := by omega
  have h := mul_le_mul_of_nonneg_right hi
    (show 0 ≤ |b-a|+1+t from by linarith [abs_nonneg (b-a)])
  linarith [le_abs_self (b-a)]

/-- 固定横坐标大于起点时，射线上可能到达该横坐标的点有显式高度上界。 -/
private theorem ray_outside {u v : ℤ} {z w : Pt} (hu : z.1 < u)
    (hv : z.2 + (u-z.1) * |w.2| < v) (t : ℤ) (ht : 0 ≤ t) :
    ray z w t ≠ (u,v) := by
  intro eq
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
  -- 若交点横坐标更大，横向步长必为正整数。
  have hpos : 0 < w.1 := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos ht h]
  -- 参数 t 不超过横向位移，故纵向位移不超过它与纵向步长绝对值的乘积。
  have hle : t ≤ u-z.1 := by
    have := mul_le_mul_of_nonneg_left (show 1 ≤ w.1 by omega) ht
    linarith
  have hmul := (mul_le_mul_of_nonneg_left (le_abs_self w.2) ht).trans
    (mul_le_mul_of_nonneg_right hle (abs_nonneg w.2))
  linarith

/-- 区域内完整的子格射线上，多项式不能取仿射值。 -/
theorem Packed.no_affine (h : Packed P S m) (up : Upward S)
    (z w : Pt) (hw : w ≠ 0) (a : ℤ)
    (inside : ∀ t : ℤ, 0 ≤ t → ray z w t ∈ S ∧ Grid m (ray z w t))
    (aff : ∀ t : ℤ, 0 ≤ t → value P (ray z w t) = value P z + t*a) : False := by
  have hz : z ∈ S ∧ Grid m z := by simpa [ray] using inside 0 le_rfl
  have hb := h.nn z hz.1 hz.2
  -- 零公差导致相邻两点同值，负公差最终给出负值。
  have ha : 0 < a := by
    by_contra! hna
    rcases hna.eq_or_lt with rfl|hlt
    · have h₁ := inside 1 zero_le_one
      have eq := h.inj _ h₁.1 h₁.2 z hz.1 hz.2 (by simpa using aff 1 zero_le_one)
      apply hw
      simpa [ray,Prod.ext_iff] using eq
    · have h₁ := inside (value P z + 1) (by omega)
      have nn := h.nn _ h₁.1 h₁.2
      rw [aff _ (by omega)] at nn
      have := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega)
        (show 0 ≤ value P z + 1 by omega)
      linarith
  -- 以公差和子格步长的乘积作模数，选取更大的正横坐标。
  let p := a*m
  have hp : 0 < p := mul_pos ha h.pos
  let k := |max 0 z.1 - z.1| + 1 + 0
  let u := z.1 + p*k
  have hu : max 0 z.1 < u := large_progression _ _ _ _ hp le_rfl
  have huv := lt_of_le_of_lt (le_max_left _ _) hu
  have huz := lt_of_le_of_lt (le_max_right _ _) hu
  -- 纵坐标既要进入区域，也要超过原射线在该横坐标上的高度上界。
  obtain ⟨V,hV⟩ := eventually_atTop.mp (up u huv)
  let B := max V (z.2 + (u-z.1)*|w.2|)
  let ℓ := |B-z.2| + 1
  let W : ℕ → Pt := fun n => (u, z.2+p*(ℓ+n))
  have high (n : ℕ) : B < (W n).2 := large_progression _ _ _ _ hp (Int.natCast_nonneg n)
  have inS (n : ℕ) : W n ∈ S := hV _ ((le_max_left _ _).trans (high n).le)
  have mg (n : ℕ) : Grid m (W n) :=
    ⟨dvd_add hz.2.1 (dvd_mul_of_dvd_left (dvd_mul_left m a) _),
      dvd_add hz.2.2 (dvd_mul_of_dvd_left (dvd_mul_left m a) _)⟩
  -- 竖直序列中纵坐标严格递增，单射性保证取值两两不同。
  have hinj : Function.Injective (fun n : ℕ => value P (W n)) := by
    intro n l eq
    have hw' := h.inj _ (inS n) (mg n) _ (inS l) (mg l) eq
    have hv : z.2+p*(ℓ+n) = z.2+p*(ℓ+l) := congrArg Prod.snd hw'
    exact Nat.cast_injective (add_left_cancel (mul_left_cancel₀ hp.ne' (add_left_cancel hv)))
  -- 非负整数值两两不同，故其中某一项必超过原射线的首项。
  have ex : ∃ n : ℕ, value P z ≤ value P (W n) := by
    by_contra! bad
    apply (Set.infinite_range_of_injective hinj).not_finite
    apply (Set.finite_Ico 0 (value P z)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨h.nn _ (inS n) (mg n),bad n⟩
  obtain ⟨n,hn⟩ := ex
  -- 同余使该较大值恰好等于原射线某个非负参数处的值。
  have cong : value P z ≡ value P (W n) [ZMOD a] := by
    apply value_congr
    · exact Int.modEq_iff_dvd.mpr ⟨m*k,by dsimp [W,u,p]; ring⟩
    · exact Int.modEq_iff_dvd.mpr ⟨m*(ℓ+n),by dsimp [W,p]; ring⟩
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp cong
  have tn : 0 ≤ t := by
    by_contra! bad
    linarith [mul_neg_of_pos_of_neg ha bad]
  -- 单射性强制两点重合，与先前的高度选择矛盾。
  have hv := inside t tn
  have eq := h.inj _ hv.1 hv.2 _ (inS n) (mg n) (by rw [aff _ tn]; nlinarith)
  exact ray_outside huz ((le_max_right _ _).trans_lt (high n)) t tn eq

end Conjectures.Goldbach.SectorPacking.Newton
