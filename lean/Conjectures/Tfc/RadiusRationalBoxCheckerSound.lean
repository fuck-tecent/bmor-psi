import Mathlib

namespace CertBox
noncomputable section
abbrev V := ℚ × ℚ × ℚ
abbrev M := V × V
def P : ℚ := 10000000
def D := fun (z : M) (γ₁ γ₂ : ℚ) => 2*z.1.1-γ₁*z.1.2.1^2-γ₂*z.1.2.2^2
def a := fun (x y : ℚ) => 1 / (x^2+x*y+y^2)
def B := fun (x y : ℚ) => (x^4+x^3*y+x^2*y^2+x*y^3+y^4)*a x y
def m := fun (x y : ℚ) => (x+y)*(1-1/(x*y)^2)*a x y

abbrev I := ℚ × ℚ
abbrev Box := I × I
def qFloor := fun (q : ℚ) => q.num / (q.den : ℤ)
def up := fun (q : ℚ) => ((-qFloor (-P*q) : ℤ) : ℚ) / P
def down := fun (q : ℚ) => (qFloor (P*q) : ℚ) / P
def bin := fun (s : ℚ) (b : I) => if 0 ≤ s then (s*b.1,s*b.2) else (s*b.2,s*b.1)
def add := fun (b c : I) => (b.1+c.1,b.2+c.2)
def absMax := fun (b : I) => max |b.1| |b.2|
def qVal := fun (coeff : ℕ → ℚ) (u : ℚ) =>
  (∑ j ∈ Finset.range 5, coeff j * u^j) / 128000
def p₁ : ℕ → ℚ := fun j => ([347758,-234360,-24444,113256,-72930] : List ℚ)[j]?.getD 0
def p₂ : ℕ → ℚ := fun j => ([-931747,4047380,-5278266,3083652,-790075] : List ℚ)[j]?.getD 0
def poly := fun (coeff : ℕ → ℚ) (slab : I) =>
  let v := (slab.1^2+slab.2^2)/2
  let w := (slab.2^2-slab.1^2)/2
  let err := (∑ i ∈ Finset.Ico 1 5,
    |w^i * ∑ j ∈ Finset.Ico i 5, (Nat.choose j i : ℚ)*coeff j*v^(j-i)|) / 128000
  (down (qVal coeff v-err), up (qVal coeff v+err))
def halves := fun (s : Box) =>
  if s.2.2-s.2.1 < s.1.2-s.1.1 then
    let h := down ((s.1.1+s.1.2)/2)
    [((s.1.1,h),s.2),((h,s.1.2),s.2)]
  else
    let h := down ((s.2.1+s.2.2)/2)
    [(s.1,(s.2.1,h)),(s.1,(h,s.2.2))]
def cutAt := fun (boxes : List Box) (i : ℕ) =>
  match boxes[i]? with
  | none => boxes
  | some s => boxes.take i ++ halves s ++ boxes.drop (i+1)
def leaf := fun (s : Box) (jRange kRange slab : I) (R c γ₁ γ₂ U : ℚ) (z : M) =>
  let q₁ := poly p₁ slab
  let q₂ := poly p₂ slab
  let aI := (down (a s.1.2 s.2.2),up (a s.1.1 s.2.1))
  let jI := (down (B s.1.1 s.2.1)-up (jRange.2*aI.2),
    up (B s.1.2 s.2.2)-down (jRange.1*aI.1))
  let den := down (down (m s.1.2 s.2.2)/R)-c
  let A := z.1.1-γ₁*z.1.2.1^2-γ₂*z.1.2.2^2
  let J := z.2.1-γ₁*z.1.2.1*z.2.2.1-γ₂*z.1.2.2*z.2.2.2
  let H := add (add (bin (-γ₁*z.1.2.1) q₁) (bin (-γ₂*z.1.2.2) q₂)) (bin (-1) kRange)
  let v₁ := absMax (add (add q₁ (bin z.1.2.1 aI)) (bin z.2.2.1 jI))
  let v₂ := absMax (add (add q₂ (bin z.1.2.2 aI)) (bin z.2.2.2 jI))
  let v₀ := absMax (add (add H (bin A aI)) (bin J jI))
  decide (0 < s.1.1 ∧ s.1.1 ≤ s.1.2 ∧ 0 < s.2.1 ∧ s.2.1 ≤ s.2.2 ∧
    0 < den ∧ up ((γ₁*v₁^2+γ₂*v₂^2+v₀^2/D z γ₁ γ₂)/den) ≤ U)

def p₁r : ℕ → ℝ := fun j => ([347758,-234360,-24444,113256,-72930] : List ℝ)[j]?.getD 0
def p₂r : ℕ → ℝ := fun j => ([-931747,4047380,-5278266,3083652,-790075] : List ℝ)[j]?.getD 0
def qValR := fun (p : ℕ → ℝ) (t : ℝ) => (∑ i ∈ Finset.range 5, p i*t^(2*i))/128000
def aR := fun (x y : ℝ) => 1/(x^2+x*y+y^2)
def BR := fun (x y : ℝ) => (x^4+x^3*y+x^2*y^2+x*y^3+y^4)*aR x y
def mR := fun (x y : ℝ) => (x+y)*(1-1/(x*y)^2)*aR x y
def Δ := fun (z : M) (γ₁ γ₂ : ℝ) =>
  2*(z.1.1 : ℝ)-γ₁*(z.1.2.1 : ℝ)^2-γ₂*(z.1.2.2 : ℝ)^2
def trace := fun (z : M) (R β c γ₁ γ₂ t x y κ : ℝ) =>
  let h := aR x y
  let j := BR x y - β*h
  let g₀ := (z.1.1 : ℝ)*h+(z.2.1 : ℝ)*j-κ
  let g₁ := qValR p₁r t+(z.1.2.1 : ℝ)*h+(z.2.2.1 : ℝ)*j
  let g₂ := qValR p₂r t+(z.1.2.2 : ℝ)*h+(z.2.2.2 : ℝ)*j
  (γ₁*g₁^2+γ₂*g₂^2+
    (g₀-γ₁*(z.1.2.1 : ℝ)*g₁-γ₂*(z.1.2.2 : ℝ)*g₂)^2/Δ z γ₁ γ₂)/(mR x y/R-c)

def W := fun (r : ℚ) => (r-1)/(r+1)
def series := fun (r : ℚ) => ∑ j ∈ Finset.range 18, 2*(W r)^(2*j+1)/(2*j+1 : ℚ)
def error : ℚ → ℚ := fun r => 2*(W r)^37/(37*(1-(W r)^2))


open Finset Filter Topology

lemma log_upper {x : ℝ} (h : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    1/2 * Real.log ((1+x)/(1-x)) ≤
    (∑ j ∈ range n, x^(2*j+1)/(2*(j:ℝ)+1)) + x^(2*n+1)/((2*(n:ℝ)+1)*(1-x^2)) := by
  let f (k : ℕ) : ℝ := ∑ j ∈ range k, x^(2*j+1)/(2*(j:ℝ)+1)
  let e (k : ℕ) : ℝ := x^(2*k+1)/(1-x^2)
  let c : ℝ := 2*n+1
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < 1-x^2 := by nlinarith
  have he (m : ℕ) : e m - e (m+1) = x^(2*m+1) := by
    unfold e
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega, pow_add]
    field_simp
    ring
  have hm (m : ℕ) (hm : n ≤ m) : f m + e m / c ≤ f n + e n / c := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have hs : f (m+1) = f m + x^(2*m+1)/(2*(m:ℝ)+1) := sum_range_succ _ _
      rw [hs]
      have hcm : c ≤ 2*(m:ℝ)+1 := by unfold c; gcongr
      have hb := div_le_div_of_nonneg_left (pow_nonneg h (2*m+1)) hc hcm
      have hq := congrArg (fun z : ℝ => z/c) (he m)
      rw [sub_div] at hq
      linarith only [hb, hq, ih]
  have ht : Tendsto e atTop (𝓝 0) := by
    have ht' : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
      tendsto_atTop_mono (fun m => by change m ≤ 2*m+1; omega) tendsto_id
    simpa only [e, Function.comp_def, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one h hx).comp ht').div_const (1-x^2)
  have hb : 1/2 * Real.log ((1+x)/(1-x)) ≤ f n + e n / c := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := 1/2 * Real.log ((1+x)/(1-x))))
      (show Tendsto (fun m => f n + e n / c + e m) atTop (𝓝 (f n + e n / c)) from
        by simpa using ht.const_add (f n + e n / c))
    filter_upwards [eventually_ge_atTop n] with m hm'
    have hpos : 0 ≤ e m / c := by unfold e; positivity
    exact (Real.log_div_le_sum_range_add h hx m).trans
      (add_le_add_left ((le_add_of_nonneg_right hpos).trans (hm m hm')) (e m))
  unfold e c at hb
  rw [div_div] at hb
  simpa [f, mul_comm] using hb

lemma log_one (r : ℚ) (hr : 1 ≤ r) :
    (series r : ℝ) ≤ Real.log (r : ℝ) ∧ Real.log (r : ℝ) ≤ (series r : ℝ) + (error r : ℝ) := by
  let x := (W r : ℝ)
  have hv : x = ((r : ℝ) - 1) / (r+1) := by simp [x, W]
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ)+1 := by linarith
  have hx0 : 0 ≤ x := by rw [hv]; exact div_nonneg (by linarith) hp.le
  have hx : x < 1 := by rw [hv, div_lt_iff₀ hp]; linarith
  have eq : (1+x)/(1-x) = (r:ℝ) := by
    rw [div_eq_iff (by linarith : 1-x ≠ 0), hv]
    field_simp
    ring
  have hl := Real.sum_range_le_log_div hx0 hx 18
  have hu := log_upper hx0 hx 18
  rw [eq] at hl hu
  have hs : (series r : ℝ) = 2 * ∑ j ∈ range 18, x^(2*j+1)/(2*(j:ℝ)+1) := by
    unfold series
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _)
  have he : (error r : ℝ) = 2 * (x^37/(37*(1-x^2))) := by
    unfold error
    push_cast
    exact mul_div_assoc _ _ _
  rw [hs, he]
  norm_num only [Nat.cast_ofNat] at hu
  constructor <;> linarith

set_option maxHeartbeats 800000 in
lemma log_bound (r : ℚ) (j : ℕ) (hr : 1 ≤ r) :
    ((series r + (j : ℚ)*series 2 : ℚ) : ℝ) ≤ Real.log (2^j * (r : ℝ)) ∧
    Real.log (2^j * (r : ℝ)) ≤ ((series r+error r+(j : ℚ)*(series 2+error 2) : ℚ) : ℝ) := by
  have h := log_one r hr
  have h2 := log_one 2 (by norm_num)
  norm_num only [Rat.cast_ofNat] at h2
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, add_comm ((j:ℝ) * Real.log 2) (Real.log (r:ℝ))]
  push_cast
  constructor
  · exact add_le_add h.1 (mul_le_mul_of_nonneg_left h2.1 (Nat.cast_nonneg _))
  · exact add_le_add h.2 (mul_le_mul_of_nonneg_left h2.2 (Nat.cast_nonneg _))


lemma down_le (q : ℚ) : down q ≤ q := by
  unfold down qFloor
  rw [← Rat.floor_def', div_le_iff₀ (by norm_num [P] : 0 < P), mul_comm q]
  exact Int.floor_le _

lemma le_up (q : ℚ) : q ≤ up q := by
  unfold up qFloor
  rw [← Rat.floor_def', le_div_iff₀ (by norm_num [P] : 0 < P), mul_comm q, Int.cast_neg]
  linarith only [Int.floor_le (-P*q)]

lemma dl (q : ℚ) : (down q : ℝ) ≤ (q : ℝ) := by exact_mod_cast down_le q
lemma ul (q : ℚ) : (q : ℝ) ≤ (up q : ℝ) := by exact_mod_cast le_up q

def InI (b : I) (u : ℝ) := (b.1 : ℝ) ≤ u ∧ u ≤ (b.2 : ℝ)
def InB (b : Box) (x y : ℝ) := InI b.1 x ∧ InI b.2 y

lemma InI.plus {a b : I} {x y : ℝ} (ha : InI a x) (hb : InI b y) :
    InI (add a b) (x+y) := by
  unfold InI add
  push_cast
  exact ⟨add_le_add ha.1 hb.1, add_le_add ha.2 hb.2⟩

lemma InI.times {a : I} {x : ℝ} (ha : InI a x) (c : ℚ) :
    InI (bin c a) ((c : ℝ)*x) := by
  unfold bin
  split
  next hc =>
    have hc' : 0 ≤ (c : ℝ) := by exact_mod_cast hc
    unfold InI
    push_cast
    exact ⟨mul_le_mul_of_nonneg_left ha.1 hc', mul_le_mul_of_nonneg_left ha.2 hc'⟩
  next hc =>
    have hc' : (c : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hc).le
    unfold InI
    push_cast
    exact ⟨mul_le_mul_of_nonpos_left ha.2 hc', mul_le_mul_of_nonpos_left ha.1 hc'⟩

lemma InI.sq {a : I} {x : ℝ} (ha : InI a x) :
    x^2 ≤ (absMax a : ℝ)^2 := by
  unfold absMax
  push_cast
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) (abs_le_max_abs_abs ha.1 ha.2) 2

lemma halves_mem {s : Box} {x y : ℝ} (hs : InB s x y) :
    ∃ t ∈ halves s, InB t x y := by
  unfold halves
  rcases hs with ⟨⟨a,b⟩,c,d⟩
  split
  · let h := down ((s.1.1+s.1.2)/2)
    rcases le_total x (h : ℝ) with hx | hx
    · exact ⟨((s.1.1,h),s.2), by simp [h], ⟨a,hx⟩, c,d⟩
    · exact ⟨((h,s.1.2),s.2), by simp [h], ⟨hx,b⟩, c,d⟩
  · let h := down ((s.2.1+s.2.2)/2)
    rcases le_total y (h : ℝ) with hy | hy
    · exact ⟨(s.1,(s.2.1,h)), by simp [h], ⟨a,b⟩, c,hy⟩
    · exact ⟨(s.1,(h,s.2.2)), by simp [h], ⟨a,b⟩, hy,d⟩

lemma cover (L : List Box) (steps : List ℕ) {x y : ℝ} (hs : ∃ b ∈ L, InB b x y) :
    ∃ b ∈ steps.foldl cutAt L, InB b x y := by
  induction steps generalizing L with
  | nil => exact hs
  | cons i rest ih =>
    rw [List.foldl_cons]
    apply ih
    unfold cutAt
    split
    · exact hs
    next s he =>
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp he
      obtain ⟨t, ht, hxy⟩ := hs
      have ht' : t ∈ L.take i ++ L[i] :: L.drop (i+1) := by
        rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
        exact ht
      rcases List.mem_append.mp ht' with ht1 | ht2
      · exact ⟨t, List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ht1))), hxy⟩
      rcases List.mem_cons.mp ht2 with rfl | ht3
      · obtain ⟨s, hs, hh⟩ := halves_mem hxy
        exact ⟨s, List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hs))), hh⟩
      · exact ⟨t, List.mem_append.mpr (.inr ht3), hxy⟩


open Finset
set_option maxHeartbeats 1000000 in
lemma expand_five (f : ℕ → ℝ) (x v : ℝ) :
    (∑ i ∈ range 5, f i*x^(2*i)) - (∑ i ∈ range 5, f i*v^i) =
    ∑ i ∈ Ico 1 5, (x^2-v)^i * ∑ j ∈ Ico i 5, (Nat.choose j i : ℝ)*f j*v^(j-i) := by
  norm_num [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Nat.choose]
  ring

lemma poly_val (f : ℕ → ℚ) (b : I) (hb : 0 ≤ b.1) {x : ℝ} (hx : InI b x) :
    InI (poly f b) (qValR (fun i => f i) x) := by
  let v := (b.1^2+b.2^2)/2
  let w := (b.2^2-b.1^2)/2
  let err := (∑ i ∈ Ico 1 5,
        |w^i * ∑ j ∈ Ico i 5, (Nat.choose j i : ℚ)*f j*v^(j-i)|) / 128000
  have hb' : 0 ≤ (b.1 : ℝ) := by exact_mod_cast hb
  have hw : |x^2-(v:ℝ)| ≤ (w:ℝ) := by
    unfold v w
    push_cast
    have hl := pow_le_pow_left₀ hb' hx.1 2
    have hu := pow_le_pow_left₀ (hb'.trans hx.1) hx.2 2
    rw [abs_le]
    constructor <;> linarith
  have he : |qValR (fun i => f i) x - (qVal f v : ℝ)| ≤ (err:ℝ) := by
    unfold qValR qVal err
    push_cast
    rw [← sub_div, abs_div, abs_of_pos (show (0:ℝ) < 128000 by norm_num), expand_five]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg ((abs_nonneg _).trans hw)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw _) (abs_nonneg _)
  rcases abs_le.mp he with ⟨hl,hu⟩
  refine ⟨(dl (qVal f v-err)).trans ?_, le_trans ?_ (ul (qVal f v+err))⟩
  · rw [Rat.cast_sub]
    linarith
  · rw [Rat.cast_add]
    linarith

lemma p₁eq : p₁r = fun i => (p₁ i : ℝ) := by
  funext i
  by_cases h : i < 5
  · interval_cases i <;> norm_num [p₁r, p₁]
  · unfold p₁r p₁
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    norm_num

lemma p₂eq : p₂r = fun i => (p₂ i : ℝ) := by
  funext i
  by_cases h : i < 5
  · interval_cases i <;> norm_num [p₂r, p₂]
  · unfold p₂r p₂
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    norm_num


lemma a_anti {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ u) (hyv : y ≤ v) :
    aR u v ≤ aR x y := by
  have hu := hx.trans_le hxu
  have hv := hy.trans_le hyv
  unfold aR
  gcongr

lemma B_left {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ u) :
    BR x y ≤ BR u y := by
  have hu := hx.trans_le hxu
  unfold BR aR
  simp only [mul_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (u-x)*(u^3*x^2 + u^3*x*y + u^3*y^2 + u^2*x^3 + 2*u^2*x^2*y +
      2*u^2*x*y^2 + u^2*y^3 + u*x^3*y + 2*u*x^2*y^2 + u*x*y^3 + x^3*y^2 + x^2*y^3) :=
    mul_nonneg (sub_nonneg.mpr hxu) (by positivity)
  linear_combination hp

lemma B_swap (x y : ℝ) : BR x y = BR y x := by unfold BR aR; ring

lemma B_mono {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ u) (hyv : y ≤ v) :
    BR x y ≤ BR u v := by
  apply (B_left hx hy hxu).trans
  rw [B_swap u y, B_swap u v]
  exact B_left hy (hx.trans_le hxu) hyv

lemma mixed {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hx4 : 5 ≤ x^4) (hy4 : 5 ≤ y^4) :
    5 ≤ x^2*y^2 ∧ 5 ≤ x^3*y := by
  rcases le_total x y with h | h
  · constructor
    · calc
        _ ≤ x^2 * x^2 := by rw [← pow_add]; exact hx4
        _ ≤ _ := by gcongr
    · calc
        _ ≤ x^3 * x := by rw [← pow_succ]; exact hx4
        _ ≤ _ := by gcongr
  · constructor
    · calc
        _ ≤ y^2 * y^2 := by rw [← pow_add]; exact hy4
        _ ≤ _ := by gcongr
    · calc
        _ ≤ y^3 * y := by rw [← pow_succ]; exact hy4
        _ ≤ _ := by gcongr

set_option maxHeartbeats 1200000 in
lemma m_left {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ u)
    (hx4 : 5 ≤ x^4) (hy4 : 5 ≤ y^4) : mR u y ≤ mR x y := by
  have hu := hx.trans_le hxu
  obtain ⟨h22,h31⟩ := mixed hx hy hx4 hy4
  let t := u-x
  have ht : 0 ≤ t := sub_nonneg.mpr hxu
  have a0 : 0 ≤ x^6*y^2 + 2*x^5*y^3 - 3*x^4 - 6*x^3*y - 4*x^2*y^2 - 2*x*y^3 := by
    linear_combination (3*x^4+4*x^3*y)/5 * h22 + (2*x^3*y+4*x^2*y^2)/5 * h31 +
      (2*x*y^3)/5 * hx4
  have a1 : 0 ≤ 3*x^5*y^2 + 5*x^4*y^3 - 6*x^3 - 9*x^2*y - 4*x*y^2 - y^3 := by
    have e : 0 ≤ 20*x^4*y^3 := by positivity
    linear_combination (6*x^3)/5 * h22 + (9*x^2*y+4*x*y^2)/5 * h31 + (y^3)/5 * hx4 + e/5
  have a2 : 0 ≤ 3*x^4*y^2 + 4*x^3*y^3 - 4*x^2 - 5*x*y - y^2 := by
    have e : 0 ≤ 5*x^4*y^2 + 20*x^3*y^3 := by positivity
    linear_combination (4*x^2)/5 * h22 + (5*x*y)/5 * h31 + (y^2)/5 * hx4 + e/5
  have a3 : 0 ≤ x^3*y^2 + x^2*y^3 - x - y := by
    have h1 : 1 ≤ x^2*y^2 := by linarith
    linear_combination (x+y) * h1
  unfold mR aR
  field_simp
  have hh := mul_nonneg ht (add_nonneg (add_nonneg (add_nonneg a0 (mul_nonneg ht a1))
    (mul_nonneg (sq_nonneg t) a2)) (mul_nonneg (pow_nonneg ht 3) a3))
  unfold t at hh
  linear_combination hh

lemma m_swap (x y : ℝ) : mR x y = mR y x := by unfold mR aR; ring

lemma m_anti {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hxu : x ≤ u) (hyv : y ≤ v)
    (hx4 : 5 ≤ x^4) (hy4 : 5 ≤ y^4) : mR u v ≤ mR x y := by
  apply le_trans _ (m_left hx hy hxu hx4 hy4)
  rw [m_swap u v, m_swap u y]
  exact m_left hy (hx.trans_le hxu) hyv hy4 (hx4.trans (by gcongr))


def ai (s : Box) : I := (down (a s.1.2 s.2.2), up (a s.1.1 s.2.1))
def ji (s : Box) (J : I) : I :=
  (down (B s.1.1 s.2.1) - up (J.2*(ai s).2), up (B s.1.2 s.2.2) - down (J.1*(ai s).1))
def den (s : Box) (r c : ℚ) : ℚ := down (down (m s.1.2 s.2.2)/r)-c

lemma ca (x y : ℚ) : (a x y : ℝ) = aR x y := by simp [a,aR]
lemma cB (x y : ℚ) : (B x y : ℝ) = BR x y := by simp [B,BR,ca]
lemma cm (x y : ℚ) : (m x y : ℝ) = mR x y := by simp [m,mR,ca]
lemma cd (z : M) (g h : ℚ) : (D z g h : ℝ) = Δ z g h := by simp [D,Δ]

lemma ranges {s : Box} {x y β : ℝ} {J : I} (h0 : 0 < s.1.1) (h1 : 0 < s.2.1)
    (hs : InB s x y) (hj : InI J β) (hj0 : 0 ≤ J.1) :
    InI (ai s) (aR x y) ∧ InI (ji s J) (BR x y - β*aR x y) := by
  have hl : 0 < (s.1.1 : ℝ) := by exact_mod_cast h0
  have hk : 0 < (s.2.1 : ℝ) := by exact_mod_cast h1
  have hx := hl.trans_le hs.1.1
  have hy := hk.trans_le hs.2.1
  have ha : InI (ai s) (aR x y) := by
    refine ⟨(dl _).trans ?_, le_trans ?_ (ul _)⟩
    · rw [ca]
      exact a_anti hx hy hs.1.2 hs.2.2
    · rw [ca]
      exact a_anti hl hk hs.1.1 hs.2.1
  have hn : 0 ≤ aR x y := by unfold aR; positivity
  have hb : 0 ≤ (J.1 : ℝ) := by exact_mod_cast hj0
  have jb := hb.trans hj.1
  refine ⟨ha, ?_, ?_⟩
  · change ((down (B _ _) - up _ : ℚ) : ℝ) ≤ _
    rw [Rat.cast_sub]
    apply sub_le_sub
    · apply (dl _).trans
      rw [cB]
      exact B_mono hl hk hs.1.1 hs.2.1
    · apply le_trans _ (ul _)
      rw [Rat.cast_mul]
      exact mul_le_mul hj.2 ha.2 hn (jb.trans hj.2)
  · change _ ≤ ((up (B _ _) - down _ : ℚ) : ℝ)
    rw [Rat.cast_sub]
    apply sub_le_sub
    · apply le_trans _ (ul _)
      rw [cB]
      exact B_mono hx hy hs.1.2 hs.2.2
    · apply (dl _).trans
      rw [Rat.cast_mul]
      exact (mul_le_mul_of_nonneg_left ha.1 hb).trans (mul_le_mul_of_nonneg_right hj.1 hn)

lemma denom_le {s : Box} {x y R : ℝ} {r c : ℚ}
    (hs : InB s x y) (hx : 0 < x) (hy : 0 < y) (hx4 : 5 ≤ x^4) (hy4 : 5 ≤ y^4)
    (hr : 0 < r) (hc : 0 ≤ c) (hd : 0 < den s r c) (hR : 0 < R) (hRr : R ≤ (r:ℝ)) :
    (den s r c : ℝ) ≤ mR x y/R-(c : ℝ) := by
  let n := m s.1.2 s.2.2
  have he : 0 < down n / r := by
    have h : 0 < down (down n/r) - c := hd
    exact lt_of_lt_of_le (by linarith) (down_le (down n/r))
  have hn : 0 < down n := (div_pos_iff_of_pos_right hr).mp he
  have hp : 0 < (down n : ℝ) := by exact_mod_cast hn
  change ((down (down n/r)-c : ℚ) : ℝ) ≤ _
  rw [Rat.cast_sub]
  refine sub_le_sub ?_ le_rfl
  apply (dl _).trans
  rw [Rat.cast_div]
  refine (div_le_div_of_nonneg_left hp.le hR hRr).trans (div_le_div_of_nonneg_right ?_ hR.le)
  apply (dl _).trans
  unfold n
  rw [cm]
  exact m_anti hx hy hs.1.2 hs.2.2 hx4 hy4


set_option maxHeartbeats 1200000 in
lemma leaf_sound {s : Box} {J K b : I} {r c g h U : ℚ} {z : M}
    (hr : 0 < r) (hc : 0 ≤ c) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hj : 0 ≤ J.1) (hb : 0 ≤ b.1) (hD : 1/100 ≤ D z g h)
    (hl : leaf s J K b r c g h U z = true)
    {R β t x y κ : ℝ} (hR : 0 < R) (hRr : R ≤ (r:ℝ))
    (ht : InI b t) (hβ : InI J β) (hκ : InI K κ) (hs : InB s x y)
    (hx : 0 < x) (hy : 0 < y) (hx4 : 5 ≤ x^4) (hy4 : 5 ≤ y^4) :
    0 < mR x y/R-(c:ℝ) ∧ trace z R β c g h t x y κ ≤ (U:ℝ) := by
  let q₁ := poly p₁ b
  let q₂ := poly p₂ b
  let A := z.1.1-g*z.1.2.1^2-h*z.1.2.2^2
  let Y := z.2.1-g*z.1.2.1*z.2.2.1-h*z.1.2.2*z.2.2.2
  let H := add (add (bin (-g*z.1.2.1) q₁) (bin (-h*z.1.2.2) q₂)) (bin (-1) K)
  let b₁ := add (add q₁ (bin z.1.2.1 (ai s))) (bin z.2.2.1 (ji s J))
  let b₂ := add (add q₂ (bin z.1.2.2 (ai s))) (bin z.2.2.2 (ji s J))
  let b₀ := add (add H (bin A (ai s))) (bin Y (ji s J))
  let top := g*(absMax b₁)^2+h*(absMax b₂)^2+(absMax b₀)^2/D z g h
  have hout : 0 < s.1.1 ∧ s.1.1 ≤ s.1.2 ∧ 0 < s.2.1 ∧ s.2.1 ≤ s.2.2 ∧
      0 < den s r c ∧ up (top / den s r c) ≤ U := of_decide_eq_true hl
  obtain ⟨h₁, _, h₂, _, hd, hu⟩ := hout
  have hd' : 0 < (den s r c : ℝ) := Rat.cast_pos.mpr hd
  have hden := denom_le hs hx hy hx4 hy4 hr hc hd hR hRr
  refine ⟨hd'.trans_le hden, ?_⟩
  have hq₁ : InI q₁ (qValR p₁r t) := by rw [p₁eq]; exact poly_val _ _ hb ht
  have hq₂ : InI q₂ (qValR p₂r t) := by rw [p₂eq]; exact poly_val _ _ hb ht
  obtain ⟨ha,hj'⟩ := ranges h₁ h₂ hs hβ hj
  let u := aR x y
  let v := BR x y - β*u
  let f₁ := qValR p₁r t + (z.1.2.1:ℝ)*u + (z.2.2.1:ℝ)*v
  let f₂ := qValR p₂r t + (z.1.2.2:ℝ)*u + (z.2.2.2:ℝ)*v
  let f₀ := (z.1.1:ℝ)*u+(z.2.1:ℝ)*v-κ-(g:ℝ)*z.1.2.1*f₁-(h:ℝ)*z.1.2.2*f₂
  have hf₁ : InI b₁ f₁ := (hq₁.plus (ha.times _)).plus (hj'.times _)
  have hf₂ : InI b₂ f₂ := (hq₂.plus (ha.times _)).plus (hj'.times _)
  have hf₀ : InI b₀ f₀ := by
    have hH := ((hq₁.times (-g*z.1.2.1)).plus (hq₂.times (-h*z.1.2.2))).plus (hκ.times (-1))
    have htot := (hH.plus (ha.times A)).plus (hj'.times Y)
    convert htot using 1
    dsimp only [f₀, f₁, f₂, A, Y, v, u]
    push_cast
    ring
  have hgp := Rat.cast_nonneg (K := ℝ) |>.mpr hg
  have hhp := Rat.cast_nonneg (K := ℝ) |>.mpr hh
  have hz : 0 < Δ z (g:ℝ) (h:ℝ) := by
    rw [← cd]
    exact Rat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hD)
  let val : ℝ := (g:ℝ)*f₁^2 + (h:ℝ)*f₂^2 + f₀^2/Δ z g h
  have hv : val ≤ (top:ℝ) := by
    unfold top val
    push_cast
    rw [cd]
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hf₁.sq hgp)
        (mul_le_mul_of_nonneg_left hf₂.sq hhp)) (div_le_div_of_nonneg_right hf₀.sq hz.le)
  have hval : 0 ≤ val := by unfold val; positivity
  change val / (mR x y/R-(c:ℝ)) ≤ (U:ℝ)
  apply le_trans _ (show (up (top / den s r c) : ℝ) ≤ (U:ℝ) by exact_mod_cast hu)
  apply le_trans _ (ul _)
  rw [Rat.cast_div]
  exact (div_le_div_of_nonneg_left hval hd' hden).trans (div_le_div_of_nonneg_right hv hd'.le)


set_option maxHeartbeats 1200000 in
lemma master :
    ((314159265358/100000000000 : ℝ) < Real.pi ∧
      Real.pi < (31415926536/10000000000 : ℝ)) ∧
    (∀ (n : ℕ) (u l h : ℚ), 0 < n → 0 ≤ l → l^n ≤ u → u ≤ h^n → 0 ≤ h →
      ∀ r : ℝ, 0 ≤ r → r^n = (u : ℝ) → (l : ℝ) ≤ r ∧ r ≤ (h : ℝ)) ∧
    (∀ (r : ℚ) (j : ℕ), 1 ≤ r → r ≤ 2 →
      ((series r + (j : ℚ)*series 2 : ℚ) : ℝ) ≤ Real.log (2^j * (r : ℝ)) ∧
      Real.log (2^j * (r : ℝ)) ≤
        ((series r+error r+(j : ℚ)*(series 2+error 2) : ℚ) : ℝ)) ∧
    (∀ (s : Box) (steps : List ℕ) (jRange kRange slab : I) (r c γ₁ γ₂ U : ℚ) (z : M),
      0 < r → 0 ≤ c → 0 ≤ γ₁ → 0 ≤ γ₂ →
      0 ≤ jRange.1 → 0 ≤ slab.1 → slab.1 ≤ slab.2 →
      (decide (1/100 ≤ D z γ₁ γ₂) && (steps.foldl cutAt [s]).all
        (fun b => leaf b jRange kRange slab r c γ₁ γ₂ U z)) = true →
      1/100 ≤ Δ z (γ₁ : ℝ) (γ₂ : ℝ) ∧
      ∀ (R β t x y κ : ℝ), 0 < R → R ≤ (r : ℝ) →
        t ∈ Set.Icc (slab.1 : ℝ) (slab.2 : ℝ) →
        β ∈ Set.Icc (jRange.1 : ℝ) (jRange.2 : ℝ) →
        κ ∈ Set.Icc (kRange.1 : ℝ) (kRange.2 : ℝ) →
        x ∈ Set.Icc (s.1.1 : ℝ) (s.1.2 : ℝ) →
        y ∈ Set.Icc (s.2.1 : ℝ) (s.2.2 : ℝ) →
        0 < x → 0 < y → 5 ≤ x^4 → 5 ≤ y^4 →
        0 < (x+y)*(1-1/(x*y)^2)/(x^2+x*y+y^2)/R-(c : ℝ) ∧
        trace z R β (c : ℝ) (γ₁ : ℝ) (γ₂ : ℝ) t x y κ ≤ (U : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ?_, (fun r j hr _ => log_bound r j hr), ?_⟩
  · linarith only [Real.pi_gt_d20]
  · linarith only [Real.pi_lt_d20]
  · intro n u l h hn hl hlu huh hh r hr he
    constructor
    · apply (pow_le_pow_iff_left₀ (Rat.cast_nonneg.mpr hl) hr hn.ne').mp
      rw [he]
      exact_mod_cast hlu
    · apply (pow_le_pow_iff_left₀ hr (Rat.cast_nonneg.mpr hh) hn.ne').mp
      rw [he]
      exact_mod_cast huh
  · intro s steps J K b r c g h U z hr hc hg hh hj hb _ he
    rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
    refine ⟨?_, ?_⟩
    · rw [← cd]
      have hv := (Rat.cast_le (K := ℝ)).mpr he.1
      push_cast at hv
      exact hv
    intro R β t x y κ hR hRr ht hβ hκ hxs hys hx hy hx4 hy4
    obtain ⟨l, hl, hxy⟩ := cover [s] steps (x := x) (y := y) ⟨s, by simp, hxs, hys⟩
    have hleaf := leaf_sound hr hc hg hh hj hb he.1 (he.2 l hl)
      hR hRr (t := t) (β := β) (κ := κ) ht hβ hκ hxy hx hy hx4 hy4
    exact ⟨by simpa only [mR, aR, mul_one_div] using hleaf.1, hleaf.2⟩


end
end CertBox

set_option maxHeartbeats 1200000 in

theorem Conjectures.Tfc.RadiusRationalBoxCheckerSound : (by
  classical
  exact
    let V := ℚ × ℚ × ℚ
    let M := V × V
    let P : ℚ := 10000000
    let D := fun (z : M) (γ₁ γ₂ : ℚ) => 2*z.1.1-γ₁*z.1.2.1^2-γ₂*z.1.2.2^2
    let a := fun (x y : ℚ) => 1 / (x^2+x*y+y^2)
    let B := fun (x y : ℚ) => (x^4+x^3*y+x^2*y^2+x*y^3+y^4)*a x y
    let m := fun (x y : ℚ) => (x+y)*(1-1/(x*y)^2)*a x y

    let I := ℚ × ℚ
    let Box := I × I
    let qFloor := fun (q : ℚ) => q.num / (q.den : ℤ)
    let up := fun (q : ℚ) => ((-qFloor (-P*q) : ℤ) : ℚ) / P
    let down := fun (q : ℚ) => (qFloor (P*q) : ℚ) / P
    let bin := fun (s : ℚ) (b : I) => if 0 ≤ s then (s*b.1,s*b.2) else (s*b.2,s*b.1)
    let add := fun (b c : I) => (b.1+c.1,b.2+c.2)
    let absMax := fun (b : I) => max |b.1| |b.2|
    let qVal := fun (coeff : ℕ → ℚ) (u : ℚ) =>
      (∑ j ∈ Finset.range 5, coeff j * u^j) / 128000
    let p₁ : ℕ → ℚ := fun j => ([347758,-234360,-24444,113256,-72930] : List ℚ)[j]?.getD 0
    let p₂ : ℕ → ℚ := fun j => ([-931747,4047380,-5278266,3083652,-790075] : List ℚ)[j]?.getD 0
    let poly := fun (coeff : ℕ → ℚ) (slab : I) =>
      let v := (slab.1^2+slab.2^2)/2
      let w := (slab.2^2-slab.1^2)/2
      let err := (∑ i ∈ Finset.Ico 1 5,
        |w^i * ∑ j ∈ Finset.Ico i 5, (Nat.choose j i : ℚ)*coeff j*v^(j-i)|) / 128000
      (down (qVal coeff v-err), up (qVal coeff v+err))
    let split := fun (s : Box) =>
      if s.2.2-s.2.1 < s.1.2-s.1.1 then
        let h := down ((s.1.1+s.1.2)/2)
        [((s.1.1,h),s.2),((h,s.1.2),s.2)]
      else
        let h := down ((s.2.1+s.2.2)/2)
        [(s.1,(s.2.1,h)),(s.1,(h,s.2.2))]
    let refine := fun (boxes : List Box) (i : ℕ) =>
      match boxes[i]? with
      | none => boxes
      | some s => boxes.take i ++ split s ++ boxes.drop (i+1)
    let leaf := fun (s : Box) (jRange kRange slab : I) (R c γ₁ γ₂ U : ℚ) (z : M) =>
      let q₁ := poly p₁ slab
      let q₂ := poly p₂ slab
      let aI := (down (a s.1.2 s.2.2),up (a s.1.1 s.2.1))
      let jI := (down (B s.1.1 s.2.1)-up (jRange.2*aI.2),
        up (B s.1.2 s.2.2)-down (jRange.1*aI.1))
      let den := down (down (m s.1.2 s.2.2)/R)-c
      let A := z.1.1-γ₁*z.1.2.1^2-γ₂*z.1.2.2^2
      let J := z.2.1-γ₁*z.1.2.1*z.2.2.1-γ₂*z.1.2.2*z.2.2.2
      let H := add (add (bin (-γ₁*z.1.2.1) q₁) (bin (-γ₂*z.1.2.2) q₂)) (bin (-1) kRange)
      let v₁ := absMax (add (add q₁ (bin z.1.2.1 aI)) (bin z.2.2.1 jI))
      let v₂ := absMax (add (add q₂ (bin z.1.2.2 aI)) (bin z.2.2.2 jI))
      let v₀ := absMax (add (add H (bin A aI)) (bin J jI))
      decide (0 < s.1.1 ∧ s.1.1 ≤ s.1.2 ∧ 0 < s.2.1 ∧ s.2.1 ≤ s.2.2 ∧
        0 < den ∧ up ((γ₁*v₁^2+γ₂*v₂^2+v₀^2/D z γ₁ γ₂)/den) ≤ U)

    let p₁r : ℕ → ℝ := fun j => ([347758,-234360,-24444,113256,-72930] : List ℝ)[j]?.getD 0
    let p₂r : ℕ → ℝ := fun j => ([-931747,4047380,-5278266,3083652,-790075] : List ℝ)[j]?.getD 0
    let qValR := fun (p : ℕ → ℝ) (t : ℝ) => (∑ i ∈ Finset.range 5, p i*t^(2*i))/128000
    let aR := fun (x y : ℝ) => 1/(x^2+x*y+y^2)
    let BR := fun (x y : ℝ) => (x^4+x^3*y+x^2*y^2+x*y^3+y^4)*aR x y
    let mR := fun (x y : ℝ) => (x+y)*(1-1/(x*y)^2)*aR x y
    let Δ := fun (z : M) (γ₁ γ₂ : ℝ) =>
      2*(z.1.1 : ℝ)-γ₁*(z.1.2.1 : ℝ)^2-γ₂*(z.1.2.2 : ℝ)^2
    let trace := fun (z : M) (R β c γ₁ γ₂ t x y κ : ℝ) =>
      let h := aR x y
      let j := BR x y - β*h
      let g₀ := (z.1.1 : ℝ)*h+(z.2.1 : ℝ)*j-κ
      let g₁ := qValR p₁r t+(z.1.2.1 : ℝ)*h+(z.2.2.1 : ℝ)*j
      let g₂ := qValR p₂r t+(z.1.2.2 : ℝ)*h+(z.2.2.2 : ℝ)*j
      (γ₁*g₁^2+γ₂*g₂^2+
        (g₀-γ₁*(z.1.2.1 : ℝ)*g₁-γ₂*(z.1.2.2 : ℝ)*g₂)^2/Δ z γ₁ γ₂)/(mR x y/R-c)

    let W := fun (r : ℚ) => (r-1)/(r+1)
    let series := fun (r : ℚ) => ∑ j ∈ Finset.range 18, 2*(W r)^(2*j+1)/(2*j+1 : ℚ)
    let error : ℚ → ℚ := fun r => 2*(W r)^37/(37*(1-(W r)^2))
    ((314159265358/100000000000 : ℝ) < Real.pi ∧
      Real.pi < (31415926536/10000000000 : ℝ)) ∧
    (∀ (n : ℕ) (u l h : ℚ), 0 < n → 0 ≤ l → l^n ≤ u → u ≤ h^n → 0 ≤ h →
      ∀ r : ℝ, 0 ≤ r → r^n = (u : ℝ) → (l : ℝ) ≤ r ∧ r ≤ (h : ℝ)) ∧
    (∀ (r : ℚ) (j : ℕ), 1 ≤ r → r ≤ 2 →
      ((series r + (j : ℚ)*series 2 : ℚ) : ℝ) ≤ Real.log (2^j * (r : ℝ)) ∧
      Real.log (2^j * (r : ℝ)) ≤
        ((series r+error r+(j : ℚ)*(series 2+error 2) : ℚ) : ℝ)) ∧
    (∀ (s : Box) (steps : List ℕ) (jRange kRange slab : I) (r c γ₁ γ₂ U : ℚ) (z : M),
      0 < r → 0 ≤ c → 0 ≤ γ₁ → 0 ≤ γ₂ →
      0 ≤ jRange.1 → 0 ≤ slab.1 → slab.1 ≤ slab.2 →
      (decide (1/100 ≤ D z γ₁ γ₂) && (steps.foldl refine [s]).all
        (fun b => leaf b jRange kRange slab r c γ₁ γ₂ U z)) = true →
      1/100 ≤ Δ z (γ₁ : ℝ) (γ₂ : ℝ) ∧
      ∀ (R β t x y κ : ℝ), 0 < R → R ≤ (r : ℝ) →
        t ∈ Set.Icc (slab.1 : ℝ) (slab.2 : ℝ) →
        β ∈ Set.Icc (jRange.1 : ℝ) (jRange.2 : ℝ) →
        κ ∈ Set.Icc (kRange.1 : ℝ) (kRange.2 : ℝ) →
        x ∈ Set.Icc (s.1.1 : ℝ) (s.1.2 : ℝ) →
        y ∈ Set.Icc (s.2.1 : ℝ) (s.2.2 : ℝ) →
        0 < x → 0 < y → 5 ≤ x^4 → 5 ≤ y^4 →
        0 < (x+y)*(1-1/(x*y)^2)/(x^2+x*y+y^2)/R-(c : ℝ) ∧
        trace z R β (c : ℝ) (γ₁ : ℝ) (γ₂ : ℝ) t x y κ ≤ (U : ℝ))) := by
  intro V M P D a B m I Box qFloor up down bin add absMax qVal p₁ p₂ poly splitBox cut
  have hcut : cut = CertBox.cutAt := by
    funext l i
    unfold cut CertBox.cutAt
    cases h : l[i]? <;> rfl
  rw [hcut]
  exact CertBox.master
