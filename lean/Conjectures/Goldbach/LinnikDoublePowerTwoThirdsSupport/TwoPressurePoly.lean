import Conjectures.Goldbach.LinnikDoublePowerTwoThirdsSupport.TwoPressureRowsCert

/- TwoPressureLogTable -/
section

/-!
Integer checks for the logarithm grid. A common denominator clears all twelve
odd powers in the logarithm series. The remaining tail is at most three
times the twenty-fifth power of the argument on [0, 1/3].
-/

namespace Lin2.Pressure.LogGrid
open Finset

private def weight : ℕ := 316234143225

private def numer (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => numer a b i + 2 * (weight / (2*i+1)) * a^(2*i+1) * b^(25-(2*i+1))

private def valid (j : ℕ) : Prop :=
  let a := j - 512
  let b := j + 512
  let den := weight * b ^ 25
  let mid := numer a b 12
  tab j false * den ≤ 100000000 * mid ∧
    100000000 * (mid + 3 * weight * a ^ 25) ≤ tab j true * den

private instance (j : ℕ) : Decidable (valid j) := by unfold valid; infer_instance

private theorem verified : ∀ i : Fin 513, valid (512 + i.val) := by decide +kernel

private theorem weight_dvd {i : ℕ} (hi : i < 12) : 2*i+1 ∣ weight := by
  have h : ∀ j : Fin 12, 2*j.val+1 ∣ weight := by decide +kernel
  exact h ⟨i, hi⟩

private theorem numer_eval (a b : ℕ) (hb : 0 < b) (n : ℕ) (hn : n ≤ 12) :
    (numer a b n : ℝ) = (weight:ℝ) * (b:ℝ)^25 *
      (2 * ∑ i ∈ range n, ((a:ℝ)/b)^(2*i+1) / (2*(i:ℝ)+1)) := by
  have hb' : (b:ℝ) ≠ 0 := by positivity
  induction n with
  | zero => simp [numer]
  | succ n ih =>
    rw [numer, Nat.cast_add, ih (by omega), sum_range_succ, mul_add 2, mul_add]
    congr 1
    have hc : ((weight / (2*n+1) : ℕ) : ℝ) = (weight:ℝ) / (2*(n:ℝ)+1) := by
      rw [Nat.cast_div (weight_dvd (by omega)) (by positivity : ((2*n+1:ℕ):ℝ) ≠ 0)]
      push_cast
      rfl
    have he : (b:ℝ)^25 = (b:ℝ)^(25-(2*n+1)) * (b:ℝ)^(2*n+1) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : 2*n+1 ≤ 25)]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hc, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, he, div_pow]
    field_simp

private theorem analytic {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/3) :
    let m := 2 * ∑ i ∈ range 12, x^(2*i+1) / (2*(i:ℝ)+1)
    m ≤ Real.log ((1+x)/(1-x)) ∧ Real.log ((1+x)/(1-x)) ≤ m + 3 * x^25 := by
  have hx : x < 1 := by linarith
  have ht : 2 * (x^25 / (1-x^2)) ≤ 3 * x^25 := by
    have hsq : x^2 ≤ 1/9 := by nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1-x^2)]
    rw [mul_assoc, mul_comm (x^25), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  dsimp only
  constructor
  · linarith [Real.sum_range_le_log_div h0 hx 12]
  · have hu := Real.log_div_le_sum_range_add h0 hx 12
    rw [show 2 * 12 + 1 = (25 : ℕ) by decide] at hu
    linarith

theorem tab_bound {j : ℕ} (h : 512 ≤ j) (h' : j ≤ 1024) :
    (tab j false : ℝ) ≤ 100000000 * Real.log ((j:ℝ)/512) ∧
      100000000 * Real.log ((j:ℝ)/512) ≤ (tab j true : ℝ) := by
  let a := j-512
  let b := j+512
  let x := (a:ℝ)/b
  let D := (weight:ℝ)*(b:ℝ)^25
  have hb : 0 < b := by unfold b; omega
  have hD : 0 < D := by unfold D weight; positivity
  have hval : valid j := by
    simpa only [Nat.add_sub_of_le h] using verified ⟨j-512, by omega⟩
  have hlow : (tab j false : ℝ) * D ≤ 100000000 * (numer a b 12 : ℝ) := by
    unfold D
    exact_mod_cast hval.1
  have hupp : 100000000 * ((numer a b 12 : ℝ) + 3 * weight * (a:ℝ)^25)
      ≤ (tab j true : ℝ) * D := by
    unfold D
    exact_mod_cast hval.2
  have hl : x ≤ 1/3 := by
    rw [show x = (a:ℝ)/b from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show a * 3 ≤ 1 * b by unfold a b; omega)
  have heq : (1+x)/(1-x) = (j:ℝ)/512 := by
    have hx : x = ((j:ℝ)-512)/((j:ℝ)+512) := by
      unfold x a b
      rw [Nat.cast_sub h]
      push_cast
      rfl
    rw [div_eq_iff (by linarith : 1-x ≠ 0), hx]
    field_simp
    ring
  have hx : 0 ≤ x := by unfold x; positivity
  obtain ⟨hxl,hxu⟩ := analytic hx hl
  rw [heq] at hxl hxu
  have hc : (numer a b 12 : ℝ) =
      D * (2 * ∑ i ∈ range 12, x^(2*i+1) / (2*(i:ℝ)+1)) := numer_eval a b hb 12 le_rfl
  have ht : 3 * (weight:ℝ) * (a:ℝ)^25 = D * (3 * x^25) := by
    have hb25 : (b:ℝ)^25 ≠ 0 := by positivity
    unfold x D
    rw [div_pow, mul_comm 3 (weight:ℝ), mul_assoc (weight:ℝ) ((b:ℝ)^25),
      mul_left_comm ((b:ℝ)^25), mul_div_cancel₀ _ hb25, mul_assoc]
  rw [hc] at hlow hupp
  rw [ht, ← mul_add] at hupp
  constructor
  · apply le_of_mul_le_mul_right _ hD
    refine hlow.trans ?_
    rw [mul_comm (100000000 * Real.log _), mul_left_comm D 100000000]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxl hD.le) (by norm_num)
  · apply le_of_mul_le_mul_right _ hD
    refine le_trans ?_ hupp
    rw [mul_comm (100000000 * Real.log _), mul_left_comm D 100000000]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxu hD.le) (by norm_num)

end Lin2.Pressure.LogGrid

end

/- TwoPressureLog -/
section

/-! Directed logarithms of positive rational inputs. After normalizing by
a power of two, we split off a grid value and use tangent bounds on the
remaining logarithm. Only integer operations enter the numerical tests. -/

namespace Lin2.Pressure

namespace LogGrid

private theorem increment {n v : ℕ} (hv : 0 < v) (h : v ≤ n) :
    let w := 100000000 * (n-v)
    ((w / n : ℕ) : ℝ) ≤ 100000000 * Real.log ((n:ℝ)/v) ∧
      100000000 * Real.log ((n:ℝ)/v) ≤ (((w + v - 1) / v : ℕ) : ℝ) := by
  let w := 100000000 * (n-v)
  have hn : 0 < n := hv.trans_le h
  have hv' : (v:ℝ) ≠ 0 := by positivity
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hw : (w:ℝ) = 100000000 * ((n:ℝ)-v) := by unfold w; rw [Nat.cast_mul, Nat.cast_sub h]; rfl
  have h1 : ((w/n:ℕ):ℝ) ≤ (w:ℝ)/n := by
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
    exact_mod_cast Nat.div_mul_le_self w n
  have h2 : (w:ℝ)/v ≤ (((w + v - 1) / v : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < (v:ℝ))]
    have hlt := Nat.lt_div_mul_add (a := w+v-1) hv
    exact_mod_cast (show w ≤ (w+v-1)/v*v by omega)
  constructor
  · refine h1.trans ?_
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < (v:ℝ)/n)
    rw [Real.log_div hv' hn'] at hl
    rw [hw, mul_div_assoc, Real.log_div hn' hv']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [sub_div, div_self hn']
    linarith
  · refine le_trans ?_ h2
    rw [hw, mul_div_assoc, sub_div, div_self hv']
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (by norm_num)

theorem base_bound {a d : ℕ} (hd : 0 < d) (ha : d ≤ a) (hh : a < d*2) :
    (base a d false:ℝ) ≤ 100000000 * Real.log ((a:ℝ)/d) ∧
      100000000 * Real.log ((a:ℝ)/d) ≤ (base a d true:ℝ) := by
  let n := a * 512
  let j := n / d
  let v := j * d
  have hj : 512 ≤ j := by
    unfold j n
    rw [Nat.le_div_iff_mul_le hd]
    omega
  have hj' : j < 1024 := by
    unfold j n
    rw [Nat.div_lt_iff_lt_mul hd]
    omega
  have hjp : 0 < j := by omega
  have hv : 0 < v := by unfold v; positivity
  have h : v ≤ n := Nat.div_mul_le_self n d
  have he : Real.log ((a:ℝ)/d) =
      Real.log ((j:ℝ)/512) + Real.log ((n:ℝ)/v) := by
    have hn := hv.trans_le h
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    unfold n v
    push_cast
    field_simp
  obtain ⟨htl, htu⟩ := tab_bound hj hj'.le
  obtain ⟨hil, hiu⟩ := increment hv h
  rw [he, mul_add]
  simp only [base, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]
  exact ⟨add_le_add htl hil, add_le_add htu hiu⟩

theorem two_bound :
    (two false:ℝ) ≤ 100000000 * Real.log 2 ∧ 100000000 * Real.log 2 ≤ (two true:ℝ) := by
  have hl : tab 1024 false = two false := by decide +kernel
  have hu : tab 1024 true = two true := by decide +kernel
  have h := tab_bound (j := 1024) (by decide) le_rfl
  rwa [hl, hu, show (↑(1024:ℕ) : ℝ)/512 = 2 by norm_num] at h

private theorem shifted {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Real.log (↑(n <<< k) : ℝ) = Real.log n + (k:ℝ) * Real.log 2 := by
  rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]

private theorem scaled_two (k : ℕ) :
    (k:ℝ) * two false ≤ (k:ℝ) * (100000000 * Real.log 2) ∧
      (k:ℝ) * (100000000 * Real.log 2) ≤ (k:ℝ) * two true :=
  ⟨mul_le_mul_of_nonneg_left two_bound.1 (by positivity),
    mul_le_mul_of_nonneg_left two_bound.2 (by positivity)⟩

theorem code_bound {a d : ℕ} (ha : 0 < a) (hd : 0 < d) :
    (code a d false : ℝ) ≤ 100000000 * Real.log ((a:ℝ)/d) ∧
      100000000 * Real.log ((a:ℝ)/d) ≤ (code a d true : ℝ) := by
  by_cases h : d ≤ a
  · let k := (a/d).log2
    have hd' : 0 < d <<< k := by rw [Nat.shiftLeft_eq]; positivity
    have hlo : d <<< k ≤ a := by
      rw [Nat.shiftLeft_eq, mul_comm]
      exact (Nat.le_div_iff_mul_le hd).mp (Nat.log2_self_le (Nat.div_pos h hd).ne')
    have hhi : a < (d <<< k)*2 := by
      rw [Nat.shiftLeft_eq, mul_assoc, ← pow_succ, mul_comm]
      exact (Nat.div_lt_iff_lt_mul hd).mp Nat.lt_log2_self
    have he : 100000000 * Real.log ((a:ℝ)/d) =
        100000000 * Real.log ((a:ℝ)/(d <<< k : ℕ)) + (k:ℝ) * (100000000 * Real.log 2) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), shifted hd]
      ring
    obtain ⟨hl, hu⟩ := base_bound hd' hlo hhi
    rw [he]
    simp only [code, ite_eq_left h, Int.cast_natCast]
    simp only [Nat.cast_add, Nat.cast_mul]
    exact ⟨add_le_add hl (scaled_two k).1, add_le_add hu (scaled_two k).2⟩
  · let k := ((d-1)/a).log2 + 1
    have ha' : 0 < a <<< k := by rw [Nat.shiftLeft_eq]; positivity
    have hlo : d ≤ a <<< k := by
      rw [Nat.shiftLeft_eq, mul_comm]
      have hh : d-1 < 2^k * a := (Nat.div_lt_iff_lt_mul ha).mp Nat.lt_log2_self
      omega
    have hhi : a <<< k < d*2 := by
      have h0 : 0 < (d-1)/a := Nat.div_pos (by omega) ha
      have hh := (Nat.le_div_iff_mul_le ha).mp (Nat.log2_self_le h0.ne')
      rw [Nat.shiftLeft_eq, show k = ((d-1)/a).log2 + 1 from rfl, pow_succ,
        ← mul_assoc, mul_comm a]
      omega
    have he : 100000000 * Real.log ((a:ℝ)/d) =
        100000000 * Real.log ((↑(a <<< k):ℝ)/d) - (k:ℝ) * (100000000 * Real.log 2) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity), shifted ha]
      ring
    obtain ⟨hl, hu⟩ := base_bound hd hlo hhi
    rw [he]
    simp only [code, ite_eq_right h, Int.subNatNat_eq_coe, Int.cast_sub, Int.cast_natCast,
      Bool.not_false, Bool.not_true]
    simp only [Nat.cast_mul]
    exact ⟨sub_le_sub hl (scaled_two k).2, sub_le_sub hu (scaled_two k).1⟩

end LogGrid

private theorem logZ_sandwich {a d : ℤ} (ha : 0 < a) (hd : 0 < d) :
    (logLo a d : ℝ) ≤ 100000000 * Real.log ((a:ℝ)/d) ∧
      100000000 * Real.log ((a:ℝ)/d) ≤ (logUp a d : ℝ) := by
  have h := LogGrid.code_bound (by omega : 0 < a.toNat) (by omega : 0 < d.toNat)
  rw [← Int.cast_natCast (R := ℝ) a.toNat, Int.toNat_of_nonneg ha.le,
    ← Int.cast_natCast (R := ℝ) d.toNat, Int.toNat_of_nonneg hd.le] at h
  exact h

theorem logUp_bound {a d : ℤ} (ha : 0 < a) (hd : 0 < d) :
    Real.log ((a:ℝ)/d) ≤ (logUp a d:ℝ)/100000000 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100000000), mul_comm]
  exact (logZ_sandwich ha hd).2

theorem logLo_bound {a d : ℤ} (ha : 0 < a) (hd : 0 < d) :
    (logLo a d:ℝ)/100000000 ≤ Real.log ((a:ℝ)/d) := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100000000), mul_comm]
  exact (logZ_sandwich ha hd).1

end Lin2.Pressure

end

/- TwoPressureRowsReal -/
section

/-! Soundness of the interval chain and of the unit-circle tangent. -/

namespace Lin2.Pressure.Rows
noncomputable section

def coord (y : ℤ) : ℝ := (y : ℝ) / 100000000

def price (H : ℤ) : ℝ := (H : ℝ) / 1000000000000000

theorem coord_mono : StrictMono coord := by
  intro a b hab
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr hab) (by norm_num)

theorem coord_root (p : ℤ × ℕ) : coord (root p) = rt p := by
  unfold coord root rt
  push_cast
  ring

theorem coord_S : coord S = 1 := by norm_num [coord, S]

theorem coord_neg_S : coord (-S) = -1 := by norm_num [coord, S]

private theorem up_le {a d : ℤ} (hd : d ≠ 0) : (a : ℝ) / d ≤ (up a d : ℝ) := by
  unfold up
  split_ifs with h
  · have hh : (0:ℝ) < d := by exact_mod_cast h
    rw [Int.cast_neg, div_le_iff₀ hh, neg_mul, le_neg]
    have hq := Int.ediv_mul_le (-a) hd
    exact_mod_cast hq
  · have hneg : d < 0 := lt_of_le_of_ne (le_of_not_gt h) hd
    have hh : (d:ℝ) < 0 := by exact_mod_cast hneg
    rw [Int.cast_neg, div_le_iff_of_neg hh, neg_mul, ← mul_neg]
    have hq := Int.ediv_mul_le a (neg_ne_zero.mpr hd)
    exact_mod_cast hq

private theorem from_upper {ps : Roots} {f : ℤ × ℕ → ℝ} {g : ℤ × ℕ → ℤ}
    (h : ∀ p ∈ ps, 100000000 * f p ≤ (g p : ℝ)) :
    100000000 * (ps.map f).sum ≤ ((ps.map g).sum : ℤ) := by
  rw [← List.sum_map_mul_left, Int.cast_list_sum, List.map_map]
  exact List.sum_le_sum h

section

private theorem logI_bound {ps : Roots} {y : ℤ} (hy : ∀ p ∈ ps, y ≠ root p) :
    100000000 * logAt ps (coord y) ≤ (logI ps y : ℝ) := by
  apply from_upper
  intro p hp
  have he : |coord y - rt p| = (↑|y - root p| : ℝ)/S := by
    rw [← coord_root]
    simp only [coord, ← sub_div, abs_div, Int.cast_abs, Int.cast_sub]
    norm_num [S]
  have hh := logUp_bound (abs_pos.mpr (sub_ne_zero.mpr (hy p hp))) (show (0:ℤ) < S by decide)
  rw [he, Int.cast_mul, Int.cast_natCast, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (Nat.cast_nonneg _)

private theorem realI_bound {ps : Roots} {y x r h H : ℤ}
    (hy : ∀ p ∈ ps, y ≠ root p) (hb : realI ps y x r h ≤ H) :
    realCost ps (coord y) (coord x) r h ≤ 10000000 * price H := by
  have hlog := logI_bound hy
  have htan : 100000000 * tanAt ps (coord y) (coord x) ≤ (tanI ps y x : ℝ) := by
    apply from_upper
    intro p hp
    refine le_trans ?_ (up_le (sub_ne_zero.mpr (hy p hp)))
    rw [← coord_root]
    unfold coord S
    push_cast
    rw [← sub_div, ← sub_div, div_div_eq_mul_div, mul_div_assoc', mul_div_assoc']
    exact le_of_eq (by ring)
  have hbr := (Int.cast_le (R := ℝ)).mpr hb
  simp only [realI, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at hbr
  unfold realCost price
  unfold coord at *
  linarith only [hlog, htan, hbr]

private theorem distances {ps : Roots} {g : Gap} {l : ℤ} (hl : l < g.y) (hb : g.y < g.b)
    (hs : ∀ p ∈ ps, root p ≤ l ∨ g.b ≤ root p) :
    ∀ p ∈ ps, g.y ≠ root p := by
  intro p hp
  rcases hs p hp with hp' | hp'
  · exact (lt_of_le_of_lt hp' hl).ne'
  · exact (lt_of_lt_of_le hb hp').ne

private theorem intervals {i : ℕ} {ps : Roots} {H l : ℤ} {gs : List Gap}
    (hs : chain i ps H l gs = true) (x : ℝ) (hl : coord l ≤ x) (hl1 : coord l < 1) (hx : x ≤ 1) :
    ∃ a b y : ℝ, ∃ r h : ℤ, (r,h) ∈ charges i ∧
      a ≤ x ∧ x ≤ b ∧ a < y ∧ y < b ∧ (∀ p ∈ ps, rt p ≤ a ∨ b ≤ rt p) ∧
      realCost ps y a r h ≤ 10000000 * price H ∧
      realCost ps y b r h ≤ 10000000 * price H := by
  induction gs generalizing l with
  | nil =>
    change decide (S ≤ l) = true at hs
    have hs' := coord_mono.monotone (of_decide_eq_true hs)
    rw [coord_S] at hs'
    exact False.elim (by linarith)
  | cons g gs ih =>
    simp only [chain, Bool.and_eq_true] at hs
    rcases le_or_gt x (coord g.b) with hxb | hbx
    · have h := hs.1
      simp only [Gap.check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨⟨hm, hly, hyb⟩, hside⟩, h1⟩, h2⟩ := h
      have hy := distances hly hyb hside
      refine ⟨coord l, coord g.b, coord g.y, g.r, g.h, hm, hl, hxb, coord_mono hly,
        coord_mono hyb, ?_, realI_bound hy h1, realI_bound hy h2⟩
      intro p hp
      rw [← coord_root]
      exact (hside p hp).imp (fun h => coord_mono.monotone h) (fun h => coord_mono.monotone h)
    · exact ih hs.2 hbx.le (hbx.trans_le hx)

theorem chain_sound {i : ℕ} {ps : Roots} {H : ℤ} {gs : List Gap}
    (hs : chain i ps H (-S) gs = true) : RealOK i ps (price H) := by
  intro x hl hx
  exact intervals hs x (coord_neg_S.trans_le hl) (by rw [coord_neg_S]; norm_num) hx

private theorem dist_cast (p : ℤ × ℕ) (y : ℤ) :
    dsq p (coord y) = (distI p y : ℝ) / (↑(S*S) : ℝ) := by
  rw [dsq, ← coord_root]
  unfold distI coord S
  push_cast
  ring

private theorem circleI_bound {ps : Roots} {y x E : ℤ}
    (hd : ∀ p ∈ ps, 0 < distI p y) (hb : circleI ps y x ≤ 2 * E) :
    circleCost ps (coord y) (coord x) ≤ 2 * 10000000 * price E := by
  have hlog : 100000000 * (ps.map fun p => (p.2:ℝ) * Real.log (dsq p (coord y))).sum ≤
      ((ps.map fun p => (p.2 : ℤ) * logUp (distI p y) (S*S)).sum : ℤ) := by
    apply from_upper
    intro p hp
    have hh := logUp_bound (hd p hp) (show (0:ℤ) < S*S by decide)
    rw [Int.cast_mul, Int.cast_natCast, dist_cast, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh]) (Nat.cast_nonneg _)
  have htan : 100000000 * (ps.map fun p =>
      -2*rt p * (p.2:ℝ) * (coord x - coord y) / dsq p (coord y)).sum ≤
      ((ps.map fun p =>
        up (-2 * root p * S * (p.2 : ℤ) * (x-y)) (distI p y)).sum : ℤ) := by
    apply from_upper
    intro p hp
    refine le_trans ?_ (up_le (hd p hp).ne')
    rw [dist_cast, ← coord_root]
    unfold coord S
    push_cast
    rw [div_div_eq_mul_div, mul_div_assoc']
    exact le_of_eq (by ring)
  have hbr := (Int.cast_le (R := ℝ)).mpr hb
  rw [circleI, Int.cast_add, Int.cast_mul, Int.cast_ofNat] at hbr
  unfold circleCost price
  linarith only [hlog, htan, hbr]

theorem arc_sound {ps : Roots} {y E : ℤ} (hs : arc ps y E = true) :
    CircleOK ps (price E) := by
  simp only [arc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨hy,hy'⟩,hd⟩,h1⟩,h2⟩ := hs
  refine ⟨coord y, coord_neg_S.symm.trans_lt (coord_mono hy),
    (coord_mono hy').trans_eq coord_S, ?_, ?_⟩
  · simpa only [coord_neg_S] using circleI_bound hd h1
  · simpa only [coord_S] using circleI_bound hd h2

end
end
end Lin2.Pressure.Rows

end

/- TwoPressurePoly -/
section

/-! Tangent estimates for sparse polynomials with integer root multiplicities.
The estimates also hold at a root: only the reference values are logged. -/

namespace Lin2.Pressure
open Polynomial
noncomputable section

def rawPoly : Roots → Polynomial ℝ
  | [] => 1
  | p :: ps => (X - C (rt p)) ^ p.2 * rawPoly ps

private theorem affine_le (f : ℝ → ℝ) {a x b H : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hab : a < b) (hl : f a ≤ H) (hr : f b ≤ H)
    (he : (b-a)*f x = (b-x)*f a + (x-a)*f b) : f x ≤ H := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
  rw [he]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hb))
    (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr ha))).trans_eq (by ring)

private theorem tangent_pow {v w : ℝ} (hv : 0 ≤ v) (hw : 0 < w) (n : ℕ) :
    v^n ≤ Real.exp ((n:ℝ)*Real.log w + (n:ℝ)*(v-w)/w) := by
  have h : v ≤ Real.exp (Real.log w + (v-w)/w) := by
    rw [Real.exp_add, Real.exp_log hw, ← div_le_iff₀' hw]
    exact (show v/w = (v-w)/w + 1 by field_simp; ring).le.trans (Real.add_one_le_exp _)
  rw [show (n:ℝ)*Real.log w + (n:ℝ)*(v-w)/w = n*(Real.log w + (v-w)/w) by ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ hv h n

private theorem factor_real {a b x y : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hay : a < y) (hyb : y < b) (p : ℤ × ℕ) (hp : rt p ≤ a ∨ b ≤ rt p) :
    |x - rt p|^p.2 ≤
      Real.exp ((p.2 : ℝ) * Real.log |y-rt p| + (p.2:ℝ) * (x-y)/(y-rt p)) := by
  have h : y - rt p ≠ 0 := by rcases hp with h|h <;> linarith
  refine (tangent_pow (abs_nonneg _) (abs_pos.mpr h) p.2).trans_eq ?_
  congr 2
  rcases hp with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.trans hax)),
      abs_of_nonneg (sub_nonneg.mpr (h.trans hay.le))]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (hxb.trans h)),
      abs_of_nonpos (sub_nonpos.mpr (hyb.le.trans h)), div_neg]
    ring

private theorem poly_real (ps : Roots) {a b x y : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (hay : a < y) (hyb : y < b) (hp : ∀ p ∈ ps, rt p ≤ a ∨ b ≤ rt p) :
    |(rawPoly ps).eval x| ≤ Real.exp (logAt ps y + tanAt ps y x) := by
  induction ps with
  | nil => simp [rawPoly, logAt, tanAt]
  | cons p ps ih =>
    rw [rawPoly, eval_mul, eval_pow, eval_sub, eval_X, eval_C, abs_mul, abs_pow]
    refine (mul_le_mul (factor_real hax hxb hay hyb p (hp p (by simp)))
      (ih fun p' hp' => hp p' (List.mem_cons_of_mem _ hp')) (abs_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    simp only [logAt, tanAt, List.map_cons, List.sum_cons]
    congr 1
    ring

private theorem tanAt_eq (ps : Roots) (a b x y : ℝ) :
    (b-a)*tanAt ps y x = (b-x)*tanAt ps y a + (x-a)*tanAt ps y b := by
  unfold tanAt
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

theorem RealOK.eval {i : ℕ} {ps : Roots} {H : ℝ} (ht : RealOK i ps H)
    (x : ℝ) (hx : |x| ≤ 1) :
    ∃ r h : ℤ, (r,h) ∈ charges i ∧ |(rawPoly ps).eval x| ≤
      Real.exp (10000000 * (H + (r:ℝ)/100*x - (h:ℝ)/100000000)) := by
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  obtain ⟨a,b,y,r,h,hmem,hax,hxb,hay,hyb,hp,ha,hb⟩ := ht x hl hr
  refine ⟨r,h,hmem,(poly_real ps hax hxb hay hyb hp).trans (Real.exp_le_exp.mpr ?_)⟩
  have hc := affine_le (fun z => realCost ps y z r h) hax hxb (hay.trans hyb) ha hb (by
    simp only [realCost]
    linear_combination tanAt_eq ps a b x y)
  unfold realCost at hc
  linarith only [hc]

private theorem poly_ge (ps : Roots) {y x : ℝ} (hy : ∀ p ∈ ps, rt p < y) (hx : y ≤ x) :
    Real.exp (logAt ps y) ≤ (rawPoly ps).eval x := by
  induction ps with
  | nil => simp [rawPoly, logAt]
  | cons p ps ih =>
    have hp : 0 < y - rt p := sub_pos.mpr (hy p (by simp))
    rw [rawPoly, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    have hi := ih (fun p' hp' => hy p' (List.mem_cons_of_mem _ hp'))
    rw [show logAt (p::ps) y = p.2 * Real.log |y - rt p| + logAt ps y by simp [logAt],
      Real.exp_add, Real.exp_nat_mul, Real.exp_log (abs_pos.mpr hp.ne'), abs_of_pos hp]
    exact mul_le_mul (pow_le_pow_left₀ hp.le (sub_le_sub_right hx _) _)
      hi (Real.exp_pos _).le (pow_nonneg (hp.le.trans (by linarith)) _)

theorem LowerOK.eval {ps : Roots} {D x₀ : ℝ} (ht : LowerOK ps D x₀)
    (x : ℝ) (hx : x₀ ≤ x) : Real.exp (10000000*D) ≤ (rawPoly ps).eval x := by
  obtain ⟨y,hy,hp,hd⟩ := ht
  exact (Real.exp_le_exp.mpr hd).trans (poly_ge ps hp (hy.trans hx))

private theorem factor_circle (p : ℤ × ℕ) {y : ℝ} (h₁ : -1 < y) (h₂ : y < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (‖z - (rt p : ℂ)‖^2)^p.2 ≤
    Real.exp ((p.2:ℝ)*Real.log (dsq p y) + -2*rt p*(p.2:ℝ)*(z.re-y)/dsq p y) := by
  have hp : 0 < dsq p y := by
    unfold dsq
    nlinarith only [sq_nonneg (rt p - y),
      mul_pos (show 0 < 1+y by linarith) (sub_pos.mpr h₂)]
  have hnorm : ‖z - (rt p : ℂ)‖^2 = dsq p z.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq, hz,
      Complex.normSq_ofReal, dsq]
    simp only [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    ring
  refine (tangent_pow (sq_nonneg _) hp p.2).trans_eq ?_
  rw [hnorm]
  congr 2
  unfold dsq
  ring

private theorem poly_circle (ps : Roots) {y : ℝ} (h₁ : -1 < y) (h₂ : y < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖((rawPoly ps).map (algebraMap ℝ ℂ)).eval z‖^2 ≤ Real.exp (circleCost ps y z.re) := by
  induction ps with
  | nil => simp [rawPoly, circleCost]
  | cons p ps ih =>
    rw [rawPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, eval_mul, eval_pow, eval_sub, eval_X, eval_C,
      norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm p.2 2, pow_mul]
    refine (mul_le_mul (factor_circle p h₁ h₂ hz) ih (sq_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    simp only [circleCost, List.map_cons, List.sum_cons]
    congr 1
    ring

private theorem circleCost_eq (ps : Roots) (a b x y : ℝ) :
    (b-a)*circleCost ps y x =
      (b-x)*circleCost ps y a + (x-a)*circleCost ps y b := by
  unfold circleCost
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

theorem CircleOK.eval {ps : Roots} {E : ℝ} (ht : CircleOK ps E) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((rawPoly ps).map (algebraMap ℝ ℂ)).eval z‖ ≤ Real.exp (10000000*E) := by
  obtain ⟨y,h₁,h₂,hl,hr⟩ := ht
  obtain ⟨ha,hb⟩ := abs_le.mp ((Complex.abs_re_le_norm z).trans_eq hz)
  have he := affine_le (circleCost ps y) ha hb (by norm_num) hl hr (circleCost_eq _ _ _ _ _)
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
  rw [sq (Real.exp _), ← Real.exp_add]
  exact (poly_circle ps h₁ h₂ hz).trans (Real.exp_le_exp.mpr (he.trans_eq (by ring)))

end
end Lin2.Pressure

end
