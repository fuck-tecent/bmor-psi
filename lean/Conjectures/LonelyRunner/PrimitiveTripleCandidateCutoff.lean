import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
open scoped Classical
namespace LRcut
private noncomputable def f : ℕ → ℤ := fun n => (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
private noncomputable def J : ℕ → ℕ → ℚ := fun x y =>
      let a := min x y / Nat.gcd x y
      let b := max x y / Nat.gcd x y
      ((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400 * (a : ℚ) * b)
private abbrev hit : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c h =>
      ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (c : ℤ) ∣ (h : ℤ)*a + j*b ∨ (c : ℤ) ∣ (h : ℤ)*b + j*a
private noncomputable def rad : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      (((Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)).min).untopD 0
private noncomputable def prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
private noncomputable def normSet : Finset ℕ → Finset ℕ := fun T => T.image (fun x => x / T.gcd id)
private noncomputable def gc : ℕ → ℕ → ℚ := fun x y =>
      let d := Nat.gcd x y
      J x y * (↑((d+9)/10) : ℚ) / d
private noncomputable def U₀ : ℕ → ℕ → ℕ → ℚ := fun a b c => min (gc a b) (min (gc a c) (gc b c))
private noncomputable def top : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      max (J a b + J a c) (max (J a b + J b c) (J a c + J b c))
private noncomputable def D := ((Finset.Icc 1 156) ×ˢ (Finset.Icc 1 156)).filter (fun xy : ℕ × ℕ =>
      xy.1 * xy.2 ≤ 156 ∧ xy.1 ≠ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧ J xy.1 xy.2 < 21/2500)
private noncomputable def bases := (((D ×ˢ D).filter (fun z => z.1 ≠ z.2)).image (fun z =>
      normSet {z.1.2*z.2.2, z.1.1*z.2.2, z.2.1*z.1.2}))
private noncomputable def mx : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      max (Nat.gcd a b) (max (Nat.gcd a c) (Nat.gcd b c))
private noncomputable def L : ℕ → ℕ → ℚ := fun c h =>
      (↑((h+4)/5 * ((c+10*h-1)/(10*h))) : ℚ) / (10*(c : ℚ))
private noncomputable def U : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      let u := U₀ a b c
      let v := if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then min u (1/(10*(c : ℚ))) else u
      if a + b ≠ c ∧ mx a b c ≤ 2 then min v (L c (rad a b c)) else v
private noncomputable def cand : ℕ → ℕ → ℕ → Prop := fun a b c =>
      prim a b c ∧ a+b ≠ c ∧ top a b c - U a b c < 7/500
private noncomputable def budget : ℕ → ℚ := fun c =>
      7/500 + (((Finset.Icc 2 (Nat.sqrt c)).image (L c)).max).unbotD 0
private noncomputable def gen : ℕ → ℕ → ℕ → Prop := fun a b c =>
      (3 ≤ mx a b c ∧ ({a,b,c} : Finset ℕ) ∈ bases) ∨
      (mx a b c ≤ 2 ∧ 4 ≤ c ∧ c < 400 ∧
        2*min (J a c) (J b c) < budget c ∧ top a b c < budget c ∧
        top a b c < 7/500 + U₀ a b c)


private theorem lineBound {c h : ℕ} (hc : 400 ≤ c) (ha : 2 ≤ h) (hb : h ≤ Nat.sqrt c) :
    L c h ≤ (1:ℚ)/200 + 1/(10*(c:ℚ)) := by
  let q := (c + 10*h - 1) / (10*h)
  have div : 10 * (h * q) ≤ c + 10*h := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_div_le _ _).trans (Nat.sub_le _ _)
  have bound : 20 * ((h+4)/5 * q) ≤ c + 20 := by
    by_cases hh : h ≤ 5
    · have e : (h + 4) / 5 = 1 := by omega
      rw [e, one_mul]
      have m := Nat.mul_le_mul_right q (show 2 ≤ h by omega)
      by_cases h2 : h = 2
      · omega
      · have n := Nat.mul_le_mul_right q (show 3 ≤ h by omega)
        omega
    · have hs : h * h ≤ c := (Nat.mul_self_le_mul_self hb).trans (Nat.sqrt_le c)
      have ht : 20 * h ≤ c := by
        by_cases ht : h ≤ 20
        · omega
        · exact (Nat.mul_le_mul_right h (show 20 ≤ h by omega)).trans hs
      have term : 3 * (((h+4)/5) * q) ≤ h * q := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right q (by omega)
      omega
  have real : 20 * (↑((h+4)/5*q) : ℚ) ≤ (c:ℚ) + 20 := by exact_mod_cast bound
  have cp : 0 < (c:ℚ) := by exact_mod_cast (show 0 < c by omega)
  change (↑((h+4)/5*q) : ℚ) / (10*(c:ℚ)) ≤ _
  field_simp
  linarith only [real]


private theorem radBudget (a b c : ℕ) :
    7/500 + L c (rad a b c) ≤ budget c := by
  let S := Finset.Icc 2 (Nat.sqrt c)
  let H := S.filter (hit a b c)
  let B := S.image (L c)
  unfold budget
  apply add_le_add_right
  change L c (H.min.untopD 0) ≤ B.max.unbotD 0
  by_cases hh : H.Nonempty
  · have hm := (Finset.mem_filter.mp (H.min'_mem hh)).1
    have hmax : L c (H.min' hh) ∈ B := Finset.mem_image_of_mem _ hm
    rw [← Finset.coe_min' hh, WithTop.untopD_coe,
      ← Finset.coe_max' (show B.Nonempty from ⟨_, hmax⟩), WithBot.unbotD_coe]
    exact Finset.le_max' B _ hmax
  rw [Finset.min_eq_top.mpr (Finset.not_nonempty_iff_eq_empty.mp hh)]
  have he : L c (WithTop.untopD 0 ⊤) = 0 := by simp [L]
  rw [he]
  by_cases hb : B.Nonempty
  · rw [← Finset.coe_max' hb, WithBot.unbotD_coe]
    obtain ⟨h, _, heq⟩ := Finset.mem_image.mp (B.max'_mem hb)
    rw [← heq]
    unfold L
    positivity
  rw [Finset.max_eq_bot.mpr (Finset.not_nonempty_iff_eq_empty.mp hb)]
  exact le_rfl

private theorem bigBudget {c : ℕ} (hc : 400 ≤ c) :
    budget c ≤ 7/500 + (1:ℚ)/200 + 1/(10*(c:ℚ)) := by
  let B := (Finset.Icc 2 (Nat.sqrt c)).image (L c)
  have hb : B.Nonempty := Finset.image_nonempty.mpr
    ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_sqrt.mpr (by omega)⟩⟩
  change 7/500 + B.max.unbotD 0 ≤ _
  rw [← Finset.coe_max' hb, WithBot.unbotD_coe, add_assoc]
  obtain ⟨h, hm, heq⟩ := Finset.mem_image.mp (B.max'_mem hb)
  rw [← heq]
  exact add_le_add_right (lineBound hc (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2) _


private theorem gridStep (n : ℕ) : f n ≤ f (n + 1) + 20 := by
  have he : ∀ k : Fin 20, f k.val ≤ f (k.val + 1) + 20 := by decide
  have hs := he ⟨n % 20, Nat.mod_lt _ (by decide)⟩
  have h : (n % 20 + 1) % 20 = (n + 1) % 20 := by omega
  simpa only [f, Nat.mod_mod, h] using hs

private theorem gridStepSum (n k : ℕ) : f n ≤ f (n+k) + 20 * (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := gridStep (n+k)
    rw [Nat.add_succ, Nat.cast_succ, Nat.succ_eq_add_one]
    omega

set_option maxHeartbeats 1800000 in
private theorem grid {x y : ℕ} (hx : 0 < x) (hxy : x < y) :
    (1:ℚ)/100 - (Nat.gcd x y : ℚ)/(10*(y:ℚ)) ≤ J x y := by
  let d := Nat.gcd x y
  let a := x / d
  let b := y / d
  have hy : 0 < y := by omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) hd
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)) hd
  have hab : a ≤ b := Nat.div_le_div_right hxy.le
  have hs := gridStepSum (b-a) (2*a)
  rw [show b-a+2*a = a+b by omega] at hs
  have hs' : (f (b-a) : ℚ) ≤ (f (a+b) : ℚ) + 20 * (↑(2*a : ℕ) : ℚ) := by
    exact_mod_cast hs
  push_cast at hs'
  have eq : (y : ℚ) = (b : ℚ) * (d : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right x y)).symm
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  have eq2 : (d : ℚ) / (10*(y:ℚ)) = 1 / (10*(b:ℚ)) := by
    rw [eq]
    field_simp
  simp only [J, min_eq_left hxy.le, max_eq_right hxy.le]
  rw [eq2]
  change (1:ℚ)/100 - 1/(10*(b:ℚ)) ≤
    (4*a*b + (f (a+b) : ℚ) - (f (b-a) : ℚ)) / (400 * (a:ℚ) * b)
  field_simp
  linarith only [hs']

private theorem gcdThree {a b c : ℕ} (hp : (a.gcd b).gcd c = 1) (hm : mx a b c ≤ 2) :
    (a.gcd c : ℚ) + (b.gcd c : ℚ) ≤ 3 := by
  have h1 : a.gcd c ≤ 2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have h2 : b.gcd c ≤ 2 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  suffices a.gcd c + b.gcd c ≤ 3 by exact_mod_cast this
  by_contra h
  have ha : 2 ∣ a.gcd c := by rw [show a.gcd c = 2 by omega]
  have hb : 2 ∣ b.gcd c := by rw [show b.gcd c = 2 by omega]
  have hbad : 2 ∣ (a.gcd b).gcd c := Nat.dvd_gcd
    (Nat.dvd_gcd (ha.trans (Nat.gcd_dvd_left _ _)) (hb.trans (Nat.gcd_dvd_left _ _)))
    (ha.trans (Nat.gcd_dvd_right _ _))
  rw [hp] at hbad
  omega

set_option maxHeartbeats 1800000 in
private theorem smallCut {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hp : (a.gcd b).gcd c = 1) (hm : mx a b c ≤ 2) (ht : top a b c < budget c) :
    c < 400 := by
  by_contra! h
  have hc : (400:ℚ) ≤ c := by exact_mod_cast h
  have hc' : (0:ℚ) < c := by linarith
  have g1 := grid ha (hab.trans hbc)
  have g2 := grid (ha.trans hab) hbc
  have hsum : J a c + J b c ≤ top a b c :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hu := hsum.trans_lt (ht.trans_le (bigBudget h))
  have hg := gcdThree hp hm
  field_simp at g1 g2 hu
  linarith only [hg,g1,g2,hu,hc]


private theorem ratioEstimate {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hcop : Nat.Coprime x y) (hj : J x y < 21/2500) : x*y ≤ 156 := by
  let a := min x y
  let b := max x y
  have ha : 0 < a := lt_min hx hy
  have hb : 0 < b := lt_of_lt_of_le hx (le_max_left _ _)
  have hab : a * b = x * y := by
    rcases le_total x y with h | h
    · simp [a, b, min_eq_left h, max_eq_right h]
    · simp [a, b, min_eq_right h, max_eq_left h, mul_comm]
  have hu (n : ℕ) : (f n : ℚ) ≤ 100 := by
    have hs : n % 20 + ((20 - n % 20) % 20) ≤ 20 := by omega
    have h : ∀ a b : ℕ, a+b ≤ 20 → a*b ≤ 100 := by
      intro r s hrs
      have hsq : (r+s)^2 ≤ 20^2 := Nat.pow_le_pow_left hrs _
      have hsq' : ((r : ℤ) + s)^2 ≤ 20^2 := by exact_mod_cast hsq
      have hprod : (r : ℤ) * s ≤ 100 := by nlinarith only [hsq', sq_nonneg ((r : ℤ) - s)]
      exact_mod_cast hprod
    have ho := h _ _ hs
    unfold f
    exact_mod_cast ho
  have hd : (0 : ℚ) ≤ f (a+b) := by unfold f; positivity
  simp only [J, hcop.gcd_eq_one, Nat.div_one] at hj
  have h : (4 : ℚ)*a*b + f (a+b) - f (b-a) < 21/2500 * (400*(a : ℚ)*b) :=
    (div_lt_iff₀ (by positivity)).mp hj
  have hr : (4 : ℚ) * a * b < 625 := by linarith only [h, hu (b-a), hd]
  have hn : 4 * a * b < 625 := by exact_mod_cast hr
  rw [← hab]
  rw [mul_assoc] at hn
  omega

private theorem ratio {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (hj : J x y < 21/2500) : (y / Nat.gcd x y, x / Nat.gcd x y) ∈ D := by
  let d := Nat.gcd x y
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
  have hX : 0 < x / d := Nat.div_gcd_pos_of_pos_left y hx
  have hY : 0 < y / d := Nat.div_gcd_pos_of_pos_right x hy
  have hcop : Nat.Coprime (y / d) (x / d) := (Nat.coprime_div_gcd_div_gcd hd).symm
  have hne' : y / d ≠ x / d := by
    intro he
    have he' := congrArg (fun z => z * d) he
    change y / Nat.gcd x y * Nat.gcd x y = x / Nat.gcd x y * Nat.gcd x y at he'
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left x y), Nat.div_mul_cancel (Nat.gcd_dvd_right x y)] at he'
    exact hne he'.symm
  have eq : J (y / d) (x / d) = J x y := by
    have hlo : min (y/d) (x/d) = min x y / d := by
      rcases le_total x y with h | h
      · rw [min_eq_right (Nat.div_le_div_right h), min_eq_left h]
      · rw [min_eq_left (Nat.div_le_div_right h), min_eq_right h]
    have hhi : max (y/d) (x/d) = max x y / d := by
      rcases le_total x y with h | h
      · rw [max_eq_left (Nat.div_le_div_right h), max_eq_right h]
      · rw [max_eq_right (Nat.div_le_div_right h), max_eq_left h]
    simp only [J, hcop.gcd_eq_one, Nat.div_one, hlo, hhi, d]
  have hj' : J (y / d) (x / d) < 21/2500 := eq.trans_lt hj
  have hm := ratioEstimate hY hX hcop hj'
  simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨⟨hY, (Nat.le_mul_of_pos_right _ hX).trans hm⟩,
      ⟨hX, (Nat.le_mul_of_pos_left _ hY).trans hm⟩⟩, hm, hne', hcop, hj'⟩


-- Clearing the two denominators rescales the same primitive triple.
set_option maxHeartbeats 1800000 in
private theorem basis {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hp : Nat.gcd (Nat.gcd x y) z = 1)
    (h1 : J x y < 21/2500) (h2 : J x z < 21/2500) : ({x,y,z} : Finset ℕ) ∈ bases := by
  let d := Nat.gcd x y
  let e := Nat.gcd x z
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
  have he : 0 < e := Nat.gcd_pos_of_pos_left z hx
  have hdx : d ∣ x := Nat.gcd_dvd_left x y
  have hex : e ∣ x := Nat.gcd_dvd_left x z
  have hde : Nat.Coprime d e :=
    Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right x z) (Nat.coprime_iff_gcd_eq_one.mpr hp)
  let k := x / (d*e)
  have hk : x = d*e*k := (Nat.mul_div_cancel' (hde.mul_dvd_of_dvd_of_dvd hdx hex)).symm
  have hk0 : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hk
    exact hx.ne' hk
  have prod (a b t : ℕ) (ha : d ∣ a) (hb : e ∣ b) (h : a*b = x*t) :
      a/d * (b/e) = k*t := by
    apply Nat.mul_left_cancel (Nat.mul_pos hd he)
    calc
      d*e * (a/d * (b/e)) = d*(a/d) * (e*(b/e)) := by ac_rfl
      _ = a*b := by rw [Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hb]
      _ = x*t := h
      _ = d*e * (k*t) := by rw [hk, mul_assoc (d*e)]
  have ex := prod x x x hdx hex rfl
  have ey := prod y x y (Nat.gcd_dvd_right x y) hex (Nat.mul_comm y x)
  have ez := prod x z z hdx (Nat.gcd_dvd_right x z) rfl
  have ne : (y/d, x/d) ≠ (z/e, x/e) := by
    intro h
    have h₁ : y/d = z/e := congrArg Prod.fst h
    have h₂ : x/d = x/e := congrArg Prod.snd h
    apply hyz
    apply Nat.mul_left_cancel hk0
    rw [← ey, ← ez, h₁, h₂, mul_comm]
  have pr := @ratio
  unfold bases
  generalize D = S at pr ⊢
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  refine ⟨((y/d,x/d),(z/e,x/e)), ⟨⟨?_,?_⟩, ne⟩, ?_⟩
  · exact pr hx hy hxy h1
  · exact pr hx hz hxz h2
  change normSet {x/d * (x/e), y/d * (x/e), z/e * (x/d)} = _
  rw [mul_comm (z/e) (x/d)]
  rw [ex, ey, ez]
  have eg : ({k*x,k*y,k*z} : Finset ℕ).gcd id = k := by
    rw [Finset.gcd_insert, Finset.gcd_insert, Finset.gcd_singleton, normalize_eq]
    change Nat.gcd (k*x) (Nat.gcd (k*y) (k*z)) = k
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, ← Nat.gcd_assoc, hp, mul_one]
  simp only [normSet, eg, Finset.image_insert, Finset.image_singleton,
    Nat.mul_div_cancel_left _ hk0]


private theorem largeGcdCharge {x y : ℕ} {w : ℚ} (hd : 3 ≤ Nat.gcd x y)
    (hw : w ≤ gc x y) : w ≤ 0 ∨ 3*w ≤ J x y := by
  let d := Nat.gcd x y
  have hd' : 3 ≤ d := hd
  have hpos : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  change w ≤ J x y * (↑((d+9)/10) : ℚ) / d at hw
  rcases le_total (J x y) 0 with h | h
  · left
    exact hw.trans (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (by positivity)) hpos.le)
  · right
    have h3 : 3 * (↑((d+9)/10) : ℚ) ≤ d := by
      exact_mod_cast (show 3 * ((d+9)/10) ≤ d by omega)
    apply le_of_mul_le_mul_right _ hpos
    linarith only [(le_div_iff₀ hpos).mp hw, mul_le_mul_of_nonneg_left h3 h]

private theorem largePair {x y z w t : ℚ} (ht : t < 7/500 + w)
    (hxy : x+y ≤ t) (hxz : x+z ≤ t)
    (h : w ≤ 0 ∨ 3*w ≤ x ∨ 3*w ≤ y ∨ 3*w ≤ z)
    (hx : 21/2500 ≤ x) (hy : 21/2500 ≤ y) : False := by
  rcases h with h | h | h | h <;> linarith

private theorem largeMX {a b c : ℕ} (hm : 3 ≤ mx a b c) (ht : top a b c < 7/500 + U₀ a b c) :
    (J a b < 21/2500 ∧ J a c < 21/2500) ∨ (J a b < 21/2500 ∧ J b c < 21/2500) ∨
    (J a c < 21/2500 ∧ J b c < 21/2500) := by
  have h : U₀ a b c ≤ 0 ∨ 3*U₀ a b c ≤ J a b ∨ 3*U₀ a b c ≤ J a c ∨
      3*U₀ a b c ≤ J b c := by
    simp only [mx, le_max_iff] at hm
    rcases hm with hm | hm | hm
    · exact (largeGcdCharge hm (min_le_left _ _)).imp_right Or.inl
    · exact (largeGcdCharge hm ((min_le_right _ _).trans (min_le_left _ _))).imp_right
        (fun e => Or.inr (Or.inl e))
    · exact (largeGcdCharge hm ((min_le_right _ _).trans (min_le_right _ _))).imp_right
        (fun e => Or.inr (Or.inr e))
  have xy : J a b + J a c ≤ top a b c := le_max_left _ _
  have xz : J a b + J b c ≤ top a b c := (le_max_left _ _).trans (le_max_right _ _)
  have yz : J a c + J b c ≤ top a b c := (le_max_right _ _).trans (le_max_right _ _)
  rcases lt_or_ge (J a b) (21/2500) with x | x
  · rcases lt_or_ge (J a c) (21/2500) with y | y
    · exact Or.inl ⟨x, y⟩
    · refine Or.inr (Or.inl ⟨x, lt_of_not_ge fun z => ?_⟩)
      exact largePair ht yz (by rw [add_comm]; exact xy)
        (by tauto) y z
  · refine Or.inr (Or.inr ⟨lt_of_not_ge (largePair ht xy xz h x), lt_of_not_ge fun z => ?_⟩)
    exact largePair ht xz xy (by tauto) x z

private theorem swapJ (x y : ℕ) : J x y = J y x := by
  unfold J
  rw [min_comm x y, max_comm x y, Nat.gcd_comm x y]

set_option maxHeartbeats 1800000 in
private theorem finishTriple (a b c : ℕ) (h : cand a b c) : gen a b c := by
  obtain ⟨⟨ha, hab, hbc, hp⟩, hne, ht⟩ := h
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hac := hab.trans hbc
  have hu : U a b c ≤ U₀ a b c := by
    unfold U
    dsimp only
    split_ifs <;> simp [min_le_iff]
  have ht' : top a b c < 7/500 + U₀ a b c := by linarith only [ht, hu]
  by_cases hm : 3 ≤ mx a b c
  · refine Or.inl ⟨hm, ?_⟩
    have inB := @basis
    generalize bases = S at inB ⊢
    rcases largeMX hm ht' with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact inB ha hb hc hab.ne hac.ne hbc.ne hp h1 h2
    · rw [swapJ] at h1
      have hp' : (b.gcd a).gcd c = 1 := by rw [Nat.gcd_comm b a, hp]
      have hs := inB hb ha hc hab.ne' hbc.ne hac.ne hp' h1 h2
      rwa [Finset.insert_comm b a] at hs
    · rw [swapJ] at h1 h2
      have hp' : (c.gcd a).gcd b = 1 := by
        rw [Nat.gcd_assoc, Nat.gcd_comm c, hp]
      have hs := inB hc ha hb hac.ne' hbc.ne' hab.ne hp' h1 h2
      rwa [Finset.insert_comm c a, show ({c,b}:Finset ℕ) = {b,c} by
        ext x; simp [or_comm]] at hs
  · have hm' : mx a b c ≤ 2 := by omega
    have hlu : U a b c ≤ L c (rad a b c) := by
      unfold U
      dsimp only
      rw [ite_eq_left ⟨hne,hm'⟩]
      exact min_le_right _ _
    have htB : top a b c < budget c := by
      apply lt_of_lt_of_le _ (radBudget a b c)
      linarith only [ht, hlu]
    have hlim := smallCut ha hab hbc hp hm' htB
    have hmin : 2*min (J a c) (J b c) ≤ J a c + J b c := by
      linarith only [min_le_left (J a c) (J b c), min_le_right (J a c) (J b c)]
    have hsum : J a c + J b c ≤ top a b c :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    exact Or.inr ⟨hm', by omega, hlim, (hmin.trans hsum).trans_lt htB, htB, ht'⟩

end LRcut

open LRcut in
set_option maxHeartbeats 1800000 in
theorem Conjectures.LonelyRunner.PrimitiveTripleCandidateCutoff : (by
  classical
  exact
    let f : ℕ → ℤ := fun n => (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
    let J : ℕ → ℕ → ℚ := fun x y =>
      let a := min x y / Nat.gcd x y
      let b := max x y / Nat.gcd x y
      ((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400 * (a : ℚ) * b)
    let hit : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c h =>
      ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (c : ℤ) ∣ (h : ℤ)*a + j*b ∨ (c : ℤ) ∣ (h : ℤ)*b + j*a
    let rad : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      (((Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)).min).untopD 0
    let prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
    let normSet : Finset ℕ → Finset ℕ := fun T => T.image (fun x => x / T.gcd id)
    let gc : ℕ → ℕ → ℚ := fun x y =>
      let d := Nat.gcd x y
      J x y * (↑((d+9)/10) : ℚ) / d
    let U₀ : ℕ → ℕ → ℕ → ℚ := fun a b c => min (gc a b) (min (gc a c) (gc b c))
    let top : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      max (J a b + J a c) (max (J a b + J b c) (J a c + J b c))
    let D := ((Finset.Icc 1 156) ×ˢ (Finset.Icc 1 156)).filter (fun xy : ℕ × ℕ =>
      xy.1 * xy.2 ≤ 156 ∧ xy.1 ≠ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧ J xy.1 xy.2 < 21/2500)
    let bases := (((D ×ˢ D).filter (fun z => z.1 ≠ z.2)).image (fun z =>
      normSet {z.1.2*z.2.2, z.1.1*z.2.2, z.2.1*z.1.2}))
    let mx : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      max (Nat.gcd a b) (max (Nat.gcd a c) (Nat.gcd b c))
    let L : ℕ → ℕ → ℚ := fun c h =>
      (↑((h+4)/5 * ((c+10*h-1)/(10*h))) : ℚ) / (10*(c : ℚ))
    let U : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      let u := U₀ a b c
      let v := if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then min u (1/(10*(c : ℚ))) else u
      if a + b ≠ c ∧ mx a b c ≤ 2 then min v (L c (rad a b c)) else v
    let cand : ℕ → ℕ → ℕ → Prop := fun a b c =>
      prim a b c ∧ a+b ≠ c ∧ top a b c - U a b c < 7/500
    let budget : ℕ → ℚ := fun c =>
      7/500 + (((Finset.Icc 2 (Nat.sqrt c)).image (L c)).max).unbotD 0
    let gen : ℕ → ℕ → ℕ → Prop := fun a b c =>
      (3 ≤ mx a b c ∧ ({a,b,c} : Finset ℕ) ∈ bases) ∨
      (mx a b c ≤ 2 ∧ 4 ≤ c ∧ c < 400 ∧
        2*min (J a c) (J b c) < budget c ∧ top a b c < budget c ∧
        top a b c < 7/500 + U₀ a b c)
    ∀ a b c : ℕ, cand a b c → gen a b c) := by
  exact finishTriple
