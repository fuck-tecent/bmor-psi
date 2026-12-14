import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.DigitMass

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

-- Rational centers with a common denominator at scale D.
def nearPair (X Q D : ℝ) (a b : ℕ) : Prop :=
  ∃ d : ℕ, ∃ u v : ℤ, D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 2*D ∧
    |(d:ℝ)*a - X*u| ≤ Q ∧ |(d:ℝ)*b - X*v| ≤ Q

lemma nearPair_symm {X Q D : ℝ} {a b : ℕ} (h : nearPair X Q D a b) :
    nearPair X Q D b a := by
  obtain ⟨d,u,v,h1,h2,h3,h4⟩ := h
  exact ⟨d,v,u,h1,h2,h4,h3⟩

def area (x y u v r t : ℝ) : ℝ := (u-x)*(t-y) - (v-y)*(r-x)

lemma area_lower {d e f : ℕ} {x y u v r t : ℤ} {X : ℝ}
    (hd : (0:ℝ) < d) (he : (0:ℝ) < e) (hf : (0:ℝ) < f) (_hx : 0 < X)
    (hn : area (X*x/d) (X*y/d) (X*u/e) (X*v/e) (X*r/f) (X*t/f) ≠ 0) :
    X^2 ≤ |area (X*x/d) (X*y/d) (X*u/e) (X*v/e) (X*r/f) (X*t/f)| * (d:ℝ)*e*f := by
  let z : ℤ := (d:ℤ)*(u*t-v*r) + (e:ℤ)*(y*r-x*t) + (f:ℤ)*(x*v-y*u)
  let A := area (X*x/d) (X*y/d) (X*u/e) (X*v/e) (X*r/f) (X*t/f)
  have hz : A * (d:ℝ)*e*f = z * X^2 := by
    unfold A area z
    push_cast
    field_simp
    ring
  have hnz : (z:ℝ)*X^2 ≠ 0 := by
    rw [← hz]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hn hd.ne') he.ne') hf.ne'
  have h := (int_separation z (X^2) (sq_nonneg _)).resolve_left hnz
  rw [← hz, abs_mul, abs_mul, abs_mul, abs_of_pos hd, abs_of_pos he, abs_of_pos hf] at h
  exact h

lemma approx_center {X Q D : ℝ} {d a : ℕ} {u : ℤ}
    (hd : 0 < D) (hle : D ≤ d) (h : |(d:ℝ)*a-X*u| ≤ Q) :
    |X*u/(d:ℝ) - a| ≤ Q/D := by
  have hp := hd.trans_le hle
  rw [abs_sub_comm, ← mul_div_cancel_left₀ (a : ℝ) hp.ne',
    ← sub_div, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right h hp.le).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans h) hd hle)

lemma compare_points {x y a b T : ℝ} (hx : |x-a| ≤ T) (hy : |y-b| ≤ T) :
    |x-y| ≤ |a-b| + 2*T ∧ |a-b| ≤ |x-y| + 2*T := by
  have e := abs_sub_abs_le_abs_sub (x-y) (a-b)
  have hh : |(x-y)-(a-b)| ≤ 2*T := by
    rw [show (x-y)-(a-b) = (x-a)-(y-b) by ring]
    exact (abs_sub _ _).trans (by linarith)
  have f := abs_sub_abs_le_abs_sub (a-b) (x-y)
  rw [abs_sub_comm (a-b)] at f
  constructor <;> linarith

lemma corner_area {x y u v r t a b c d T R : ℝ}
    (hT : 0 < T)
    (hx : |x-a| ≤ T) (hy : |y-b| ≤ T)
    (hu : |u-c| ≤ T) (hv : |v-b| ≤ T)
    (hr : |r-a| ≤ T) (ht : |t-d| ≤ T)
    (hl : 8*T < |a-c|) (hl' : |a-c| < R)
    (hk : 8*T < |b-d|) (hk' : |b-d| < R) :
    area x y u v r t ≠ 0 ∧ |area x y u v r t| ≤ 8*R^2 := by
  obtain ⟨u1,u2⟩ := compare_points hx hu
  obtain ⟨t1,t2⟩ := compare_points hy ht
  have v1 := (compare_points hy hv).1
  have r1 := (compare_points hx hr).1
  simp only [sub_self,abs_zero,zero_add] at v1 r1
  rw [abs_sub_comm x u] at u1 u2
  rw [abs_sub_comm y t] at t1 t2
  rw [abs_sub_comm y v] at v1
  rw [abs_sub_comm x r] at r1
  have hR : 0 < R := by linarith
  have hq : |(v-y)*(r-x)| ≤ (2*T)*(2*T) := by
    rw [abs_mul]; exact mul_le_mul v1 r1 (by positivity) (by positivity)
  have hq' : (6*T)*(6*T) ≤ |(u-x)*(t-y)| := by
    rw [abs_mul]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hu' : |(u-x)*(t-y)| ≤ (2*R)*(2*R) := by
    rw [abs_mul]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  unfold area
  constructor
  · intro he
    have eq := congrArg (fun z : ℝ => |z|) (sub_eq_zero.mp he)
    nlinarith [sq_pos_of_pos hT]
  · apply (abs_sub _ _).trans
    nlinarith [show 0 ≤ (R-T)*(R+T) by apply mul_nonneg <;> linarith]

def radius (X D : ℝ) := X / (16 * D * Real.sqrt D)

lemma no_corner {X Q D : ℝ} (hx : 0 < X) (hq : 0 < Q) (hd : 0 < D)
    {a b c d : ℕ} (h0 : nearPair X Q D a b)
    (h1 : nearPair X Q D c b) (h2 : nearPair X Q D a d)
    (h3 : 8*(Q/D) < |(a:ℝ)-c|) (h4 : |(a:ℝ)-c| < radius X D)
    (h5 : 8*(Q/D) < |(b:ℝ)-d|) (h6 : |(b:ℝ)-d| < radius X D) : False := by
  obtain ⟨l,x,y,hl,hl',hx0,hy0⟩ := h0
  obtain ⟨e,u,v,he,he',hu,hv⟩ := h1
  obtain ⟨f,r,t,hf,hf',hr,ht⟩ := h2
  obtain ⟨hn,hup⟩ := corner_area (div_pos hq hd)
    (approx_center hd hl hx0) (approx_center hd hl hy0)
    (approx_center hd he hu) (approx_center hd he hv)
    (approx_center hd hf hr) (approx_center hd hf ht) h3 h4 h5 h6
  have hlo := area_lower (hd.trans_le hl) (hd.trans_le he) (hd.trans_le hf) hx hn
  have hmul : X^2 ≤ 8*(radius X D)^2 * (2*D) * (2*D) * (2*D) :=
    hlo.trans (mul_le_mul (mul_le_mul (mul_le_mul hup hl' (by positivity)
      (by positivity)) he' (by positivity) (by positivity)) hf' (by positivity) (by positivity))
  have hs := Real.sq_sqrt hd.le
  have heq : 8*(radius X D)^2 * (2*D) * (2*D) * (2*D) = X^2/4 := by
    unfold radius
    rw [div_pow, mul_pow, hs]
    field_simp
    ring
  rw [heq] at hmul
  nlinarith

def rowGood (X Q D : ℝ) (a b : ℕ) : Prop :=
  nearPair X Q D a b ∧ ∀ d, nearPair X Q D a d →
    |(b:ℝ)-d| < radius X D → |(b:ℝ)-d| ≤ 8*(Q/D)

lemma choose_axis {X Q D : ℝ} (hx : 0 < X) (hq : 0 < Q) (hd : 0 < D)
    {a b : ℕ} (h : nearPair X Q D a b) :
    rowGood X Q D a b ∨ rowGood X Q D b a := by
  by_cases hrow : rowGood X Q D a b
  · exact Or.inl hrow
  · right
    refine ⟨nearPair_symm h,?_⟩
    have hbad := mt (fun h' => And.intro h h') hrow
    push Not at hbad
    obtain ⟨d,h1,h2,h3⟩ := hbad
    intro c hc h4
    by_contra! h5
    exact no_corner hx hq hd h (nearPair_symm hc) h1 h5 h4 h3 h2

def scaleMass (q m k : ℕ) (Q D : ℝ) :=
  let X := (q : ℝ)^k
  ∑ a ∈ range (q^k), G q m k a *
    ∑ b ∈ (range (q^k)).filter (nearPair X Q D a), G q m k b

def rowMass (q m k : ℕ) (Q D : ℝ) :=
  let X := (q : ℝ)^k
  ∑ a ∈ range (q^k), G q m k a *
    ∑ b ∈ (range (q^k)).filter (rowGood X Q D a), G q m k b

lemma scaleMass_le_rows {q : ℕ} (hq : 1 < q) (m k : ℕ)
    {Q D : ℝ} (hQ : 0 < Q) (hD : 0 < D) :
    scaleMass q m k Q D ≤ 2 * rowMass q m k Q D := by
  let X := (q:ℝ)^k
  let w (a b : ℕ) := if rowGood X Q D a b then G q m k a * G q m k b else 0
  have hw (a b) : 0 ≤ w a b := ite_nonneg (mul_nonneg (G_nonneg _ _ _ _) (G_nonneg _ _ _ _)) le_rfl
  have hh : (∑ a ∈ range (q^k), ∑ b ∈ range (q^k), w a b) = rowMass q m k Q D := by
    simp only [rowMass, sum_filter, mul_sum, mul_ite, mul_zero, w,X]
  unfold scaleMass
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  calc
    _ ≤ ∑ a ∈ range (q^k), ∑ b ∈ range (q^k), (w a b + w b a) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      split
      next hp =>
        rcases choose_axis (by positivity) hQ hD hp with h|h
        · exact le_add_of_le_of_nonneg (le_of_eq (ite_eq_left h).symm) (hw b a)
        · rw [mul_comm]
          exact le_add_of_nonneg_of_le (hw a b) (le_of_eq (ite_eq_left h).symm)
      next => exact add_nonneg (hw _ _) (hw _ _)
    _ = _ := by rw [show (∑ a ∈ range (q^k), ∑ b ∈ range (q^k), (w a b + w b a)) =
      (∑ a ∈ range (q^k), ∑ b ∈ range (q^k), w a b) +
      (∑ a ∈ range (q^k), ∑ b ∈ range (q^k), w b a) by simp only [sum_add_distrib],
      hh, sum_comm, hh, two_mul]

theorem simplex_mass {q m k : ℕ} {s : ℝ} (hb : MassBound q m s)
    {Q D : ℝ} (hD : 1 ≤ D) (hdq : D ≤ Q) :
    scaleMass q m k Q D ≤
      2 * (128 * (q:ℝ)^2 * (q:ℝ)^k * Q * Real.sqrt Q)^s := by
  let X := (q:ℝ)^k
  have hq := hb.base
  have hx : 0 < X := by unfold X; positivity
  have hd : 0 < D := by linarith
  have hQ : 0 < Q := by linarith
  have hr : 0 < radius X D := by unfold radius; positivity
  have hr' : radius X D ≤ X := by
    have hs : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD
    exact div_le_self hx.le (one_le_mul_of_one_le_of_one_le (by linarith) hs)
  have ht : 1 ≤ 8*(Q/D) := by linarith [(one_le_div hd).mpr hdq]
  have hrow (a : ℕ) : ∑ b ∈ (range (q^k)).filter (rowGood X Q D a), G q m k b ≤
      (128*(q:ℝ)^2 * Q * Real.sqrt Q)^s := by
    have hgap : ∀ b ∈ (range (q^k)).filter (rowGood X Q D a),
        ∀ c ∈ (range (q^k)).filter (rowGood X Q D a),
        |(b:ℝ) - c| < radius X D → |(b:ℝ) - c| ≤ 8*(Q/D) := by
      exact fun _ hb' _ hc => (mem_filter.mp hb').2.2 _ (mem_filter.mp hc).2.1
    refine (mass_gap hb _ (filter_subset _ _) ht hr hr' hgap).trans
      (Real.rpow_le_rpow (by positivity) ?_ hb.nonneg)
    change (q:ℝ)^2 * X * (8*(Q/D)) / radius X D ≤ _
    rw [show (q:ℝ)^2 * X * (8*(Q/D)) / radius X D =
        128*(q:ℝ)^2*Q*Real.sqrt D by unfold radius; field_simp; ring]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdq) (by positivity)
  refine (scaleMass_le_rows hq m k hQ hd).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold rowMass
  calc
    _ ≤ ∑ a ∈ range (q^k), G q m k a * (128*(q:ℝ)^2 * Q * Real.sqrt Q)^s :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrow a) (G_nonneg _ _ _ _)
    _ ≤ ((q:ℝ)^k)^s * (128*(q:ℝ)^2 * Q * Real.sqrt Q)^s := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (mass_all hb _ (Subset.refl _)) (by positivity)
    _ = _ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      ring

-- A reduced denominator divides every other denominator representing
-- the same rational center. The numerator is allowed to be negative.
lemma reduced_denom {d : ℕ} (hd : 0 < d) (u : ℤ) :
    ∃ r : ℕ, ∃ z : ℤ, 1 ≤ r ∧ r ≤ d ∧ (d:ℤ)*z = (r:ℤ)*u ∧
      ∀ e : ℕ, ∀ v : ℤ, (d:ℤ)*v = (e:ℤ)*u → r ∣ e := by
  let g := d.gcd u.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hg1 : g ∣ d := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ u.natAbs := Nat.gcd_dvd_right _ _
  obtain ⟨z,hz⟩ := Int.natCast_dvd.mpr hg2
  have he : (d:ℤ) = (g:ℤ) * (↑(d/g):ℤ) := by exact_mod_cast (Nat.mul_div_cancel' hg1).symm
  refine ⟨d/g,z,Nat.div_pos (Nat.le_of_dvd hd hg1) hg, Nat.div_le_self _ _, ?_, ?_⟩
  · rw [hz]
    calc
      _ = ((g:ℤ) * (↑(d/g):ℤ))*z := congrArg (· * z) he
      _ = _ := by ring
  · intro e v hv
    have hdiv : d ∣ e * u.natAbs := by
      have h : (d:ℤ) ∣ (e:ℤ)*u := ⟨v,hv.symm⟩
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natCast_dvd.mp h
    apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [Nat.mul_div_cancel' hg1, mul_left_comm g e, Nat.mul_div_cancel' hg2]
    exact hdiv

def slot (X Q D : ℝ) (a d : ℕ) (u : ℤ) :=
  4*D^2 * (X*u/(d:ℝ) - a + Q/D) / X

lemma slot_properties {X Q D : ℝ} (hx : 0 < X) (hd : 0 < D)
    {a d : ℕ} {u : ℤ} (hle : D ≤ d) (ha : |(d:ℝ)*a - X*u| ≤ Q) :
    0 ≤ slot X Q D a d u ∧ slot X Q D a d u ≤ 8*D*Q/X := by
  have h := abs_le.mp (approx_center hd hle ha)
  unfold slot
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (by linarith [h.1])) hx.le
  · apply div_le_div_of_nonneg_right _ hx.le
    calc
      _ ≤ 4*D^2 * (2*(Q/D)) := mul_le_mul_of_nonneg_left (by linarith [h.2]) (by positivity)
      _ = _ := by field_simp; ring

lemma slot_unique {X Q D : ℝ} (hx : 0 < X) (hd : 0 < D)
    {a d e : ℕ} {u v : ℤ}
    (h1 : D ≤ d) (h2 : (d:ℝ) ≤ 2*D) (h3 : D ≤ e) (h4 : (e:ℝ) ≤ 2*D)
    (h5 : |(d:ℝ)*a - X*u| ≤ Q) (h6 : |(e:ℝ)*a - X*v| ≤ Q)
    (hslot : ⌊slot X Q D a d u⌋₊ = ⌊slot X Q D a e v⌋₊) :
    (d:ℤ)*v = (e:ℤ)*u := by
  have hd' := hd.trans_le h1
  have he' := hd.trans_le h3
  have h7 := Nat.floor_le (slot_properties hx hd h1 h5).1
  have h8 := Nat.floor_le (slot_properties hx hd h3 h6).1
  have h9 := Nat.lt_floor_add_one (slot X Q D a d u)
  have h10 := Nat.lt_floor_add_one (slot X Q D a e v)
  rw [hslot] at h7 h9
  have hlt : |slot X Q D a e v - slot X Q D a d u| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hid : (slot X Q D a e v - slot X Q D a d u)*(d:ℝ)*e =
      4*D^2*((↑((d:ℤ)*v-(e:ℤ)*u)):ℝ) := by
    unfold slot
    push_cast
    field_simp
    ring
  by_contra hn
  have hlo : (1:ℝ) ≤ |(↑((d:ℤ)*v-(e:ℤ)*u) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
  have hhi : (d:ℝ)*e ≤ 4*D^2 := by
    have := mul_le_mul h2 h4 he'.le (by positivity)
    linarith
  have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hd') he'
  rw [← abs_of_pos hd'] at h
  rw [← abs_of_pos he'] at h
  rw [← abs_mul, ← abs_mul,hid,abs_mul,abs_of_pos (by positivity : 0 < 4*D^2),
    abs_of_pos hd',abs_of_pos he'] at h
  nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ 4*D^2)]

lemma int_multiple_separation {z : ℤ} {r : ℕ} {X A : ℝ}
    (hd : (r:ℤ) ∣ z) (hr : A ≤ r) (hx : 0 ≤ X) :
    (z:ℝ)*X = 0 ∨ A*X ≤ |(z:ℝ)*X| := by
  by_cases hz : z = 0
  · left; simp [hz]
  · right
    rw [abs_mul,abs_of_nonneg hx]
    have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (Int.natCast_dvd.mp hd)
    have h : (r:ℝ) ≤ |(z:ℝ)| := by
      have hl := Int.ofNat_le.mpr hh
      rw [Int.natCast_natAbs] at hl
      exact_mod_cast hl
    exact mul_le_mul_of_nonneg_right (hr.trans h) hx

lemma multiples_mass {q m k r : ℕ} {s D C A : ℝ} (hb : MassBound q m s)
    (hd : 1 ≤ D) (hc : D ≤ C) (ha : 1 ≤ A) (ha' : A ≤ 2*D) (hr : A ≤ r)
    {S : Finset ℕ} (hS : S ⊆ range (q^k))
    (hw : ∀ x ∈ S, ∃ d : ℕ, ∃ v : ℤ, r ∣ d ∧ D ≤ d ∧ (d:ℝ) ≤ 2*D ∧
      |(d:ℝ)*x - (q:ℝ)^k*v| ≤ C) :
    ∑ x ∈ S, G q m k x ≤ (32*(q:ℝ)^2*D*C/A)^s := by
  let X := (q:ℝ)^k
  have hq := hb.base
  have hx : 0 < X := by unfold X; positivity
  have hD : 0 < D := by linarith
  have hA : 0 < A := by linarith
  have hC : 0 < C := by linarith
  have hR : A*X / (8*D^2) ≤ X := by
    rw [div_le_iff₀ (by positivity), mul_comm X]
    exact mul_le_mul_of_nonneg_right (by nlinarith) hx.le
  have he : (q:ℝ)^2 * X * (4*C/D) / (A*X/(8*D^2)) =
      32*(q:ℝ)^2 * D * C / A := by field_simp; ring
  rw [← he]
  apply mass_gap hb S hS ((one_le_div hD).mpr (by linarith)) (by positivity) hR
  intro x hx' y hy hxy
  obtain ⟨d,u,h1,h2,h3,h4⟩ := hw x hx'
  obtain ⟨e,v,h5,h6,h7,h8⟩ := hw y hy
  have hdet : (e:ℝ)*(-(X*u)) - (d:ℝ)*(-(X*v)) = 0 ∨
      A*X ≤ |(e:ℝ)*(-(X*u)) - (d:ℝ)*(-(X*v))| := by
    rw [show (e:ℝ)*(-(X*u)) - (d:ℝ)*(-(X*v)) =
      (↑((d:ℤ)*v-(e:ℤ)*u) : ℝ)*X by push_cast; ring]
    exact int_multiple_separation
      (dvd_sub (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h1) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h5) _)) hr hx.le
  apply determinant_gap hD hC.le _ _ _ _ _ _ hdet hxy
  · simpa only [Nat.abs_cast] using h2
  · simpa only [Nat.abs_cast] using h3
  · simpa only [Nat.abs_cast] using h6
  · simpa only [Nat.abs_cast] using h7
  · exact h4
  · exact h8

def indexed (X Q D A : ℝ) (a b : ℕ) : Prop :=
  ∃ d : ℕ, ∃ u v : ℤ, D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 2*D ∧
    |(d:ℝ)*a-X*u| ≤ Q ∧ |(d:ℝ)*b-X*v| ≤ Q ∧
    ∃ r : ℕ, ∃ z : ℤ, A ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2*A ∧
      (d:ℤ)*z = (r:ℤ)*u ∧
      ∀ e : ℕ, ∀ w : ℤ, (d:ℤ)*w = (e:ℤ)*u → r ∣ e

def hasReduced (X Q D A : ℝ) (a : ℕ) : Prop :=
  ∃ r : ℕ, ∃ z : ℤ, A ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2*A ∧ |(r:ℝ)*a - X*z| ≤ 2*A*(Q/D)

lemma cover_index {X : ℕ} {Q D : ℝ} (hd : 1 ≤ D) (_hdq : D ≤ Q) (hx : 2*D ≤ X)
    {a b : ℕ} (h : nearPair X Q D a b) :
    ∃ j ∈ dyads X, scale j ≤ 2*D ∧ indexed X Q D (scale j) a b := by
  obtain ⟨d,u,v,h1,h2,h3,h4⟩ := h
  have hpos : 0 < d := by exact_mod_cast (by linarith : (0:ℝ) < d)
  obtain ⟨r,z,hr,hrd,he,hdiv⟩ := reduced_denom hpos u
  have hr' : (r:ℝ) ≤ 2*D := (Nat.cast_le.mpr hrd).trans h2
  obtain ⟨j,hj,hj1,hj2⟩ := scale_cover (by exact_mod_cast hr : (1:ℝ) ≤ r) (hr'.trans hx)
  exact ⟨j,hj,hj1.trans hr',d,u,v,h1,h2,h3,h4,r,z,hj1,hj2,he,hdiv⟩

lemma indexed_reduced {X Q D A : ℝ} (hd : 1 ≤ D) (hdq : D ≤ Q)
    {a b : ℕ} (h : indexed X Q D A a b) : hasReduced X Q D A a := by
  obtain ⟨d,u,_,h1,_,h3,_,r,z,ha,hb,he,_⟩ := h
  have hd' : (0:ℝ) < d := by linarith
  have hdp : 0 < D := by linarith
  have hp : 0 < Q := by linarith
  have hz : (d:ℝ)*z = (r:ℝ)*u := by exact_mod_cast he
  refine ⟨r,z,ha,hb,?_⟩
  have heq : (r:ℝ)*a-X*z = (r:ℝ)*(a-X*u/d) := by
    field_simp
    linear_combination -X * hz
  have happrox := approx_center hdp h1 h3
  rw [heq,abs_mul,Nat.abs_cast,abs_sub_comm]
  exact mul_le_mul hb happrox (abs_nonneg _) (by linarith)

def slotRange (X Q D : ℝ) := range (⌊8*D*Q/X⌋₊ + 1)

def richSlot (X Q D A : ℝ) (a i b : ℕ) : Prop :=
  ∃ d : ℕ, ∃ u v : ℤ, D ≤ (d:ℝ) ∧ (d:ℝ) ≤ 2*D ∧
    |(d:ℝ)*a-X*u| ≤ Q ∧ |(d:ℝ)*b-X*v| ≤ Q ∧ ⌊slot X Q D a d u⌋₊ = i ∧
      ∃ r : ℕ, A ≤ (r:ℝ) ∧ ∀ e : ℕ, ∀ w : ℤ, (d:ℤ)*w = (e:ℤ)*u → r ∣ e

lemma slot_row {q m k : ℕ} {s D Q A : ℝ} (hb : MassBound q m s)
    (hd : 1 ≤ D) (hdq : D ≤ Q) (ha : 1 ≤ A) (ha' : A ≤ 2*D)
    {S : Finset ℕ} (hS : S ⊆ range (q^k)) (a i : ℕ) :
    ∑ b ∈ S.filter (richSlot ((q:ℝ)^k) Q D A a i), G q m k b ≤ (32*(q:ℝ)^2*D*Q/A)^s := by
  let X := (q:ℝ)^k
  let U := S.filter (richSlot X Q D A a i)
  have hq := hb.base
  have hx : 0 < X := by unfold X; positivity
  have hQ := hd.trans hdq
  by_cases hnu : U.Nonempty
  · obtain ⟨b,hb'⟩ := hnu
    obtain ⟨d,u,_,h1,h2,h3,_,hi,r,hr,hdiv⟩ := (mem_filter.mp hb').2
    refine multiples_mass hb hd hdq ha ha' hr ((filter_subset _ _).trans hS) ?_
    intro y hy
    obtain ⟨e,p,w,h5,h6,h7,h8,hj,_⟩ := (mem_filter.mp hy).2
    have hslot := slot_unique hx (by linarith : 0 < D) h1 h2 h5 h6 h3 h7 (hi.trans hj.symm)
    exact ⟨e,w,hdiv _ _ hslot,h5,h6,h8⟩
  · have hnil := not_nonempty_iff_eq_empty.mp hnu
    change ∑ b ∈ U, G q m k b ≤ _
    rw [hnil, sum_empty]
    positivity

lemma indexed_row {q m k : ℕ} {s D Q A : ℝ} (hb : MassBound q m s)
    (hd : 1 ≤ D) (hdq : D ≤ Q) (ha : 1 ≤ A) (ha' : A ≤ 2*D) (a : ℕ) :
    let X := (q:ℝ)^k
    ∑ b ∈ (range (q^k)).filter (indexed X Q D A a), G q m k b ≤
      (8*D*Q/X + 1) * (32*(q:ℝ)^2*D*Q/A)^s := by
  intro X
  have hq := hb.base
  have hx : 0 < X := by unfold X; positivity
  have hQ := hd.trans hdq
  have hc : ((slotRange X Q D).card:ℝ) ≤ 8*D*Q/X + 1 := by
    simp only [slotRange, card_range, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
  refine cover_weight _ _ (fun i => richSlot X Q D A a i) _ (G_nonneg _ _ _) _ ?_
    (fun i _ => slot_row hb hd hdq ha ha' (filter_subset _ _) a i)
  intro b hb'
  obtain ⟨d,u,v,h1,h2,h3,h4,r,z,h5,_,_,hdiv⟩ := (mem_filter.mp hb').2
  have he := (slot_properties hx (by linarith : 0 < D) h1 h3).2
  exact ⟨_,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono he)),d,u,v,h1,h2,h3,h4,rfl,r,h5,hdiv⟩

def reducedSum (q m k : ℕ) (Q D A : ℝ) :=
  let X := (q:ℝ)^k
  ∑ a ∈ range (q^k), G q m k a *
    ∑ b ∈ (range (q^k)).filter (indexed X Q D A a), G q m k b

lemma reducedSum_le {q m k : ℕ} {s D Q A : ℝ} (hb : MassBound q m s)
    (hd : 1 ≤ D) (hdq : D ≤ Q) (ha : 1 ≤ A) (ha' : A ≤ 2*D) :
    reducedSum q m k Q D A ≤
      (8*Q^2/((q:ℝ)^k)+1) * (4096 * (q:ℝ)^4 * Q^3)^s := by
  let X := (q:ℝ)^k
  let S := (range (q^k)).filter (hasReduced X Q D A)
  let L := fun a => ∑ b ∈ (range (q^k)).filter (indexed X Q D A a), G q m k b
  have hq := hb.base
  have hQ := hd.trans hdq
  have hx : 0 < X := by unfold X; positivity
  have hD : 0 < D := by linarith
  have hA : 0 < A := by linarith
  have he : reducedSum q m k Q D A = ∑ a ∈ S, G q m k a * L a := by
    unfold reducedSum
    symm
    apply sum_subset (filter_subset _ _)
    intro a ha1 ha2
    have hnone : ¬hasReduced X Q D A a := fun hg => ha2 (mem_filter.mpr ⟨ha1,hg⟩)
    have hzero : (range (q^k)).filter (indexed X Q D A a) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun b hb' => hnone ?_
      exact indexed_reduced hd hdq (mem_filter.mp hb').2
    simp [hzero,L]
  have hfirst : ∑ a ∈ S, G q m k a ≤
      (32*(q:ℝ)^2*A*(2*A*(Q/D))/1)^s := by
    have hh : A ≤ 2*A*(Q/D) := by nlinarith [(one_le_div hD).mpr hdq]
    refine multiples_mass hb ha hh le_rfl (by linarith)
      (by norm_num : (1:ℝ) ≤ (↑(1:ℕ):ℝ)) (filter_subset _ _) ?_
    intro a ha0
    obtain ⟨r,z,h1,h2,h3⟩ := (mem_filter.mp ha0).2
    exact ⟨r,z,one_dvd _,h1,h2,h3⟩
  let U := 32*(q:ℝ)^2*A*(2*A*(Q/D))/1
  let V := 32*(q:ℝ)^2*D*Q/A
  have hu : 0 ≤ U := by unfold U; positivity
  have hv : 0 ≤ V := by unfold V; positivity
  have hprod : U*V ≤ 4096 * (q:ℝ)^4 * Q^3 := by
    calc
      _ = 2048*(q:ℝ)^4*Q^2*A := by unfold U V; field_simp; ring
      _ ≤ 2048*(q:ℝ)^4*Q^2*(2*Q) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hsum : 8*D*Q/X+1 ≤ 8*Q^2/X+1 := by
    exact add_le_add_left (div_le_div_of_nonneg_right (by nlinarith) hx.le) _
  rw [he]
  calc
    _ ≤ ∑ a ∈ S, G q m k a * ((8*D*Q/X+1)*V^s) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (indexed_row hb hd hdq ha ha' a) (G_nonneg _ _ _ _)
    _ ≤ U^s * ((8*D*Q/X+1)*V^s) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hfirst (by positivity)
    _ = (8*D*Q/X+1)*(U*V)^s := by rw [Real.mul_rpow hu hv]; ring
    _ ≤ _ := mul_le_mul hsum (Real.rpow_le_rpow (mul_nonneg hu hv) hprod hb.nonneg)
      (by positivity) (by positivity)

theorem reduced_mass {q m k : ℕ} {s Q D : ℝ} (hb : MassBound q m s)
    (hd : 1 ≤ D) (hdq : D ≤ Q) (hx : 2*D ≤ (q:ℝ)^k) :
    scaleMass q m k Q D ≤
      ((dyads (q^k)).card:ℝ) * ((8*Q^2/((q:ℝ)^k)+1) * (4096*(q:ℝ)^4*Q^3)^s) := by
  let X := (q:ℝ)^k
  let T := (dyads (q^k)).filter (fun j => scale j ≤ 2*D)
  have hq := hb.base
  have hQ := hd.trans hdq
  have hx' : 2*D ≤ (↑(q^k:ℕ):ℝ) := by rwa [Nat.cast_pow]
  have hh (a : ℕ) : ∑ b ∈ (range (q^k)).filter (nearPair X Q D a), G q m k b ≤
      ∑ j ∈ T, ∑ b ∈ (range (q^k)).filter (indexed X Q D (scale j) a), G q m k b := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    have hn (j : ℕ) (_hj : j ∈ T) :
        0 ≤ if indexed X Q D (scale j) a b then G q m k b else 0 := ite_nonneg (G_nonneg _ _ _ _) le_rfl
    split
    next hp =>
      have hp' : nearPair (↑(q^k:ℕ):ℝ) Q D a b := by rw [Nat.cast_pow]; exact hp
      obtain ⟨j,hj,hscale,hw⟩ := cover_index hd hdq hx' hp'
      rw [Nat.cast_pow] at hw
      have hj' : j ∈ T := mem_filter.mpr ⟨hj,hscale⟩
      exact le_trans (le_of_eq (ite_eq_left hw).symm) (single_le_sum hn hj')
    next => exact sum_nonneg hn
  have ht : (T.card:ℝ) ≤ (dyads (q^k)).card := by exact_mod_cast card_filter_le _ _
  let B := (8*Q^2/((q:ℝ)^k)+1) * (4096*(q:ℝ)^4*Q^3)^s
  calc
    _ ≤ ∑ a ∈ range (q^k), G q m k a *
        ∑ j ∈ T, ∑ b ∈ (range (q^k)).filter (indexed X Q D (scale j) a), G q m k b :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hh a) (G_nonneg _ _ _ _)
    _ = ∑ j ∈ T, reducedSum q m k Q D (scale j) := by
      simp only [mul_sum, reducedSum, X]
      rw [sum_comm]
    _ ≤ (T.card:ℝ)*B := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun j hj =>
        reducedSum_le hb hd hdq (scale_one j) (mem_filter.mp hj).2
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by unfold B; positivity)

-- A single switch at X = Q^(19/10) gives a power saving on both sides.
def simConstant (q : ℕ) : ℝ := 9 * (4096*(q:ℝ)^4)^((36:ℝ)/125)

lemma simConstant_pos {q : ℕ} (h : 1 < q) : 0 < simConstant q := by
  unfold simConstant
  positivity

lemma small_exponent {X Q : ℝ} (hq : 1 ≤ Q) (hx : Q^((19:ℝ)/10) ≤ X) :
    (8*Q^2/X + 1) * (Q^3)^((36:ℝ)/125) ≤ 9 * Q^((49:ℝ)/50) := by
  have hp : 0 < Q := by linarith
  have h1 : 8*Q^2/X + 1 ≤ 9 * Q^((1:ℝ)/10) := by
    have h := div_le_div_of_nonneg_left (show 0 ≤ 8*Q^2 by positivity) (by positivity) hx
    rw [mul_div_assoc _ _ (Q^((19:ℝ)/10)), ← Real.rpow_natCast Q 2, ← Real.rpow_sub hp,
      show ((↑(2:ℕ) : ℝ) - 19/10) = 1/10 by norm_num] at h
    rw [Real.rpow_natCast] at h
    linarith [Real.one_le_rpow hq (by norm_num : (0:ℝ) ≤ 1/10)]
  calc
    _ ≤ 9*Q^((1:ℝ)/10) * (Q^3)^((36:ℝ)/125) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← Real.rpow_natCast_mul hp.le, ← Real.rpow_add hp]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq (by norm_num)) (by positivity)

lemma large_exponent {X Q : ℝ} (hX : 0 ≤ X) (hq : 1 ≤ Q) (hx : X ≤ Q^((19:ℝ)/10)) :
    (X * Q * Real.sqrt Q)^((36:ℝ)/125) ≤ Q^((49:ℝ)/50) := by
  have hp : 0 < Q := by linarith
  calc
    _ ≤ (Q^((19:ℝ)/10) * Q * Real.sqrt Q)^((36:ℝ)/125) :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hp.le) (by positivity)) (by norm_num)
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hp.ne', ← Real.rpow_add hp, ← Real.rpow_mul hp.le]
      exact Real.rpow_le_rpow_of_exponent_le hq (by norm_num)

lemma uniform_scale {q m k : ℕ} {Q D : ℝ} (hb : MassBound q m (36/125))
    (hd : 1 ≤ D) (hdq : D ≤ Q) (hx : 2*Q ≤ (q:ℝ)^k) :
    scaleMass q m k Q D ≤
      ((dyads (q^k)).card:ℝ) * (simConstant q * Q^((49:ℝ)/50)) := by
  let X := (q:ℝ)^k
  have hq := hb.base
  have hQ := hd.trans hdq
  have hp : 0 < Q := by linarith
  have hX : 0 < X := by unfold X; positivity
  let c := (4096*(q:ℝ)^4)^((36:ℝ)/125)
  have hc : 0 < c := by unfold c; positivity
  rcases le_total (Q^((19:ℝ)/10)) X with h|h
  · apply (reduced_mass hb hd hdq (by linarith)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.mul_rpow (by positivity : 0 ≤ 4096*(q:ℝ)^4) (by positivity : 0 ≤ Q^3)]
    have hh := mul_le_mul_of_nonneg_left (small_exponent hQ h) hc.le
    change (8*Q^2/X + 1) * (c * (Q^3)^((36:ℝ)/125)) ≤ 9*c*Q^((49:ℝ)/50)
    linarith
  · have hj : (1:ℝ) ≤ (dyads (q^k)).card := by
      simp only [dyads, card_range,Nat.cast_add,Nat.cast_one]; exact le_add_of_nonneg_left (by positivity)
    apply (simplex_mass hb hd hdq).trans
    apply le_trans _ (le_mul_of_one_le_left (mul_nonneg (simConstant_pos hq).le
      (Real.rpow_nonneg hp.le _)) hj)
    have hl : 128*(q:ℝ)^2 ≤ 4096*(q:ℝ)^4 := by
      have hh : (1:ℝ) ≤ q := by exact_mod_cast hq.le
      have ht := pow_le_pow_right₀ hh (by decide : 2 ≤ 4)
      linarith [sq_nonneg (q:ℝ)]
    rw [show 128*(q:ℝ)^2 * (q:ℝ)^k * Q * Real.sqrt Q =
      128*(q:ℝ)^2 * (X * Q * Real.sqrt Q) by unfold X; ring,
      Real.mul_rpow (by positivity : 0 ≤ 128*(q:ℝ)^2) (by positivity)]
    calc
      _ ≤ 2 * (c * Q^((49:ℝ)/50)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) hl hb.nonneg)
          (large_exponent hX.le hQ h) (by positivity) hc.le
      _ ≤ _ := by
        change 2 * (c * Q^((49:ℝ)/50)) ≤ 9*c*Q^((49:ℝ)/50)
        linarith [show 0 ≤ c * Q^((49:ℝ)/50) by positivity]

def simultaneous (X : ℕ) (Q : ℝ) (a b : ℕ) : Prop :=
  ∃ d : ℕ, ∃ u v : ℤ, 1 ≤ d ∧ (d:ℝ) ≤ Q ∧
    |(d:ℝ)*a - (X:ℝ)*u| ≤ Q ∧ |(d:ℝ)*b - (X:ℝ)*v| ≤ Q

def simultaneousSet (X : ℕ) (Q : ℝ) :=
  ((range X) ×ˢ (range X)).filter fun p => simultaneous X Q p.1 p.2

theorem simultaneous_weighted {q m k : ℕ} {Q : ℝ} (hb : MassBound q m (36/125))
    (hm : 0 < m) (hmq : m ≤ q) (hQ : 1 ≤ Q) (hx : 2*Q ≤ (q:ℝ)^k) :
    (∑ p ∈ simultaneousSet (q^k) Q,
        F q m k ((p.1:ℝ)/(q:ℝ)^k) * F q m k ((p.2:ℝ)/(q:ℝ)^k)) ≤
      ((dyads (q^k)).card:ℝ)^2 * (simConstant q * Q^((49:ℝ)/50)) := by
  let X := q^k
  let J := (dyads X).filter (fun i => scale i ≤ Q)
  let P := fun (i : ℕ) (p : ℕ × ℕ) => nearPair ((q:ℝ)^k) Q (scale i) p.1 p.2
  let w := fun p : ℕ × ℕ => G q m k p.1 * G q m k p.2
  let B := simConstant q * Q^((49:ℝ)/50)
  have hq := hb.base
  have hn : 0 < q := by omega
  have hX : Q ≤ (X:ℝ) := by
    unfold X
    rw [Nat.cast_pow]
    linarith
  have hw : ∀ p, 0 ≤ w p := fun p => mul_nonneg (G_nonneg _ _ _ _) (G_nonneg _ _ _ _)
  have hcov : ∀ p ∈ simultaneousSet X Q, ∃ i ∈ J, P i p := by
    intro p hp
    obtain ⟨d,u,v,h1,h2,h3,h4⟩ := (mem_filter.mp hp).2
    obtain ⟨i,hi,hi1,hi2⟩ := scale_cover (by exact_mod_cast h1 : (1:ℝ) ≤ d) (h2.trans hX)
    refine ⟨i,mem_filter.mpr ⟨hi,hi1.trans h2⟩,d,u,v,hi1,hi2,?_,?_⟩
    · simpa only [X,Nat.cast_pow] using h3
    · simpa only [X,Nat.cast_pow] using h4
  have hbound (i) (hi : i ∈ J) : ∑ p ∈ (simultaneousSet X Q).filter (P i), w p ≤
      ((dyads X).card:ℝ)*B := by
    have hsub : (simultaneousSet X Q).filter (P i) ⊆ ((range X) ×ˢ (range X)).filter (P i) :=
      filter_subset_filter _ (filter_subset _ _)
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hw p)).trans
    have he : (∑ p ∈ ((range X) ×ˢ (range X)).filter (P i), w p) =
        scaleMass q m k Q (scale i) := by
      simp only [P, w, X, scaleMass, sum_filter, sum_product, mul_sum, mul_ite, mul_zero]
    rw [he]
    exact uniform_scale hb (scale_one i) (mem_filter.mp hi).2 hx
  have hcard : (J.card:ℝ) ≤ (dyads X).card := by exact_mod_cast card_filter_le _ _
  have hB : 0 ≤ B := mul_nonneg (simConstant_pos hq).le (by positivity)
  calc
    _ ≤ ∑ p ∈ simultaneousSet X Q, w p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1,h2⟩ := mem_product.mp (mem_filter.mp hp).1
      exact mul_le_mul (F_grid_le_G hn hm hmq k _ (mem_range.mp h1))
        (F_grid_le_G hn hm hmq k _ (mem_range.mp h2)) (F_nonneg _ _ _ _) (G_nonneg _ _ _ _)
    _ ≤ (J.card:ℝ) * (((dyads X).card:ℝ)*B) := cover_weight _ _ P w hw _ hcov hbound
    _ ≤ ((dyads X).card:ℝ) * (((dyads X).card:ℝ)*B) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [← mul_assoc, ← sq]

theorem simultaneous_large_bases :
    ∃ q₀ : ℕ, 16 ≤ q₀ ∧ ∀ q m : ℕ, q₀ ≤ q →
    ⌈(q : ℝ) ^ ((57 : ℝ) / 80)⌉₊ ≤ m → m ≤ q →
    ∀ k : ℕ, ∀ Q : ℝ, 1 ≤ Q → 2*Q ≤ (q:ℝ)^k →
    (∑ p ∈ simultaneousSet (q^k) Q,
        F q m k ((p.1:ℝ)/(q:ℝ)^k) * F q m k ((p.2:ℝ)/(q:ℝ)^k)) ≤
      ((dyads (q^k)).card:ℝ)^2 * (simConstant q * Q^((49:ℝ)/50)) := by
  have he : (0:ℝ) < 1/2000 := by norm_num
  obtain ⟨T,hT⟩ := eventually_atTop.mp (log_loss he)
  refine ⟨max T 16,le_max_right _ _,?_⟩
  intro q m hq hm hmq k Q hQ hx
  have hq1 : 1 < q := by omega
  have hb := massBound_of_scale hq1 he hm (hT q (by omega))
  rw [show (23:ℝ)/80 + 1/2000 = 36/125 by norm_num] at hb
  have hp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) (Nat.ceil_le.mp hm)
  exact simultaneous_weighted hb (by exact_mod_cast hp) hmq hQ hx

end
end LargeBaseDigits
