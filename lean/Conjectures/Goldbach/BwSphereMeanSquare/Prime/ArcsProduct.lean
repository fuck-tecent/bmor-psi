import Conjectures.Goldbach.BwSphereMeanSquare.Prime.ArcsBasics

namespace SpBWA.Farey
open Finset SpBW Real
noncomputable section

def model (I : Finset ℕ) (q : ℕ) (β : ℝ) : ℂ := (c q : ℂ) * V I β
def err (K X H q β : ℝ) := K * log X ^ 2 * √q * (√X + H * √|β|)

variable {C K X H : ℝ} (f : Frame C X H)
include f

theorem v_geom_sqrt {I : Finset ℕ} (hi : OK C X H I) {β : ℝ} (hβ : |β| ≤ 1/2) :
    √|β| * ‖V I β‖ ≤ C * √X := by
  have hc := f.cp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (abs_nonneg _), mul_pow, sq_sqrt f.xp.le]
  calc
    _ = (|β| * ‖V I β‖) * ‖V I β‖ := by ring
    _ ≤ 1 * (C * H) := mul_le_mul (v_geom hi hβ) (v_le hi β) (by positivity) (by norm_num)
    _ ≤ 1 * (C * (C * X)) := by gcongr; exact f.hh
    _ = _ := by ring

theorem cross_bound (hk : 1 ≤ K) {I : Finset ℕ} (hi : OK C X H I)
    {q : ℕ} (hp : 1 ≤ q) (hq : (q:ℝ) ≤ H / √X) {β : ℝ} (hβ : |β| ≤ 1/2) :
    err K X H q β * ‖model I q β‖ ≤ 16 * K * C * log X ^ 6 * H * √X := by
  have hc := f.cp
  have hh := f.hp
  have hl := f.lo
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hp
  have hsq : √q ≤ q := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hq']⟩
  have hb : |c q| * √q ≤ 8 * log X :=
    (mul_le_mul_of_nonneg_left hsq (abs_nonneg _)).trans (f.c_bound' hp (hq.trans f.uh))
  have hg := v_geom_sqrt f hi hβ
  have hv := v_le hi β
  rw [err, model, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = K * log X ^ 2 * (|c q| * √q) *
      (√X * ‖V I β‖ + H * (√|β| * ‖V I β‖)) := by ring
    _ ≤ K * log X ^ 2 * (8 * log X) *
      (√X * (C * H) + H * (C * √X)) := by gcongr
    _ = 16 * K * C * log X ^ 3 * H * √X := by ring
    _ ≤ _ := by gcongr; norm_num

theorem err_sq (K : ℝ) {q β : ℝ} (hp : 0 ≤ q) (hq : q ≤ H / √X)
    (hβ : |β| * q * (H / √X) ≤ 1) :
    err K X H q β ^ 2 ≤ 4 * K ^ 2 * log X ^ 6 * H * √X := by
  have hs := sqrt_pos.mpr f.xp
  have hh := f.hp
  have hl := f.lo
  have h1 : q * (√X)^2 ≤ H * √X := by
    simpa only [sq,mul_assoc] using mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hs).mp hq) hs.le
  have h2 : q * (H * √|β|)^2 ≤ H * √X := by
    rw [mul_pow, sq_sqrt (abs_nonneg _)]
    rw [← mul_div_assoc, div_le_iff₀ hs, one_mul] at hβ
    nlinarith only [mul_le_mul_of_nonneg_left hβ hh.le]
  have h3 : q * (√X + H * √|β|)^2 ≤ 4 * H * √X := by
    nlinarith only [h1,h2,mul_nonneg hp (sq_nonneg (√X - H * √|β|))]
  calc
    _ = K^2 * log X ^ 4 * (q * (√X + H * √|β|)^2) := by
      rw [err,mul_pow,mul_pow,sq_sqrt hp]
      ring
    _ ≤ K^2 * log X ^ 6 * (4 * H * √X) := by gcongr; norm_num
    _ = _ := by ring

omit f in
theorem algebra (a b u v : ℂ) {E D F : ℝ} (ha : ‖a-u‖ ≤ E) (hb : ‖b-v‖ ≤ E)
    (he : E^2 ≤ F) (hu : E * ‖u‖ ≤ D) (hv : E * ‖v‖ ≤ D) :
    ‖a*b-u*v‖ ≤ F + D + D := by
  have ep := (norm_nonneg _).trans ha
  rw [show a*b-u*v = ((a-u)*(b-v)+(a-u)*v)+(b-v)*u by ring]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul]
    exact (mul_le_mul ha hb (norm_nonneg _) ep).trans (by rwa [← sq])
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans hv
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans hu

theorem product_bound (hk : 1 ≤ K) (ha : Approx C K) {I J : Finset ℕ}
    (hi : OK C X H I) (hj : OK C X H J)
    {x : ℝ} {q a : ℕ} (hp : 1 ≤ q) (hq : (q:ℝ) ≤ H / √X) (haq : a ∈ R q)
    {β : ℝ} {k : ℤ} (he : x = (a:ℝ)/q + β + k) (hb : |β| ≤ 1/2)
    (hs : |β| * q * (H / √X) ≤ 1) :
    ‖P I x * P J x - model I q β * model J q β‖ ≤
      (4 * K ^ 2 + 32 * K * C) * log X ^ 6 * H * √X := by
  have cop := (mem_filter.mp haq).2
  have app (S : Finset ℕ) (h : OK C X H S) :
      ‖P S x - model S q β‖ ≤ err K X H q β := by
    rw [he,p_shift]
    exact ha X H f.hx f.hs f.hh S h q a hp hq cop β (by linarith)
  exact (algebra _ _ _ _ (app I hi) (app J hj) (err_sq f K (by positivity) hq hs)
    (cross_bound f hk hi hp hq hb) (cross_bound f hk hj hp hq hb)).trans_eq (by ring)

end
end SpBWA.Farey

namespace SpBWA.Farey
open Finset SpBW Real
noncomputable section

abbrev Point := Σ _r : ℕ, ℕ
def W (H : ℝ) : Finset Point := (Icc 1 (Q H)).sigma R

def angle (x : ℝ) (p : Point) : ℝ := x - (p.2:ℝ) / p.1
def res (x : ℝ) (p : Point) : ℝ := angle x p - (round (angle x p) : ℝ)
def close (C H x : ℝ) (p : Point) : Prop := |res x p| * p.1 * (C * √H) < 1/2

def part (I J : Finset ℕ) (x : ℝ) (p : Point) : ℂ :=
  model I p.1 (angle x p) * model J p.1 (angle x p)

theorem model_shift (I : Finset ℕ) (q : ℕ) (x : ℝ) (k : ℤ) :
    model I q (x+k) = model I q x := by rw [model, v_shift, model]

theorem part_eq {x β : ℝ} {k : ℤ} {q a : ℕ} (he : x = (a:ℝ)/q + β + k)
    (I J : Finset ℕ) :
    part I J x ⟨q,a⟩ = model I q β * model J q β := by
  have h : angle x ⟨q,a⟩ = β + k := by
    dsimp [angle]
    linarith
  rw [part,h,model_shift,model_shift]

theorem res_eq (x : ℝ) (p : Point) :
    x = (p.2:ℝ)/p.1 + res x p + (round (angle x p):ℝ) := by
  unfold res angle
  ring

theorem part_res (I J : Finset ℕ) (x : ℝ) (p : Point) :
    part I J x p = model I p.1 (res x p) * model J p.1 (res x p) :=
  part_eq (res_eq x p) I J

theorem mod_sum (H : ℝ) (I J : Finset ℕ) (x : ℝ) :
    M H I J x = ∑ p ∈ W H, part I J x p := by
  rw [W, sum_sigma, M]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  dsimp [part,model,angle]
  rw [Complex.ofReal_pow]
  ring

theorem memW {H : ℝ} {p : Point} :
    p ∈ W H ↔ (1 ≤ p.1 ∧ p.1 ≤ Q H) ∧ p.2 ∈ R p.1 := by
  simp only [W,mem_sigma,mem_Icc]

def cap (C X : ℝ) := 16 * C * log X

variable {C X H : ℝ} (f : Frame C X H)
include f

theorem countW : ((W H).card : ℝ) ≤ √H := by
  have hcard : (W H).card ≤ (Q H)^2 := by
    rw [W,card_sigma]
    calc
      _ ≤ ∑ _q ∈ Icc 1 (Q H), Q H := by
        refine sum_le_sum fun q hq => ?_
        exact (card_filter_le ..).trans (by simpa using (mem_Icc.mp hq).2)
      _ = _ := by simp [sq]
  exact le_trans (by exact_mod_cast hcard : ((W H).card:ℝ) ≤ (Q H:ℝ)^2) f.Qd

theorem denom {p : Point} (hp : p ∈ W H) :
    (p.1:ℝ) ≤ √H := (Nat.cast_le.mpr (memW.mp hp).1.2).trans f.QD

theorem denC {p : Point} (hp : p ∈ W H) :
    (p.1:ℝ) ≤ C * √H :=
  (denom f hp).trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [f.hc]))

theorem unique {x : ℝ} {p r : Point} (hp : p ∈ W H) (hr : r ∈ W H)
    (h1 : close C H x p) (h2 : close C H x r) : p = r := by
  have hh1 := (mul_le_mul_of_nonneg_left (denC f hr)
    (by positivity : 0 ≤ |res x p| * p.1)).trans_lt h1
  have hh2 := (mul_le_mul_of_nonneg_left (denC f hp)
    (by positivity : 0 ≤ |res x r| * r.1)).trans_lt h2
  obtain ⟨h₁,h₂⟩ := separate (memW.mp hp).2 (memW.mp hr).2
    ((res_eq x p).symm.trans (res_eq x r)) (by linarith only [hh1,hh2])
  exact Sigma.ext h₁ (heq_of_eq h₂)

theorem near_large {x : ℝ} {p : Point} (hp : p ∈ W H) (hn : close C H x p)
    {q a : ℕ} (hq : (q:ℝ) ≤ H / √X) (haq : a ∈ R q) {β : ℝ} {k : ℤ}
    (he : x = (a:ℝ)/q + β + k) (hs : |β| * q * (H / √X) ≤ 1)
    (hne : p ≠ ⟨q,a⟩) : H / √X ≤ 2 * p.1 := by
  by_contra! hh
  have h₁ := (mul_le_mul_of_nonneg_left (hq.trans f.ud)
    (by positivity : 0 ≤ |res x p| * p.1)).trans_lt hn
  have h₂ : |β| * q * p.1 ≤ 1/2 := by
    linarith only [hs, mul_le_mul_of_nonneg_left hh.le (by positivity : 0 ≤ |β| * q)]
  obtain ⟨e₁,e₂⟩ := separate (memW.mp hp).2 haq ((res_eq x p).symm.trans he)
    (by linarith only [h₁,h₂])
  exact hne (Sigma.ext e₁ (heq_of_eq e₂))

theorem near_bound {x : ℝ} {p : Point} (hp : p ∈ W H) (h : H / √X ≤ 2 * p.1)
    {I : Finset ℕ} (hi : OK C X H I) :
    ‖model I p.1 (res x p)‖ ≤ cap C X * √X := by
  have hc := f.cp
  have hl := f.lo
  have ht := f.c_bound' (memW.mp hp).1.1 ((denom f hp).trans f.dh)
  have hs := (div_le_iff₀ (sqrt_pos.mpr f.xp)).mp h
  rw [model,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ |c p.1| * (C * (2 * p.1 * √X)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (v_le hi _).trans (mul_le_mul_of_nonneg_left hs hc.le)
    _ = (|c p.1| * p.1) * (2*C*√X) := by ring
    _ ≤ (8 * log X) * (2*C*√X) := by gcongr
    _ = _ := by rw [cap]; ring

theorem far_bound {x : ℝ} {p : Point} (hp : p ∈ W H) (hn : ¬close C H x p)
    {I : Finset ℕ} (hi : OK C X H I) :
    ‖model I p.1 (res x p)‖ ≤ cap C X * √H := by
  have hc := f.cp
  have hl := f.lo
  have ht := f.c_bound' (memW.mp hp).1.1 ((denom f hp).trans f.dh)
  have hg := v_geom hi (show |res x p| ≤ 1/2 from abs_sub_round _)
  have h1 : 1 ≤ 2 * (|res x p| * p.1 * (C * √H)) := by
    have h := le_of_not_gt hn
    linarith only [h]
  rw [model,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ (|c p.1| * ‖V I (res x p)‖) * (2 * (|res x p| * p.1 * (C * √H))) :=
      le_mul_of_one_le_right (by positivity) h1
    _ = (|c p.1| * p.1) * (|res x p| * ‖V I (res x p)‖) * (2*C*√H) := by ring
    _ ≤ (8 * log X) * 1 * (2*C*√H) := by gcongr
    _ = _ := by rw [cap]; ring

theorem far_total {x : ℝ} {I J : Finset ℕ} (hi : OK C X H I) (hj : OK C X H J)
    (S : Finset Point) (hS : S ⊆ W H) (hn : ∀ p ∈ S, ¬close C H x p) :
    ‖∑ p ∈ S, part I J x p‖ ≤ cap C X ^ 2 * H * √H := by
  have cc : (S.card:ℝ) ≤ √H := (Nat.cast_le.mpr (card_le_card hS)).trans (countW f)
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _p ∈ S, (cap C X * √H)^2 := by
      refine sum_le_sum fun p hp => ?_
      rw [part_res,norm_mul,sq]
      exact mul_le_mul (far_bound f (hS hp) (hn p hp) hi) (far_bound f (hS hp) (hn p hp) hj)
        (norm_nonneg _) ((norm_nonneg _).trans (far_bound f (hS hp) (hn p hp) hi))
    _ = (cap C X)^2 * H * S.card := by
      rw [sum_const,nsmul_eq_mul,mul_pow,sq_sqrt f.hp.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cc (mul_nonneg (sq_nonneg _) f.hp.le)

theorem tail_bound {I J : Finset ℕ} (hi : OK C X H I) (hj : OK C X H J)
    {x : ℝ} {q a : ℕ} (hq : (q:ℝ) ≤ H / √X) (haq : a ∈ R q)
    {β : ℝ} {k : ℤ} (he : x = (a:ℝ)/q + β + k)
    (hs : |β| * q * (H / √X) ≤ 1) :
    ‖∑ p ∈ (W H).erase ⟨q,a⟩, part I J x p‖ ≤
      cap C X ^ 2 * H * √H + cap C X ^ 2 * H * √X := by
  let S := (W H).erase ⟨q,a⟩
  have hS : S ⊆ W H := erase_subset _ _
  by_cases hn : ∃ p ∈ S, close C H x p
  · obtain ⟨p,hp,hnear⟩ := hn
    have hbig := near_large f (hS hp) hnear hq haq he hs (mem_erase.mp hp).1
    have hrest : ∀ r ∈ S.erase p, ¬close C H x r := by
      intro r hr hclose
      obtain ⟨hne,hr⟩ := mem_erase.mp hr
      exact hne (unique f (hS hr) (hS hp) hclose hnear)
    change ‖∑ p ∈ S, part I J x p‖ ≤ _
    rw [← sum_erase_add _ _ hp]
    apply (norm_add_le ..).trans
    refine add_le_add (far_total f hi hj _ ((erase_subset ..).trans hS) hrest) ?_
    rw [part_res,norm_mul]
    calc
      _ ≤ (cap C X * √X)^2 := by
        rw [sq]
        exact mul_le_mul (near_bound f (x:=x) (hS hp) hbig hi) (near_bound f (x:=x) (hS hp) hbig hj)
          (norm_nonneg _) ((norm_nonneg _).trans (near_bound f (x:=x) (hS hp) hbig hi))
      _ = cap C X ^ 2 * √X * √X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left f.hs (sq_nonneg _)) (sqrt_nonneg _)
  · push Not at hn
    have hh := f.hp
    exact (far_total f hi hj S hS hn).trans (le_add_of_nonneg_right (by positivity))

end
end SpBWA.Farey
