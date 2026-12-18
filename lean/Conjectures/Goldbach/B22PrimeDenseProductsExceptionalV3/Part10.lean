import Conjectures.Goldbach.B22PrimeDenseProductsExceptionalV3.Part09

namespace B22V3Proof

/- Source unit OnceTelescope.lean -/
section UnitOnceTelescope
/- Sum the step errors. The two endpoint constants in the primitive
   cancel, including for a singleton interval. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mob B22Dual
open B22V2 hiding band

variable {n a l r u : ℕ} {C : ℝ}

lemma Good.endpoint (h : Good C) (w : Window n u) (ha : a ∈ band n) :
    |primitive (curve n u a) - 1| ≤ 132*C/logs n := by
  have hc := h.pos
  have he := h.primitive_bound (w.room ha)
  rw [floor_curve n u (band_mem ha).1] at he
  refine he.trans ((div_le_div_iff₀ (logs_pos _) (logs_pos _)).mpr ?_)
  linarith [mul_le_mul_of_nonneg_left (w.hd a ha) hc.le]

lemma Good.sum_step (h : Good C) (w : Window n u) (hl : l ≤ r)
    (hs : Icc l r ⊆ band n) :
    |(∑ a ∈ Ico l r, harm (D n a/u)/a) -
      2*(primitive (curve n u l)-primitive (curve n u r))| ≤ (2+C)/logs n := by
  let f := fun a => primitive (curve n u a)
  have he : f l - f r = ∑ a ∈ Ico l r, (f a - f (a+1)) := by
    have hh := sum_Ico_sub (fun a => -f a) hl
    simp only [neg_sub_neg] at hh
    exact hh.symm
  have hf (a : ℕ) (ha : a ∈ Ico l r) :
      |harm (D n a/u)/a-2*(f a - f (a+1))| ≤
        (1/(a:ℝ))*((2+C)/logs n^2) := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp ha
    have he := hs (mem_Icc.mpr ⟨ha,hb.le⟩)
    have hg := hs (mem_Icc.mpr ⟨ha.trans (Nat.le_succ _),hb⟩)
    exact h.step (logs_pos n) (band_mem he).1 (w.room hg) (w.ha _ he) (w.lower hg)
  have hh := (sum_le_sum_of_subset_of_nonneg (Ico_subset_Icc_self.trans hs)
    (fun i _ _ => by positivity)).trans (band_sum w.hn)
  have hp := logs_pos n
  have hc := h.pos
  change |(∑ a ∈ Ico l r, harm (D n a/u)/a) - 2*(f l - f r)| ≤ _
  rw [he,mul_sum,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hf).trans ?_)
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right hh (by positivity :
    0 ≤ (2+C)/logs n^2)).trans (le_of_eq (by field_simp))

theorem Good.telescope (h : Good C) (w : Window n u) (hl : l ≤ r)
    (hs : Icc l r ⊆ band n) :
    |∑ a ∈ Icc l r, harm (D n a/u)/a| ≤ 600*C/logs n := by
  have hu := hs (mem_Icc.mpr ⟨le_rfl,hl⟩)
  have hv := hs (mem_Icc.mpr ⟨hl,le_rfl⟩)
  have he := h.sum_step w hl hs
  have a := h.endpoint w hu
  have b := h.endpoint w hv
  have hc := h.pos
  have ht : |harm (D n r/u)/r| ≤ 33*C/logs n := by
    have hr : (1:ℝ) ≤ r := by exact_mod_cast (band_mem hv).1
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
    refine (div_le_self (abs_nonneg _) hr).trans ((h.2 _).trans ?_)
    rw [div_le_div_iff₀ (logs_pos _) (logs_pos _)]
    linarith [mul_le_mul_of_nonneg_left (w.hd r hv) hc.le]
  have hset : Icc l r = Ico l (r+1) := by ext; simp
  rw [hset,sum_Ico_succ_top hl]
  have hmore : (2+C)/logs n ≤ 3*C/logs n :=
    div_le_div_of_nonneg_right (by linarith [h.1]) (logs_pos _).le
  rw [abs_le] at a b he ht ⊢
  have hp : 0 ≤ C/logs n := div_nonneg h.pos.le (logs_pos n).le
  simp only [div_eq_mul_inv] at a b he ht hp hmore ⊢
  constructor <;> linarith

theorem Good.on_band (h : Good C) (w : Window n u) {s : Finset ℕ}
    (hs : s ⊆ band n) (hc : IntervalOn (· ∈ s)) :
    |∑ a ∈ s, harm (D n a/u)/a| ≤ 600*C/logs n := by
  by_cases hp : s.Nonempty
  · have he : s = Icc (s.min' hp) (s.max' hp) := by
      ext i
      rw [mem_Icc]
      exact ⟨fun hi => ⟨s.min'_le _ hi,s.le_max' _ hi⟩,fun h =>
        hc h.1 h.2 (s.min'_mem hp) (s.max'_mem hp)⟩
    have hl := s.min'_le _ (s.max'_mem hp)
    rw [he] at hs ⊢
    exact h.telescope w hl hs
  · rw [not_nonempty_iff_eq_empty.mp hp,sum_empty,abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) h.pos.le) (logs_pos _).le

end B22Once
end
end UnitOnceTelescope

/- Source unit OnceSmooth.lean -/
section UnitOnceSmooth
/- Transport signed cancellation in a through the smooth-number
   identity. The upper limit in the smooth factor is fixed before
   exchanging sums, using harm(0)=0. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mob B22Dual
open B22V2 hiding band
open scoped Classical

variable {n X r t : ℕ} {s : Finset ℕ} {C : ℝ}

def along (n r t : ℕ) (s : Finset ℕ) :=
  ∑ a ∈ s, harm (D n a/(r*t))/a

lemma smooth_extend (r : ℕ) (h : X ≤ n) :
    smoothHarm r (X/r) = smoothSum r (n/r) (fun t => harm (X/(r*t))/t) := by
  simp only [smoothHarm,smoothSum,Nat.div_div_eq_div_mul]
  refine sum_subset (Icc_subset_Icc le_rfl (Nat.div_le_div_right h)) ?_
  intro t ht ht'
  have hh : X/r < t := lt_of_not_ge fun he => ht' (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,he⟩)
  rw [←Nat.div_div_eq_div_mul,Nat.div_eq_of_lt hh]
  simp [harm]

lemma smooth_swap (hn : 1 ≤ n) (hs : s ⊆ band n) (r : ℕ) :
    (∑ a ∈ s, smoothHarm r (D n a/r)/a) = smoothSum r (n/r) (fun t => along n r t s/t) := by
  have he (a : ℕ) (ha : a ∈ s) := smooth_extend r (D_range hn (hs ha)).2
  rw [sum_congr (s₁ := s) rfl (fun (a : ℕ) ha => congrArg (·/(a:ℝ)) (he a ha))]
  simp only [smoothSum,along,sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : supportedOn r t
  · simp only [h,ite_true]
    exact sum_congr rfl fun a _ => by ring
  · simp [h]

lemma Good.along_abs (h : Good C) (hn : 1 ≤ n) (hs : s ⊆ band n) (r t : ℕ) :
    |along n r t s| ≤ C*logs n := by
  have hc := h.pos
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (band_sum hn) hc.le))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity))
  refine sum_le_sum fun a _ => ?_
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a),mul_one_div]
  exact div_le_div_of_nonneg_right ((h.2 _).trans (div_le_self hc.le (logs_ge _))) (Nat.cast_nonneg _)

lemma Good.collect (h : Good C) (hn : 1 ≤ n) (hs : s ⊆ band n)
    (head : ∀ t : ℕ, 1 ≤ t → (t:ℝ) ≤ (n:ℝ)^(5/192:ℝ) →
      |along n r t s| ≤ 600*C/logs n) :
    |∑ a ∈ s, smoothHarm r (D n a/r)/a| ≤
      (600*C/logs n)*smoothRecip r (n/r) +
      C*(logs n/(n:ℝ)^(5/384:ℝ)*smoothWeight r (n/r)) := by
  have hc := h.pos
  have hl := logs_pos n
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [smooth_swap hn hs,smoothRecip,smoothWeight,smoothSum,smoothSum,smoothSum,
    mul_sum,mul_sum,mul_sum,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  have ht' := (mem_Icc.mp ht).1
  by_cases hd : supportedOn r t
  · rw [ite_eq_left hd,ite_eq_left hd,ite_eq_left hd,abs_div,Nat.abs_cast]
    rcases le_total (t:ℝ) ((n:ℝ)^(5/192:ℝ)) with he|he
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (head t ht' he) (Nat.cast_nonneg _)
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      refine (div_le_div_of_nonneg_right (h.along_abs hn hs r t) (Nat.cast_nonneg _)).trans ?_
      rw [div_eq_mul_one_div (C*logs n) t]
      exact (mul_le_mul_of_nonneg_left (smooth_tail hn ht' he)
        (mul_nonneg hc.le hl.le)).trans (le_of_eq (by ring))
  · simp [hd]

end B22Once
end
end UnitOnceSmooth

/- Source unit OnceRestricted.lean -/
section UnitOnceRestricted
/- Signed harmonic cancellation with a moving cutoff, including
   the factor 1/r. This is used only against physical intervals. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mob B22Dual B22Mean
open B22V2 hiding band

variable {n r : ℕ} {s : Finset ℕ} {C : ℝ}

theorem Good.restricted_sum (h : Good C) (hn : 1 ≤ n)
    (hL : 2*logs n^2 ≤ (n:ℝ)^(1/32:ℝ)) (hl : logs n^2 ≤ (n:ℝ)^(1/384:ℝ))
    (hr : 1 ≤ r) (hr' : (r:ℝ) ≤ (n:ℝ)^(1/192:ℝ))
    (hs : s ⊆ band n) (hc : IntervalOn (· ∈ s)) :
    |∑ a ∈ s, restricted (D n a) r / a| ≤ (601*C/logs n) * (divCount r/r) := by
  have hp := logs_pos n
  have hC := h.pos
  have ht := tot_pos hr
  have hd := (smoothRecip_le r (n/r) hr).trans ((div_le_iff₀ ht).mpr (totient_divCount hr))
  have hh := h.collect (r := r) hn hs
    (fun t h₁ h₂ => h.on_band (window hn hL hr h₁ hr' h₂) hs hc)
  have hm := remainder (X := n) (K := 1) hn hr hr' hl
  rw [pow_one] at hm
  have hg : |∑ a ∈ s, smoothHarm r (D n a/r)/a| ≤ 601*C/logs n * divCount r := by
    refine (hh.trans (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity))
      (mul_le_mul_of_nonneg_left hm hC.le))).trans ?_
    exact (add_le_add le_rfl (le_mul_of_one_le_right
      (by positivity : 0 ≤ C*(1/logs n)) (divCount_ge hr))).trans (le_of_eq (by ring))
  simp_rw [harmonic_identity _ r hr,mul_div_assoc]
  rw [←mul_sum,abs_mul,abs_div,Nat.abs_cast]
  refine (mul_le_mul (div_le_div_of_nonneg_right (mu_le r) (Nat.cast_nonneg _))
    hg (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

theorem Good.reverse (h : Good C) : OrdinaryAt 1 := by
  have hc := h.pos
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1] with X hX
  have hh := abel_harm (f := fun j => (j:ℝ)) hX
  have he (j : ℕ) (hj : j ∈ Icc 1 X) : mu j/j * j = mu j :=
    div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt (mem_Icc.mp hj).1))
  rw [sum_congr rfl he] at hh
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_mul] at hh
  rw [part,hh,pow_one]
  have hs := (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.sub_le X 1))
    (fun j _ _ => abs_nonneg (harm j))).trans (h.avg X)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,Nat.abs_cast]
  exact (add_le_add (mul_le_mul_of_nonneg_left (h.2 _) (Nat.cast_nonneg _))
    ((abs_sum_le_sum_abs _ _).trans hs)).trans (le_of_eq (by ring))

theorem harmonic_iff : HarmonicAt 1 ↔ OrdinaryAt 1 := by
  refine ⟨fun h => ?_,fun h => h.harmonic⟩
  obtain ⟨_,hh⟩ := data h
  exact hh.reverse

end B22Once
end
end UnitOnceRestricted

/- Source unit OnceData.lean -/
section UnitOnceData
/- A common uniform constant for the rational mean at a fixed
   cutoff and the integrated mean at the moving cutoff. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mob B22Dual B22Mean
open B22V2 hiding band

variable {n q r : ℕ} {C : ℝ}

structure Info (n q : ℕ) (C : ℝ) : Prop extends Data 1 n q C where
  signed : ∀ (s : Finset ℕ), s ⊆ band n → IntervalOn (· ∈ s) → ∀ r : ℕ, r ∣ q →
    |∑ a ∈ s, restricted (D n a) r / a| ≤ amp 1 n q C / r

lemma amp_mono {A B : ℝ} (h : A ≤ B) (n q : ℕ) : amp 1 n q A ≤ amp 1 n q B :=
  mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h
    (pow_nonneg (logs_pos _).le _)) (divCount_nonneg _)

theorem setup (h : OrdinaryAt 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q:ℝ) ≤ (n:ℝ)^(1/192:ℝ) → Info n q C := by
  obtain ⟨A,hA,hv⟩ := prepare h
  obtain ⟨B,hB⟩ := data h.harmonic
  have hb := hB.pos
  refine ⟨A+601*B,by positivity,?_⟩
  filter_upwards [hv,room,logs_lt_power (by norm_num : (0:ℝ) < 1/384) 2] with n hh hl hr
  intro q hq hq'
  have hd := hh q hq hq'
  have hp := logs_pos n
  have he : A ≤ A + 601*B := by linarith
  refine ⟨⟨hd.hn,hq,by positivity,?_,?_⟩,?_⟩
  · exact fun X r hu hx hr => (hd.hm X r hu hx hr).trans
      (div_le_div_of_nonneg_right (amp_mono he _ _) (Nat.cast_nonneg _))
  · exact fun x hx => (hd.ordinary x hx).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right he (by positivity)) (Nat.cast_nonneg _))
  · intro s hs hc r hdv
    have h₁ := Nat.pos_of_dvd_of_pos hdv hq
    have h₂ := (Nat.cast_le.mpr (Nat.le_of_dvd hq hdv)).trans hq'
    refine (hB.restricted_sum hd.hn hl hr h₁ h₂ hs hc).trans ?_
    rw [amp,pow_one,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left hA.le) hp.le) (divCount_dvd (Nat.ne_of_gt hq) hdv)
      (divCount_nonneg _) (by positivity)) (Nat.cast_nonneg _)

end B22Once
end
end UnitOnceData

/- Source unit OnceProduct.lean -/
section UnitOnceProduct
/- The same divisor weights as in the product bound, now applied
   after summing in a on an interval and keeping the signs. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band
open scoped Classical

variable {n q d e : ℕ} {s : Finset ℕ} {C : ℝ}

lemma Info.second_term (h : Info n q C) (hs : s ⊆ band n) (hc : IntervalOn (· ∈ s))
    (he : e ∣ q) (v : ℕ) :
    |(e.totient:ℝ) * (∑ a ∈ s, restricted (D n a) (e/e.gcd v)/a)| ≤ amp 1 n q C * (q.gcd v:ℝ) := by
  have hp := Nat.pos_of_dvd_of_pos he h.hq
  have hd := Nat.gcd_dvd_left e v
  have hb : (0:ℝ) < ((e/e.gcd v:ℕ):ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hp hd) (Nat.gcd_pos_of_pos_left v hp)
  have hh := h.signed s hs hc _ ((Nat.div_dvd_of_dvd hd).trans he)
  have heq : ((e/e.gcd v:ℕ):ℝ)*e.gcd v=e := by exact_mod_cast Nat.div_mul_cancel hd
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left v h.hq)
    (Nat.dvd_gcd (hd.trans he) (Nat.gcd_dvd_right e v))
  have ha := h.positive
  rw [abs_mul,Nat.abs_cast]
  refine (mul_le_mul (Nat.cast_le.mpr (Nat.totient_le e)) hh (abs_nonneg _)
    (Nat.cast_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) ha.le)
  rw [←heq]
  field_simp

lemma Info.second_bound (h : Info n q C) (hs : s ⊆ band n) (hc : IntervalOn (· ∈ s))
    (hd : d ∣ q) (v : ℕ) :
    |∑ a ∈ s, second (D n a) d v / a| ≤ divCount q * (amp 1 n q C * q.gcd v) := by
  simp_rw [second_eq (Nat.pos_of_dvd_of_pos hd h.hq),sum_div,mul_div_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum]
  have ha := h.positive
  refine (abs_sum_le_sum_abs _ _).trans (count_sum hd h.hq (by positivity) ?_)
  exact fun _ he => h.second_term hs hc ((Nat.dvd_of_mem_divisors he).trans hd) v

theorem Info.signed_product (h : Info n q C) (hs : s ⊆ band n) (hc : IntervalOn (· ∈ s)) (v : ℕ) :
    |∑ a ∈ s, product n q (D n a) v / a| ≤
      divCount q ^ 3 * (amp 1 n q C)^2 * (q.gcd v:ℝ) / q := by
  have ha := h.positive
  have hh := divCount_pos h.hq
  have hq : (0:ℝ) < q := by exact_mod_cast h.hq
  simp only [product,sum_div,mul_div_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let b := divCount q * (amp 1 n q C / q) * (divCount q * (amp 1 n q C * q.gcd v))
  refine le_trans (count_sum (dvd_refl q) h.hq (by unfold b; positivity : 0 ≤ b) ?_) (le_of_eq ?_)
  · intro d hd
    have hp : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hd' := Nat.dvd_of_mem_divisors hd
    rw [abs_mul,abs_div,Nat.abs_cast]
    refine mul_le_mul ?_ (h.second_bound hs hc hd' v) (abs_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right (h.coef_bound hd') hp.le).trans (le_of_eq (by field_simp))
  · unfold b
    ring

end B22Once
end
end UnitOnceProduct

/- Source unit OnceGate.lean -/
section UnitOnceGate
/- At fixed v the low condition cuts an initial interval and
   D(a)<v a terminal one. The strict ratio gate splits the
   intersection into two disjoint intervals. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band
open scoped Classical

variable {n q z v b : ℕ} {C : ℝ}

def lower (n z v : ℕ) := (band n).filter (fun a => D n a < v ∧ low n z a v)
def lowerSum (n z q v b : ℕ) : ℝ :=
  ∑ a ∈ lower n z v, if apart n a b then product n q (D n a) v/a else 0

lemma lower_interval (n z v : ℕ) : IntervalOn (· ∈ lower n z v) := by
  intro a b c hab hbc ha hc
  obtain ⟨ha,hv,_⟩ := mem_filter.mp ha
  obtain ⟨hc,_,hl⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp ha).1.trans_le hab,
    hbc.trans (mem_Ioc.mp hc).2⟩,(upperD_mono (band_mem ha).1 hab).trans_lt hv,
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbc)).trans hl⟩

lemma ratio_split {s : Finset ℕ} (hs : IntervalOn (· ∈ s)) (f : ℕ → ℝ)
    {B : ℝ} (hf : ∀ t ⊆ s, IntervalOn (· ∈ t) → |∑ a ∈ t, f a| ≤ B)
    (n b : ℕ) :
    |∑ a ∈ s, if apart n a b then f a else 0| ≤ 2*B := by
  let t := s.filter (fun a : ℕ => cutRatio n * (a:ℝ) < b)
  let u := s.filter (fun a : ℕ => cutRatio n * (b:ℝ) < a)
  have ht : IntervalOn (· ∈ t) := by
    intro x y z hxy hyz hx hz
    have hp := zero_le_one.trans (cutRatio_ge n)
    exact mem_filter.mpr ⟨hs hxy hyz (mem_filter.mp hx).1 (mem_filter.mp hz).1,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hyz) hp) (mem_filter.mp hz).2⟩
  have hu : IntervalOn (· ∈ u) := by
    intro x y z hxy hyz hx hz
    exact mem_filter.mpr ⟨hs hxy hyz (mem_filter.mp hx).1 (mem_filter.mp hz).1,
      (mem_filter.mp hx).2.trans_le (Nat.cast_le.mpr hxy)⟩
  have he : (∑ a ∈ s, if apart n a b then f a else 0) = (∑ a ∈ t, f a) + ∑ a ∈ u, f a := by
    unfold t u
    rw [sum_filter,sum_filter,←sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : cutRatio n * (a:ℝ) < b
    · simp [apart,h,apart_exclusive _ _ _ h]
    · simp [apart,h]
  rw [he,two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (hf t (filter_subset _ _) ht) (hf u (filter_subset _ _) hu))

lemma Info.lower_bound (h : Info n q C) (z v b : ℕ) :
    |lowerSum n z q v b| ≤
      2 * (divCount q ^ 3 * (amp 1 n q C)^2 * (q.gcd v:ℝ) / q) :=
  ratio_split (lower_interval n z v) (fun a => product n q (D n a) v/a)
    (fun _ hs hc => h.signed_product (hs.trans (filter_subset _ _)) hc v) n b

end B22Once
end
end UnitOnceGate

/- Source unit OnceLower.lean -/
section UnitOnceLower
/- Sum a before taking absolute values. The oscillating physical
   interval is independent of a once its ratio indicator is removed
   and retained in the signed coefficient. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band
open scoped Classical

variable {n q z b v : ℕ} {C τ : ℝ} {P : ℕ → Prop}

def lowerCost (n q : ℕ) (C : ℝ) :=
  2 * n * divCount q^3 * amp 1 n q C^2 / (q:ℝ) * (divCount q * ((logs q+2)*logs n))

def lowerMode (n z q v b : ℕ) (τ : ℝ) (P : ℕ → Prop) :=
  -((mangoldt v/v:ℝ):ℂ) * (lowerSum n z q v b:ℂ) * dom n τ (mask n 0 P) 1

lemma dom_apart (n a b : ℕ) (τ : ℝ) (P : ℕ → Prop) :
    dom n τ (mask n b P) a =
      if apart n a b then dom n τ (mask n 0 P) 1 else 0 := by
  have hh : apart n 1 0 := Or.inr (by simp)
  by_cases h : apart n a b <;> simp [dom,pace,mask,h,hh]

theorem lower_eq (n z q b : ℕ) (τ : ℝ) (P : ℕ → Prop) :
    lowMean n z q τ (mask n b P) = ∑ v ∈ Icc 1 n, lowerMode n z q v b τ P := by
  simp only [lowMean,smallV,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [lowerMode,lowerSum,lower,sum_filter,Complex.ofReal_sum,mul_sum,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [avgV,dom_apart]
  by_cases h : D n a < v ∧ low n z a v
  · by_cases hg : apart n a b
    · simp only [h,hg,true_and,ite_true,Complex.ofReal_div,Complex.ofReal_mul]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · simp [h,hg]
  · simp [h]

lemma Info.lower_term (h : Info n q C) (ht : 2*|τ| ≤ B₁ n) (hP : IntervalOn P)
    (z v b : ℕ) :
    ‖lowerMode n z q v b τ P‖ ≤
      (2 * n * divCount q^3 * amp 1 n q C^2 / (q:ℝ)) * vWeight q v * (4/(1+|τ|)) := by
  have hp := divCount_pos h.hq
  have hv := mang_nonneg v
  rw [lowerMode,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hv (Nat.cast_nonneg _)),Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.lower_bound z v b)
      (div_nonneg hv (Nat.cast_nonneg _))) (dom_mask h.hn ht hP 1 0)
      (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  unfold vWeight
  ring

theorem Info.lower_mask (h : Info n q C) (ht : 2*|τ| ≤ B₁ n)
    (hP : IntervalOn P) (z b : ℕ) :
    ‖lowMean n z q τ (mask n b P)‖ ≤ lowerCost n q C * (4/(1+|τ|)) := by
  have hp := divCount_pos h.hq
  rw [lower_eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun v _ => h.lower_term ht hP z v b).trans ?_)
  rw [←sum_mul,←mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (gcd_mang h.hq n)
    (by positivity)) (by positivity)

end B22Once
end
end UnitOnceLower

/- Source unit OnceAllow.lean -/
section UnitOnceAllow
/- The signed primitive is essential at the first logarithmic power.
   At larger powers the elementary absolute estimate already suffices.
   The high-layer proof uses only the common data field. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual B22V2

structure Envelope (n q : ℕ) (C B : ℝ) : Prop extends Data 1 n q C where
  lower_mask : ∀ {τ : ℝ}, 2*|τ| ≤ B₁ n → ∀ {P : ℕ → Prop}, IntervalOn P → ∀ z b : ℕ,
    ‖lowMean n z q τ (mask n b P)‖ ≤ B * (4/(1+|τ|))

variable {n q : ℕ} {C B : ℝ}

lemma Info.envelope (h : Info n q C) : Envelope n q C (lowerCost n q C) :=
  ⟨h.toData,fun {_} he {_} hP z b => h.lower_mask he hP z b⟩

lemma crude_envelope (h : Data 1 n q C) : Envelope n q C (lowBase 1 n q C) :=
  ⟨h,fun {_} he {_} hP z b => h.small (by positivity) (fun _ => dom_mask h.hn he hP _ b) z⟩

end B22Once
end
end UnitOnceAllow

/- Source unit OnceAbel.lean -/
section UnitOnceAbel
/- Abel summation on an interval entirely above the lower cutoff.
   Multiplication by j removes the harmonic weight inside the test. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mob B22Dual
open B22V2 hiding band
open scoped Classical

variable {l r n d H q : ℕ} {C B D τ : ℝ}

lemma interval_abel {f g : ℕ → ℂ} (hl : l < r) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ i, i ≤ r → ‖f i‖ ≤ r)
    (hd : ∀ i, i < r → ‖f (i+1)-f i‖ ≤ D)
    (hg : ∀ i, l ≤ i → i ≤ r → ‖∑ j ∈ range (i+1), g j‖ ≤ B) :
    ‖∑ i ∈ Ioc l r, f i*g i‖ ≤ r*(2+D)*B := by
  simp_rw [← smul_eq_mul,sum_Ioc_by_parts f g hl,smul_eq_mul]
  have he (i j : ℕ) (hi : i ≤ r) (hl : l ≤ j) (hj : j ≤ r) :
      ‖f i * (∑ i ∈ range (j+1), g i)‖ ≤ r*B := by
    rw [norm_mul]
    exact mul_le_mul (hf _ hi) (hg _ hl hj) (norm_nonneg _) (Nat.cast_nonneg _)
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add (he r r le_rfl hl.le le_rfl) (he (l+1) l hl le_rfl hl.le))) (norm_sum_le _ _)).trans ?_)
  have hc : (↑(Ioc l (r-1)).card : ℝ) ≤ r := by
    rw [Nat.card_Ioc]
    exact_mod_cast (by omega : r-1-l ≤ r)
  apply le_trans (add_le_add le_rfl (sum_le_card_nsmul _ _ (D*B) ?_))
  · rw [nsmul_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hD hB)]
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    rw [norm_mul]
    exact mul_le_mul (hd i (by omega)) (hg i ha.le (by omega)) (norm_nonneg _) hD

def ruler (n H : ℕ) (τ : ℝ) (j : ℕ) : ℂ :=
  (j:ℂ) * E ((H:ℝ)*τ/n)^j

lemma ruler_norm (n H : ℕ) (τ : ℝ) (j : ℕ) : ‖ruler n H τ j‖ = j := by
  simp [ruler,norm_pow,E_norm]

lemma ruler_step (hn : 1 ≤ n) (hr : H*r ≤ n) (τ : ℝ) {i : ℕ} (hi : i < r) :
    ‖ruler n H τ (i+1) - ruler n H τ i‖ ≤ 1+4*Real.pi*|τ| := by
  let v := E ((H:ℝ)*τ/n)
  have hv : ‖v‖ = 1 := E_norm _
  have he : ruler n H τ (i+1) - ruler n H τ i = v^(i+1) + (i:ℂ)*v^i*(v-1) := by
    simp only [ruler,v,Nat.cast_add,Nat.cast_one,pow_succ]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_pow,norm_pow,hv,one_pow,one_pow,mul_one,Complex.norm_natCast]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (E_small _) (Nat.cast_nonneg i)).trans ?_)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (H:ℝ)*i ≤ n := by exact_mod_cast (Nat.mul_le_mul_left H hi.le).trans hr
  rw [abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (Nat.cast_nonneg _)]
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (by positivity : 0 ≤ 4*Real.pi*|τ|) ((div_le_one hp).mpr hh))
  ring

def harmTerm (d j : ℕ) : ℂ := ((if d ∣ j then mu j/j else 0:ℝ):ℂ)

lemma prefix_harmTerm (d i : ℕ) :
    ∑ j ∈ range (i+1), harmTerm d j = (restricted i d:ℂ) := by
  have hs : range (i+1) = insert 0 (Icc 1 i) := by ext x; simp; omega
  simp only [hs,sum_insert (by simp : 0 ∉ Icc 1 i),harmTerm,Nat.cast_zero,
    div_zero,ite_self,Complex.ofReal_zero,zero_add,restricted,Complex.ofReal_sum]

end B22Once
end
end UnitOnceAbel

/- Source unit OnceTwist.lean -/
section UnitOnceTwist
/- Cancellation of the long Möbius index on each complete interval
   left by a fixed v, t and a. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band
open scoped Classical

variable {l r n q H d : ℕ} {C B : ℝ} {s : Finset ℕ}

def twisted (n H : ℕ) (τ : ℝ) (j : ℕ) := (mu j:ℂ)*E ((H:ℝ)*j*τ/n)
def block (n H d : ℕ) (τ : ℝ) (s : Finset ℕ) :=
  ∑ j ∈ s, if d ∣ j then twisted n H τ j else 0

lemma Envelope.block_bound (h : Envelope n q C B) (hd : d ∣ q) (hH : 1 ≤ H)
    (hl : U n ≤ l) (hu : l < r) (hr : H*r ≤ n) (τ : ℝ) :
    ‖block n H d τ (Ioc l r)‖ ≤
      (n:ℝ)/H * (3+4*Real.pi*|τ|) * (amp 1 n q C / d) := by
  have hp := h.positive
  have he (i : ℕ) (hi : l ≤ i) (hj : i ≤ r) :
      ‖∑ j ∈ range (i+1), harmTerm d j‖ ≤ amp 1 n q C / d := by
    rw [prefix_harmTerm,Complex.norm_real,Real.norm_eq_abs]
    exact h.hm i d (hl.trans hi) (hj.trans ((Nat.le_mul_of_pos_left _ hH).trans hr)) hd
  have hh := interval_abel (f := ruler n H τ) hu (by positivity)
    (by positivity : 0 ≤ 1+4*Real.pi*|τ|)
    (fun i hi => (ruler_norm _ _ _ _).trans_le (Nat.cast_le.mpr hi))
    (fun i hi => ruler_step h.hn hr τ hi) he
  have hx : (r:ℝ) ≤ (n:ℝ)/H := by
    rw [le_div_iff₀' (by exact_mod_cast hH : (0:ℝ) < H)]
    exact_mod_cast hr
  refine (le_of_eq (congrArg norm ?_)).trans (hh.trans ?_)
  · refine sum_congr rfl fun j hj => ?_
    have hj' : (j:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt
      ((Nat.zero_le _).trans_lt (mem_Ioc.mp hj).1))
    simp only [harmTerm,ruler,E_pow,twisted]
    by_cases hg : d ∣ j
    · rw [ite_eq_left hg,ite_eq_left hg,Complex.ofReal_div,Complex.ofReal_natCast,
        show (j:ℝ)*(H*τ/n) = H*j*τ/n by ring]
      field_simp
    · simp [hg]
  · rw [show (2:ℝ)+(1+4*Real.pi*|τ|) = 3+4*Real.pi*|τ| by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx
      (by positivity)) (by positivity)

theorem Envelope.interval (h : Envelope n q C B) (hd : d ∣ q) (hH : 1 ≤ H)
    (hc : IntervalOn (· ∈ s)) (hs : ∀ j ∈ s, U n < j ∧ H*j ≤ n) (τ : ℝ) :
    ‖block n H d τ s‖ ≤
      (n:ℝ)/H * (3+4*Real.pi*|τ|) * (amp 1 n q C / d) := by
  by_cases hp : s.Nonempty
  · have hl := (hs _ (s.min'_mem hp)).1
    have hr := (hs _ (s.max'_mem hp)).2
    have hu := s.min'_le _ (s.max'_mem hp)
    have he := interval_eq hp (fun j hj => (Nat.zero_le _).trans_lt (hs j hj).1) hc
    rw [he]
    exact h.block_bound hd hH (by omega) (by omega) hr τ
  · rw [not_nonempty_iff_eq_empty.mp hp,block,sum_empty,norm_zero]
    have := h.positive
    positivity

end B22Once
end
end UnitOnceTwist

/- Source unit OnceLayer.lean -/
section UnitOnceLayer
/- The reduced divisor of q controls the twist of the long
   Möbius interval. The bound keeps both harmonic savings. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band
open scoped Classical

variable {n q H w d : ℕ} {C B : ℝ} {s : Finset ℕ}

def weighted (n q H w : ℕ) (τ : ℝ) (s : Finset ℕ) :=
  ∑ j ∈ s, (B22Fifth.average n q (w*j):ℂ)*twisted n H τ j

lemma weighted_eq (hq : 1 ≤ q) (n H w : ℕ) (τ : ℝ) (s : Finset ℕ) :
    weighted n q H w τ s = ∑ d ∈ q.divisors,
      (coef n q d:ℂ) * block n H (d/d.gcd w) τ s := by
  simp only [weighted,block,expand n hq,Complex.ofReal_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => sum_congr rfl fun j _ => ?_
  simp only [reduced_dvd (Nat.pos_of_mem_divisors hd)]
  split <;> simp

lemma Envelope.layer_bound (h : Envelope n q C B) (hd : d ∣ q) (w : ℕ) :
    |coef n q d| * (amp 1 n q C / (↑(d/d.gcd w:ℕ):ℝ)) ≤
      divCount q * amp 1 n q C^2 * (q.gcd w:ℝ) / q := by
  have hp := h.positive
  have hv := divCount_pos h.hq
  have ht := Nat.pos_of_dvd_of_pos hd h.hq
  have hg := Nat.gcd_dvd_left d w
  have hr : (0:ℝ) < (↑(d/d.gcd w:ℕ):ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd ht hg) (Nat.gcd_pos_of_pos_left w ht)
  have he : (↑(d/d.gcd w:ℕ):ℝ)*d.gcd w=d := by exact_mod_cast Nat.div_mul_cancel hg
  have hx := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left w h.hq)
    (Nat.dvd_gcd (hg.trans hd) (Nat.gcd_dvd_right d w))
  refine (mul_le_mul_of_nonneg_right (h.coef_bound hd) (by positivity :
    0 ≤ amp 1 n q C/(↑(d/d.gcd w:ℕ):ℝ))).trans ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity)) (Nat.cast_nonneg _))
  rw [←he]
  field_simp

theorem Envelope.weighted_bound (h : Envelope n q C B) (hH : 1 ≤ H) (hc : IntervalOn (· ∈ s))
    (hs : ∀ j ∈ s, U n < j ∧ H*j ≤ n) (w : ℕ) (τ : ℝ) :
    ‖weighted n q H w τ s‖ ≤ (n:ℝ)/H * (3+4*Real.pi*|τ|) *
      (divCount q^2 * amp 1 n q C^2 * (q.gcd w:ℝ) / q) := by
  have hp := h.positive
  have hv := divCount_pos h.hq
  rw [weighted_eq h.hq]
  let T := (n:ℝ)/H * (3+4*Real.pi*|τ|)
  let M := divCount q * amp 1 n q C^2 * (q.gcd w:ℝ) / q
  have hT : 0 ≤ T := by unfold T; positivity
  have hM : 0 ≤ M := by unfold M; positivity
  refine (norm_sum_le _ _).trans
    ((count_sum (dvd_refl _) h.hq (mul_nonneg hT hM) ?_).trans (le_of_eq ?_))
  · intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have hh := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d w)).trans hd'
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h.interval hh hH hc hs τ) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.layer_bound hd' w) hT
  · unfold T M
    ring

end B22Once
end
end UnitOnceLayer

/- Source unit OnceNarrow.lean -/
section UnitOnceNarrow
/- The high side has two useful multiplicative windows. For
   cancellation in j the a-window, rather than the j-window,
   limits the remaining harmonic sum to 2 log(e z). -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band active
open scoped Classical

variable {n z a b v j t q : ℕ} {C τ : ℝ} {P : ℕ → Prop}

def narrow (n z v : ℕ) :=
  (band n).filter fun a => cap n*a*v^2 ≤ n^2 ∧ ¬low n z a v

lemma narrow_window (n z v : ℕ) : ShortWindow (narrow n z v) z := by
  refine ⟨fun i hi => (band_mem (mem_filter.mp hi).1).1,?_⟩
  intro i hi j hj
  have he := (mem_filter.mp hi).2.1.trans_lt (not_le.mp (mem_filter.mp hj).2.2)
  refine le_of_lt (lt_of_mul_lt_mul_left (a := cap n*v^2) ?_ (Nat.zero_le _))
  calc
    _ = cap n*i*v^2 := by ring
    _ < cap n*j*(z*v)^2 := he
    _ = _ := by ring

lemma live_narrow (h : live n z v j t a) (ht : 1 ≤ t) : a ∈ narrow n z v := by
  obtain ⟨ha,_,hd,hx,hl⟩ := h
  have hc : cap n < a*j^2 := by
    have he := (B22Finite.varying_truncation (C := cap n) (b := j) (d := j)
      (band_mem ha).1).mp ⟨hd,hd⟩
    simpa only [min_self] using he
  have he : a*j*v ≤ n :=
    (Nat.le_mul_of_pos_right _ ht).trans ((le_of_eq (by ring :
      a*j*v*t = a*(v*(j*t)))).trans hx)
  refine mem_filter.mpr ⟨ha,?_,hl⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc.le)).trans
    ((le_of_eq (by ring : a*j^2*a*v^2 = (a*j*v)^2)).trans (Nat.pow_le_pow_left he _))

def upperMode (n z q b v t a : ℕ) (τ : ℝ) (P : ℕ → Prop) :=
  (mangoldt v:ℂ) * weighted n q (a*v*t) (v*t) τ (active n z b a v t P)

lemma upper_empty (hv : v ∈ Icc 1 n) (ht : t ∈ Icc 1 n)
    (he : ¬(a ∈ narrow n z v ∧ t ≤ z)) :
    upperMode n z q b v t a τ P = 0 := by
  have hh : active n z b a v t P = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro j hj
    obtain ⟨hj,hl,_⟩ := mem_filter.mp hj
    exact he ⟨live_narrow hl (mem_Icc.mp ht).1,(hl.support hv hj ht).2⟩
  simp [upperMode,weighted,hh]

theorem upper_eq (n z q b : ℕ) (τ : ℝ) (P : ℕ → Prop) :
    highPart n z q τ (mask n b P) =
      ∑ v ∈ Icc 1 n, ∑ t ∈ Icc 1 n, ∑ a ∈ band n, upperMode n z q b v t a τ P := by
  unfold highPart
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [upperTerm,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [upperMode,weighted,active,sum_filter,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : live n z v j t a
  · simp only [h,ite_true,true_and,probe,mask,twisted,B22Fifth.leading]
    split
    · rw [show v*t*j = v*(j*t) by ring,
        show (↑(a*v*t:ℕ):ℝ)*j*τ/n = a*(↑(v*(j*t):ℕ):ℝ)*τ/n by push_cast; ring,
        Complex.ofReal_mul]
      ring
    · simp
  · simp [h]

end B22Once
end
end UnitOnceNarrow

/- Source unit OnceUpper.lean -/
section UnitOnceUpper
/- Take the j sum before taking absolute values. The unfrozen
   weights in a and t have short multiplicative support. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band active
open scoped Classical

variable {n z a b v j t q : ℕ} {C B τ : ℝ} {P : ℕ → Prop}

def topCoefficient (n q : ℕ) (C : ℝ) :=
  (n:ℝ)*divCount q^2 * amp 1 n q C^2/q
def upperCost (n z q : ℕ) (C : ℝ) :=
  topCoefficient n q C * (divCount q * ((logs q+2)*logs n)) * (divCount q*logs z) * (2*logs z)

lemma top_nonneg (n q : ℕ) (C : ℝ) : 0 ≤ topCoefficient n q C := by
  unfold topCoefficient
  positivity

lemma Envelope.top_bound (h : Envelope n q C B) (ha : a ∈ band n)
    (hv : 1 ≤ v) (ht : 1 ≤ t) (hP : IntervalOn P) (z b : ℕ) (τ : ℝ) :
    ‖upperMode n z q b v t a τ P‖ ≤
      topCoefficient n q C * (3+4*Real.pi*|τ|) * vWeight q v * jWeight q t * (1/a) := by
  have hu (j : ℕ) (hj : j ∈ active n z b a v t P) :
      U n < j ∧ a*v*t*j ≤ n := by
    obtain ⟨_,⟨_,_,hd,he,_⟩,_⟩ := mem_filter.mp hj
    exact ⟨(D_range h.hn ha).1.trans_lt hd,(le_of_eq (by ring)).trans he⟩
  have hh := h.weighted_bound (Nat.mul_pos (Nat.mul_pos (band_mem ha).1 hv) ht)
    (active_interval hP _ _ _ _ _ _) hu (v*t) τ
  have he := gcd_factor q v t h.hq
  rw [upperMode,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mang_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hh (mang_nonneg v)).trans ?_
  have hg := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ divCount q^2 * amp 1 n q C^2)) (Nat.cast_nonneg (α := ℝ) q)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (by positivity :
    0 ≤ (n:ℝ)/(a*v*t:ℕ)*(3+4*Real.pi*|τ|))) (mang_nonneg v)).trans (le_of_eq ?_)
  simp only [topCoefficient,vWeight,jWeight,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

lemma Envelope.top_t (h : Envelope n q C B) (hv : v ∈ Icc 1 n) (ht : t ∈ Icc 1 n)
    (hz : 1 ≤ z) (hP : IntervalOn P) (b : ℕ) (τ : ℝ) :
    ‖∑ a ∈ band n, upperMode n z q b v t a τ P‖ ≤
      topCoefficient n q C * (3+4*Real.pi*|τ|) * vWeight q v * jWeight q t * (2*logs z) := by
  have hp := top_nonneg n q C
  have hm := vWeight_nn q v
  have hh := jWeight_nn q t
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    ((narrow_window n z v).amount hz) (by positivity)))
  rw [mul_sum]
  refine shrink (fun _ => by positivity)
    (fun a ha => h.top_bound ha (mem_Icc.mp hv).1 (mem_Icc.mp ht).1 hP z b τ) ?_
  intro a _ ha
  rw [upper_empty hv ht (fun hh => ha hh.1),norm_zero]

lemma Envelope.top_v (h : Envelope n q C B) (hv : v ∈ Icc 1 n)
    (hz : 1 ≤ z) (hP : IntervalOn P) (b : ℕ) (τ : ℝ) :
    ‖∑ t ∈ Icc 1 n, ∑ a ∈ band n, upperMode n z q b v t a τ P‖ ≤
      topCoefficient n q C * (3+4*Real.pi*|τ|) * vWeight q v * (divCount q*logs z) * (2*logs z) := by
  have hp := top_nonneg n q C
  have hm := vWeight_nn q v
  have hl := logs_pos z
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gcd_harm h.hq z) (by positivity)) (by positivity)))
  rw [mul_sum,sum_mul]
  refine shrink (fun _ => by positivity) (fun t ht => h.top_t hv ht hz hP b τ) ?_
  intro t ht ht'
  have hh : ¬t ≤ z := fun he => ht' (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,he⟩)
  rw [sum_eq_zero fun a _ => upper_empty hv ht (fun hx => hh hx.2),norm_zero]

theorem Envelope.upper_mask (h : Envelope n q C B) (hz : 1 ≤ z)
    (hP : IntervalOn P) (b : ℕ) (τ : ℝ) :
    ‖highPart n z q τ (mask n b P)‖ ≤ upperCost n z q C * (3+4*Real.pi*|τ|) := by
  have hp := top_nonneg n q C
  have hm := divCount_pos h.hq
  have hl := logs_pos z
  rw [upper_eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun v hv => h.top_v hv hz hP b τ).trans ?_)
  rw [←sum_mul,←sum_mul,←mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gcd_mang h.hq n) (by positivity))
    (by positivity)) (by positivity)).trans (le_of_eq ?_)
  unfold upperCost
  ring

end B22Once
end
end UnitOnceUpper

/- Source unit KernelTail.lean -/
section UnitKernelTail
/- A uniform bound for the oscillating reciprocal sum away from
   the origin. Multiplying by E(x)-1 exposes one positive, exactly
   telescoping variation. -/
noncomputable section
namespace B22KOne
open Finset B22V2
open scoped Classical

variable {l r : ℕ} {x w : ℝ}

def term (z : ℂ) (j : ℕ) := z^j / j
def diff (j : ℕ) : ℝ := 1/(j:ℝ)-1/(↑(j+1:ℕ):ℝ)

lemma term_step (z : ℂ) (j : ℕ) :
    (z-1)*term z j = (term z (j+1)-term z j) + z^(j+1)*(diff j:ℂ) := by
  simp only [term,diff,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast,pow_succ]
  ring

lemma diff_pos (j : ℕ) (hj : 1 ≤ j) : 0 ≤ diff j := by
  have hp : (0:ℝ) < j := by exact_mod_cast hj
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hp (by push_cast; linarith))

lemma diff_sum (h : l ≤ r) : ∑ j ∈ Ico l r, diff j = 1/(l:ℝ)-1/(r:ℝ) := by
  have he := sum_Ico_sub (fun j : ℕ => -(1/(j:ℝ))) h
  simp only [neg_sub_neg] at he
  exact he

lemma term_norm {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ) : ‖term z j‖ = 1/(j:ℝ) := by
  simp [term,norm_pow,hz]

lemma reciprocal (hl : 1 ≤ l) (hr : l ≤ r) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z-1‖ * ‖∑ j ∈ Ico l r, term z j‖ ≤ 2/l := by
  rw [←norm_mul,mul_sum]
  simp only [term_step,sum_add_distrib,sum_Ico_sub _ hr]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sum_le _ _)).trans ?_)
  have he (j : ℕ) (hj : j ∈ Ico l r) : ‖z^(j+1)*(diff j:ℂ)‖ = diff j := by
    rw [norm_mul,norm_pow,hz,one_pow,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (diff_pos _ (hl.trans (mem_Ico.mp hj).1))]
  rw [term_norm hz,term_norm hz,sum_congr rfl he,diff_sum hr]
  exact le_of_eq (by ring)

lemma tail (hl : 1 ≤ l) (hr : l ≤ r) (hw : 0 < w) (hw' : w ≤ 1/2)
    (hx : |x| = w) (ht : 1 ≤ (l:ℝ)*w) :
    ‖∑ j ∈ Ico l r, term (E x) j‖ ≤ 1 := by
  have hp : (0:ℝ) < l := by exact_mod_cast hl
  have hc := B22Fifth.chord_abs (hx.trans_le hw')
  rw [hx] at hc
  have hh := (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
    (reciprocal hl hr (E_norm x))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*w)
  rw [mul_one]
  exact hh.trans ((div_le_iff₀ hp).mpr (by nlinarith))

end B22KOne
end
end UnitKernelTail

/- Source unit KernelWave.lean -/
section UnitKernelWave
/- Use the symmetry of the joined q=1 arc before taking norms. -/
noncomputable section
namespace B22KOne
open Finset B22V2
open scoped Classical

def unitC : ℂ := ((2*Real.pi:ℝ):ℂ)*Complex.I

lemma unitC_norm : 1 ≤ ‖unitC‖ := by
  rw [unitC,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith [Real.two_le_pi]

lemma wave_neg (w : ℝ) (h : ℤ) : arcWave w (-h) = arcWave w h := by
  simp only [arcWave,Int.cast_neg,neg_mul,←mul_neg]
  simpa only [neg_neg] using
    (intervalIntegral.integral_comp_neg (fun x : ℝ => E ((h:ℝ)*x)) (a := -w) (b := w))

lemma wave_formula (w : ℝ) {j : ℕ} (hj : 0 < j) :
    unitC * arcWave w j = term (E w) j - term (E (-w)) j := by
  have h0 : unitC ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one unitC_norm)
  have hc : unitC*(j:ℂ) ≠ 0 := mul_ne_zero h0 (Nat.cast_ne_zero.mpr hj.ne')
  have he (x : ℝ) : E ((j:ℝ)*x) = Complex.exp ((unitC*j)*x) := by
    unfold E unitC
    push_cast
    ring_nf
  rw [arcWave,Int.cast_natCast,funext he,integral_exp_mul_complex hc,←he,←he,
    term,term,E_pow,E_pow,←sub_div]
  field_simp

variable {s : Finset ℕ} {w : ℝ}

lemma wave_far (hw : 0 < w) (hw' : w ≤ 1/2)
    (hp : ∀ j ∈ s, 0 < j) (hs : IntervalOn (· ∈ s))
    (hb : ∀ j ∈ s, 1 ≤ (j:ℝ)*w) :
    ‖∑ j ∈ s, arcWave w j‖ ≤ 2 := by
  by_cases h : s.Nonempty
  · have hl := s.min'_mem h
    have hr := s.min'_le _ (s.max'_mem h)
    have ht (x : ℝ) (hx : |x| = w) : ‖∑ j ∈ s, term (E x) j‖ ≤ 1 := by
      rw [positive_interval h hp hs]
      exact tail (hp _ hl) (hr.trans (Nat.le_succ _)) hw hw' hx (hb _ hl)
    apply (le_mul_of_one_le_left (norm_nonneg _) unitC_norm).trans
    rw [←norm_mul,mul_sum,sum_congr rfl (fun j hj => wave_formula w (hp j hj)),sum_sub_distrib]
    apply (norm_sub_le _ _).trans
    linarith [ht w (abs_of_pos hw),ht (-w) (by rw [abs_neg,abs_of_pos hw])]
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma wave_near (hw : 0 < w) (hp : ∀ j ∈ s, 0 < j)
    (hb : ∀ j ∈ s, (j:ℝ)*w < 1) :
    ‖∑ j ∈ s, arcWave w j‖ ≤ 2 := by
  have he : s ⊆ Icc 1 ⌊1/w⌋₊ := by
    intro j hj
    exact mem_Icc.mpr ⟨hp j hj,Nat.le_floor ((le_div_iff₀ hw).mpr (hb j hj).le)⟩
  have hc : (s.card:ℝ) ≤ 1/w := by
    have ht := card_le_card he
    rw [Nat.card_Icc,Nat.add_sub_cancel] at ht
    exact (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ : ℕ => 2*w) fun j _ => arcWave_short hw.le j).trans
  rw [sum_const,nsmul_eq_mul]
  linarith [(le_div_iff₀ hw).mp hc]

theorem wave_sum (hw : 0 < w) (hw' : w ≤ 1/2)
    (hp : ∀ j ∈ s, 0 < j) (hs : IntervalOn (· ∈ s)) :
    ‖∑ j ∈ s, arcWave w j‖ ≤ 4 := by
  let P := fun j : ℕ => 1 ≤ (j:ℝ)*w
  have hn := wave_near (s := s.filter (fun j => ¬P j)) hw
    (fun j hj => hp _ (mem_filter.mp hj).1) (fun _ hj => lt_of_not_ge (mem_filter.mp hj).2)
  have hi : IntervalOn (· ∈ s.filter P) := by
    intro x y z h₁ h₂ hx hz
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs h₁ h₂ hx (mem_filter.mp hz).1,
      h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) hw.le)⟩
  have hf := wave_far (s := s.filter P) hw hw' (fun _ hj => hp _ (mem_filter.mp hj).1)
    hi (fun _ hj => (mem_filter.mp hj).2)
  rw [←sum_filter_add_sum_filter_not s P]
  exact (norm_add_le _ _).trans ((add_le_add hf hn).trans (by norm_num))

end B22KOne
end
end UnitKernelWave

/- Source unit KernelIndex.lean -/
section UnitKernelIndex
/- For a translate which never changes sign, |j+k| is an interval
   parameter, with its orientation reversed exactly when j+k < 0. -/
noncomputable section
namespace B22KOne
open Finset B22V2
open scoped Classical

variable {s : Finset ℕ} {k : ℤ} {w : ℝ}

def FixedSign (s : Finset ℕ) (k : ℤ) : Prop :=
  (∀ j ∈ s, 0 < (j:ℤ)+k) ∨ (∀ j ∈ s, (j:ℤ)+k < 0)

lemma FixedSign.ne (e : FixedSign s k) (j : ℕ) (hj : j ∈ s) : (j:ℤ)+k ≠ 0 := by
  rcases e with h|h
  · exact (h j hj).ne'
  · exact (h j hj).ne

def idx (k : ℤ) (j : ℕ) := ((j:ℤ)+k).natAbs

lemma FixedSign.inj (e : FixedSign s k) : Set.InjOn (idx k) s := by
  intro i hi j hj
  unfold idx
  rcases e with h|h <;> have := h _ hi <;> have := h _ hj <;> omega

lemma FixedSign.interval (e : FixedSign s k) (hs : IntervalOn (· ∈ s)) :
    IntervalOn (· ∈ s.image (idx k)) := by
  intro x y z h₁ h₂ hx hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  unfold idx at h₁ h₂
  apply mem_image.mpr
  rcases e with h|h
  · have ha' := h _ ha
    have hc' := h _ hc
    refine ⟨((y:ℤ)-k).toNat, hs ?_ ?_ ha hc, ?_⟩ <;> try unfold idx
    all_goals omega
  · have ha' := h _ ha
    have hc' := h _ hc
    refine ⟨(-(y:ℤ)-k).toNat, hs ?_ ?_ hc ha, ?_⟩ <;> try unfold idx
    all_goals omega

lemma wave_idx (w : ℝ) (j : ℕ) (k : ℤ) :
    arcWave w ((j:ℤ)+k) = arcWave w (idx k j) := by
  rcases le_total 0 ((j:ℤ)+k) with h|h
  · rw [idx,show (↑((j:ℤ)+k).natAbs:ℤ) = ↑j+k by omega]
  · rw [idx,show (↑((j:ℤ)+k).natAbs:ℤ) = -(↑j+k) by omega,wave_neg]

theorem translated (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hs : IntervalOn (· ∈ s)) (e : FixedSign s k) :
    ‖∑ j ∈ s, arcWave w ((j:ℤ)+k)‖ ≤ 4 := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [arcWave]
  have hp (j : ℕ) (hj : j ∈ s.image (idx k)) : 0 < j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact Int.natAbs_pos.mpr (e.ne _ ha)
  have h := wave_sum hw hw' hp (e.interval hs)
  rw [sum_image e.inj] at h
  simpa only [wave_idx] using h

lemma sign_sheet (p t : ℕ) (b : Bool) :
    FixedSign (sheetPiece p t b) (((t*p:ℕ):ℤ)-(target p:ℤ)) := by
  cases b
  · left
    intro j hj
    simp only [sheetPiece,mem_filter,Bool.false_eq_true,ite_false] at hj
    omega
  · right
    intro j hj
    simp only [sheetPiece,mem_filter,ite_true] at hj
    omega

end B22KOne
end
end UnitKernelIndex

/- Source unit KernelPoint.lean -/
section UnitKernelPoint
/- Away from the two representatives of the origin the unweighted
   geometric sum is bounded by the inverse distance to the nearest end. -/
noncomputable section
namespace B22KOne
open Finset B22V2 B22Finite
open scoped Classical

variable {s : Finset ℕ} {n a q : ℕ} {b : ℝ}

lemma half (hn : WideRegular n) (hq : q ∈ Icc 1 (B₂ n)) :
    width n q * q ≤ 1/2 := by
  have h := (hn.widths q hq).2
  have he : (1:ℝ) ≤ B₂ n := by exact_mod_cast (mem_Icc.mp hq).1.trans (mem_Icc.mp hq).2
  nlinarith [hn.sep,hn.nonneg]

lemma chord_center (hl : 1 ≤ a) (hu : a < q)
    (hb : |b| * q ≤ 1/2) :
    2*(↑(min a (q-a)):ℝ) ≤ ‖E (b+a/(q:ℝ))-1‖ * (q:ℝ) := by
  have hq : (0:ℝ)<q := by exact_mod_cast (show 0 < q by omega)
  have ha : (1:ℝ) ≤ a := by exact_mod_cast hl
  have hd : (1:ℝ) ≤ (q:ℝ)-a := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast hu
  have h₁ : (a:ℝ)/2 ≤ (b+a/(q:ℝ))*q := by
    rw [add_mul,div_mul_cancel₀ _ hq.ne']
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs b) hq.le]
  have h₂ : ((q:ℝ)-a)/2 ≤ (1-(b+a/(q:ℝ)))*q := by
    rw [sub_mul,add_mul,div_mul_cancel₀ _ hq.ne']
    linarith [mul_le_mul_of_nonneg_right (le_abs_self b) hq.le]
  have hx : 0 ≤ b+a/(q:ℝ) := nonneg_of_mul_nonneg_left (by linarith) hq
  have hy : b+a/(q:ℝ) ≤ 1 := sub_nonneg.mp (nonneg_of_mul_nonneg_left (by linarith) hq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (chord_real hx hy) hq.le)
  rw [mul_assoc,min_mul_of_nonneg _ _ hq.le,show 2*(↑(min a (q-a)):ℝ) =
    4*((↑(min a (q-a)):ℝ)/2) by ring]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Nat.cast_min,Nat.cast_sub hu.le]
  apply le_min
  · linarith [min_le_left (a:ℝ) ((q:ℝ)-a)]
  · linarith [min_le_right (a:ℝ) ((q:ℝ)-a)]

def charge (q a : ℕ) : ℝ := (a:ℝ)⁻¹ + (↑(q-a):ℝ)⁻¹

lemma charge_pos (q a : ℕ) : 0 ≤ charge q a := by unfold charge; positivity

lemma point (hp : ∀ j ∈ s, 0 < j) (hs : IntervalOn (· ∈ s)) (k : ℤ)
    (hl : 1 ≤ a) (hu : a < q) (hb : |b| * q ≤ 1/2) :
    ‖∑ j ∈ s, E (((((j:ℤ)+k:ℤ):ℝ))*(b+a/(q:ℝ)))‖ ≤ q * charge q a := by
  rw [geom_shift_norm]
  have he : 0 < (↑(min a (q-a)):ℝ) := by exact_mod_cast (show 0 < min a (q-a) by omega)
  have hm := min_inv a (q-a)
  have hh := mul_le_mul_of_nonneg_left (chord_center hl hu hb)
    (norm_nonneg (∑ j ∈ s, E (b+a/(q:ℝ)) ^ j))
  rw [←mul_assoc _ _ (q:ℝ)] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_right (geom_interval hp hs _) (Nat.cast_nonneg q))
  rw [show (q:ℝ)*charge q a = (2*q)*(charge q a/2) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact ht

end B22KOne
end
end UnitKernelPoint

/- Source unit KernelPiece.lean -/
section UnitKernelPiece
noncomputable section
namespace B22KOne
open Finset B22V2 B22Finite B22Mob MeasureTheory
open scoped Classical

variable {s : Finset ℕ} {n a q : ℕ}

lemma nonzero (hq : q ≠ 1) (ha : a ∈ reduced q) : a ∈ Ico 1 q := by
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  exact mem_Ico.mpr ⟨Nat.pos_of_ne_zero (by intro ho; simp [ho,hq] at hc),mem_range.mp ha⟩

lemma charge_sum (hq : q ≠ 1) : (∑ a ∈ reduced q, charge q a) ≤ 2*logs q := by
  have hs : reduced q ⊆ Ico 1 q := fun _ ha => nonzero hq ha
  have ht : (∑ a ∈ Ico 1 q, (a:ℝ)⁻¹) ≤ logs q := by
    refine (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self (fun _ _ _ => by positivity)).trans ?_
    simpa only [one_div,logs] using sum_one_div_le q
  apply (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => charge_pos _ _).trans
  simp only [charge,sum_add_distrib,sum_inv_rev]
  linarith

def piece (s : Finset ℕ) (k : ℤ) (n q a : ℕ) :=
  ∑ j ∈ s, ∫ b in -width n q..width n q, E ((((j:ℤ)+k:ℤ):ℝ)*(b+(a:ℝ)/q))

lemma piece_bound (hn : WideRegular n) (hq : q ∈ Icc 1 (B₂ n))
    (hp : ∀ j ∈ s, 0 < j) (hs : IntervalOn (· ∈ s)) (k : ℤ)
    (ha : a ∈ Ico 1 q) : ‖piece s k n q a‖ ≤ (2*(H n/n:ℝ))*charge q a := by
  have hw := (hn.widths q hq).1
  let f (j : ℕ) (b : ℝ) := E ((((j:ℤ)+k:ℤ):ℝ)*(b+(a:ℝ)/q))
  have hi (j : ℕ) (_ : j ∈ s) : IntervalIntegrable (f j) volume (-width n q) (width n q) :=
    (E_cont.comp (continuous_const.mul (continuous_id'.add continuous_const))).intervalIntegrable _ _
  change ‖∑ j ∈ s, ∫ b in -width n q..width n q, f j b‖ ≤ _
  rw [←intervalIntegral.integral_finsetSum hi]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := q * charge q a) ?_).trans
  · rw [sub_neg_eq_add,abs_of_nonneg (by positivity),
      show q*charge q a*(width n q+width n q) = (2*(width n q*q))*charge q a by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hn.widths q hq).2 (by norm_num)) (charge_pos _ _)
  · intro b hb
    have he := Set.uIoc_subset_uIcc hb
    rw [Set.uIcc_of_le (neg_le_self hw)] at he
    exact point hp hs k (mem_Ico.mp ha).1 (mem_Ico.mp ha).2
      ((mul_le_mul_of_nonneg_right (abs_le.mpr he) (Nat.cast_nonneg q)).trans (half hn hq))

theorem combine (hn : WideRegular n) (s : Finset ℕ) (k : ℤ) :
    ∑ j ∈ s, major n ((j:ℤ)+k) =
      ∑ q ∈ Icc 1 (B₂ n), ∑ a ∈ reduced q, piece s k n q a := by
  have he (h : ℤ) :
      major n h = ∑ q ∈ Icc 1 (B₂ n), ∑ a ∈ reduced q,
        ∫ b in -width n q..width n q, E ((h:ℝ)*(b+(a:ℝ)/q)) := by
    have hf : Continuous (fun θ => E ((h:ℝ)*θ)) := E_cont.comp (continuous_const.mul continuous_id')
    have hf' : Function.Periodic (fun θ => E ((h:ℝ)*θ)) 1 := by
      intro θ
      simp only [mul_add,mul_one,E_add,int_E]
    rw [major_set,unwrap_wide hn hf hf']
  simp only [he,piece]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end B22KOne
end
end UnitKernelPiece

/- Source unit KernelBudget.lean -/
section UnitKernelBudget
noncomputable section
namespace B22KOne
open Finset B22V2 Filter
open scoped Classical

variable {s : Finset ℕ} {n q : ℕ} {k : ℤ}

def cost (n : ℕ) : ℝ := 4*(H n/n:ℝ)*logs n
lemma cost_pos (n : ℕ) : 0 ≤ cost n := by
  have := logs_pos n
  unfold cost
  positivity

lemma by_denom (hn : WideRegular n) (hn' : 1 ≤ n) (hq : q ∈ Icc 1 (B₂ n))
    (hp : ∀ j ∈ s, 0 < j) (hs : IntervalOn (· ∈ s)) (hk : FixedSign s k) :
    ‖∑ a ∈ reduced q, piece s k n q a‖ ≤ (if q = 1 then 4 else 0) + cost n := by
  by_cases he : q = 1
  · subst q
    have hw := half hn hq
    rw [Nat.cast_one,mul_one] at hw
    simp only [↓reduceIte,show reduced 1 = {0} by decide,sum_singleton,
      piece,Nat.cast_zero,zero_div,add_zero]
    exact (translated (hn.widths 1 hq).1 hw hs hk).trans (le_add_of_nonneg_right (cost_pos _))
  · rw [ite_eq_right he,zero_add,cost]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun a ha => piece_bound hn hq hp hs k (nonzero he ha)).trans
    rw [←mul_sum]
    have hh := (charge_sum he).trans (mul_le_mul_of_nonneg_left
      (logs_mono ((mem_Icc.mp hq).2.trans (B₂_small hn'))) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)

theorem budget (hn : WideRegular n) (hn' : 1 ≤ n) (hp : ∀ j ∈ s, 0 < j)
    (hs : IntervalOn (· ∈ s)) (hk : FixedSign s k) :
    ‖∑ j ∈ s, I n ((j:ℤ)+k)‖ ≤ 4 + B₂ n * cost n := by
  have he (j : ℕ) (hj : j ∈ s) : I n ((j:ℤ)+k) = -major n ((j:ℤ)+k) := by
    rw [complement_formula,ite_eq_right (hk.ne _ hj),zero_sub]
  rw [sum_congr rfl he,sum_neg_distrib,norm_neg,combine hn]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun q hq => by_denom hn hn' hq hp hs hk).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,
    sum_ite_eq']
  split <;> linarith

lemma eventual_cost : ∀ᶠ n : ℕ in atTop, (B₂ n:ℝ) * cost n ≤ 1 := by
  have ht := (powError_limit 3 (by norm_num : (0:ℝ)<1/3)).const_mul widthConst
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_ge_atTop 1]
    with n h hn
  change widthConst * powError 3 (1/3) n < 1 at h
  rw [cost,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right (width_bound hn) (logs_pos _).le).trans
    (le_trans (by unfold powError; ring_nf; exact le_rfl) h.le)

end B22KOne
end
end UnitKernelBudget

/- Source unit KernelUniform.lean -/
section UnitKernelUniform
/- Uniform in the sheet index, including empty sheets. -/
noncomputable section
namespace B22KOne
open Finset B22V2 B22Finite Filter
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

theorem kernel (hw : WideRegular (target p)) (hc : (B₂ (target p):ℝ)*cost (target p) ≤ 1)
    (t : ℕ) : ‖kernelCoeff p t 1‖ ≤ 10 := by
  have hh (b : Bool) :
      ‖∑ j ∈ sheetPiece p t b, I (target p) ((j:ℤ)+((t*p:ℕ):ℤ)-(target p:ℤ))‖ ≤ 5 := by
    simp only [add_sub_assoc]
    refine (budget hw (target_pos p) (fun _ h => (mem_filter.mp h).2.1)
      (sheet_interval p t b) (sign_sheet p t b)).trans ?_
    linarith
  rw [kernel_two]
  apply (norm_add_le _ _).trans
  linarith [hh true,hh false]

theorem principal (hw : WideRegular (target p)) (hc : (B₂ (target p):ℝ)*cost (target p) ≤ 1)
    (t : ℕ) : ‖principalK p t‖ ≤ 40 / (target p:ℝ) := by
  have hp2 := prime_ge_two p
  have hpos : 0 < (p:ℝ)-1 := by linarith
  have hpos' : 0 < (target p:ℝ) := by rw [target_real]; linarith
  have he : ‖(p:ℂ)-2‖ = (p:ℝ)-2 := by
    rw [show (p:ℂ)-2 = (((p:ℝ)-2:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  rw [principalK,norm_mul,norm_div,norm_pow,he,Complex.norm_natCast,denom_real]
  apply (mul_le_mul_of_nonneg_left (kernel hw hc t)
    (div_nonneg (by linarith) (sq_nonneg ((p:ℝ)-1)))).trans
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (sq_pos_of_pos hpos) hpos',target_real]
  nlinarith [sq_nonneg ((p:ℝ)-1)]

theorem uniform : ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
    ∀ t : ℕ, ‖kernelCoeff p t 1‖ ≤ 10 ∧ ‖principalK p t‖ ≤ 40/(target p:ℝ) := by
  filter_upwards [target_tendsto.eventually eventual_wide,
    target_tendsto.eventually eventual_cost] with p hw hc
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  exact fun t => ⟨kernel hw hc t,principal hw hc t⟩

end B22KOne
end
end UnitKernelUniform

/- Source unit SlopeBand.lean -/
section UnitSlopeBand
/- Same sign oscillation on a rectangle cut by a moving ratio gate.
   All interval and size hypotheses are local. -/
noncomputable section
namespace B22Slope
open Finset B22V2
open scoped Classical

def room (τ : ℝ) := 4*(1+|τ|)^2

lemma room_pos (τ : ℝ) : 0 < room τ := by unfold room; positivity
lemma room_large (τ : ℝ) : 4*|τ| ≤ room τ := by
  unfold room
  nlinarith [abs_nonneg τ,sq_nonneg |τ|]

structure Window (s : Finset ℕ) (X τ : ℝ) : Prop where
  pos : 0 < X
  lo : ∀ a ∈ s, room τ ≤ a
  hi : ∀ a ∈ s, (a:ℝ) ≤ X
  interval : IntervalOn (· ∈ s)

def wave (x : ℝ) (a : ℕ) := E ((a:ℝ)*x)
def packet (s : Finset ℕ) (x : ℝ) := ∑ a ∈ s, wave x a

variable {s u : Finset ℕ} {X τ x : ℝ}

lemma wave_unit (x : ℝ) (a : ℕ) : ‖wave x a‖ = 1 := E_norm _

namespace Window

lemma index (h : Window s X τ) (a : ℕ) (ha : a ∈ s) : 0 < a := by
  exact_mod_cast (room_pos τ).trans_le (h.lo a ha)

lemma card (h : Window s X τ) : (s.card:ℝ) ≤ X := by
  have he : s ⊆ Icc 1 ⌊X⌋₊ :=
    fun a ha => mem_Icc.mpr ⟨h.index _ ha,Nat.le_floor (h.hi _ ha)⟩
  have hh := card_le_card he
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact (Nat.cast_le.mpr hh).trans (Nat.floor_le h.pos.le)

lemma sub (h : Window s X τ) (hu : u ⊆ s) (hi : IntervalOn (· ∈ u)) : Window u X τ :=
  ⟨h.pos,fun a ha => h.lo a (hu ha),fun a ha => h.hi a (hu ha),hi⟩

lemma select (h : Window s X τ) (P : ℕ → Prop) [DecidablePred P]
    (hp : IntervalOn P) : Window (s.filter P) X τ := by
  apply h.sub (filter_subset _ _)
  intro a b c hab hbc ha hc
  rw [mem_filter] at ha hc ⊢
  exact ⟨h.interval hab hbc ha.1 hc.1,hp hab hbc ha.2 hc.2⟩

lemma lower (h : Window s X τ) (hs : s.Nonempty) : room τ ≤ X := by
  obtain ⟨a,ha⟩ := hs
  exact (h.lo a ha).trans (h.hi a ha)

lemma quarter (h : Window s X τ) (hs : s.Nonempty) : |τ/X| ≤ 1/4 := by
  rw [abs_div,abs_of_pos h.pos,div_le_div_iff₀ h.pos (by norm_num),one_mul,mul_comm]
  exact (room_large τ).trans (h.lower hs)

lemma decay (h : Window s X τ) (hx : |x| ≤ 1/2) (ht : |τ| ≤ |x| * X) :
    ‖packet s x‖ ≤ 2*X/(1+|τ|) := by
  have hu : ‖packet s x‖ ≤ X := by
    refine (norm_sum_le _ _).trans ?_
    simpa only [wave_unit,sum_const,nsmul_eq_mul,mul_one] using h.card
  have he : ‖packet s x‖ * (4*|x|) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left (B22Fifth.chord_abs hx) (norm_nonneg _)).trans
    simp only [packet,wave,←E_pow]
    exact geom_interval h.index h.interval _
  have hb := (mul_le_mul_of_nonneg_left ht (norm_nonneg (packet s x)))
  have hc := mul_le_mul_of_nonneg_right he h.pos.le
  rw [le_div_iff₀ (by positivity)]
  linarith [h.pos]

lemma ordinary (h : Window s X τ) : ‖packet s (τ/X)‖ ≤ 2*X/(1+|τ|) := by
  by_cases hs : s.Nonempty
  · exact h.decay ((h.quarter hs).trans (by norm_num))
      (by rw [abs_div,abs_of_pos h.pos,div_mul_cancel₀ _ h.pos.ne'])
  · rw [packet,not_nonempty_iff_eq_empty.mp hs,sum_empty,norm_zero]
    have := h.pos
    positivity

end Window
end B22Slope
end
end UnitSlopeBand

/- Source unit SlopeTilt.lean -/
section UnitSlopeTilt
/- On the slanted part, both contributions to the phase increment
   have the same sign. The size restriction R*a ≤ Y is local here. -/
noncomputable section
namespace B22Slope
open Finset B22V2
open scoped Classical

variable {s : Finset ℕ} {X Y τ R : ℝ}

lemma tilt_abs (hX : 0 < X) (hY : 0 < Y) (hR : 0 ≤ R) (τ : ℝ) :
    |τ/X + R*(τ/Y)| = |τ|/X + R*(|τ|/Y) := by
  rw [show τ/X + R*(τ/Y) = τ*(1/X + R*(1/Y)) by ring,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/X+R*(1/Y))]
  ring

lemma tilt (hs : Window s X τ) (hR : 0 ≤ R) (hY : 0 < Y)
    (h : ∀ a ∈ s, R*(a:ℝ) ≤ Y) :
    ‖packet s (τ/X + R*(τ/Y))‖ ≤ 2*X/(1+|τ|) := by
  have hX := hs.pos
  by_cases he : s.Nonempty
  · have hx := hs.quarter he
    rw [abs_div,abs_of_pos hX] at hx
    obtain ⟨a,ha⟩ := he
    have hy : R*(|τ|/Y) ≤ 1/4 := by
      rw [←mul_div_assoc,div_le_div_iff₀ hY (by norm_num),one_mul]
      exact (le_of_eq (by ring : R*|τ| * 4 = R*(4*|τ|))).trans
        ((mul_le_mul_of_nonneg_left ((room_large τ).trans (hs.lo _ ha)) hR).trans (h _ ha))
    apply hs.decay
    · rw [tilt_abs hX hY hR]
      linarith
    · rw [tilt_abs hX hY hR,add_mul,div_mul_cancel₀ _ hX.ne']
      exact le_add_of_nonneg_right (by positivity)
  · rw [packet,not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
    positivity

lemma near_phase (u v : ℝ) : ‖E u - E v‖ ≤ 4*Real.pi*|u-v| := by
  rw [←mul_one ‖E u-E v‖,←E_norm (-v),←norm_mul,sub_mul,←E_add,←E_add,add_neg_cancel,
    show E 0 = 1 by simp [E],←sub_eq_add_neg]
  exact E_small _

lemma round_step (x y : ℝ) (hR : 0 ≤ R) (a : ℕ) :
    ‖wave x a * wave y (⌊R*a⌋₊ + 1) - wave (x+R*y) a * E y‖ ≤ 4*Real.pi*|y| := by
  have hf : |(↑⌊R*a⌋₊:ℝ)-R*a| ≤ 1 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by positivity)))]
    linarith [Nat.lt_floor_add_one (R*(a:ℝ))]
  rw [wave,wave,wave,←E_add,←E_add]
  apply (near_phase _ _).trans
  push_cast
  rw [show (a:ℝ)*x+(↑⌊R*a⌋₊+1)*y-(a*(x+R*y)+y) = (↑⌊R*a⌋₊-R*a)*y by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg y) hf) (by positivity)

end B22Slope
end
end UnitSlopeTilt

/- Source unit SlopeRound.lean -/
section UnitSlopeRound
noncomputable section
namespace B22Slope
open Finset B22V2
open scoped Classical

variable {s : Finset ℕ} {X Y τ R : ℝ} {l u : ℕ}

lemma drift (hY : room τ ≤ Y) : |τ/Y| ≤ 1/(1+|τ|) := by
  have hp := (room_pos τ).trans_le hY
  rw [abs_div,abs_of_pos hp,div_le_div_iff₀ hp (by positivity),one_mul]
  apply le_trans _ hY
  unfold room
  nlinarith [abs_nonneg τ,sq_nonneg |τ|]

def ramp (s : Finset ℕ) (x y R : ℝ) :=
  ∑ a ∈ s, wave x a * wave y (⌊R*a⌋₊+1)

lemma ramp_bound (hs : Window s X τ) (hR : 0 ≤ R) (hY : room τ ≤ Y)
    (h : ∀ a ∈ s, R*(a:ℝ) ≤ Y) :
    ‖ramp s (τ/X) (τ/Y) R‖ ≤ (2+4*Real.pi)*X/(1+|τ|) := by
  let Z := packet s (τ/X + R*(τ/Y))*E (τ/Y)
  have hm : ‖Z‖ ≤ 2*X/(1+|τ|) := by
    unfold Z
    rw [norm_mul,E_norm,mul_one]
    exact tilt hs hR ((room_pos _).trans_le hY) h
  have he : ‖ramp s (τ/X) (τ/Y) R - Z‖ ≤ 4*Real.pi*X/(1+|τ|) := by
    dsimp only [ramp,Z,packet]
    rw [sum_mul,←sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun a _ => round_step (τ/X) (τ/Y) hR a).trans
    rw [sum_const,nsmul_eq_mul]
    have := hs.pos
    exact (mul_le_mul hs.card (mul_le_mul_of_nonneg_left (drift hY)
      (by positivity : 0 ≤ 4*Real.pi)) (by positivity) this.le).trans_eq (by ring)
  have ho := (norm_add_le _ _).trans (add_le_add he hm)
  rw [sub_add_cancel] at ho
  exact ho.trans_eq (by ring)

lemma packet_step (y : ℝ) (h : l ≤ u) :
    packet (Ico l u) y * (E y - 1) = wave y u - wave y l := by
  have he (b : ℕ) : wave y b * (E y-1) = wave y (b+1)-wave y b := by
    rw [mul_sub,mul_one,wave,wave,←E_add]
    push_cast
    ring_nf
  rw [packet,sum_mul,sum_congr rfl (fun b _ => he b),sum_Ico_sub _ h]

end B22Slope
end
end UnitSlopeRound

/- Source unit SlopePiece.lean -/
section UnitSlopePiece
/- Exact decomposition of a strict half-space on integer points. -/
noncomputable section
namespace B22Slope
open Finset B22V2
open scoped Classical

def column (t : Finset ℕ) (x y R : ℝ) (a : ℕ) :=
  ∑ b ∈ t, if R*(a:ℝ) < b then wave x a * wave y b else 0

def cut (s t : Finset ℕ) (x y R : ℝ) := ∑ a ∈ s, column t x y R a
def below (R : ℝ) (u a : ℕ) := R*(a:ℝ) < u
def middle (R : ℝ) (l u a : ℕ) := (l:ℝ) ≤ R*a ∧ R*(a:ℝ) < u

variable {l u : ℕ} {R : ℝ}

lemma column_eq (t : Finset ℕ) (x y R : ℝ) (a : ℕ) :
    column t x y R a = wave x a * packet (t.filter (fun b : ℕ => R*(a:ℝ) < b)) y := by
  rw [column,packet,mul_sum,sum_filter]

lemma column_step (h : l ≤ u) (hR : 0 ≤ R) (x y : ℝ) (a : ℕ) :
    column (Ico l (u+1)) x y R a * (E y - 1) =
      (if below R u a then wave x a * wave y (u+1) else 0) -
      (if below R l a then wave x a * wave y l else 0) -
      (if middle R l u a then wave x a * wave y (⌊R*a⌋₊+1) else 0) := by
  rw [column_eq,mul_assoc,below,below,middle]
  have h0 : 0 ≤ R*(a:ℝ) := by positivity
  by_cases he : R*(a:ℝ) < u
  · by_cases hf : R*(a:ℝ) < l
    · have hh : (Ico l (u+1)).filter (fun b : ℕ => R*(a:ℝ) < b) = Ico l (u+1) := by
        refine filter_true_of_mem fun b hb => hf.trans_le (Nat.cast_le.mpr (mem_Ico.mp hb).1)
      rw [hh,packet_step _ (by omega),ite_eq_left he,ite_eq_left hf,ite_eq_right
        (fun e => (not_lt.mpr e.1) hf)]
      ring
    · have hg := (Nat.floor_lt h0).mpr he
      have hk := Nat.le_floor (not_lt.mp hf)
      have hh : (Ico l (u+1)).filter (fun b : ℕ => R*(a:ℝ) < b) =
          Ico (⌊R*a⌋₊+1) (u+1) := by
        ext b
        simp only [mem_filter,mem_Ico,← Nat.floor_lt h0]
        omega
      rw [hh,packet_step _ (by omega),ite_eq_left he,ite_eq_right hf,ite_eq_left ⟨not_lt.mp hf,he⟩]
      ring
  · have hf : ¬ R*(a:ℝ) < l := fun e => he (e.trans_le (Nat.cast_le.mpr h))
    have hh : (Ico l (u+1)).filter (fun b : ℕ => R*(a:ℝ) < b) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro b hb h'
      exact he (h'.trans_le (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_Ico.mp hb).2)))
    simp [hh,packet,he,hf]

lemma cut_step (s : Finset ℕ) (h : l ≤ u) (hR : 0 ≤ R) (x y : ℝ) :
    cut s (Ico l (u+1)) x y R * (E y - 1) =
      packet (s.filter (below R u)) x * wave y (u+1) -
      packet (s.filter (below R l)) x * wave y l -
      ramp (s.filter (middle R l u)) x y R := by
  rw [cut,sum_mul,sum_congr rfl (fun a _ => column_step h hR x y a)]
  simp only [sum_sub_distrib,packet,ramp,sum_mul,sum_filter,ite_mul,zero_mul]

end B22Slope
end
end UnitSlopePiece

/- Source unit SlopePrice.lean -/
section UnitSlopePrice
noncomputable section
namespace B22Slope
open Finset B22V2
open scoped Classical

variable {s t : Finset ℕ} {X Y τ R : ℝ} {l u : ℕ}

lemma below_interval (hR : 0 ≤ R) (u : ℕ) : IntervalOn (below R u) := by
  intro a b c _ hbc _ hc
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbc) hR).trans_lt hc

lemma middle_interval (hR : 0 ≤ R) (l u : ℕ) : IntervalOn (middle R l u) := by
  intro a b c hab hbc ha hc
  exact ⟨ha.1.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hR),
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbc) hR).trans_lt hc.2⟩

lemma first_cut (hs : Window s X τ) (ht : Window t Y τ) (R : ℝ) :
    ‖cut s t (τ/X) (τ/Y) R‖ ≤ 2*X*Y/(1+|τ|) := by
  have he (a : ℕ) : ‖column t (τ/X) (τ/Y) R a‖ ≤ 2*Y/(1+|τ|) := by
    rw [column_eq,norm_mul,wave_unit,one_mul]
    apply (ht.select (fun b : ℕ => R*(a:ℝ) < b) _).ordinary
    intro i j k hij _ hi _
    exact hi.trans_le (Nat.cast_le.mpr hij)
  rw [cut]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun a _ => he a).trans
  rw [sum_const,nsmul_eq_mul]
  have := ht.pos
  exact (mul_le_mul_of_nonneg_right hs.card (by positivity)).trans_eq (by ring)

lemma second_cut (hs : Window s X τ) (hR : 0 ≤ R) (hy : room τ ≤ Y)
    (h : l ≤ u) (hu : (u:ℝ) ≤ Y) :
    ‖cut s (Ico l (u+1)) (τ/X) (τ/Y) R‖ * ‖E (τ/Y)-1‖ ≤ (6+4*Real.pi)*X/(1+|τ|) := by
  have ha (i j : ℕ) :
      ‖packet (s.filter (below R i)) (τ/X) * wave (τ/Y) j‖ ≤ 2*X/(1+|τ|) := by
    rw [norm_mul,wave_unit,mul_one]
    exact (hs.select _ (below_interval hR i)).ordinary
  have hb := ramp_bound (hs.select _ (middle_interval hR l u)) hR hy
    (fun a ha => (mem_filter.mp ha).2.2.le.trans hu)
  rw [←norm_mul,cut_step _ h hR]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (ha u (u+1)) (ha l l))) hb).trans_eq ?_)
  ring

end B22Slope
end
end UnitSlopePrice

/- Source unit SlopeBoth.lean -/
section UnitSlopeBoth
/- A factor (1+|τ|)⁻² survives the original two strict ratio tests. -/
noncomputable section
namespace B22Slope
open Finset B22V2
open scoped Classical

variable {s t : Finset ℕ} {X Y τ R : ℝ}

theorem cut_bound (hs : Window s X τ) (ht : Window t Y τ) (hR : 0 ≤ R) :
    ‖cut s t (τ/X) (τ/Y) R‖ ≤ (7/2+Real.pi)*X*Y/(1+|τ|)^2 := by
  have hx := hs.pos
  have hy := ht.pos
  by_cases he : t.Nonempty
  · have hu := ht.hi _ (t.max'_mem he)
    have hl := t.min'_le _ (t.max'_mem he)
    have hb := second_cut hs hR (ht.lower he) hl hu
    rw [←positive_interval he ht.index ht.interval] at hb
    have hch := B22Fifth.chord_abs ((ht.quarter he).trans (by norm_num))
    have h1 := first_cut hs ht R
    have h2 := (mul_le_mul_of_nonneg_left hch (norm_nonneg _)).trans hb
    rw [abs_div,abs_of_pos hy,←mul_div_assoc,←mul_div_assoc,div_le_iff₀ hy] at h2
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h2
    rw [le_div_iff₀ (by positivity)] at h1 ⊢
    linarith
  · rw [not_nonempty_iff_eq_empty.mp he,cut]
    simp only [column,sum_empty,sum_const_zero,norm_zero]
    positivity

def both (n : ℕ) (s t : Finset ℕ) (x y : ℝ) :=
  ∑ a ∈ s, ∑ b ∈ t, if apart n a b then wave x a * wave y b else 0

lemma split_both (n : ℕ) (s t : Finset ℕ) (x y : ℝ) :
    both n s t x y = cut s t x y (cutRatio n) + cut t s y x (cutRatio n) := by
  rw [both,cut,cut]
  unfold column
  conv_rhs => rhs; rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : cutRatio n * (a:ℝ) < b
  · simp [apart,h,apart_exclusive _ _ _ h]
  · simp [apart, h, mul_comm (wave y b) (wave x a)]

def factor (τ : ℝ) := (7+2*Real.pi)/(1+|τ|)^2
lemma factor_pos (τ : ℝ) : 0 < factor τ := by unfold factor; positivity

theorem both_bound (hs : Window s X τ) (ht : Window t Y τ) (n : ℕ) :
    ‖both n s t (τ/X) (τ/Y)‖ ≤ X*Y*factor τ := by
  have hR := zero_le_one.trans (cutRatio_ge n)
  rw [split_both]
  refine (norm_add_le _ _).trans ((add_le_add (cut_bound hs ht hR)
    (cut_bound ht hs hR)).trans_eq ?_)
  unfold factor
  ring

end B22Slope
end
end UnitSlopeBoth

/- Source unit OnceForm.lean -/
section UnitOnceForm
/- Test forms generated by evaluation, finite sums and multiplication
   by a scalar. This suffices for the two-sided exchange with no
   hypothesis about arbitrary new signs on the short factor. -/
noncomputable section
namespace B22Once
open Finset B22V2 B22Mob B22Dual
open scoped Classical

abbrev Functional := Test → ℂ

inductive FiniteForm : Functional → Prop where
  | atPoint (x a : ℕ) : FiniteForm (fun u => u x a)
  | scaleBy (c : ℂ) {F : Functional} (h : FiniteForm F) : FiniteForm (fun u => c * F u)
  | more {F G : Functional} (h : FiniteForm F) (g : FiniteForm G) :
      FiniteForm (fun u => F u + G u)
  | total (s : Finset ℕ) {A : ℕ → Functional} (h : ∀ i, FiniteForm (A i)) :
      FiniteForm (fun u => ∑ i ∈ s, A i u)

def gate (n : ℕ) (F : Functional) : Test :=
  fun _ b => F (mask n b (fun _ => True))

namespace FiniteForm

variable {F G : Functional}

lemma add (hf : FiniteForm F) (u v : Test) :
    F (fun x a => u x a + v x a) = F u + F v := by
  induction hf with
  | atPoint => rfl
  | scaleBy _ _ ih => dsimp only; rw [ih,mul_add]
  | more _ _ ih ij => dsimp only; rw [ih,ij]; ring
  | total _ _ ih => simp only [ih,sum_add_distrib]

lemma mul (hf : FiniteForm F) (c : ℂ) (v : Test) :
    F (fun x a => c * v x a) = c * F v := by
  induction hf with
  | atPoint => rfl
  | scaleBy _ _ ih => dsimp only; rw [ih,mul_left_comm]
  | more _ _ ih ij => dsimp only; rw [ih,ij,mul_add]
  | total _ _ ih => simp only [ih,mul_sum]

lemma sub (hf : FiniteForm F) (u v : Test) :
    F (fun x a => u x a - v x a) = F u - F v := by
  have h := hf.add u (fun x a => (-1:ℂ)*v x a)
  rw [hf.mul] at h
  simpa only [neg_one_mul,sub_eq_add_neg] using h

lemma sum (hf : FiniteForm F) (s : Finset ℕ) (A : ℕ → Test) :
    F (fun x a => ∑ i ∈ s, A i x a) = ∑ i ∈ s, F (A i) := by
  induction hf with
  | atPoint => rfl
  | scaleBy _ _ ih => dsimp only; rw [ih,mul_sum]
  | more _ _ ih ij => dsimp only; rw [ih,ij,sum_add_distrib]
  | total _ _ ih => simp only [ih]; rw [sum_comm]

lemma swap (hf : FiniteForm F) (hg : FiniteForm G) (n : ℕ) :
    F (gate n G) = G (gate n F) := by
  induction hf with
  | atPoint x a =>
    refine congrArg G ?_
    funext y b
    simp only [gate,mask,apart,true_and]
    exact if_congr or_comm rfl rfl
  | scaleBy c h ih =>
    dsimp only
    rw [ih]
    exact (hg.mul c _).symm
  | more h g ih ij =>
    dsimp only
    rw [ih,ij]
    exact (hg.add _ _).symm
  | @total s A h ih =>
    simp only [ih]
    exact (hg.sum s (fun i => gate n (A i))).symm

end FiniteForm
end B22Once
end
end UnitOnceForm

/- Source unit OnceRows.lean -/
section UnitOnceRows
/- Realise the high layer on its actual interval of a's. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual B22Slope
open B22V2 hiding band active
open scoped Classical

variable {n q z v j t : ℕ} {τ : ℝ}

def labels (n z v j t : ℕ) := (band n).filter (live n z v j t)

lemma labels_iff {a : ℕ} : a ∈ labels n z v j t ↔ live n z v j t a :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

lemma labels_interval (n z v j t : ℕ) : IntervalOn (· ∈ labels n z v j t) := by
  intro a b c h₁ h₂ ha hc
  exact labels_iff.mpr (live_interval n z v j t _ interval_all h₁ h₂
    ⟨labels_iff.mp ha,trivial⟩ ⟨labels_iff.mp hc,trivial⟩).1

lemma labels_window (hn : 1 ≤ n) (h : B22Slope.room τ ≤ B₁ n) (hm : 1 ≤ v*(j*t)) :
    B22Slope.Window (labels n z v j t) ((n:ℝ)/(v*(j*t):ℕ)) τ := by
  have hp : (0:ℝ) < ↑(v*(j*t)) := by exact_mod_cast hm
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨div_pos hx hp,fun a ha => h.trans (Nat.cast_le.mpr
    ((mem_Ioc.mp (labels_iff.mp ha).1).1.le)),?_,labels_interval _ _ _ _ _⟩
  intro a ha
  rw [le_div_iff₀ hp]
  exact_mod_cast (labels_iff.mp ha).2.2.2.1

def row (n z q : ℕ) (τ : ℝ) (v j t : ℕ) : Functional :=
  fun u => slice n z q τ u v j t

lemma row_val (n z q : ℕ) (τ : ℝ) (v j t : ℕ) (u : Test) :
    row n z q τ v j t u = ∑ a ∈ labels n z v j t,
      B22Fifth.leading n q τ (v*(j*t)) a * u (a*(v*(j*t))) a := by
  rw [row,B22Dual.slice,labels,sum_filter]
  rfl

lemma row_finite (n z q : ℕ) (τ : ℝ) (v j t : ℕ) : FiniteForm (row n z q τ v j t) := by
  rw [funext (row_val n z q τ v j t)]
  exact .total _ fun _ => .scaleBy _ (.atPoint _ _)

lemma high_finite (n z q : ℕ) (τ : ℝ) : FiniteForm (highPart n z q τ) := by
  exact .total _ fun v => .total _ fun j => .total _ fun t =>
    .scaleBy _ (row_finite n z q τ v j t)

lemma low_finite (n z q : ℕ) (τ : ℝ) : FiniteForm (lowMean n z q τ) := by
  unfold lowMean avgV dom pace
  exact .total _ fun _ => .total _ fun _ =>
    .scaleBy _ (.total _ fun _ => .scaleBy _ (.atPoint _ _))

lemma regular_finite (n z q : ℕ) (τ : ℝ) : FiniteForm (regular n z q τ) :=
  .more (high_finite _ _ _ _) (low_finite _ _ _ _)

end B22Once
end
end UnitOnceRows

/- Source unit OnceCouple.lean -/
section UnitOnceCouple
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual B22Fifth B22Slope
open B22V2 hiding band active
open scoped Classical

variable {n q z v j t v' j' t' : ℕ} {τ : ℝ}

lemma leading_wave (n q : ℕ) (τ : ℝ) (m a : ℕ) :
    leading n q τ m a = (average n q m:ℂ) * wave (τ/((n:ℝ)/m)) a := by
  unfold leading B22Slope.wave
  rw [div_div_eq_mul_div]
  ring_nf

lemma row_pair (n z q : ℕ) (τ : ℝ) (v j t v' j' t' : ℕ) :
    row n z q τ v j t (gate n (row n z q τ v' j' t')) =
      ((average n q (v*(j*t)):ℂ)*(average n q (v'*(j'*t')):ℂ)) *
      both n (labels n z v j t) (labels n z v' j' t')
        (τ/((n:ℝ)/(v*(j*t):ℕ))) (τ/((n:ℝ)/(v'*(j'*t'):ℕ))) := by
  rw [row_val,both,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [gate,row_val,mul_sum,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  have h : apart n b a ↔ apart n a b := or_comm
  simp only [mask,true_and,h,leading_wave]
  split <;> ring

lemma row_prod (hn : 1 ≤ n) (he : B22Slope.room τ ≤ B₁ n) (q z : ℕ)
    (hm : 1 ≤ v*(j*t)) (hm' : 1 ≤ v'*(j'*t')) :
    ‖row n z q τ v j t (gate n (row n z q τ v' j' t'))‖ ≤
      B22Fifth.amp n q (v*(j*t)) * (B22Fifth.amp n q (v'*(j'*t')) * factor τ) := by
  rw [row_pair,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left
    (both_bound (labels_window hn he hm) (labels_window hn he hm') n)
    (by positivity)).trans_eq
  unfold B22Fifth.amp
  ring

lemma triple {v j t : ℕ} (hv : v ∈ Icc 1 n) (hj : j ∈ Icc 1 n) (ht : t ∈ Icc 1 n) :
    1 ≤ v*(j*t) :=
  Nat.mul_pos (mem_Icc.mp hv).1 (Nat.mul_pos (mem_Icc.mp hj).1 (mem_Icc.mp ht).1)

theorem Envelope.high_high {C B : ℝ} (h : Envelope n q C B) (hz : 1 ≤ z)
    (he : B22Slope.room τ ≤ B₁ n) :
    ‖highPart n z q τ (gate n (highPart n z q τ))‖ ≤
      highBase 1 n q z C * (highBase 1 n q z C * factor τ) := by
  refine h.toData.large hz (mul_nonneg (h.toData.high_nn z) (B22Slope.factor_pos _).le)
    (fun v hv j hj t ht => ?_)
  change ‖row n z q τ v j t _‖ ≤ _
  rw [(row_finite _ _ _ _ _ _ _).swap (high_finite _ _ _ _) n,mul_left_comm]
  have ha : 0 ≤ B22Fifth.amp n q (v*(j*t)) := by unfold B22Fifth.amp; positivity
  exact h.toData.large hz (mul_nonneg ha (B22Slope.factor_pos _).le) fun _ hu _ hi _ hs =>
    row_prod h.hn he _ _ (triple hu hi hs) (triple hv hj ht)

end B22Once
end
end UnitOnceCouple

/- Source unit OnceLabel.lean -/
section UnitOnceLabel
/- A label multiplier may be carried through the INNER j summation
   on the already regularised high layer. This is used only after
   both short rational waves have been replaced. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band active
open scoped Classical

variable {n z q v t : ℕ} {C B τ : ℝ}

def chunk (n z q : ℕ) (τ : ℝ) (v t a : ℕ) :=
  upperMode n z q 0 v t a τ (fun _ => True)

lemma label_eq (n z q : ℕ) (τ : ℝ) (g : ℕ → ℂ) :
    highPart n z q τ (fun _ a => g a) =
      ∑ v ∈ Icc 1 n, ∑ t ∈ Icc 1 n, ∑ a ∈ band n, chunk n z q τ v t a * g a := by
  unfold highPart
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [upperTerm,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hh : apart n a 0 := Or.inr (by
    rw [Nat.cast_zero,mul_zero]
    exact_mod_cast (show 0 < a from (band_mem ha).1))
  rw [chunk,upperMode,weighted,active,sum_filter,mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : live n z v j t a
  · simp only [h,hh,and_self,ite_true,probe,twisted,B22Fifth.leading]
    rw [show v*t*j = v*(j*t) by ring,
      show (↑(a*v*t:ℕ):ℝ)*j*τ/n = a*(↑(v*(j*t):ℕ):ℝ)*τ/n by push_cast; ring,
      Complex.ofReal_mul]
    ring
  · simp [h]

lemma Envelope.chunk_t (h : Envelope n q C B) (hv : v ∈ Icc 1 n) (ht : t ∈ Icc 1 n)
    (hz : 1 ≤ z) (τ : ℝ) :
    (∑ a ∈ band n, ‖chunk n z q τ v t a‖) ≤
      topCoefficient n q C * (3+4*Real.pi*|τ|) * vWeight q v * jWeight q t * (2*logs z) := by
  have hp := top_nonneg n q C
  have hm := vWeight_nn q v
  have hh := jWeight_nn q t
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((narrow_window n z v).amount hz) (by positivity))
  rw [mul_sum]
  refine shrink (fun _ => by positivity)
    (fun a ha => h.top_bound ha (mem_Icc.mp hv).1 (mem_Icc.mp ht).1 interval_all z 0 τ) ?_
  intro a _ ha
  rw [chunk,upper_empty hv ht (fun hh => ha hh.1),norm_zero]

lemma Envelope.chunk_v (h : Envelope n q C B) (hv : v ∈ Icc 1 n)
    (hz : 1 ≤ z) (τ : ℝ) :
    (∑ t ∈ Icc 1 n, ∑ a ∈ band n, ‖chunk n z q τ v t a‖) ≤
      topCoefficient n q C * (3+4*Real.pi*|τ|) * vWeight q v * (divCount q*logs z) * (2*logs z) := by
  have hp := top_nonneg n q C
  have hm := vWeight_nn q v
  have hl := logs_pos z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gcd_harm h.hq z) (by positivity)) (by positivity))
  rw [mul_sum,sum_mul]
  refine shrink (fun _ => by positivity) (fun t ht => h.chunk_t hv ht hz τ) ?_
  intro t ht ht'
  have hh : ¬t ≤ z := fun he => ht' (mem_Icc.mpr ⟨(mem_Icc.mp ht).1,he⟩)
  exact sum_eq_zero fun a _ => by rw [chunk,upper_empty hv ht (fun hx => hh hx.2),norm_zero]

end B22Once
end
end UnitOnceLabel

/- Source unit OnceSquare.lean -/
section UnitOnceSquare
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual
open B22V2 hiding band active
open scoped Classical

variable {n q z : ℕ} {C B τ : ℝ}

def topCost (n z q : ℕ) (C τ : ℝ) := upperCost n z q C * (3+4*Real.pi*|τ|)

lemma Envelope.chunk_sum (h : Envelope n q C B) (hz : 1 ≤ z) (τ : ℝ) :
    (∑ v ∈ Icc 1 n, ∑ t ∈ Icc 1 n, ∑ a ∈ band n, ‖chunk n z q τ v t a‖) ≤
    topCost n z q C τ := by
  have hp := top_nonneg n q C
  have hm := divCount_pos h.hq
  have hl := logs_pos z
  apply (sum_le_sum fun v hv => h.chunk_v hv hz τ).trans
  rw [←sum_mul,←sum_mul,←mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (gcd_mang h.hq n) (by positivity))
    (by positivity)) (by positivity)).trans (le_of_eq ?_)
  unfold topCost upperCost
  ring

lemma Envelope.label_bound (h : Envelope n q C B) (hz : 1 ≤ z) {g : ℕ → ℂ} {D : ℝ}
    (hg : ∀ a, ‖g a‖ ≤ D) (τ : ℝ) :
    ‖highPart n z q τ (fun _ a => g a)‖ ≤ topCost n z q C τ * D := by
  rw [label_eq]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.chunk_sum hz τ) ((norm_nonneg _).trans (hg 1)))
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun v _ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
  rw [sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg a) (norm_nonneg _)

def bothPrice (n z q : ℕ) (C τ : ℝ) :=
  min (topCost n z q C τ ^ 2) (highBase 1 n q z C * (highBase 1 n q z C * B22Slope.factor τ))

theorem Envelope.joint (h : Envelope n q C B) (hz : 1 ≤ z) (he : B22Slope.room τ ≤ B₁ n) :
    ‖highPart n z q τ (gate n (highPart n z q τ))‖ ≤ bothPrice n z q C τ := by
  refine le_min ?_ (h.high_high hz he)
  rw [sq]
  exact h.label_bound hz (g := fun a => highPart n z q τ (mask n a (fun _ => True)))
    (fun a => h.upper_mask hz interval_all a τ) τ

end B22Once
end
end UnitOnceSquare

/- Source unit OnceBlend.lean -/
section UnitOnceBlend
/- Put every low layer in the inner slot first. Only the high/high
   pair then needs a two-frequency estimate. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual B22V2
open scoped Classical

variable {n q z : ℕ} {C B τ : ℝ}

lemma phase_le (he : B22Slope.room τ ≤ B₁ n) : 2*|τ| ≤ B₁ n := by
  linarith [abs_nonneg τ,(B22Slope.room_large τ).trans he]

lemma gate_sum (n z q : ℕ) (τ : ℝ) :
    regular n z q τ (gate n (regular n z q τ)) =
      highPart n z q τ (gate n (highPart n z q τ)) +
      highPart n z q τ (gate n (lowMean n z q τ)) +
      regular n z q τ (gate n (lowMean n z q τ)) := by
  have hh := (regular_finite n z q τ).add (gate n (highPart n z q τ))
    (gate n (lowMean n z q τ))
  rw [← (low_finite n z q τ).swap (high_finite n z q τ) n]
  exact hh

def cross (n z q : ℕ) (C B τ : ℝ) :=
  bothPrice n z q C τ +
    (highBase 1 n q z C + scale 1 n q z C) * (B * (4/(1+|τ|)))

lemma Envelope.balance (h : Envelope n q C B) (hz : 1 ≤ z) (he : B22Slope.room τ ≤ B₁ n) :
    ‖regular n z q τ (gate n (regular n z q τ))‖ ≤ cross n z q C B τ := by
  have hb : bounded (gate n (lowMean n z q τ)) (B * (4/(1+|τ|))) :=
    fun _ b => h.lower_mask (phase_le he) interval_all z b
  rw [gate_sum,cross]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (h.joint hz he) (h.toData.high_abs hz hb τ)))
    (h.toData.regular_abs hz hb τ)).trans_eq (by ring))

lemma Envelope.main (h : Envelope n q C B) (hz : 1 ≤ z) (he : B22Slope.room τ ≤ B₁ n) :
    ‖B22Fifth.mix n (fun _ _ => True) (B22Fifth.leading n q τ) (B22Fifth.leading n q τ)‖ ≤
      ((n:ℝ)*logs n^4 + scale 1 n q z C) * cost n q z τ + cross n z q C B τ := by
  let P := fun _ _ : ℕ => True
  let F := regular n z q τ
  have h1 := swap_error h.hn h.hq hz B22Fifth.gate_all τ
  have hb : bounded (fun x a => turn n q τ P x a - gate n F x a) (cost n q z τ) :=
    fun _ a => regular_error h.hn h.hq hz interval_all a τ
  have h2 := h.toData.regular_abs hz hb τ
  rw [(regular_finite n z q τ).sub (turn n q τ P) (gate n F)] at h2
  have h3 := (norm_add_le _ _).trans (add_le_add h2 (h.balance hz he))
  change ‖F (turn n q τ P) - F (gate n F) + F (gate n F)‖ ≤ _ at h3
  rw [sub_add_cancel] at h3
  have h4 := (norm_add_le _ _).trans (add_le_add h1 h3)
  unfold P F at h4
  rw [sub_add_cancel] at h4
  exact h4.trans_eq (by ring)

end B22Once
end
end UnitOnceBlend

/- Source unit OncePair.lean -/
section UnitOncePair
/- Two prices for the very same central sum, after both short
   rational phases have been replaced on physical intervals only. -/
noncomputable section
namespace B22Once
open Finset B22Mob B22Dual B22V2 B22Fifth

variable {n q z c : ℕ} {C B τ : ℝ}

def localCost (n z q : ℕ) (C B τ : ℝ) :=
  upperCost n z q C * (3+4*Real.pi*|τ|) + B * (4/(1+|τ|))

theorem Envelope.localBound (h : Envelope n q C B) (hz : 1 ≤ z) (he : B22Slope.room τ ≤ B₁ n) :
    MaskBound n z q τ (localCost n z q C B τ) := by
  intro b P hP
  rw [regular,localCost]
  exact (norm_add_le _ _).trans (add_le_add
    (h.upper_mask hz hP b τ) (h.lower_mask (phase_le he) hP z b))

theorem Envelope.unified (h : Envelope n q C B) (hz : 1 ≤ z) (hc : c.Coprime q)
    (he : B22Slope.room τ ≤ B₁ n) :
    ‖allTone n ((c:ℝ)/q+τ/n)‖ ≤ waste 1 n q z C τ +
      min (scale 1 n q z C * localCost n z q C B τ) (cross n z q C B τ) := by
  rw [add_min]
  refine le_min (h.toData.pair_cost hz hc gate_all (h.localBound hz he)) ?_
  have ha := rows_err h.hn h.hq hc τ
  have hr := errorRow_nn n q τ
  rw [allTone,tone_eq h.hn,norm_mul,E_norm,mul_one,split_mix n gate_all,waste,add_assoc (lost n q τ)]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h.main hz he))
  refine (norm_add_le _ _).trans ?_
  have h1 := (mix_bound gate_all ha _).trans (mul_le_mul_of_nonneg_left (orig_mass n q c τ) hr)
  have h2 := (mix_bound gate_all ha _).trans (mul_le_mul_of_nonneg_left (lead_mass h.hn q τ) hr)
  exact (add_le_add h1 h2).trans (le_of_eq (by unfold lost errorRow; ring))

theorem Envelope.sheetBound (h : Envelope n 1 C B) (hz : 1 ≤ z) (he : B22Slope.room 0 ≤ B₁ n)
    (p t : ℕ) :
    ‖pairTone n 0 (strip p t)‖ ≤ waste 1 n 1 z C 0 + scale 1 n 1 z C * localCost n z 1 C B 0 :=
  h.toData.sheet hz (h.localBound hz he) p t

end B22Once
end
end UnitOncePair

/- Source unit OncePower.lean -/
section UnitOncePower
/- A single ordinary estimate at a+1 will give little-o at
   2a+floor(a/2). All exponents and implied constants are fixed. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mean B22Mob B22Dual B22V2

def power (a : ℕ) := 2*a + a/2
def normC (a n : ℕ) (C : ℝ) := C / logs n^a
def allowance (a n q : ℕ) (C : ℝ) :=
  if a = 0 then lowerCost n q (normC a n C) else lowBase 1 n q (normC a n C)
def broad (a n q : ℕ) := (n:ℝ)/logs n^a * budget n * divCount q^6 / q
def tick (a n : ℕ) := logs n^(a/2) * Real.sqrt (logs n)

variable {a n q z : ℕ} {C B : ℝ}

lemma normC_pos (a n : ℕ) (hC : 0 < C) : 0 < normC a n C :=
  div_pos hC (pow_pos (logs_pos _) _)

lemma broad_nn (a n q : ℕ) : 0 ≤ broad a n q := by
  have := logs_pos n
  have := budget_nn n
  unfold broad
  positivity

lemma tick_pos (a n : ℕ) : 0 < tick a n := by
  have := logs_pos n
  unfold tick
  positivity

lemma tick_le (a n : ℕ) : tick a n ≤ logs n^(a/2+1) := by
  rw [tick,pow_succ]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨(logs_pos _).le,by nlinarith [logs_ge n]⟩)
    (pow_nonneg (logs_pos _).le _)

lemma tick_sq (a n : ℕ) : tick a n ^ 2 ≤ logs n^(a+1) := by
  rw [tick,mul_pow,Real.sq_sqrt (logs_pos _).le,←pow_mul,←pow_succ]
  exact pow_le_pow_right₀ (logs_ge _) (by omega)

lemma rescale (h : Data (a+1) n q C) : Data 1 n q (normC a n C) := by
  have he : normC a n C / logs n^1 = C / logs n^(a+1) := by
    rw [normC,pow_one,pow_succ,←div_mul_eq_div_div]
  refine ⟨h.hn,h.hq,normC_pos _ _ h.hC,?_,?_⟩
  · intro X r hu hx hr
    simpa only [amp,he] using h.hm X r hu hx hr
  · intro x hx
    rw [he]
    exact h.ordinary x hx

lemma provide {a : ℕ} (h : OrdinaryAt (a+1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q:ℝ) ≤ (n:ℝ)^(1/192:ℝ) → Envelope n q (normC a n C) (allowance a n q C) := by
  by_cases e : a = 0
  · subst a
    obtain ⟨C,hC,hv⟩ := setup h
    refine ⟨C,hC,?_⟩
    filter_upwards [hv] with n hn
    intro q hp hq
    simpa only [allowance,ite_true,normC,pow_zero,div_one] using (hn q hp hq).envelope
  · obtain ⟨C,hC,hv⟩ := prepare h
    refine ⟨C,hC,?_⟩
    filter_upwards [hv] with n hn
    intro q hp hq
    rw [allowance,ite_eq_right e]
    exact crude_envelope (rescale (hn q hp hq))

end B22Once
end
end UnitOncePower

/- Source unit OnceCoeff.lean -/
section UnitOnceCoeff
noncomputable section
namespace B22Once
open Finset Filter B22Mean B22Mob B22Dual B22V2

variable {a n q z : ℕ} {C : ℝ}

lemma hi_exact (a n q z : ℕ) (C : ℝ) :
    highBase 1 n q z (normC a n C) =
      (n:ℝ)/logs n^a * highCoef q z C * divCount q^4 / q := by
  have hp := logs_pos n
  rw [highBase,amp,normC,highCoef,pow_one]
  simp only [div_eq_mul_inv]
  field_simp

lemma lo_exact (a n q : ℕ) (C : ℝ) :
    lowBase 1 n q (normC a n C) =
      (n:ℝ)/logs n^(2*a) * lowCoef q C * divCount q^6 / q := by
  have hp := logs_pos n
  rw [lowBase,amp,normC,lowCoef,pow_one,mul_comm 2 a,pow_mul]
  simp only [div_eq_mul_inv]
  field_simp

lemma near_exact (a n q : ℕ) (C : ℝ) :
    lowerCost n q (normC a n C) =
      2 * ((n:ℝ)/logs n^(2*a+1) * lowCoef q C * divCount q^6 / q) := by
  have hp := logs_pos n
  rw [lowerCost,amp,normC,lowCoef,pow_one,pow_succ _ (2*a),mul_comm 2 a,pow_mul]
  simp only [div_eq_mul_inv]
  field_simp

lemma top_exact (a n q z : ℕ) (C : ℝ) :
    upperCost n z q (normC a n C) =
      (n:ℝ)/logs n^(2*a+1) * highCoef q z (C^2) * divCount q^6 / q := by
  have hp := logs_pos n
  rw [upperCost,topCoefficient,amp,normC,highCoef,pow_one,pow_succ _ (2*a),mul_comm 2 a,pow_mul]
  simp only [div_eq_mul_inv]
  field_simp

lemma scale_le (a : ℕ) (hC : 0 < C) (hq : 1 ≤ q)
    (hb : highCoef q z C + lowCoef q C ≤ budget n) :
    scale 1 n q z (normC a n C) ≤ broad a n q := by
  have hp := logs_pos n
  have hh := logs_pos q
  have hd := divCount_ge hq
  have he : 0 ≤ lowCoef q C := by unfold lowCoef; positivity
  have hg : 0 ≤ highCoef q z C := by unfold highCoef; positivity
  have hn : (n:ℝ)/logs n^(2*a) ≤ (n:ℝ)/logs n^a :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (logs_ge _) (by omega))
  rw [B22Dual.scale,hi_exact,lo_exact,broad,←add_div]
  refine div_le_div_of_nonneg_right (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)))
    (Nat.cast_nonneg _)
  rw [mul_add,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by norm_num)) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn he) (by positivity))

end B22Once
end
end UnitOnceCoeff

/- Source unit OnceAmounts.lean -/
section UnitOnceAmounts
/- All logarithmic losses at a denominator are limited by a degree
   three expression in log L. The fourth power absorbs constants. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mean B22Mob B22Dual B22V2

variable {a n q z d r : ℕ} {C A : ℝ}

lemma amount (q : ℕ) (ha : A ≤ budget n) (he : a+d ≤ r) :
    (n:ℝ)/logs n^r * A * divCount q^6 / q ≤ broad a n q / logs n^d := by
  have hp := logs_pos n
  have hb := budget_nn n
  have hu := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) n)
    (by positivity : 0 < logs n^(a+d)) (pow_le_pow_right₀ (logs_ge n) he)
  have ht := (mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ (n:ℝ)/logs n^r)).trans (mul_le_mul_of_nonneg_right hu hb)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity))
    (Nat.cast_nonneg _)).trans_eq ?_
  rw [broad,pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma allow_nn (a n q : ℕ) (C : ℝ) : 0 ≤ allowance a n q C := by
  have hp := logs_pos n
  have hq := logs_pos q
  have hd := divCount_nonneg q
  rw [allowance]
  split
  · unfold lowerCost
    positivity
  · exact low_nn _ _ _ _

lemma allow_le (a : ℕ) (hb : lowCoef q C ≤ budget n) :
    allowance a n q C ≤ 2*broad a n q/tick a n := by
  have hp := logs_pos n
  have ht := tick_pos a n
  have hw := broad_nn a n q
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) ht (tick_le _ _))
  rw [allowance]
  split
  next ha =>
    rw [near_exact,mul_div_assoc (2:ℝ) (broad a n q)]
    exact mul_le_mul_of_nonneg_left (amount q (a:=a) (d:=a/2+1) (r:=2*a+1) hb (by omega)) (by norm_num)
  next ha =>
    rw [lo_exact]
    exact (amount q (a := a) (d := a/2+1) (r:=2*a) hb (by omega)).trans
      (div_le_div_of_nonneg_right (by linarith) (by positivity))

lemma top_le (a : ℕ) (hb : highCoef q z (C^2) ≤ budget n) :
    upperCost n z q (normC a n C) ≤ broad a n q / tick a n^2 := by
  have he := amount q (a := a) (d := a+1) (r := 2*a+1) hb (by omega)
  rw [top_exact]
  exact he.trans (div_le_div_of_nonneg_left (broad_nn _ _ _) (sq_pos_of_pos (tick_pos _ _))
    (tick_sq _ _))

theorem coeff (J R : ℕ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, (q:ℝ) ≤ logs n^J →
      highCoef q ⌊logs n^R⌋₊ C + lowCoef q C ≤ budget n := by
  filter_upwards [slow_top.eventually (eventually_ge_atTop 1),
    slow_top.eventually (eventually_ge_atTop
      (2*C*((J:ℝ)+3)*((R:ℝ)+1)^2+C^2*((J:ℝ)+3)))] with n hs hc
  exact fun _ hq => wide_coef_le hC J R hs hc hq

end B22Once
end
end UnitOnceAmounts

/- Source unit OncePrice.lean -/
section UnitOncePrice
/- Collect the estimates needed at a single denominator. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mean B22Mob B22Dual B22V2

structure Paid (a n q z : ℕ) (A B : ℝ) : Prop extends Envelope n q A B where
  mass : scale 1 n q z A ≤ broad a n q
  rare : B ≤ 2*broad a n q/tick a n
  bound : upperCost n z q A ≤ broad a n q/tick a n^2

variable {a n q z : ℕ} {C A B : ℝ}

lemma get_paid (a : ℕ) (hC : 0 < C)
    (h : Envelope n q (normC a n C) (allowance a n q C))
    (hb : highCoef q z C + lowCoef q C ≤ budget n)
    (hc : highCoef q z (C^2) + lowCoef q (C^2) ≤ budget n) :
    Paid a n q z (normC a n C) (allowance a n q C) := by
  have hl := logs_pos q
  have ht := logs_pos z
  exact ⟨h,scale_le _ hC h.hq hb,allow_le _ ((le_add_of_nonneg_left
    (by unfold highCoef; positivity)).trans hb),top_le _ ((le_add_of_nonneg_right
    (by unfold lowCoef; positivity)).trans hc)⟩

lemma Paid.high (h : Paid a n q z A B) : highBase 1 n q z A ≤ broad a n q :=
  (le_add_of_nonneg_right (low_nn 1 n q A)).trans h.mass

lemma price_nonneg (n q z : ℕ) (A : ℝ) : 0 ≤ upperCost n z q A := by
  have := top_nonneg n q A
  have := divCount_nonneg q
  have := logs_pos n
  have := logs_pos q
  have := logs_pos z
  unfold upperCost
  positivity

lemma top_const (τ : ℝ) : 3+4*Real.pi*|τ| ≤ 20*(1+|τ|) := by
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg τ),abs_nonneg τ]

lemma Paid.high_slow (h : Paid a n q z A B) {τ : ℝ} (he : 1+|τ| ≤ tick a n) :
    topCost n z q A τ ≤ 20*broad a n q/tick a n := by
  have hw := broad_nn a n q
  have ht := tick_pos a n
  refine (mul_le_mul h.bound ((top_const τ).trans (mul_le_mul_of_nonneg_left he
    (by norm_num))) (by positivity) (by positivity)).trans_eq ?_
  field_simp

lemma Paid.joint_slow (h : Paid a n q z A B) {τ : ℝ} (he : 1+|τ| ≤ tick a n) :
    bothPrice n z q A τ ≤ 400*broad a n q^2/tick a n/(1+|τ|) := by
  have hp := price_nonneg n q z A
  have ht := tick_pos a n
  apply (min_le_left _ _).trans
  apply (pow_le_pow_left₀ (by unfold topCost; positivity) (h.high_slow he) 2).trans
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) he)
  field_simp
  exact le_of_eq (by ring)

lemma Paid.joint_fast (h : Paid a n q z A B) {τ : ℝ} (he : tick a n ≤ 1+|τ|) :
    bothPrice n z q A τ ≤ 400*broad a n q^2/tick a n/(1+|τ|) := by
  have hw := broad_nn a n q
  have ht := tick_pos a n
  have hh := h.toEnvelope.toData.high_nn z
  have hf := (B22Slope.factor_pos τ).le
  apply (min_le_right _ _).trans
  apply (mul_le_mul h.high (mul_le_mul_of_nonneg_right h.high hf)
    (mul_nonneg hh hf) hw).trans
  apply le_trans _ (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) ht he) (by positivity))
  rw [B22Slope.factor]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (broad a n q))]

lemma Paid.joint_bound (h : Paid a n q z A B) (τ : ℝ) :
    bothPrice n z q A τ ≤ 400*broad a n q^2/tick a n/(1+|τ|) :=
  (le_total (1+|τ|) (tick a n)).elim h.joint_slow h.joint_fast

end B22Once
end
end UnitOncePrice

/- Source unit OnceUnified.lean -/
section UnitOnceUnified
/- The high/low and low/low terms already have the required decay.
   The principal strips use just one small-frequency saving. -/
noncomputable section
namespace B22Once
open Finset Filter B22Mean B22Mob B22Dual B22V2

variable {a n q z c : ℕ} {A B τ : ℝ}

lemma tick_ge (a n : ℕ) : 1 ≤ tick a n := by
  have he : 1 ≤ Real.sqrt (logs n) := by
    simpa using Real.sqrt_le_sqrt (logs_ge n)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (logs_ge n)) he

lemma Paid.residual (h : Paid a n q z A B) (τ : ℝ) :
    (highBase 1 n q z A + scale 1 n q z A) * (B * (4/(1+|τ|))) ≤
      16*broad a n q^2/tick a n/(1+|τ|) := by
  have hw := broad_nn a n q
  have hp := tick_pos a n
  have hh := h.toEnvelope.toData.high_nn z
  have hs := h.toEnvelope.toData.scale_nn z
  have he := mul_le_mul_of_nonneg_right h.rare (by positivity : 0 ≤ 4/(1+|τ|))
  exact ((mul_le_mul_of_nonneg_left he (add_nonneg hh hs)).trans
    (mul_le_mul_of_nonneg_right (add_le_add h.high h.mass) (by positivity))).trans_eq (by ring)

lemma Paid.center (h : Paid a n q z A B) (hz : 1 ≤ z) (hc : c.Coprime q)
    (he : B22Slope.room τ ≤ B₁ n) :
    ‖allTone n ((c:ℝ)/q+τ/n)‖ ≤ waste 1 n q z A τ +
      416*broad a n q^2/tick a n/(1+|τ|) := by
  refine (h.toEnvelope.unified hz hc he).trans (add_le_add le_rfl
    ((min_le_right _ _).trans ?_))
  exact (add_le_add (h.joint_bound τ) (h.residual τ)).trans_eq (by ring)

lemma Paid.strip (h : Paid a n 1 z A B) (hz : 1 ≤ z) (he : B22Slope.room 0 ≤ B₁ n)
    (p t : ℕ) :
    ‖pairTone n 0 (B22V2.strip p t)‖ ≤ waste 1 n 1 z A 0 +
      28*broad a n 1^2/tick a n := by
  have ht := tick_pos a n
  have hw := broad_nn a n 1
  have hs := h.toEnvelope.toData.scale_nn z
  have hm : localCost n z 1 A B 0 ≤ 28*broad a n 1/tick a n := by
    have hh := h.high_slow (τ := 0) (by simpa using tick_ge a n)
    exact (add_le_add hh (mul_le_mul_of_nonneg_right h.rare
      (by positivity : 0 ≤ 4/(1+|(0:ℝ)|)))).trans_eq (by rw [abs_zero]; ring)
  refine (h.toEnvelope.sheetBound hz he p t).trans (add_le_add le_rfl ?_)
  exact ((mul_le_mul_of_nonneg_left hm hs).trans
    (mul_le_mul_of_nonneg_right h.mass (by positivity))).trans_eq (by ring)

end B22Once
end
end UnitOnceUnified

/- Source unit OnceWaste.lean -/
section UnitOnceWaste
noncomputable section
namespace B22Once
open Finset Filter B22V2 B22Mob B22Dual B22Fifth

variable {a k J T n q : ℕ} {C τ : ℝ}

lemma broad_crude (a : ℕ) (hb : budget n ≤ logs n)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ logs n^J) :
    broad a n q ≤ n * logs n^(6*J+1) := by
  have hp := logs_pos n
  have hd := divCount_nonneg q
  have ht := budget_nn n
  have he := mul_le_mul (div_le_self (Nat.cast_nonneg (α := ℝ) n) (one_le_pow₀ (logs_ge n)
    (n:=a))) hb ht (Nat.cast_nonneg _)
  rw [broad,pow_succ _ (6*J),mul_comm 6 J,pow_mul]
  refine (div_le_self (by positivity) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans ?_
  exact (mul_le_mul he (pow_le_pow_left₀ hd ((divCount_le hq).trans hq') _) (by positivity)
    (by positivity)).trans_eq (by ring)

lemma light_mass (a : ℕ) (hb : budget n ≤ logs n)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ logs n^J) :
    (n:ℝ)*logs n^4 + broad a n q ≤ 2*n*logs n^(6*J+4) := by
  have he := broad_crude a hb hq hq'
  have hl := logs_ge n
  have h (d : ℕ) (hd : d ≤ 6*J+4) : (n:ℝ)*logs n^d ≤ (n:ℝ)*logs n^(6*J+4) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl hd) (Nat.cast_nonneg _)
  exact (add_le_add (h 4 (by omega)) (he.trans (h _ (by omega)))).trans (le_of_eq (by ring))

lemma cover_waste (hL : 3+4*Real.pi ≤ logs n) (hl : 5 ≤ logs n)
    (hb : budget n ≤ logs n)
    (hs : ceilingLoss J T n ≤ (n:ℝ)^2 / logs n^(shiftCost k J T+1))
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ logs n^J) (ht : |τ| ≤ logs n^T)
    (hw : B22Dual.scale 1 n q (cutoff k J T n) C ≤ broad a n q) :
    waste 1 n q (cutoff k J T n) C τ ≤ capError k J T n := by
  have hp := logs_pos n
  have hm := (add_le_add_right hw ((n:ℝ)*logs n^4)).trans (light_mass a hb hq hq')
  have hg := (mul_le_mul hm (crude_cost hL hq hq' ht _) (cost_nn _ _ _ _)
    (by positivity)).trans (pay_grid k J T n)
  refine (add_le_add ((cap_loss hq' ht).trans hs) hg).trans ?_
  rw [capError,pow_succ _ (shiftCost k J T),←add_div,div_mul_eq_div_div_swap]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg (n:ℝ))]

lemma phase (T : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ logs n^T → B22Slope.room τ ≤ B₁ n := by
  filter_upwards [phase_room (2*T+1),logs_tendsto.eventually (eventually_ge_atTop 8)]
    with n h hn
  intro τ ht
  have hl := logs_pos n
  have hh : 1+|τ| ≤ 2*logs n^T := by linarith [one_le_pow₀ (logs_ge n) (n := T)]
  rw [pow_succ,mul_comm 2 T,pow_mul] at h
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans (le_trans ?_ h)
  linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg (logs n^T))]

end B22Once
end
end UnitOnceWaste

/- Source unit OnceReady.lean -/
section UnitOnceReady
noncomputable section
namespace B22Once
open Finset Filter B22V2 B22Mob B22Dual B22Mean

structure Valid (a J T n : ℕ) : Prop where
  hn : 1 ≤ n
  center : ∀ q : ℕ, 1 ≤ q → (q:ℝ) ≤ logs n^J → ∀ c : ℕ, c.Coprime q →
    ∀ τ : ℝ, |τ| ≤ logs n^T →
    ‖allTone n ((c:ℝ)/q+τ/n)‖ ≤
      capError (power a) J T n + 416*broad a n q^2/tick a n/(1+|τ|)
  sheet : ∀ p t : ℕ, ‖pairTone n 0 (strip p t)‖ ≤
    capError (power a) J T n + 28*broad a n 1^2/tick a n

variable {a J T n q : ℕ}

theorem valid (h : OrdinaryAt (a+1)) (J T : ℕ) :
    ∀ᶠ n : ℕ in atTop, Valid a J T n := by
  obtain ⟨C,hC,hv⟩ := provide h
  let k := power a
  let R := B22Dual.width k J T
  filter_upwards [hv,coeff J R hC,coeff J R (sq_pos_of_pos hC),budget_le,
    logs_tendsto.eventually (eventually_ge_atTop (3+4*Real.pi)),
    logs_tendsto.eventually (eventually_ge_atTop 5),pay_short J T (shiftCost k J T),
    eventually_ge_atTop 1,phase T,logs_lt_power (by norm_num : (0:ℝ) < 1/192) J]
    with n hh hd he hb hl h5 hs hn ht hq
  have hz := cutoff_pos k J T n
  have hu (q : ℕ) (hp : 1 ≤ q) (hq' : (q:ℝ) ≤ logs n^J) :
      Paid a n q (cutoff k J T n) (normC a n C) (allowance a n q C) :=
    get_paid a hC (hh q hp (hq'.trans hq)) (hd q hq') (he q hq')
  refine ⟨hn,?_,?_⟩
  · intro q hp hq' c hc τ hτ
    have hg := hu q hp hq'
    exact (hg.center hz hc (ht τ hτ)).trans (add_le_add
      (cover_waste hl h5 hb hs hp hq' hτ hg.mass) le_rfl)
  · intro p t
    have hp : (↑(1:ℕ):ℝ) ≤ logs n^J := by rw [Nat.cast_one]; exact one_le_pow₀ (logs_ge n)
    have hg := hu 1 le_rfl hp
    have hτ : |(0:ℝ)| ≤ logs n^T := by rw [abs_zero]; exact pow_nonneg (logs_pos _).le _
    exact (hg.strip hz (ht 0 hτ) p t).trans (add_le_add
      (cover_waste hl h5 hb hs le_rfl hp hτ hg.mass) le_rfl)

end B22Once
end
end UnitOnceReady

/- Source unit OnceArc.lean -/
section UnitOnceArc
/- Charge only the positive excess of the norm over the uniform
   error to individual arcs. Overlap creates no endpoint issue. -/
noncomputable section
namespace B22Once
open Finset B22Dual B22V2 B22Mob MeasureTheory Filter
open scoped Classical

variable {a J T n q c : ℕ}

def above (a J T n : ℕ) (x : ℝ) := max (‖allTone n x‖ - capError (power a) J T n) 0
def totalCost (a T n : ℕ) :=
  1664 * ((n:ℝ) / logs n^a * budget n)^2 / tick a n * Real.log (1+logs n^T) / n

lemma above_nn (a J T n : ℕ) (x : ℝ) : 0 ≤ above a J T n x := le_max_right _ _
lemma above_cont (a J T n : ℕ) : Continuous (above a J T n) :=
  ((allTone_cont n).norm.sub continuous_const).max continuous_const
lemma totalCost_nn (a T n : ℕ) : 0 ≤ totalCost a T n := by
  have hp := logs_pos n
  have ht := tick_pos a n
  have hh := Real.log_nonneg (show 1 ≤ 1+logs n^T from le_add_of_nonneg_right (by positivity))
  unfold totalCost
  positivity


lemma Valid.point (h : Valid a J T n)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ logs n^J)
    (hc : c.Coprime q) {x : ℝ} (hx : x ∈ arc (logs n^T/n) q c) :
    above a J T n x ≤ 416 * broad a n q ^ 2 / tick a n * B22Fifth.decay ((x - (c:ℝ)/q)*n) := by
  let s := (x - (c:ℝ)/q)*n
  have hp : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hs : |s| ≤ logs n^T := by
    rw [show s = (x-(c:ℝ)/q)*n by rfl,abs_mul,abs_of_pos hp,← le_div_iff₀ hp,abs_le]
    rcases hx with ⟨u,v⟩
    constructor <;> linarith
  have hh := h.center q hq hq' c hc s hs
  rw [show (c:ℝ)/q + s/n = x by unfold s; rw [mul_div_cancel_right₀ _ hp.ne']; ring] at hh
  have ht := tick_pos a n
  unfold above B22Fifth.decay
  apply max_le
  · rw [← div_eq_mul_inv]
    exact sub_le_iff_le_add'.mpr hh
  · positivity

theorem Valid.integral (h : Valid a J T n)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ logs n^J)
    (hc : c.Coprime q) :
    (∫ x in arc (logs n^T/n) q c, above a J T n x) ≤
      416 * broad a n q ^ 2 / tick a n * (2 * Real.log (1+logs n^T)/n) := by
  have hl := logs_pos n
  have hg : Continuous (fun x : ℝ =>
      416 * broad a n q ^ 2 / tick a n * B22Fifth.decay ((x - (c:ℝ)/q)*n)) :=
    continuous_const.mul (B22Fifth.decay_cont.comp ((continuous_id.sub continuous_const).mul continuous_const))
  refine (setIntegral_mono_on (above_cont a J T n).integrableOn_Icc hg.integrableOn_Icc
    measurableSet_Icc (fun _ hx => h.point hq hq' hc hx)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  exact congrArg (416 * broad a n q ^ 2 / tick a n * ·) (B22Fifth.arc_decay (by positivity : 0 ≤ logs n^T) h.hn q c)

lemma Valid.denominator (h : Valid a J T n)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ logs n^J) :
    (∑ c ∈ numerators q,
      ∫ x in arc (logs n^T/n) q c, above a J T n x) ≤
      totalCost a T n * (divCount q ^ 12 / q) := by
  have hl := logs_pos n
  have ht := tick_pos a n
  have hb := Real.log_nonneg (show 1 ≤ 1+logs n^T from le_add_of_nonneg_right (by positivity))
  have hnum : ((numerators q).card:ℝ) ≤ 2 * q := by
    have hh := (card_filter_le (range (q+1)) (fun c => Nat.Coprime c q))
    rw [card_range] at hh
    exact_mod_cast (show (numerators q).card ≤ 2*q from hh.trans (by omega))
  apply le_trans (sum_le_sum (s := numerators q)
    (fun c hc => h.integral hq hq' (mem_filter.mp hc).2))
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hnum (by positivity)).trans (le_of_eq ?_)
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  rw [totalCost,broad]
  ring_nf
  field_simp

end B22Once
end
end UnitOnceArc

/- Source unit OnceCenter.lean -/
section UnitOnceCenter
/- The denominator moment is the twelfth moment. Its exponent is
   large but fixed and appears only on a logarithm of L. -/
noncomputable section
namespace B22Once
open Finset B22Dual B22V2 B22Mob MeasureTheory Filter
open scoped Classical

variable {a J T n : ℕ}

def moment : ℕ := 2^12
def burden (J T n : ℕ) :=
  budget n^2 * Real.log (1+logs n^T) * (logs ⌊logs n^J⌋₊)^moment
def rate (a J T n : ℕ) :=
  4/logs n^(2*power a+3) + 1664 * burden J T n / (logs n^(power a)*Real.sqrt (logs n))

lemma total_charge (h : Valid a J T n) :
    (∫ x in centers J T n, above a J T n x) ≤
      totalCost a T n * logs ⌊logs n^J⌋₊ ^ moment := by
  have hl := logs_pos n
  refine (B22Fifth.charge_arcs (above_nn a J T n) (above_cont a J T n) _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_moment 12 ⌊logs n^J⌋₊)
    (totalCost_nn _ _ _))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hq,hq'⟩ := mem_Icc.mp hq
  have hd : (q:ℝ) ≤ logs n^J := (Nat.cast_le.mpr hq').trans (Nat.floor_le (by positivity))
  exact h.denominator hq hd

lemma cap_identity (a J T : ℕ) (hn : 1 ≤ n) :
    logs n ^ J * (4*(logs n ^ J * (logs n ^ T / (n:ℝ)))) * capError (power a) J T n =
    (n:ℝ) * (4/logs n^(2*power a+3)) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := logs_pos n
  rw [capError,shiftCost,pow_add,pow_add,mul_comm 2 J,pow_mul]
  field_simp

lemma charge_identity (a J T : ℕ) (hn : 1 ≤ n) :
    totalCost a T n * logs ⌊logs n^J⌋₊ ^ moment =
      (n:ℝ) * (1664 * burden J T n / (logs n^(power a)*Real.sqrt (logs n))) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := logs_pos n
  unfold totalCost burden tick power
  rw [pow_add,mul_comm 2 a,pow_mul]
  have hs := Real.sqrt_pos_of_pos hl
  field_simp

theorem Valid.absolute (h : Valid a J T n) {s : Set ℝ} (hs : s ⊆ centers J T n) :
    (∫ x in s, ‖allTone n x‖) ≤ (n:ℝ) * rate a J T n := by
  have hi : IntegrableOn (allTone n) (centers J T n) volume :=
    B22Fifth.integrable_cover (allTone_cont n) _ _
  have he : IntegrableOn (above a J T n) (centers J T n) volume :=
    B22Fifth.integrable_cover (above_cont _ _ _ _) _ _
  have hu : IntegrableOn (fun _ => capError (power a) J T n) (centers J T n) volume :=
    integrableOn_const (arcs_finite _ _)
  have ht : ∀ x, ‖allTone n x‖ ≤ capError (power a) J T n + above a J T n x :=
    fun x => sub_le_iff_le_add'.mp (le_max_left _ _)
  refine (setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ hx => hs hx)).trans ?_
  refine (integral_mono hi.norm (hu.add he) ht).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hu he,setIntegral_const,smul_eq_mul,rate,mul_add,
    ← cap_identity a J T h.hn,← charge_identity a J T h.hn]
  exact add_le_add (mul_le_mul_of_nonneg_right (centers_volume J T n)
    (capError_nn _ _ _ _)) (total_charge h)

theorem Valid.center_integral (h : Valid a J T n) {s : Set ℝ} (hs : s ⊆ centers J T n) :
    ‖∫ x in s, allTone n x‖ ≤ (n:ℝ) * rate a J T n :=
  (norm_integral_le_integral_norm _).trans (h.absolute hs)

end B22Once
end
end UnitOnceCenter

/- Source unit OnceDecay.lean -/
section UnitOnceDecay
/- The spare factor is sqrt L, even when the sole ordinary input
   is the one-logarithm estimate. -/
noncomputable section
namespace B22Once
open Filter B22V2 B22Mob B22Dual Topology

lemma half_limit (r : ℕ) :
    Tendsto (fun n => slow n^r / Real.sqrt (logs n)) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (r:ℝ) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  simpa only [slow,Function.comp_def,Real.sqrt_eq_rpow,Real.rpow_natCast] using ht.comp logs_tendsto

lemma burden_limit (J T : ℕ) :
    Tendsto (fun n => burden J T n / Real.sqrt (logs n)) atTop (𝓝 0) := by
  let A := ((T:ℝ)+1)*((J:ℝ)+1)^moment
  have ht := (half_limit (8+1+moment)).const_mul A
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards with n
    have hl := logs_pos n
    have hm := logs_pos ⌊logs n^J⌋₊
    have hp := Real.log_nonneg (show 1 ≤ 1+logs n^T from le_add_of_nonneg_right (by positivity))
    unfold burden
    positivity
  · filter_upwards [slow_top.eventually (eventually_ge_atTop 1)] with n hn
    have hl := logs_pos n
    have hs := slow_nn n
    have he : Real.log (1+logs n^T) ≤ ((T:ℝ)+1)*slow n := B22Fifth.log_time T hn
    have hh : logs ⌊logs n^J⌋₊ ≤ ((J:ℝ)+1)*slow n := B22Fifth.log_floor J hn
    rw [←mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left he (sq_nonneg (budget n)))
      (pow_le_pow_left₀ (logs_pos _).le hh moment)
      (pow_nonneg (logs_pos _).le _) (by positivity)).trans (le_of_eq ?_)
    unfold budget A
    rw [mul_pow,pow_add]
    ring

lemma first_limit (k : ℕ) (C : ℝ) :
    Tendsto (fun n => C/logs n^(2*k+3) * logs n^k) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop (show k+3 ≠ 0 by omega)).comp logs_tendsto
  apply (ht.const_div_atTop C).congr'
  filter_upwards with n
  have hl := logs_pos n
  simp only [Function.comp_apply]
  rw [show 2*k+3 = k+(k+3) by omega,pow_add]
  field_simp
  rw [pow_add,pow_add]
  ring

theorem rate_limit (a J T : ℕ) :
    Tendsto (fun n => rate a J T n * logs n^(power a)) atTop (𝓝 0) := by
  have he := (first_limit (power a) 4).add ((burden_limit J T).const_mul 1664)
  simp only [mul_zero,add_zero] at he
  apply he.congr'
  filter_upwards with n
  have hp := logs_pos n
  have hs := Real.sqrt_pos_of_pos hp
  rw [rate,add_mul]
  field_simp

def principalRate (a n : ℕ) := 160/logs n^(2*power a+3) +
  4480*budget n^2/(logs n^(power a)*Real.sqrt (logs n))

lemma principal_limit (a : ℕ) :
    Tendsto (fun n => principalRate a n * logs n^(power a)) atTop (𝓝 0) := by
  have he := (first_limit (power a) 160).add ((half_limit 8).const_mul 4480)
  simp only [add_zero,mul_zero] at he
  apply he.congr'
  filter_upwards with n
  have hp := logs_pos n
  have hs := Real.sqrt_pos_of_pos hp
  rw [principalRate,add_mul,budget]
  field_simp

end B22Once
end
end UnitOnceDecay

/- Source unit OnceSheets.lean -/
section UnitOnceSheets
/- The factor 40/n is for the projected coefficient itself. The
   raw pointwise kernel is never substituted for that coefficient. -/
noncomputable section
namespace B22Once
open Filter Finset B22V2 B22Mob B22Mean Topology
open B22Dual (Saving capError shiftCost budget)

variable {a n p : ℕ}

lemma sheet_price (a : ℕ) (hn : 1 ≤ n) :
    4 * (40 / (n:ℝ)) * (capError (power a) 0 0 n + 28*broad a n 1^2 / tick a n) =
      (n:ℝ) * principalRate a n := by
  have hl := logs_pos n
  have hs := Real.sqrt_pos_of_pos hl
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [principalRate,capError,show shiftCost (power a) 0 0 = 2*power a+3 by unfold shiftCost; omega,
    broad,tick,Nat.cast_one,show divCount 1 = 1 by simp [divCount],one_pow,mul_one,div_one,
    show logs n^(power a) = (logs n^a)^2 * logs n^(a/2) by
      rw [power,pow_add,mul_comm 2 a,pow_mul]]
  field_simp
  ring

lemma Valid.four [Fact p.Prime] (h : Valid a 0 0 (target p))
    (hk : ∀ t : ℕ, ‖principalK p t‖ ≤ 40/(target p:ℝ)) :
    ‖fullPrincipal p‖ ≤ (target p:ℝ) * principalRate a (target p) := by
  rw [←sheet_price a (target_pos p),fullPrincipal]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum (s := range 4) fun t _ => (norm_mul _ _).trans_le
    (mul_le_mul (hk t) (h.sheet p t) (norm_nonneg _) (by positivity))) ?_
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,mul_assoc]
  exact le_rfl

theorem principal_saving (h : OrdinaryAt (a+1)) : Saving (power a) fullPrincipal := by
  refine ⟨principalRate a,?_,principal_limit a⟩
  filter_upwards [target_tendsto.eventually (valid h 0 0),B22KOne.uniform] with p hp hk
  intro hp'
  let _ : Fact p.Prime := ⟨hp'⟩
  exact hp.four fun t => (hk hp' t).2

theorem central (h : OrdinaryAt (a+1)) (J T : ℕ) :
    Saving (power a) (fun p _ => centerTotal J T (target p)) := by
  refine ⟨rate a J T,?_,rate_limit a J T⟩
  filter_upwards [target_tendsto.eventually (valid h J T)] with p hp
  intro _
  exact hp.center_integral Set.inter_subset_right

end B22Once
end
end UnitOnceSheets

/- Source unit OnceTransfer.lean -/
section UnitOnceTransfer
/- Use the signed shift identities. The near-center part is first
   packed at its actual denominators and then charged to the absolute
   integral just proved. All other shifts have an extra full power. -/
noncomputable section
namespace B22Once
open B22Dual (Saving)
open Finset Filter B22V2 B22Shift B22Mean Topology
open scoped Classical

variable {a n : ℕ}

lemma depth_complete (hl : 1 < logs n) : keptTone n (depth n) = allTone n := by
  have hd : longStart n (depth n) ≤ 1 := by
    rw [depth,dite_eq_left hl]
    exact (Classical.choose_spec (B22Real.unchanged n hl)).1
  have he (x : Atom) (hx : x ∈ pool n) : keptBare n (depth n) x = bare n x := by
    have hh := ((mem_pool_iff n x.1 x.2.1 x.2.2).mp hx).2.2.2.2.1
    have hu : 1 ≤ x.1/x.2.1 := (Nat.zero_le _).trans_lt hh
    exact ite_eq_left (hd.trans (by exact_mod_cast hu))
  funext x
  refine sum_congr rfl fun b hb => sum_congr rfl fun t ht => ?_
  simp only [he b hb,he t ht,ite_true]

lemma close (h : OrdinaryAt (a+1)) (B J T : ℕ) :
    primeBound (fun p _ => closeToCenter (target p) B J T
      (keptTone (target p) (depth (target p)))) (fun n => 21 * rate a J T n) := by
  filter_upwards [target_tendsto.eventually (valid h J T),
    target_tendsto.eventually (eventual_moved B),target_tendsto.eventually (eventual_nesting J T),
    target_tendsto.eventually (logs_tendsto.eventually (eventually_gt_atTop 1))] with p hu hm hn hl
  intro _
  have hp := kept_period (target p) (depth (target p))
  rw [depth_complete hl] at hp ⊢
  refine (B22Fifth.close_bound hp.cont hm hn).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((B22Fifth.charge_total hn hp).trans
    (hu.absolute (B22Fifth.sections_sub _ _ _))) (by norm_num)

lemma low_turns (h : OrdinaryAt (a+1)) (B : ℕ) :
    Saving (power a) (fun p _ => turnSum (lowTurns (target p) B)
       (keptTone (target p) (depth (target p)))) := by
  let m := power a
  obtain ⟨C,_,hg⟩ := on_tone B m
  let J := logJ B (m+8)
  let T := height J (m+8)
  refine ⟨fun n => C/logs n^(m+1) + 21 * rate a J T n,?_,?_⟩
  · filter_upwards [hg,close h B J T,target_tendsto.eventually (eventual_nesting J T)]
      with p ht hc hn
    intro hp
    rw [split_low hn _ (kept_period _ _),mul_add]
    exact (norm_add_le _ _).trans (add_le_add (ht hp (depth (target p))) (hc hp))
  · have hv := (log_extra C m).add ((rate_limit a J T).const_mul 21)
    simp only [mul_zero,add_zero] at hv
    apply hv.congr'
    filter_upwards with n
    dsimp only [m]
    ring

theorem turns (h : OrdinaryAt (a+1)) : Saving (power a) (fun p _ => exactTurns p) := by
  let m := power a
  have hh : Saving m (fun p _ => turnSum (highTurns (target p) (m+1+20))
      (keptTone (target p) (depth (target p)))) :=
    ⟨_,high_saving depth (m+1),log_extra _ _⟩
  apply ((low_turns h (m+1+20)).add hh).transfer
  intro p _ _
  exact (turns_add (target p) (m+1+20) (keptTone (target p) (depth (target p)))).symm

theorem supplement_saving (h : OrdinaryAt (a+1)) :
    Saving (power a) (fun p _ => B22V2.supplement p) := by
  have ht : Saving (power a) (fun p _ => nearWide p) := by
    apply ((Saving.of_log no_discard _).add (turns h)).transfer
    intro p _ _
    rw [sub_add_cancel]
  apply ((Saving.of_log saving_spare _).add ht).transfer
  intro p _ _
  rw [sub_add_cancel]

end B22Once
end
end UnitOnceTransfer

/- Source unit OnceFinish.lean -/
section UnitOnceFinish
/- The only ordinary input in these implications is a single
   estimate at a+1. The coefficient in the quantitative conclusion
   can be chosen arbitrarily small before choosing the prime cutoff. -/
noncomputable section
namespace B22Once
open B22Dual (Saving)
open B22V2 B22Direct B22Shift B22Mean Filter

variable {a : ℕ}

lemma fixed (h : OrdinaryAt (a+1)) (J T : ℕ) :
    Saving (power a) (fun p _ => Every.fixedPart J T p) := by
  let m := power a
  have hp : Saving m B22V2.principal := by
    apply ((Saving.of_log saving_principal_diff m).add (principal_saving h)).transfer
    intro p _ _
    rw [sub_add_cancel]
  exact (((Saving.of_log saving_correction m).sub hp).sub
    (Saving.of_log saving_restoration m)).sub (central h J T)

theorem projected (h : OrdinaryAt (a+1)) : Saving (power a) projectedValue := by
  let m := power a
  let J := ordinaryJ m
  let T := Every.timeExponent J m
  have he : Saving m (fun p _ => exteriorTotal J T (target p)) :=
    Saving.of_bound (B22Fifth.Bound.of_le (ordinary_plan m).exterior
      (show m+1 ≤ m+13 by omega))
  apply (((fixed h J T).sub he).add (supplement_saving h)).transfer
  intro p _ hp
  rw [← Every.formula J T hp,sub_add_cancel]

theorem quantitative (a : ℕ) (h : OrdinaryAt (a+1)) (ε : ℝ) (he : 0 < ε) :
    FrozenQuantGoal (power a) ε :=
  from_projected_rate ((projected h).arbitrary he)

theorem downward {m : ℕ} (a : ℕ) (hm : m ≤ power a)
    (h : OrdinaryAt (a+1)) (ε : ℝ) (he : 0 < ε) : FrozenQuantGoal m ε := by
  apply from_projected_rate
  filter_upwards [(projected h).arbitrary he] with p hp
  intro hp'
  exact (hp hp').trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left he.le (pow_pos (logs_pos _) _)
      (pow_le_pow_right₀ (logs_ge _) hm)) (Nat.cast_nonneg _))

lemma weak (h : OrdinaryAt 1) : Sublinear projectedValue := by
  obtain ⟨A,ha,hb⟩ := projected (a := 0) h
  apply sublinear_of_bound ha
  simpa only [show power 0 = 0 by decide,pow_zero,mul_one] using hb

theorem first_empty (h : OrdinaryAt 1) : FrozenEmpty :=
  frozen_empty_of_sublinear (weak h)

theorem first_original (h : OrdinaryAt 1) : FrozenV2Goal :=
  from_physical (weak h)

theorem first_rate (h : OrdinaryAt 1) (ε : ℝ) (he : 0 < ε) :
    FrozenQuantGoal 0 ε := quantitative 0 h ε he

theorem harmonic_empty (h : HarmonicAt 1) : FrozenEmpty :=
  first_empty (harmonic_iff.mp h)

theorem harmonic_original (h : HarmonicAt 1) : FrozenV2Goal :=
  first_original (harmonic_iff.mp h)

theorem ordinary98 (h : OrdinaryAt 98) (ε : ℝ) (he : 0 < ε) :
    FrozenQuantGoal 241 ε := downward 97 (by decide) h ε he

theorem ordinary99 (h : OrdinaryAt 99) (ε : ℝ) (he : 0 < ε) :
    FrozenQuantGoal 245 ε := quantitative 98 h ε he

end B22Once
end
end UnitOnceFinish

/- Source unit IndependentFinish.lean -/
section UnitIndependentFinish
/- The modular proof can be linked to either sieve implementation.
   The single-file version IndependentAudit contains the convolution
   and sampling proof of both sieve estimates. -/
noncomputable section
namespace B22Independent

theorem fixed (k : ℕ) : B22Mean.OrdinaryAt k := B22Diff.fixed k

theorem frozen_v2 : FrozenV2Goal := B22Once.first_original (fixed 1)

theorem empty : FrozenEmpty := B22Once.first_empty (fixed 1)

theorem arbitrary (m : ℕ) (ε : ℝ) (he : 0 < ε) : FrozenQuantGoal m ε :=
  B22Once.downward m (by unfold B22Once.power; omega) (fixed (m+1)) ε he

theorem empty_log (m : ℕ) : FrozenQuantGoal m 1 :=
  arbitrary m 1 zero_lt_one

theorem empty_241 : FrozenQuantGoal 241 1 := empty_log 241

theorem empty_245 : FrozenQuantGoal 245 1 := empty_log 245

end B22Independent
end
end UnitIndependentFinish

end B22V3Proof
