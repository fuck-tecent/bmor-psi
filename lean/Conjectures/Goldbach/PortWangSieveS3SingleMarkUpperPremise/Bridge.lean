import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.LongFactors
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018

section

/-!
The dyadic ranges for the moving residue.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 005, 006, 010, 011 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

def limit : ℝ := 58305/100000

def hbMax (k : ℕ) := ⌊((2^k : ℕ) : ℝ) ^ (limit : ℝ)⌋₊

def r7High (k : ℕ) : Finset ℕ :=
  let H : ℕ := 2 ^ k
  oddInterval ⌊(H : ℝ) ^ (499 / 1000 : ℝ)⌋₊ ⌊(H : ℝ) ^ (limit : ℝ)⌋₊

def r7Above (α : ℝ) (k : ℕ) : Finset ℕ :=
  let H : ℕ := 2 ^ k
  oddInterval ⌊(H : ℝ) ^ α⌋₊ ⌊(H : ℝ) ^ (limit : ℝ)⌋₊

def Factors (J k : ℕ) (x : ℝ) (α β : ℕ → ℝ) : Prop :=
  let H : ℕ := 2 ^ k
  (∀ n : ℕ, |α n| ≤ (n.divisors.card : ℝ) ^ J ∧ |β n| ≤ (n.divisors.card : ℝ) ^ J) ∧
  (∀ n : ℕ, (⌊(H : ℝ) ^ x⌋₊ < n → α n = 0) ∧
    (⌊(H : ℝ) ^ (limit - x : ℝ)⌋₊ < n → β n = 0))

def r7Pairs (k : ℕ) :=
  (hbPairs (hbMax k)).filter fun p => hbT k < 8*r4Triple (2^k) p.1 p.2

def r7Slice (k : ℕ) (t : ℕ × ℕ × ℕ) := (r7Pairs k).filter fun p => r4Tag (2^k) p = t

def r7Sum (k : ℕ) (t : ℕ × ℕ × ℕ) (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) :=
  hbTest (r7Slice k t) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v

structure Scale (H : ℕ) (x : ℝ) (Q D R : ℕ) : Prop where
  qpos : 0 < Q
  dpos : 0 < D
  rpos : 0 < R
  qmax : (Q:ℝ) ≤ (H:ℝ)^x
  dmax : (D:ℝ) ≤ r3Y H
  rmax : (R:ℝ) ≤ (H:ℝ)^(limit-x)
  lower : (H:ℝ)^(49999/100000:ℝ) < 8*(Q:ℝ)*D*R

theorem r7_modulus_ranges (k : ℕ) :
    1 ≤ hbT k ∧ hbT k ≤ hbMax k ∧ r7Above (49999/100000) k ⊆ r7High k := by
  have hH : (1 : ℝ) ≤ ((2^k : ℕ) : ℝ) := by
    exact_mod_cast (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2))
  refine ⟨Nat.le_floor (by simp only [Nat.cast_one]; exact Real.one_le_rpow hH (by norm_num)),
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH (by norm_num [limit])),?_⟩
  have hlow := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hH
    (show (499/1000:ℝ) ≤ 49999/100000 by norm_num))
  intro r hr
  obtain ⟨hr,ho⟩ := mem_filter.mp hr
  obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hr
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlow.trans_lt h₁,h₂⟩,ho⟩

end WangS7
end

/-!
Dyadic change of variables and cutoffs.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 010, 011 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

theorem r7_all_required (k : ℕ) (p : ℕ × ℕ)
    (hp : p ∈ hbPairs (hbMax k)) (ht : hbT k < p.1*p.2) : p ∈ r7Pairs k := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨_,hs,hw,he,_⟩ := r3_factors (2^k) (mem_Ioc.mp hb).1
  have h₁ := (r4_dyad_range (mem_Ioc.mp ha).1).2.2
  have h₂ := (r4_dyad_range hs).2.2
  have h₃ := (r4_dyad_range hw).2.2
  refine mem_filter.mpr ⟨hp,ht.trans_le ?_⟩
  calc
    _ = p.1 * (r3S (2^k) p.2 * r3T (2^k) p.2) := by rw [he]
    _ ≤ 2*r4Dyad p.1 * ((2*r4Dyad (r3S (2^k) p.2))*(2*r4Dyad (r3T (2^k) p.2))) :=
      Nat.mul_le_mul h₁.le (Nat.mul_le_mul h₂.le h₃.le)
    _ = _ := by unfold r4Triple; ring

theorem r7_tag_range (k : ℕ) (p : ℕ × ℕ) (hp : p ∈ r7Pairs k) :
    r4Tag (2^k) p ∈ r4Tags k := by
  have h₀ : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : (1:ℕ) ≤ 2))
  have hd : hbMax k ≤ 2^k := by
    simpa only [hbMax,Real.rpow_one,Nat.floor_natCast] using Nat.floor_mono
      (Real.rpow_le_rpow_of_exponent_le h₀ (show (limit:ℝ) ≤ 1 by norm_num [limit]))
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  obtain ⟨ht,hb⟩ := mem_Ioc.mp hb
  have hm (x : ℕ) (hx : x ≤ hbMax k) :
      r4Dyad x ∈ (range (k+1)).image (fun i => (2:ℕ)^i) := by
    have hu := Nat.log_mono_right (b := 2) (hx.trans hd)
    rw [Nat.log_pow (by decide)] at hu
    exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hu),rfl⟩
  have hf := (r3_factors (2^k) ht).1
  exact mem_product.mpr ⟨hm _ (mem_Ioc.mp ha).2,mem_product.mpr
    ⟨hm _ ((Nat.le_of_dvd ht hf).trans hb),hm _ ((Nat.le_of_dvd ht (Nat.div_dvd_of_dvd hf)).trans hb)⟩⟩

theorem r7_split (k : ℕ) (piece α β : ℕ → ℝ) (u v : ℕ → ℂ) :
    hbTest (r7Pairs k) (r3S (2^k)) (r3T (2^k)) piece α (r3SmallBeta (2^k) β) u v =
      ∑ t ∈ r4Tags k, r7Sum k t piece α β u v := by
  unfold hbTest
  exact (sum_fiberwise_of_maps_to (r7_tag_range k) _).symm

theorem r7_scale_of_ne {k J : ℕ} {x : ℝ} {α β piece : ℕ → ℝ} {u v : ℕ → ℂ}
    {Q D R : ℕ} (h : Factors J k x α β) (hn : r7Sum k (Q,D,R) piece α β u v ≠ 0) :
    Scale (2^k) x Q D R := by
  unfold r7Sum hbTest at hn
  obtain ⟨p,hsl,hw⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hp,htag⟩ := mem_filter.mp hsl
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  have hq := (mem_Ioc.mp ha).1
  have hh := (mem_Ioc.mp hb).1
  have hx : α p.1 ≠ 0 := by intro he; simp [he] at hw
  have hy : β p.2 ≠ 0 := by intro he; simp [r3SmallBeta,he] at hw
  have hs : (r3S (2^k) p.2:ℝ) ≤ r3Y (2^k) := by
    by_contra h
    simp [r3SmallBeta,r3_small_mass (2^k) hh,h] at hw
  obtain ⟨hd,hs₀,ht,_,_⟩ := r3_factors (2^k) hh
  obtain ⟨h₁,h₂,_⟩ := r4_dyad_range hq
  obtain ⟨h₃,h₄,_⟩ := r4_dyad_range hs₀
  obtain ⟨h₅,h₆,_⟩ := r4_dyad_range ht
  simp only [r4Tag,Prod.mk.injEq] at htag
  obtain ⟨rfl,rfl,rfl⟩ := htag
  have hk : ((2^k:ℕ):ℝ)^(49999/100000:ℝ) < ((8*r4Triple (2^k) p.1 p.2 : ℕ) : ℝ) := Nat.lt_of_floor_lt (mem_filter.mp hp).2
  have h₀ : 0 < ((2^k:ℕ):ℝ) := by positivity
  refine ⟨h₁,h₃,h₅,?_,(Nat.cast_le.mpr h₄).trans hs,?_,?_⟩
  · exact (Nat.cast_le.mpr (h₂.trans (le_of_not_gt (mt (h.2 _).1 hx)))).trans (Nat.floor_le (by positivity))
  · exact (Nat.cast_le.mpr ((h₆.trans (Nat.le_of_dvd hh (Nat.div_dvd_of_dvd hd))).trans
      (le_of_not_gt (mt (h.2 _).2 hy)))).trans (Nat.floor_le (by positivity))
  · exact hk.trans_eq (by simp only [r4Triple,Nat.cast_mul,Nat.cast_ofNat]; ring)

theorem r7_product_le {J k : ℕ} {x : ℝ} {α β : ℕ → ℝ}
    (h : Factors J k x α β) {q b : ℕ} (ha : α q ≠ 0) (hb : β b ≠ 0) :
    q*b ≤ hbMax k := by
  have h₁ : (q:ℝ) ≤ ((2^k:ℕ):ℝ)^x :=
    (Nat.cast_le.mpr (le_of_not_gt (mt (h.2 _).1 ha))).trans (Nat.floor_le (by positivity))
  have h₂ : (b:ℝ) ≤ ((2^k:ℕ):ℝ)^(limit-x) :=
    (Nat.cast_le.mpr (le_of_not_gt (mt (h.2 _).2 hb))).trans (Nat.floor_le (by positivity))
  unfold hbMax
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq
  rw [← Real.rpow_add (by positivity),add_sub_cancel]

theorem r7_lift_mem {k Q D R : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ r7Slice k (Q,D,R)) (hy : (r3S (2^k) p.2:ℝ) ≤ r3Y (2^k)) :
    r4Lift (2^k) p ∈ r4Moduli (2^k) Q D R := by
  obtain ⟨hm,he⟩ := mem_filter.mp hp
  have ho := (mem_filter.mp (mem_filter.mp (mem_filter.mp hm).1).2).2
  obtain ⟨hq,hb⟩ := Nat.odd_mul.mp ho
  obtain ⟨_,_,_,hf,hs,ht⟩ := r3_factors (2^k) (hb.pos)
  have ho' := Nat.odd_mul.mp (show Odd (r3S (2^k) p.2*r3T (2^k) p.2) by rwa [hf])
  simp only [r4Tag,Prod.mk.injEq] at he
  exact mem_product.mpr ⟨r4_mem_band hq he.1,mem_product.mpr
    ⟨mem_filter.mpr ⟨r4_mem_band ho'.1 he.2.1,hy,hs⟩,
     mem_filter.mpr ⟨r4_mem_band ho'.2 he.2.2,ht⟩⟩⟩

theorem r7_down_mem {k Q D R : ℕ} {x : ℝ} (h : Scale (2^k) x Q D R)
    {w : ℕ × ℕ × ℕ} (hw : w ∈ r4Moduli (2^k) Q D R)
    (hd : w.1*(w.2.1*w.2.2) ≤ hbMax k) :
    r4Down w ∈ r7Slice k (Q,D,R) ∧
      (r3S (2^k) (r4Down w).2:ℝ) ≤ r3Y (2^k) ∧ r4Lift (2^k) (r4Down w) = w := by
  rcases w with ⟨q,d,r⟩
  obtain ⟨hq,hm⟩ := mem_product.mp hw
  obtain ⟨hd',hr⟩ := mem_product.mp hm
  obtain ⟨hd',hy,hs⟩ := mem_filter.mp hd'
  obtain ⟨hr,ht⟩ := mem_filter.mp hr
  obtain ⟨_,hq₁,hq₂⟩ := mem_filter.mp hq
  obtain ⟨_,hd₁,hd₂⟩ := mem_filter.mp hd'
  obtain ⟨_,hr₁,hr₂⟩ := mem_filter.mp hr
  obtain ⟨h₁,h₂⟩ := r3_factor_unique hs ht
  have hq₀ := hq₁.pos
  have hb := Nat.odd_mul.mpr ⟨hd₁,hr₁⟩
  have hb₀ := hb.pos
  change q*(d*r) ≤ hbMax k at hd
  have hm : (q,d*r) ∈ hbPairs (hbMax k) := mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hq₀,(Nat.le_mul_of_pos_right _ hb₀).trans hd⟩,
    mem_Ioc.mpr ⟨hb₀,(Nat.le_mul_of_pos_left _ hq₀).trans hd⟩⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hq₀ hb₀,hd⟩,Nat.odd_mul.mpr ⟨hq₁,hb⟩⟩⟩
  have hl : hbT k < 8*(Q*D*R) := by
    apply Nat.floor_lt (by positivity) |>.mpr
    exact h.lower.trans_eq (by simp only [Nat.cast_mul,Nat.cast_ofNat]; ring)
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hm,?_⟩,?_⟩,?_,?_⟩
  · simpa only [r4Down,r4Triple,h₁,h₂,hq₂,hd₂,hr₂] using hl
  · simp only [r4Tag,r4Down,h₁,h₂,hq₂,hd₂,hr₂]
  · simpa only [r4Down,h₁] using hy
  · simp only [r4Lift,r4Down,h₁,h₂]

theorem r7_form_eq {k J : ℕ} {x : ℝ} {α β : ℕ → ℝ} {Q D R : ℕ}
    (hf : Factors J k x α β) (h : Scale (2^k) x Q D R)
    (piece : ℕ → ℝ) (u v : ℕ → ℂ) :
    r7Sum k (Q,D,R) piece α β u v =
      r4Form (2^k) Q D R (r4Γ α u) (r4Λ β v) piece := by
  let H : ℕ := 2^k
  let I := r7Slice k (Q,D,R)
  let S := I.filter fun p => (r3S H p.2:ℝ) ≤ r3Y H
  let T := (r4Moduli H Q D R).filter fun w => w.1*(w.2.1*w.2.2) ≤ hbMax k
  let F := r4Row H piece α β u v
  let G := r4Row3 piece α β u v
  have ha : r7Sum k (Q,D,R) piece α β u v = ∑ p ∈ S, F p := by
    change (∑ p ∈ I, F p) = _
    symm
    refine sum_subset (filter_subset _ _) fun p hp hn => ?_
    have hh := (mem_Ioc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp
      (mem_filter.mp hp).1).1).1).2).1
    have hs : ¬ (r3S H p.2:ℝ) ≤ r3Y H := fun hx => hn (mem_filter.mpr ⟨hp,hx⟩)
    simp [F,r4Row,r3SmallBeta,r3_small_mass H hh,hs]
  have hb : (∑ w ∈ T, G w) = r4Form H Q D R (r4Γ α u) (r4Λ β v) piece := by
    have hw : (∑ w ∈ r4Moduli H Q D R, G w) =
        r4Form H Q D R (r4Γ α u) (r4Λ β v) piece := by
      simp only [r4Moduli,sum_product,G,r4Row3,r4Form]
    rw [← hw]
    refine sum_subset (filter_subset _ _) fun w hw hn => ?_
    by_cases hx : α w.1 = 0
    · simp [G,r4Row3,r4Γ,hx]
    have hy : β (w.2.1*w.2.2) = 0 := by
      by_contra hne
      exact hn (mem_filter.mpr ⟨hw,r7_product_le hf hx hne⟩)
    simp [G,r4Row3,r4Λ,hy]
  have hp (p : ℕ × ℕ) (hp : p ∈ S) : 0 < p.2 ∧ p.1*p.2 ≤ hbMax k := by
    have hm : p ∈ hbPairs (hbMax k) :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    exact ⟨(mem_Ioc.mp (mem_product.mp (mem_filter.mp hm).1).2).1,
      (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hm).2).1).2⟩
  have hw (w : ℕ × ℕ × ℕ) (hw : w ∈ T) :=
    r7_down_mem h (mem_filter.mp hw).1 (mem_filter.mp hw).2
  refine ha.trans (Eq.trans ?_ hb)
  refine sum_bij' (fun p _ => r4Lift H p) (fun w _ => r4Down w) ?_ ?_ ?_ ?_ ?_
  · intro p h'
    obtain ⟨hh,hd⟩ := hp p h'
    exact mem_filter.mpr ⟨r7_lift_mem (mem_filter.mp h').1 (mem_filter.mp h').2,
      by simpa only [r4Lift,(r3_factors H hh).2.2.2.1] using hd⟩
  · intro w h'
    exact mem_filter.mpr ⟨(hw w h').1,(hw w h').2.1⟩
  · intro p h'
    simp only [r4Down,r4Lift,(r3_factors H (hp p h').1).2.2.2.1]
  · exact fun w h' => (hw w h').2.2
  · intro p h'
    have hh := (hp p h').1
    have hs : (r3S H p.2:ℝ) ≤ r3Y H := (mem_filter.mp h').2
    simp only [F,G,r4Row,r4Row3,r4Lift,r4Γ,r4Λ,r3SmallBeta,r3_small_mass H hh,
      if_pos hs,(r3_factors H hh).2.2.2.1,mul_one,Complex.ofReal_mul]
    ring

theorem r7_coefficients {k J D R : ℕ} {x : ℝ} {α β : ℕ → ℝ} {u v : ℕ → ℂ}
    (hf : Factors J k x α β) (hu : ∀ n, ‖u n‖ ≤ 1) (hv : ∀ n, ‖v n‖ ≤ 1) :
    (∀ q d : ℕ, ‖r4Γ α u q d‖ ≤ (q.divisors.card:ℝ)^J) ∧
    (∀ d ∈ r4Ds (2^k) D, ∀ r ∈ r4Rs (2^k) R, ‖r4Λ β v d r‖ ≤
      (d.divisors.card:ℝ)^J * (r.divisors.card:ℝ)^J) := by
  constructor
  · intro q d
    rw [r4Γ,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu _)).trans (hf.1 q).1
  · intro d hd r hr
    have hs := (mem_filter.mp hd).2.2
    have ht := (mem_filter.mp hr).2
    obtain ⟨ha,hb⟩ := r3_factor_unique hs ht
    have hc := r3_factor_coprime (2^k) (Nat.mul_pos
      (mem_filter.mp (mem_filter.mp hd).1).2.1.pos (mem_filter.mp (mem_filter.mp hr).1).2.1.pos)
    rw [ha,hb] at hc
    rw [r4Λ,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv _)).trans
      ((hf.1 (d*r)).2.trans_eq (by rw [hc.card_divisors_mul,Nat.cast_mul,mul_pow]))

end WangS7
end

/-!
Independent modulus and right-hand coefficient hypotheses.
Based on the Wang S4 distribution argument, using the modules
MoveFinish, MoveCosts, BlockCommonDefs of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


abbrev BOptions := ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → (ℕ → ℕ → ℂ) → Prop

abbrev Choice := ℕ → ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → Prop

abbrev APFactor (J k : ℕ) (ν : ℝ) := Factors J k (hbSplit ν)

def span (ν : ℝ) := limit - hbSplit ν

def Available (opt : BOptions) (H J : ℕ) (ν : ℝ) (α β : ℕ → ℝ) : Prop :=
  ∀ (q m : ℕ), α q ≠ 0 → β m ≠ 0 → ∀ Q D R : ℕ, r4Tag H (q,m) = (Q,D,R) →
    ∀ L : ℕ, opt H J Q D R ν (fun d r => if L.Coprime r then r4Λ β 1 d r else 0)

def FlexSplit (ch : Choice) (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∃ (N : ℕ) (b : Fin N → ℝ) (α β : Fin N → ℕ → ℝ),
      (∑ i, |b i|) ≤ (1 + (k : ℝ))^J ∧
      (∀ i, APFactor J k ν (α i) (β i) ∧
        ch (2^k) J ν (α i) (β i)) ∧
      ∀ r ∈ r7Above (49999/100000) k, c r = ∑ i, b i * divisorConvolution (α i) (β i) r

def FlexWindow (opt : BOptions) (J k : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 →
    ∀ (G : ℕ → ℝ) (C : ℝ), 0 ≤ C →
    (∀ α β : ℕ → ℝ, APFactor J k ν α β → Available opt (2^k) J ν α β →
      ‖hbTest (r7Pairs k) (r3S (2^k)) (r3T (2^k)) G α
          (r3SmallBeta (2^k) β) 1 1‖ ≤ C) →
    |weightedError (r7Above (49999/100000) k) c G| ≤
      (1 + (k : ℝ))^J * C


def Lift (ch : Choice) (opt : BOptions) : Prop :=
  ∀ J : ℕ, ∃ K : ℕ, 3 ≤ K ∧ ∀ᶠ k : ℕ in atTop,
    ∀ c : ℕ → ℝ, FlexSplit ch J k c → FlexWindow opt K k c

def AdaptedBound (opt : BOptions) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → ShortUnits L A →
    ∀ Q D R : ℕ, Scale H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(limit-r4X H N) →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell → RightUnits L ell →
    opt H J Q D R (Real.log N / Real.log H) ell →
    f H L M N Q D R A ell ≤ r4V0 H M N Q D a

def MixedMoveAt (opt : BOptions) (J P a k L : ℕ) (Good : R4Condition) : Prop :=
  let H : ℕ := 2^k
  ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A → Good H N A →
    ∀ Q D R : ℕ, Scale H (r4X H N) Q D R →
    (R:ℝ) ≤ (H:ℝ)^(limit-r4X H N) →
    ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
    opt H J Q D R (Real.log N / Real.log H) ell →
    ‖moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤ (H:ℝ)/(Real.log H)^a

end WangS7
end

/-!
A scale-stable choice of the three right factors W, T and U.
The shape may depend simultaneously on the support of all four factors.
Based on the Wang S4 distribution argument, using the modules
APCommonDefs, APRect of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


abbrev Shape := ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → Prop

def Shrinks (g f : ℕ → ℝ) : Prop := ∀ n, g n ≠ 0 → f n ≠ 0

def Stable (shape : Shape) : Prop :=
  ∀ {H : ℕ} {ν : ℝ} {α W T U α' W' T' U' : ℕ → ℝ},
    shape H ν α W T U → Shrinks α' α → Shrinks W' W → Shrinks T' T → Shrinks U' U →
      shape H ν α' W' T' U'

def PrimeSupport (H r : ℕ) : Prop :=
  0 < r ∧ roughMask (r3Primes H : Set ℕ) r = 1

def InBox (A : ℕ) (W : ℕ → ℝ) : Prop := ∀ n, W n ≠ 0 → A ≤ n ∧ n < 2*A

def conv3 (W T U : ℕ → ℝ) := divisorConvolution W (divisorConvolution T U)

structure FourPlan (shape : Shape) (H J : ℕ) (ν : ℝ) (α W T U : ℕ → ℝ) : Prop where
  shape_ok : shape H ν α W T U
  size : ∀ n, |W n| ≤ (n.divisors.card:ℝ)^J ∧ |T n| ≤ (n.divisors.card:ℝ)^J ∧
      |U n| ≤ (n.divisors.card:ℝ)^J
  support : ∀ a b c, W a ≠ 0 → T b ≠ 0 → U c ≠ 0 →
    PrimeSupport H (a*(b*c)) ∧ ((a*(b*c):ℕ):ℝ) ≤ (H:ℝ)^span ν

def FourChoice (shape : Shape) : Choice := fun H J ν α β =>
  ∃ W T U : ℕ → ℝ, FourPlan shape H J ν α W T U ∧ β = conv3 W T U

def BoxOptions (shape : Shape) : BOptions := fun H J Q D R ν ell =>
  D = 1 ∧ ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A*(B*C) ≤ 2*R ∧ R ≤ 8*A*(B*C) ∧
    ∃ α W T U : ℕ → ℝ, FourPlan shape H J ν α W T U ∧
      InBox A W ∧ InBox B T ∧ InBox C U ∧ (∃ q, α q ≠ 0 ∧ Q ≤ q ∧ q < 2*Q) ∧
      ∀ d ∈ r4Ds H D, ∀ r ∈ r4Rs H R, ell d r = if d = 1 then (conv3 W T U r : ℂ) else 0

theorem PrimeSupport.mul {H x y : ℕ} (hx : PrimeSupport H x) (hy : PrimeSupport H y) :
    PrimeSupport H (x*y) := by
  refine ⟨Nat.mul_pos hx.1 hy.1, ?_⟩
  have a := hx.2
  have b := hy.2
  rw [roughMask_apply] at a b ⊢
  split at a <;> [skip; norm_num at a]
  split at b <;> [skip; norm_num at b]
  rename_i ha hb
  refine ite_eq_left ⟨(Nat.mul_pos hx.1 hy.1).ne',fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact ha.2 p hp h
  · exact hb.2 p hp h

theorem PrimeSupport.factor {H r : ℕ} (h : PrimeSupport H r) :
    r3S H r = 1 ∧ r3T H r = r := by
  have hs : smoothMask (r3Primes H : Set ℕ) 1 = 1 := by
    rw [smoothMask_apply]
    exact ite_eq_left ⟨one_ne_zero,fun _ hp hd => (hp.not_dvd_one hd).elim⟩
  simpa only [one_mul] using r3_factor_unique hs h.2

def unitTrim (L : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ := if L.Coprime n then W n else 0

theorem unitTrim_convolution (L : ℕ) (W T : ℕ → ℝ) :
    unitTrim L (divisorConvolution W T) =
      divisorConvolution (unitTrim L W) (unitTrim L T) := by
  funext n
  simp only [unitTrim, divisorConvolution]
  have he (d : ℕ) (hd : d ∈ n.divisors) : L.Coprime n ↔ L.Coprime d ∧ L.Coprime (n/d) := by
    conv_lhs => rw [← Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    exact Nat.coprime_mul_iff_right
  by_cases h : L.Coprime n
  · rw [ite_eq_left h]
    refine sum_congr rfl fun d hd => ?_
    rw [ite_eq_left ((he d hd).mp h).1,ite_eq_left ((he d hd).mp h).2]
  · rw [ite_eq_right h]
    symm
    refine sum_eq_zero fun d hd => ?_
    by_cases hc : L.Coprime d
    · rw [ite_eq_right (show ¬ L.Coprime (n/d) from fun h' => h ((he d hd).mpr ⟨hc,h'⟩)),mul_zero]
    · rw [ite_eq_right hc,zero_mul]

variable {H J A B C : ℕ} {ν : ℝ} {shape : Shape} {α W T U : ℕ → ℝ}

theorem conv3_nonzero {r : ℕ} (h : conv3 W T U r ≠ 0) :
    ∃ a b c, W a ≠ 0 ∧ T b ≠ 0 ∧ U c ≠ 0 ∧ a*(b*c) = r := by
  unfold conv3 divisorConvolution at h
  obtain ⟨a,ha,hv⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b,hb,hz⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hv)
  refine ⟨a,b,_,left_ne_zero_of_mul hv,left_ne_zero_of_mul hz,right_ne_zero_of_mul hz,?_⟩
  rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb),
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)]

theorem FourPlan.right {r : ℕ} (h : FourPlan shape H J ν α W T U)
    (hr : conv3 W T U r ≠ 0) : PrimeSupport H r ∧ (r:ℝ) ≤ (H:ℝ)^span ν := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := conv3_nonzero hr
  exact h.support _ _ _ ha hb hc

theorem unitTrim_shrinks (L : ℕ) (f : ℕ → ℝ) : Shrinks (unitTrim L f) f := by
  intro n hn he
  simp [unitTrim,he] at hn

theorem FourPlan.trim (h : FourPlan shape H J ν α W T U) (hs : Stable shape) (L : ℕ) :
    FourPlan shape H J ν α (unitTrim L W) (unitTrim L T) (unitTrim L U) := by
  have hw := unitTrim_shrinks L W
  have ht := unitTrim_shrinks L T
  have hu := unitTrim_shrinks L U
  refine ⟨hs h.shape_ok (fun _ => id) hw ht hu, ?_,
    fun a b c ha hb hc => h.support a b c (hw _ ha) (ht _ hb) (hu _ hc)⟩
  intro n
  by_cases hc : L.Coprime n
  · simpa only [unitTrim,ite_eq_left hc] using h.size n
  · simp only [unitTrim,ite_eq_right hc,abs_zero]
    exact ⟨by positivity,by positivity,by positivity⟩

theorem InBox.trim (h : InBox A W) (L : ℕ) : InBox A (unitTrim L W) :=
  fun n hn => h n (unitTrim_shrinks L W n hn)

theorem FourPlan.available (h : FourPlan shape H J ν α W T U) (hs : Stable shape)
    (hz : ∀ n, α n ≠ 0 → 0 < n)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (ia : InBox A W) (ib : InBox B T) (ic : InBox C U) :
    Available (BoxOptions shape) H J ν α (conv3 W T U) := by
  intro q m hq hm Q D R htag L
  have hr := (h.right hm).1
  simp only [r4Tag,Prod.mk.injEq,hr.factor.1,hr.factor.2] at htag
  have hd : D = 1 := htag.2.1.symm.trans (by simp [r4Dyad])
  have hq' := (r4_dyad_range (hz q hq)).2
  have hm' := (r4_dyad_range hr.1).2
  rw [htag.1] at hq'
  rw [htag.2.2] at hm'
  refine ⟨hd,A,B,C,ha,hb,hc,?_,?_,α,unitTrim L W,unitTrim L T,unitTrim L U,
    h.trim hs L,ia.trim L,ib.trim L,ic.trim L,⟨q,hq,hq'⟩,?_⟩
  · obtain ⟨a,b,c,xa,xb,xc,he⟩ := conv3_nonzero hm
    exact (Nat.mul_le_mul (ia _ xa).1 (Nat.mul_le_mul (ib _ xb).1 (ic _ xc).1)).trans
      (he.trans_le hm'.2.le)
  · obtain ⟨a,b,c,xa,xb,xc,he⟩ := conv3_nonzero hm
    have hhi := Nat.mul_lt_mul_of_lt_of_lt (ia _ xa).2
      (Nat.mul_lt_mul_of_lt_of_lt (ib _ xb).2 (ic _ xc).2)
    rw [he] at hhi
    exact hm'.1.trans (hhi.le.trans_eq (by ring))
  intro d hd' r hr'
  by_cases ho : d = 1
  · subst d
    rw [conv3,conv3,← unitTrim_convolution,← unitTrim_convolution]
    simp only [r4Λ,unitTrim,one_mul,Pi.one_apply,mul_one,ite_true]
    split <;> simp
  have hend : conv3 W T U (d*r) = 0 := by
    by_contra hn
    have he := (r3_factor_unique (mem_filter.mp hd').2.2 (mem_filter.mp hr').2).1
    exact ho (he.symm.trans (h.right hn).1.factor.1)
  simp [r4Λ,hend,ho]

end WangS7
end

end

section

/-!
Unfold the two right convolutions at complementary cuts.
Based on the Wang S4 distribution argument, using the modules
MoveCosts and MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


structure Block where
  H : ℕ
  L : ℕ
  M : ℕ
  N : ℕ
  Q : ℕ
  R : ℕ
  e : ℕ
  X : ℕ
  Y : ℕ
  Z : ℕ
  A : ℕ → ℝ
  ell : ℕ → ℕ → ℂ
  W : ℕ → ℝ
  T : ℕ → ℝ
  U : ℕ → ℝ
  he : 0 < e
  band : (r4Band R).Nonempty
  boxW : InBox X W
  boxT : InBox Y T
  boxU : InBox Z U
  prim : ∀ a b c, W a ≠ 0 → T b ≠ 0 → U c ≠ 0 → PrimeSupport H (a*(b*c))
  units : RightUnits L ell
  coefficient : ∀ r ∈ r4Rs H R, ell 1 r = (conv3 W T U r : ℂ)

namespace Block

private def wrap (a : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n=0 then 0 else a n, ite_eq_left rfl⟩

private theorem wrap_mul (a b : ℕ → ℝ) :
    wrap (divisorConvolution a b) = wrap a * wrap b := by
  ext n
  by_cases h : n = 0
  · subst n
    simp
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun i j => wrap a i * wrap b j)]
  simp only [wrap,ArithmeticFunction.coe_mk,ite_eq_right h,divisorConvolution]
  refine sum_congr rfl fun i hi => ?_
  have hp := Nat.pos_of_mem_divisors hi
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.dvd_of_mem_divisors hi)
  rw [ite_eq_right hp.ne',ite_eq_right (Nat.div_pos hl hp).ne']

theorem assoc (W T U : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    conv3 W T U m = divisorConvolution (divisorConvolution W T) U m := by
  have he : wrap (conv3 W T U) = wrap (divisorConvolution (divisorConvolution W T) U) := by
    simp only [conv3,wrap_mul,mul_assoc]
  simpa only [wrap,ArithmeticFunction.coe_mk,ite_eq_right hm.ne'] using
    congrArg (fun a : ArithmeticFunction ℝ => a m) he

theorem pair_nonzero {a b : ℕ → ℝ} {m : ℕ} (h : divisorConvolution a b m ≠ 0) :
    ∃ i j, a i ≠ 0 ∧ b j ≠ 0 ∧ i*j = m := by
  obtain ⟨i,hi,hv⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨i,m/i,left_ne_zero_of_mul hv,right_ne_zero_of_mul hv,
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hi)⟩

def slice (L R : ℕ) (a : ℕ → ℝ) :=
  (Icc 1 (2*R)).filter fun w : ℕ => w < 2*R ∧ Odd w ∧ L.Coprime w ∧ a w ≠ 0

theorem slice_dvd {L R m w : ℕ} {a : ℕ → ℝ}
    (hm : m < 2*R) (ho : Odd m) (hc : L.Coprime m) (hw : w ∣ m) (hne : a w ≠ 0) :
    w ∈ slice L R a := by
  have hpos : 0 < m := ho.pos
  have how : Odd w := by
    obtain ⟨k,rfl⟩ := hw
    exact (Nat.odd_mul.mp ho).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨how.pos,(Nat.le_of_dvd hpos hw).trans hm.le⟩,
    (Nat.le_of_dvd hpos hw).trans_lt hm,how,hc.coprime_dvd_right hw,hne⟩

theorem conv_slice {L R m : ℕ} {a b : ℕ → ℝ}
    (hm : m < 2*R) (ho : Odd m) (hc : divisorConvolution a b m ≠ 0 → L.Coprime m) :
    divisorConvolution a b m =
      ∑ p ∈ (slice L R a ×ˢ slice L R b).filter (fun p => p.1*p.2=m), a p.1 * b p.2 := by
  have hpos : 0 < m := ho.pos
  by_cases hcop : L.Coprime m
  swap
  · rw [show divisorConvolution a b m = 0 from Classical.byContradiction (mt hc hcop)]
    symm
    refine sum_eq_zero fun p hp => ?_
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact (hcop (he ▸ ((mem_filter.mp h₁).2.2.2.1.mul_right (mem_filter.mp h₂).2.2.2.1))).elim
  let S := (slice L R a ×ˢ slice L R b).filter (fun p => p.1*p.2=m)
  have hd (p : ℕ × ℕ) (hp : p ∈ S) : p.1 ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hpos.ne'⟩
  have hq (p : ℕ × ℕ) (hp : p ∈ S) : m / p.1 = p.2 := by
    have hv := Nat.pos_of_mem_divisors (hd p hp)
    rw [← (mem_filter.mp hp).2, Nat.mul_div_cancel_left _ hv]
  have hi : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
    intro p hp q hq' he
    exact Prod.ext he ((hq p hp).symm.trans ((congrArg (fun v => m/v) he).trans (hq q hq')))
  calc
    divisorConvolution a b m = ∑ w ∈ S.image Prod.fst, a w * b (m/w) := by
      symm
      refine sum_subset (fun w hw => ?_) fun w hw hbad => ?_
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
        exact hd p hp
      by_contra hne
      have he := (Nat.mem_divisors.mp hw).1
      have hv := Nat.mul_div_cancel' he
      have h' : m/w ∣ m := ⟨w,by rw [mul_comm,hv]⟩
      apply hbad
      refine mem_image.mpr ⟨(w,m/w),mem_filter.mpr ⟨mem_product.mpr ⟨?_,?_⟩,hv⟩,rfl⟩
      · exact slice_dvd hm ho hcop he (left_ne_zero_of_mul hne)
      · exact slice_dvd hm ho hcop h' (right_ne_zero_of_mul hne)
    _ = _ := by
      rw [sum_image hi]
      exact sum_congr rfl fun p hp => by rw [hq p hp]

def WT (x : Block) := divisorConvolution x.W x.T
def TU (x : Block) := divisorConvolution x.T x.U
def us (x : Block) := slice x.L x.R x.WT
def rs (x : Block) := slice x.L x.R x.U
def ws (x : Block) := slice x.L x.R x.W
def ts (x : Block) := slice x.L x.R x.TU
def js (x : Block) := qBand x.L x.Q

variable {x : Block} {m u r w t : ℕ}

theorem split_left (hm : m ∈ r4Rs x.H x.R) :
    x.ell 1 m = ∑ p ∈ (x.us ×ˢ x.rs).filter (fun p => p.1*p.2=m),
      (x.WT p.1:ℂ)*x.U p.2 := by
  have h := mem_filter.mp (mem_filter.mp hm).1
  have he : x.ell 1 m = (divisorConvolution x.WT x.U m : ℂ) := by
    rw [x.coefficient _ hm,assoc x.W x.T x.U h.2.1.pos]; rfl
  have hc : divisorConvolution x.WT x.U m ≠ 0 → x.L.Coprime m := by
    intro hne
    exact x.units 1 m (by rw [he]; exact_mod_cast hne)
  rw [he,conv_slice (mem_Ico.mp h.1).2 h.2.1 hc,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

theorem split_right (hm : m ∈ r4Rs x.H x.R) :
    x.ell 1 m = ∑ p ∈ (x.ws ×ˢ x.ts).filter (fun p => p.1*p.2=m),
      (x.W p.1:ℂ)*x.TU p.2 := by
  have h := mem_filter.mp (mem_filter.mp hm).1
  have he : x.ell 1 m = (divisorConvolution x.W x.TU m : ℂ) := x.coefficient _ hm
  have hc : divisorConvolution x.W x.TU m ≠ 0 → x.L.Coprime m := by
    intro hne
    exact x.units 1 m (by rw [he]; exact_mod_cast hne)
  rw [he,conv_slice (mem_Ico.mp h.1).2 h.2.1 hc,Complex.ofReal_sum]
  exact sum_congr rfl fun _ _ => Complex.ofReal_mul _ _

theorem ur_band (hu : u ∈ x.us) (hr : r ∈ x.rs) :
    u*r ∈ r4Rs x.H x.R ↔ x.R ≤ u*r ∧ u*r < 2*x.R := by
  obtain ⟨i,j,hi,hj,rfl⟩ := pair_nonzero (mem_filter.mp hu).2.2.2.2
  have h := (x.prim _ _ _ hi hj (mem_filter.mp hr).2.2.2.2).2
  rw [← mul_assoc] at h
  have ho := Nat.odd_mul.mpr ⟨(mem_filter.mp hu).2.2.1,(mem_filter.mp hr).2.2.1⟩
  simp only [r4Rs, r5_band_eq x.band, mem_filter, mem_Ico, h, ho, and_true]

theorem wt_band (hw : w ∈ x.ws) (ht : t ∈ x.ts) :
    w*t ∈ r4Rs x.H x.R ↔ x.R ≤ w*t ∧ w*t < 2*x.R := by
  obtain ⟨i,j,hi,hj,rfl⟩ := pair_nonzero (mem_filter.mp ht).2.2.2.2
  have h := (x.prim _ _ _ (mem_filter.mp hw).2.2.2.2 hi hj).2
  have ho := Nat.odd_mul.mpr ⟨(mem_filter.mp hw).2.2.1,(mem_filter.mp ht).2.2.1⟩
  simp only [r4Rs, r5_band_eq x.band, mem_filter, mem_Ico, h, ho, and_true]


theorem slice_info {L R n : ℕ} {a : ℕ → ℝ} (hn : n ∈ slice L R a) :
    n < 2*R ∧ Odd n ∧ L.Coprime n ∧ a n ≠ 0 := (mem_filter.mp hn).2

theorem pair_box {V W m : ℕ} {a b : ℕ → ℝ} (ha : InBox V a) (hb : InBox W b)
    (h : divisorConvolution a b m ≠ 0) : V*W ≤ m ∧ m < 4*(V*W) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := pair_nonzero h
  have hx := ha _ hi
  have hy := hb _ hj
  exact ⟨Nat.mul_le_mul hx.1 hy.1, (Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2).trans_eq (by ring)⟩

theorem us_box (hu : u ∈ x.us) : x.X*x.Y ≤ u ∧ u < 4*(x.X*x.Y) :=
  pair_box x.boxW x.boxT (slice_info hu).2.2.2

theorem rs_box (hr : r ∈ x.rs) : x.Z ≤ r ∧ r < 2*x.Z :=
  x.boxU _ (slice_info hr).2.2.2

theorem ws_box (hw : w ∈ x.ws) : x.X ≤ w ∧ w < 2*x.X :=
  x.boxW _ (slice_info hw).2.2.2

theorem ts_box (ht : t ∈ x.ts) : x.Y*x.Z ≤ t ∧ t < 4*(x.Y*x.Z) :=
  pair_box x.boxT x.boxU (slice_info ht).2.2.2

end Block

end WangS7
end

/-!
The two physical rows share the original dyadic modulus band.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block

structure Outer where
  q : ℕ
  n : ℕ
  b : ℕ
  u : ℕ
  w : ℕ
  deriving DecidableEq

abbrev Point := Outer × (ℕ × ℕ)
abbrev Listed := R5JPoint × (ℕ × ℕ) × (ℕ × ℕ)

def left (x : Block) : Finset Outer :=
  ((x.js ×ˢ Ioc x.N (2*x.N) ×ˢ Ioc x.N (2*x.N) ×ˢ x.us ×ˢ x.ws).image
    (fun z => Outer.mk z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)).filter fun v =>
    v.q.Coprime x.e ∧ v.n.Coprime x.e ∧ v.b.Coprime x.e ∧
    v.u.Coprime x.e ∧ v.w.Coprime x.e ∧ v.n.Coprime (v.q*v.u) ∧ v.b.Coprime (v.q*v.w) ∧
    v.n % x.e = v.b % x.e ∧ v.n % v.q = v.b % v.q ∧ v.n.Coprime v.b ∧ v.u.Coprime v.w

def right (x : Block) : Finset (ℕ × ℕ) :=
  (x.rs ×ˢ x.ts).filter fun r =>
    r.1.Coprime x.e ∧ r.2.Coprime x.e ∧ r.1.Coprime r.2

def dom (x : Block) : Finset Point :=
  (x.left ×ˢ x.right).filter fun z =>
    (z.1.n*z.1.w).Coprime z.2.1 ∧ (z.1.b*z.1.u).Coprime z.2.2

def raw (x : Block) := (r5JPoints x.H x.N x.R 1 x.e x.js).filter fun z =>
  z.2.1.1 % z.1 = z.2.2.1 % z.1

def listed (x : Block) : Finset Listed :=
  (x.raw ×ˢ (x.us ×ˢ x.rs) ×ˢ (x.ws ×ˢ x.ts)).filter fun z =>
    z.2.1.1*z.2.1.2=z.1.2.1.2 ∧ z.2.2.1*z.2.2.2=z.1.2.2.2

def cut (x : Block) := x.dom.filter fun z =>
  (x.R ≤ z.1.u*z.2.1 ∧ z.1.u*z.2.1 < 2*x.R) ∧ (x.R ≤ z.1.w*z.2.2 ∧ z.1.w*z.2.2 < 2*x.R)

def encode (z : Point) : Listed :=
  ((z.1.q,(z.1.n,z.1.u*z.2.1),(z.1.b,z.1.w*z.2.2)),(z.1.u,z.2.1),(z.1.w,z.2.2))

def decode (z : Listed) : Point :=
  (⟨z.1.1,z.1.2.1.1,z.1.2.2.1,z.2.1.1,z.2.2.1⟩,z.2.1.2,z.2.2.2)

variable {x : Block} {v : Outer} {p : ℕ × ℕ}

theorem left_iff :
    v ∈ x.left ↔
    (v.q ∈ x.js ∧ v.n ∈ Ioc x.N (2*x.N) ∧ v.b ∈ Ioc x.N (2*x.N) ∧ v.u ∈ x.us ∧ v.w ∈ x.ws) ∧
    v.q.Coprime x.e ∧ v.n.Coprime x.e ∧ v.b.Coprime x.e ∧
    v.u.Coprime x.e ∧ v.w.Coprime x.e ∧ v.n.Coprime (v.q*v.u) ∧ v.b.Coprime (v.q*v.w) ∧
    v.n % x.e = v.b % x.e ∧ v.n % v.q = v.b % v.q ∧ v.n.Coprime v.b ∧ v.u.Coprime v.w := by
  cases v
  simp [left]

theorem right_iff :
    p ∈ x.right ↔ (p.1 ∈ x.rs ∧ p.2 ∈ x.ts) ∧
    p.1.Coprime x.e ∧ p.2.Coprime x.e ∧ p.1.Coprime p.2 := by
  simp only [right,mem_filter,mem_product]

theorem dom_iff :
    (v,p) ∈ x.dom ↔ (v ∈ x.left ∧ p ∈ x.right) ∧
    (v.n*v.w).Coprime p.1 ∧ (v.b*v.u).Coprime p.2 := by
  simp only [dom,mem_filter,mem_product]

theorem enc_cut (z : Point) : encode z ∈ x.listed ↔ z ∈ x.cut := by
  rcases z with ⟨⟨q,n,b,u,w⟩,r,t⟩
  by_cases hu : u ∈ x.us
  swap
  · simp [listed,encode,cut,dom,left_iff,hu]
  by_cases hr : r ∈ x.rs
  swap
  · simp [listed,encode,cut,dom,right_iff,hr]
  by_cases hw : w ∈ x.ws
  swap
  · simp [listed,encode,cut,dom,left_iff,hw]
  by_cases ht : t ∈ x.ts
  swap
  · simp [listed,encode,cut,dom,right_iff,ht]
  have h₁ := ur_band hu hr
  have h₂ := wt_band hw ht
  simp only [listed,encode,raw,r5JPoints,cut,dom,left_iff,right_iff,hu,hr,hw,ht,
    r4ZeroCoords,r5IsGood,mem_product,mem_filter,h₁,h₂,mul_one,Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_right,Nat.coprime_comm (m := r) (n := w)]
  tauto

theorem decode_encode (z : Point) : decode (encode z) = z := by
  rcases z with ⟨⟨q,n,b,u,w⟩,r,t⟩
  rfl

theorem encode_decode {z : Listed} (hz : z ∈ x.listed) : encode (decode z) = z := by
  rcases z with ⟨⟨q,⟨n,m⟩,⟨b,j⟩⟩,⟨u,r⟩,⟨w,t⟩⟩
  have h : u*r = m ∧ w*t = j := (mem_filter.mp hz).2
  obtain ⟨rfl,rfl⟩ := h
  rfl

end Block

end WangS7
end

/-!
Signed shifts of the two short variables.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block

def Outer.f (v : Outer) (e : ℕ) := ((v.n:ℤ)-v.b).natAbs / (v.q*e)
def Outer.σ (v : Outer) : ℤ := if v.n < v.b then -1 else 1

theorem Outer.σ_sign (v : Outer) : v.σ = 1 ∨ v.σ = -1 := by
  unfold Outer.σ
  split <;> simp

variable {x : Block} {v : Outer}

theorem shift_mul (hv : v ∈ x.left) :
    v.q*x.e*v.f x.e = ((v.n:ℤ)-v.b).natAbs := by
  obtain ⟨_,hqe,_,_,_,_,_,_,he,hq,_⟩ := left_iff.mp hv
  have hm : v.n ≡ v.b [MOD v.q*x.e] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hqe).mp ⟨hq,he⟩
  exact Nat.mul_div_cancel' (r5_shift_dvd hm)

theorem shift_eq (hv : v ∈ x.left) :
    (v.n:ℤ) = v.b + v.σ * x.e * v.f x.e * v.q := by
  have hz : (v.n:ℤ)-v.b = v.σ * (((v.n:ℤ)-v.b).natAbs:ℤ) := by
    unfold Outer.σ
    split <;> simp only [one_mul,neg_one_mul] <;> omega
  rw [← shift_mul hv] at hz
  push_cast at hz
  linarith only [hz]

theorem shift_lt (hv : v ∈ x.left) : v.q*x.e*v.f x.e < x.N := by
  obtain ⟨⟨_,hn,hb,_⟩,_⟩ := left_iff.mp hv
  have := mem_Ioc.mp hn
  have := mem_Ioc.mp hb
  rw [shift_mul hv]
  omega

theorem shift_pos (hv : v ∈ x.left) : 0 < v.f x.e := by
  obtain ⟨⟨_,hn,_⟩,_,_,_,_,_,_,_,_,_,hnb,_⟩ := left_iff.mp hv
  have h := shift_eq hv
  have hn' := mem_Ioc.mp hn
  have ht := shift_lt hv
  by_contra! hz
  rw [show v.f x.e = 0 by omega,Nat.cast_zero,mul_zero,zero_mul,add_zero] at h
  have he := hnb.gcd_eq_one
  rw [show v.n = v.b by omega,Nat.gcd_self] at he
  omega

theorem shift_bound (hv : v ∈ x.left) :
    x.Q*x.e*v.f x.e < x.N :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (mem_Ico.mp (mem_filter.mp (mem_filter.mp (left_iff.mp hv).1.1).1).1).1)) (shift_lt hv)

end Block

end WangS7
end

/-!
Exact factorization of the admissible correlation sum before estimating it.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block

def base (x : Block) (z : R5JPoint) : ℂ :=
  ((x.A z.2.1.1:ℂ) / (z.2.1.2:ℂ)) * star ((x.A z.2.2.1:ℂ) / (z.2.2.2:ℂ)) *
    r5JJ x.L x.M z.1 z.2.1 z.2.2

def value (x : Block) (z : Listed) :=
  x.base z.1 * ((x.WT z.2.1.1:ℂ)*x.U z.2.1.2) *
    star ((x.W z.2.2.1:ℂ)*x.TU z.2.2.2)

def item (x : Block) (z : Point) := x.value (encode z)

variable {x : Block}

theorem incompatible {L M q n b i j : ℕ} (hq : Nat.Coprime L q) (hne : n % q ≠ b % q) :
    r5JJ L M q (n,i) (b,j) = 0 := by
  rw [r5JJ,ite_eq_right hne,sub_zero]
  refine sum_eq_zero fun m _ => ?_
  by_cases hn : m*n % (q*i) = L % (q*i)
  · have hb : m*b % (q*j) ≠ L % (q*j) :=
      fun h => hne (r5_sharp_compatible (m:=m) (r:=i) (r':=j) hq hn h)
    simp [r5S,hb]
  · simp [r5S,hn]

theorem base_expand {z : R5JPoint} (hz : z ∈ x.raw) :
    r5JTerm x.L x.M 1 x.A x.ell z =
      ∑ ur ∈ x.us ×ˢ x.rs, ∑ wt ∈ x.ws ×ˢ x.ts,
        if ur.1*ur.2=z.2.1.2 ∧ wt.1*wt.2=z.2.2.2 then x.value (z,ur,wt) else 0 := by
  have hr := (mem_product.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hz).1).1).2)
  have h₁ := (mem_product.mp hr.1).2
  have h₂ := (mem_product.mp hr.2).2
  have hc : r5JTerm x.L x.M 1 x.A x.ell z =
      x.base z * x.ell 1 z.2.1.2 * star (x.ell 1 z.2.2.2) := by
    simp only [r5JTerm,base,r4ZeroTerm,mul_one,star_div₀,star_mul]
    ring
  rw [hc,split_left h₁,split_right h₂,mul_sum,sum_mul,sum_filter,star_sum]
  refine sum_congr rfl fun ur _ => ?_
  by_cases he : ur.1*ur.2 = z.2.1.2
  · rw [ite_eq_left he,mul_sum,sum_filter]
    simp only [value,he,true_and]
  · simp [he]

theorem reindex (x : Block) :
    (∑ q ∈ x.js, r5Pairs x.H x.N x.R q 1 x.e x.A x.ell (r5GoodJJ x.L x.M (q*1))) =
    ∑ z ∈ x.cut, x.item z := by
  rw [move_pairs_JJ]
  calc
    _ = ∑ z ∈ x.raw, r5JTerm x.L x.M 1 x.A x.ell z := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro z hz hn
      have hq := (mem_filter.mp (mem_product.mp (mem_filter.mp hz).1).1).2
      have hne : z.2.1.1 % z.1 ≠ z.2.2.1 % z.1 := fun he => hn (mem_filter.mpr ⟨hz,he⟩)
      rw [r5JTerm,mul_one,incompatible hq hne,mul_zero]
    _ = ∑ z ∈ x.listed, x.value z := by
      rw [listed,sum_filter,sum_product]
      refine sum_congr rfl fun z hz => ?_
      rw [sum_product]
      exact base_expand hz
    _ = ∑ z ∈ x.cut, x.item z := by
      apply sum_bij' (fun z _ => decode z) (fun z _ => encode z)
      · exact fun z hz => (enc_cut _).mp (by rwa [encode_decode hz])
      · exact fun z hz => (enc_cut _).mpr hz
      · exact fun z hz => encode_decode hz
      · exact fun z _ => decode_encode z
      · intro z hz
        rw [item,encode_decode hz]

end Block

end WangS7
end

/-!
An absolute bound for the sum of smoothed correlation terms.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block


structure Positive (x : Block) : Prop where
  M : 0 < x.M
  N : 0 < x.N
  Q : 0 < x.Q
  X : 0 < x.X
  Y : 0 < x.Y
  Z : 0 < x.Z


def fee (H M N Q : ℕ) : ℝ :=
  ((M:ℝ)*(N:ℝ)^2/Q) * (H:ℝ)^(-5/1000000+37*r6ι:ℝ)

theorem fee_nn (H M N Q : ℕ) : 0 ≤ fee H M N Q := by
  unfold fee
  positivity

structure Ready (shape : Shape) (j P k : ℕ) (x : Block) : Prop where
  large : x.H = 2^k
  even : Even x.L
  lo : x.H ≤ 2*x.L
  hi : x.L ≤ x.H
  pos : x.Positive
  physical : ∃ B, R4Physical x.H P x.M x.N B x.A
  units : ShortUnits x.L x.A
  scale : Scale x.H (r4X x.H x.N) x.Q 1 x.R
  lambda : R4Lambda j 1 x.R x.H x.ell
  aux : x.e ∈ r4Aux x.H x.N
  lead : x.X*(x.Y*x.Z) ≤ 2*x.R
  cover : x.R ≤ 8*x.X*(x.Y*x.Z)
  plan : ∃ α, FourPlan shape x.H j (Real.log x.N / Real.log x.H) α x.W x.T x.U ∧
    ∃ q, α q ≠ 0 ∧ x.Q ≤ q ∧ q < 2*x.Q
  active : x.cut.Nonempty

end Block

def SquareTest (shape : Shape) : Prop := ∀ j P : ℕ,
  ∀ᶠ k : ℕ in atTop, ∀ x : Block, Block.Ready shape j P k x →
    ‖∑ z ∈ x.cut, x.item z‖ ≤ Block.fee x.H x.M x.N x.Q

end WangS7
end

end

section

/-!
Four real weights under one product cutoff.
Based on the Wang S4 distribution argument, using the modules
APCommonDefs of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Four

private theorem complex_test {ι : Type*} (S : Finset ι) (z : ι → ℂ)
    (x : ι → ℕ) {C : ℝ}
    (h : ∀ f : ℕ → ℝ, (∀ n, |f n| ≤ 1) → ‖∑ i ∈ S, z i * (f (x i) : ℂ)‖ ≤ C)
    (g : ℕ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) : ‖∑ i ∈ S, z i * g (x i)‖ ≤ 2*C := by
  have a := h (fun n => (g n).re) fun n => (Complex.abs_re_le_norm _).trans (hg n)
  have b := h (fun n => (g n).im) fun n => (Complex.abs_im_le_norm _).trans (hg n)
  have eq : (∑ i ∈ S, z i * g (x i)) =
      (∑ i ∈ S, z i * ((g (x i)).re : ℂ)) +
      (∑ i ∈ S, z i * ((g (x i)).im : ℂ)) * Complex.I := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,← mul_add,Complex.re_add_im]
  rw [eq,two_mul]
  exact (norm_add_le _ _).trans (add_le_add a (by rw [norm_mul,Complex.norm_I,mul_one]; exact b))


theorem of_real {ι : Type*} (S : Finset ι) (z : ι → ℝ) (x y t u : ι → ℕ) {C : ℝ}
    (h : ∀ f g a b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) →
      (∀ n, |a n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ S, z i * f (x i) * g (y i) * a (t i) * b (u i)| ≤ C) :
    ProductTestBound univ S (![x,y,t,u] : Fin 4 → ι → ℕ) (fun i => (z i : ℂ)) (16*C) := by
  intro φ hφ
  have h₀ := hφ 0 (mem_univ _)
  have h₁ := hφ 1 (mem_univ _)
  have h₂ := hφ 2 (mem_univ _)
  have h₃ := hφ 3 (mem_univ _)
  simp [Fin.prod_univ_four,← mul_assoc]
  rw [show 16*C=2*(2*(2*(2*C))) by ring]
  apply complex_test S _ u _ (φ 3) h₃
  intro b hb
  have e : (∑ i ∈ S, (z i : ℂ)*φ 0 (x i)*φ 1 (y i)*φ 2 (t i)*(b (u i) : ℂ)) =
      ∑ i ∈ S, (z i : ℂ)*(b (u i) : ℂ)*φ 0 (x i)*φ 1 (y i)*φ 2 (t i) := by
    exact sum_congr rfl (by intros; ring)
  rw [e]
  apply complex_test S _ t _ (φ 2) h₂
  intro a ha
  have e' : (∑ i ∈ S, (z i : ℂ)*(b (u i) : ℂ)*φ 0 (x i)*φ 1 (y i)*(a (t i) : ℂ)) =
      ∑ i ∈ S, (z i : ℂ)*(b (u i) : ℂ)*(a (t i) : ℂ)*φ 0 (x i)*φ 1 (y i) := by
    exact sum_congr rfl (by intros; ring)
  rw [e']
  apply complex_test S _ y _ (φ 1) h₁
  intro g hg
  have e'' : (∑ i ∈ S, (z i : ℂ)*(b (u i) : ℂ)*(a (t i) : ℂ)*φ 0 (x i)*(g (y i) : ℂ)) =
      ∑ i ∈ S, (z i : ℂ)*(b (u i) : ℂ)*(a (t i) : ℂ)*(g (y i) : ℂ)*φ 0 (x i) := by
    exact sum_congr rfl (by intros; ring)
  rw [e'']
  apply complex_test S _ x _ (φ 0) h₀
  intro f hf
  have hcast : (∑ i ∈ S, (z i : ℂ)*(b (u i) : ℂ)*(a (t i) : ℂ)*(g (y i) : ℂ)*(f (x i) : ℂ)) =
      ((∑ i ∈ S, z i * f (x i) * g (y i) * a (t i) * b (u i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun _ _ => ?_
    simp only [Complex.ofReal_mul]
    ring
  rw [hcast,Complex.norm_real,Real.norm_eq_abs]
  exact h f g a b hf hg ha hb

def cost (T U : ℕ) : ℝ := (4 + 2 * Real.log (productCutoffModulus T 4 U)) * 16

theorem upper {ι : Type*} (S : Finset ι) (z : ι → ℝ) (x y t u : ι → ℕ)
    {C : ℝ} {T U : ℕ} (ht : 1 ≤ T) (htu : T ≤ U)
    (hs : ∀ i ∈ S, 0 < x i ∧ x i ≤ U ∧ 0 < y i ∧ y i ≤ U ∧ 0 < t i ∧ t i ≤ U ∧ 0 < u i ∧ u i ≤ U)
    (h : ∀ f g a b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) → (∀ n, |a n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ S, z i * f (x i) * g (y i) * a (t i) * b (u i)| ≤ C) :
    |∑ i ∈ S, z i * (if T < x i * (y i * (t i * u i)) then 1 else 0)| ≤ cost T U * C := by
  let m := productCutoffModulus T 4 U
  have hm : 0 < m := by unfold m productCutoffModulus; positivity
  let : NeZero m := ⟨hm.ne'⟩
  have hi : productCutoffIndex T (Fintype.card (Fin 4)) + 1 < m := by
    simpa only [Fintype.card_fin] using productCutoffIndex_lt_modulus (k := 4) ht htu
  let c : Fin 4 → ι → ℕ := ![x,y,t,u]
  have hz (i : ι) (h' : i ∈ S) (j : Fin 4) : 0 < c j i := by
    obtain ⟨ha,_,hb,_,hd,_,he,_⟩ := hs i h'
    fin_cases j <;> simp [c,ha,hb,hd,he]
  have hu (i : ι) (h' : i ∈ S) (j : Fin 4) : c j i ≤ U := by
    obtain ⟨_,ha,_,hb,_,hd,_,he⟩ := hs i h'
    fin_cases j <;> simp [c,ha,hb,hd,he]
  have h₁ := of_real S z x y t u h
  have h₂ := h₁.restrict_product_le (fun _ => id) ht hi hz
    (fun i h' => sum_productCutoffCoordinate_lt_modulus T U (fun j => c j i) (hu i h'))
  have plain : |∑ i ∈ S, z i| ≤ C := by simpa using h 1 1 1 1 (by simp) (by simp) (by simp) (by simp)
  have low : |∑ i ∈ S, z i * (if x i * (y i * (t i * u i)) ≤ T then 1 else 0)| ≤
      (3 + 2 * Real.log m) * (16*C) := by
    have h₃ := h₂ (fun _ _ => 1) (by simp)
    rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sum]
    simpa [Fin.prod_univ_four,mul_assoc,Complex.ofReal_mul, apply_ite Complex.ofReal] using h₃
  have eq : (∑ i ∈ S, z i * (if T < x i * (y i * (t i * u i)) then 1 else 0)) =
      (∑ i ∈ S, z i) - ∑ i ∈ S, z i * (if x i * (y i * (t i * u i)) ≤ T then 1 else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hd : x i * (y i * (t i * u i)) ≤ T
    · simp [hd,not_lt_of_ge hd]
    · simp [hd,lt_of_not_ge hd]
  rw [eq]
  refine (abs_sub _ _).trans ((add_le_add plain low).trans ?_)
  have hC := (abs_nonneg _).trans plain
  change C + (3 + 2 * Real.log m) * (16*C) ≤ (4 + 2 * Real.log m) * 16 * C
  linarith


theorem hbMax_le (k : ℕ) : hbMax k ≤ 2^k := by
  have hH : (1:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ (by decide : (1:ℕ) ≤ 2)
  have he := Real.rpow_le_rpow_of_exponent_le hH (by norm_num : (58305/100000:ℝ) ≤ 1)
  rw [Real.rpow_one] at he
  exact (Nat.floor_mono he).trans_eq (Nat.floor_natCast _)

theorem cost_le (k : ℕ) : cost (hbT k) (hbMax k) ≤ 400*(1+(k:ℝ)) := by
  let m := productCutoffModulus (hbT k) 4 (hbMax k)
  have hm : 0 < m := by unfold m productCutoffModulus; positivity
  have hi : 1 ≤ 2^k := one_le_pow₀ (by decide)
  have hu : m ≤ 2^(8+2*k) := by
    refine (productCutoffModulus_le (r7_modulus_ranges k).2.1).trans ?_
    have hd : hbMax k + 1 ≤ 2 * 2^k := by have := hbMax_le k; omega
    calc
      _ ≤ (2 * (4 + 1) ^ 2 + 2) * (2 * 2^k)^2 := by gcongr
      _ = 208 * (2^k)^2 := by ring
      _ ≤ 2^(8+2*k) := by rw [pow_add,mul_comm 2 k,pow_mul]; gcongr; norm_num
  have hl := Real.log_le_log (Nat.cast_pos.mpr hm : 0 < (m:ℝ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  have h₂ := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (8+2*k))
  push_cast at hl h₃
  change (4+2*Real.log m)*16 ≤ _
  linarith [Nat.cast_nonneg (α:=ℝ) k]

end Four

end WangS7
end

/-!
Expand the two divisor convolutions before imposing the product cutoff.
Based on the Wang S4 distribution argument, using the modules
APCommonDefs of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Four

abbrev Index := Σ _ : ℕ × ℕ, Σ _ : ℕ, ℕ

def indices (k : ℕ) : Finset Index :=
  (r7Pairs k).sigma fun p => p.2.divisors.sigma fun a => (p.2/a).divisors

def z (α W T U G : ℕ → ℝ) (i : Index) :=
  α i.1.1 * (W i.2.1 * (T i.2.2 * U (i.1.2/i.2.1/i.2.2))) * G (i.1.1*i.1.2)

theorem pair_range {k : ℕ} {p : ℕ × ℕ} (hp : p ∈ r7Pairs k) :
    (0 < p.1 ∧ p.1 ≤ hbMax k) ∧ 0 < p.2 ∧ p.2 ≤ hbMax k := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1
  exact ⟨mem_Ioc.mp ha,mem_Ioc.mp hb⟩

theorem pair_filter (k : ℕ) :
    (((Ioc 0 (hbMax k)).product (Ioc 0 (hbMax k))).filter
      (fun p => p.1 * p.2 ∈ oddInterval (hbT k) (hbMax k))) =
    (r7Pairs k).filter (fun p => hbT k < p.1*p.2) := by
  ext p
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨hr,ho⟩ := mem_filter.mp hb
    obtain ⟨ht,hu⟩ := mem_Ioc.mp hr
    exact mem_filter.mpr ⟨r7_all_required _ _
      (mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.zero_lt_of_lt ht,hu⟩,ho⟩⟩) ht,ht⟩
  · intro h
    obtain ⟨hp,ht⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨hr,ho⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht,(mem_Ioc.mp hr).2⟩,ho⟩⟩

theorem index_range {k : ℕ} {i : Index} (hi : i ∈ indices k) :
    0 < i.1.1 ∧ i.1.1 ≤ hbMax k ∧ 0 < i.2.1 ∧ i.2.1 ≤ hbMax k ∧
    0 < i.2.2 ∧ i.2.2 ≤ hbMax k ∧ 0 < i.1.2/i.2.1/i.2.2 ∧ i.1.2/i.2.1/i.2.2 ≤ hbMax k := by
  obtain ⟨hp,hd⟩ := mem_sigma.mp hi
  obtain ⟨ha,hb⟩ := mem_sigma.mp hd
  obtain ⟨⟨hq,hq'⟩,hr,hr'⟩ := pair_range hp
  have h₁ := Nat.le_of_dvd hr (Nat.dvd_of_mem_divisors ha)
  have h₂ := Nat.div_pos h₁ (Nat.pos_of_mem_divisors ha)
  have h₃ := (Nat.div_le_self i.1.2 i.2.1).trans hr'
  have h₄ := Nat.le_of_dvd h₂ (Nat.dvd_of_mem_divisors hb)
  exact ⟨hq,hq',Nat.pos_of_mem_divisors ha,h₁.trans hr',Nat.pos_of_mem_divisors hb,
    h₄.trans h₃,Nat.div_pos h₄ (Nat.pos_of_mem_divisors hb),(Nat.div_le_self _ _).trans h₃⟩

theorem sliced (k : ℕ) (α W T U G : ℕ → ℝ) :
    weightedError (r7Above (49999/100000) k)
      (divisorConvolution α (conv3 W T U)) G =
    ∑ i ∈ indices k, z α W T U G i *
      (if hbT k < i.1.1 * (i.2.1 * (i.2.2 * (i.1.2/i.2.1/i.2.2))) then 1 else 0) := by
  change weightedError (oddInterval (hbT k) (hbMax k)) _ _ = _
  rw [weightedError_convolution_pairs,pair_filter,sum_filter,indices,sum_sigma]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_sigma]
  by_cases ht : hbT k < p.1*p.2
  · rw [ite_eq_left ht,conv3,divisorConvolution,mul_sum,sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [divisorConvolution,mul_sum,mul_sum,sum_mul]
    refine sum_congr rfl fun b hb => ?_
    simp only [z,Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha),ite_eq_left ht,mul_one]
  · rw [ite_eq_right ht]
    symm
    refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
    simp [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hb),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha),ht]

theorem quad_upper (k : ℕ) (α W T U G : ℕ → ℝ) {C : ℝ}
    (h : ∀ f g a b : ℕ → ℝ, (∀ n, |f n| ≤ 1) → (∀ n, |g n| ≤ 1) →
      (∀ n, |a n| ≤ 1) → (∀ n, |b n| ≤ 1) →
      |∑ i ∈ indices k, z α W T U G i * f i.1.1 * g i.2.1 * a i.2.2 * b (i.1.2/i.2.1/i.2.2)| ≤ C) :
    |weightedError (r7Above (49999/100000) k)
      (divisorConvolution α (conv3 W T U)) G| ≤ cost (hbT k) (hbMax k) * C := by
  rw [sliced]
  obtain ⟨ht,hu,_⟩ := r7_modulus_ranges k
  exact upper (indices k) _ (fun i => i.1.1) (fun i => i.2.1) (fun i => i.2.2)
    (fun i => i.1.2/i.2.1/i.2.2) ht hu (fun _ hi => index_range hi) h

end Four

end WangS7
end

/-!
Decompose each right-hand weight into independent dyadic pieces.
Based on the Wang S4 distribution argument, using the modules
APCommonDefs of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

namespace Four

def part (W g : ℕ → ℝ) (i n : ℕ) : ℝ :=
  if 0 < n ∧ Nat.log 2 n = i then W n * g n else 0

def left (α f : ℕ → ℝ) (n : ℕ) : ℝ := if 0 < n then α n * f n else 0

variable {H k i j n A B J K : ℕ} {W T α β g b f : ℕ → ℝ} {ν : ℝ}

theorem split_pos (h : part W g i n ≠ 0) : W n ≠ 0 ∧ 0 < n ∧ Nat.log 2 n = i := by
  unfold part at h
  split at h
  · exact ⟨left_ne_zero_of_mul h,by assumption⟩
  · contradiction

theorem part_box : InBox (2^i) (part W g i) := by
  intro n hn
  obtain ⟨_,hn',rfl⟩ := split_pos hn
  exact (r4_dyad_range hn').2

theorem part_sum (hn : 0 < n) (hu : n ≤ 2^k) :
    (∑ i ∈ range (k+1), part W g i n) = W n * g n := by
  have hl : Nat.log 2 n ≤ k := by
    simpa only [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) hu
  simp [part, hn, hl]

theorem up_tau (h : J ≤ K) (hn : 0 < n) :
    (n.divisors.card : ℝ)^J ≤ (n.divisors.card : ℝ)^K := by
  have : 1 ≤ n.divisors.card := card_pos.mpr ⟨n,Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩⟩
  exact pow_le_pow_right₀ (by exact_mod_cast this) h

theorem part_size (hj : J ≤ K) (hw : |W n| ≤ (n.divisors.card : ℝ)^J)
    (hg : |g n| ≤ 1) : |part W g i n| ≤ (n.divisors.card : ℝ)^K := by
  unfold part
  split
  · rename_i h
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hg).trans (hw.trans (up_tau hj h.1))
  · rw [abs_zero]; positivity

theorem left_size (hj : J ≤ K) (ha : |α n| ≤ (n.divisors.card : ℝ)^J)
    (hf : |f n| ≤ 1) : |left α f n| ≤ (n.divisors.card : ℝ)^K := by
  unfold left
  split
  · rename_i h
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans (ha.trans (up_tau hj h))
  · rw [abs_zero]; positivity

theorem conv_size (hj : J+J+1 ≤ K)
    (hwt : ∀ d, |W d| ≤ (d.divisors.card : ℝ)^J ∧ |T d| ≤ (d.divisors.card : ℝ)^J) :
    |divisorConvolution W T n| ≤ (n.divisors.card : ℝ)^K := by
  by_cases hn : n = 0
  · subst n
    rw [divisorConvolution,Nat.divisors_zero,sum_empty,abs_zero]
    positivity
  have hm {d : ℕ} (hd : d ∣ n) : (d.divisors.card:ℝ)^J ≤ (n.divisors.card:ℝ)^J :=
    pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hn hd)) _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ n.divisors, ((n.divisors.card:ℝ)^J * (n.divisors.card:ℝ)^J) := by
      refine sum_le_sum fun d hd => ?_
      rw [abs_mul]
      exact mul_le_mul ((hwt d).1.trans (hm (Nat.dvd_of_mem_divisors hd)))
        ((hwt _).2.trans (hm (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))))
        (abs_nonneg _) (by positivity)
    _ = (n.divisors.card:ℝ)^(J+J+1) := by
      rw [sum_const,nsmul_eq_mul,pow_succ,pow_add,mul_comm]
    _ ≤ _ := up_tau hj (Nat.pos_of_ne_zero hn)


variable {shape : Shape} {U a : ℕ → ℝ} {l : ℕ}

theorem left_shrinks : Shrinks (left α f) α := by
  intro n hn he
  simp [left,he] at hn

theorem part_shrinks : Shrinks (part W g i) W := fun _ h => (split_pos h).1

theorem weighted_plan (hs : Stable shape) (hj : J ≤ K)
    (h : FourPlan shape H J ν α W T U)
    (hg : ∀ n, |g n| ≤ 1) (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    FourPlan shape H K ν (left α f) (part W g i) (part T a j) (part U b l) := by
  refine ⟨hs h.shape_ok left_shrinks part_shrinks part_shrinks part_shrinks,?_,?_⟩
  · exact fun n => ⟨part_size hj (h.size n).1 (hg n),part_size hj (h.size n).2.1 (ha n),
      part_size hj (h.size n).2.2 (hb n)⟩
  · exact fun x y z hx hy hz =>
      h.support x y z (split_pos hx).1 (split_pos hy).1 (split_pos hz).1

theorem conv3_size (hj : J+J+1+(J+J+1)+1 ≤ K)
    (h : FourPlan shape H J ν α W T U) (hw : W 0 = 0) (n : ℕ) :
    |conv3 W T U n| ≤ (n.divisors.card : ℝ)^K := by
  refine conv_size hj (fun d => ⟨?_,conv_size le_rfl (fun e => (h.size e).2)⟩)
  by_cases hd : d = 0
  · subst d
    rw [hw,abs_zero]
    positivity
  exact (h.size d).1.trans (up_tau (by omega) (Nat.pos_of_ne_zero hd))

theorem clean (h : FourPlan shape (2^k) J ν α W T U) :
    r3SmallBeta (2^k) (conv3 W T U) = conv3 W T U := by
  funext n
  unfold r3SmallBeta
  by_cases hn : conv3 W T U n = 0
  · rw [hn,zero_mul]
  have hs := (h.right hn).1
  have hu : (1:ℝ) ≤ r3Y (2^k) :=
    Real.one_le_rpow (by exact_mod_cast one_le_pow₀ (by decide : (1:ℕ) ≤ 2)) (by norm_num)
  rw [r3_small_mass _ hs.1,hs.factor.1,Nat.cast_one,ite_eq_left hu,mul_one]

theorem factor_parts (hs : Stable shape) (hj : J+J+1+(J+J+1)+1 ≤ K)
    (h : FourPlan shape (2^k) J ν α W T U) (hα : APFactor J k ν α β)
    (hf : ∀ n, |f n| ≤ 1) (hg : ∀ n, |g n| ≤ 1) (ha : ∀ n, |a n| ≤ 1) (hb : ∀ n, |b n| ≤ 1) :
    let γ := conv3 (part W g i) (part T a j) (part U b l)
    APFactor K k ν (left α f) γ ∧ Available (BoxOptions shape) (2^k) K ν (left α f) γ ∧
      r3SmallBeta (2^k) γ = γ := by
  have hj' : J ≤ K := by omega
  have h₀ := weighted_plan (shape := shape) (i := i) (j := j) (l := l) (f := f) hs le_rfl h hg ha hb
  have h₁ := weighted_plan (shape := shape) (i := i) (j := j) (l := l) (f := f) hs hj' h hg ha hb
  have hpos : ∀ n, left α f n ≠ 0 → 0 < n := by
    intro n hn
    exact Nat.pos_of_ne_zero (by intro he; simp [left,he] at hn)
  refine ⟨⟨fun n => ⟨left_size hj' (hα.1 n).1 (hf n),conv3_size hj h₀ ?_ n⟩,?_⟩,
    h₁.available hs hpos (by positivity) (by positivity) (by positivity) part_box part_box part_box,
    clean h₀⟩
  · simp [part]
  · intro n
    constructor
    · intro hn
      simp [left,(hα.2 n).1 hn]
    · intro hn
      by_contra hne
      exact not_lt_of_ge (Nat.le_floor (h₀.right hne).2) hn

end Four

end WangS7
end

/-!
From four independent factors to the moving-residue test.
Based on the Wang S4 distribution argument, using the modules
APCommonDefs of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Four

def block (k : ℕ) (α W T U G f g a b : ℕ → ℝ) (i j l : ℕ) : ℝ :=
  ∑ p ∈ r7Pairs k, left α f p.1 *
    conv3 (part W g i) (part T a j) (part U b l) p.2 * G (p.1*p.2)

theorem block_eq (k : ℕ) (α W T U G f g a b : ℕ → ℝ) :
    (∑ e ∈ indices k, z α W T U G e * f e.1.1 * g e.2.1 * a e.2.2 * b (e.1.2/e.2.1/e.2.2)) =
    ∑ i ∈ range (k+1), ∑ j ∈ range (k+1), ∑ l ∈ range (k+1), block k α W T U G f g a b i j l := by
  have eq (i j l : ℕ) : block k α W T U G f g a b i j l =
      ∑ e ∈ indices k, left α f e.1.1 * (part W g i e.2.1 *
        (part T a j e.2.2 * part U b l (e.1.2/e.2.1/e.2.2))) * G (e.1.1*e.1.2) := by
    rw [indices,sum_sigma]
    unfold block
    refine sum_congr rfl fun p _ => ?_
    rw [sum_sigma,conv3,divisorConvolution,mul_sum,sum_mul]
    refine sum_congr rfl fun d _ => ?_
    rw [divisorConvolution,mul_sum,mul_sum,sum_mul]
  simp_rw [eq,sum_comm (s := range (k+1)) (t := indices k)]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨hx,_,hy,hy',ht,ht',hu,hu'⟩ := index_range he
  simp only [← sum_mul,← mul_sum,part_sum hu (hu'.trans (hbMax_le k)),
    part_sum ht (ht'.trans (hbMax_le k)),
    part_sum hy (hy'.trans (hbMax_le k)),left,ite_eq_left hx,z]
  ring

def Test (shape : Shape) (K k : ℕ) (ν : ℝ) (G : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ α β : ℕ → ℝ, APFactor K k ν α β → Available (BoxOptions shape) (2^k) K ν α β →
    ‖hbTest (r7Pairs k) (r3S (2^k)) (r3T (2^k)) G α (r3SmallBeta (2^k) β) 1 1‖ ≤ C

theorem raw_factor {shape : Shape} {k J K : ℕ} {ν : ℝ} {α β G : ℕ → ℝ} {C : ℝ}
    (hs : Stable shape) (hj : J+J+1+(J+J+1)+1 ≤ K)
    (hα : APFactor J k ν α β) (hβ : FourChoice shape (2^k) J ν α β)
    (hc : 0 ≤ C) (htest : Test shape K k ν G C) :
    |weightedError (r7Above (49999/100000) k) (divisorConvolution α β) G| ≤
      400*(1+(k:ℝ))*((1+(k:ℝ))^3*C) := by
  obtain ⟨W,T,U,h,rfl⟩ := hβ
  refine (quad_upper k α W T U G ?_).trans
    (mul_le_mul_of_nonneg_right (cost_le k) (by positivity))
  intro f g a b hf hg ha hb
  rw [block_eq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range (k+1), ∑ _j ∈ range (k+1), ∑ _l ∈ range (k+1), C := by
      refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun j _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_))
      obtain ⟨hab,hbox,he⟩ := factor_parts (shape := shape) (i := i) (j := j) (l := l) hs hj h hα hf hg ha hb
      have hk := htest _ _ hab hbox
      rw [he] at hk
      simpa only [block,hbTest,Pi.one_apply,mul_one,← Complex.ofReal_sum,Complex.norm_real,
        Real.norm_eq_abs] using hk
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

end Four

theorem lift_of_stable {shape : Shape} (hs : Stable shape) :
    Lift (FourChoice shape) (BoxOptions shape) := by
  intro J
  refine ⟨4*J+5,by omega,?_⟩
  filter_upwards [eventually_ge_atTop 400] with k hk c h
  intro ν hν hν' G C hC ht
  obtain ⟨N,b,α,β,hb,hab,hc⟩ := h ν hν hν'
  refine (abs_weightedError_le_of_factorization (fun r hr => hc r hr)
    hb (by positivity) (fun i => Four.raw_factor (shape := shape) (K := 4*J+5) hs (by omega) (hab i).1
      (hab i).2 hC ht)).trans ?_
  have hk' : (400:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (1:ℝ) ≤ 1+k := by simp
  calc
    _ ≤ (1+(k:ℝ))^J * ((1+(k:ℝ)) * (1+k) * ((1+k)^3*C)) := by gcongr; linarith
    _ = (1+(k:ℝ))^(J+5) * C := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk₀ (by omega)) hC

end WangS7
end

end

section

/-!
Uniform small losses for all admissible physical parameters.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block

structure BridgeQuiet (j P a k H : ℕ) : Prop where
  large : R6Large H
  log : 1 ≤ Real.log H
  power : (Real.log H)^a ≤ (H:ℝ)^r6ι

theorem bridgeQuiet_eventual (j P a : ℕ) : ∀ᶠ k : ℕ in atTop, BridgeQuiet j P a k (2^k) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hn := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    hn.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1) (by norm_num) r6_ιpos)]
    with k hg hl ha
  exact ⟨hg,hl,by simpa only [Function.comp_apply,one_mul] using ha⟩

end Block
end WangS7
end

/-!
Payment of the auxiliary-modulus and divisor losses.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block

variable {H M N Q j P a k : ℕ}

theorem BridgeQuiet.aux (hq : BridgeQuiet j P a k H) (N : ℕ) :
    R6Up H (r4Aux H N).card (4/1000000+2*r6ι) := by
  let : R6Large H := hq.large
  have he : R6Up H (r4ZeroE H N) (4/1000000+r6ι) := by
    unfold r4ZeroE
    split
    · rw [Nat.cast_one]
      exact (r6_unit H).raise (by unfold r6ι; norm_num)
    · exact (((r6_exact H (4/1000000)).plus (r6_unit H) le_rfl (by norm_num))).of_le
        (Nat.cast_nonneg _) (Nat.ceil_lt_add_one (by positivity)).le
  exact (((r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times he).of_le
    (Nat.cast_nonneg _) (by exact_mod_cast r5_bad_aux_card H N)).raise (by linarith)

theorem BridgeQuiet.pay (hq : BridgeQuiet j P a k H) (M N Q : ℕ) (hQ : 0 < Q) :
    (r4Aux H N).card * fee H M N Q ≤ r4V0 H M N Q 1 a := by
  let : R6Large H := hq.large
  have hl : 0 < Real.log H := zero_lt_one.trans_le hq.log
  have hL : R6Up H ((Real.log H)^a) r6ι := ⟨by positivity,hq.power⟩
  have h := ((hq.aux N).times (r6_exact H (-5/1000000+37*r6ι))).times hL
  have hu := (h.raise (b:=0) (by unfold r6ι;norm_num)).le
  rw [Real.rpow_zero] at hu
  unfold r4V0 fee
  rw [Nat.cast_one,mul_one,le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (M:ℝ)*(N:ℝ)^2 by positivity)).trans_eq (mul_one _))
  field_simp

theorem zero_pairs {H L M N R d e q : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hz : ∀ r ∈ r4Rs H R, ell d r = 0) :
    r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d)) = 0 := by
  unfold r5Pairs
  refine sum_eq_zero fun x hx => ?_
  have h := hz x.2 (mem_product.mp (mem_filter.mp hx).1).2
  simp only [r4ZeroTerm,h,mul_zero,zero_div,zero_mul,ite_self,sum_const_zero]

theorem sum_reduction {H L M N Q D R : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (E : ℕ → ℕ → ℝ)
    (h : ∀ d ∈ dBand H L D, ∀ e ∈ r4Aux H N,
      ‖∑ q ∈ qBand L Q, r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))‖ ≤ E d e) :
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N, E d e := by
  let f (q d e : ℕ) := r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))
  have heq (q d : ℕ) : (∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), (f q d e).re) =
      ∑ e ∈ r4Aux H N, (f q d e).re := by
    rw [sum_filter]
    refine sum_congr rfl fun e he => ?_
    by_cases hm : (q*d).Coprime e
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      unfold f
      rw [r5_pairs_aux_zero hm,Complex.zero_re]
  change (∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D, ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
    (f q d e).re) ≤ _
  simp_rw [heq]
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [← Complex.re_sum]
  exact (Complex.re_le_norm _).trans (h d hd e he)

end Block

end WangS7
end

/-!
Reduce the large-modulus estimate to the rectangle estimate.
Based on the Wang S4 distribution argument, using the modules
MoveBranch of FouvryIwaniec1983GoldbachUpperBound34over9 and
Dyadic2kLitHighModulusGhClosure by logtrusoul (Apache-2.0).
-/

noncomputable section
namespace WangS7
open FIGold Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus


namespace Block

theorem one_of_band {H L d : ℕ} (h : d ∈ dBand H L 1) : d = 1 := by
  have := mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  omega

theorem single_fee {j P a k H L M N Q R : ℕ} {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    (hq : BridgeQuiet j P a k H) (hQ : 0 < Q)
    (h : ∀ d ∈ dBand H L 1, ∀ e ∈ r4Aux H N,
      ‖∑ q ∈ qBand L Q, r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))‖ ≤ fee H M N Q) :
    goodCost H L M N Q 1 R A ell ≤ r4V0 H M N Q 1 a := by
  have hc : (dBand H L 1).card ≤ 1 :=
    card_le_one.mpr fun _ ha _ hb => (one_of_band ha).trans (one_of_band hb).symm
  refine (sum_reduction (fun _ _ => fee H M N Q) h).trans (le_trans ?_ (hq.pay M N Q hQ))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) (fee_nn ..))
    (by exact_mod_cast hc)

end Block

theorem good_of_square {shape : Shape} (h : SquareTest shape) :
    AdaptedBound (BoxOptions shape) goodCost := by
  intro j P a
  filter_upwards [Block.bridgeQuiet_eventual j P a,h j P]
    with k hq hsolve H L hev hlo hhi M N B A hp hA Q D R hs _ ell hell hunit hbox
  obtain ⟨rfl,X,Y,Z,hX,hY,hZ,hhi',hlo',α,W,T,U,hplan,hw,ht,hu,hα,hcoeff⟩ := hbox
  refine Block.single_fee (H:=H) hq hs.qpos ?_
  intro d hd e he
  have hd' := (mem_filter.mp hd).1
  obtain rfl := Block.one_of_band hd
  by_cases hb : (r4Band R).Nonempty
  swap
  · have hz : ∀ r ∈ r4Rs H R, ell 1 r = 0 := fun r hr => (hb ⟨r,(mem_filter.mp hr).1⟩).elim
    rw [sum_eq_zero (fun _ _ => Block.zero_pairs hz),norm_zero]
    exact Block.fee_nn ..
  let x : Block := ⟨H,L,M,N,Q,R,e,X,Y,Z,A,ell,W,T,U,r4_aux_pos he,hb,hw,ht,hu,
    fun i j l hi hj hl => (hplan.support i j l hi hj hl).1,hunit,
    fun r hr => by rw [hcoeff _ hd' _ hr,ite_eq_left rfl]⟩
  change ‖∑ q ∈ x.js, r5Pairs x.H x.N x.R q 1 x.e x.A x.ell
    (r5GoodJJ x.L x.M (q*1))‖ ≤ Block.fee x.H x.M x.N x.Q
  rw [x.reindex]
  by_cases ha : x.cut.Nonempty
  · have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
    have hr : Block.Ready shape j P k x := ⟨rfl,hev,hlo,hhi,
      ⟨hn.trans_le hp.order,hn,hs.qpos,hX,hY,hZ⟩,⟨B,hp⟩,hA,hs,hell,he,
      hhi',hlo',⟨α,hplan,hα⟩,ha⟩
    exact hsolve x hr
  rw [not_nonempty_iff_eq_empty.mp ha,sum_empty,norm_zero]
  exact Block.fee_nn ..

end WangS7
end

end
