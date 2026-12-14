import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part011
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part013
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

/-! Divisor counting for the mixed reciprocal sums. The signed frequencies and
the divisor envelope are from Dyadic2kLitHighModulusGhClosure, Part 013. -/

noncomputable section
namespace WangS1.Phase
open Finset Goldbach.Dyadic2k.HighModulus

theorem signed_iff {B : ℕ} {h : ℤ} :
    h ∈ r3SignedFrequencies B ↔ h ≠ 0 ∧ h.natAbs ≤ B := by
  simp only [r3SignedFrequencies, mem_erase, mem_Icc]
  omega

theorem signed_mult {d B : ℕ} (hd : 0 < d) :
    ((r3SignedFrequencies B).filter fun h => d ∣ h.natAbs).card ≤ 2 * (B/d) := by
  rw [← r3_card_freq]
  have hq (h : ℤ) (hh : d ∣ h.natAbs) : h / (d:ℤ) * d = h :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr hh)
  refine card_le_card_of_injOn (fun h : ℤ => h / (d:ℤ)) ?_ ?_
  · intro h hh
    obtain ⟨hs,he⟩ := mem_filter.mp hh
    obtain ⟨hx,hB⟩ := signed_iff.mp hs
    refine signed_iff.mpr ⟨fun h0 => hx ((hq h he).symm.trans (by change h / (d:ℤ) = 0 at h0; rw [h0, zero_mul])),
      (Nat.le_div_iff_mul_le hd).mpr ?_⟩
    rw [← hq h he, Int.natAbs_mul, Int.natAbs_natCast] at hB
    exact hB
  · intro h hh j hj he
    exact (hq h (mem_filter.mp hh).2).symm.trans
      ((congrArg (fun x : ℤ => x * d) he).trans (hq j (mem_filter.mp hj).2))

theorem signed_progression {d B : ℕ} (hd : 0 < d) {S : Finset ℤ}
    (hS : S ⊆ r3SignedFrequencies B)
    (hmod : ∀ h ∈ S, ∀ j ∈ S, d ∣ (h-j).natAbs) :
    S.card ≤ 2*(2*B/d) + 1 := by
  obtain hs | ⟨j,hj⟩ := S.eq_empty_or_nonempty
  · simp [hs]
  let k : ℤ := ↑(2*B/d)
  have he : 2*(2*B/d)+1 = (Icc (-k) k).card := by
    rw [Int.card_Icc]
    unfold k
    omega
  rw [he]
  have hq (h : ℤ) (hh : h ∈ S) : (h-j) / (d:ℤ) * d = h-j :=
    Int.ediv_mul_cancel (Int.natCast_dvd.mpr (hmod h hh j hj))
  refine card_le_card_of_injOn (fun h : ℤ => (h-j) / (d:ℤ)) ?_ ?_
  · intro h hh
    have hb : (h-j).natAbs ≤ 2*B := by
      have h₁ := (signed_iff.mp (hS hh)).2
      have h₂ := (signed_iff.mp (hS hj)).2
      omega
    rw [← hq h hh, Int.natAbs_mul, Int.natAbs_natCast] at hb
    have := (Nat.le_div_iff_mul_le hd).mpr hb
    change (h-j)/(d:ℤ) ∈ Icc (-k) k
    apply mem_Icc.mpr
    unfold k
    omega
  · intro h hh i hi heq
    exact sub_left_inj.mp ((hq h hh).symm.trans
      ((congrArg (fun x : ℤ => x * d) heq).trans (hq i hi)))

theorem pos_mult {d B : ℕ} (hd : 0 < d) :
    ((Icc 1 B).filter fun h => d ∣ h).card ≤ B/d := by
  have hs : B/d = (Icc 1 (B/d)).card := by simp
  rw [hs]
  refine card_le_card_of_injOn (fun h : ℕ => h/d) ?_ ?_
  · intro i hi
    obtain ⟨hs,he⟩ := mem_filter.mp hi
    obtain ⟨hp,hb⟩ := mem_Icc.mp hs
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp he) hd, Nat.div_le_div_right hb⟩
  · intro h hh i hi heq
    exact (Nat.div_mul_cancel (mem_filter.mp hh).2).symm.trans
      ((congrArg (fun x : ℕ => x*d) heq).trans (Nat.div_mul_cancel (mem_filter.mp hi).2))

theorem gcd_sum {ι : Type*} {m X Y : ℕ} (hm : 0 < m) (hX : m ≤ X)
    (S : Finset ι) (a : ι → ℕ) (hY : ∀ d ∈ m.divisors, (S.filter fun i => d ∣ a i).card * d ≤ Y) :
    ∑ i ∈ S, m.gcd (a i) ≤ Y * r3Tau X := by
  calc
    _ ≤ ∑ i ∈ S, ∑ d ∈ m.divisors, if d ∣ a i then d else 0 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left m (a i), hm.ne'⟩,
          Nat.gcd_dvd_right m (a i)⟩)
    _ = ∑ d ∈ m.divisors, ∑ i ∈ S, if d ∣ a i then d else 0 := sum_comm
    _ ≤ ∑ _ ∈ m.divisors, Y := by
      refine sum_le_sum fun d hd => ?_
      rw [← sum_filter, sum_const, smul_eq_mul]
      exact hY d hd
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left Y (r3Tau_bound hm hX)

theorem gcd_avg {m X Y : ℕ} (hm : 0 < m) (hX : m ≤ X)
    {S : Finset ℕ} (hS : S ⊆ Icc 1 Y) :
    ∑ i ∈ S, (m.gcd i : ℝ) ≤ (Y:ℝ) * r3Tau X := by
  have h : ∑ i ∈ Icc 1 Y, m.gcd i ≤ Y * r3Tau X := by
    refine gcd_sum hm hX _ id fun d hd => ?_
    exact (Nat.mul_le_mul_right d (pos_mult (B := Y) (Nat.pos_of_mem_divisors hd))).trans
      (Nat.div_mul_le_self _ _)
  exact_mod_cast (sum_le_sum_of_subset (f := fun i => m.gcd i) hS).trans h

theorem gcd_signed {m X : ℕ} (hm : 0 < m) (hX : m ≤ X) (B : ℕ) :
    ∑ h ∈ r3SignedFrequencies B, (m.gcd h.natAbs : ℝ) ≤ 2 * (B:ℝ) * r3Tau X := by
  suffices h : ∑ h ∈ r3SignedFrequencies B, m.gcd h.natAbs ≤ 2 * B * r3Tau X by
    exact_mod_cast h
  refine gcd_sum hm hX _ Int.natAbs fun d hd => ?_
  refine (Nat.mul_le_mul_right d (signed_mult (B := B) (Nat.pos_of_mem_divisors hd))).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)

def linear (A C : ℕ) (h j : ℤ) := h * A - j * C

theorem dvd_linear_left {A C d : ℕ} {h j : ℤ} (hc : (d.gcd A).Coprime C)
    (hdiv : d ∣ (linear A C h j).natAbs) : d.gcd A ∣ j.natAbs := by
  apply hc.dvd_of_dvd_mul_right
  have hl : ((d.gcd A : ℕ) : ℤ) ∣ linear A C h j :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) hdiv)
  have hr : ((d.gcd A : ℕ) : ℤ) ∣ h * (A:ℤ) :=
    dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _
  have := Int.natCast_dvd.mp ((dvd_sub_right hr).mp hl)
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this

theorem dvd_linear_diff {A C d : ℕ} (hd : 0 < d) {h i j : ℤ}
    (hh : d ∣ (linear A C h j).natAbs) (hi : d ∣ (linear A C i j).natAbs) :
    (d / d.gcd A) ∣ (h-i).natAbs := by
  have he : linear A C h j - linear A C i j = (h-i)*A := by unfold linear; ring
  have hz := dvd_sub (Int.natCast_dvd.mpr hh) (Int.natCast_dvd.mpr hi)
  rw [he, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at hz
  have hg := Nat.gcd_pos_of_pos_left A hd
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_right hg
  rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d A), mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right d A)]
  exact hz

theorem linear_count {A C d : ℕ} (hd : 0 < d) (hc : (d.gcd A).Coprime C) (B : ℕ) :
    (((r3SignedFrequencies B) ×ˢ (r3SignedFrequencies B)).filter
      fun p => d ∣ (linear A C p.2 p.1).natAbs).card * d ≤ 2 * B * (4*B+d) := by
  let g := d.gcd A
  let m := d / g
  let S := r3SignedFrequencies B
  let K := fun j h => d ∣ (linear A C h j).natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d A)) hg
  have hdgm : g*m = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d A)
  have hm' : m ≤ d := Nat.div_le_self _ _
  have hrow (j : ℤ) : (S.filter (K j)).card ≤
      (if g ∣ j.natAbs then 2*(2*B/m)+1 else 0) := by
    by_cases hj : g ∣ j.natAbs
    · rw [ite_eq_left hj]
      exact signed_progression hm (filter_subset _ S) fun _ hh _ hi =>
        dvd_linear_diff hd (mem_filter.mp hh).2 (mem_filter.mp hi).2
    · rw [ite_eq_right hj, filter_eq_empty_iff.mpr (fun h _ he => hj (dvd_linear_left hc he)), card_empty]
  have hrow' : (((S ×ˢ S).filter fun p => K p.1 p.2).card) ≤
      2*(B/g) * (2*(2*B/m)+1) := by
    calc
      _ = ∑ j ∈ S, (S.filter (K j)).card := by
        simp only [card_eq_sum_ones, sum_filter, sum_product]
      _ ≤ ∑ j ∈ S, if g ∣ j.natAbs then 2*(2*B/m)+1 else 0 :=
        sum_le_sum fun j _ => hrow j
      _ ≤ _ := by
        rw [← sum_filter, sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (signed_mult hg)
  refine (Nat.mul_le_mul_right d hrow').trans ?_
  calc
    _ = 2 * ((B/g)*g) * (2 * ((2*B/m)*m) + m) := by
      rw [← hdgm]
      ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      (Nat.add_le_add (by rw [show 4*B = 2*(2*B) by ring]
                          exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) hm')

theorem gcd_linear {A C u X : ℕ} (hu : 0 < u) (hX : u ≤ X) (hc : (u.gcd A).Coprime C) (B : ℕ) :
    ∑ j ∈ r3SignedFrequencies B, ∑ h ∈ r3SignedFrequencies B, (u.gcd (linear A C h j).natAbs : ℝ) ≤
      2 * (B:ℝ) * (4*B+u) * r3Tau X := by
  rw [← sum_product']
  suffices h : ∑ p ∈ (r3SignedFrequencies B) ×ˢ (r3SignedFrequencies B),
      u.gcd (linear A C p.2 p.1).natAbs ≤ 2 * B * (4*B+u) * r3Tau X by exact_mod_cast h
  refine gcd_sum hu hX _ (fun p : ℤ × ℤ => (linear A C p.2 p.1).natAbs) fun d hd => ?_
  have hdu := (Nat.mem_divisors.mp hd).1
  exact (linear_count (A := A) (C := C) (Nat.pos_of_mem_divisors hd)
    (hc.coprime_dvd_left (Nat.gcd_dvd_gcd_of_dvd_left A hdu)) B).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_of_dvd hu hdu) _))

end WangS1.Phase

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
Ranges needed for the dispersion and the physical cost.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 012, 015, 019 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

theorem r7_zero_scales :
    ∀ᶠ H : ℕ in atTop, ∀ N Q D R : ℕ, 0 < N →
    (333/1000 ≤ Real.log N / Real.log H ∧ Real.log N / Real.log H ≤ 1/2) →
    Scale H (r4X H N) Q D R →
    ((Q*D*r4ZeroE H N:ℕ):ℝ)*(H:ℝ)^(1/1000000:ℝ) ≤ (N:ℝ) ∧ 2*R ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_gt_atTop 1,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 2)]
    with H hH hu N Q D R hn hν h
  change 1 < (H:ℝ) at hH
  change 2 ≤ (H:ℝ)^(1/1000000:ℝ) at hu
  have h₀ := zero_lt_one.trans hH
  let ν := Real.log N / Real.log H
  let x := r4X H N
  have hν' : 333/1000 ≤ ν := hν.1
  obtain ⟨hlo,hhi,hx,_⟩ := hbSplit_admissible (ν := ν) (by linarith) hν.2
  have he : (r4ZeroE H N:ℝ) ≤ (H:ℝ)^(5/1000000:ℝ) := by
    unfold r4ZeroE
    split
    · simpa only [Nat.cast_one] using Real.one_le_rpow hH.le (show 0 ≤ (5/1000000:ℝ) by norm_num)
    · have h₁ := Real.one_le_rpow hH.le (show 0 ≤ (4/1000000:ℝ) by norm_num)
      have h₂ := Nat.ceil_lt_add_one (zero_le_one.trans h₁)
      refine h₂.le.trans ?_
      calc
        _ ≤ 2*(H:ℝ)^(4/1000000:ℝ) := by linarith
        _ ≤ (H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(4/1000000:ℝ) := by gcongr
        _ = _ := by
          rw [← Real.rpow_add h₀,show (1/1000000+4/1000000:ℝ) = 5/1000000 by norm_num]
  have hd := h.dmax
  unfold r3Y at hd
  constructor
  · rw [Nat.cast_mul,Nat.cast_mul]
    calc
      _ ≤ (H:ℝ)^x * (H:ℝ)^(1/1000000:ℝ) * (H:ℝ)^(5/1000000:ℝ) *
          (H:ℝ)^(1/1000000:ℝ) := by have hq := h.qmax; gcongr
      _ ≤ (H:ℝ)^ν := by
        repeat rw [← Real.rpow_add h₀]
        apply Real.rpow_le_rpow_of_exponent_le hH.le
        change x + 1/100000 ≤ ν at hx
        linarith
      _ = N := Real.rpow_logb h₀ hH.ne' (by positivity)
  · have hr : (2:ℝ)*R ≤ (H:ℝ) := by
      calc
        _ ≤ (H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(limit-x) :=
          mul_le_mul hu h.rmax (by positivity) (by positivity)
        _ ≤ _ := by
          rw [← Real.rpow_add h₀]
          apply Real.rpow_le_self_of_one_le hH.le
          unfold limit
          change 332/1000 ≤ x at hlo
          linarith
    exact_mod_cast hr
end WangS7
end

/-!
Variance, energy, exceptional moduli and trimming.
Moving-argument reductions adapted from FouvryIwaniec1983GoldbachUpperBound34over9,
MoveReplace and MoveTrim (Apache-2.0).
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 011, 012, 018 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open FIGold
open private FIGold.moveModuli from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.moveModuli_sub from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.move_form_rows from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.move_average_eq from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trimModuli from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trimModuli_sub from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trimPairs from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trim_diff from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trim_pair_support from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trim_pair_mem from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trim_log_loss from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates
open private FIGold.trimLoss from Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.MotionEstimates

theorem r7_moduli_mem :
    ∀ᶠ H : ℕ in atTop, ∀ (x : ℝ) (Q D R : ℕ), Scale H x Q D R →
      ∀ t ∈ r4Moduli H Q D R, ablTripleModulus t ∈ Ioc 0 H := by
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_logPower_mul_le_rpow 0 (C := 8) (by norm_num)
      (η := 416949/1000000) (by norm_num))] with H hH h₈ x Q D R h t ht
  rw [pow_zero,mul_one] at h₈
  obtain ⟨ha,hb⟩ := mem_product.mp ht
  obtain ⟨hd,hr⟩ := mem_product.mp hb
  have ht' (m L : ℕ) (hm : m ∈ r4Band L) : 0 < m ∧ (m:ℝ) ≤ 2*L :=
    ⟨(mem_filter.mp hm).2.1.pos,by exact_mod_cast (mem_Ico.mp (mem_filter.mp hm).1).2.le⟩
  obtain ⟨ha₀,ha'⟩ := ht' _ _ ha
  obtain ⟨hd₀,hd'⟩ := ht' _ _ (mem_filter.mp hd).1
  obtain ⟨hr₀,hr'⟩ := ht' _ _ (mem_filter.mp hr).1
  refine mem_Ioc.mpr ⟨Nat.mul_pos (Nat.mul_pos ha₀ hd₀) hr₀,?_⟩
  have hx : 0 < (H:ℝ) := by positivity
  have hd'₁ := h.dmax
  unfold r3Y at hd'₁
  have hq₁ := h.qmax
  have hr₁ := h.rmax
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [ablTripleModulus,Nat.cast_mul]
  calc
    _ ≤ (2*(Q:ℝ))*(2*(D:ℝ))*(2*(R:ℝ)) := by gcongr
    _ = 8*(Q:ℝ)*D*R := by ring
    _ ≤ (H:ℝ)^(416949/1000000:ℝ)*(H:ℝ)^x*(H:ℝ)^(1/1000000:ℝ)*(H:ℝ)^(limit-x) := by gcongr
    _ = _ := by
      rw [← Real.rpow_add hx,← Real.rpow_add hx,← Real.rpow_add hx,
        show (416949/1000000:ℝ)+x+1/1000000+(limit-x)=1 by unfold limit; ring,Real.rpow_one]

theorem r7_outer_bound (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (γ : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R → R4Gamma J Q D H γ →
      r4OuterCost H M N Q D B γ ≤ (M:ℝ)*Q*D*(Real.log H)^r4CostPow J := by
  filter_upwards [r4_aux_cost, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2, eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually
      (abl_eventually_logPower_mul_le_rpow 0 (C := 2) (by norm_num)
        (η := 11/25) (by norm_num))] with H haux hl hh h₂ P M N Q D R B A γ hp hs hg
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ : 0 < Real.log H := by linarith
  have hqH : 2*Q ≤ H := by
    obtain ⟨hx,hy⟩ := hp.exponent
    have hx' : r4X H N ≤ 14/25 := (hbSplit_admissible (by linarith) hy).2.1
    have hu := hs.qmax.trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh.le) hx')
    rw [pow_zero,mul_one] at h₂
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (mul_le_mul h₂ hu (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by rw [← Real.rpow_add (by positivity), show (11/25:ℝ)+14/25 = 1 by norm_num, Real.rpow_one])
  have hm := hp.short.trans hp.order
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by have := hp.short; omega)).trans_eq
      (Nat.mul_comm _ _)).trans hp.upper
  have hms : r4MS M ⊆ Ioc 0 (2*M) :=
    (filter_subset _ _).trans (Ioc_subset_Ioc_left (Nat.zero_le _))
  have hm' := r4_L2 (j := 7) (by omega : 0 < M) hM hms hl' (fun m => |B m|)
    (fun m _ => hp.longWeight m) (fun _ _ => abs_nonneg _)
  rw [r4_outer_eq]
  apply (mul_le_mul (mul_le_mul (haux N) hm' (sum_nonneg fun _ _ => sq_nonneg _)
    (sq_nonneg _)) (r4_Gamma_energy hg hs.qpos hqH hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  unfold r4CostPow
  rw [pow_add,pow_add]
  ring

theorem r7_zero_sum :
    ∀ᶠ H : ℕ in atTop, ∀ (J A P M N Q D R : ℕ) (B F : ℕ → ℝ),
      R4Physical H P M N B F → Scale H (r4X H N) Q D R →
      ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
      ∀ a : ℕ → ℂ, R4BDHAt H N 8 (2*J+2) (r4ZeroBudget J A) (1/1000000) a →
      r4ZeroSum H N Q D R ell a ≤ (N:ℝ)^2 / ((Q:ℝ)*D*(Real.log H)^A) := by
  filter_upwards [r7_zero_scales,(Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with H hs hl J A P M N Q D R B F hp hx ell hℓ a hb
  have hn := hp.short
  obtain ⟨hy,hr⟩ := hs N Q D R (by omega) hp.exponent hx
  exact r4_zero_sum_finite hl hx.qpos hx.dpos hℓ hx.rpos hr hy hb

theorem r7_control (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤
      (∑ w ∈ r4Outer H M N Q D, ((w.2.2.2.divisors.card:ℝ)^J /
        ((w.2.2.1*w.2.2.2).totient:ℝ) * r5RowMass N A w.1.1 w.1.2)^2)
      * ((Real.log H)^a)⁻¹ := by
  filter_upwards [r5_loss_le J a,r7_zero_scales] with H hh h0 P M N Q D R B A ell hp hs he
  have hN := hp.short
  have hM : 2*M ≤ H :=
    ((Nat.mul_le_mul_right M (show 2 ≤ N by omega)).trans_eq (Nat.mul_comm _ _)).trans hp.upper
  have hR := (h0 N Q D R (by omega) hp.exponent hs).2
  rw [r5VarianceError,sum_mul]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨_,hmd⟩ := mem_product.mp hw
  obtain ⟨hm,hqd⟩ := mem_product.mp hmd
  obtain ⟨hq,hd⟩ := mem_product.mp hqd
  have hl := Nat.mul_pos (mem_filter.mp hq).2.1.pos (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have h := hh _ _ _ _ _ _ he hd hs.rpos hR hl (mem_filter.mp hm).2.pos
    ((mem_Ioc.mp (mem_filter.mp hm).1).2.trans hM)
  refine (pow_le_pow_left₀ (norm_nonneg _) (r5_row_error H N R A ell w.1.1 w.1.2 w.2.1 _ _ hl) 2).trans ?_
  rw [div_pow,mul_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  ring

theorem r7_energy_ranges :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R →
      2*r4ZeroE H N ≤ N ∧ 4*(Q*D) ≤ H := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r7_zero_scales,eventually_gt_atTop 0,
    ht.eventually ((tendsto_rpow_atTop (show 0 < (1/1000000:ℝ) by norm_num)).eventually_ge_atTop 4)]
    with H hs hH hu P M N Q D R B A hp h
  change 4 ≤ (H:ℝ)^(1/1000000:ℝ) at hu
  have hn := hp.short
  have h₀ := (hs N Q D R (by omega) hp.exponent h).1
  have h₁ : Q*D*r4ZeroE H N*4 ≤ N :=
    by exact_mod_cast (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans h₀
  have h₂ := Nat.le_mul_of_pos_left (r4ZeroE H N) (Nat.mul_pos h.qpos h.dpos)
  have h₃ := Nat.le_mul_of_pos_right (Q*D) (r4_zero_e_pos hH N)
  have h₄ := (Nat.le_mul_of_pos_left N (by have := hp.order; omega : 0 < M)).trans hp.upper
  constructor <;> omega

theorem r7_outer_energy :
    ∀ᶠ H : ℕ in atTop, ∀ (J P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R →
      (∑ w ∈ r4Outer H M N Q D,
        ((w.2.2.2.divisors.card:ℝ)^J / ((w.2.2.1*w.2.2.2).totient:ℝ) *
          r5RowMass N A w.1.1 w.1.2)^2) ≤
        (M:ℝ)*N^2/((Q:ℝ)*D)*(Real.log H)^r5EnergyPow J := by
  filter_upwards [r7_energy_ranges,eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2]
    with H hh hH hl J P M N Q D R B A hp hs
  have hl' : 2 ≤ Real.log H := hl
  have hl₀ := Real.log_natCast_nonneg H
  obtain ⟨he,hqd⟩ := hh P M N Q D R B A hp hs
  have hm : ((r4MS M).card:ℝ) ≤ (M:ℝ) := by
    have hc : (r4MS M).card ≤ M := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
    exact_mod_cast hc
  rw [r5_outer_factor H M N Q D (fun q d => (d.divisors.card:ℝ)^J / ((q*d).totient:ℝ))
    (r5RowMass N A)]
  refine (mul_le_mul (mul_le_mul hm (r5_mod_energy J hs.qpos hs.dpos hqd hl')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
      (r5_aux_row_energy hp hH hl' he) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq ?_
  have hpow : r5EnergyPow J = (2+2*(2^(2*(J+1)+1)-1))+530 := by unfold r5EnergyPow; omega
  rw [hpow,pow_add (Real.log H) _ 530]
  ring

theorem r7_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R → R4Lambda J D R H ell →
      r5VarianceError H M N Q D R A ell ≤ r4V0 H M N Q D a := by
  filter_upwards [r7_control J (a+r5EnergyPow J),r7_outer_energy] with
    H hh hu P M N Q D R B A ell hp hs he
  have hl := Real.log_natCast_nonneg H
  refine (hh _ _ _ _ _ _ _ _ _ hp hs he).trans ?_
  refine (mul_le_mul_of_nonneg_right (hu J _ _ _ _ _ _ _ _ hp hs) (by positivity)).trans ?_
  have h₀ : 1 < H := calc
    1 < M*N := by have := hp.short; have := hp.order; nlinarith
    _ ≤ H := hp.upper
  have hL := Real.log_pos (by exact_mod_cast h₀ : (1:ℝ) < H)
  have hq := hs.qpos
  have hd := hs.dpos
  rw [r4V0,pow_add]
  exact le_of_eq (by field_simp)

def PhysicalBound (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, Scale H (r4X H N) Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
    f H M N Q D R A ell ≤ r4V0 H M N Q D a

theorem r7_bad_scale (a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (P M N Q D R : ℕ) (B A : ℕ → ℝ),
      R4Physical H P M N B A → Scale H (r4X H N) Q D R → R5BadScale H N Q D R a := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  filter_upwards [r7_zero_scales,eventually_ge_atTop 6,hlog.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop 1000,
    ht.eventually (abl_eventually_roughPrime_omega_budget 2 a)]
    with H hs hH hL hU hw P M N Q D R B A hp h
  change 2 ≤ Real.log H at hL
  change 1000 ≤ Real.log (Real.log H) at hU
  have h₀ : (0:ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hz : (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
    refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff; positivity)).trans ?_
    rw [ablRoughCutoff,Real.rpow_def_of_pos h₀,Real.exp_le_exp]
    have hh : 0 < Real.log (Real.log H) := by linarith
    rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
    refine le_mul_of_one_le_right (by linarith) ?_
    nlinarith
  have hn := hp.short
  obtain ⟨hu,hr⟩ := hs N Q D R (by omega) hp.exponent h
  refine ⟨hH,hL,h.qpos,h.dpos,h.rpos,by omega,
    (Nat.mul_le_mul_right N (show 2 ≤ M by have := hp.order; omega)).trans hp.upper,
    hr,hw.1,?_,?_⟩
  · unfold r5Y
    exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hu
  · intro j hj hu
    exact hw.2 j hj (by exact_mod_cast hu.trans (show 6*H ≤ H^2 by nlinarith))

theorem r7_bad_z_bound : PhysicalBound r5BadZCost := by
  intro J P a
  let b := r5BadZPow J+r4EnergyPow J
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (r7_bad_scale (b+(a+1))),
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp ht).eventually_ge_atTop
      (32*r5Integral)] with k hu hl H M N B A hp Q D R hs ell hℓ
  have h := hu P M N Q D R B A hp hs
  have hQ := h.hQ
  have hD := h.hD
  have hL : 0 < Real.log H := zero_lt_two.trans_le h.hL
  refine (h.z_sum hp hℓ).trans (le_trans (le_of_eq ?_) (r5_pay (H := H) M N Q D a hl hL))
  unfold r4V0
  rw [pow_add (Real.log H) b (a+1)]
  unfold b
  field_simp; rfl

theorem r7_move_replacement (J a : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
    ∀ P M N Q D R : ℕ, ∀ (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ),
      R4Physical H P M N B A → Inside L B A → Scale H (r4X H N) Q D R →
      R4Gamma J Q D H γ → R4Lambda J D R H ell →
      ‖moveAverage H L M N Q D R B A γ ell - moveForm H L Q D R γ ell (r4Rect L M N B A)‖ ≤
        ((H:ℝ)/(Real.log H)^a)/2 := by
  classical
  have h := r4_average (δ := 4/1000000) (B := 1) (C := 1) (ε := 1/2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (J+J+J) 11 11 a
  filter_upwards [r7_moduli_mem,tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop 0]
    with H hm ha hh L _ _ hL P M N Q D R B A γ ell hp hi hs hg he
  rw [FIGold.move_form_rows hi,FIGold.move_average_eq hi]
  have hl := Real.log_natCast_nonneg H
  by_cases hu : Real.log N / Real.log H < 4399/10000
  · simp [r4Aux,hu]
    positivity
  · have hT := hm _ Q D R hs
    have hsub := FIGold.moveModuli_sub H L Q D R
    have hML : r4Support L M N ⊆ r4Support H M N := by
      intro p hp'
      obtain ⟨hmem, hlt⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨hmem, hlt.trans_le hL⟩
    have hrow (p : ℕ × ℕ) (hp' : p ∈ r4Support L M N) :
        p.1 * p.2 ∈ (Ioc 0 H).erase L :=
      mem_erase.mpr ⟨(mem_filter.mp hp').2.ne, (mem_erase.mp (r4_support_mem (hML hp'))).2⟩
    have he' := ha L H (r4E H) hh hL (by rw [one_mul]) (Nat.le_ceil _)
      (r4Support L M N) (fun _ => FIGold.moveModuli H L Q D R)
      hrow (fun _ _ _ h => hT _ (hsub h)) (r4Weight B A γ ell)
      (fun _ h₁ t h₂ => r4_weight_bound hp hg he (hML h₁) (hsub h₂) (hT t (hsub h₂)))
    rw [r4Aux,ite_eq_right hu]
    rw [show (H:ℝ)/(Real.log H)^a/2 = (1/2:ℝ)*H/(Real.log H)^a by ring]
    exact he'

theorem r7_trim_error (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
      ∀ L : ℕ, Even L → H ≤ 2 * L → L ≤ H →
      ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A → Inside L B A →
      ∀ Q D R : ℕ, Scale H (r4X H N) Q D R →
      ∀ γ ell : ℕ → ℕ → ℂ, R4Gamma J Q D H γ → R4Lambda J D R H ell → RightUnits L ell →
      ‖moveForm H L Q D R γ ell (r4Rect L M N B A) -
        moveForm H L Q D R γ ell (r4Rect L M N B (trim L A))‖ ≤ (H : ℝ) / (Real.log H) ^ a := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp ht)
  filter_upwards [ht.eventually r7_moduli_mem, hlog.eventually_ge_atTop 8,
    ht.eventually (moveRare_card (1 + 11 * 2 + 2 * FIGold.trimLoss J + a * 2))]
    with k hmod hlog hrare
  classical
  intro H L _ hH hLH M N B A hp hi Q D R hs γ ell hγ he _
  have hH0 : 0 < H := by unfold H; positivity
  have hL0 : 0 < L := by change H ≤ 2 * L at hH; omega
  let I := (moveRare H L H).erase L
  have hI : I ⊆ (Ioc 0 H).erase L :=
    erase_subset_erase _ (filter_subset _ _)
  have hiCard : (I.card : ℝ) ≤ (H : ℝ) / (Real.log H) ^ (1 + 11 * 2 + 2 * FIGold.trimLoss J + a * 2) :=
    (Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (hrare L H hL0 hLH)
  have hT (t) (ht : t ∈ FIGold.trimModuli H L Q D R) : ablTripleModulus t ∈ Ioc 0 H :=
    hmod _ _ _ _ hs t (FIGold.trimModuli_sub _ _ _ _ _ ht)
  have hbound := abl_dispersion_absolute_mass_sq_le_of_product_set hLH hH0 I hI
    (FIGold.trimPairs L M N A) (fun _ => FIGold.trimModuli H L Q D R)
    (fun _ hm => FIGold.trim_pair_mem hp hLH hm) (fun _ _ => hT) (r4Weight B A γ ell)
    (by positivity : 0 ≤ 1 * (Real.log H) ^ 11)
    (fun _ hm t hn => r4_weight_bound hp hγ he (FIGold.trim_pair_support hLH hm)
      (FIGold.trimModuli_sub _ _ _ _ _ hn) (hT t hn))
  rw [FIGold.trim_diff _ _ _ _ _ _ _ _ _ hi]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun p _ => norm_sum_le _ _)).trans ?_)
  exact FIGold.trim_log_loss (W := FIGold.trimLoss J) (Nat.cast_nonneg H) hlog (Nat.cast_nonneg I.card) hiCard hbound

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

section

/-!
Structure and scales of the mixed term.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 018 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

open private Goldbach.Dyadic2k.HighModulus.r5_mix_cancel from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
open private Goldbach.Dyadic2k.HighModulus.r5_tiny from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018
open private Goldbach.Dyadic2k.HighModulus.r5_mix_cancel_right from Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part018

/-- On the short side the first variable absorbs the entire modulus.
On the long side the square root in the Weil estimate saves more. -/
def mixB (U : ℝ) (N : ℕ) : ℕ := if (N:ℝ) ≤ U^4000 then 40 else 840

theorem mixB_le (U : ℝ) (N : ℕ) : mixB U N ≤ 840 := by
  unfold mixB
  split <;> decide

structure MixScale (H M N Q D R : ℕ) (U : ℝ) : Prop where
  big : 8 ≤ U
  base : U^10000 = (H:ℝ)
  long : (H:ℝ) ≤ U * ((M:ℝ)*N)
  upper : (N:ℝ) ≤ U^5000
  lower : U^3330 ≤ (N:ℝ)
  qlow : (N:ℝ) ≤ (Q:ℝ)*U^836
  qhigh : 2*Q ≤ N
  qr : (Q:ℝ)*R ≤ U^5831
  small : (D:ℝ) ≤ U
  bd : R5BadScale H N Q D R 0
  aux : 2*r4ZeroE H N ≤ N
  tau : ∀ a : ℕ, 0 < a → a ≤ H^3 → (a.divisors.card:ℝ)*(3 + 2*Real.log a) ≤ U
  log : 1+Real.log H ≤ U
  profile : ∀ b : ℝ, |b| ≤ U → 5*r5C r5Fourier b ≤ U^3
  tail : r5Tail 8000 (U^(mixB U N)) (U^10) ≤ 1/U^70000

def MixTailNum : Prop :=
  ∀ (H M N Q D R r : ℕ) (U : ℝ), MixScale H M N Q D R U → 0 < M → M ≤ H →
    r ∈ r4Rs H R → Q * ((r:ℝ)*r5Tail 8000 (U^(mixB U N)) (U^10)) ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)/2

def MixFreqNum : Prop :=
  ∀ (H M N Q D R n d a : ℕ) (U : ℝ), MixScale H M N Q D R U →
    0 < M → M ≤ H → n ∈ Ioc N (2*N) → d ∈ r4Ds H D → 0 < a → a ≤ H^3 →
    (M:ℝ)/d * (∑ t ∈ r5Frequencies (U^(mixB U N+10)),
      (5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2) * r5Prefix n d a (2*Q) t) ≤
      (M:ℝ)/((Q:ℝ)*(D:ℝ)^2*U)/2

theorem r7_mix_tail_large :
    ∀ᶠ U : ℝ in atTop, ∀ N : ℕ, r5Tail 8000 (U^(mixB U N)) (U^10) ≤ 1/U^70000 := by
  filter_upwards [eventually_ge_atTop (r5Tail 8000 1 1),eventually_ge_atTop 1] with U hu h1 N
  have h₀ := zero_lt_one.trans_le h1
  have h : r5Tail 8000 (U^(mixB U N)) (U^10) = r5Tail 8000 1 1 * U^(mixB U N) / U^80000 := by
    unfold r5Tail r3TailCost
    rw [← pow_mul,one_pow,div_one]
    norm_num only [Nat.reduceMul]
    ring
  rw [h]
  calc
    _ ≤ U * U^(mixB U N) / U^80000 := by gcongr
    _ = U^(mixB U N+1) / U^80000 := by rw [mul_comm,pow_succ U (mixB U N)]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ h1 (by have := mixB_le U N; omega)

theorem r7_mix_q_lower {Q D R N : ℕ} {U : ℝ} (hu : 8 ≤ U) (hd : (D:ℝ) ≤ U)
    (hr : (R:ℝ)*N ≤ U^5833) (h : U^4999 ≤ 8*(Q:ℝ)*D*R) :
    (N:ℝ) ≤ Q*U^836 := by
  have h₀ : 0 < U := by linarith
  have step (i j k : ℕ) (hij : i+2 = j+k) (hr' : (R:ℝ)*N ≤ U^i) (h' : U^j ≤ 8*(Q:ℝ)*D*R) :
      (N:ℝ) ≤ Q*U^k := by
    refine Goldbach.Dyadic2k.HighModulus.r5_mix_cancel hu hd hr' h' (by positivity) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) ?_
    rw [← pow_add,← hij,pow_add];ring
  exact step 5833 4999 836 (by decide) hr h

theorem r7_mix_sizes {H Q D R N : ℕ} (hh : 1 < (H:ℝ)) (hu : 8 ≤ r5U H)
    (hn : 0 < N) (hv : 333/1000 ≤ Real.log N / Real.log H)
    (hs : Scale H (r4X H N) Q D R) :
    r5U H^3330 ≤ (N:ℝ) ∧ (Q:ℝ)*R ≤ r5U H^5831 ∧
    (D:ℝ) ≤ r5U H ∧ (N:ℝ) ≤ Q*r5U H^836 := by
  have hH := zero_lt_one.trans hh
  let ν := Real.log N / Real.log H
  let x := r4X H N
  have hn' : (H:ℝ)^ν = N := Real.rpow_logb hH hh.ne' (by positivity)
  have hd : (D:ℝ) ≤ r5U H := hs.dmax.trans (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num))
  have hr : (R:ℝ)*N ≤ r5U H^5833 := by
    rw [r5_u_pow,← hn']
    refine (mul_le_mul_of_nonneg_right hs.rmax (by positivity)).trans ?_
    rw [← Real.rpow_add hH]
    apply Real.rpow_le_rpow_of_exponent_le hh.le
    change limit-hbSplit ν+ν ≤ _
    unfold limit hbSplit
    split <;> norm_num <;> linarith
  have hl : r5U H^4999 ≤ 8*(Q:ℝ)*D*R := by
    rw [r5_u_pow]
    exact (Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num : (1/10000:ℝ)*(4999:ℕ) ≤ 49999/100000)).trans hs.lower.le
  refine ⟨?_,?_,hd,r7_mix_q_lower hu hd hr hl⟩
  · rw [r5_u_pow,← hn']
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num;exact hv)
  · refine (mul_le_mul hs.qmax hs.rmax (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add hH,add_sub_cancel,r5_u_pow]
    exact Real.rpow_le_rpow_of_exponent_le hh.le (by norm_num [limit])

theorem r7_mix_scale (P : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q D R : ℕ) (B A : ℕ → ℝ),
    R4Physical H P M N B A → Scale H (r4X H N) Q D R →
    MixScale H M N Q D R (r5U H) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [r5_u_large.eventually_ge_atTop 8,r5_u_large.eventually r5_mix_profile_large,
    r5_u_large.eventually r7_mix_tail_large,r5_tau_small,r7_bad_scale 0,r7_energy_ranges,
    ht.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (η := 1/10000)
      (by norm_num) (by norm_num)),
    ht.eventually (abl_eventually_logPower_mul_le_rpow 1 (C := 2) (η := 1/10000)
      (by norm_num) (by norm_num)),
    ht.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/1000000)).eventually_ge_atTop 2),
    r7_zero_scales] with H hu hC hT hτ hb he hpw hlg hz h₁ M N Q D R B A hp hs
  have h := hb P M N Q D R B A hp hs
  have hh : 1 < (H:ℝ) := by exact_mod_cast (show 1 < H by have := h.hH;omega)
  obtain ⟨hl,hqr,hd,hq⟩ := r7_mix_sizes hh hu h.hN hp.exponent.1 hs
  have hN : (N:ℝ) ≤ r5U H^5000 := by rw [r5_u_pow];norm_num;exact hp.half
  have hQ : 2*Q ≤ N := by
    have hw := (h₁ N Q D R h.hN hp.exponent hs).1
    have hg := Nat.le_mul_of_pos_right Q hs.dpos
    have hf := Nat.le_mul_of_pos_right (Q*D) (r4_zero_e_pos (zero_lt_one.trans
      (show 1 < H by exact_mod_cast hh)) N)
    have hl' : Q*D*r4ZeroE H N*2 ≤ N :=
      by exact_mod_cast (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans hw
    omega
  have hx : (H:ℝ) ≤ r5U H*((M:ℝ)*N) := calc
    _ ≤ 4*(M:ℝ)*N*(Real.log H)^P := hp.lower
    _ = 4*(Real.log H)^P*((M:ℝ)*N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpw (by positivity)
  have hv : 1+Real.log H ≤ r5U H := by
    change 2*(Real.log H)^1 ≤ r5U H at hlg
    rw [pow_one] at hlg
    linarith [h.hL]
  exact ⟨hu,r5_u_eq H,hx,hN,hl,hq,hQ,hqr,hd,h,(he P M N Q D R B A hp hs).1,hτ,hv,hC,hT N⟩

theorem r7_mix_tail_num : MixTailNum := by
  intro H M N Q D R r U h hm _ hr
  have hU : 1 ≤ U := by linarith [h.big]
  have hH := h.bd.hH
  have hq := h.bd.hQ
  have hd := h.bd.hD
  have hQ : Q ≤ H := by have := h.qhigh;have := h.bd.hNH;omega
  have hD : D ≤ H := by have := h.bd.hDH;omega
  have hrH := (r4_zero_r_range hr).2.2.trans h.bd.hRH
  have hu : U ≤ (H:ℝ) := by rw [← h.base];exact le_self_pow₀ hU (by decide)
  have he : U^70000 = (H:ℝ)^7 := by rw [← h.base,← pow_mul]
  have ht := h.tail
  rw [he] at ht
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg r))
    (Nat.cast_nonneg Q)).trans ?_
  exact Goldbach.Dyadic2k.HighModulus.r5_tiny (by exact_mod_cast (show 2 ≤ H by omega)) (by exact_mod_cast hm)
    (by positivity) (by positivity) (by positivity) (by linarith) (by exact_mod_cast hQ)
    (by exact_mod_cast hD) hu (by exact_mod_cast hrH)

variable {H M N Q D R d e q r v : ℕ} {U : ℝ}

theorem MixScale.m_lower (h : MixScale H M N Q D R U) : U^5833 ≤ U^(mixB U N) * (M:ℝ) := by
  have hU : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ) < 8) h.big
  have step (i j : ℕ) (hb : U^(i+(j+1)) = (H:ℝ)) (hn : (N:ℝ) ≤ U^j) :
      U^i ≤ (M:ℝ) := by
    refine Goldbach.Dyadic2k.HighModulus.r5_mix_cancel_right (pow_pos hU (j+1)) ?_
    calc
      U^i * U^(j+1) = (H:ℝ) := by rw [← pow_add]; exact hb
      _ ≤ U * ((M:ℝ)*N) := h.long
      _ ≤ U * ((M:ℝ)*U^j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _)) hU.le
      _ = (M:ℝ)*U^(j+1) := by rw [pow_succ' U j,mul_left_comm]
  have h1 : 1 ≤ U := by linarith [h.big]
  unfold mixB
  split
  · rename_i hm
    have hs := step 5999 4000 h.base hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ U^40))
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 (by decide)
  · have hs := step 4999 5000 h.base h.upper
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ U^840))
    rw [← pow_add]
    exact pow_le_pow_right₀ h1 (by decide)

theorem MixScale.root_lower (h : MixScale H M N Q D R U) :
    U^((mixB U N+861)*2) ≤ (N:ℝ) := by
  have h1 : 1 ≤ U := by linarith [h.big]
  unfold mixB
  split
  · exact (pow_le_pow_right₀ h1 (by decide : (40+861)*2 ≤ 3330)).trans h.lower
  · rename_i hn
    exact (pow_le_pow_right₀ h1 (by decide : (840+861)*2 ≤ 4000)).trans (le_of_not_ge hn)

theorem MixScale.x_bound (h : MixScale H M N Q D R U) (hm : 0 < M)
    (hd : d ∈ r4Ds H D) (hr : r ∈ r4Rs H R) (hq : q ∈ Ico Q (2*Q)) :
    ((q*d*r:ℕ):ℝ)/M ≤ U^(mixB U N) := by
  have hU : 1 ≤ U := le_trans (by norm_num : (1:ℝ) ≤ 8) h.big
  have h₀ := zero_lt_one.trans_le hU
  rw [div_le_iff₀ (by positivity : 0 < (M:ℝ))]
  have hd' := (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).2.le
  have hqr : q*d*r ≤ 8*D*(Q*R) :=
    (Nat.mul_le_mul (Nat.mul_le_mul (mem_Ico.mp hq).2.le hd') (r4_zero_r_range hr).2.2).trans_eq
      (by ring)
  calc
    _ ≤ 8*(D:ℝ)*((Q:ℝ)*R) := by exact_mod_cast hqr
    _ ≤ U*U*U^5831 := mul_le_mul (mul_le_mul h.big h.small (Nat.cast_nonneg _) h₀.le)
      h.qr (by positivity) (by positivity)
    _ = U^5833 := by rw [← sq,← pow_add]
    _ ≤ _ := h.m_lower

end WangS7
end

/-!
The mixed Fourier sum. Averaging the gcd factor over signed frequencies
keeps a power saving even at the shortest side of an admissible rectangle.
Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure,
Parts 018, 019 (Apache-2.0). The ceiling for the combined modulus is 0.58305.
-/

noncomputable section
namespace WangS7
open Finset Filter ArithmeticFunction Goldbach.Dyadic2k.HighModulus

private theorem mix_nroot {U N n : ℝ} {b : ℕ} (hu : 8 ≤ U) (hn : 0 < N)
    (hl : U^(b*2) ≤ N) (hh : n ≤ 2*N) : Real.sqrt n ≤ U*N/U^b := by
  have hu₀ : 0 < U := by linarith
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  rw [div_pow,← pow_mul,le_div_iff₀ (by positivity)]
  calc
    _ ≤ 2*N*N := mul_le_mul hh hl (by positivity) (by positivity)
    _ = 2*N^2 := by ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)


theorem MixScale.gcd_total {H M N Q D R n : ℕ} {U : ℝ}
    (h : MixScale H M N Q D R U) (hn : n ∈ Ioc N (2*N)) :
    (∑ j ∈ r5Frequencies (U^(mixB U N+10)), (n.gcd j.natAbs : ℝ)) ≤ U^(mixB U N+12) := by
  have hu : 0 < U := by linarith [h.big]
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hnH := (mem_Ioc.mp hn).2.trans h.bd.hNH
  have he : r5Frequencies (U^(mixB U N+10)) = r3SignedFrequencies ⌊U^(mixB U N+10)⌋₊ := by
    unfold r5Frequencies r3SignedFrequencies
    rw [Int.natCast_floor_eq_floor (by positivity)]
  have ht : (r3Tau H:ℝ) ≤ U := by
    obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (Icc 1 H) ⟨n,mem_Icc.mpr ⟨hn₀,hnH⟩⟩
      (fun v : ℕ => v.divisors.card)
    rw [r3Tau,he]
    have hl := Real.log_natCast_nonneg a
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3+2*Real.log a)).trans
      (h.tau a (mem_Icc.mp ha).1 ((mem_Icc.mp ha).2.trans (Nat.le_self_pow (by decide) _)))
  rw [he]
  refine (WangS1.Phase.gcd_signed hn₀ hnH _).trans ?_
  calc
    _ ≤ U * U^(mixB U N+10) * U := mul_le_mul (mul_le_mul (by linarith [h.big])
      (Nat.floor_le (by positivity)) (by positivity) hu.le) ht (by positivity) (by positivity)
    _ = U^(mixB U N+12) := by rw [← pow_succ', ← pow_succ]

theorem sqrt_gcd_le (n : ℕ) (t : ℤ) (hn : 0 < n) :
    Real.sqrt (n.gcd t.natAbs) ≤ n.gcd t.natAbs := by
  have h : (1:ℝ) ≤ (n.gcd t.natAbs:ℝ) := by exact_mod_cast (Nat.gcd_pos_of_pos_left _ hn)
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, le_self_pow₀ h (by decide)⟩

private theorem r7_pay_prefix (b : ℕ) {U N Q G : ℝ} (hu : 8 ≤ U) (h : N ≤ Q*U^836) (hg : 0 ≤ G) :
    1 * (U^2 * (U * (U * G * (U*N/U^(b+861))))) ≤ Q / U^(b+20) * G := by
  have hu₀ : 0 < U := by linarith
  calc
    _ ≤ 1 * (U^2 * (U * (U * G * (U*(Q*U^836)/U^(b+861))))) := by gcongr
    _ = _ := by rw [pow_add U b 861,pow_add U b 20];field_simp

theorem MixScale.initialSegment {H M N Q D R n d a : ℕ} {U : ℝ}
    (h : MixScale H M N Q D R U) (hn : n ∈ Ioc N (2*N))
    (hd : d ∈ r4Ds H D) (ha : 0 < a) (ha' : a ≤ H^3)
    (t : ℤ) :
    r5Prefix n d a (2*Q) t ≤ Q / U^(mixB U N+20) * n.gcd t.natAbs := by
  have hu : 0 < U := by linarith [h.big]
  have hd₁ : 1 ≤ (d.totient:ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have hn₀ := h.bd.hN.trans (mem_Ioc.mp hn).1
  have hnH := (mem_Ioc.mp hn).2.trans h.bd.hNH
  have hh : H ≤ H^3 := Nat.le_self_pow (by decide) _
  have hc : (a.divisors.card:ℝ) ≤ U := by
    have hl := Real.log_natCast_nonneg a
    exact (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 3+2*Real.log a)).trans
      (h.tau a ha ha')
  have hq := h.bd.hQ
  have hqH : 2*Q ≤ H := h.qhigh.trans ((mem_Ioc.mp hn).1.le.trans hnH)
  have hl := Real.log_le_log (by positivity : (0:ℝ)<↑(2*Q:ℕ))
    (show ((2*Q:ℕ):ℝ) ≤ H by exact_mod_cast hqH)
  have hL := Real.log_natCast_nonneg (2*Q)
  have hl' := (add_le_add_right hl (1:ℝ)).trans h.log
  have hN := h.bd.hN
  have hs := mix_nroot h.big (by positivity : (0:ℝ)<N) h.root_lower
    (show (n:ℝ) ≤ 2*N by exact_mod_cast (mem_Ioc.mp hn).2)
  have hw : r5Weil n t ≤ U * (n.gcd t.natAbs:ℝ) * (U*N/U^(mixB U N+861)) := by
    have hl₀ := Real.log_natCast_nonneg n
    rw [r5Weil,← mul_assoc,← mul_assoc,mul_comm (3 + 2*Real.log n)]
    exact mul_le_mul (mul_le_mul (h.tau n hn₀ (hnH.trans hh)) (sqrt_gcd_le n t hn₀)
      (by positivity) hu.le) hs (by positivity) (by positivity)
  unfold r5Prefix
  refine le_trans ?_ (r7_pay_prefix (mixB U N) h.big h.qlow (by positivity))
  have hw₀ := r5_weil_nn n t
  exact mul_le_mul (inv_le_one_of_one_le₀ hd₁)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hl' _) (mul_le_mul hc hw hw₀ hu.le)
      (by positivity) (by positivity)) (by positivity) zero_le_one

private theorem r7_mix_freq_pay (b : ℕ) {U M Q D : ℝ} (hu : 8 ≤ U) (hM : 0 ≤ M)
    (hQ : 0 < Q) (hD : 0 < D) (hd : D ≤ U) :
    M*(U^(b+12)*(U^3/Q^2*(Q/U^(b+20)))) ≤ M/(Q*D^2*U)/2 := by
  have hu₀ : 0 < U := by linarith
  have h : Q*D^2*U*2 ≤ Q*U^5 := calc
    _ ≤ Q*U^2*U*U := by gcongr; linarith
    _ = Q*U^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ U) (by decide)) hQ.le
  rw [div_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left hM (by positivity) h)
  exact le_of_eq (by rw [pow_add U b 12,pow_add U b 20];field_simp)

theorem r7_mix_freq_num : MixFreqNum := by
  intro H M N Q D R n d a U h hm _ hn hd ha ha'
  have hu : 0 < U := by linarith [h.big]
  have hq := h.bd.hQ
  have hd₀ := h.bd.hD
  have hN := h.bd.hN
  have hn₁ := (mem_Ioc.mp hn).1
  have hn₀ := hN.trans hn₁
  have h₁ : |(H:ℝ)/((M:ℝ)*n)| ≤ U := by
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    refine h.long.trans ?_
    gcongr
  have hw := h.profile _ h₁
  have hmd : (M:ℝ)/d ≤ M := div_le_self (by positivity)
    (by exact_mod_cast (mem_filter.mp (mem_filter.mp hd).1).2.1.pos)
  refine le_trans ?_ (r7_mix_freq_pay (mixB U N) h.big (Nat.cast_nonneg M)
    (by exact_mod_cast hq : (0:ℝ) < Q) (by exact_mod_cast hd₀ : (0:ℝ) < D) h.small)
  have hc := r5C_nonneg r5Fourier ((H:ℝ)/((M:ℝ)*n))
  have hterm (t : ℤ) (_ht : t ∈ r5Frequencies (U^(mixB U N+10))) :
      5*r5C r5Fourier ((H:ℝ)/((M:ℝ)*n))/(Q:ℝ)^2 * r5Prefix n d a (2*Q) t ≤
        U^3/(Q:ℝ)^2*((Q:ℝ)/U^(mixB U N+20) * n.gcd t.natAbs) := by
    have hv := r5_weil_nn n t
    exact mul_le_mul (div_le_div_of_nonneg_right hw (sq_nonneg _))
      (h.initialSegment hn hd ha ha' t) (by unfold r5Prefix;positivity) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity : 0 ≤ (M:ℝ)/d)) ?_

  rw [← mul_sum,← mul_sum]
  refine mul_le_mul hmd ?_ (by positivity) (Nat.cast_nonneg _)
  rw [mul_comm (U^(mixB U N+12)),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.gcd_total hn) (by positivity)) (by positivity)

end WangS7
end

end
