import Mathlib

namespace Imbalance

def box (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
    ∃ z ∈ Set.Icc (0:ℝ) 1, ∃ w ∈ Set.Icc (0:ℝ) 1, 2*a ≤ x*z+y*w ∧ 2*b ≤ (1-x)*(1-w)+(1-y)*(1-z)

noncomputable def F (s : ℝ) : ℝ :=
  let t := Real.sqrt (2*s-1)
  if s ≤ 4-2*Real.sqrt 3 then 0 else (4*t-t^2-1)^2/4

def P (s : ℝ) (fixed bal : Bool) : Set ℝ := {q : ℝ |
  ∃ (n : ℕ) (p A B : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ box (A i) (B i)) ∧ (∑ i, p i)=1 ∧
    (∑ i, p i*(A i+B i))=s ∧ (fixed=true → ∀ i, A i+B i=s) ∧
    (bal=true → (∑ i, p i*(A i-B i))=0) ∧ q=(∑ i, p i*(A i-B i)^2)}

lemma low_product (X Z t : ℝ) (hx : 0 ≤ X) (hx' : X ≤ 1) (hz : 0 ≤ Z) (hz' : Z ≤ 1)
    (hp : t^2 ≤ X * Z) : (1-X)*(1-Z) ≤ (1-t)^2 := by
  have h : t ≤ (X+Z)/2 :=
    le_of_sq_le_sq (by linarith only [hp, sq_nonneg (X-Z)]) (by linarith)
  calc
    _ ≤ (1-(X+Z)/2)^2 := by linarith only [sq_nonneg (X-Z)]
    _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem box_lower (a b : ℝ) (h : box a b) :
    (a+b) ∈ Set.Icc (0:ℝ) 1 ∧ F (a+b) ≤ (a-b)^2 := by
  rcases h with ⟨ha,hb,x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,z,⟨hz,hz'⟩,w,⟨hw,hw'⟩,hA,hB⟩
  let X := x+y-1
  let Z := z+w-1
  have hx0 : -1 ≤ X := by unfold X; linarith only [hx,hy]
  have hx1 : X ≤ 1 := by unfold X; linarith only [hx',hy']
  have hz0 : -1 ≤ Z := by unfold Z; linarith only [hz,hw]
  have hz1 : Z ≤ 1 := by unfold Z; linarith only [hz',hw']
  have hp : 2*(a+b)-1 ≤ X*Z := by unfold X Z; linarith only [hA,hB]
  have hp1 : X*Z ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hz0),
      mul_nonneg (sub_nonneg.mpr hx0) (sub_nonneg.mpr hz1)]
  refine ⟨⟨add_nonneg ha hb, by linarith only [hp,hp1]⟩, ?_⟩
  let t := Real.sqrt (2*(a+b)-1)
  change (if a+b ≤ 4-2*Real.sqrt 3 then 0 else (4*t-t^2-1)^2/4) ≤ (a-b)^2
  split_ifs with hs
  · exact sq_nonneg _
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < 2*(a+b)-1 := by
    linarith only [hs,hs3,sq_nonneg (Real.sqrt 3 - 7/4)]
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = 2*(a+b)-1 := Real.sq_sqrt hs0.le
  have ht1 : t ≤ 1 := le_of_sq_le_sq (by linarith only [ht2,hp,hp1]) zero_le_one
  have htl : 2-Real.sqrt 3 ≤ t :=
    le_of_sq_le_sq (by linarith only [ht2,hs3,hs]) ht0
  have hq : 0 ≤ 4*t-t^2-1 := by
    have hpos : 0 ≤ 2+Real.sqrt 3-t := by linarith only [ht1, Real.sqrt_nonneg 3]
    linarith only [hs3, mul_nonneg (sub_nonneg.mpr htl) hpos]
  by_cases hX : 0 ≤ X
  · have hZ : 0 ≤ Z := by
      by_contra! hZ
      linarith only [hs0,hp,mul_nonpos_of_nonneg_of_nonpos hX hZ.le]
    have hb' : 2*b ≤ (1-X)*(1-Z) := by
      unfold X Z
      linarith only [hB, mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hz'),
        mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hw')]
    have hu := low_product X Z t hX hx1 hZ hz1 (ht2.le.trans hp)
    have hd : 4*t-t^2-1 ≤ 2*(a-b) := by linarith only [hb',hu,ht2]
    linarith only [pow_le_pow_left₀ hq hd 2]
  · have hZ : Z ≤ 0 := by
      by_contra! hZ
      linarith only [hs0,hp,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hX) hZ.le]
    have ha' : 2*a ≤ (1- -X)*(1- -Z) := by
      unfold X Z
      linarith only [hA,mul_nonneg hx hw,mul_nonneg hy hz]
    have hu := low_product (-X) (-Z) t (by linarith only [hX]) (by linarith only [hx0])
      (by linarith only [hZ]) (by linarith only [hz0]) (by rw [neg_mul_neg]; exact ht2.le.trans hp)
    have hd : 4*t-t^2-1 ≤ 2*(b-a) := by linarith only [ha',hu,ht2]
    linarith only [pow_le_pow_left₀ hq hd 2]

theorem wit_bound (t a b : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hua : a ≤ t) (hub : 2*b ≤ (1-t)^2) :
    box a b ∧ box b a := by
  have hzero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hone : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have htc : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  constructor
  · refine ⟨ha, hb, 1, hone, t, ht, t, ht, 1, hone, ?_, ?_⟩
    · linarith only [hua]
    · linarith only [hub]
  · refine ⟨hb, ha, 1-t, htc, 0, hzero, 1-t, htc, 0, hzero, ?_, ?_⟩
    · linarith only [hub]
    · linarith only [hua]

theorem box_witness (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∃ a b : ℝ, box a b ∧ box b a ∧ a+b=s ∧ (a-b)^2=F s := by
  have hr : Real.sqrt 3 ≤ 7/4 := Real.sqrt_le_iff.mpr (by norm_num)
  by_cases h : s ≤ 4-2*Real.sqrt 3
  · have ht : 2-Real.sqrt 3 ∈ Set.Icc (0:ℝ) 1 := by
      have hr1 : 1 ≤ Real.sqrt 3 := by
        nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
      exact ⟨by linarith, by linarith⟩
    have hnn : 0 ≤ s/2 := div_nonneg hs.1 (by norm_num)
    have hsq : 2*(s/2) ≤ (1-(2-Real.sqrt 3))^2 := by
      nlinarith only [h, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    obtain ⟨h₁,h₂⟩ := wit_bound _ (s/2) (s/2) ht hnn hnn (by linarith) hsq
    exact ⟨s/2, s/2, h₁, h₂, by ring, by simp [F, h]⟩
  · let t := Real.sqrt (2*s-1)
    have hd : 0 ≤ 2*s-1 := by linarith
    have ht : t ∈ Set.Icc (0:ℝ) 1 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [hs.2]⟩⟩
    have ht2 : t^2 = 2*s-1 := Real.sq_sqrt hd
    obtain ⟨h₁,h₂⟩ := wit_bound t t ((1-t)^2/2) ht ht.1
      (div_nonneg (sq_nonneg _) (by norm_num)) le_rfl (by linarith)
    refine ⟨t, (1-t)^2/2, h₁, h₂, ?_, ?_⟩
    · linarith only [ht2]
    · simp only [F, ite_eq_right h]
      change (t - (1-t)^2/2)^2 = (4*t-t^2-1)^2/4
      ring

theorem fixed_attained (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (fixed bal : Bool) :
    F s ∈ P s fixed bal := by
  obtain ⟨a, b, hab, hba, hsum, hsq⟩ := box_witness s hs
  refine ⟨2, fun _ => 1/2, ![a,b], ![b,a], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [hab, hba]
  · norm_num [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ]
    linarith only [hsum]
  · intro _ i
    fin_cases i <;> simp [hsum, show b + a = s by linarith only [hsum]]
  · intro _
    simp [Fin.sum_univ_succ]
    ring
  · simp [Fin.sum_univ_succ]
    linarith only [hsq]

theorem mixed_attained (a s : ℝ) (ha : a ∈ Set.Ico (0:ℝ) 1) (hs : s ∈ Set.Icc a 1)
    (bal : Bool) : F a+(s-a)*(1-F a)/(1-a) ∈ P s false bal := by
  obtain ⟨x, y, hxy, hyx, hsum, hsq⟩ := box_witness a ⟨ha.1, ha.2.le⟩
  have h01 : box 0 1 := by
    refine ⟨le_rfl, zero_le_one, 0, ?_, 0, ?_, 0, ?_, 0, ?_, ?_, ?_⟩ <;> norm_num
  have h10 : box 1 0 := by
    refine ⟨zero_le_one, le_rfl, 1, ?_, 1, ?_, 1, ?_, 1, ?_, ?_, ?_⟩ <;> norm_num
  let p := (1-s)/(2*(1-a))
  let q := (s-a)/(2*(1-a))
  have hd : 0 < 1-a := sub_pos.mpr ha.2
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr hs.2) (by positivity)
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hs.1) (by positivity)
  refine ⟨4, ![p,p,q,q], ![x,y,0,1], ![y,x,1,0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hp, hq, hxy, hyx, h01, h10]
  · simp [Fin.sum_univ_succ, p, q]
    field_simp
    ring
  · simp [Fin.sum_univ_succ, hsum, show y + x = a by linarith only [hsum], p, q]
    field_simp
    ring
  · simp
  · intro _
    simp [Fin.sum_univ_succ]
    ring
  · have hyx' : (y-x)^2 = F a := by linarith only [hsq]
    simp [Fin.sum_univ_succ, hsq, hyx', p, q]
    field_simp
    ring

noncomputable def absc (x : ℝ) := (1+x^2)/2
noncomputable def poly (x : ℝ) := x^3-2*x^2-7*x+4
noncomputable def curve (x : ℝ) := (4*x-x^2-1)^2/4
noncomputable def slope (x : ℝ) := (4*x-x^2-1)*(2-x)/x
noncomputable def threshold := 4-2*Real.sqrt 3

theorem root_exists : ∃ t ∈ Set.Ioo (1/2:ℝ) (13/25), poly t = 0 := by
  have hc : Continuous poly := by unfold poly; fun_prop
  obtain ⟨t,ht,h⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ) ≤ 13/25)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (poly (13/25)) (poly (1/2)) by norm_num [poly])
  refine ⟨t,⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,h⟩
  · rintro rfl
    norm_num [poly] at h
  · rintro rfl
    norm_num [poly] at h

theorem root_range (t : ℝ) (ht : t ∈ Set.Ioo (1/2:ℝ) (13/25)) :
    0 < t ∧ t < 1 ∧ absc t ∈ Set.Ico (0:ℝ) 1 ∧ threshold < absc t := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hr0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hr1 : 17/10 < Real.sqrt 3 := by nlinarith
  obtain ⟨ht1,ht2⟩ := ht
  unfold threshold absc
  exact ⟨by linarith,by linarith,⟨by positivity,by nlinarith⟩,by nlinarith⟩

theorem support_id (x y : ℝ) (hx : 0 < x) :
    4*x*(curve y - (curve x + slope x*(absc y - absc x))) =
      (y-x)^2 * (poly x + x*(1-y)*(7-y-2*x)) := by
  unfold curve slope absc poly
  field_simp
  ring

theorem support_curve (t x y : ℝ) (ht : t < 1) (hp : poly t = 0)
    (hx : 0 < x) (hxt : x ≤ t) (hy : y ≤ 1) :
    curve x + slope x*(absc y - absc x) ≤ curve y := by
  have hpoly : 0 ≤ poly x := by
    have he : poly x - poly t = (t-x)*(7 + t*(2-t) + x*(2-t-x)) := by unfold poly; ring
    rw [hp,sub_zero] at he
    rw [he]
    have htx : 0 ≤ t-x := sub_nonneg.mpr hxt
    have ht0 := hx.trans_le hxt
    have h₁ : 0 ≤ 2-t := by linarith
    have h₂ : 0 ≤ 2-t-x := by linarith
    positivity
  have h0 : 0 ≤ 1-y := by linarith
  have h1 : 0 ≤ 7-y-2*x := by linarith
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*x)
  rw [support_id x y hx]
  positivity

theorem root_of_absc (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (2*absc x-1) = x := by
  rw [show 2*absc x-1 = x^2 by unfold absc; ring,Real.sqrt_sq hx]

theorem high_F (s : ℝ) (h : threshold < s) (hs : s ≤ 1) :
    F s = curve (Real.sqrt (2*s-1)) ∧ absc (Real.sqrt (2*s-1)) = s ∧
    0 < Real.sqrt (2*s-1) ∧ 0 ≤ 4*Real.sqrt (2*s-1)-(Real.sqrt (2*s-1))^2-1 := by
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hr0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have hr1 : Real.sqrt 3 < 7/4 := by nlinarith
  unfold threshold at h
  have hh : 0 < 2*s-1 := by linarith
  have he := Real.sq_sqrt hh.le
  have hrp := Real.sqrt_pos.mpr hh
  have hle : Real.sqrt (2*s-1) ≤ 1 := by nlinarith
  have hlo : 2-Real.sqrt 3 ≤ Real.sqrt (2*s-1) := by nlinarith
  refine ⟨?_,?_,hrp,?_⟩
  · simp only [F, ite_eq_right (not_le.mpr h),curve]
  · unfold absc; linarith
  · nlinarith only [hr,mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ 2+Real.sqrt 3-Real.sqrt (2*s-1) by linarith)]

theorem supporting (t x : ℝ) (ht : t < 1) (hp : poly t = 0)
    (hx : 0 < x) (hxt : x ≤ t) (hd : threshold < absc x)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    F (absc x) + slope x*(u-absc x) ≤ F u := by
  have hax : absc x ≤ 1 := by unfold absc; nlinarith
  obtain ⟨hfx,_,_,hx0⟩ := high_F _ hd hax
  rw [root_of_absc x hx.le] at hfx hx0
  rw [hfx]
  rcases le_or_gt u threshold with hlu|hhu
  · have hm : 0 ≤ slope x := div_nonneg (mul_nonneg hx0 (by linarith)) hx.le
    have h3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h0 := Real.sqrt_nonneg 3
    have hk : 1 ≤ Real.sqrt 3 := by nlinarith
    have hline := support_curve t x (2-Real.sqrt 3) ht hp hx hxt (by linarith)
    have hzero : curve (2-Real.sqrt 3) = 0 := by
      unfold curve
      rw [show 4*(2-Real.sqrt 3)-(2-Real.sqrt 3)^2-1 = 0 by linarith only [h3]]
      norm_num
    have hthr : absc (2-Real.sqrt 3) = threshold := by
      unfold absc threshold
      linarith only [h3]
    rw [hzero,hthr] at hline
    have hz : F u = 0 := by unfold threshold at hlu; simp [F,hlu]
    rw [hz]
    linarith only [hline,mul_le_mul_of_nonneg_left hlu hm]
  · obtain ⟨hfu,huu,hpos,_⟩ := high_F u hhu hu.2
    have hle : Real.sqrt (2*u-1) ≤ 1 := by
      unfold absc at huu
      nlinarith [hu.2]
    have h := support_curve t x _ ht hp hx hxt hle
    rw [huu] at h
    rw [hfu]
    exact h

theorem contact (t : ℝ) (ht : t ∈ Set.Ioo (1/2:ℝ) (13/25)) (hp : poly t = 0) :
    F (absc t) + slope t*(1-absc t) = 1 := by
  obtain ⟨ht0,_,ha,hd⟩ := root_range t ht
  have h := support_id t 1 ht0
  rw [hp] at h
  have hz : curve 1 - (curve t + slope t*(absc 1-absc t)) = 0 := by
    apply (mul_eq_zero.mp (show 4*t*(curve 1 - (curve t + slope t*(absc 1-absc t))) = 0
      by rw [h]; ring)).resolve_left
    positivity
  have hf := (high_F _ hd ha.2.le).1
  rw [root_of_absc t ht0.le] at hf
  rw [hf]
  rw [show curve 1 = 1 by norm_num [curve], show absc 1 = 1 by norm_num [absc]] at hz
  exact (sub_eq_zero.mp hz).symm

theorem envelope (t : ℝ) (ht : t ∈ Set.Ioo (1/2:ℝ) (13/25)) (hp : poly t = 0)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    let a := absc t
    let b := if s ≤ a then F s else F a+(s-a)*(1-F a)/(1-a)
    ∃ m : ℝ, ∀ u ∈ Set.Icc (0:ℝ) 1, b + m*(u-s) ≤ F u := by
  intro a b
  obtain ⟨ht0,ht1,ha,hd⟩ := root_range t ht
  by_cases hsa : s ≤ a
  · have hb : b = F s := ite_eq_left hsa
    rw [hb]
    rcases le_or_gt s threshold with hl|hh
    · have hz : F s = 0 := by unfold threshold at hl; simp [F,hl]
      refine ⟨0, fun u _ => ?_⟩
      rw [hz,zero_mul,add_zero]
      unfold F
      dsimp only
      split
      · exact le_rfl
      · positivity
    obtain ⟨_,he,hx,_⟩ := high_F _ hh hs.2
    have hxt : Real.sqrt (2*s-1) ≤ t := by
      change s ≤ absc t at hsa
      unfold absc at he hsa
      nlinarith
    refine ⟨slope (Real.sqrt (2*s-1)), fun u hu => ?_⟩
    have h := supporting t _ ht1 hp hx hxt (by rw [he]; exact hh) u hu
    rw [he] at h
    exact h
  · have hc : F a + slope t*(1-a) = 1 := contact t ht hp
    have hne : 1-a ≠ 0 := sub_ne_zero.mpr ha.2.ne'
    have hb : b = F a + slope t*(s-a) := by
      unfold b
      rw [ite_eq_right hsa, show 1-F a = slope t*(1-a) by linarith only [hc]]
      field_simp
    refine ⟨slope t, fun u hu => ?_⟩
    have h : F a + slope t*(u-a) ≤ F u := supporting t t ht1 hp ht0 le_rfl hd u hu
    rw [hb]
    linarith only [h]

theorem atom_bound (s q b m : ℝ) (fixed bal : Bool) (hq : q ∈ P s fixed bal)
    (hl : ∀ u ∈ Set.Icc (0:ℝ) 1, (fixed = true → u=s) → b+m*(u-s) ≤ F u) :
    b ≤ q := by
  obtain ⟨n,p,A,B,hp,hone,hmean,hfix,_,hd⟩ := hq
  rw [hd]
  calc
    b = ∑ i, p i * (b + m*(A i+B i-s)) := by
      have hlin : ∀ i, p i * (b + m*(A i+B i-s)) =
          (b-m*s)*p i + m*(p i*(A i+B i)) := by intro i; ring
      simp_rw [hlin]
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hone,hmean]
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨hi,hf⟩ := box_lower _ _ (hp i).2
      exact mul_le_mul_of_nonneg_left
        ((hl _ hi (fun h => hfix h i)).trans hf) (hp i).1

theorem solve (t : ℝ) (ht : t ∈ Set.Ioo (1/2:ℝ) (13/25)) (hp : poly t = 0)
    (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (bal : Bool) :
    IsLeast (P s true bal) (F s) ∧ IsLeast (P s false bal)
      (if s ≤ absc t then F s else F (absc t)+(s-absc t)*(1-F (absc t))/(1-absc t)) := by
  constructor
  · refine ⟨fixed_attained s hs true bal, ?_⟩
    intro q hq
    apply atom_bound s q _ 0 true bal hq
    intro u _ h
    rw [h rfl,zero_mul,add_zero]
  · constructor
    · split
      · exact fixed_attained s hs false bal
      · rename_i h
        exact mixed_attained _ s (root_range t ht).2.2.1 ⟨le_of_not_ge h,hs.2⟩ bal
    · intro q hq
      obtain ⟨m,hm⟩ := envelope t ht hp s hs
      exact atom_bound s q _ m false bal hq (fun u hu _ => hm u hu)

end Imbalance

open Imbalance

theorem Conjectures.TwinPrimes.TheSmallestMeanSquareImbalanceOfTwoColours : (by
  classical
  exact
    let box := fun a b : ℝ => 0 ≤ a ∧ 0 ≤ b ∧ ∃ x ∈ Set.Icc (0:ℝ) 1, ∃ y ∈ Set.Icc (0:ℝ) 1,
     ∃ z ∈ Set.Icc (0:ℝ) 1, ∃ w ∈ Set.Icc (0:ℝ) 1, 2*a ≤ x*z+y*w ∧ 2*b ≤ (1-x)*(1-w)+(1-y)*(1-z)
    let F := fun s : ℝ => let t := Real.sqrt (2*s-1); if s ≤ 4-2*Real.sqrt 3 then 0 else (4*t-t^2-1)^2/4
    let P := fun (s : ℝ) (fixed bal : Bool) => {q : ℝ |
     ∃ (n : ℕ) (p A B : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ box (A i) (B i)) ∧ (∑ i, p i)=1 ∧
     (∑ i, p i*(A i+B i))=s ∧ (fixed=true → ∀ i, A i+B i=s) ∧
     (bal=true → (∑ i, p i*(A i-B i))=0) ∧ q=(∑ i, p i*(A i-B i)^2)}
    ∃ t ∈ Set.Ioo (1/2:ℝ) (13/25), t^3-2*t^2-7*t+4=0 ∧
    let a := (1+t^2)/2
    ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ bal, IsLeast (P s true bal) (F s) ∧
     IsLeast (P s false bal) (if s ≤ a then F s else F a+(s-a)*(1-F a)/(1-a))) := by
  classical
  intro box F P
  obtain ⟨t,ht,hp⟩ := Imbalance.root_exists
  exact ⟨t,ht,hp,Imbalance.solve t ht hp⟩
