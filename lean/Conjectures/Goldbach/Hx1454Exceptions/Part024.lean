import Conjectures.Goldbach.Hx1454Exceptions.Part010
import Conjectures.Goldbach.Hx1454Exceptions.Part018
import Conjectures.Goldbach.Hx1454Exceptions.Part022
import Conjectures.Goldbach.Hx1454Exceptions.Part023

/- Copyright 2026 Tianbao Zhou, Lutong Zou, Kairui Yang, Xu Miao and Tong Yang
CC BY 4.0 https://creativecommons.org/licenses/by/4.0/
Adapted from https://github.com/czynb666/goldbach-19-8/tree/a1e203b0e313cec3c4027392e8e6724ce1237891/lean
Changed module layout, namespaces and large power calculations.
Omitted diagnostic commands. -/

/- Goldbach19.SliceBudget -/
section
namespace HXEX19.Boxes

open Finset Filter Collision

noncomputable def sliceCost (X : ℕ) (T D : ℝ) : ℝ :=
  4*(depth (4*X):ℝ)*loss (4*X)*screenCost T (T^2*D^80) D D (depth (4*X)) 3

structure SliceBudget (X : ℕ) (δ T D : ℝ) : Prop where
  pos : 0 < X
  large : 2^48 ≤ 4*(X:ℝ)
  log : 1 + Real.log (4*(X:ℝ)) ≤ T
  one : 1 ≤ D
  divisors : ∀ n ∈ Icc 1 (4*X), (n.divisors.card:ℝ) ≤ D
  cost : sliceCost X T D ≤ (X:ℝ)^(δ/16)
  slack : 2^320*((X:ℝ)^(δ/16))^2 ≤ (X:ℝ)^(δ/4)

variable {δ T D : ℝ} {X : ℕ}

private theorem cost_bound {d L : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ L) (ht : 0 ≤ T)
    (h4 : 4 ≤ D) (hd' : d+1 ≤ D) (hl' : L ≤ D) (ht' : T ≤ D) :
    4*d*L*(T*D*(T^2*D^80*D)*(d+1)^4) ≤ D^92 := by
  have h : 0 ≤ D := by linarith
  have h' : d ≤ D := by linarith
  calc
    _ ≤ D*D*D*(D*D*(D^2*D^80*D)*D^4) := by gcongr
    _ = _ := by ring

private theorem slow_growth {e : ℝ} (he : 0 < e) (A : ℝ) :
    ∀ᶠ X : ℕ in atTop, A * (4*(X:ℝ))^(e/2) ≤ (X:ℝ)^e := by
  have h := (tendsto_rpow_atTop (by positivity : 0 < e/2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,h.eventually (eventually_ge_atTop (A*4^(e/2)))]
    with X hx hX
  have hp : 0 < (X:ℝ) := by exact_mod_cast hx
  change A*4^(e/2) ≤ (X:ℝ)^(e/2) at hX
  rw [Real.mul_rpow (by norm_num) hp.le,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ (X:ℝ)^(e/2))).trans_eq ?_
  rw [← Real.rpow_add hp,add_halves]

set_option maxRecDepth 4096 in
theorem slice_budget (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ D, SliceBudget X δ (1 + Real.log (4*(X:ℝ))) D := by
  let e := δ / (16*92)
  have he : 0 < e := by unfold e; positivity
  have he' : 0 < e/2 := by positivity
  obtain ⟨A,_,ha⟩ := loss_bound he'
  obtain ⟨C,hC,hc⟩ := LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow he'
  have h := (tendsto_rpow_atTop (by positivity : 0 < δ/8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h' := (tendsto_rpow_atTop he).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (2^48), h.eventually (eventually_ge_atTop (2^320)),
    h'.eventually (eventually_ge_atTop 4), slow_growth he A, slow_growth he C,
    slow_growth he (1+1/(e/2)), slow_growth he (1 + 1/(e/2) / Real.log 2 + 1)]
    with X hx hpow h4 hA hC' hlog hd
  have hx' : 0 < X := by omega
  have hy : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hp : 0 < (X:ℝ) := by positivity
  have h1 := Real.one_le_rpow hy he'.le
  change 4 ≤ (X:ℝ)^e at h4
  refine ⟨(X:ℝ)^e,hx',by exact_mod_cast (show 2^48 ≤ 4*X by omega),le_rfl,
    by linarith only [h4],?_,?_,?_⟩
  · intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    exact (hc n hn1).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Nat.cast_nonneg _) (by exact_mod_cast hn2 : (n:ℝ) ≤ 4*X) he'.le) hC.le).trans hC')
  · have hL := ha (4*X) (by positivity)
    have hD := depth_bound he' (show 0 < 4*X by positivity)
    push_cast at hL hD
    have hT : 1 + Real.log (4*(X:ℝ)) ≤ (X:ℝ)^e := by
      refine le_trans ?_ hlog
      exact (add_le_add h1 (Real.log_le_rpow_div (by positivity) he')).trans_eq (by ring)
    have hdepth : (depth (4*X):ℝ)+1 ≤ (X:ℝ)^e := by
      refine le_trans ?_ hd
      exact (add_le_add hD h1).trans_eq (by ring)
    apply (cost_bound (Nat.cast_nonneg _) (loss_pos _).le
      (add_nonneg zero_le_one (Real.log_nonneg hy)) h4 hdepth (hL.trans hA) hT).trans_eq
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    unfold e
    push_cast
    ring
  · change 2^320 ≤ (X:ℝ)^(δ/8) at hpow
    apply (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)).trans_eq
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    congr 1
    push_cast
    ring

end HXEX19.Boxes
end

/- Goldbach19.SliceDenominators -/
section
namespace HXEX19.ArcChoice

open ExtendedModel GoldbachDensityCircle AddCircle Finset

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}

theorem Critical.at_denom (hc : Critical X δ t J V P) (hx : 0 < X) (q : ℕ) :
    ((atDenom X q t J).card:ℝ) * V^2 ≤
      2 * (X:ℝ)^(δ/4) * Real.sqrt (4*(X:ℝ))^3 := by
  let Y := 4*(X:ℝ)
  have hy : 1 ≤ Y := by unfold Y; linarith [show 1 ≤ (X:ℝ) by exact_mod_cast hx]
  have hy' := zero_lt_one.trans_le hy
  rcases (atDenom X q t J).eq_empty_or_nonempty with he|⟨j,hj⟩
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    positivity
  have hp := chosen_multiple hx (t + sample X j)
  dsimp only at hp
  rw [(mem_filter.mp hj).2] at hp
  have hq : (q:ℝ) ≤ Real.sqrt Y :=
    (Nat.cast_le.mpr hp.2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqX : q ≤ 4*X := by
    have hq' := hq.trans (Real.sqrt_le_iff.mpr ⟨hy'.le,by nlinarith⟩ : Real.sqrt Y ≤ Y)
    unfold Y at hq'
    exact_mod_cast hq'
  have hs : atDenom X q t J ⊆ foldedSet X q t J (1/Real.sqrt Y) := by
    intro k hk
    obtain ⟨hkj,hke⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkj,?_⟩
    rw [← hke]
    exact (chosen_multiple hx _).2.2
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (sq_nonneg V)).trans
  apply (hc.2.2.2.2 q _ hp.1 hqX (by positivity : 0 ≤ 1 / Real.sqrt Y)).trans
  have ht : Y * (1/Real.sqrt Y) = Real.sqrt Y := by
    rw [← mul_div_assoc,mul_one,div_eq_iff (Real.sqrt_pos.mpr hy').ne',Real.mul_self_sqrt hy'.le]
  change (X:ℝ)^(δ/4) * Y * ((q:ℝ) + Y * (1/Real.sqrt Y)) ≤ 2 * (X:ℝ)^(δ/4) * Real.sqrt Y^3
  rw [ht,pow_succ,Real.sq_sqrt hy'.le]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hq (Real.sqrt Y))
    (by positivity : 0 ≤ (X:ℝ)^(δ/4)*Y)).trans_eq (by ring)

theorem Critical.height_count (hc : Critical X δ t J V P) (hx : 0 < X)
    (hb : Block ψ X δ t J V P) :
    P ≤ Real.sqrt (4*(X:ℝ)) ∧
    (J.card:ℝ) * V^2 ≤ 4 * (X:ℝ)^(δ/4) * P * Real.sqrt (4*(X:ℝ))^3 := by
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hc.2.1
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  refine ⟨(hb.2.2.2 i hi).2.2.2.1.trans ((Nat.cast_le.mpr
    (chosen_multiple hx (t + sample X i)).2.1).trans (Nat.floor_le (Real.sqrt_nonneg _))),?_⟩
  let A := Icc 1 ⌊2*P⌋₊
  have ha : (A.card:ℝ) ≤ 2*P := by
    simp only [A,Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le (by linarith [hb.2.2.1])
  have hsub : J ⊆ A.biUnion (fun q => atDenom X q t J) := by
    intro j hj
    let q := (pick (order X) (t + sample X j)).1
    have hq : (q:ℝ) < 2*P := (hb.2.2.2 j hj).2.2.2.2
    exact mem_biUnion.mpr ⟨q,mem_Icc.mpr ⟨(chosen_multiple hx _).1,Nat.le_floor hq.le⟩,
      mem_filter.mpr ⟨hj,rfl⟩⟩
  have hcard : (J.card:ℝ) ≤ ∑ q ∈ A, ((atDenom X q t J).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  apply (mul_le_mul_of_nonneg_right hcard (sq_nonneg V)).trans
  rw [sum_mul]
  apply (sum_le_sum fun q _ => hc.at_denom hx q).trans
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq
  ring

end HXEX19.ArcChoice
end

/- Goldbach19.SliceHeight -/
section
namespace HXEX19.Boxes

open ExtendedModel ArcChoice AddCircle Finset Collision PrimeCut

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P T D : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

theorem SliceBudget.room (h : SliceBudget X δ T D) (hd : 0 < δ) :
    2^320 ≤ (X:ℝ)^(δ/8) ∧ 2^640 ≤ (X:ℝ)^(δ/4) ∧
    (X:ℝ)^(δ/16)*2^160 ≤ (X:ℝ)^(δ/4) := by
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast h.pos
  have hp := zero_lt_one.trans_le hx
  have he : ((X:ℝ)^(δ/16))^2 = (X:ℝ)^(δ/8) := by
    rw [← Real.rpow_mul_natCast hp.le]; congr 1; push_cast; ring
  have he' : ((X:ℝ)^(δ/8))^2 = (X:ℝ)^(δ/4) := by
    rw [← Real.rpow_mul_natCast hp.le]; congr 1; push_cast; ring
  have h1 := h.slack
  rw [he,← he',sq] at h1
  have hl := le_of_mul_le_mul_right h1 (by positivity : 0 < (X:ℝ)^(δ/8))
  refine ⟨hl,?_,?_⟩
  · rw [← he',show (2:ℝ)^640 = (2^320)^2 by rw [← pow_mul]]
    exact pow_le_pow_left₀ (by positivity) hl 2
  rw [← he',sq]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by decide : 160 ≤ 320)).trans hl)
    (by positivity) (by positivity)

set_option maxRecDepth 4096 in
theorem slice_height (hd : 0 < δ) (h : SliceBudget X δ T D)
    (hb : SliceBlock ψ X δ t J V P j s i l k c)
    (he : (X:ℝ)*(X:ℝ)^(19/8+δ) < (J.card:ℝ)*V^4)
    (r : ScreenData X t J V (2^c.2*width s l) (length s) T D) :
    2*(X:ℝ)^(3/8:ℝ) < (2:ℝ)^c.2 * width s l ∧
    V^2 < (X:ℝ)^(δ/4) * length s * ((2:ℝ)^c.2 * width s l) := by
  have hx := h.pos
  have hy : 1 ≤ 4*(X:ℝ) := by exact_mod_cast (show 1 ≤ 4*X by omega)
  have hT := (add_pos_of_pos_of_nonneg one_pos (Real.log_nonneg hy)).trans_le h.log
  have hD := h.one
  have hp := hb.five.narrow.flat.product
  have hn : 0 < (J.card:ℝ) := lt_trans (by positivity) hp.critical.2.1
  obtain ⟨n,hn⟩ := card_pos.mp (Nat.cast_pos.mp hn)
  have ht := hp.block.2.2.2 n hn
  have hV := (ht.1.trans ht.2.2.1.2).le
  have ha := labelled_test r.p r.f r.a r.b r.cuts r.q r.v hx hp.block.2.1 hp.critical hd hV
    r.hW r.hM r.hz r.h1 r.h2 r.h3 r.h4 r.hs r.hd r.hd r.hp r.hD r.hf r.hG
    r.ha r.hb r.hk r.hq r.hw r.he
  rw [r.hlen,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ha
  have hc : 0 ≤ sliceCost X T D := by
    have hL := loss_pos (4*X)
    unfold sliceCost screenCost
    positivity
  have hs := (mul_le_mul_of_nonneg_right h.cost (by positivity : (0:ℝ) ≤ 2^160)).trans
    (h.room hd).2.2
  have hn' := mt (ha hc hs) he.not_ge
  obtain ⟨hl,hw⟩ := not_or.mp hn'
  refine ⟨lt_of_not_ge hl,(lt_of_not_ge hw).trans_le ?_⟩
  have hF : 2^20*(2^80)^3*(sliceCost X T D)^2 ≤ (X:ℝ)^(δ/4) := by
    apply le_trans _ h.slack
    refine mul_le_mul ?_ (pow_le_pow_left₀ hc h.cost 2) (sq_nonneg _) (by positivity)
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF (by positivity)) (by positivity)

end HXEX19.Boxes
end

/- Goldbach19.TwoFactors -/
section
namespace HXEX19.Boxes

open ArithmeticFunction Finset

variable {Y j : ℕ}

theorem rest_two (s : Shape Y j) {i l : Part j} (hne : i ≠ l) :
    rest s i = band (atom Y j l) (level s l) * side s ({i,l} : Finset (Part j))ᶜ := by
  have hl : (∏ a : Part j, if a = l then band (atom Y j a) (level s a) else 1) =
      band (atom Y j l) (level s l) := by simp
  rw [rest, ← hl, side, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  by_cases ha : a = l
  · subst a
    simp [other, hne.symm]
  simp [other, ha]

private theorem side_upper_card (s : Shape Y j) (A : Finset (Part j)) {n : ℕ}
    (hn : side s A n ≠ 0) : n ≤ 2^A.card * mass s A := by
  unfold side at hn
  obtain ⟨m, hm, h⟩ := prod_nonzero _ hn
  have hu (a : Part j) : m a ≤ if a ∈ A then 2 * 2^(level s a) else 1 := by
    have ha := h a
    by_cases he : a ∈ A
    · rw [ite_eq_left he] at ha ⊢
      exact (band_mem ha).2.1.le
    rw [ite_eq_right he] at ha ⊢
    exact le_of_eq (Classical.byContradiction fun hne => ha (one_apply_ne hne))
  rw [← hm]
  apply (prod_le_prod fun a _ => hu a).trans_eq
  rw [← prod_filter, filter_mem_eq_of_subset (subset_univ A), prod_mul_distrib, prod_const, mass]

theorem two_support (s : Shape Y j) {i l : Part j} (hne : i ≠ l) (hj : j ∈ Icc 1 40)
    {n : ℕ} (hn : side s ({i,l} : Finset (Part j))ᶜ n ≠ 0) :
    0 < n ∧ n * width s i * width s l ≤ 2^78 * length s := by
  refine ⟨(mass_pos s _).trans_le (side_support s _ hj hn).1, ?_⟩
  have hc : (({i,l} : Finset (Part j))ᶜ).card ≤ 78 := by
    rw [card_compl, part_card (mem_Icc.mp hj).1, card_pair hne]
    have := (mem_Icc.mp hj).2
    omega
  have hw : mass s {i,l} = width s i * width s l := by
    rw [mass, prod_pair hne, width, width]
  have hu := (side_upper_card s _ hn).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hc))
  rw [mul_assoc, ← hw]
  apply (Nat.mul_le_mul_right _ hu).trans_eq
  rw [mul_assoc, mul_comm (mass s ({i,l} : Finset (Part j))ᶜ), mass_split]

end HXEX19.Boxes
end

/- Goldbach19.ScreenAtom -/
section
namespace HXEX19.Boxes.SliceScreen

open GoldbachDensityCircle ExtendedModel ArcChoice AddCircle Finset PrimeCut Collision

private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {ψ : ℝ → ℝ} {X j k : ℕ} {δ V P : ℝ} {J : Finset ℕ} {t : AddCircle (1:ℝ)}
  {s : Shape (4*X) j} {i l : Part j} {c : Bool × ℕ}

noncomputable def residual (s : Shape (4*X) j) (i l : Part j) :=
  side s ({i,l} : Finset (Part j))ᶜ

noncomputable def term (ψ : ℝ → ℝ) (X : ℕ) (t : AddCircle (1:ℝ)) (J : Finset ℕ)
    (s : Shape (4*X) j) (i l : Part j) (x y n z : ℕ) (u : ℂ) : ℂ :=
  (residual s i l n:ℂ) * (atom (4*X) j l z:ℂ) * u * testWeight ψ X t J (x*z*(y*n))

noncomputable def shortCoeff (ψ : ℝ → ℝ) (X j : ℕ) (t : AddCircle (1:ℝ))
    (l : Part j) (a : ℕ → ℂ) (u : ShortLabel) : ℂ :=
  phaseAt ψ X t u.1 * (a u.2.1 * (atom (4*X) j l u.2.2:ℂ))

noncomputable def longCoeff (s : Shape (4*X) j) (i l : Part j) (b : ℕ → ℂ)
    (m : LongLabel) : ℂ := b m.1 * (residual s i l m.2:ℂ)

private theorem weight_zero (hψ : Cutoff ψ) (hx : 0 < X) (n : ℕ) (hn : 4*X ≤ n) :
    testWeight ψ X t J n = 0 := by
  have h' : 4*(X:ℝ) ≤ n := by exact_mod_cast hn
  simp [testWeight,weights,hψ.zero _ ((one_le_div (by positivity : 0 < 4*(X:ℝ))).mpr h')]

private theorem shift_range (Y : ℕ) (g : ArithmeticFunction ℝ) (w : ℕ → ℂ) (hw : w Y = 0) :
    (∑ n ∈ Icc 1 Y, (g n:ℂ) * w n) = ∑ n ∈ range Y, (g n:ℂ) * w n := by
  trans ∑ n ∈ range (Y+1), (g n:ℂ) * w n
  · apply sum_subset
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
    intro n hn hmiss
    have he : n = 0 := by
      rw [mem_range] at hn
      rw [mem_Icc] at hmiss
      omega
    simp [he]
  rw [sum_range_succ,hw,mul_zero,add_zero]

theorem atom_rectangle (hψ : Cutoff ψ) (hx : 0 < X) (hne : i ≠ l)
    {x y : ℕ} (hxy : 0 < x*y) :
    atomContribution s i (testWeight ψ X t J) (x*y) =
      ∑ n ∈ Icc 1 (4*X), ∑ z ∈ atomBand (width s l),
        term ψ X t J s i l x y n z (atom (4*X) j i (x*y)) := by
  let w := fun m => (atom (4*X) j i (x*y):ℂ) * testWeight ψ X t J (x*y*m)
  have hw (m : ℕ) (hm : 4*X ≤ m) : w m = 0 := by
    unfold w
    rw [weight_zero hψ hx _ (hm.trans (Nat.le_mul_of_pos_left _ hxy)),mul_zero]
  apply (shift_range (4*X) (rest s i) w (hw _ le_rfl)).trans
  rw [rest_two s hne]
  apply (rectangle (4*X) _ (width_pos s l) _ _ w hw
    (fun _ h => ⟨(band_mem h).1,(band_mem h).2.1⟩)).trans
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  unfold w term residual
  rw [band_value _ hz,show x*y*(z*n) = x*z*(y*n) by ring]
  ring

theorem term_zero (hψ : Cutoff ψ) (hx : 0 < X)
    (hb : SliceBlock ψ X δ t J V P j s i l k c) {x y n z : ℕ}
    (hu : x ∈ xs (2^k) (width s i) c) (hy : y ∈ ys (2^k) (width s i) c)
    (hz : z ∈ atomBand (width s l)) (hmiss : ¬ y*n ≤ longEnd X (length s) (2^c.2*width s l))
    (u : ℂ) : term ψ X t J s i l x y n z u = 0 := by
  by_cases hg : residual s i l n = 0
  · simp [term,hg]
  have h := (two_support s hb.distinct hb.five.narrow.flat.product.order hg).2
  have h2 : y*n*(2^c.2*width s l) ≤ 2^80*length s := by
    calc
      _ = n * (2^c.2*y) * width s l := by ring
      _ ≤ n * (2 * width s i) * width s l :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ys_bounds hb hy).2.2)
      _ = 2 * (n * width s i * width s l) := by ring
      _ ≤ 2 * (2^78 * length s) := Nat.mul_le_mul_left 2 h
      _ ≤ 2^80 * length s := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
  have hw : 0 < 2^c.2*width s l := Nat.mul_pos (by positivity) (width_pos _ _)
  have hcut : 4*X ≤ x*z*(y*n) := by
    by_contra! hlt
    apply hmiss
    apply (Nat.le_div_iff_mul_le hw).mpr
    refine le_min ?_ h2
    rw [Nat.mul_comm (y*n)]
    exact (Nat.mul_le_mul_right _ (short_bounds hb hu hz).1).trans hlt.le
  rw [term,weight_zero hψ hx _ hcut,mul_zero]

theorem term_phase (a b : ℕ → ℂ) {x y n z : ℕ} (hp : 0 < x*z*(y*n)) :
    term ψ X t J s i l x y n z (a x * b y) =
      ∑ r ∈ J, longCoeff s i l b (y,n) * ((smooth ψ X (longKey (y,n)) (shortKey (r,x,z)):ℂ) *
        labelledPhase (fun u => orbitLabel X t (pairKey u)) (shortCoeff ψ X j t l a)
          longKey (y,n) (r,x,z)) := by
  unfold term testWeight
  rw [weights,ite_eq_right hp.ne',Nat.cast_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have he : fourier ((x*z*(y*n):ℕ):ℤ) (t + sample X r) =
      fourier ((y*n:ℕ):ℤ) ((x*z) • (t + sample X r)) := by
    rw [fourier_apply,fourier_apply,Nat.mul_comm (x*z),natCast_zsmul,natCast_zsmul,mul_smul]
  rw [he]
  simp only [longCoeff,smooth,longKey,shortKey,labelledPhase,pairKey,shortCoeff,phaseAt,orbitLabel]
  ring

end HXEX19.Boxes.SliceScreen
end
