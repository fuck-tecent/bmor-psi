import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part032

section
open Finset Filter Matrix
open scoped BigOperators Classical

variable {T : SqAnTower} {p : SqRdSetup}
    {J D F A L C R m l n : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {M H : ℝ}

structure sqMCalibration (p : SqRdSetup) (F C : ℕ) (H M : ℝ) : Prop where
  rate : p.α ≤ 1/1000
  curve : SqRdCurve.{0,0} p.Λ p.u p.a
  regime : SqRdRegime p M H 1
  mass : SqAmCalibration p H F
  deletion : SqAnFixedDeletion p.α C ≤ p.D

theorem sqMCalibration_exists (J D F C : ℕ) (ha : 0 < A) :
    ∃ (n : ℕ) (B K : ℕ → ℕ) (p : SqRdSetup) (M : ℝ),
      SqTwConstants J n (100*D) A B K (SqTwMu J) p.α ∧
      sqMCalibration p F C (SqTwSizeConst J B K) M := by
  obtain ⟨n,B,K,r,hr,_,hready⟩ := SqTwConstants_exists J (100*D) A 1 ha
  have hh := SqTwSizeConst_one J B K
  obtain ⟨i,_,_,s,hs,hp⟩ := SqAm_regime_power hh 1
  let α := min r (min s (1/1000:ℝ))
  have hα : 0 < α := lt_min hr (lt_min hs (by norm_num))
  have hl : α ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨ha',hrate,_⟩ := hp α hα hl
  obtain ⟨p,M,_,he,_,_,hd,hcur,hreg,hcal⟩ :=
    SqAm_calibrate ha' hrate F 1 (le_max_left 1 (SqAnFixedDeletion α C))
  refine ⟨n,B,K,p,M,?_,?_,hcur,hreg,hcal,?_⟩
  · rw [he]
    exact hready α hα (min_le_left _ _)
  · rw [he]
    exact (min_le_right _ _).trans (min_le_right _ _)
  rw [hd,he]
  exact le_max_right _ _

theorem sqMCalibration.plan (v : sqMCalibration p F C H M)
    (J : ℕ) (hc : 20000 ≤ C) (hL : 1000 ≤ L) (hl : 3*C ≤ 2*L) (hf : 1 ≤ F)
    (hc' : 10^10*(D:ℝ)*10000 ≤ (F:ℝ)^2) :
    ∃ m l : ℕ, ∀ᶠ R : ℕ in atTop,
      sqMPlan (SqAnTower.actual p.α (R^1000) J L) p (SqTwG p.α (100*D) (R^1000))
        R D F C m l H 1 M := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  have ha := SqAm_height_pos v.mass
  have hp := v.regime.fixed.exponent
  have hw := SqAm_alpha_room ha v.mass.small
  obtain ⟨m,l,hml⟩ := SqTr_tower v.regime zero_lt_one D
    (by positivity : 0 < 1/(4*(↑(2*p.a:ℕ):ℝ)))
  have he := SqAnTower.laws_eventually v.regime v.curve zero_lt_one hw
    (Nat.cast_nonneg D) 10000 (by norm_num : (0:ℝ) < 1/200) (by norm_num)
    (by norm_num : (0:ℝ) < 1/4) J hc hl
  refine ⟨m,l,?_⟩
  filter_upwards [eventually_gt_atTop (8*15^1100:ℕ), eventually_ge_atTop (40000:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (F*(↑(2*p.a:ℕ):ℝ)^2),
    SqAm_regime_roots v.regime v.mass J L C,
    SqMdDecisionScale_eventually hp v.rate (Nat.cast_nonneg D) 10000
      (by norm_num : (0:ℝ) ≤ 2) ha hc,
    sqMSampleEventually J L ha H D (zero_le_one.trans v.regime.fixed.dimension),
    ht.eventually he, hml] with R hr hr' hb ham htest hu hs htr
  have hR : 0 < R := (by decide : 0 < 40000).trans_le hr'
  exact ⟨SqAnTower.actual_root _ hR _ _,SqTwG_pos _ _ _,fun _ _ => SqTwG_rough _ _ _ _,
    SqCgPrimeCover_tower (by rw [Nat.cast_mul];norm_num),hr,hr',hL,hp,
    v.rate.trans (by norm_num),hf,hc',hb,v.deletion,v.mass,ham,htest,hu,hs,htr _ rfl⟩

end





section
open Matrix Finset
open scoped Classical

variable {J B : Type} [Fintype J] [DecidableEq J] {T : Matrix J J ℤ} {s : ℕ}


def SqMxSymbol (d s : ℕ) := d * (2 * s + 1) + 1



noncomputable def SqMxSyndromes (T : Matrix J J ℤ) (s : ℕ)
    (f : (J → ℝ) → B → ℝ) : Finset (B → ℝ) :=
  (SqRdSparse J s s).image fun z => f (Function.invFun (SqTwAction T) (fun j => (z j : ℝ)))

omit [DecidableEq J] in
theorem SqMxSyndromesCard (T : Matrix J J ℤ) (s : ℕ) (f : (J → ℝ) → B → ℝ) :
    (SqMxSyndromes T s f).card ≤ (SqMxSymbol (Fintype.card J) s)^s :=
  Finset.card_image_le.trans (SqRdSparse_card s s)

theorem SqMxActionInjective (ht : T.det ≠ 0) : Function.Injective (SqTwAction T) := by
  intro x y he
  have hh := congrArg (SqTwAction T.adjugate) he
  rw [SqTwAction_mul, SqTwAction_mul, adjugate_mul, SqTwAction_scale, SqTwAction_scale] at hh
  exact funext fun j => mul_left_cancel₀ (Int.cast_ne_zero.mpr ht : (T.det : ℝ) ≠ 0)
    (congrFun hh j)

omit [DecidableEq J] in
theorem SqMxIntegralCode {y : J → ℝ} (hi : SqMxIntegral y) (hy : SqMxMass y ≤ s) :
    ∃ z ∈ SqRdSparse J s s, (fun j => (z j : ℝ)) = y := by
  have hc := (SqMxSupportLeMass hi).trans hy
  choose z hz using hi
  refine ⟨z, SqRdSparse_mem z (SqMxSupport y)
    (Nat.cast_le.mp hc) ?_ ?_, (funext hz).symm⟩
  · intro j hj
    by_contra hn
    exact hj (SqMxSupportMem.mpr (by rw [hz]; exact Int.cast_ne_zero.mpr hn))
  intro j
  have h : (z j : ℝ)^2 ≤ s := by
    rw [← hz j]
    exact (single_le_sum (f := fun i => (y i)^2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans hy
  by_cases hn : z j = 0
  · simp [hn]
  have h1 : 1 ≤ |(z j : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have h2 : |(z j : ℝ)| ≤ s := by nlinarith only [h1,h,sq_abs (z j : ℝ)]
  exact_mod_cast h2

theorem SqMxSyndromesMem (ht : T.det ≠ 0) (f : (J → ℝ) → B → ℝ)
    {x : J → ℝ} (hi : SqMxIntegral (SqTwAction T x))
    (hy : SqMxMass (SqTwAction T x) ≤ s) :
    f x ∈ SqMxSyndromes T s f := by
  obtain ⟨z,hz,he⟩ := SqMxIntegralCode hi hy
  exact mem_image.mpr ⟨z,hz,by rw [he, Function.leftInverse_invFun (SqMxActionInjective ht) x]⟩

omit [DecidableEq J] in
theorem SqMxIntegralAction (T : Matrix J J ℤ) {x : J → UnitAddCircle}
    (h : ∀ i, SqAnDot (T i) x = 0) :
    SqMxIntegral (SqTwAction T (SqMxLift x)) := by
  intro i
  rw [SqTwAction, SqAnDot_apply]
  exact SqMxRowIntegral _ _ (h i)

theorem SqMxLiftListed {U M : ℝ} (ht : T.det ≠ 0) (hop : SqAnOperator T U)
    (hu : 0 ≤ U) (hsize : U * M ≤ s) (f : (J → ℝ) → B → ℝ)
    {x : J → UnitAddCircle} (hx : SqMxMass (SqMxLift x) ≤ M)
    (h : ∀ i, SqAnDot (T i) x = 0) :
    f (SqMxLift x) ∈ SqMxSyndromes T s f :=
  SqMxSyndromesMem ht f (SqMxIntegralAction T h)
    ((hop _).trans ((mul_le_mul_of_nonneg_left hx hu).trans hsize))


noncomputable def SqMxFold (C : Matrix B J ℤ) (v : J → ℝ) : B → ℝ :=
  fun i => SqMxCenter (SqAnDot (C i) (SqMxMod ∘ v))

omit [DecidableEq J] in
theorem SqMxFoldLift (C : Matrix B J ℤ) {x : J → UnitAddCircle} {y : B → UnitAddCircle}
    (h : ∀ i, y i = SqAnDot (C i) x) :
    SqMxFold C (SqMxLift x) = SqMxLift y := by
  have he : SqMxMod ∘ SqMxLift x = x := funext fun _ => SqMxCenterMod _
  funext i
  rw [SqMxFold, he, ← h, SqMxLift]

end




section
open Finset Matrix
open scoped Classical

variable {B J A : Type} {s n H : ℕ}

noncomputable def SqMxAtoms (H : ℕ) (S : Finset (B → ℝ)) : Finset (B → ℝ) :=
  insert 0 (((SqRdInterval H) ×ˢ S).image fun p => (p.1 : ℝ) • p.2)

noncomputable def SqMxSeries (H : ℕ) (S : Finset (B → ℝ)) : ℕ → Finset (B → ℝ)
  | 0 => {0}
  | n+1 => ((SqMxAtoms H S) ×ˢ (SqMxSeries H S n)).image fun p => p.1 + p.2

theorem SqMxAtomsBound (S : Finset (B → ℝ)) (H : ℕ) :
    (SqMxAtoms H S).card ≤ (2*H+1)*S.card + 1 := by
  refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans ?_) _)
  rw [card_product, SqRdInterval_card]

theorem SqMxSeriesCard (S : Finset (B → ℝ)) (n H : ℕ) :
    (SqMxSeries H S n).card ≤ ((2*H+1)*S.card + 1)^n := by
  induction n with
  | zero => simp [SqMxSeries]
  | succ n ih =>
    rw [SqMxSeries, pow_succ']
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul (SqMxAtomsBound S H) ih

theorem SqMxSeriesZero (S : Finset (B → ℝ)) (n H : ℕ) :
    0 ∈ SqMxSeries H S n := by
  induction n with
  | zero => simp [SqMxSeries]
  | succ n ih =>
    rw [SqMxSeries]
    exact mem_image.mpr ⟨(0,0),mem_product.mpr ⟨mem_insert_self _ _,ih⟩,zero_add _⟩

theorem SqMxSeriesSum {S : Finset (B → ℝ)} {l : A → ℤ} {b : A → B → ℝ}
    (hl : ∀ a, |l a| ≤ (H : ℤ)) (hb : ∀ a, b a ∈ S)
    (F : Finset A) (hn : F.card ≤ n) :
    (∑ a ∈ F, (l a : ℝ) • b a) ∈ SqMxSeries H S n := by
  induction F using Finset.induction_on generalizing n with
  | empty => rw [sum_empty]; exact SqMxSeriesZero S n H
  | @insert a F ha ih =>
    rw [card_insert_of_notMem ha] at hn
    cases n with
    | zero => omega
    | succ n =>
      have hm : (l a : ℝ) • b a ∈ SqMxAtoms H S := mem_insert_of_mem (mem_image.mpr
        ⟨(l a,b a),mem_product.mpr ⟨(SqRdInterval_mem _ _).mpr (hl a),hb a⟩,rfl⟩)
      rw [sum_insert ha,SqMxSeries]
      exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨hm,ih (n := n) (by omega)⟩,rfl⟩

theorem SqMxSeriesList [Fintype A] {S : Finset (B → ℝ)} {l : A → ℤ}
    (b : A → J → ℝ) (f : B → J) (hn : Fintype.card A ≤ n)
    (hl : ∀ a, |l a| ≤ (H : ℤ)) (hb : ∀ a, b a ∘ f ∈ S) :
    SqMxCombine l b ∘ f ∈ SqMxSeries H S n := by
  have he : SqMxCombine l b ∘ f = ∑ a, (l a : ℝ) • (b a ∘ f) := by
    funext j
    rw [Function.comp_apply, SqMxCombineApply, Finset.sum_apply]
    rfl
  rw [he]
  exact SqMxSeriesSum hl hb univ (by rwa [card_univ])



noncomputable def SqMxList [Fintype J] (T : Matrix J J ℤ) (f : (J → ℝ) → B → ℝ)
    (s H n : ℕ) : Finset (B → ℝ) :=
  SqMxSeries H (SqMxSyndromes T s f) n

def SqMxListBound (d s H n : ℕ) := ((2*H+1)*(SqMxSymbol d s)^s + 1)^n

theorem SqMxListCard [Fintype J] (T : Matrix J J ℤ) (f : (J → ℝ) → B → ℝ)
    (s H n : ℕ) {d : ℕ} (hd : Fintype.card J ≤ d) :
    (SqMxList T f s H n).card ≤ SqMxListBound d s H n := by
  apply (SqMxSeriesCard _ _ _).trans
  unfold SqMxListBound
  apply Nat.pow_le_pow_left _ n
  apply Nat.add_le_add_right _ 1
  apply Nat.mul_le_mul_left
  exact (SqMxSyndromesCard T s f).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _) _)

end




section
open Filter

variable {d m h n t K R k : ℕ} {Q α : ℝ}

theorem SqMxSymbolPrice (hq : 10 ≤ Q) (hd : (d : ℝ) ≤ 2 * Q) (hm : (m : ℝ) ≤ Q) :
    (SqMxSymbol d m : ℝ) ≤ Q^3 := by
  have hp : 1 ≤ Q := by linarith
  rw [SqMxSymbol]
  push_cast
  calc
    _ ≤ 2 * Q * (3 * Q) + Q^2 := by gcongr <;> first | exact one_le_pow₀ hp | linarith
    _ = 7 * Q^2 := by ring
    _ ≤ Q * Q^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

theorem SqMxListPricePower (hq : 10 ≤ Q) (hd : (d : ℝ) ≤ 2 * Q)
    (hm : (m : ℝ) ≤ Q) (hh : (h : ℝ) ≤ Q) :
    (SqMxListBound d m h n : ℝ) ≤ (Q^(2+3*m))^n := by
  have hp : 1 ≤ Q := by linarith
  have hp' : 0 ≤ Q := by linarith
  have hs := SqMxSymbolPrice hq hd hm
  rw [SqMxListBound, Nat.cast_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, pow_add, pow_mul]
  calc
    _ ≤ (3 * Q) * (Q^3)^m + Q * (Q^3)^m := by
      exact add_le_add (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hs m)
        (by positivity) (by positivity)) (one_le_mul_of_one_le_of_one_le hp
          (one_le_pow₀ (one_le_pow₀ hp)))
    _ = (4 * Q) * (Q^3)^m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

theorem SqMxListPrice {L : ℝ} (hq : 10 ≤ Real.exp L)
    (hd : d ≤ 2*h) (hm : m ≤ h) (hh : (h : ℝ) ≤ Real.exp L)
    (hL : 0 ≤ L) (hp : ((m : ℝ) + 4) * (10^6 * L) ≤ n) :
    (SqMxListBound d m h 1102 : ℝ) ≤ Real.exp ((n : ℝ)/8) := by
  refine (SqMxListPricePower hq
    (le_trans (by exact_mod_cast hd : (d : ℝ) ≤ 2*h) (by gcongr))
    ((Nat.cast_le.mpr hm).trans hh) hh).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
  push_cast
  linarith only [hp, hL, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hL]

def SqMxFixed (d : ℕ) := (d+2) * d.factorial * 2^d

theorem SqMxDetPriceAux (hk : k ≤ d) (hr : 1 ≤ R) :
    (k+2) * (k.factorial * (2 * R^900)^k) ≤ SqMxFixed d * R^(900*d) := by
  rw [mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc, SqMxFixed]
  apply Nat.mul_le_mul
  · exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.factorial_le hk))
      (Nat.pow_le_pow_right (by norm_num) hk)
  exact Nat.pow_le_pow_right hr (Nat.mul_le_mul_left _ hk)



theorem SqMxDetPrice (hk : k ≤ 1100) (ht : t = R^1000) (hr : 1 ≤ R)
    (hK : 991 ≤ K) (hf : SqMxFixed 1100 ≤ t) :
    SqMxHeight k (2 * R^900) ≤ (↑(t^K : ℕ) : ℤ) ∧
    (Fintype.card (Option (Option (Fin k))) : ℝ) *
      (SqMxHeight k (2 * R^900) : ℝ) ≤ (t : ℝ)^K := by
  have h1 : 1 ≤ t := ht.symm ▸ one_le_pow₀ hr
  have hh : (k + 2) * (k.factorial * (2 * R^900)^k) ≤ t^K := by
    refine (SqMxDetPriceAux hk hr).trans ?_
    have he : R^(900 * 1100) = t^990 := by rw [ht, ← pow_mul]
    rw [he]
    have hstep (i : ℕ) (hi : i+1 ≤ K) : t * t^i ≤ t^K :=
      (pow_succ' t i).ge.trans (Nat.pow_le_pow_right h1 hi)
    exact (Nat.mul_le_mul_right _ hf).trans (hstep 990 hK)
  have hs := (Nat.le_mul_of_pos_left _ (Nat.succ_pos (k+1))).trans hh
  constructor
  · unfold SqMxHeight
    exact_mod_cast hs
  · rw [Fintype.card_option, Fintype.card_option, Fintype.card_fin, SqMxHeight]
    exact_mod_cast hh

end





section
open Filter

noncomputable def SqMxRate (a : ℝ) (t : ℕ) := 1 / (t : ℝ)^(a/2)

noncomputable def SqMxLimit (α : ℝ) (t N : ℕ) := ⌊(N : ℝ)/(t : ℝ)^(α/3)⌋₊

structure SqMxScale (t K : ℕ) (α μ : ℝ) : Prop where
  large : 1 < t
  pos : 0 < α
  low : α ≤ μ
  det : SqMxFixed 1100 ≤ t
  exp : (t:ℝ)^K ≤ Real.exp (SqMdT t)
  log : 10 ≤ SqMdT t
  price : 10^6 * SqMdT t ≤ (t:ℝ)^(α/10)
  erase : 2 * (t:ℝ)^(α/4) ≤ (t:ℝ)^(α/3)
  op : SqTwH α t ≤ (t:ℝ)^(μ/10)
  all : 8816 * (t:ℝ)^(α/12+α/3) ≤ (t:ℝ)^(α/2)
  base : 4 * (t:ℝ)^(μ/10+α/3) ≤ (t:ℝ)^(μ/2)

variable {α μ : ℝ} {K t N : ℕ}

theorem SqMxScaleEventually (ha : 0 < α) (hl : α ≤ μ) (K : ℕ) :
    ∀ᶠ t : ℕ in atTop, SqMxScale t K α μ := by
  filter_upwards [eventually_gt_atTop (1:ℕ), eventually_ge_atTop (SqMxFixed 1100),
    SqMdExp_poly K, SqMdLog_eventually 10, SqMdPolylog (by linarith : 0 < α/10) (10^6) 5,
    SqMdPower_const (by linarith : α/4 < α/3) 2, SqTwH_le ha hl,
    SqMdPower_const (by linarith : α/12+α/3 < α/2) 8816,
    SqMdPower_const (by linarith : μ/10+α/3 < μ/2) 4]
    with t ht hd he hb hp hz ho hc hf
  exact ⟨ht,ha,hl,hd,he,hb.trans (le_self_pow₀ (by linarith) (by decide)),hp,hz,ho,hc,hf⟩

theorem SqMxLimitFloor (h : SqMxScale t K α μ)
    (hn : 4*(t:ℝ)^(α/3) ≤ N) :
    4 ≤ SqMxLimit α t N ∧ (N:ℝ)/(t:ℝ)^(α/3) ≤ 2 * SqMxLimit α t N := by
  have ht := h.large
  have h4 : 4 ≤ SqMxLimit α t N :=
    Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (by push_cast; exact hn))
  have hi : (4 : ℝ) ≤ SqMxLimit α t N := by exact_mod_cast h4
  have hh : (N : ℝ)/(t : ℝ)^(α/3) < SqMxLimit α t N + (1:ℝ) := Nat.lt_floor_add_one _
  exact ⟨h4, by linarith⟩

theorem SqMxLimitErase (h : SqMxScale t K α μ) (N : ℕ) :
    SqMxLimit α t N + SqMxLimit α t N ≤ SqTgErase (SqMdQ α t) N := by
  have ht := h.large
  have hp : (1:ℝ) ≤ t := by exact_mod_cast ht.le
  have hq : 1 ≤ SqMdQ α t := Nat.le_floor (by
    simp only [Nat.cast_one]
    exact Real.one_le_rpow hp h.pos.le)
  have he : (SqMdQ α t:ℝ)^(1/4:ℝ) ≤ (t:ℝ)^(α/4) := by
    rw [show α/4 = α*(1/4) by ring, Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) (by norm_num)
  have hs : (SqMxLimit α t N:ℝ) ≤ N/(t:ℝ)^(α/3) := Nat.floor_le (by positivity)
  have ht' := (le_div_iff₀ (by positivity : 0 < (t:ℝ)^(α/3))).mp hs
  apply Nat.le_floor
  rw [Nat.cast_add, le_div_iff₀ (by positivity : 0 < (SqMdQ α t:ℝ)^(1/4:ℝ)),
    ← two_mul, mul_comm (2:ℝ), mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he
    (by norm_num : (0:ℝ) ≤ 2)).trans h.erase) (Nat.cast_nonneg _)).trans ht'

theorem SqMxOpPower (α : ℝ) (t : ℕ) :
    SqTwH α t ≤ (t:ℝ)^(α/12) := by
  rw [SqTwH,show α/12 = α*(1/12) by ring,Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (Nat.floor_le (by positivity)) (by norm_num)


theorem SqMxLimitCompare {C a u : ℝ} (h : SqMxScale t K α μ)
    (hn : 4*(t:ℝ)^(α/3) ≤ N)
    (hp : (2*C) * (t:ℝ)^(a+α/3) ≤ (t:ℝ)^(u/2)) :
    C * (t:ℝ)^a * SqMxRate u t * N ≤ SqMxLimit α t N := by
  have ht := h.large
  have hh := (SqMxLimitFloor h hn).2
  rw [Real.rpow_add (by positivity)] at hp
  have hc : 2 * (C * (t:ℝ)^a * SqMxRate u t * N) ≤ (N:ℝ)/(t:ℝ)^(α/3) := by
    rw [SqMxRate,mul_one_div,div_mul_eq_mul_div,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) N)]
  linarith only [hh,hc]

theorem SqMxLimitBase (h : SqMxScale t K α μ) (hn : 4*(t:ℝ)^(α/3) ≤ N)
    {d : ℕ} (hd : d ≤ N) {τ : ℝ} (hτ : 0 ≤ τ) (hcheap : τ ≤ SqMxRate μ t) :
    ((t:ℝ)^(μ/10)+SqTwH α t) * (τ * d) ≤ SqMxLimit α t N := by
  have he := SqMxLimitCompare (C:=2) (a:=μ/10) (u:=μ) h hn (by norm_num; exact h.base)
  refine le_trans ?_ he
  rw [show 2 * (t:ℝ)^(μ/10) * SqMxRate μ t * N =
      (2 * (t:ℝ)^(μ/10)) * (SqMxRate μ t * N) by ring]
  exact mul_le_mul (by linarith only [h.op]) (mul_le_mul hcheap (by exact_mod_cast hd)
    (by positivity) (hτ.trans hcheap)) (by positivity) (by positivity)

theorem SqMxLimitAll (h : SqMxScale t K α μ) (hn : 4*(t:ℝ)^(α/3) ≤ N)
    {d : ℕ} (hd : d ≤ 1102) {σ : ℝ} (hσ : 0 ≤ σ) (hcheap : σ ≤ SqMxRate α t) :
    (d:ℝ) * (SqTwH α t * (4*σ*N)) ≤ SqMxLimit α t N := by
  have he := SqMxLimitCompare (C:=4408) (a:=α/12) (u:=α) h hn (by norm_num; exact h.all)
  calc
    _ ≤ 1102 * ((t:ℝ)^(α/12) * (4 * SqMxRate α t * N)) := by
      have hu : 0 ≤ SqTwH α t := by unfold SqTwH; positivity
      have h' : (d:ℝ) ≤ 1102 := by exact_mod_cast hd
      have hh := SqMxOpPower α t
      have hc := hσ.trans hcheap
      gcongr
    _ = 4408 * (t:ℝ)^(α/12) * SqMxRate α t * N := by ring
    _ ≤ _ := he

end




section
open Finset Matrix
open scoped Classical

variable {G J I B : Type} [AddCommGroup G] [Fintype J] [Fintype I] [Fintype B]

omit [Fintype I] in
theorem SqMxResidueApply [DecidableEq J] (R : I → J → ℤ) (x : J → ℝ) :
    sqMResidueLin R x = SqTwAction (Matrix.of R) x := by
  ext i
  simp [sqMResidueLin, Matrix.mulVec, dotProduct, SqTwAction, SqAnDot_apply]

omit [Fintype I] in
theorem SqMxResidueIntegral [DecidableEq J] {R : I → J → ℤ} {x : J → UnitAddCircle}
    (h : ∀ i, SqAnDot (R i) x = 0) : SqMxIntegral (sqMResidueLin R (SqMxLift x)) := by
  rw [SqMxResidueApply]
  intro i
  rw [SqTwAction, SqAnDot_apply]
  exact SqMxRowIntegral _ _ (h i)

theorem SqMxLiftMass (x : J → UnitAddCircle) :
    SqMxMass (SqMxLift x) = ∑ j, ‖x j‖^2 := by
  apply sum_congr rfl
  intro i _
  rw [SqMxLift, ← sq_abs, SqMxCenterAbs]

theorem SqMxLiftCost [Nonempty J] {x : J → UnitAddCircle} {u : ℝ} (h : sqMAngular x ≤ u) :
    SqMxMass (SqMxLift x) ≤ u * Fintype.card J := by
  rw [SqMxLiftMass]
  rw [sqMAngular,Fintype.expect_eq_sum_div_card] at h
  exact (div_le_iff₀ (by positivity)).mp h

theorem SqMxMassEmb (f : B ↪ J) (x : J → UnitAddCircle) :
    SqMxMass (SqMxLift (x ∘ f)) ≤ SqMxMass (SqMxLift x) := by
  rw [SqMxLiftMass,SqMxLiftMass]
  have he : ∑ j ∈ univ.image f, ‖x j‖^2 = ∑ i, ‖x (f i)‖^2 := sum_image f.injective.injOn
  simp only [Function.comp_apply, ← he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

omit [Fintype B] in
theorem SqMxDecodeWeaken {R : (J → ℝ) →ₗ[ℝ] (I → ℝ)} {f : B → J} {C : Finset (B → ℝ)}
    {L L' U : ℝ} {m : ℕ} (h : SqMxDecode R f C L U m) (hl : L' ≤ L) :
    SqMxDecode R f C L' U m := by
  intro x hi hL
  exact h x hi (fun i => (hL i).trans hl)

theorem SqMxSparseWeaken {A : Type} [Fintype A] {Z : G →+ (J → UnitAddCircle)}
    {P : G → Prop} {H : ℤ} {m m' : ℕ} (h : SqMxSparse A Z P H m)
    (hm : m ≤ m') : SqMxSparse A Z P H m' :=
  fun z l hp hl he => (h z l hp hl he).trans hm



theorem SqMxRowsSparse {A : Type} [Fintype A] [DecidableEq B] [DecidableEq I]
    {Z : G →+ (B ⊕ I → UnitAddCircle)} {P : G → Prop} {H : ℤ} {m n h : ℕ}
    {O L M U : ℝ} {R : I → B ⊕ I → ℤ} {S : Finset (B → ℝ)}
    (hn : Fintype.card A ≤ n) (hH : H ≤ (h : ℤ))
    (hL : (Fintype.card A : ℝ) * (H : ℝ) ≤ L)
    (ho : 0 ≤ O) (hb : (Fintype.card A : ℝ) * (O * M) ≤ U)
    (hm : ∀ g, P g → SqMxMass (SqMxLift (Z g)) ≤ M)
    (hr : ∀ g, P g → ∀ i, SqAnDot (R i) (Z g) = 0)
    (hl : ∀ g, P g → SqMxLift (Z g) ∘ Sum.inl ∈ S)
    (hop : SqAnOperator R O)
    (hd : SqMxDecode (sqMResidueLin R) Sum.inl (SqMxSeries h S n) L U m) :
    SqMxSparse A Z P H m := by
  refine SqMxSparseOfDecode ho hb hm (fun g hg => SqMxResidueIntegral (hr g hg))
    ?_ ?_ (SqMxDecodeWeaken hd hL)
  · intro x
    rw [SqMxResidueApply]
    exact hop x
  · intro z l hp hl'
    exact SqMxSeriesList _ _ hn (fun a => (hl' a).trans hH) (fun a => hl (z a) (hp a))

end




section
open Matrix Finset
open scoped Classical

variable {b k : ℕ} {T : Matrix (Fin b) (Fin b) ℤ} {R : SqTwHalf b}
    {C : SqTwGraph b k} {S : SqTwHalf k}

abbrev SqMxBaseMatrix {b : ℕ} (T : Matrix (Fin b) (Fin b) ℤ) (R : SqTwHalf b) :=
  SqTwAdjoin T (SqMdLeft R) (SqMdRight R)

noncomputable def SqMxBaseList {b : ℕ} (T : Matrix (Fin b) (Fin b) ℤ) (s H n : ℕ) :=
  SqMxList T id s H n

noncomputable def SqMxMixList {b k : ℕ} (T : Matrix (Fin b) (Fin b) ℤ)
    (R : SqTwHalf b) (C : SqTwGraph b k) (s H n : ℕ) :=
  SqMxList (SqMxBaseMatrix T R) (SqMxFold C) s H n

theorem SqMxPartsCover (i : SqTwAlphabet b k) :
    (∃ j, SqTwBaseEmbed j = i) ∨ ∃ j, SqTwMixEmbed j = i := by
  rcases i with ((j | j) | j)
  · exact Or.inl ⟨j,rfl⟩
  · exact Or.inr ⟨Sum.inl j,rfl⟩
  · exact Or.inr ⟨Sum.inr j,rfl⟩

theorem SqMxPutDot {I J G : Type} [Fintype I] [Fintype J] [AddCommGroup G]
    (w : I → ℤ) (x : I ⊕ J → G) :
    SqAnDot (SqTwPut J w) x = SqAnDot w (x ∘ Sum.inl) := by
  simp [SqAnDot, SqTwPut_apply, Fintype.sum_sum_type]

theorem SqMxPrevRow {G : Type} [AddCommGroup G]
    (x : Fin b ⊕ Fin b → G) (i : Fin b) :
    SqAnDot (SqMxBaseMatrix T R (Sum.inl i)) x = SqAnDot (T i) (x ∘ Sum.inl) := by
  rw [SqMxBaseMatrix, SqTwAdjoin_row, SqMxPutDot]

theorem SqMxNextRow (T : Matrix (Fin b) (Fin b) ℤ) (R : SqTwHalf b) (i : Fin b) :
    SqMxBaseMatrix T R (Sum.inr i) = R i := by
  funext j
  cases j <;> rfl


theorem SqMxBaseOperator {Z H : ℝ} (hz : 0 ≤ Z)
    (ht : SqAnOperator T Z) (hr : SqAnOperator R H) :
    SqAnOperator (SqMxBaseMatrix T R) (Z + H) := by
  intro x
  rw [Fintype.sum_sum_type, add_mul]
  simp only [SqMxPrevRow, SqMxNextRow]
  refine add_le_add ((ht _).trans (mul_le_mul_of_nonneg_left ?_ hz)) (hr _)
  change SqPrSq (x ∘ Sum.inl) ≤ SqPrSq x
  rw [SqTwSq_split x]
  exact le_add_of_nonneg_right (SqPrSq_nonneg _)

theorem SqMxPrevKills {G : Type} [AddCommGroup G] {x : SqTwAlphabet b k → G}
    (h : ∀ i, SqAnDot (SqTwMatrix T R C S i) x = 0) (i : Fin b) :
    SqAnDot (T i) ((x ∘ SqTwBaseEmbed) ∘ Sum.inl) = 0 := by
  have he : SqAnDot (SqTwShort (SqTwMatrix T R C S) (Sum.inl i)) x = 0 :=
    h (SqTwB (Sum.inl i))
  rw [SqTwMatrix, SqTwMixed_base_row, SqMxPutDot, SqMxPutDot, SqMxPutDot] at he
  exact he

theorem SqMxBaseKills {G : Type} [AddCommGroup G] {x : SqTwAlphabet b k → G}
    (h : ∀ i, SqAnDot (SqTwMatrix T R C S i) x = 0) (i : Fin b) :
    SqAnDot (R i) (x ∘ SqTwBaseEmbed) = 0 := by
  have he : SqAnDot (SqTwR (SqTwMatrix T R C S) (Sum.inl i)) x = 0 :=
    h (SqTwE (Sum.inl i))
  rwa [SqTwMatrix, SqTwR_base_dot] at he

theorem SqMxBaseMatrixKills {G : Type} [AddCommGroup G] {x : SqTwAlphabet b k → G}
    (h : ∀ i, SqAnDot (SqTwMatrix T R C S i) x = 0) (i : Fin b ⊕ Fin b) :
    SqAnDot (SqMxBaseMatrix T R i) (x ∘ SqTwBaseEmbed) = 0 := by
  rcases i with i|i
  · rw [SqMxPrevRow]; exact SqMxPrevKills h i
  · rw [SqMxNextRow]; exact SqMxBaseKills h i

theorem SqMxMixKills {G : Type} [AddCommGroup G] {x : SqTwAlphabet b k → G}
    (h : ∀ i, SqAnDot (SqTwMatrix T R C S i) x = 0) (i : Fin k) :
    SqAnDot (S i) (x ∘ SqTwMixEmbed) = 0 := by
  have he : SqAnDot (SqTwR (SqTwMatrix T R C S) (Sum.inr i)) x = 0 :=
    h (SqTwE (Sum.inr i))
  rw [SqTwMatrix, SqTwR_mix_dot, SqTwFromCols] at he
  exact he

theorem SqMxGraphEval {G : Type} [AddCommGroup G] {x : SqTwAlphabet b k → G}
    (h : ∀ i, SqAnDot (SqTwMatrix T R C S i) x = 0) (i : Fin k) :
    x (SqTwMixEmbed (Sum.inl i)) = SqAnDot (C i) (x ∘ SqTwBaseEmbed) := by
  have he : SqAnDot (SqTwShort (SqTwMatrix T R C S) (Sum.inr i)) x = 0 :=
    h (SqTwB (Sum.inr i))
  rw [SqTwMatrix, SqTwMixed_graph_row, SqMxPutDot] at he
  have he' : -SqAnDot (C i) (x ∘ SqTwBaseEmbed) + x (SqTwMixEmbed (Sum.inl i)) = 0 := by
    simpa [SqAnDot,Fintype.sum_sum_type, Matrix.one_apply, ite_smul,
      SqTwBaseEmbed, SqTwMixEmbed, sum_neg_distrib] using! he
  exact (neg_add_eq_zero.mp he').symm

theorem SqMxGraphLift {x : SqTwAlphabet b k → UnitAddCircle}
    (h : ∀ i, SqAnDot (SqTwMatrix T R C S i) x = 0) :
    SqMxFold C (SqMxLift (x ∘ SqTwBaseEmbed)) =
      SqMxLift (x ∘ SqTwMixEmbed) ∘ Sum.inl :=
  SqMxFoldLift (y := (x ∘ SqTwMixEmbed) ∘ Sum.inl) C (SqMxGraphEval h)

end




section
open Matrix Finset
open scoped Classical

variable {b k : ℕ} [NeZero b] [NeZero k]
    {T : Matrix (Fin b) (Fin b) ℤ} {R : SqTwHalf b} {C : SqTwGraph b k} {S : SqTwHalf k}
    {O V σ τ : ℝ} {s : ℕ}

omit [NeZero k] in
theorem SqMxRootBaseList {x : SqTwAlphabet b k → UnitAddCircle}
    (ht : T.det ≠ 0) (hop : SqAnOperator T V) (hv : 0 ≤ V)
    (hsize : V * (τ * Fintype.card (Fin b ⊕ Fin b)) ≤ s)
    (hx : sqMAngular (x ∘ SqTwBaseEmbed) ≤ τ)
    (h : ∀ i, SqAnDot (SqTwMatrix T R C S i) x = 0) :
    SqMxLift (x ∘ SqTwBaseEmbed) ∘ Sum.inl ∈ SqMxSyndromes T s id := by
  let f : Fin b ↪ Fin b ⊕ Fin b := ⟨Sum.inl,Sum.inl_injective⟩
  have hm := (SqMxMassEmb f _).trans (SqMxLiftCost hx)
  exact SqMxLiftListed ht hop hv hsize id hm (SqMxPrevKills h)

omit [NeZero k] in
theorem SqMxRootMixList {x : SqTwAlphabet b k → UnitAddCircle}
    (ht : T.det ≠ 0) (hr : (SqMdRight R).det ≠ 0)
    (hop : SqAnOperator T V) (hrp : SqAnOperator R O)
    (hv : 0 ≤ V) (ho : 0 ≤ O)
    (hsize : (V+O) * (τ * Fintype.card (Fin b ⊕ Fin b)) ≤ s)
    (hx : sqMAngular (x ∘ SqTwBaseEmbed) ≤ τ)
    (h : ∀ i, SqAnDot (SqTwMatrix T R C S i) x = 0) :
    SqMxLift (x ∘ SqTwMixEmbed) ∘ Sum.inl ∈
      SqMxSyndromes (SqMxBaseMatrix T R) s (SqMxFold C) := by
  have hdet : (SqMxBaseMatrix T R).det ≠ 0 := by
    rw [SqMxBaseMatrix,SqTwAdjoin_det]
    exact mul_ne_zero ht hr
  rw [← SqMxGraphLift h]
  exact SqMxLiftListed hdet (SqMxBaseOperator hv hop hrp) (add_nonneg hv ho)
    hsize _ (SqMxLiftCost hx) (SqMxBaseMatrixKills h)



theorem SqMxRootSparse {A G : Type} [Fintype A] [AddCommGroup G]
    {n z m H : ℕ} {D : ℤ} {L U : ℝ}
    (π : G →+ UnitAddCircle) (Z : G →+ (SqTwAlphabet b k → UnitAddCircle))
    (Y : G →+ (Fin b ⊕ Fin b → UnitAddCircle))
    (hy : ∀ g, π g = 0 → Y g = Z g ∘ SqTwBaseEmbed)
    (hkills : ∀ g, π g = 0 → ∀ i, SqAnDot (SqTwMatrix T R C S i) (Z g) = 0)
    (ht : T.det ≠ 0) (hr : (SqMdRight R).det ≠ 0)
    (hop : SqAnOperator T V) (hrp : SqAnOperator R O) (hsp : SqAnOperator S O)
    (hv : 0 ≤ V) (ho : 0 ≤ O) (htau : 0 ≤ τ)
    (hsize : (V+O) * (τ * Fintype.card (Fin b ⊕ Fin b)) ≤ s)
    (hn : Fintype.card A ≤ n) (hd : D ≤ (H : ℤ))
    (hl : (Fintype.card A : ℝ) * (D : ℝ) ≤ L)
    (hb : (Fintype.card A : ℝ) * (O * ((4*σ) * Fintype.card (SqTwAlphabet b k))) ≤ U)
    (hm : m+m ≤ z)
    (hd₁ : SqMxDecode (sqMResidueLin R) Sum.inl (SqMxBaseList T s H n) L U m)
    (hd₂ : SqMxDecode (sqMResidueLin S) Sum.inl (SqMxMixList T R C s H n) L U m) :
    SqMxSparse A Z (sqMLow π Z Y σ τ) D z := by
  have hcost (g : G) (hg : sqMLow π Z Y σ τ g) :=
    SqMxLiftCost hg.2.1
  have hcheap (g : G) (hg : sqMLow π Z Y σ τ g) :
      sqMAngular (Z g ∘ SqTwBaseEmbed) ≤ τ := by
    rw [← hy g hg.1]
    exact hg.2.2
  have hs₁ : V * (τ * Fintype.card (Fin b ⊕ Fin b)) ≤ s :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ho) (by positivity)).trans hsize
  refine SqMxSparseWeaken (SqMxSparseJoin Z SqTwBaseEmbed SqTwMixEmbed SqMxPartsCover ?_ ?_) hm
  · refine SqMxRowsSparse hn hd hl ho hb ?_ ?_ ?_ hrp hd₁
    · exact fun g hg => (SqMxMassEmb SqTwBaseEmbed _).trans (hcost g hg)
    · exact fun g hg => SqMxBaseKills (hkills g hg.1)
    · exact fun g hg => SqMxRootBaseList ht hop hv hs₁ (hcheap g hg) (hkills g hg.1)
  · refine SqMxRowsSparse hn hd hl ho hb ?_ ?_ ?_ hsp hd₂
    · exact fun g hg => (SqMxMassEmb SqTwMixEmbed _).trans (hcost g hg)
    · exact fun g hg => SqMxMixKills (hkills g hg.1)
    · exact fun g hg => SqMxRootMixList ht hr hop hrp hv ho hsize (hcheap g hg) (hkills g hg.1)

end




section
open Filter Finset

abbrev SqMxDim (b k : ℕ) := Fintype.card (SqTwAlphabet b k)

theorem SqMxDimEq (b k : ℕ) : SqMxDim b k = 2*b + 2*k := by
  simp only [SqMxDim,SqTwAlphabet,SqTwSlots,Fintype.card_sum,Fintype.card_fin]
  omega

structure SqMxReady (t K : ℕ) (α μ D : ℝ) : Prop where
  scale : SqMxScale t K α μ
  cutoff : 991 ≤ K
  budget : SqAnRowBudget t α D
  rows : SqTwRowsAt t K α D

structure SqMxDims (t K : ℕ) (α D : ℝ) (N d : ℕ) : Prop where
  lo : 4*(t:ℝ)^(α/3) ≤ d
  hi : d ≤ t^K
  full : d ≤ N
  ratio : (N:ℝ) ≤ D*d

variable {α μ D : ℝ} {K t N d : ℕ}

theorem SqMxReadyEventually (hα : 0 < α) (hμ : α ≤ μ) (D : ℝ) (hk : 991 ≤ K) :
    ∀ᶠ t : ℕ in atTop, SqMxReady t K α μ D := by
  filter_upwards [SqMxScaleEventually hα hμ K, SqAnRowBudget_eventually hα D,
    SqTwRowsEventually hα K D] with t hs hb hr
  exact ⟨hs,hk,hb,hr⟩

theorem SqMxDimsFull (h : SqMxDims t K α D N d) : 4*(t:ℝ)^(α/3) ≤ N :=
  h.lo.trans (Nat.cast_le.mpr h.full)

theorem SqMxDimsPositive (h : SqMxDims t K α D N d) (ht : 1 < t) : 0 < d := by
  exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 4*(t:ℝ)^(α/3)) h.lo)

theorem SqMxLimitAdmissible (hs : SqMxReady t K α μ D) (h : SqMxDims t K α D N d) :
    ((SqMxLimit α t N : ℝ)+4)*(t:ℝ)^(α/10) ≤ d := by
  have hp := hs.scale.pos
  have ht := hs.scale.large
  have he := SqAnRowBudget_erase hs.budget hp rfl h.ratio
  have h4 := (SqMxLimitFloor hs.scale (SqMxDimsFull h)).1
  have hsum : SqMxLimit α t N + 4 ≤ SqTgErase (SqMdQ α t) N :=
    (Nat.add_le_add_left h4 _).trans (SqMxLimitErase hs.scale N)
  refine le_trans ?_ he
  exact mul_le_mul (by exact_mod_cast hsum)
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht.le) (by linarith))
    (by positivity) (by positivity)

theorem SqMxListAdmissible (hs : SqMxReady t K α μ D) (h : SqMxDims t K α D N d)
    {w : ℕ} (hw : w ≤ 2*t^K) :
    (SqMxListBound w (SqMxLimit α t N) (t^K) 1102 : ℝ) ≤ Real.exp ((d:ℝ)/8) := by
  have ha := SqMxLimitAdmissible hs h
  have ht := hs.scale.large
  have hα := hs.scale.pos
  have h1 : 1 ≤ (t:ℝ)^(α/10) :=
    Real.one_le_rpow (by exact_mod_cast ht.le) (by linarith)
  have he : SqMxLimit α t N ≤ d := by
    have hh := le_mul_of_one_le_right (by positivity : 0 ≤ (SqMxLimit α t N:ℝ)+4) h1
    exact_mod_cast (show (SqMxLimit α t N:ℝ) ≤ d by linarith only [ha,hh])
  have hl := hs.scale.log
  have hex : 10 ≤ Real.exp (SqMdT t) := by linarith [Real.add_one_le_exp (SqMdT t)]
  exact SqMxListPrice hex hw (he.trans h.hi) (by rw [Nat.cast_pow]; exact hs.scale.exp)
    (by linarith) ((mul_le_mul_of_nonneg_left hs.scale.price (by positivity)).trans ha)


abbrev SqMxPicked (t K N : ℕ) (α : ℝ) {d : ℕ}
    (v : Fin d → ℤ) (C : Finset (Fin d → ℝ)) (R : SqTwHalf d) :=
  sqMRowsChosen R t K N α (sqMDensity α t d) v C ((t:ℝ)^K)
    (SqMxLimit α t N : ℝ) (SqMxLimit α t N)

theorem SqMxPick [NeZero d] (hs : SqMxReady t K α μ D) (h : SqMxDims t K α D N d)
    {w : ℕ} (hw : w ≤ 2*t^K) (v : Fin d → ℤ) (C : Finset (Fin d → ℝ))
    (hc : C.card ≤ SqMxListBound w (SqMxLimit α t N) (t^K) 1102) :
    ∃ R : SqTwHalf d, SqMxPicked t K N α v C R ∧ SqTwStable R (SqTwH α t) := by
  have ht := hs.scale.large
  have ha := hs.scale.pos
  have he : 4 * (t:ℝ)^(α/20) ≤ d := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht.le : 1 ≤ (t:ℝ))
      (show α/20 ≤ α/3 by linarith)) (by norm_num : (0:ℝ) ≤ 4)).trans h.lo
  have hl := (Nat.cast_le.mpr hc).trans (SqMxListAdmissible hs h hw)
  have hm := SqMxLimitAdmissible hs h
  have hr := hs.rows (Fin d) (Fin d)
  rw [Fintype.card_fin] at hr
  exact hr le_rfl h.hi he N h.ratio v C _ _ _ hl (pow_nonneg (Nat.cast_nonneg t) K)
    le_rfl le_rfl hm

end





section
open Matrix

def SqMxSpectral {b k : ℕ} (t : ℕ) (α μ : ℝ)
    (T : Matrix (Fin b) (Fin b) ℤ) (R : SqTwHalf b)
    (C : SqTwGraph b k) (S : SqTwHalf k) : Prop :=
  ∀ {G : Type} [AddCommGroup G]
    (π : G →+ UnitAddCircle) (Z : G →+ (SqTwAlphabet b k → UnitAddCircle))
    (Y : G →+ (Fin b ⊕ Fin b → UnitAddCircle)),
    (∀ g, π g = 0 → Y g = Z g ∘ SqTwBaseEmbed) →
    (∀ g, π g = 0 → ∀ i, SqAnDot (SqTwMatrix T R C S i) (Z g) = 0) →
    ∀ {r e : ℕ}, t = r^1000 → e ≤ 1100 →
    ∀ {σ τ : ℝ}, 0 ≤ σ → σ ≤ SqMxRate α t → 0 ≤ τ → τ ≤ SqMxRate μ t →
      SqMxSparse (Option (Option (Fin e))) Z (sqMLow π Z Y σ τ)
        (SqMxHeight e (2*r^900)) (SqTgErase (SqMdQ α t) (SqMxDim b k))

structure SqMxExtra {b k : ℕ} (t K : ℕ) (α μ : ℝ) (Q : SqTwGraph b k → Prop)
    (T : Matrix (Fin b) (Fin b) ℤ) (v : Fin b → ℤ)
    (R : SqTwHalf b) (C : SqTwGraph b k) (S : SqTwHalf k) : Prop where
  base : SqMxPicked t K (SqMxDim b k) α v
    (SqMxBaseList T (SqMxLimit α t (SqMxDim b k)) (t^K) 1102) R
  mix : SqMxPicked t K (SqMxDim b k) α 0
    (SqMxMixList T R C (SqMxLimit α t (SqMxDim b k)) (t^K) 1102) S
  graph : Q C
  sparse : SqMxSpectral t α μ T R C S

variable {b k t K : ℕ} {α μ D F : ℝ} {T : Matrix (Fin b) (Fin b) ℤ}
    {v : Fin b → ℤ} {R : SqTwHalf b} {C : SqTwGraph b k} {S : SqTwHalf k}

theorem SqMxCertified [NeZero b] [NeZero k]
    (h : SqMxReady t K α μ D) (hb : SqMxDims t K α D (SqMxDim b k) b)
    (ht : T.det ≠ 0) (hop : SqAnOperator T ((t:ℝ)^(μ/10)))
    (hr : SqMxPicked t K (SqMxDim b k) α v
      (SqMxBaseList T (SqMxLimit α t (SqMxDim b k)) (t^K) 1102) R)
    (hs : SqMxPicked t K (SqMxDim b k) α 0
      (SqMxMixList T R C (SqMxLimit α t (SqMxDim b k)) (t^K) 1102) S) :
    SqMxSpectral t α μ T R C S := by
  intro G _ π Z Y hy hkills r e htr he σ τ hσ hall hτ hbase
  have hn : Fintype.card (Option (Option (Fin e))) ≤ 1102 := by
    simp only [Fintype.card_option,Fintype.card_fin]
    omega
  have hd : Fintype.card (Fin b ⊕ Fin b) ≤ SqMxDim b k := by
    rw [Fintype.card_sum,Fintype.card_fin,SqMxDimEq]
    omega
  have hp' (n : ℕ) (hn' : n ≠ 0) (hn'' : t = r^n) : 1 ≤ r := by
    by_contra! h0
    have hu := h.scale.large
    rw [hn'',show r = 0 by omega,zero_pow hn'] at hu
    omega
  have hp := hp' 1000 (by decide) htr
  obtain ⟨hheight,hl⟩ := SqMxDetPrice he htr hp h.cutoff h.scale.det
  have ha := SqMxDimsFull hb
  have hsize := SqMxLimitBase h.scale ha hd hτ hbase
  have hu := SqMxLimitAll h.scale ha hn hσ hall
  have ho : 0 ≤ SqTwH α t := by unfold SqTwH; positivity
  exact SqMxRootSparse π Z Y hy hkills ht hr.sized.1.det hop
    hr.sized.2 hs.sized.2 (by positivity) ho hτ hsize hn hheight hl hu
    (SqMxLimitErase h.scale _) hr.decode hs.decode

theorem SqMxSupply {Q : SqTwGraph b k → Prop}
    (h : SqMxReady t K α μ D) (hb : SqMxDims t K α D (SqMxDim b k) b)
    (hk : SqMxDims t K α D (SqMxDim b k) k)
    (hgraph : ∃ C : SqTwGraph b k, SqAnOperator C F ∧ Q C) (m : ℕ) :
    SqTwSupply b k m (t^K) ((t:ℝ)^(μ/10)) (SqTwH α t) F (SqMxExtra t K α μ Q) := by
  intro T v ht hop
  let _ : NeZero b := ⟨(SqMxDimsPositive hb h.scale.large).ne'⟩
  let _ : NeZero k := ⟨(SqMxDimsPositive hk h.scale.large).ne'⟩
  have hw := Nat.mul_le_mul_left 2 hb.hi
  let s := SqMxLimit α t (SqMxDim b k)
  obtain ⟨R,hr,hr'⟩ := SqMxPick h hb hw v (SqMxBaseList T s (t^K) 1102)
    (SqMxListCard T id s (t^K) 1102 (by rw [Fintype.card_fin]; omega))
  obtain ⟨C,hc,hQ⟩ := hgraph
  obtain ⟨S,hs,hs'⟩ := SqMxPick h hk hw 0 (SqMxMixList T R C s (t^K) 1102)
    (SqMxListCard (SqMxBaseMatrix T R) (SqMxFold C) s (t^K) 1102
      (by rw [Fintype.card_sum,Fintype.card_fin]; omega))
  exact ⟨R,C,S,⟨SqTwRows_rightOK hr hr',hc,SqTwRows_rightOK hs hs'⟩,
    ⟨hr,hs,hQ,SqMxCertified h hb ht.det_ne hop hr hs⟩⟩

end





section
open Filter

abbrev SqMxLevels (t c : ℕ) (μ : ℕ → ℝ) (α : ℝ) {b k : ℕ → ℕ}
    (Q : ∀ i, SqTwGraph (b i) (k i) → Prop) : SqTwExtra b k :=
  fun i => SqMxExtra t c α (μ i) (Q i)

structure SqMxSchedule (J n D A c t : ℕ) (B K : ℕ → ℕ) (μ : ℕ → ℝ) (α : ℝ) : Prop where
  tower : SqTwSchedule J n D A c t B K μ α
  ready : ∀ i < J, SqMxReady t c α (μ i) (2+2*A)
  dims : ∀ i < J,
    let b := SqTwCount B t i
    let k := SqTwCount K t i
    SqMxDims t c α (2+2*A) (SqMxDim b k) b ∧ SqMxDims t c α (2+2*A) (SqMxDim b k) k

variable {J n D A c t : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqMxScheduleEventually (h : SqTwConstants J n D A B K μ α) (hc : 991 ≤ c) :
    ∀ᶠ t : ℕ in atTop, SqMxSchedule J n D A c t B K μ α := by
  have hr := SqTwEventually_lt fun i hi =>
    SqMxReadyEventually h.exponents.pos (h.exponents.low i hi) (2+2*(A:ℝ)) hc
  have hw := SqTwWidth_eventually (by linarith [h.small] : α/3 < 1) 4
  filter_upwards [SqTwSchedule_eventually h (by omega : 2 ≤ c),hr,hw] with t hs hh ha
  refine ⟨hs,hh,?_⟩
  intro i hi
  obtain ⟨he,hb,hk⟩ := hs.sizes i hi
  have h₁ : 4*(t:ℝ)^(α/3) ≤ SqTwCount B t i :=
    ha.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (h.pos i hi)))
  have h₂ : 4*(t:ℝ)^(α/3) ≤ SqTwCount K t i := by
    rw [he]
    exact h₁.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ h.ratio))
  exact ⟨⟨h₁,hb.high,by rw [SqMxDimEq]; omega,hb.slots⟩,
    ⟨h₂,hk.high,by rw [SqMxDimEq]; omega,hk.slots⟩⟩

theorem SqMxSchedulePower (h : SqTwConstants J n D A B K μ α) (hc : 991 ≤ c) :
    ∀ᶠ R : ℕ in atTop, SqMxSchedule J n D A c (R^1000) B K μ α :=
  (tendsto_pow_atTop (by decide : (1000:ℕ) ≠ 0)).eventually (SqMxScheduleEventually h hc)

theorem SqMxChoices (h : SqMxSchedule J n D A c t B K μ α)
    {Q : ∀ i, SqTwGraph (SqTwCount B t i) (SqTwCount K t i) → Prop}
    (hg : ∀ i < J, ∃ C, SqAnOperator C (SqTwF μ t i) ∧ Q i C) :
    SqTwChoices J D t (t^c) μ α (SqMxLevels t c μ α Q) := by
  intro i hi
  exact SqMxSupply (h.ready i hi) (h.dims i hi).1 (h.dims i hi).2 (hg i hi) _

theorem SqMxConstruct (h : SqMxSchedule J n D A c t B K μ α)
    {Q : ∀ i, SqTwGraph (SqTwCount B t i) (SqTwCount K t i) → Prop}
    (hg : ∀ i < J, ∃ C, SqAnOperator C (SqTwF μ t i) ∧ Q i C) :
    ∃ X, SqTwRealized J D t (t^c) μ α (SqMxLevels t c μ α Q) X :=
  SqTwConstruct_counts h.tower.ready h.tower.cutoff h.tower.fixedBounds.ranks (SqMxChoices h hg)

end




section
open Filter Finset

section

variable {α R δ : ℝ} {a d t C : ℕ}

structure SqMdRegime (α δ : ℝ) (t C d a : ℕ) : Prop where
  growth : 1 ≤ SqMdT t
  cap : 0 < t^C
  size : ((t^C:ℕ):ℝ) ≤ Real.exp (SqMdT t)
  density : 0 < δ
  width : 10^10 * SqMdT t * (SqMdT t/δ) ≤ d
  alphabet : (a:ℝ) ≤ Real.exp (SqMdT t)
  word : SqMdReady (SqMdQ α t) (SqMdB α t) (t^C) (SqMdT t/δ/a)

theorem SqMdRegime_eventually (hα : 0 < α) (hα' : α ≤ 1) (hC : 0 < C) (hR : 0 ≤ R) :
    ∀ᶠ t : ℕ in atTop, ∀ (d a : ℕ) (δ : ℝ), 0 < a → (a:ℝ) ≤ R*d → a ≤ t^C →
      0 < δ → (t:ℝ)^(α/20) ≤ 2*(d*δ) → d*δ ≤ 2*(t:ℝ)^(α/20) →
      SqMdRegime α δ t C d a := by
  filter_upwards [SqMdReady_eventually hα hα' hC hR, SqMdMatrix_scale hα, SqMdExp_poly C,
    SqMdLog_eventually 1, eventually_gt_atTop (0:ℕ)] with t hq hd he hl ht
  intro d a δ ha har hat hδ h₁ h₂
  rw [← Nat.cast_pow] at he
  exact ⟨one_le_pow₀ hl, pow_pos ht _, he, hδ, hd d δ hδ h₁,
    (Nat.cast_le.mpr hat).trans he, hq d a δ ha har hδ h₂⟩

lemma SqMdRegime_failure (C : ℕ) :
    ∀ᶠ t : ℕ in atTop, Real.exp (-(5*SqMdT t)) ≤ 1 / (t:ℝ)^C := by
  filter_upwards [SqMdExp_poly C, SqMdLog_eventually 1, eventually_gt_atTop (0:ℕ)]
    with t hc hl ht
  have hh : 0 ≤ SqMdT t := pow_nonneg (by linarith) _
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (hc.trans (Real.exp_le_exp.mpr (by linarith)))

variable {B I K Ω : Type*} [Fintype B] [Fintype I] [Fintype K] [Fintype Ω]
  [DecidableEq B] [DecidableEq I] [DecidableEq K] [Nonempty Ω]
  {m H : ℕ} {ξ : Ω → ℤ} {A : Matrix B B ℤ} {v : B → ℤ}

theorem SqMdCampaign_prob
    (p : SqMdRegime α δ t C (Fintype.card I) a) (ha : Fintype.card B + Fintype.card I ≤ a)
    (v : B → ℤ) (hs : SqMdSparse ξ δ) (X : I → B ⊕ I → ℤ) :
    SqAnProb (fun w => SqMdFails (SqMdBaseFamily I v) (t^C) (SqMdT t/δ) (SqMdRows ξ X w))
      ≤ Real.exp (-(5*SqMdT t)) := by
  refine SqMdBase_prob v hs X p.growth p.cap p.size p.density ?_ p.width ?_
  · rw [mul_div_cancel₀ _ p.density.ne']
  · rw [← Nat.cast_add]
    exact (Nat.cast_le.mpr ha).trans p.alphabet




theorem SqMdCampaign [Nonempty B]
    (p : SqMdRegime α δ t C (Fintype.card I) (Fintype.card (((B ⊕ I) ⊕ K) ⊕ K)))
    (hs : SqMdSparse ξ δ) (X : I → B ⊕ I → ℤ) (hA : SqTwLocal A m H v) (hc : t^C ≤ H)
    {P : (I → B ⊕ I → Ω) → Prop} (hP : Real.exp (-(5*SqMdT t)) < SqAnProb P) :
    ∃ ω, P ω ∧
      let R := SqMdRows ξ X ω
      (SqMdRight R).det ≠ 0 → SqTwRough H (SqMdRight R).det.natAbs →
      Nat.Coprime m (SqMdRight R).det.natAbs →
      ∀ (G : Matrix K (B ⊕ I) ℤ) (U V : Matrix K K ℤ), V.det ≠ 0 →
      SqTwRough H V.det.natAbs → Nat.Coprime m V.det.natAbs →
      (∃ w z, SqTwLocal (SqMdTowerMatrix A R G U V) m H (SqMdTowerEval v w G z)) ∧
      ∀ ρ, SqTwKills (SqMdTowerMatrix A R G U V) m ρ → SqTwPrimitive m ρ →
        ∃ γ, SqMdSpread ρ m (t^C) γ ∧ SqMdReady (SqMdQ α t) (SqMdB α t) (t^C) γ := by
  have ha : Fintype.card B + Fintype.card I ≤ Fintype.card (((B ⊕ I) ⊕ K) ⊕ K) := by
    simp only [Fintype.card_sum]
    omega
  have hex : ∃ ω, P ω ∧
      ¬ SqMdFails (SqMdBaseFamily I v) (t^C) (SqMdT t/δ) (SqMdRows ξ X ω) := by
    by_contra! h
    exact hP.not_ge ((SqAnProb_mono h).trans (SqMdCampaign_prob p ha v hs X))
  obtain ⟨ω,hω,hx⟩ := hex
  refine ⟨ω,hω,?_⟩
  intro R hR hr hu G U V hV hv hw
  have hg : SqMdT t/δ/Fintype.card (((B ⊕ I) ⊕ K) ⊕ K) *
      Fintype.card (((B ⊕ I) ⊕ K) ⊕ K) ≤ SqMdT t/δ := by
    rw [div_mul_cancel₀ _ (by positivity)]
  obtain ⟨he,h⟩ := SqMdTower_spread hA hc hR hr hu hx G U V hV hv hw hg
  exact ⟨he, fun ρ hρ hp => ⟨_,h ρ hρ hp,p.word⟩⟩

end
end




section
open Filter Finset
open scoped BigOperators Classical

section

variable {b k t C : ℕ} {α D : ℝ}

noncomputable def SqMdLayerGap (α : ℝ) (t b k : ℕ) :=
  SqMdT t / sqMDensity α t b / (Fintype.card (SqTwAlphabet b k):ℝ)

def SqMdLayerRates (α D : ℝ) (t C : ℕ) : Prop :=
  ∀ b k, 0 < b → (Fintype.card (SqTwAlphabet b k):ℝ) ≤ D*b →
    SqMdReady (SqMdQ α t) (SqMdB α t) (t^C) (SqMdLayerGap α t b k)

theorem SqMdLayerRates_eventually (ha : 0 < α) (ha' : α ≤ 1) (hc : 0 < C) (hd : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop, SqMdLayerRates α D t C := by
  filter_upwards [SqMdReady_eventually ha ha' hc hd, eventually_ge_atTop (1:ℕ)] with t h ht
  intro b k hb hsize
  have hh : 1 ≤ (t:ℝ)^(α/20) :=
    Real.one_le_rpow (by exact_mod_cast ht) (div_nonneg ha.le (by norm_num))
  obtain ⟨_,hp,hδ⟩ := sqMDegree_bounds hb hh
  have : NeZero b := ⟨hb.ne'⟩
  exact h b _ _ Fintype.card_pos hsize hδ hp

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {l L : ℕ}
    {Z H F U : ℝ} {P : SqTwProperty b k} {X : SqTwLayer b k}

theorem SqMdInstalled_spread
    (hx : SqTwGood p l L Z H F U P X)
    (hb : 0 < b)
    (hs : ¬ SqMdFails (SqMdBaseFamily (Fin b) X.v) (t^C)
      (SqMdT t/sqMDensity α t b) X.R) :
    SqMdSpread X.val (SqTwProduct p ^ l) (t^C) (SqMdLayerGap α t b k) := by
  have : NeZero b := ⟨hb.ne'⟩
  have hk := hx.full.kills
  unfold SqTwLayer.mat SqTwMatrix SqMdTowerMatrix SqTwLayer.val SqMdTowerEval at hk
  have h₁ := ((SqTwKills_adjoin_iff ..).mp hk).1
  have h₂ := ((SqTwKills_adjoin_iff ..).mp h₁).1
  let e : (Fin b ⊕ Fin b) ↪ SqTwAlphabet b k :=
    ⟨fun x => .inl (.inl x),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  apply SqMdBase_spread hx.base.pos hx.base.primitive (SqMdLeftRight h₂) hs e X.val
    (fun _ => rfl)
  rw [SqMdLayerGap,div_mul_cancel₀ _ (by positivity)]

theorem SqMdInstalled
    (hx : SqTwGood p l L Z H F U P X)
    (hb : 0 < b) (hsize : (Fintype.card (SqTwAlphabet b k):ℝ) ≤ D*b)
    (h : SqMdLayerRates α D t C)
    (hs : ¬ SqMdFails (SqMdBaseFamily (Fin b) X.v) (t^C)
      (SqMdT t/sqMDensity α t b) X.R) :
    ∃ γ, SqMdSpread X.val (SqTwProduct p ^ l) (t^C) γ ∧
      SqMdReady (SqMdQ α t) (SqMdB α t) (t^C) γ :=
  ⟨_,SqMdInstalled_spread hx hb hs,h b k hb hsize⟩

theorem SqMdInstalled_chosen {M : Finset (Fin b → ℝ)} {N n : ℕ} {x y : ℝ}
    (hx : SqTwGood p l L Z H F U P X)
    (hb : 0 < b) (hsize : (Fintype.card (SqTwAlphabet b k):ℝ) ≤ D*b)
    (h : SqMdLayerRates α D t C)
    (hs : sqMRowsChosen X.R t C N α (sqMDensity α t b) X.v M x y n) :
    ∃ γ, SqMdSpread X.val (SqTwProduct p ^ l) (t^C) γ ∧
      SqMdReady (SqMdQ α t) (SqMdB α t) (t^C) γ :=
  SqMdInstalled hx hb hsize h hs.spread

end
end





section
open Filter

structure SqTwInputs (J n D A c t : ℕ) (B K : ℕ → ℕ) (μ : ℕ → ℝ) (α : ℝ) : Prop where
  mx : SqMxSchedule J n D A c t B K μ α
  rates : SqMdLayerRates α (2+2*A) t c

section
variable {J n D A c t R i : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqTwInputs_eventually (h : SqTwConstants J n D A B K μ α) (hc : 991 ≤ c) :
    ∀ᶠ t : ℕ in atTop, SqTwInputs J n D A c t B K μ α := by
  filter_upwards [SqMxScheduleEventually h hc,
    SqMdLayerRates_eventually h.exponents.pos h.small (by omega : 0 < c)
      (by positivity : 0 ≤ 2+2*(A:ℝ))] with t hs hr
  exact ⟨hs,hr⟩

theorem SqTwInputs_power (h : SqTwConstants J n D A B K μ α) (hc : 991 ≤ c) :
    ∀ᶠ R : ℕ in atTop, SqTwInputs J n D A c (R^1000) B K μ α :=
  (tendsto_pow_atTop (by decide : (1000:ℕ) ≠ 0)).eventually (SqTwInputs_eventually h hc)

theorem SqTwInputs_card (h : SqTwInputs J n D A c t B K μ α) (hi : i < J) :
    (SqTwSize B K t i:ℝ)*Real.log t ≤ SqTwSizeConst J B K*t ∧
      (t:ℝ) ≤ 1*SqTwSize B K t i*Real.log t := by
  rw [one_mul]
  exact (SqTwSize_band h.mx.tower.fixedBounds h.mx.tower.ready.large hi).symm

variable {P : SqTwExtra (SqTwCount B t) (SqTwCount K t)}
  {X : SqTwLayers (SqTwCount B t) (SqTwCount K t)}

theorem SqTwInputs_moduli (h : SqTwInputs J n D A c t B K μ α)
    (hx : SqTwRealized J D t (t^c) μ α P X) (hi : i < J)
    (hs : ¬SqMdFails (SqMdBaseFamily (Fin (SqTwCount B t i)) (X i).v) (t^c)
      (SqMdT t/sqMDensity α t (SqTwCount B t i)) (X i).R) :
    ∃ γ, SqMdSpread (X i).val (SqTwG α D t ^ (J-i)) (t^c) γ ∧
      SqMdReady (SqMdQ α t) (SqMdB α t) (t^c) γ :=
  SqMdInstalled (hx i hi).good (h.mx.tower.sizes i hi).2.1.pos (h.mx.dims i hi).1.ratio h.rates hs

theorem SqTwInputs_gaps (h : SqTwInputs J n D A c t B K μ α)
    (hx : SqTwRealized J D t (t^c) μ α P X)
    (hs : ∀ j : Fin J, ¬SqMdFails
      (SqMdBaseFamily (Fin (SqTwCount B t j.val)) (X j.val).v) (t^c)
      (SqMdT t/sqMDensity α t (SqTwCount B t j.val)) (X j.val).R) :
    ∃ γ : Fin J → ℝ, (∀ j : Fin J, SqMdSpread (X j.val).val (SqTwG α D t ^ (J-j.val))
      (t^c) (γ j)) ∧ ∀ j, SqMdReady (SqMdQ α t) (SqMdB α t) (t^c) (γ j) := by
  choose γ hg hr using fun j : Fin J => SqTwInputs_moduli h hx j.isLt (hs j)
  exact ⟨γ,hg,hr⟩

end
end





section
open Matrix Filter

section
variable {J n D A c t i : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}
    {Q : ∀ j, SqTwGraph (SqTwCount B t j) (SqTwCount K t j) → Prop}
    {X : SqTwLayers (SqTwCount B t) (SqTwCount K t)}

theorem SqTwInstalled_angular (h : SqTwInputs J n D A c t B K μ α)
    (hx : SqTwRealized J D t (t^c) μ α (SqMxLevels t c μ α Q) X) (hi : i < J) :
    SqAnRobust (SqTwR (X i).mat) (SqTgErase (SqMdQ α t) (SqTwSize B K t i))
      (SqAnFixedDeletion α c) ∧
    SqAnOperator (SqTwR (X i).mat) (SqTwH α t) ∧
    (∀ x : SqTwAlphabet (SqTwCount B t i) (SqTwCount K t i) → ℝ,
      (∀ j, x (SqTwE j) = 0) → ∀ y, SqPrSq x ≤ 5/4 *
        SqPrSq (x + SqAnRowCombination (SqTwR (X i).mat) y)) := by
  let _ : NeZero (SqTwCount B t i) := ⟨(h.mx.tower.sizes i hi).2.1.pos.ne'⟩
  let _ : NeZero (SqTwCount K t i) := ⟨(h.mx.tower.sizes i hi).2.2.pos.ne'⟩
  have ha := (hx i hi).good.extra
  obtain ⟨hs,ho⟩ := SqTwChosen_sized (Y := X i) ha.base.sized ha.mix.sized
  exact ⟨hs.robust,ho,hs.limit⟩

theorem SqTwInstalled (h : SqTwInputs J n D A c t B K μ α)
    (hq : ∀ i < J, ∃ C, SqAnOperator C (SqTwF μ t i) ∧ Q i C) :
    ∃ (X : SqTwLayers (SqTwCount B t) (SqTwCount K t)) (γ : Fin J → ℝ),
      SqTwRealized J D t (t^c) μ α (SqMxLevels t c μ α Q) X ∧
      sqMLinks (SqTwG α D t) (fun j : Fin J => (X j.val).val) ∧
      (∀ j : Fin J, SqMdSpread (X j.val).val (SqTwG α D t ^ (J-j.val)) (t^c) (γ j)) ∧
      (∀ j, SqMdReady (SqMdQ α t) (SqMdB α t) (t^c) (γ j)) := by
  obtain ⟨X,hx⟩ := SqMxConstruct h.mx hq
  obtain ⟨γ,hg,hr⟩ := SqTwInputs_gaps h hx (fun j => (hx j.val j.isLt).good.extra.base.spread)
  exact ⟨X,γ,hx,SqTwRealized_links hx,hg,hr⟩

end
end





section
open Matrix

abbrev SqMxWords (b k t : ℕ) (μ : ℝ) :=
  Fin k → sqMRow (Fin b ⊕ Fin b) (SqMdQ μ t)

noncomputable def SqMxMesh (r : ℕ) := 1/(r:ℝ)^15000

def SqMxRich {b k t : ℕ} {μ : ℝ} (r : ℕ) (w : SqMxWords b k t μ) : Prop :=
  ∀ e ≤ 1100, sqMRich e (Nat.sqrt r) (r^900) (SqMxMesh r) (SqMxRate μ t) w

noncomputable def SqMxWordMatrix {b k L : ℕ}
    (w : Fin k → sqMRow (Fin b ⊕ Fin b) L) : SqTwGraph b k :=
  Matrix.of fun i => SqAnWord (w i)

def SqMxGraphAt (r t : ℕ) (μ : ℝ) (b k : ℕ) : Prop :=
  ∃ w : SqMxWords b k t μ, SqMxRich r w ∧
    SqAnOperator (SqMxWordMatrix w) ((t:ℝ)^(3*μ))

def SqMxGood {b k : ℕ} (r t : ℕ) (μ : ℝ) (C : SqTwGraph b k) : Prop :=
  ∃ w : SqMxWords b k t μ, C = SqMxWordMatrix w ∧ SqMxRich r w

variable {b k r t K : ℕ} {α μ D : ℝ}

theorem SqMxGoodGraph (h : SqMxGraphAt r t μ b k) :
    ∃ C : SqTwGraph b k, SqAnOperator C ((t:ℝ)^(3*μ)) ∧ SqMxGood r t μ C := by
  obtain ⟨w,hrich,hop⟩ := h
  exact ⟨_,hop,w,rfl,hrich⟩

theorem SqMxWordsSupply (h : SqMxReady t K α μ D) (hb : SqMxDims t K α D (SqMxDim b k) b)
    (hk : SqMxDims t K α D (SqMxDim b k) k) (hg : SqMxGraphAt r t μ b k) (m : ℕ) :
    SqTwSupply b k m (t^K) ((t:ℝ)^(μ/10)) (SqTwH α t) ((t:ℝ)^(3*μ))
      (SqMxExtra t K α μ (SqMxGood r t μ)) :=
  SqMxSupply h hb hk (SqMxGoodGraph hg) m


theorem SqMxFixedSupply (h : SqMxReady t K α μ D) (hb : SqMxDims t K α D (SqMxDim b k) b)
    (hk : SqMxDims t K α D (SqMxDim b k) k) (w : SqMxWords b k t μ)
    (hop : SqAnOperator (SqMxWordMatrix w) ((t:ℝ)^(3*μ))) (m : ℕ) :
    SqTwSupply b k m (t^K) ((t:ℝ)^(μ/10)) (SqTwH α t) ((t:ℝ)^(3*μ))
      (SqMxExtra t K α μ (fun C => C = SqMxWordMatrix w)) :=
  SqMxSupply (Q:=fun C => C = SqMxWordMatrix w) h hb hk ⟨_,hop,rfl⟩ m

end






section
open Matrix

variable {b k t K r m L : ℕ} {α μ : ℝ} {T : Matrix (Fin b) (Fin b) ℤ}
    {v : Fin b → ℤ} {R : SqTwHalf b} {C : SqTwGraph b k} {S : SqTwHalf k}
    {ρ : SqTwAlphabet b k → ℤ} {Q : SqTwGraph b k → Prop}

theorem SqMxRateNonneg (α : ℝ) (t : ℕ) : 0 ≤ SqMxRate α t := by
  unfold SqMxRate
  positivity

theorem SqMxCodeSparse (h : SqMxExtra t K α μ Q T v R C S)
    (htr : t = r^1000) (a : SqTwKills (SqTwMatrix T R C S) m ρ)
    (q : ℕ) {e : ℕ} (he : e ≤ 1100) :
    SqMxSparse (Option (Option (Fin e))) (sqMCodeZ a q)
      (sqMLow (sqMCodePi a q) (sqMCodeZ a q) (sqMCodeBaseRead a q SqTwBaseEmbed)
        (SqMxRate α t) (SqMxRate μ t))
      (SqMxHeight e (2*r^900)) (SqTgErase (SqMdQ α t) (SqMxDim b k)) :=
  h.sparse _ _ _ (fun _ _ => rfl) sqMCode_rows htr he
    (SqMxRateNonneg α t) le_rfl (SqMxRateNonneg μ t) le_rfl

theorem SqMxCodeFeed [NeZero k]
    (a : SqTwKills (SqTwMatrix T R C S) m ρ)
    {w : Fin k → sqMRow (Fin b ⊕ Fin b) L} (hw : C = SqMxWordMatrix w)
    (q : ℕ) {σ : ℝ} (hsize : σ * (SqMxDim b k:ℝ) ≤ 1/16000 * (k:ℝ)) :
    sqMFeed (sqMCodePi a q) (sqMCodeZ a q) (sqMCodeBaseRead a q SqTwBaseEmbed) w σ := by
  subst C
  let f : Fin k → SqTwAlphabet b k := fun i => SqTwMixEmbed (Sum.inl i)
  have hf : Function.Injective f := SqTwMixEmbed.injective.comp Sum.inl_injective
  refine sqMFeedOfInj hf ?_ (by rw [Fintype.card_fin]; exact hsize)
  intro x hx i
  have he := SqMxGraphEval (sqMCode_rows x hx) i
  exact he.trans (SqAnWord_eval (w i) _)

end




section
open Matrix



def SqTwRichGraph {b k : ℕ} (R t : ℕ) (μ : ℝ) (C : SqTwGraph b k) : Prop :=
  ∃ words : Fin k → sqMRow (Fin b ⊕ Fin b) ⌊(t:ℝ)^μ⌋₊,
    Matrix.of (SqAnWord ∘ words) = C ∧
    ∀ l ≤ 1100, sqMRich l (Nat.sqrt R) (R^900) (1/(R:ℝ)^15000) (1/(t:ℝ)^(μ/2)) words

abbrev SqTwRichLevels (R t c : ℕ) (μ : ℕ → ℝ) (α : ℝ) (b k : ℕ → ℕ) : SqTwExtra b k :=
  SqMxLevels t c μ α (fun i => SqTwRichGraph R t (μ i))

section
variable {b k R t q m : ℕ} {α μ : ℝ} {C : SqTwGraph b k}

theorem SqTwRichGraph_iff : SqTwRichGraph R t μ C ↔ SqMxGood R t μ C := by
  constructor <;> rintro ⟨words,hw,hh⟩ <;> exact ⟨words,hw.symm,hh⟩

theorem SqTwRichGraph_exists :
    (∃ C : SqTwGraph b k, SqAnOperator C ((t:ℝ)^(3*μ)) ∧ SqTwRichGraph R t μ C) ↔
      SqMxGraphAt R t μ b k := by
  constructor
  · rintro ⟨C,hC,w,rfl,hw⟩
    exact ⟨w,hw,hC⟩
  intro h
  obtain ⟨C,hC,hg⟩ := SqMxGoodGraph h
  exact ⟨C,hC,SqTwRichGraph_iff.mpr hg⟩

theorem SqTwFeed_cost (hb : b ≤ k) (hσ : SqMxRate α t ≤ 1/64000) :
    SqMxRate α t * (SqMxDim b k:ℝ) ≤ 1/16000 * (k:ℝ) := by
  have hh : SqMxDim b k ≤ 4*k := by rw [SqMxDimEq]; omega
  have he : (SqMxDim b k:ℝ) ≤ 4*k := by exact_mod_cast hh
  exact (mul_le_mul hσ he (Nat.cast_nonneg _) (by norm_num)).trans_eq (by ring)

theorem SqTwCode_feed [NeZero k] {Y : SqTwLayer b k} {L : ℕ}
    (h : SqTwKills Y.mat m Y.val) {words : Fin k → sqMRow (Fin b ⊕ Fin b) L}
    (hw : Matrix.of (SqAnWord ∘ words) = Y.C) (hb : b ≤ k) (hσ : SqMxRate α t ≤ 1/64000) :
    sqMFeed (sqMCodePi h q) (sqMCodeZ h q) (sqMCodeBaseRead h q SqTwBaseEmbed)
      words (SqMxRate α t) :=
  SqMxCodeFeed h hw.symm q (SqTwFeed_cost hb hσ)

end
end




section
open Matrix Finset

section
variable {ι J : Type*} [Fintype ι] [Fintype J] {L : ℝ}

theorem SqTwRow_energy {A : ι → J → ℤ} (h : SqAnOperator A L) (hl : 0 ≤ L) (i : ι) :
    ∑ j, (A i j:ℝ)^2 ≤ L := by
  let x (j : J) := (A i j:ℝ)
  have he : SqAnDot (A i) x = SqPrSq x := by simp [SqAnDot_apply,SqPrSq,x,pow_two]
  have hu := (single_le_sum (s := univ) (f := fun a => SqAnDot (A a) x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans (h x)
  rw [he,pow_two] at hu
  change _ ≤ L * SqPrSq x at hu
  rcases (SqPrSq_nonneg x).eq_or_lt with hz | hp
  · exact hz.ge.trans hl
  exact le_of_mul_le_mul_right hu hp

end

section
variable {R N e : ℕ} {D : ℝ}



set_option maxRecDepth 16384 in
theorem SqTwIsolate_small (hr : 2 ≤ R) (he : e ≤ R)
    (hd' : D ≤ R) (hn : N ≤ R^1000) :
    (R:ℝ)^4 * (D * ((N:ℝ) * ((e:ℝ)*(1/(R:ℝ)^520)*(1/2))^2)) < 1 := by
  have hp := SqAnGrid_cast hr
  have he' : (e:ℝ) ≤ R := by exact_mod_cast he
  have hn' : (N:ℝ) ≤ (R:ℝ)^1000 := by exact_mod_cast hn
  have hv : (e:ℝ)*(1/(R:ℝ)^520)*(1/2) ≤ (R:ℝ)/(R:ℝ)^520 := by
    refine le_trans (mul_le_of_le_one_right (by positivity) (by norm_num)) ?_
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right he' (by positivity)
  have hs := pow_le_pow_left₀ (by positivity) hv 2
  have hh := mul_le_mul hn' hs (sq_nonneg _) (by positivity)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul hd' hh (by positivity) (by positivity)) (by positivity)) ?_
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity),
    ← pow_add, ← pow_succ', ← pow_add, ← pow_mul]
  exact pow_lt_pow_right₀ hp (by decide)

end

section
variable {b k m q R z e : ℕ} {Y : SqTwLayer b k} {D : ℝ}

set_option maxRecDepth 16384 in
theorem SqTwCode_isolate (a : SqTwKills Y.mat m Y.val) (hd : Y.mat.det ≠ 0)
    (ho : SqAnOperator Y.mat ((R:ℝ)^4)) (hb : SqAnRobust (SqTwR Y.mat) z D)
    (hr : 2 ≤ R) (he : e ≤ R) (hc : 0 ≤ D) (hc' : D ≤ R)
    (hn : SqMxDim b k ≤ R^1000) :
    sqMIsolate (sqMCodePi a q) (sqMCodeZ a q) z ((e:ℝ)*(1/(R:ℝ)^520)*(1/2)) := by
  apply sqMIsolateOfRobust (A := Y.mat) hb hc (by positivity : 0 ≤ (R:ℝ)^4)
    (SqTwIsolate_small hr he hc' hn)
  · exact fun x hx i => sqMCode_rel x hx _ (SqTwRows_row Y.mat (SqTwE i))
  · exact sqMCode_rows
  · exact SqTwRow_energy ho (by positivity)
  · intro x hx
    apply SqMxActionInjective hd
    rw [show SqTwAction Y.mat x = 0 from funext hx,SqTwAction_cast,mulVec_zero]
  · exact sqMCode_zero

end
end


section
open Finset

open scoped Classical BigOperators

variable {J : Type} [Fintype J] [DecidableEq J] {m P R j l i : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

theorem SqAnCode_mesh (c : sqMCodeScale T m P R j) (h : SqTwKills A m ρ)
    (hm : 0 < m) (hl : l < T.V) (a : J) :
    (T.window P l:ℝ) * ‖sqMCodeZ h (T.ratio l T.V)
      (sqMLabel (sqMCodeL h _) (T.pitch m P l)) a‖ ≤ 1/(R:ℝ)^15000 := by
  let r := T.ratio l T.V
  have he := T.pitch_pos c.pos c.fine hm hl.le
  have hb : |(SqMdRep ρ m a:ℝ)| ≤ m := by exact_mod_cast SqMdRep_bound ρ hm a
  change (T.window P l:ℝ) * ‖sqMLabel (sqMCodeL h r) (T.pitch m P l)
    (sqMCodeU h r a)‖ ≤ _
  rw [sqMLabelApply,sqMCodeU_label,← AddCircle.coe_zsmul,zsmul_eq_mul,Int.cast_mul,
    Int.cast_natCast]
  refine (mul_le_mul_of_nonneg_left (SqAnMod_norm _) (Nat.cast_nonneg _)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos he,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) r)]
  refine le_trans ?_ (T.grid_mesh c.height c.time ((by decide : 100 ≤ 1000).trans c.gap)
    c.fine hm hl)
  rw [mul_right_comm _ (m:ℝ),mul_assoc _ (m:ℝ),mul_assoc _ (T.ratio l T.V:ℝ),
    ← mul_assoc (T.ratio l T.V:ℝ) (m:ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) he.le) (Nat.cast_nonneg _)

theorem SqAnCode_energy [Nonempty J] (c : sqMCodeScale T m P R j) (h : SqTwKills A m ρ)
    (hm : 0 < m) (hl : l < T.V) :
    (T.window P l:ℝ)^2 * sqMAngular (sqMCodeZ h (T.ratio l T.V)
      (sqMLabel (sqMCodeL h _) (T.pitch m P l))) ≤ 1/(R:ℝ)^30000 := by
  rw [sqMAngular,mul_expect]
  apply expect_le univ_nonempty
  intro a _
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (SqAnCode_mesh c h hm hl a) 2).trans_eq ?_
  rw [div_pow,one_pow,← pow_mul]

end


section
open Finset

open Filter
open scoped Classical BigOperators

variable {R d k : ℕ} {S x y z α : ℝ}

theorem SqAnEnergy_sum (hs : 0 < S)
    (hx : x ≤ 1/(16*S)) (hy : y ≤ 1/(16*S)) (hz : z ≤ 1/(16*S)) :
    2*(2*(x+y)+z) ≤ 1/S := by
  have he : 1/(16*S) = (1/S)/16 := by ring
  linarith only [hx,hy,hz,he,show 0 ≤ 1/S by positivity]

theorem SqAnEnergy_power (hr : 2 ≤ R) (hs : 0 < S) (hu : S ≤ R)
    (hk : k ≤ 1100) :
    (k:ℝ)^2*((↑(R^900:ℕ):ℝ)^2)*(1/(R:ℝ)^1950) ≤ 1/(16*S) ∧
    1/(R:ℝ)^30000 ≤ 1/(16*S) := by
  have h₀ : (1:ℝ) ≤ R := SqAnGrid_cast hr |>.le
  have hc : (16:ℝ) ≤ (R:ℝ)^4 := by
    exact_mod_cast (show 16 ≤ R^4 from (by decide : 16 ≤ 2^4).trans (Nat.pow_le_pow_left hr _))
  have hs' : 16*S ≤ (R:ℝ)^5 := by
    rw [show (5:ℕ) = 4+1 by decide,pow_add,pow_one]
    exact mul_le_mul hc hu hs.le (by positivity)
  have hk' : (k:ℝ) ≤ (R:ℝ)^11 := by exact_mod_cast hk.trans (SqAnBound_arity hr)
  refine ⟨?_,one_div_le_one_div_of_le (by positivity)
    (hs'.trans (pow_le_pow_right₀ h₀ (by decide)))⟩
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul,Nat.cast_pow]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 2) (by positivity)) hs'
    (by positivity) (by positivity)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  exact pow_le_pow_right₀ h₀ (by decide)

theorem SqAnEnergy_log (R : ℕ) (hs : 0 < S) (hd : 1 < d)
    (hb : 384*Real.log ((R^1000:ℕ):ℝ)*S ≤ 2*(d:ℝ)) :
    Real.log ((R:ℝ)^6000)/↑(d-1:ℕ) ≤ 1/(16*S) := by
  have hd' : 0 < d - 1 := by omega
  have h₁ : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    Nat.cast_sub hd.le,Nat.cast_one,Real.log_pow]
  rw [Nat.cast_pow,Real.log_pow] at hb
  norm_num only [Nat.cast_ofNat] at hb ⊢
  linarith only [hb,h₁]



structure SqAnLevelEnergy (α : ℝ) (R t : ℕ) : Prop where
  draws : 1 < SqMdQ α t
  energy : ∀ k : ℕ, k ≤ 1100 →
    2*(2*(Real.log ((R:ℝ)^6000)/↑(SqMdQ α t-1:ℕ) +
      (k:ℝ)^2 * (↑(R^900:ℕ):ℝ)^2 * (1/(R:ℝ)^1950)) +
      1/(R:ℝ)^30000) ≤ 1/(t:ℝ)^(α/2)

theorem SqAnLevelEnergy_eventually (ha : 0 < α) (hα : α ≤ 1/1000) :
    ∀ᶠ R : ℕ in atTop, SqAnLevelEnergy α R (R^1000) := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually (SqMdQ_bounds ha),ht.eventually (SqMdB_bounds ha),
    ht.eventually (SqMdPower_compare (show α/2 < α by linarith) 384 1),
    eventually_ge_atTop (2:ℕ)] with R hq hb hc hr
  have hd : 1 < SqMdQ α (R^1000) := hb.2.2.1.trans hb.2.2.2
  have hu : (1:ℝ) ≤ ((R^1000:ℕ):ℝ) :=
    by exact_mod_cast one_le_pow₀ (show 1 ≤ R by omega)
  have hs : (0:ℝ) < ((R^1000:ℕ):ℝ)^(α/2) := by positivity
  have hh : ((R^1000:ℕ):ℝ)^(α/2) ≤ R :=
    (Real.rpow_le_rpow_of_exponent_le hu (by linarith : α/2 ≤ 1/1000)).trans_eq
      (SqMdThousand_small R)
  rw [pow_one] at hc
  refine ⟨hd,fun k hk => ?_⟩
  obtain ⟨hp,he⟩ := SqAnEnergy_power hr hs hh hk
  exact SqAnEnergy_sum hs (SqAnEnergy_log R hs hd (hc.trans hq.2.1)) hp he

end


section
open Finset

open scoped Classical BigOperators

variable {T : SqAnTower} {R P i k : ℕ}

theorem SqAnGrid_height (hr : 2 ≤ R) (hk : k ≤ 1100) :
    (k+1)*(k.factorial * (2*R^900)^k) ≤ R^1004000 := by
  have hn := hk.trans (SqAnBound_arity hr)
  have hc : k+1 ≤ R^11 :=
    (show k+1 ≤ 2^11 by omega).trans (Nat.pow_le_pow_left hr _)
  have he : 2*R^900 ≤ R^(1+900) :=
    SqAnBound_product (hr.trans (pow_one R).ge) le_rfl
  exact SqAnBound_grow hr (SqAnBound_product hc
    (SqAnBound_product (SqAnBound_factorial hn) (SqAnBound_raise he k))) (by omega)

set_option maxRecDepth 65536 in
theorem SqAnTower.grid_height (T : SqAnTower) (hr : 2 ≤ R) (he : T.t = R^1000)
    (hF : 1000 ≤ T.F) (hp : 0 < P) (hi : i < T.V) :
    ∀ (n : ℕ) (x : ℝ), n + 1000*10 < 1000*(2*T.F) → x ≤ ((R^n:ℕ):ℝ) →
      x*((T.window P i:ℝ)/T.grid P i) < 1 := by
  intro n x hn hx
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  rw [Nat.cast_pow] at hx
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx (by positivity)) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (T.window_grid ht hp hi) (by positivity)) ?_
  have aux (r : ℝ) (m a b : ℕ) (hr' : 1 < r) (hab : n + m*a < m*b) :
      r^n * ((r^m)^a/(r^m)^b) < 1 := by
    have hr0 := zero_lt_one.trans hr'
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, ← pow_mul, ← pow_add, ← pow_mul]
    exact pow_lt_pow_right₀ hr' hab
  rw [SqAnTower.mesh,he,Nat.cast_pow]
  exact aux _ 1000 10 (2*T.F) (SqAnGrid_cast hr) hn

set_option maxRecDepth 65536 in
theorem SqAnTower.grid_detect (T : SqAnTower) {G : Type} [AddCommGroup G]
    {π : G →+ UnitAddCircle} {s : G}
    (hr : 2 ≤ R) (he : T.t = R^1000) (hF : 1000 ≤ T.F) (hp : 0 < P)
    (hi : i < T.V) (hπ : π s = SqMxMod (1/(T.grid P i:ℝ))) (hk : k ≤ 1100) :
    sqMDetect π s (((k:ℤ)+1)*SqMxHeight k (2*R^900)*T.window P i) := by
  have ht := Nat.zero_lt_two.trans_le (SqAnGrid_time hr he)
  have hg := T.grid_pos ht hp hi.le
  refine sqMDetectOfScalar (t:=1/(T.grid P i:ℝ)) (by positivity) hπ ?_
  rw [Int.cast_mul,Int.cast_natCast,mul_assoc,← mul_div_assoc,mul_one]
  refine T.grid_height hr he hF hp hi 1004000 _ (by omega) ?_
  unfold SqMxHeight
  exact_mod_cast SqAnGrid_height hr hk

end


section
open Finset

open Filter
open scoped Classical BigOperators

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {m P R j i : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower} {α : ℝ}



set_option maxRecDepth 65536 in
theorem SqAnLevelEnergy.cost (hs : SqAnLevelEnergy α R T.t)
    (c : sqMCodeScale T m P R j) (h : SqTwKills A m ρ)
    (hm : 0 < m) (hi : i ≤ T.K) :
    sqMLevelCost (sqMCodePi h (T.ratio (T.level j i) T.V))
      (sqMCodeZ h _) (sqMLabel (sqMCodeL h _) (T.pitch m P (T.level j i)))
      R (T.window P (T.level j i)) (SqMdQ α T.t) (T.grid P (T.level j i)) (T.N j i)
      (1/(R:ℝ)^1950) (1/(T.t:ℝ)^(α/2)) := by
  refine ⟨one_lt_pow₀ (SqAnGrid_cast c.height) (by decide),
    Nat.cast_pos.mpr (T.grid_pos c.pos c.fine (c.valid hi).le),
    sqMCodePi_scalar h _ (T.pitch_mul hm _ _), T.N_pos j i,hs.draws,
    T.grid_width c.height c.time P c.layer hi,?_⟩
  intro k hk
  apply le_trans _ (hs.energy k hk)
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (SqAnCode_energy c h hm (c.valid hi)))
    (by norm_num)

theorem SqAnLevelCost (hs : SqAnLevelEnergy α R (R^1000))
    (c : sqMCodeScale T m P R j) (h : SqTwKills A m ρ)
    (hm : 0 < m) (hi : i ≤ T.K) :
    sqMLevelCost (sqMCodePi h (T.ratio (T.level j i) T.V))
      (sqMCodeZ h _) (sqMLabel (sqMCodeL h _) (T.pitch m P (T.level j i)))
      R (T.window P (T.level j i)) (SqMdQ α T.t) (T.grid P (T.level j i)) (T.N j i)
      (1/(R:ℝ)^1950) (1/(T.t:ℝ)^(α/2)) := by
  rw [← c.time] at hs
  exact hs.cost c h hm hi

end




section
open Filter Finset

structure SqTwCodeRates (α : ℝ) (c R t : ℕ) : Prop where
  large : 1100 ≤ R
  deletion : SqAnFixedDeletion α c ≤ R
  feed : SqMxRate α t ≤ 1/64000
  frame : ∀ l ≤ 1100, 1728 * sqMFramePrice l * Nat.sqrt R ≤ (R:ℝ)

theorem SqTwFrame_eventually :
    ∀ᶠ R : ℕ in atTop, ∀ l ≤ 1100, 1728 * sqMFramePrice l * Nat.sqrt R ≤ (R:ℝ) := by
  apply (eventually_all_finite (Set.finite_Iic (1100:ℕ))).mpr
  intro l _
  let C := 1728 * sqMFramePrice l
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C^2)] with R hR
  have hh : (Nat.sqrt R:ℝ)^2 ≤ R := by exact_mod_cast Nat.sqrt_le' R
  change C * (Nat.sqrt R:ℝ) ≤ R
  nlinarith only [hR,hh,sq_nonneg (C - (Nat.sqrt R:ℝ))]

theorem SqTwCodeRates_eventually {α : ℝ} (ha : 0 < α) (c : ℕ) :
    ∀ᶠ R : ℕ in atTop, SqTwCodeRates α c R (R^1000) := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (1100:ℕ),SqTwFrame_eventually,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (SqAnFixedDeletion α c),
    ht.eventually (SqMdPower_eventually (by linarith : 0 < α/2) 64000)] with R hr hf hd hσ
  exact ⟨hr,hd,one_div_le_one_div_of_le (by norm_num) hσ,hf⟩


structure SqTwCodeRanks (R b k : ℕ) : Prop where
  lower : R^990 ≤ b
  order : b ≤ k
  total : 2*(b+k) ≤ R^1000

theorem SqTwCodeRanks_of_ratio {R b k A : ℕ} (hb : R^990 ≤ b)
    (hk : k = A*b) (ha : 1 ≤ A) (hn : 2*(b+k) ≤ R^1000) :
    SqTwCodeRanks R b k := ⟨hb,by rw [hk]; exact Nat.le_mul_of_pos_left _ ha,hn⟩

theorem SqTwCodeRanks_card {R b k : ℕ} (h : SqTwCodeRanks R b k) :
    R^990 ≤ SqMxDim b k ∧ SqMxDim b k ≤ R^1000 := by
  rw [SqMxDimEq]
  have hl := h.lower
  have ht := h.total
  omega

structure SqTwCodeBudget (α : ℝ) (c R : ℕ) : Prop where
  rates : SqTwCodeRates α c R (R^1000)
  energy : SqAnLevelEnergy α R (R^1000)
  large : 8*(15^1100) < R
  minimum : 40000 ≤ R
  slots : SqMdQ α (R^1000) ≤ R
  digits : SqMdB α (R^1000) ≤ R
  lower : 2 ≤ SqMdB α (R^1000)

theorem SqTwCodeBudget_eventually {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1/1000) (c : ℕ) :
    ∀ᶠ R : ℕ in atTop, SqTwCodeBudget α c R := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [SqTwCodeRates_eventually ha c,SqAnLevelEnergy_eventually ha ha',
    eventually_gt_atTop (8*(15^1100):ℕ),eventually_ge_atTop (40000:ℕ),
    SqMdThousand_draws ha ha',ht.eventually (SqMdB_bounds ha)] with R hr he hl hm hd hb
  exact ⟨hr,he,hl,hm,hd.1,hd.2,hb.2.2.1⟩

theorem SqTwCodeSize {α : ℝ} {c R b k : ℕ} (h : SqTwCodeBudget α c R)
    (hn : SqTwCodeRanks R b k) :
    sqMCodeSize (SqTwAlphabet b k) R (SqMdQ α (R^1000)) (SqMdB α (R^1000)) :=
  ⟨h.large,h.minimum,(SqTwCodeRanks_card hn).1,h.slots,h.digits,h.lower⟩

end




section
open Matrix

section
variable {b k t c R m P j i e : ℕ} {Y : SqTwLayer b k} {α μ : ℝ}
    {Q : SqTwGraph b k → Prop} {T : SqAnTower}


theorem SqTwCode_mixer [NeZero k] (h : SqTwLocal Y.mat m (t^c) Y.val)
    (hs : SqMxExtra t c α μ Q Y.T Y.v Y.R Y.C Y.S)
    {w : SqMxWords b k t μ} (hw : Matrix.of (SqAnWord ∘ w) = Y.C) (hg : SqMxRich R w)
    (ho : SqAnOperator Y.mat ((R:ℝ)^4))
    (hr : SqTwCodeRates α c R t) (hn : SqTwCodeRanks R b k)
    (ht : t = R^1000) (hc : sqMCodeScale T m P R j) (hi : i ≤ T.K) (he : e ≤ 1100) :
    let l := T.level j i
    let r := T.ratio l T.V
    sqMMixer (sqMCodePi h.kills r) (sqMCodeZ h.kills r)
      (sqMCodeBaseRead h.kills r SqTwBaseEmbed) w
      (sqMLabel (sqMCodeL h.kills r) (T.pitch m P l)) e R
      (T.window P l) (Nat.sqrt R) (SqTgErase (SqMdQ α t) (SqMxDim b k))
      (SqMxMesh R) (SqMxRate α t) (SqMxRate μ t) := by
  have hb := SqTwLayer_robust (Y:=Y) hs.base.sized.1.robust hs.mix.sized.1.robust
  exact ⟨(SqAnGrid_cast hc.height).le, SqMxRateNonneg _ _, SqMxRateNonneg _ _,
    fun a => SqAnCode_mesh hc h.kills h.pos (hc.valid hi) (SqTwBaseEmbed a),
    hr.frame e he, hg e he, SqTwCode_feed h.kills hw hn.order hr.feed,
    T.grid_detect hc.height hc.time hc.gap hc.fine (hc.valid hi)
      (sqMCodePi_scalar h.kills _ (T.pitch_mul h.pos _ _)) he,
    SqMxCodeSparse hs ht h.kills _ he,
    SqTwCode_isolate h.kills h.det_ne ho hb hc.height (he.trans hr.large)
      (zero_le_one.trans (SqAnFixedDeletion_ge α c)) hr.deletion (SqTwCodeRanks_card hn).2⟩


theorem SqTwCode_ready (h : SqTwLocal Y.mat m (t^c) Y.val)
    (hs : SqMxExtra t c α μ Q Y.T Y.v Y.R Y.C Y.S)
    (hg : SqTwRichGraph R t μ Y.C) (ho : SqAnOperator Y.mat ((R:ℝ)^4))
    (hr : SqTwCodeRates α c R t) (hn : SqTwCodeRanks R b k)
    (ht : t = R^1000) (hc : sqMCodeScale T m P R j)
    (he : SqAnLevelEnergy α R T.t) :
    sqMCodeReady T h.kills j P R (SqMdQ α t) := by
  have hk := (pow_pos (Nat.zero_lt_two.trans_le hc.height) 990).trans_le (hn.lower.trans hn.order)
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ : Nonempty (SqTwAlphabet b k) := ⟨SqTwMixEmbed (Sum.inl (0 : Fin k))⟩
  obtain ⟨w, hw, hw'⟩ := hg
  refine ⟨b,k,SqMdQ μ t,SqTgErase (SqMdQ α t) (SqMxDim b k),Nat.sqrt R,
    SqMxMesh R,SqMxRate α t,SqMxRate μ t,SqTwBaseEmbed,w,?_,
    fun i hi e he' => SqTwCode_mixer h hs hw hw' ho hr hn ht hc hi he'⟩
  intro i hi
  have hcost := he.cost hc h.kills h.pos hi
  rw [hc.time,← ht] at hcost
  exact hcost

end
end




section
open Matrix

section
variable {T : SqAnTower} {R t D c P : ℕ} {μ : ℕ → ℝ} {α : ℝ}
    {b k : ℕ → ℕ} {X : SqTwLayers b k}
    {Q : ∀ i, SqTwGraph (b i) (k i) → Prop}

theorem SqTwCode_operator (hx : SqTwRealized T.J D t (t^c) μ α (SqMxLevels t c μ α Q) X)
    (j : Fin T.J) (hm : μ j.val ≤ 1/1000) (ht : t = R^1000) (hr : 2 ≤ R) :
    SqAnOperator (X j.val).mat ((R:ℝ)^4) := by
  apply SqAnOperator_mono (hx j.val j.isLt).good.bound.upper
  rw [SqTwU, ht, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (SqAnGrid_cast hr).le
  push_cast
  linarith only [hm]

theorem SqTwCodeReady_of_graph
    (hx : SqTwRealized T.J D t (t^c) μ α (SqMxLevels t c μ α Q) X)
    (j : Fin T.J) (hg : SqTwRichGraph R t (μ j.val) (X j.val).C)
    (hm : μ j.val ≤ 1/1000) (ht : t = R^1000)
    (hr : SqTwCodeRates α c R t) (hn : SqTwCodeRanks R (b j.val) (k j.val))
    (hs : SqAnLevelEnergy α R T.t)
    (hc : sqMCodeScale T (sqMLayerMod T (SqTwG α D t) j.val) P R j.val) :
    sqMCodeReady T (SqTwRealized_local (T:=T) hx j).kills j.val P R (SqMdQ α t) :=
  SqTwCode_ready (SqTwRealized_local hx j) (hx j.val j.isLt).good.extra hg
    (SqTwCode_operator hx j hm ht hc.height) hr hn ht hc hs


theorem SqTwCodeReady
    (hx : SqTwRealized T.J D (R^1000) ((R^1000)^c) μ α
      (SqTwRichLevels R (R^1000) c μ α b k) X)
    (j : Fin T.J) (hm : μ j.val ≤ 1/1000)
    (hr : SqTwCodeRates α c R (R^1000)) (hn : SqTwCodeRanks R (b j.val) (k j.val))
    (hs : SqAnLevelEnergy α R T.t)
    (hc : sqMCodeScale T (sqMLayerMod T (SqTwG α D (R^1000)) j.val) P R j.val) :
    sqMCodeReady T (SqTwRealized_local (T:=T) hx j).kills j.val P R (SqMdQ α (R^1000)) :=
  SqTwCodeReady_of_graph hx j (hx j.val j.isLt).good.extra.graph hm rfl hr hn hs hc

theorem SqTwCodeReady_good
    (hx : SqTwRealized T.J D t (t^c) μ α
      (SqMxLevels t c μ α (fun i => SqMxGood R t (μ i))) X)
    (j : Fin T.J) (hm : μ j.val ≤ 1/1000) (ht : t = R^1000)
    (hr : SqTwCodeRates α c R t) (hn : SqTwCodeRanks R (b j.val) (k j.val))
    (hs : SqAnLevelEnergy α R T.t)
    (hc : sqMCodeScale T (sqMLayerMod T (SqTwG α D t) j.val) P R j.val) :
    sqMCodeReady T (SqTwRealized_local (T:=T) hx j).kills j.val P R (SqMdQ α t) :=
  SqTwCodeReady_of_graph hx j (SqTwRichGraph_iff.mpr (hx j.val j.isLt).good.extra.graph)
    hm ht hr hn hs hc

end
end




section
open Filter

structure SqTwCodeInputs (J n D A c R : ℕ) (B K : ℕ → ℕ) (μ : ℕ → ℝ) (α : ℝ) : Prop where
  input : SqTwInputs J n D A c (R^1000) B K μ α
  budget : SqTwCodeBudget α c R
  ranks : ∀ i < J, SqTwCodeRanks R (SqTwCount B (R^1000) i) (SqTwCount K (R^1000) i)

section
variable {J n D A c t i R P : ℕ} {B K : ℕ → ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqTwSize_le_time (h : SqTwConstants J n D A B K μ α) (ht : 1 < t)
    (hl : SqTwSizeConst J B K ≤ Real.log (t:ℝ)) (hi : i < J) :
    2*(SqTwCount B t i + SqTwCount K t i) ≤ t := by
  have hp := Real.log_pos (by exact_mod_cast ht : (1:ℝ) < t)
  have he : (SqTwSize B K t i:ℝ) ≤ t := by
    apply le_of_mul_le_mul_right _ hp
    apply (SqTwSize_band h ht hi).2.trans
    rw [mul_comm (t:ℝ)]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  rw [SqTwSize,SqTwAlphabet_card] at he
  rw [mul_add]
  exact_mod_cast he

theorem SqTwCodeRanks_eventually (h : SqTwConstants J n D A B K μ α) :
    ∀ᶠ R : ℕ in atTop, ∀ i < J,
      SqTwCodeRanks R (SqTwCount B (R^1000) i) (SqTwCount K (R^1000) i) := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually (SqTwSize_powers h (by norm_num : (990:ℝ)/1000 < 1) 1),
    ht.eventually (SqMdLog_eventually (SqTwSizeConst J B K)),ht.eventually_gt_atTop 1]
    with R hw hl hR
  intro i hi
  refine SqTwCodeRanks_of_ratio ?_ ?_ h.ratio (SqTwSize_le_time h hR hl hi)
  · have hh := (hw i hi).1
    rw [one_mul, SqMdThousand R (n:=990) (by norm_num)] at hh
    exact_mod_cast hh
  rw [SqTwCount,SqTwCount,h.mix i hi,mul_assoc]

theorem SqTwCodeInputs_eventually (h : SqTwConstants J n D A B K μ α)
    (ha : α ≤ 1/1000) (hc : 991 ≤ c) :
    ∀ᶠ R : ℕ in atTop, SqTwCodeInputs J n D A c R B K μ α := by
  filter_upwards [SqTwInputs_power h hc,SqTwCodeBudget_eventually h.exponents.pos ha c,
    SqTwCodeRanks_eventually h] with R hi hb hn
  exact ⟨hi,hb,hn⟩

theorem SqTwCodeInputs_pos (h : SqTwConstants J n D A B K μ α)
    (hj : 0 < J) (hc : 991 ≤ c) :
    ∀ᶠ R : ℕ in atTop, SqTwCodeInputs J n D A c R B K μ α :=
  SqTwCodeInputs_eventually h ((h.exponents.low 0 hj).trans (h.exponents.high 0 hj)) hc

theorem SqTwCodeInputs_size (h : SqTwCodeInputs J n D A c R B K μ α) (hi : i < J) :
    sqMCodeSize (SqTwAlphabet (SqTwCount B (R^1000) i) (SqTwCount K (R^1000) i))
      R (SqMdQ α (R^1000)) (SqMdB α (R^1000)) :=
  SqTwCodeSize h.budget (h.ranks i hi)

variable {T : SqAnTower} {X : SqTwLayers (SqTwCount B (R^1000)) (SqTwCount K (R^1000))}


theorem SqTwCodeInputs_ready (h : SqTwCodeInputs T.J n D A c R B K μ α)
    (hx : SqTwRealized T.J D (R^1000) ((R^1000)^c) μ α
      (SqTwRichLevels R (R^1000) c μ α (SqTwCount B (R^1000)) (SqTwCount K (R^1000))) X)
    (j : Fin T.J)
    (hc : sqMCodeScale T (sqMLayerMod T (SqTwG α D (R^1000)) j.val) P R j.val) :
    sqMCodeReady T (SqTwRealized_local (T:=T) hx j).kills j.val P R (SqMdQ α (R^1000)) :=
  SqTwCodeReady hx j (h.input.mx.tower.ready.exponents.high _ j.isLt)
    h.budget.rates (h.ranks _ j.isLt) (hc.time.symm ▸ h.budget.energy) hc

end
end




section
open Finset
open scoped Classical

section

variable {A R j m t b k L : ℕ} {μ : ℝ}

lemma SqCgDraw_prob (J : Type) [Fintype J] (x : J) :
    SqAnProb (fun z : SqMdDraw J 2 => z.1 = x) = 1/Fintype.card J := by
  rw [SqAnProb,SqMdExpectProd]
  simp only [Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card,sum_eq_single_of_mem x (mem_univ x)
    (fun y _ h => SqAnInd_false h),SqAnInd_true rfl]

lemma SqCgRow_norm {J : Type} [Fintype J] (v : sqMRow J L) :
    ∑ x, |(SqAnWord v x:ℝ)| ≤ 2*(L:ℝ) := by
  have he := SqAnWord_length v
  rwa [SqAnLength,Fintype.card_fin,Nat.cast_ofNat,mul_comm (L:ℝ),
    show (∑ x, ‖SqAnWord v x‖) = ∑ x, |(SqAnWord v x:ℝ)| from
      sum_congr rfl fun _ _ => Int.norm_eq_abs _] at he

lemma SqCgColumn_norm {J : Type} (C : Fin k → sqMRow J L) (x : J) :
    ∑ i, |(SqAnWord (C i) x:ℝ)| ≤
      2 * SqMdOcc (fun z => z.1 = x) (Function.uncurry C) := by
  rw [SqMdOcc,Fintype.sum_prod_type,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← Int.norm_eq_abs,SqAnWord,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro l _
  change ‖if (C i l).1 = x then SqMdEps (C i l).2 else 0‖ ≤ 2 * SqAnInd ((C i l).1 = x)
  by_cases he : (C i l).1 = x
  · rw [ite_eq_left he,SqAnInd_true he,mul_one]
    simpa using SqAnDigit_length (C i l).2
  rw [ite_eq_right he,SqAnInd_false he,mul_zero,norm_zero]

lemma SqCgColumn_price (hb : 0 < b) (A L : ℕ) (x : Fin b ⊕ Fin b) :
    2 * (Fintype.card (Fin (A*b) × Fin L):ℝ) *
      SqAnProb (fun z : SqMdDraw (Fin b ⊕ Fin b) 2 => z.1 = x) = (A:ℝ)*L := by
  rw [SqCgDraw_prob,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,←two_mul]
  field_simp

lemma SqCgColumn_prob (hb : 0 < b) (A L : ℕ) :
    SqPrProb (fun C : Fin (A*b) → sqMRow (Fin b ⊕ Fin b) L =>
      ¬ ∀ x, ∑ i, |(SqAnWord (C i) x:ℝ)| ≤ 6*A*(L:ℝ)) ≤
      (2*b:ℝ)*Real.exp (-(A*L:ℝ)) := by
  let J := Fin b ⊕ Fin b
  let P (x : J) (z : SqMdDraw J 2) := z.1 = x
  let H := 2*(A:ℝ)*L
  let I := Fin (A*b) × Fin L
  let bad (w : I → SqMdDraw J 2) := ¬ ∀ x, SqMdUpper (P x) H w
  have : NeZero b := ⟨hb.ne'⟩
  have h := SqMdUpper_union I P H
  have he : SqPrProb (fun C : Fin (A*b) → sqMRow J L => bad (Function.uncurry C)) =
      SqAnProb bad := by
    exact Fintype.expect_equiv (Equiv.curry (Fin (A*b)) (Fin L) (SqMdDraw J 2)).symm
      _ _ (fun _ => rfl)
  have hc : (Fintype.card J:ℝ) = 2*b := by simp [J,two_mul]
  rw [hc,show -H/2 = -((A:ℝ)*L) by unfold H; ring] at h
  refine le_trans (SqPrProb_mono ?_) (he.trans_le h)
  intro C hbad hadd
  apply hbad
  intro x
  have hx := hadd x
  change SqMdOcc (P x) (Function.uncurry C) ≤
    2 * (Fintype.card I:ℝ) * SqAnProb (P x) + 2*A*(L:ℝ) at hx
  rw [show 2 * (Fintype.card I:ℝ) * SqAnProb (P x) = (A:ℝ)*L
    from SqCgColumn_price hb A L x] at hx
  exact (SqCgColumn_norm C x).trans ((mul_le_mul_of_nonneg_left hx
    (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith))

end
end




section
open Finset
open scoped Classical

section

variable {A R j m t b k L : ℕ} {μ : ℝ}

lemma SqCgSqrt_large (hR : 10^10 ≤ R) :
    (80:ℝ) ≤ R.sqrt ∧ (80/(R.sqrt:ℝ))^4 ≤ 1/(R:ℝ) := by
  have hr : (10:ℝ)^10 ≤ R := by exact_mod_cast hR
  have hr' : 0 < R := lt_of_lt_of_le (by decide : 0 < 10^10) hR
  have hm := Nat.sqrt_pos.mpr hr'
  have hu : (R:ℝ) ≤ 4*(R.sqrt:ℝ)^2 := by
    have hh : R ≤ (2*R.sqrt)^2 :=
      (Nat.lt_succ_sqrt' R).le.trans (Nat.pow_le_pow_left (by omega) _)
    have ht : (R:ℝ) ≤ (2*(R.sqrt:ℝ))^2 := by exact_mod_cast hh
    rwa [mul_pow,show (2:ℝ)^2 = 4 by norm_num] at ht
  have hp : (0:ℝ) < R.sqrt := by positivity
  have hh : 4*(80:ℝ)^4 ≤ (R.sqrt:ℝ)^2 := by linarith only [hu,hr]
  refine ⟨?_,?_⟩
  · exact (sq_le_sq₀ (by norm_num) hp.le).mp (by linarith only [hh])
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have hc := mul_le_mul_of_nonneg_right hh (sq_nonneg (R.sqrt:ℝ))
  linarith only [hc,mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 80^4)]

lemma SqCgNet_base {l n : ℕ} (hR : 3 ≤ R) (hn : l+1 ≤ n) : 2*R^l+1 ≤ R^n := by
  have hp : 0 < R := by omega
  calc
    _ ≤ 3*R^l := by linarith only [show 1 ≤ R^l from Nat.one_le_pow _ _ hp]
    _ ≤ R*R^l := Nat.mul_le_mul_right _ hR
    _ = R^(l+1) := (pow_succ' R l).symm
    _ ≤ _ := Nat.pow_le_pow_right hp hn

lemma SqCgNet_size (hR : 3 ≤ R) (hj : j ≤ 1100) (hm : m ≤ b) :
    ((2*R^900+1)^j)^m*((R^1000)^5)^(j*(b+b)) ≤ R^(13000000*b) := by
  have hp : 0 < R := by omega
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (SqCgNet_base hR (by decide : 900+1 ≤ 1000)) j) m)).trans ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right hp
  have hh := Nat.mul_le_mul hj hm
  have hu := Nat.mul_le_mul_right (b+b) hj
  linarith only [hh,hu,Nat.zero_le b]

lemma SqCgNet_room (hb : 0 < b) (hA : 10^10 ≤ A) :
    4*(13000000*b + 1) ≤ A*b/2 ∧ A*b ≤ 3*(A*b/2) := by
  have hh := Nat.mul_le_mul_right b hA
  norm_num at hh
  omega

lemma SqCgGraph_tail {n : ℕ} (hR : 10^10 ≤ R)
    (hk : k ≤ 3*(k/2)) (hn : 4*n ≤ k/2) :
    (k.choose (k/2):ℝ) * (10/(R.sqrt:ℝ))^(k/2) ≤ (1/(R:ℝ))^n := by
  obtain ⟨hm,hc⟩ := SqCgSqrt_large hR
  have hp : (0:ℝ) < R.sqrt := by linarith
  have hh : (k.choose (k/2):ℝ) ≤ (2:ℝ)^(3*(k/2)) := by
    exact_mod_cast (Nat.choose_le_two_pow k (k/2)).trans (Nat.pow_le_pow_right
      (by decide : 0 < 2) hk)
  calc
    _ ≤ (2:ℝ)^(3*(k/2)) * (10/(R.sqrt:ℝ))^(k/2) :=
      mul_le_mul_of_nonneg_right hh (by positivity)
    _ = (80/(R.sqrt:ℝ))^(k/2) := by rw [pow_mul,← mul_pow,← mul_div_assoc]; norm_num
    _ ≤ (80/(R.sqrt:ℝ))^(4*n) :=
      pow_le_pow_of_le_one (by positivity) ((div_le_one hp).mpr hm) hn
    _ ≤ _ := by rw [pow_mul];exact pow_le_pow_left₀ (by positivity) hc _

theorem SqCgRows_cost (hR : 10^10 ≤ R) (hA : 10^10 ≤ A) (hb : R ≤ b)
    (hj : j ≤ 1100) :
    sqMRowsCost j R.sqrt (R^900) ((R^1000)^5) (b+b) (A*b) ≤ 1/(R:ℝ) := by
  have hp : 0 < R := lt_of_lt_of_le (by decide : 0 < 10^10) hR
  obtain ⟨hn,hk⟩ := SqCgNet_room (hp.trans_le hb) hA
  have hi := SqCgNet_size (by omega : 3 ≤ R) hj ((Nat.sqrt_le_self R).trans hb)
  refine (mul_le_mul (Nat.cast_le.mpr hi) (SqCgGraph_tail hR hk hn)
    (by positivity) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_pow,pow_succ,← mul_assoc,← mul_pow,
    show (R:ℝ)*(1/(R:ℝ))=1 by field_simp,one_pow,one_mul]

end
end
