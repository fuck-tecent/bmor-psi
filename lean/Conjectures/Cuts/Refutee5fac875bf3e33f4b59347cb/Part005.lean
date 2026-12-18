import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part004

section
open Finset

open scoped Classical BigOperators

variable {ι W D Ω : Type*} [Fintype W] [Fintype ι] [Fintype Ω]

theorem SqAnChoose {N n : ℕ} {h : ℝ} (hN : (N:ℝ) ≤ Real.exp h) :
    (N.choose n : ℝ) ≤ Real.exp (n*h) := by
  rw [Real.exp_nat_mul]
  exact (Nat.cast_le.mpr (Nat.choose_le_pow N n)).trans <|
    by rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN _

theorem SqAnRectangle_union {z n : ℕ} {r b : ℝ}
    (P : Finset ι → Finset W → Ω → Prop)
    (h : ∀ I S, I.card = z → S.card = n → SqPrProb (P I S) ≤ Real.exp (-r))
    (hcost : (Nat.choose (Fintype.card ι) z : ℝ) * Nat.choose (Fintype.card W) n ≤
      Real.exp (r-b)) :
    SqPrProb (fun x => ∃ I S, I.card = z ∧ S.card = n ∧ P I S x) ≤ Real.exp (-b) := by
  let s := (univ : Finset ι).powersetCard z ×ˢ (univ : Finset W).powersetCard n
  let Q (p : Finset ι × Finset W) := P p.1 p.2
  refine (SqPrProb_union_le s Q (r := Real.exp (-r)) ?_ ?_).trans ?_
  · rintro x ⟨I,S,hI,hS,hx⟩
    exact ⟨(I,S),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hI⟩,
      mem_powersetCard.mpr ⟨subset_univ _,hS⟩⟩,hx⟩
  · intro p hp
    obtain ⟨hi,hs⟩ := mem_product.mp hp
    exact h _ _ (mem_powersetCard.mp hi).2 (mem_powersetCard.mp hs).2
  simp only [s,card_product,card_powersetCard,card_univ,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hcost (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, show r-b + -r = -b by ring]

variable [Fintype D]



def SqAnCrowded (h : ℝ) (I : Finset ι) (S : Finset W) (i : W → D → ι) : Prop :=
  h * I.card ≤ SqPrHitSum i I S ∧ h * S.card ≤ SqPrHitSum i I S ∧
  Real.exp 16 * Fintype.card D * I.card * S.card ≤ SqPrHitSum i I S * Fintype.card ι

variable [DecidableEq W] [DecidableEq D] [Nonempty ι]

theorem SqAnCrowded_bound {h : ℝ} (hh : 0 ≤ h)
    (hd : (Fintype.card ι:ℝ) ≤ Real.exp h)
    (hN : (Fintype.card W:ℝ) ≤ Real.exp h)
    {z n : ℕ} (hn : 1 ≤ n) :
    SqPrProb (fun i : W → D → ι => ∃ I S, I.card = z ∧ S.card = n ∧
      SqAnCrowded h I S i) ≤ Real.exp (-(5*h)) := by
  apply SqAnRectangle_union (r := 7*(z*h+n*h))
  · intro I S hi hs
    apply SqPrProb_exp _ (SqPrHit_mgf I S 16)
    rintro i ⟨hi',hs',ht⟩
    rw [← hi,← hs]
    have hl := (div_le_iff₀ (show 0 < (Fintype.card ι:ℝ) by positivity)).mpr ht
    linarith [SqPrHitSum_nonneg i I S]
  refine (mul_le_mul (SqAnChoose hd) (SqAnChoose hN)
    (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) z) hh, mul_le_mul_of_nonneg_right hn' hh]

theorem SqAnMedium_tilt {d q n y z : ℝ}
    (hn : 0 < n) (hq : 0 < q) (hy : 2 ≤ y)
    (hdy : Real.exp 16 * q * n ≤ d*y)
    (hz : q*n ≤ z*Real.exp y) :
    ∃ r : ℝ, 16 ≤ r ∧ Real.exp r * q * n = d*y ∧ d ≤ z*Real.exp (r+y) := by
  let r := Real.log (d*y/(q*n))
  have hr : Real.exp r = d*y/(q*n) := Real.exp_log (div_pos
    (lt_of_lt_of_le (by positivity) hdy) (by positivity))
  have he : Real.exp r * q * n = d*y := by
    rw [mul_assoc,hr,div_mul_cancel₀ _ (by positivity)]
  refine ⟨r, Real.exp_le_exp.mp ?_, he, ?_⟩
  · rw [hr,le_div_iff₀ (by positivity),← mul_assoc]
    exact hdy
  have hd : 0 ≤ d := nonneg_of_mul_nonneg_left (he ▸ (by positivity :
    0 ≤ Real.exp r * q * n)) (by linarith : 0 < y)
  calc
    d ≤ d*y := le_mul_of_one_le_right hd (by linarith)
    _ = Real.exp r * (q*n) := by rw [← he,mul_assoc]
    _ ≤ Real.exp r * (z*Real.exp y) := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le
    _ = z*Real.exp (r+y) := by rw [Real.exp_add]; ring

theorem SqAnMedium_rate {r y : ℝ} (hr : 16 ≤ r) (hy : 2 ≤ y) :
    1+r+y+6+y ≤ r*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hy)]


end


section
open Finset


def SqAnCover {X : Type*} (n : ℕ) (rel : X → X → Prop) : Prop :=
  ∃ c : X → Fin n, ∀ x y, c x = c y → rel x y

variable {X Y : Type*} {m n : ℕ} {R S : X → X → Prop}

theorem SqAnCover_one (h : ∀ x y, R x y) : SqAnCover 1 R :=
  ⟨fun _ => 0, fun x y _ => h x y⟩

theorem SqAnCover_mono (h : SqAnCover n R) (hn : n ≤ m)
    (hr : ∀ x y, R x y → S x y) : SqAnCover m S := by
  obtain ⟨c, hc⟩ := h
  exact ⟨fun x => (c x).castLE hn, fun x y he => hr x y
    (hc x y (Fin.ext (congrArg (@Fin.val m) he)))⟩

theorem SqAnCover_pull (h : SqAnCover n R) (f : Y → X) :
    SqAnCover n (fun x y => R (f x) (f y)) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ∘ f, fun x y => hc (f x) (f y)⟩

theorem SqAnCover_prod (h : SqAnCover n R) (g : SqAnCover m S) :
    SqAnCover (n*m) (fun x y => R x y ∧ S x y) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := g
  refine ⟨fun x => finProdFinEquiv (c x, d x), fun x y he => ?_⟩
  have hh := finProdFinEquiv.injective he
  exact ⟨hc x y (congrArg Prod.fst hh), hd x y (congrArg Prod.snd hh)⟩

theorem SqAnCover_vector {ι : Type*} [Fintype ι] {r : ι → X → X → Prop}
    (h : ∀ i, SqAnCover n (r i)) :
    SqAnCover (n ^ Fintype.card ι) (fun x y => ∀ i, r i x y) := by
  classical
  unfold SqAnCover at h
  choose c hc using h
  let e := Fintype.equivFinOfCardEq (α := ι → Fin n) (n := n ^ Fintype.card ι) (by simp)
  exact ⟨fun x => e (fun i => c i x), fun x y he i =>
    hc i x y (congrFun (e.injective he) i)⟩


theorem SqAnCover_refine (h : SqAnCover n R)
    (g : ∀ T : Set X, (∀ x ∈ T, ∀ y ∈ T, R x y) →
        SqAnCover m (fun x y : T => S x y)) :
    SqAnCover (n*m) S := by
  classical
  obtain ⟨c, hc⟩ := h
  let T (i : Fin n) := {x | c x = i}
  have hg (i : Fin n) : SqAnCover m (fun x y : T i => S x y) :=
    g (T i) (fun x hx y hy => hc x y (Eq.trans hx (Eq.symm hy)))
  unfold SqAnCover at hg
  choose d hd using hg
  let u (x : X) : T (c x) := ⟨x, rfl⟩
  refine ⟨fun x => finProdFinEquiv (c x, d (c x) (u x)), fun x y he => ?_⟩
  have hh := finProdFinEquiv.injective he
  have hec : c x = c y := congrArg Prod.fst hh
  have hed : d (c x) (u x) = d (c y) (u y) := congrArg Prod.snd hh
  have eq : ∀ i j (a : T i) (b : T j), i = j → d i a = d j b → S a b := by
    rintro i _ a b rfl hab
    exact hd i a b hab
  exact eq _ _ (u x) (u y) hec hed

theorem SqAnCover_refinePoint (h : SqAnCover n R)
    (g : ∀ p : X, SqAnCover m (fun x y : {x // R p x} => S x y)) :
    SqAnCover (n*m) S := by
  apply SqAnCover_refine h
  intro T hT
  by_cases ht : T.Nonempty
  · obtain ⟨p,hp⟩ := ht
    exact SqAnCover_pull (g p) (fun x : T => ⟨x, hT p hp x x.prop⟩)
  · have hn (x : T) : False := ht ⟨x,x.prop⟩
    exact ⟨fun x => (hn x).elim, fun x => (hn x).elim⟩

theorem SqAnCover_codes {ι : Type*} [Fintype ι] (f : X → ι)
    (h : ∀ x y, f x = f y → R x y) :
    SqAnCover (Fintype.card ι) R :=
  ⟨fun x => Fintype.equivFin _ (f x), fun x y he => h x y ((Fintype.equivFin ι).injective he)⟩



theorem SqAnCover_packing {near : X → X → Prop}
    (hrefl : ∀ x, near x x) (hsymm : ∀ x y, near x y → near y x)
    (hpair : ∀ p x y, near p x → near p y → R x y)
    (hpack : ∀ s : Finset X, (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ near x y) → s.card ≤ n) :
    SqAnCover n R := by
  classical
  let good := fun s : Finset X => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ near x y
  let t := (range (n+1)).filter (fun k => ∃ s : Finset X, good s ∧ s.card = k)
  have ht : t.Nonempty := ⟨0, mem_filter.mpr ⟨by simp, ∅, by simp [good], rfl⟩⟩
  obtain ⟨s,hs,hs'⟩ := (mem_filter.mp (max'_mem t ht)).2
  have cov (x : X) : ∃ p : s, near p x := by
    by_contra! h
    have hx : x ∉ s := fun hh => h ⟨x,hh⟩ (hrefl _)
    have hgood : good (insert x s) := by
      intro u hu v hv huv
      rcases mem_insert.mp hu with h₁|h₁ <;> rcases mem_insert.mp hv with h₂|h₂
      · exact (huv (h₁.trans h₂.symm)).elim
      · rw [h₁]; exact fun hz => h ⟨v,h₂⟩ (hsymm _ _ hz)
      · rw [h₂]; exact h ⟨u,h₁⟩
      · exact hs _ h₁ _ h₂ huv
    have hmem : (insert x s).card ∈ t :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hpack _ hgood)), _, hgood, rfl⟩
    have : (insert x s).card ≤ t.max' ht := le_max' t _ hmem
    rw [card_insert_of_notMem hx, hs'] at this
    omega
  choose p hp using cov
  refine SqAnCover_mono (SqAnCover_codes p (R:=R) ?_) ?_ (fun _ _ => id)
  · intro x y he
    exact hpair (p y) x y (he ▸ hp x) (hp y)
  · simpa only [Fintype.card_coe] using hpack s hs


theorem SqAnCover_interval (f : X → ℝ) {a u : ℝ} (hu : 0 < u)
    (hf : ∀ x, a ≤ f x ∧ f x < a + n * u) :
    SqAnCover n (fun x y => |f x - f y| ≤ u) := by
  let v (x : X) := (f x - a) / u
  have hv (x : X) : 0 ≤ v x := div_nonneg (sub_nonneg.mpr (hf x).1) hu.le
  let c (x : X) : Fin n := ⟨⌊v x⌋₊, (Nat.floor_lt (hv x)).mpr
    ((div_lt_iff₀ hu).mpr (by linarith [(hf x).2]))⟩
  refine ⟨c, fun x y he => ?_⟩
  have hm (x y : X) (h : c x = c y) : f x - f y ≤ u := by
    have hg : v x < v y + 1 := by
      have hh : ⌊v x⌋₊ = ⌊v y⌋₊ := congrArg Fin.val h
      have := Nat.lt_floor_add_one (v x)
      rw [hh] at this
      exact this.trans_le (add_le_add_left (Nat.floor_le (hv y)) _)
    unfold v at hg
    field_simp at hg
    linarith
  exact abs_sub_le_iff.mpr ⟨hm x y he, hm y x he.symm⟩

end


section
open Finset


noncomputable def SqAnMod : ℝ →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun y : ℝ => (y : UnitAddCircle)) (AddCircle.coe_add (1 : ℝ))

theorem SqAnMod_zero {x : ℝ} : SqAnMod x = 0 ↔ ∃ z : ℤ, x = z := by
  change (x : UnitAddCircle) = 0 ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul, mul_one, eq_comm]

theorem SqAnMod_norm (x : ℝ) : ‖SqAnMod x‖ ≤ |x| := by
  change ‖(x : UnitAddCircle)‖ ≤ |x|
  simpa only [Real.norm_eq_abs] using
    (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) (m := x))

theorem SqAnMod_short {x : ℝ} (h : |x| ≤ 1/2) : ‖SqAnMod x‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using h)

theorem SqAnCenter_exists (x : UnitAddCircle) :
    ∃ r : ℝ, SqAnMod r = x ∧ |r| = ‖x‖ := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h : SqAnMod (round y : ℝ) = 0 := SqAnMod_zero.mpr ⟨_,rfl⟩
  refine ⟨y - (round y : ℝ), ?_, UnitAddCircle.norm_eq.symm⟩
  rw [map_sub, h, sub_zero]
  rfl

noncomputable def SqAnCenter (x : UnitAddCircle) : ℝ := (SqAnCenter_exists x).choose

theorem SqAnCenter_mod (x : UnitAddCircle) : SqAnMod (SqAnCenter x) = x :=
  (SqAnCenter_exists x).choose_spec.1

theorem SqAnCenter_abs (x : UnitAddCircle) : |SqAnCenter x| = ‖x‖ :=
  (SqAnCenter_exists x).choose_spec.2

theorem SqAnHalf (x : UnitAddCircle) : ‖x‖ ≤ 1/2 := by
  simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x) one_ne_zero

theorem SqAnCenter_half (x : UnitAddCircle) : |SqAnCenter x| ≤ 1/2 := by
  rw [SqAnCenter_abs]; exact SqAnHalf _

theorem SqAnMod_nsmul (k : ℕ) (u : ℝ) : SqAnMod (k*u) = k • SqAnMod u := by
  rw [← nsmul_eq_mul, map_nsmul]

theorem SqAnMod_zsmul (k : ℤ) (u : ℝ) : SqAnMod (k*u) = k • SqAnMod u := by
  rw [← zsmul_eq_mul, map_zsmul]

theorem SqAnNoWrap (k : ℕ) (a : UnitAddCircle) (h : k * ‖a‖ ≤ 1/2) :
    ‖k • a‖ = k * ‖a‖ := by
  have he : |(k:ℝ) * SqAnCenter a| = k * ‖a‖ := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), SqAnCenter_abs]
  have hw := SqAnMod_short (he.trans_le h)
  rwa [SqAnMod_nsmul, SqAnCenter_mod, he] at hw

variable {X : Type*} {n Q : ℕ} {u r : ℝ}

theorem SqAnArcMesh (f : X → UnitAddCircle) (h : ∀ x, ‖f x‖ ≤ r)
    (hu : 0 < u) (hn : 2*r < n*u) :
    SqAnCover n (fun x y => ‖f x - f y‖ ≤ u) := by
  have hf (x : X) : -r ≤ SqAnCenter (f x) ∧ SqAnCenter (f x) < -r + n*u := by
    have := abs_le.mp ((SqAnCenter_abs (f x)).trans_le (h x))
    constructor <;> linarith
  refine SqAnCover_mono (SqAnCover_interval (fun x => SqAnCenter (f x)) hu hf)
    le_rfl (fun x y he => ?_)
  have := (SqAnMod_norm _).trans he
  rwa [map_sub, SqAnCenter_mod, SqAnCenter_mod] at this

theorem SqAnCircleMesh (f : X → UnitAddCircle) (hu : 0 < u) (hn : 1 < n*u) :
    SqAnCover n (fun x y => ‖f x - f y‖ ≤ u) :=
  SqAnArcMesh f (fun x => SqAnHalf _) hu (by linarith)


theorem SqAnPatchMesh (f : X → UnitAddCircle) (hQ : 0 < Q)
    (h : ∀ x, ‖Q • f x‖ ≤ r) (hu : 0 < u) (hn : 2*r < n*(Q*u)) :
    SqAnCover (Q*n) (fun x y => ‖f x - f y‖ ≤ u) := by
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  let a (x : X) := SqAnCenter (Q • f x) / Q
  have ha (x : X) : |a x| ≤ r/Q := by
    unfold a
    rw [abs_div, abs_of_pos hq, SqAnCenter_abs]
    exact div_le_div_of_nonneg_right (h x) hq.le
  let b (x : X) := f x - SqAnMod (a x)
  have hb (x : X) : Q • b x = 0 := by
    dsimp only [b, a]
    rw [smul_sub, ← SqAnMod_nsmul, mul_div_cancel₀ _ hq.ne', SqAnCenter_mod, sub_self]
  have code (x : X) : ∃ i : Fin Q, SqAnMod ((i.val : ℝ)/Q) = b x := by
    obtain ⟨m,hm,he⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1:ℝ)) hQ).mp (hb x)
    refine ⟨⟨m,hm⟩, ?_⟩
    rw [mul_one] at he
    exact he
  choose c hc using code
  have hc' : SqAnCover Q (fun x y => b x = b y) := by
    refine ⟨c, fun x y he => ?_⟩
    change b x = b y
    rw [← hc x, ← hc y, he]
  have hn' : 2*(r/Q) < n*u := by
    rw [← mul_div_assoc, div_lt_iff₀ hq]
    linarith
  have ha' := SqAnArcMesh (fun x => SqAnMod (a x))
    (fun x => (SqAnMod_norm _).trans (ha x)) hu hn'
  refine SqAnCover_mono (SqAnCover_prod hc' ha') le_rfl (fun x y he => ?_)
  have hab : f x - f y = SqAnMod (a x) - SqAnMod (a y) := by
    have heq := he.1
    unfold b at heq
    calc
      _ = (f x - SqAnMod (a x)) - (f y - SqAnMod (a y)) +
          (SqAnMod (a x) - SqAnMod (a y)) := by abel
      _ = _ := by rw [heq, sub_self, zero_add]
  rw [hab]
  exact he.2


theorem SqAnChainMono {L L' : ℝ} {Q Q' : ℕ} (h : Q ∣ Q') (hQ : 0 < Q)
    (hL : 0 ≤ L') (hR : L' * Q' ≤ L * Q) (x : UnitAddCircle) :
    L' * ‖Q' • x‖ ≤ L * ‖Q • x‖ := by
  obtain ⟨k,rfl⟩ := h
  have hq : (0:ℝ) < Q := by exact_mod_cast hQ
  have hl : L' * k ≤ L := by
    apply (mul_le_mul_iff_left₀ hq).mp
    rw [Nat.cast_mul] at hR
    linarith
  rw [mul_comm Q k, mul_smul]
  calc
    _ ≤ L' * (k * ‖Q • x‖) := mul_le_mul_of_nonneg_left norm_nsmul_le hL
    _ = L' * k * ‖Q • x‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl (norm_nonneg _)

end


section
open Finset

open scoped BigOperators Classical



theorem SqAnCoordinate {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] [∀ j, Nonempty (Ω j)]
    {𝕜 : Type*} [Semifield 𝕜] [CharZero 𝕜] (i : J) (f : Ω i → 𝕜) :
    (𝔼 x : ∀ j, Ω j, f (x i)) = 𝔼 y, f y := by
  let g (j : J) (z : Ω j) := if h : j = i then f (h ▸ z) else 1
  have he (x : ∀ j, Ω j) : f (x i) = ∏ j, g j (x j) := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hj
      simp [g, hj]
    · simp
  have hpi : (𝔼 x : ∀ j, Ω j, ∏ j, g j (x j)) = ∏ j, 𝔼 y, g j y := by
    simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum,
      Fintype.card_pi, Nat.cast_prod]
  simp_rw [he, hpi]
  rw [prod_eq_single i]
  · simp [g]
  · intro j _ hj
    simp [g, hj]
  · simp

theorem SqAnProg_char (N Q : ℕ) (b : ℤ) (θ τ : UnitAddCircle) :
    (𝔼 a : Fin N, SqMdE ((b + ((a.val * Q : ℕ) : ℤ)) • θ + τ)) =
      SqMdDir N (Q • θ) * SqMdE (b • θ + τ) := by
  rw [SqMdDir, expect_mul]
  apply expect_congr rfl
  intro i _
  rw [add_smul, natCast_zsmul, mul_smul, add_comm (b • θ), add_assoc, SqMdE_add]

theorem SqAnProg_tail (N Q : ℕ) (b : ℤ) (θ τ : UnitAddCircle) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : 1 ≤ ρ * (2 * N * ‖Q • θ‖)) :
    ‖𝔼 a : Fin N, SqMdE ((b + ((a.val * Q : ℕ) : ℤ)) • θ + τ)‖ ≤ ρ := by
  rw [SqAnProg_char, norm_mul, SqMdE_norm, mul_one]
  have h' := mul_le_mul_of_nonneg_right h (norm_nonneg (SqMdDir N (Q • θ)))
  have ht := mul_le_mul_of_nonneg_left (SqMdDir_tail N (Q • θ)) hρ
  linarith



def SqAnProgression {J : Type*} (N Q : J → ℕ) (b : J → ℤ)
    (w : J × (∀ i, Fin (N i))) : ℤ :=
  b w.1 + ((w.2 w.1).val * Q w.1 : ℕ)

theorem SqAnProg_mixture {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (N Q : J → ℕ) (b : J → ℤ) [∀ i, NeZero (N i)] (m : J → Prop)
    (θ τ : UnitAddCircle) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ i, m i → 1 ≤ ρ * (2 * N i * ‖Q i • θ‖)) :
    ‖𝔼 w, SqAnMasked (m w.1) (SqAnProgression N Q b w • θ + τ)‖ ≤ ρ := by
  rw [SqMdExpectProd]
  refine (SqMdExpectNorm _).trans (expect_le univ_nonempty ?_)
  intro i _
  by_cases hm : m i
  · simp only [SqAnMasked, hm, ite_true, SqAnProgression]
    rw [SqAnCoordinate (Ω:=fun j => Fin (N j)) i
      (fun a => SqMdE ((b i + ((a.val * Q i : ℕ) : ℤ)) • θ + τ))]
    exact SqAnProg_tail _ _ _ _ _ hρ (h i hm)
  · simpa only [SqAnMasked,hm,ite_false,expect_const_zero,norm_zero] using hρ


def SqAnProgBound {Ω : Type*} [Fintype Ω] (z : Ω → ℤ) (mask : Ω → Prop)
    (Q : ℕ) (r D ρ : ℝ) : Prop :=
  ∀ θ τ : UnitAddCircle, D * r < ‖Q • θ‖ →
    ‖𝔼 w, SqAnMasked (mask w) (z w • θ + τ)‖ ≤ ρ

theorem SqAnProgression_bound {J : Type*} [Fintype J] [Nonempty J] [DecidableEq J]
    (N Q : J → ℕ) (b : J → ℤ) [∀ i, NeZero (N i)] (m : J → Prop)
    {Q₀ : ℕ} {L ρ D : ℝ} (hL : 0 < L)
    (hρ : 0 ≤ ρ) (hr : 1 ≤ 2*ρ*D)
    (hd : ∀ i, m i → Q i ∣ Q₀) (hpos : ∀ i, m i → 0 < Q i)
    (hs : ∀ i, m i → L * Q₀ ≤ (N i : ℝ) * Q i) :
    SqAnProgBound (SqAnProgression N Q b) (fun w => m w.1) Q₀ L⁻¹ D ρ := by
  intro θ τ hθ
  apply SqAnProg_mixture N Q b m θ τ hρ
  intro i hi
  have ht := SqAnChainMono (hd i hi) (hpos i hi) hL.le (hs i hi) θ
  have hl := mul_lt_mul_of_pos_left hθ hL
  rw [mul_left_comm, mul_inv_cancel₀ hL.ne', mul_one] at hl
  have hh := mul_le_mul_of_nonneg_left (hl.le.trans ht) (show 0 ≤ 2*ρ by positivity)
  linarith



theorem SqAnProgBound_product {Ω Y : Type*} [Fintype Ω] [Fintype Y] [Nonempty Y]
    {z : Ω → ℤ} {mask : Ω → Prop} {Q : ℕ} {r D ρ : ℝ}
    (h : SqAnProgBound z mask Q r D ρ) :
    SqAnProgBound (fun w : Y × Ω => z w.2) (fun w => mask w.2) Q r D ρ := by
  intro θ τ hθ
  rw [SqMdExpectProd]
  simpa only [Fintype.expect_const] using h θ τ hθ

end


section
open Finset


def SqAnClose {X : Type*} (f : X → UnitAddCircle) (Q : ℕ) (u : ℝ) (x y : X) : Prop :=
  ‖Q • (f x - f y)‖ ≤ u

variable {X : Type*} {f : X → UnitAddCircle} {n N Q Q' C P : ℕ} {u r r' D : ℝ}

theorem SqAnClose_triangle {x y z : X} {s : ℝ}
    (h : SqAnClose f Q r x y) (g : SqAnClose f Q s x z) :
    SqAnClose f Q (r+s) y z := by
  unfold SqAnClose at *
  rw [show f y - f z = (f x - f z) - (f x - f y) by abel, smul_sub]
  exact (norm_sub_le _ _).trans ((add_le_add g h).trans_eq (add_comm _ _))

theorem SqAnClose_symm {x y : X} (h : SqAnClose f Q r x y) : SqAnClose f Q r y x := by
  unfold SqAnClose at *
  rwa [← neg_sub, smul_neg, norm_neg]

theorem SqAnPatch_refine (h : SqAnCover n (SqAnClose f Q r)) (hu : 0 < u)
    (hn : 2*r < N*u) :
    SqAnCover (n*N) (SqAnClose f Q u) := by
  apply SqAnCover_refinePoint h
  intro p
  let a := fun x : {x // SqAnClose f Q r p x} => Q • (f p - f x)
  refine SqAnCover_mono (SqAnArcMesh a (fun x => x.prop) hu hn) le_rfl ?_
  intro x y he
  dsimp only [a] at he
  rw [← smul_sub, show f p - f x - (f p - f y) = -(f x - f y) by abel, smul_neg,
    norm_neg] at he
  exact he

theorem SqAnPatch_final (h : SqAnCover n (SqAnClose f Q r)) (hQ : 0 < Q)
    (hu : 0 < u) (hn : 2*r < N*(Q*u)) :
    SqAnCover (n*(Q*N)) (fun x y => ‖f x - f y‖ ≤ u) := by
  apply SqAnCover_refinePoint h
  intro p
  let a := fun x : {x // SqAnClose f Q r p x} => f x - f p
  refine SqAnCover_mono (SqAnPatchMesh a hQ (fun x => SqAnClose_symm x.prop) hu hn)
    le_rfl ?_
  intro x y he
  dsimp only [a] at he
  rwa [sub_sub_sub_cancel_right] at he




def SqAnJump (f : X → UnitAddCircle) (Q Q' : ℕ) (r r' D : ℝ) (P : ℕ) : Prop :=
  ∀ p : X, ∀ s : Finset X, (∀ x ∈ s, SqAnClose f Q' r' p x) →
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → D*r < ‖Q • (f x - f y)‖) → s.card ≤ P

theorem SqAnJump_step (h : SqAnCover n (SqAnClose f Q' r'))
    (hj : SqAnJump f Q Q' r r' D P)
    (hr : 0 < r) (hD : 0 ≤ D) (hC : 4*D < C) :
    SqAnCover (n*(P*C)) (SqAnClose f Q r) := by
  classical
  apply SqAnCover_refinePoint h
  intro p
  let Y := {x // SqAnClose f Q' r' p x}
  let a := fun x : Y => f x.val
  have hp : SqAnCover P (SqAnClose a Q (D*r + D*r)) := by
    refine SqAnCover_packing (near := SqAnClose a Q (D*r))
      (fun x => ?_) (fun x y => SqAnClose_symm)
      (fun _ _ _ => SqAnClose_triangle) ?_
    · simp [SqAnClose, mul_nonneg hD hr.le]
    intro s hs
    let t := s.image (fun x : Y => x.val)
    have ht : t.card = s.card := card_image_of_injective _ Subtype.val_injective
    rw [← ht]
    apply hj p
    · intro x hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      exact y.prop
    intro x hx y hy hxy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact lt_of_not_ge (hs v hv w hw (fun e => hxy (congrArg Subtype.val e)))
  exact SqAnPatch_refine hp hr (by nlinarith [mul_lt_mul_of_pos_right hC hr])



theorem SqAnPatch_chain {Q : ℕ → ℕ} {r : ℕ → ℝ} {M k j₀ V : ℕ}
    (hr : ∀ i, i ≤ V → 0 < r i) (hV : 1/2 ≤ r V)
    (hD : 0 ≤ D) (hC : 4*D < C) (hP : 0 < P) (hM : 1 ≤ M)
    (hj : ∀ j, j₀ ≤ j → j < V →
      let j' := min V ((j+1)*M)
      SqAnJump f (Q j) (Q j') (r j) (r j') D P)
    (hdepth : V+1 ≤ (j₀+1)*M^k) :
    SqAnCover ((P*C)^k) (SqAnClose f (Q (min V j₀)) (r (min V j₀))) := by
  have hc : 0 < C := by exact_mod_cast (show (0:ℝ) < C by linarith)
  have last (a : ℕ) : SqAnCover ((P*C)^a) (SqAnClose f (Q V) (r V)) := by
    refine SqAnCover_mono (SqAnCover_one (R:=SqAnClose f (Q V) (r V))
      (fun x y => (SqAnHalf _).trans hV)) ?_ (fun _ _ => id)
    exact Nat.one_le_of_lt (by positivity)
  have aux (a : ℕ) (j : ℕ) (hj₀ : j₀ ≤ j) (hb : V+1 ≤ (j+1)*M^a) :
      SqAnCover ((P*C)^a) (SqAnClose f (Q (min V j)) (r (min V j))) := by
    induction a generalizing j with
    | zero =>
      simp only [pow_zero, mul_one] at hb
      rw [min_eq_left (by omega : V ≤ j)]
      exact last _
    | succ a ih =>
      by_cases hjv : V ≤ j
      · rw [min_eq_left hjv]
        exact last _
      have hnext : j+1 ≤ (j+1)*M := Nat.le_mul_of_pos_right _ hM
      have hb' : V+1 ≤ ((j+1)*M+1)*M^a := by
        rw [pow_succ', ← mul_assoc] at hb
        exact hb.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
      rw [min_eq_right (by omega : j ≤ V), pow_succ]
      exact SqAnJump_step (ih ((j+1)*M) (by omega) hb') (hj j hj₀ (by omega))
        (hr _ (by omega)) hD hC
  exact aux _ _ le_rfl hdepth



theorem SqAnPatch_scalar {Q : ℕ → ℕ} {r : ℕ → ℝ} {M k V : ℕ} {s a₀ : ℝ}
    (hr : ∀ i, i ≤ V → 0 < r i) (hV : 1/2 ≤ r V)
    (hD : 0 ≤ D) (hC : 4*D < C) (hP : 0 < P) (hM : 1 ≤ M)
    (ha : 0 < a₀)
    (hj : ∀ j : ℕ, 100*s < (j+1:ℝ)*a₀ → j < V →
      let j' := min V ((j+1)*M)
      SqAnJump f (Q j) (Q j') (r j) (r j') D P)
    (hdepth : V+1 ≤ M^k) (hu : 0 < u)
    (hQ : 0 < Q (min V ⌊100*s/a₀⌋₊))
    (hN : 2*r (min V ⌊100*s/a₀⌋₊) < N*(Q (min V ⌊100*s/a₀⌋₊)*u)) :
    SqAnCover ((P*C)^k * (Q (min V ⌊100*s/a₀⌋₊) * N))
      (fun x y => ‖f x - f y‖ ≤ u) := by
  apply SqAnPatch_final _ hQ hu hN
  refine SqAnPatch_chain hr hV hD hC hP hM ?_ ?_
  · intro j h0 hv
    apply hj j _ hv
    have hh := Nat.lt_floor_add_one (100*s/a₀)
    have h' : (⌊100*s/a₀⌋₊ : ℝ) ≤ j := by exact_mod_cast h0
    exact (div_lt_iff₀ ha).mp (by linarith)
  · exact hdepth.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem SqAnPatch_zero {a₀ s : ℝ} (ha : 0 < a₀) (h : 100*s < a₀) (V : ℕ) :
    min V ⌊100*s/a₀⌋₊ = 0 := by
  rw [Nat.floor_eq_zero.mpr ((div_lt_one ha).mpr h), min_eq_right (Nat.zero_le _)]

end


section
open Finset

open scoped BigOperators Classical ComplexConjugate

variable {I Ω A Y X : Type*} [Fintype I] [Fintype Ω] {k n P N : ℕ} {u ρ : ℝ}


def SqAnScarce (p : Y → Ω → Prop) (k n : ℕ) (u : ℝ) (x : I → Ω) : Prop :=
  ∀ c : Fin k → Y, SqAnProb (fun w => SqAnVote (fun j => p (c j) w)) ≤ u →
    (univ.filter fun i => SqAnVote (fun j => p (c j) (x i))).card < n

theorem SqAnScarce_bound [Nonempty Ω] [DecidableEq I] [Fintype Y]
    (p : Y → Ω → Prop) (k n : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    SqAnProb (fun x : I → Ω => ¬SqAnScarce p k n u x) ≤
      ((Fintype.card Y : ℝ)^k) * ((Nat.choose (Fintype.card I) n : ℝ) * u^n) := by
  let V (c : Fin k → Y) (w : Ω) := SqAnVote (fun j => p (c j) w)
  let bad (c : Fin k → Y) (x : I → Ω) := SqAnProb (V c) ≤ u ∧
    n ≤ (univ.filter fun i => V c (x i)).card
  have hh (c : Fin k → Y) : SqAnProb (bad c) ≤
      (Nat.choose (Fintype.card I) n : ℝ) * u^n := by
    by_cases h : SqAnProb (V c) ≤ u
    · exact (SqAnProb_mono (fun _ hx => hx.2)).trans (SqAnProb_select (V c) h n)
    have he (x : I → Ω) : SqAnInd (bad c x) = 0 := SqAnInd_false (fun hx => h hx.1)
    rw [SqAnProb, expect_eq_zero (fun x _ => he x)]
    positivity
  have h := SqAnProb_union_le bad hh
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h
  refine le_trans (SqAnProb_mono ?_) h
  intro x hx
  unfold SqAnScarce at hx
  push Not at hx
  exact hx

theorem SqAnScarce_impossible [Nonempty Ω] [Fintype A] [Nonempty A] {x : I → Ω}
    {p : Y → Ω → Prop} (h : SqAnScarce p k n u x) (hk : 0 < k)
    (s : Finset I) (hn : 2*n ≤ s.card) (a : A → Y)
    (hs : ∀ b, ∑ i ∈ s, SqAnInd (¬p (a b) (x i)) ≤ s.card / (20:ℝ))
    (hu : SqAnProb (fun w => 4/5 < SqAnProb (fun b => p (a b) w)) + (49/50)^k ≤ u) :
    False := by
  obtain ⟨z,hz⟩ := SqAnVote_sample (fun b => p (a b)) k le_rfl
  have hsmall := h (a ∘ z) (hz.trans hu)
  have hbig := SqAnVote_retain s (fun j i => p (a (z j)) (x i)) hk (fun j => hs (z j))
  let v (i : I) := SqAnVote fun j => p (a (z j)) (x i)
  have hbig' : s.card ≤ 2*(s.filter v).card := by exact_mod_cast hbig
  have hsub : (s.filter v).card ≤ (univ.filter v).card :=
    card_le_card (filter_subset_filter _ (subset_univ _))
  change (univ.filter v).card < n at hsmall
  omega



def SqAnUniform (f : X → Ω → UnitAddCircle) (mask : Ω → Prop)
    (n P : ℕ) (ρ : ℝ) (x : I → Ω) : Prop :=
  ∀ (T : Finset I), 2*n ≤ T.card → (∀ i ∈ T, mask (x i)) →
    ∀ a : Fin (P+1) → X,
    (∀ b, ∑ i ∈ T, SqAnInd (1/50 < ‖f (a b) (x i)‖) ≤ T.card / (20:ℝ)) →
    (∀ b c, b ≠ c →
      ‖𝔼 w, SqAnMasked (mask w) (f (a b) w - f (a c) w)‖ ≤ ρ) → False

def SqAnNear (f : X → Ω → UnitAddCircle) (mask : Ω → Prop) (a b : X) : Prop :=
  ∀ w, mask w → ‖f a w - f b w‖ ≤ 1/100

def SqAnNetTest (f : X → Ω → UnitAddCircle) (mask : Ω → Prop) (c : X → Y)
    (y : Y) (w : Ω) : Prop :=
  mask w ∧ ∃ a : X, c a = y ∧ ‖f a w‖ ≤ 1/50

theorem SqAnScarce_uniform [Nonempty Ω] (f : X → Ω → UnitAddCircle)
    (mask : Ω → Prop) (c : X → Y) (hc : ∀ a b, c a = c b → SqAnNear f mask a b)
    {x : I → Ω} (h : SqAnScarce (SqAnNetTest f mask c) k n u x)
    (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hu : 4*(1 / ((P:ℝ)+1) + ρ) + (49/50)^k ≤ u) :
    SqAnUniform f mask n P ρ x := by
  intro T hn hm a hs ht
  apply SqAnScarce_impossible h hk T hn (c ∘ a)
  · intro b
    refine le_trans (sum_le_sum ?_) (hs b)
    intro i hi
    apply SqAnInd_mono
    intro he
    exact lt_of_not_ge (fun hle => he ⟨hm i hi, a b, rfl, hle⟩)
  · refine (add_le_add_left (SqAnBroad_phase _ mask (fun b => f (a b)) ?_ hρ ht) _).trans ?_
    · intro b w hbw
      obtain ⟨hw, y, hy, hy'⟩ := hbw
      refine ⟨hw, ?_⟩
      have hh := hc y (a b) hy w hw
      have := norm_sub_le (f y w) (f y w - f (a b) w)
      rw [sub_sub_cancel] at this
      linarith
    · simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hu



theorem SqAnUniform_bound [Nonempty Ω] [DecidableEq I] (f : X → Ω → UnitAddCircle)
    (mask : Ω → Prop) (hnet : SqAnCover N (SqAnNear f mask))
    (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hu : 4*(1 / ((P:ℝ)+1) + ρ) + (49/50)^k ≤ u) (n : ℕ) :
    SqAnProb (fun x : I → Ω => ¬SqAnUniform f mask n P ρ x) ≤
      ((N:ℝ)^k) * ((Nat.choose (Fintype.card I) n : ℝ) * u^n) := by
  obtain ⟨c,hc⟩ := hnet
  have hu' : 0 ≤ u := le_trans (by positivity) hu
  have h := SqAnScarce_bound (I:=I) (SqAnNetTest f mask c) k n u hu'
  rw [Fintype.card_fin] at h
  refine le_trans (SqAnProb_mono ?_) h
  exact fun _ hx he => hx (SqAnScarce_uniform f mask c hc he hk hρ hu)

omit [Fintype I] in
theorem SqAnUniform_pack {f : X → Ω → UnitAddCircle} {mask : Ω → Prop} {x : I → Ω}
    (h : SqAnUniform f mask n P ρ x) (T : Finset I) (hn : 2*n ≤ T.card)
    (hm : ∀ i ∈ T, mask (x i)) (s : Finset A) (a : A → X)
    (hs : ∀ b ∈ s, ∑ i ∈ T, SqAnInd (1/50 < ‖f (a b) (x i)‖) ≤ T.card / (20:ℝ))
    (ht : ∀ b ∈ s, ∀ c ∈ s, b ≠ c →
      ‖𝔼 w, SqAnMasked (mask w) (f (a b) w - f (a c) w)‖ ≤ ρ) :
    s.card ≤ P := by
  by_contra! hP
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (P+1)) ≤ Fintype.card s by
      simp only [Fintype.card_fin, Fintype.card_coe]; omega)
  apply h T hn hm (fun i => a (e i))
  · exact fun i => hs _ (e i).prop
  · intro i j hij
    exact ht _ (e i).prop _ (e j).prop (fun he => hij (e.injective (Subtype.ext he)))

end


section
open Finset

open scoped BigOperators Classical


abbrev SqAnAnchors (Q' : ℕ) (r' : ℝ) :=
  {a : UnitAddCircle × UnitAddCircle // ‖Q' • a.1‖ ≤ r'}

noncomputable def SqAnScalar {Ω : Type*} (z : Ω → ℤ) (Q' : ℕ) (r' : ℝ)
    (a : SqAnAnchors Q' r') (w : Ω) : UnitAddCircle := z w • a.val.1 + a.val.2

variable {X I Ω : Type*} {z : Ω → ℤ} {mask : Ω → Prop} {Q Q' n P N k : ℕ}
    {r r' D ρ s u v : ℝ}

theorem SqAnAnchor_net (hQ' : 0 < Q') (hv : 0 < v) (hn : 2*r' < N*(Q'*v))
    (hz : ∀ w, mask w → ‖z w‖*v ≤ 1/200) :
    SqAnCover ((Q'*N)*1000) (SqAnNear (SqAnScalar z Q' r') mask) := by
  let a := fun x : SqAnAnchors Q' r' => x.val.1
  let b := fun x : SqAnAnchors Q' r' => x.val.2
  have ha := SqAnPatchMesh a hQ' (fun x => x.prop) hv hn
  have hb := SqAnCircleMesh (n:=1000) b (u:=1/1000*2) (by norm_num) (by norm_num)
  refine SqAnCover_mono (SqAnCover_prod ha hb) le_rfl ?_
  intro x y he w hw
  change ‖z w • a x + b x - (z w • a y + b y)‖ ≤ _
  rw [add_sub_add_comm, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  have h := (norm_zsmul_le (z w) _).trans
    ((mul_le_mul_of_nonneg_left he.1 (norm_nonneg _)).trans (hz w hw))
  linarith [he.2]



def SqAnGoodScalar (z : I → ℤ) (T : Finset I) (θ τ : X → UnitAddCircle) (s : ℝ) : Prop :=
  ∀ x, ∑ i ∈ T, SqAnInd (1/100 < ‖z i • θ x + τ x‖) ≤ s

theorem SqAnGoodScalar_sub {z : I → ℤ} {T : Finset I} {θ τ : X → UnitAddCircle}
    (h : SqAnGoodScalar z T θ τ s) {S : Finset I} (hS : S ⊆ T) :
    SqAnGoodScalar z S θ τ s :=
  fun x => (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => SqAnInd_nonneg _)).trans (h x)

theorem SqAnGoodScalar_diff {z : I → ℤ} {T : Finset I} {θ τ : X → UnitAddCircle}
    (h : SqAnGoodScalar z T θ τ s) (x y : X) :
    ∑ i ∈ T, SqAnInd (1/50 < ‖z i • (θ x - θ y) + (τ x - τ y)‖) ≤ 2*s := by
  rw [two_mul]
  refine (le_trans ?_ (add_le_add (h x) (h y)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine (le_trans (SqAnInd_mono ?_) (SqAnInd_or _ _))
  intro he
  rw [smul_sub, ← add_sub_add_comm] at he
  by_contra! hle
  linarith [norm_sub_le (z i • θ x + τ x) (z i • θ y + τ y)]

variable [Fintype Ω]

theorem SqAnAnchor_jump {x : I → Ω} {T : Finset I} {θ τ : X → UnitAddCircle}
    (h : SqAnUniform (SqAnScalar z Q' r') mask n P ρ x)
    (hprog : SqAnProgBound z mask Q r D ρ)
    (ht : 2*n ≤ T.card) (hm : ∀ i ∈ T, mask (x i))
    (he : 100*s ≤ T.card) (hg : SqAnGoodScalar (z ∘ x) T θ τ s) :
    SqAnJump θ Q Q' r r' D P := by
  intro p S hS hd
  let a (b : S) : SqAnAnchors Q' r' :=
    ⟨(θ b - θ p, τ b - τ p), SqAnClose_symm (hS b b.prop)⟩
  have hev (b : S) (w : Ω) :
      SqAnScalar z Q' r' (a b) w = z w • (θ b - θ p) + (τ b - τ p) := rfl
  rw [← card_attach]
  apply SqAnUniform_pack h T ht hm S.attach a
  · intro b _
    simp_rw [hev]
    exact (SqAnGoodScalar_diff hg b p).trans (by linarith)
  · intro b _ c _ hbc
    have hh (w : Ω) : SqAnScalar z Q' r' (a b) w - SqAnScalar z Q' r' (a c) w =
        z w • (θ b - θ c) + (τ b - τ c) := by
      rw [hev, hev, add_sub_add_comm, ← smul_sub, sub_sub_sub_cancel_right,
        sub_sub_sub_cancel_right]
    simp_rw [hh]
    exact hprog _ _ (hd _ b.prop _ c.prop (fun heq => hbc (Subtype.ext heq)))



theorem SqAnAnchor_bound [Fintype I] [DecidableEq I] [Nonempty Ω]
    (hQ' : 0 < Q') (hv : 0 < v) (hn : 2*r' < N*(Q'*v))
    (hz : ∀ w, mask w → ‖z w‖*v ≤ 1/200)
    (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hu : 4*(1 / ((P:ℝ)+1) + ρ) + (49/50)^k ≤ u) (n : ℕ) :
    SqAnProb (fun x : I → Ω => ¬SqAnUniform (SqAnScalar z Q' r') mask n P ρ x) ≤
      (((Q':ℝ)*N*1000)^k) * ((Nat.choose (Fintype.card I) n : ℝ) * u^n) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    SqAnUniform_bound (I:=I) _ _ (SqAnAnchor_net hQ' hv hn hz) hk hρ hu n

end


section
open Finset

open scoped BigOperators Classical


abbrev SqAnFrequencies {I : Type*} (z : I → ℤ) (T : Finset I) (s : ℝ) :=
  {p : UnitAddCircle × UnitAddCircle //
    ∑ i ∈ T, SqAnInd (1/100 < ‖z i • p.1 + p.2‖) ≤ s}

def SqAnScalarCover {I : Type*} (z : I → ℤ) (T : Finset I) (s u : ℝ) (N : ℕ) : Prop :=
  SqAnCover N (fun x y : SqAnFrequencies z T s => ‖x.val.1 - y.val.1‖ ≤ u)

variable {I Ω X : Type*} {T : Finset I} {s u : ℝ} {K : ℕ}

theorem SqAnScalarCover_use {z : I → ℤ} {θ τ : X → UnitAddCircle}
    (h : SqAnScalarCover z T s u K) (hg : SqAnGoodScalar z T θ τ s) :
    SqAnCover K (fun x y => ‖θ x - θ y‖ ≤ u) :=
  SqAnCover_pull h (fun x => ⟨(θ x, τ x), hg x⟩)

theorem SqAnScalarCover_trivial {z : I → ℤ} (hu : 0 < u) (hK : 1 < K*u) :
    SqAnScalarCover z T s u K :=
  SqAnCircleMesh (fun p : SqAnFrequencies z T s => p.val.1) hu hK


def SqAnNext (V M j : ℕ) : ℕ := min V ((j+1)*M)

variable [Fintype Ω] {V M P C k k₀ : ℕ} {n Q N : ℕ → ℕ} {r : ℕ → ℝ}
    {ρ D a₀ v η : ℝ} {z : Ω → ℤ} {mask : ℕ → Ω → Prop} {x : I → Ω}

def SqAnChainEvent (z : Ω → ℤ) (mask : ℕ → Ω → Prop) (Q n : ℕ → ℕ) (r : ℕ → ℝ)
    (V M P : ℕ) (ρ : ℝ) (x : I → Ω) : Prop :=
  ∀ j, j < V → SqAnUniform (SqAnScalar z (Q (SqAnNext V M j)) (r (SqAnNext V M j)))
    (mask j) (n j) P ρ x

def SqAnPrefix (T : Finset I) (h : ℕ → I → Prop) (V : ℕ) (a₀ : ℝ) : Prop :=
  ∀ j : ℕ, j < V → ((j:ℝ)+1)*a₀ ≤ (T.filter (h j)).card

theorem SqAnChainEvent_bound [Fintype I] [DecidableEq I] [Nonempty Ω]
    (hQ : ∀ j, j ≤ V → 0 < Q j)
    (hv : 0 < v) (hn : ∀ j, j ≤ V → 2*r j < N j*(Q j*v))
    (hz : ∀ j, j < V → ∀ w, mask j w → ‖z w‖*v ≤ 1/200)
    (hk : 0 < k) (hρ : 0 ≤ ρ) (hη : 4*(1 / ((P:ℝ)+1) + ρ) + (49/50)^k ≤ η)
    (n : ℕ → ℕ) (M : ℕ) :
    SqAnProb (fun x : I → Ω => ¬SqAnChainEvent z mask Q n r V M P ρ x) ≤
      ∑ j ∈ range V, (((Q (SqAnNext V M j):ℝ)*N (SqAnNext V M j)*1000)^k) *
        ((Nat.choose (Fintype.card I) (n j) : ℝ) * η^(n j)) := by
  let bad (j : ℕ) (w : I → Ω) :=
    ¬SqAnUniform (SqAnScalar z (Q (SqAnNext V M j)) (r (SqAnNext V M j)))
      (mask j) (n j) P ρ w
  refine le_trans (SqAnProb_mono ?_) ((SqAnProb_union (range V) bad).trans ?_)
  · intro w hw
    unfold SqAnChainEvent at hw
    push Not at hw
    obtain ⟨j,hj,h⟩ := hw
    exact ⟨j,mem_range.mpr hj,h⟩
  apply sum_le_sum
  intro j hj
  have hle : SqAnNext V M j ≤ V := min_le_left _ _
  exact SqAnAnchor_bound (hQ _ hle) hv (hn _ hle) (hz _ (mem_range.mp hj)) hk hρ hη (n j)




theorem SqAnScalarCover_chain
    (hev : SqAnChainEvent z mask Q n r V M P ρ x)
    (hp : ∀ j, j < V → SqAnProgBound z (mask j) (Q j) (r j) D ρ)
    (ht : SqAnPrefix T (fun j => mask j ∘ x) V a₀)
    (hn : ∀ j : ℕ, j < V → 2*(n j:ℝ) ≤ ((j:ℝ)+1)*a₀)
    (hr : ∀ i, i ≤ V → 0 < r i) (hV : 1/2 ≤ r V)
    (hD : 0 ≤ D) (hC : 4*D < C) (hP : 0 < P) (hM : 1 ≤ M)
    (ha : 0 < a₀) (hdepth : V+1 ≤ M^k₀) (hu : 0 < u)
    (hQ : 0 < Q (min V ⌊100*s/a₀⌋₊))
    (hK : 2*r (min V ⌊100*s/a₀⌋₊) < K*(Q (min V ⌊100*s/a₀⌋₊)*u)) :
    SqAnScalarCover (z ∘ x) T s u ((P*C)^k₀ * (Q (min V ⌊100*s/a₀⌋₊)*K)) := by
  let θ (p : SqAnFrequencies (z ∘ x) T s) := p.val.1
  let τ (p : SqAnFrequencies (z ∘ x) T s) := p.val.2
  have hg : SqAnGoodScalar (z ∘ x) T θ τ s := fun p => p.prop
  refine SqAnPatch_scalar (f:=θ) hr hV hD hC hP hM ha ?_ hdepth hu hQ hK
  intro j hjs hj
  let S := T.filter (mask j ∘ x)
  have hc : ((j:ℝ)+1)*a₀ ≤ S.card := ht _ hj
  have he : 2*n j ≤ S.card := by exact_mod_cast (hn j hj).trans hc
  exact SqAnAnchor_jump (hev j hj) (hp j hj) he (fun i hi => (mem_filter.mp hi).2)
    (hjs.le.trans hc) (SqAnGoodScalar_sub hg (filter_subset _ _))


theorem SqAnScalarCover_early
    (hev : SqAnChainEvent z mask Q n r V M P ρ x)
    (hp : ∀ j, j < V → SqAnProgBound z (mask j) (Q j) (r j) D ρ)
    (ht : SqAnPrefix T (fun j => mask j ∘ x) V a₀)
    (hn : ∀ j : ℕ, j < V → 2*(n j:ℝ) ≤ ((j:ℝ)+1)*a₀)
    (hr : ∀ i, i ≤ V → 0 < r i) (hV : 1/2 ≤ r V)
    (hD : 0 ≤ D) (hC : 4*D < C) (hP : 0 < P) (hM : 1 ≤ M)
    (ha : 0 < a₀) (hdepth : V+1 ≤ M^k₀) (hu : 0 < u)
    (hQ : Q 0 = 1) (hs : 100*s < a₀) (hK : 2*r 0 < K*u) :
    SqAnScalarCover (z ∘ x) T s u ((P*C)^k₀ * K) := by
  have hj := SqAnPatch_zero ha hs V
  have hq : Q (min V ⌊100*s/a₀⌋₊) = 1 := by rw [hj,hQ]
  have hk : 2*r (min V ⌊100*s/a₀⌋₊) < K*(Q (min V ⌊100*s/a₀⌋₊)*u) := by
    simpa only [hj,hQ, Nat.cast_one, one_mul] using hK
  have h := SqAnScalarCover_chain hev hp ht hn hr hV hD hC hP hM ha hdepth hu
    (show 0 < Q (min V ⌊100*s/a₀⌋₊) by rw [hq]; decide) hk
  simpa only [hq, one_mul] using h

end


section
open Finset

open scoped Classical

variable {ι J I X : Type*}



def SqAnDot [Fintype ι] {A : Type*} [AddCommGroup A] (w : ι → ℤ) (a : ι → A) : A :=
  ∑ j, w j • a j

abbrev SqAnPhase (ι : Type*) := (ι → UnitAddCircle) × UnitAddCircle × UnitAddCircle

noncomputable def SqAnValue [Fintype ι] (w : ι → ℤ) (z : ℤ)
    (a : SqAnPhase ι) : UnitAddCircle := SqAnDot w a.1 + z • a.2.1 + a.2.2

noncomputable def SqAnLevel [Fintype ι] (w : I → ι → ℤ) (z : I → ℤ)
    (T : Finset I) (a : SqAnPhase ι) : ℝ := ∑ i ∈ T, ‖SqAnValue (w i) (z i) a‖^2

noncomputable def SqAnLength [Fintype ι] (w : ι → ℤ) : ℝ := ∑ j, ‖w j‖

variable [Fintype ι]

theorem SqAnDot_sub {A : Type*} [AddCommGroup A] (w : ι → ℤ) (a b : ι → A) :
    SqAnDot w (a-b) = SqAnDot w a - SqAnDot w b := by
  simp only [SqAnDot, Pi.sub_apply, smul_sub, sum_sub_distrib]

theorem SqAnDot_add {A : Type*} [AddCommGroup A] (w : ι → ℤ) (a b : ι → A) :
    SqAnDot w (a+b) = SqAnDot w a + SqAnDot w b := by
  simp only [SqAnDot, Pi.add_apply, smul_add, sum_add_distrib]

theorem SqAnDot_scale (w : ι → ℤ) (a : ι → ℝ) (u : ℝ) :
    SqAnDot w (u • a) = u * SqAnDot w a := by
  simp only [SqAnDot, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem SqAnDot_nsmul {A : Type*} [AddCommGroup A] (w : ι → ℤ) (a : ι → A) (k : ℕ) :
    SqAnDot w (k • a) = k • SqAnDot w a := by
  simp only [SqAnDot, Pi.smul_apply, smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem SqAnDot_apply (w : ι → ℤ) (a : ι → ℝ) :
    SqAnDot w a = ∑ j, (w j:ℝ) * a j := by simp only [SqAnDot, zsmul_eq_mul]

theorem SqAnDot_mod (w : ι → ℤ) (a : ι → ℝ) :
    SqAnMod (SqAnDot w a) = SqAnDot w (SqAnMod ∘ a) := by
  simp only [SqAnDot, Function.comp_apply, map_sum, map_zsmul]

theorem SqAnDot_norm {A : Type*} [SeminormedAddCommGroup A] (w : ι → ℤ) (a : ι → A)
    {u : ℝ} (h : ∀ j, ‖a j‖ ≤ u) : ‖SqAnDot w a‖ ≤ SqAnLength w * u := by
  unfold SqAnDot SqAnLength
  rw [sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun j _ =>
    (norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left (h j) (norm_nonneg _)))

theorem SqAnValue_sub (w : ι → ℤ) (z : ℤ) (a b : SqAnPhase ι) :
    SqAnValue w z (a-b) = SqAnValue w z a - SqAnValue w z b := by
  simp only [SqAnValue, Prod.fst_sub, Prod.snd_sub, SqAnDot_sub, smul_sub]
  abel

theorem SqAnValue_nsmul (w : ι → ℤ) (z : ℤ) (a : SqAnPhase ι) (k : ℕ) :
    SqAnValue w z (k • a) = k • SqAnValue w z a := by
  change SqAnDot w (k • a.1) + z • (k • a.2.1) + k • a.2.2 =
    k • (SqAnDot w a.1 + z • a.2.1 + a.2.2)
  rw [SqAnDot_nsmul, smul_add, smul_add, smul_comm z k]

theorem SqAnValue_bound {w : ι → ℤ} {z : ℤ} {a b : SqAnPhase ι} {u v t : ℝ}
    (ha : ∀ j, ‖a.1 j - b.1 j‖ ≤ u)
    (hθ : ‖a.2.1 - b.2.1‖ ≤ v) (hτ : ‖a.2.2 - b.2.2‖ ≤ t) :
    ‖SqAnValue w z a - SqAnValue w z b‖ ≤ SqAnLength w*u + ‖z‖*v + t := by
  rw [← SqAnValue_sub]
  change ‖SqAnDot w (a.1-b.1) + z • (a.2.1-b.2.1) + (a.2.2-b.2.2)‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (SqAnDot_norm _ _ ha)
      ((norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_left hθ (norm_nonneg _))))) hτ)

theorem SqAnSq_sub {A : Type*} [SeminormedAddCommGroup A] (a b : A) :
    ‖a-b‖^2 ≤ 2*(‖a‖^2 + ‖b‖^2) := by
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2,
    sq_nonneg (‖a‖ - ‖b‖)]

theorem SqAnLevel_nsmul (w : I → ι → ℤ) (z : I → ℤ) (T : Finset I)
    (a : SqAnPhase ι) (k : ℕ) :
    SqAnLevel w z T (k • a) ≤ (k:ℝ)^2 * SqAnLevel w z T a := by
  unfold SqAnLevel
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [SqAnValue_nsmul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) norm_nsmul_le _

theorem SqAnLevel_sub (w : I → ι → ℤ) (z : I → ℤ) (T : Finset I)
    (a b : SqAnPhase ι) :
    SqAnLevel w z T (a-b) ≤ 2 * (SqAnLevel w z T a + SqAnLevel w z T b) := by
  unfold SqAnLevel
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [SqAnValue_sub]
  exact SqAnSq_sub _ _


noncomputable def SqAnMass (a : ι → UnitAddCircle) : ℝ := ∑ i, ‖a i‖^2

noncomputable def SqAnCap (B : ℝ) (a : ι → UnitAddCircle) : ℝ :=
  ∑ i, min 1 ((B * ‖a i‖)^2)

theorem SqAnCap_sub (B : ℝ) (a b : ι → UnitAddCircle) :
    SqAnCap B (a-b) ≤ 2 * (SqAnCap B a + SqAnCap B b) := by
  unfold SqAnCap
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [Pi.sub_apply]
  by_cases ha : (B*‖a i‖)^2 ≤ 1
  · rw [min_eq_right ha]
    by_cases hb : (B*‖b i‖)^2 ≤ 1
    · rw [min_eq_right hb]
      apply (min_le_right _ _).trans
      nlinarith [mul_le_mul_of_nonneg_left (SqAnSq_sub (a i) (b i)) (sq_nonneg B)]
    rw [min_eq_left (le_of_not_ge hb)]
    exact (min_le_left _ _).trans (by nlinarith [sq_nonneg (B*‖a i‖)])
  rw [min_eq_left (le_of_not_ge ha)]
  exact (min_le_left _ _).trans
    (by linarith [le_min (by norm_num : (0:ℝ) ≤ 1) (sq_nonneg (B*‖b i‖))])

theorem SqAnCap_neg (B : ℝ) (a : ι → UnitAddCircle) :
    SqAnCap B (-a) = SqAnCap B a := by simp [SqAnCap]

end


section
open Finset

open scoped BigOperators Classical

variable {ι D J : Type*} [Fintype D] {B : ℕ}



noncomputable def SqAnWord (w : D → SqMdDraw ι B) (i : ι) : ℤ :=
  ∑ j, if (w j).1 = i then SqMdEps (w j).2 else 0

theorem SqAnDigit_length (d : Fin B × Fin B) : ‖SqMdEps d‖ ≤ (B:ℝ) := by
  rw [Int.norm_eq_abs, SqMdEps, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  have h₁ : (d.1.val:ℝ) < B := by exact_mod_cast d.1.isLt
  have h₂ : (d.2.val:ℝ) < B := by exact_mod_cast d.2.isLt
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) d.1.val, Nat.cast_nonneg (α:=ℝ) d.2.val]

variable [Fintype ι]

theorem SqAnWord_eval {A : Type*} [AddCommGroup A] (w : D → SqMdDraw ι B) (a : ι → A) :
    SqAnDot (SqAnWord w) a = SqMdEval a w := by
  simp only [SqAnDot,SqAnWord,sum_smul,ite_smul,zero_smul,SqMdEval]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by simp

theorem SqAnWord_length (w : D → SqMdDraw ι B) :
    SqAnLength (SqAnWord w) ≤ Fintype.card D * (B:ℝ) := by
  unfold SqAnLength SqAnWord
  refine (sum_le_sum (fun i _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  calc
    _ = ∑ j, ‖SqMdEps (w j).2‖ := by
      apply sum_congr rfl
      intro j _
      simp [apply_ite norm]
    _ ≤ ∑ _j : D, (B:ℝ) := sum_le_sum (fun _ _ => SqAnDigit_length _)
    _ = _ := by simp


abbrev SqAnPop (ι D J : Type*) (B : ℕ) := (D → SqMdDraw ι B) × J

theorem SqAnValue_word (w : D → SqMdDraw ι B) (z : ℤ) (a : SqAnPhase ι) :
    SqMdE (SqAnValue (SqAnWord w) z a) =
      SqMdE (SqMdEval a.1 w) * SqMdE (z • a.2.1 + a.2.2) := by
  rw [SqAnValue, SqAnWord_eval, add_assoc, SqMdE_add]

variable [Nonempty ι] [Fintype J] [Nonempty J]

theorem SqAnWord_char (hB : 2 ≤ B) (z : J → ℤ) (a : SqAnPhase ι) :
    ‖𝔼 w : SqAnPop ι D J B, SqMdE (SqAnValue (SqAnWord w.1) (z w.2) a)‖ ≤
      Real.exp (-(Fintype.card D * (SqAnCap B a.1 / Fintype.card ι / 4))) := by
  rw [SqMdExpectProd]
  simp_rw [SqAnValue_word, ← mul_expect]
  rw [← expect_mul, norm_mul]
  have h : ‖𝔼 y, SqMdE (z y • a.2.1 + a.2.2)‖ ≤ 1 :=
    (SqMdExpectNorm _).trans (expect_le univ_nonempty (fun _ _ => (SqMdE_norm _).le))
  apply (mul_le_of_le_one_right (norm_nonneg _) h).trans
  have h' := SqMdEval_scaled D hB a.1
  rw [Fintype.expect_eq_sum_div_card (fun i => min 1 (((B:ℝ) * ‖a.1 i‖)^2))] at h'
  exact h'


theorem SqAnWord_corr (hB : 2 ≤ B) (z : J → ℤ) {a b : SqAnPhase ι} {ρ H : ℝ}
    (hH : H < SqAnCap B (a.1-b.1))
    (hρ : Real.exp (-(Fintype.card D * (H / Fintype.card ι / 4))) ≤ ρ) :
    ‖𝔼 w : SqAnPop ι D J B, SqAnMasked True
        (SqAnValue (SqAnWord w.1) (z w.2) a - SqAnValue (SqAnWord w.1) (z w.2) b)‖ ≤ ρ := by
  simp only [SqAnMasked, ite_true, ← SqAnValue_sub]
  refine (SqAnWord_char (D:=D) hB z (a-b)).trans (le_trans ?_ hρ)
  change Real.exp (-(Fintype.card D * (SqAnCap B (a.1-b.1) / Fintype.card ι / 4))) ≤ _
  gcongr

end


section
open Finset

open scoped BigOperators Classical

variable {ι I Ω X : Type*} [Fintype ι] {n P k L N : ℕ} {u v B H ρ E : ℝ}


def SqAnCoarse (w : I → ι → ℤ) (z : I → ℤ) (T : Finset I) (B H E : ℝ) (P : ℕ) : Prop :=
  SqAnCover P (fun a b : {a : SqAnPhase ι // SqAnLevel w z T a ≤ E} =>
    SqAnCap B (a.val.1 - b.val.1) ≤ H)

theorem SqAnCoarse_use {w : I → ι → ℤ} {z : I → ℤ} {T : Finset I}
    (h : SqAnCoarse w z T B H E P)
    (a : X → SqAnPhase ι) (ha : ∀ x, SqAnLevel w z T (a x) ≤ E) :
    SqAnCover P (fun x y => SqAnCap B ((a x).1 - (a y).1) ≤ H) :=
  SqAnCover_pull h (fun x => ⟨a x,ha x⟩)

theorem SqAnPhase_net (w : Ω → ι → ℤ) (z : Ω → ℤ)
    (hu : 0 < u) (hv : 0 < v) (hL : 1 < L*u) (hN : 1 < N*v)
    (hw : ∀ i, SqAnLength (w i)*u ≤ 1/300) (hz : ∀ i, ‖z i‖*v ≤ 1/300) :
    SqAnCover (L^Fintype.card ι * (N*1000))
      (SqAnNear (fun (a : SqAnPhase ι) i => SqAnValue (w i) (z i) a) (fun _ => True)) := by
  have ha := SqAnCover_vector (n:=L) (X:=SqAnPhase ι) (ι:=ι) (r:=fun j (a b : SqAnPhase ι) => ‖a.1 j - b.1 j‖ ≤ u)
    (fun j => SqAnCircleMesh (fun a : SqAnPhase ι => a.1 j) hu hL)
  have hθ := SqAnCircleMesh (fun a : SqAnPhase ι => a.2.1) hv hN
  have hτ := SqAnCircleMesh (n:=1000) (u:=1/300) (fun a : SqAnPhase ι => a.2.2)
    (by norm_num) (by norm_num)
  refine SqAnCover_mono (SqAnCover_prod ha (SqAnCover_prod hθ hτ)) le_rfl ?_
  intro a b hh i _
  exact (SqAnValue_bound (w:=w i) (z:=z i) (a:=a) (b:=b) hh.1 hh.2.1 hh.2.2).trans (by linarith [hw i, hz i])

theorem SqAnLevel_pass {w : I → ι → ℤ} {z : I → ℤ} {T : Finset I}
    {a : SqAnPhase ι} (h : SqAnLevel w z T a ≤ E) (he : 50000*E ≤ T.card) :
    ∑ i ∈ T, SqAnInd (1/50 < ‖SqAnValue (w i) (z i) a‖) ≤ T.card / (20:ℝ) := by
  have hb (t : ℝ) : SqAnInd (1/50 < t) ≤ 2500 * t^2 := by
    by_cases ht : 1/50 < t
    · rw [SqAnInd_true ht]; nlinarith
    · rw [SqAnInd_false ht]; positivity
  have hm := sum_le_sum (s:=T) (fun i _ => hb ‖SqAnValue (w i) (z i) a‖)
  rw [← mul_sum] at hm
  unfold SqAnLevel at h
  linarith

variable [Fintype Ω]

theorem SqAnCoarse_of_uniform {w : Ω → ι → ℤ} {z : Ω → ℤ} {x : I → Ω}
    (h : SqAnUniform (fun a i => SqAnValue (w i) (z i) a) (fun _ => True) n P ρ x)
    (hH : 0 ≤ H)
    (hc : ∀ a b : SqAnPhase ι, H < SqAnCap B (a.1-b.1) →
        ‖𝔼 i, SqAnMasked True (SqAnValue (w i) (z i) a - SqAnValue (w i) (z i) b)‖ ≤ ρ)
    (T : Finset I) (hn : 2*n ≤ T.card) (he : 50000*E ≤ T.card) :
    SqAnCoarse (w ∘ x) (z ∘ x) T B (4*H) E P := by
  let A := {a : SqAnPhase ι // SqAnLevel (w ∘ x) (z ∘ x) T a ≤ E}
  let near (a b : A) := SqAnCap B (a.val.1 - b.val.1) ≤ H
  refine SqAnCover_packing (near:=near) ?_ ?_ ?_ ?_
  · intro a
    simpa [near, SqAnCap] using hH
  · intro a b he
    unfold near
    rw [← neg_sub, SqAnCap_neg]
    exact he
  · intro p a b ha hb
    change SqAnCap B (a.val.1 - b.val.1) ≤ _
    rw [show a.val.1 - b.val.1 = (p.val.1 - b.val.1) - (p.val.1 - a.val.1) by abel]
    unfold near at ha hb
    exact (SqAnCap_sub _ _ _).trans (by linarith)
  · intro s hs
    apply SqAnUniform_pack h T hn (fun _ _ => trivial) s (fun a => a.val)
    · exact fun a _ => SqAnLevel_pass a.prop he
    · intro a ha b hb hab
      exact hc _ _ (lt_of_not_ge (hs a ha b hb hab))

theorem SqAnCoarse_bound [Nonempty Ω] [Fintype I] [DecidableEq I]
    (w : Ω → ι → ℤ) (z : Ω → ℤ) (hu : 0 < u) (hv : 0 < v)
    (hL : 1 < L*u) (hN : 1 < N*v)
    (hw : ∀ i, SqAnLength (w i)*u ≤ 1/300) (hz : ∀ i, ‖z i‖*v ≤ 1/300)
    {η : ℝ} (hk : 0 < k) (hρ : 0 ≤ ρ)
    (hη : 4*(1 / ((P:ℝ)+1) + ρ) + (49/50)^k ≤ η) (n : ℕ) :
    SqAnProb (fun x : I → Ω => ¬SqAnUniform
      (fun a i => SqAnValue (w i) (z i) a) (fun _ => True) n P ρ x) ≤
      (((L:ℝ)^Fintype.card ι * N * 1000)^k) * ((Nat.choose (Fintype.card I) n : ℝ)*η^n) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_assoc] using
    SqAnUniform_bound (I:=I) _ _ (SqAnPhase_net w z hu hv hL hN hw hz) hk hρ hη n



theorem SqAnCoarse_smoothed {D J : Type*} [Fintype D] [Fintype J] [Nonempty J] [Nonempty ι]
    [Fintype I] [DecidableEq I] {b : ℕ} (hb : 2 ≤ b) (z : J → ℤ)
    (hu : 0 < u) (hv : 0 < v) (hL : 1 < L*u) (hN : 1 < N*v)
    (hw : Fintype.card D*(b:ℝ)*u ≤ 1/300) (hz : ∀ i, ‖z i‖*v ≤ 1/300)
    {η : ℝ} (hk : 0 < k) (hρ : Real.exp (-(Fintype.card D * (H / Fintype.card ι / 4))) ≤ ρ)
    (hH : 0 ≤ H) (hη : 4*(1 / ((P:ℝ)+1) + ρ) + (49/50)^k ≤ η) (n : ℕ) :
    SqAnProb (fun x : I → SqAnPop ι D J b =>
      ¬∀ T : Finset I, 2*n ≤ T.card → ∀ E : ℝ, 50000*E ≤ T.card →
        SqAnCoarse (fun i => SqAnWord (x i).1) (fun i => z (x i).2) T b (4*H) E P) ≤
      (((L:ℝ)^Fintype.card ι * N * 1000)^k) * ((Nat.choose (Fintype.card I) n : ℝ)*η^n) := by
  have : NeZero b := ⟨by omega⟩
  let w := fun a : SqAnPop ι D J b => SqAnWord a.1
  have hw' (a : SqAnPop ι D J b) : SqAnLength (w a)*u ≤ 1/300 :=
    (mul_le_mul_of_nonneg_right (SqAnWord_length _) hu.le).trans hw
  refine le_trans (SqAnProb_mono ?_) (SqAnCoarse_bound (I:=I) w (z ∘ Prod.snd)
    hu hv hL hN hw' (fun a => hz _) hk ((Real.exp_pos _).le.trans hρ) hη n)
  intro x hx h
  apply hx
  intro T hn E he
  exact SqAnCoarse_of_uniform h hH (fun _ _ h' => SqAnWord_corr hb z h' hρ) T hn he

end


section
open Finset

open scoped Classical BigOperators

variable {h n N : ℕ} {u : ℝ}

noncomputable def SqAnTestCount (h : ℕ) : ℕ := ⌈Real.exp (10*h)⌉₊
noncomputable def SqAnTestError (h : ℕ) : ℝ := Real.exp (-(10*h))
noncomputable def SqAnHitError (h : ℕ) : ℝ := Real.exp (-(6*h))
noncomputable def SqAnJumpCost (h : ℕ) : ℕ := ⌈5*Real.exp (10*h)⌉₊
noncomputable def SqAnJumpGap (h : ℕ) : ℝ := Real.exp (10*h)

theorem SqAnCeil_bound {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x :=
  (Nat.ceil_lt_add_one (by linarith : 0 ≤ x)).le.trans (by linarith)

theorem SqAnExp_pow (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  rw [← mul_one (n:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _

theorem SqAnTestCount_pos (h : ℕ) : 0 < SqAnTestCount h :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

theorem SqAnTestCount_upper (h : ℕ) (hh : 1 ≤ h) :
    (SqAnTestCount h:ℝ) ≤ Real.exp (11*h) := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  refine (SqAnCeil_bound (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 10*(h:ℝ)))).trans ?_
  rw [show (11:ℝ)*h = h+10*h by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp h]) (Real.exp_pos _).le

theorem SqAnJumpCost_upper (h : ℕ) (hh : 1 ≤ h) :
    (SqAnJumpCost h:ℝ) ≤ Real.exp (14*h) := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have he : 1 ≤ Real.exp (10*h) := Real.one_le_exp_iff.mpr (by positivity)
  have he' : (10:ℝ) ≤ Real.exp (4*h) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (by norm_num; linarith : ((4:ℕ):ℝ) ≤ 4*h))
    exact (by norm_num : (10:ℝ) ≤ 2^4).trans (SqAnExp_pow _)
  refine (SqAnCeil_bound (by linarith : 1 ≤ 5*Real.exp (10*h))).trans ?_
  rw [show (14:ℝ)*h = 4*h+10*h by ring,Real.exp_add]
  linarith [mul_le_mul_of_nonneg_right he' (Real.exp_pos (10*h)).le]

theorem SqAnJumpCost_lower (h : ℕ) : 4*SqAnJumpGap h < SqAnJumpCost h := by
  exact lt_of_lt_of_le (by unfold SqAnJumpGap; linarith [Real.exp_pos (10*h)])
    (Nat.le_ceil (5*Real.exp (10*h)))

theorem SqAnJumpGap_corr (h : ℕ) : 1 ≤ 2 * SqAnTestError h * SqAnJumpGap h := by
  rw [SqAnTestError,SqAnJumpGap,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero]
  norm_num

theorem SqAnTestBudget (hh : 1 ≤ h) :
    4*(1 / ((SqAnTestCount h:ℝ)+1) + SqAnTestError h) +
      (49/50:ℝ)^(500*h) ≤ SqAnHitError h := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have ht : 1 / ((SqAnTestCount h:ℝ)+1) ≤ SqAnTestError h := by
    rw [SqAnTestError,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _)
      ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
  have hk : (49/50:ℝ)^(500*h) ≤ SqAnTestError h := by
    have hc : (49/50:ℝ) ≤ Real.exp (-(1/50)) := by linarith [Real.add_one_le_exp (-(1/50))]
    refine (pow_le_pow_left₀ (by norm_num) hc (500*h)).trans ?_
    rw [← Real.exp_nat_mul,SqAnTestError,Nat.cast_mul,Real.exp_le_exp]
    norm_num
    linarith
  have he : (9:ℝ) ≤ Real.exp (4*h) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (by norm_num; linarith : ((4:ℕ):ℝ) ≤ 4*h))
    exact (by norm_num : (9:ℝ) ≤ 2^4).trans (SqAnExp_pow _)
  have hs : 9*SqAnTestError h ≤ SqAnHitError h := by
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,SqAnHitError,Real.exp_le_exp]; linarith
  linarith

theorem SqAnTest_union (hN : (N:ℝ) ≤ Real.exp h) (hn : 2 ≤ n)
    (hu : 0 ≤ u) (hb : u ≤ Real.exp (n/200)) :
    u^(500*h) * ((N.choose n:ℝ) * (SqAnHitError h)^n) ≤ Real.exp (-(5*h)) := by
  have hc := SqAnChoose (n:=n) hN
  have h₁ := pow_le_pow_left₀ hu hb (500*h)
  have h₂ := mul_le_mul_of_nonneg_right hc (pow_nonneg (Real.exp_pos (-(6*h))).le n)
  refine (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  push_cast
  linarith [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) h)]


end


section
open Finset

open scoped Classical BigOperators



structure SqAnStagger (Q : ℕ → ℕ) (R : ℕ → ℝ) (V : ℕ) (B : ℝ) : Prop where
  start : Q 0 = 1
  step : ∀ j, j < V → Q j ∣ Q (j+1)
  pos : ∀ j, j ≤ V → 0 < Q j
  anti : ∀ j, j < V → R (j+1) ≤ R j
  last : R V = Q V
  budget : 0 ≤ B
  jump : ∀ j, j < V → Q (j+1)*R j ≤ Real.exp B * Q j * R (j+1)

noncomputable def SqAnRadius (Q : ℕ → ℕ) (R : ℕ → ℝ) (j : ℕ) : ℝ := Q j / R j
noncomputable def SqAnPrefixSize (a₀ : ℝ) (j : ℕ) : ℕ := ⌊((j:ℝ)+1)*a₀/2⌋₊
noncomputable def SqAnScalarMesh (R : ℕ → ℝ) (j : ℕ) : ℕ := ⌈3000*R 0/R j⌉₊

variable {Q : ℕ → ℕ} {R : ℕ → ℝ} {V i j : ℕ} {B : ℝ}

theorem SqAnStagger_dvd (hs : SqAnStagger Q R V B) (hi : i ≤ j) (hj : j ≤ V) :
    Q i ∣ Q j := by
  induction j, hi using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j hij ih => exact dvd_trans (ih (by omega)) (hs.step j hj)

theorem SqAnStagger_anti (hs : SqAnStagger Q R V B) (hi : i ≤ j) (hj : j ≤ V) :
    R j ≤ R i := by
  induction j, hi using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (hs.anti j hj).trans (ih (by omega))

theorem SqAnStagger_one (hs : SqAnStagger Q R V B) (hj : j ≤ V) : 1 ≤ R j := by
  refine le_trans ?_ (SqAnStagger_anti hs hj le_rfl)
  rw [hs.last]
  exact_mod_cast hs.pos V le_rfl

theorem SqAnStagger_pos (hs : SqAnStagger Q R V B) (hj : j ≤ V) : 0 < R j :=
  lt_of_lt_of_le zero_lt_one (SqAnStagger_one hs hj)

theorem SqAnStagger_radius (hs : SqAnStagger Q R V B) (hj : j ≤ V) :
    0 < SqAnRadius Q R j := div_pos (by exact_mod_cast hs.pos _ hj) (SqAnStagger_pos hs hj)

theorem SqAnStagger_final (hs : SqAnStagger Q R V B) : SqAnRadius Q R V = 1 := by
  rw [SqAnRadius,← hs.last,div_self (SqAnStagger_pos hs le_rfl).ne']

theorem SqAnStagger_entropy (hs : SqAnStagger Q R V B) (hj : j ≤ V) :
    Q j * R 0 ≤ Real.exp (B*j)*R j := by
  induction j with
  | zero => simp [hs.start]
  | succ j ih =>
    have hp := SqAnStagger_pos hs (show j ≤ V by omega)
    have hq := SqAnStagger_pos hs hj
    have hr := SqAnStagger_pos hs (Nat.zero_le V)
    apply le_of_mul_le_mul_right _ hp
    rw [Nat.cast_succ,mul_add,mul_one,Real.exp_add]
    have h₁ := mul_le_mul_of_nonneg_right (hs.jump j hj) hr.le
    have h₂ := mul_le_mul_of_nonneg_right (ih (by omega)) (mul_pos (Real.exp_pos B) hq).le
    linarith

theorem SqAnStagger_mesh (hs : SqAnStagger Q R V B) (hj : j ≤ V) :
    2*SqAnRadius Q R j < SqAnScalarMesh R j * (Q j * (1/(1000*R 0))) := by
  have hp := SqAnStagger_pos hs hj
  have hr := SqAnStagger_pos hs (Nat.zero_le V)
  have hq : 0 < (Q j:ℝ) := by exact_mod_cast hs.pos _ hj
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
    (Nat.le_ceil (3000*R 0/R j)) (by positivity : 0 ≤ Q j * (1/(1000*R 0))))
  unfold SqAnRadius
  field_simp
  norm_num

theorem SqAnStagger_ratio (hs : SqAnStagger Q R V B) (hj : j ≤ V) :
    1 ≤ R 0 / R j := (one_le_div (SqAnStagger_pos hs hj)).mpr
      (SqAnStagger_anti hs (Nat.zero_le _) hj)

theorem SqAnStagger_mesh_cost (hs : SqAnStagger Q R V B) (hj : j ≤ V) :
    (Q j:ℝ) * SqAnScalarMesh R j * 1000 ≤ Real.exp (40+B*j) := by
  have hp := SqAnStagger_pos hs hj
  have hr := SqAnStagger_pos hs (Nat.zero_le V)
  have hm : 1 ≤ 3000*R 0/R j := by
    rw [mul_div_assoc]
    linarith [SqAnStagger_ratio hs hj]
  have hc : (6000000:ℝ) ≤ Real.exp 40 := by
    have hh := SqAnExp_pow 40
    norm_num at hh
    linarith
  have he := (div_le_iff₀ hp).mpr (SqAnStagger_entropy hs hj)
  rw [Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (SqAnCeil_bound hm) (Nat.cast_nonneg _))
    (by norm_num : (0:ℝ) ≤ 1000)) ?_
  refine le_trans ?_ (mul_le_mul hc he (by positivity) (Real.exp_pos _).le)
  exact le_of_eq (by ring)


end


section
open Finset

open scoped Classical BigOperators

variable {Q : ℕ → ℕ} {R : ℕ → ℝ} {M V h : ℕ} {B a₀ : ℝ}

theorem SqAnPrefixSize_upper (ha : 0 < a₀) (j : ℕ) :
    2*(SqAnPrefixSize a₀ j:ℝ) ≤ ((j:ℝ)+1)*a₀ := by
  have he := Nat.floor_le (show 0 ≤ ((j:ℝ)+1)*a₀/2 by positivity)
  unfold SqAnPrefixSize
  linarith

theorem SqAnPrefixSize_lower (hB : 0 ≤ B)
    (hb : 200*(40+B*M)+2 ≤ a₀/2) (V j : ℕ) :
    2 ≤ SqAnPrefixSize a₀ j ∧
      40+B*SqAnNext V M j ≤ (SqAnPrefixSize a₀ j:ℝ)/200 := by
  have hn : (SqAnNext V M j:ℝ) ≤ ((j:ℝ)+1)*M := by
    exact_mod_cast (show SqAnNext V M j ≤ (j+1)*M from min_le_right _ _)
  have he := Nat.lt_floor_add_one (((j:ℝ)+1)*a₀/2)
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ (j:ℝ)+1 by positivity)
  have hg : 40+B*SqAnNext V M j ≤ (SqAnPrefixSize a₀ j:ℝ)/200 := by
    unfold SqAnPrefixSize
    linarith [mul_le_mul_of_nonneg_left hn hB,Nat.cast_nonneg (α:=ℝ) j]
  refine ⟨?_,hg⟩
  have hh' : 0 ≤ B*SqAnNext V M j := by positivity
  exact_mod_cast (show 2 ≤ (SqAnPrefixSize a₀ j:ℝ) by linarith)

variable {I Ω : Type*} [Fintype Ω] {z : Ω → ℤ} {mask : ℕ → Ω → Prop}

def SqAnChainGood (z : Ω → ℤ) (mask : ℕ → Ω → Prop) (Q : ℕ → ℕ)
    (R : ℕ → ℝ) (V M h : ℕ) (a₀ : ℝ) (x : I → Ω) : Prop :=
  SqAnChainEvent z mask Q (SqAnPrefixSize a₀) (SqAnRadius Q R) V M
    (SqAnTestCount h) (SqAnTestError h) x

theorem SqAnChain_probability [Nonempty Ω] [Fintype I] [DecidableEq I]
    (hs : SqAnStagger Q R V B) (hh : 1 ≤ h)
    (hb : 200*(40+B*M)+2 ≤ a₀/2)
    (hN : (Fintype.card I:ℝ) ≤ Real.exp h) (hv : (V:ℝ) ≤ Real.exp h)
    (hz : ∀ j, j < V → ∀ w, mask j w → ‖z w‖ ≤ 2*R 0) :
    SqAnProb (fun x : I → Ω => ¬ SqAnChainGood z mask Q R V M h a₀ x) ≤
      Real.exp (-(4*h)) := by
  have hr := SqAnStagger_pos hs (Nat.zero_le _)
  have hz' : ∀ j, j < V → ∀ w, mask j w → ‖z w‖*(1/(1000*R 0)) ≤ 1/200 := by
    intro j hj w hw
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith [hz j hj w hw]
  refine (SqAnChainEvent_bound (I:=I) hs.pos (by positivity : 0 < 1/(1000*R 0))
    (fun j hj => SqAnStagger_mesh hs hj) hz'
    (by omega : 0 < 500*h) (by unfold SqAnTestError; positivity)
    (SqAnTestBudget hh) (SqAnPrefixSize a₀) M).trans ?_
  refine le_trans (sum_le_sum (g:=fun _ => Real.exp (-(5*h))) ?_) ?_
  · intro j _
    obtain ⟨hn,hm⟩ := SqAnPrefixSize_lower hs.budget hb V j
    apply SqAnTest_union hN hn (by positivity)
    exact (SqAnStagger_mesh_cost hs (show SqAnNext V M j ≤ V from min_le_left _ _)).trans
      (Real.exp_le_exp.mpr hm)
  rw [sum_const,card_range,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith


end


section
open Finset

open scoped Classical BigOperators

variable {Q : ℕ → ℕ} {R : ℕ → ℝ} {M V h k j : ℕ} {B a₀ u e s : ℝ}

theorem SqAnFinalGrid {Q : ℕ} {R L H : ℝ}
    (hq : 0 < Q) (hr : 0 < R) (hl : R ≤ L) (hu : 0 < u) (hu' : u ≤ 1)
    (hu'' : 1/u ≤ Real.exp e) (hH : Q*L ≤ Real.exp H * R) :
    ∃ K : ℕ, 2*((Q:ℝ)/R) < K*(Q*(u/L)) ∧ (Q:ℝ)*K ≤ Real.exp (3+e+H) := by
  let t := L/R*(1/u)
  have ht : 1 ≤ t := one_le_mul_of_one_le_of_one_le
    ((one_le_div hr).mpr hl) ((one_le_div hu).mpr hu')
  have hL : 0 < L := hr.trans_le hl
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast hq
  refine ⟨⌈3*t⌉₊,?_,?_⟩
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (Nat.le_ceil (3*t)) (by positivity : 0 ≤ Q*(u/L)))
    unfold t
    field_simp
    norm_num
  have hh : (6:ℝ) ≤ Real.exp 3 := by
    have hh := SqAnExp_pow 3
    norm_num at hh
    linarith
  rw [Real.exp_add,Real.exp_add]
  have hH' := (div_le_iff₀ hr).mpr hH
  refine (mul_le_mul_of_nonneg_left (SqAnCeil_bound (by linarith : 1 ≤ 3*t))
    hq'.le).trans ?_
  refine le_trans ?_ (mul_le_mul (mul_le_mul hh hu'' (by positivity) (Real.exp_pos _).le)
    hH' (by positivity) (by positivity))
  unfold t
  exact le_of_eq (by ring)

theorem SqAnJump_price (hh : 1 ≤ h) (k : ℕ) :
    (((SqAnTestCount h * SqAnJumpCost h)^k:ℕ):ℝ) ≤ Real.exp (25*(h:ℝ)*k) := by
  rw [Nat.cast_pow,Nat.cast_mul,mul_comm (25*(h:ℝ)),Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  have h' := mul_le_mul (SqAnTestCount_upper h hh) (SqAnJumpCost_upper h hh)
    (Nat.cast_nonneg _) (Real.exp_pos _).le
  rw [← Real.exp_add] at h'
  exact h'.trans (Real.exp_le_exp.mpr (by linarith))

variable {I Ω : Type*} [Fintype Ω] {z : Ω → ℤ} {mask : ℕ → Ω → Prop}
    {x : I → Ω} {T : Finset I}

def SqAnProgressions (z : Ω → ℤ) (mask : ℕ → Ω → Prop) (Q : ℕ → ℕ)
    (R : ℕ → ℝ) (V h : ℕ) : Prop :=
  ∀ j, j < V → SqAnProgBound z (mask j) (Q j) (SqAnRadius Q R j)
    (SqAnJumpGap h) (SqAnTestError h)



theorem SqAnScalar_price (hs : SqAnStagger Q R V B)
    (hc : SqAnChainGood z mask Q R V M h a₀ x)
    (hp : SqAnProgressions z mask Q R V h)
    (ht : SqAnPrefix T (fun j => mask j ∘ x) V a₀)
    (hh : 1 ≤ h) (hm : 1 ≤ M) (ha : 0 < a₀) (hk : V+1 ≤ M^k)
    (hu : 0 < u) (hu' : u ≤ 1) (hu'' : 1/u ≤ Real.exp e) (s : ℝ) :
    ∃ A : ℕ, SqAnScalarCover (z ∘ x) T s (u/R 0) A ∧
      (A:ℝ) ≤ Real.exp (25*(h:ℝ)*k + 3 + e + B*⌊100*s/a₀⌋₊) := by
  let j := min V ⌊100*s/a₀⌋₊
  have hj : j ≤ V := min_le_left _ _
  have hr := SqAnStagger_pos hs (Nat.zero_le V)
  obtain ⟨K,hK,hprice⟩ := SqAnFinalGrid (hs.pos j hj) (SqAnStagger_pos hs hj)
    (SqAnStagger_anti hs (Nat.zero_le _) hj) hu hu' hu'' (SqAnStagger_entropy hs hj)
  have hV : 1/2 ≤ SqAnRadius Q R V := by rw [SqAnStagger_final hs]; norm_num
  have hp' := SqAnScalarCover_chain hc hp ht (fun j _ => SqAnPrefixSize_upper ha j)
    (fun _ hi => SqAnStagger_radius hs hi) hV (Real.exp_pos _).le (SqAnJumpCost_lower h)
    (SqAnTestCount_pos h) hm ha hk (div_pos hu hr) (hs.pos j hj) hK
  refine ⟨_,hp',?_⟩
  rw [Nat.cast_mul,Nat.cast_mul (Q j)]
  refine (mul_le_mul (SqAnJump_price hh k) hprice (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have hl : (j:ℝ) ≤ ⌊100*s/a₀⌋₊ := by exact_mod_cast (show j ≤ ⌊100*s/a₀⌋₊ from min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_left hl hs.budget]

theorem SqAnScalar_full {L : ℝ} {w : I → ℤ} (hL : 1 ≤ L)
    (hu : 0 < u) (hu' : u ≤ 1) (hu'' : 1/u ≤ Real.exp e) (s : ℝ) (T : Finset I) :
    ∃ A : ℕ, SqAnScalarCover w T s (u/L) A ∧
      (A:ℝ) ≤ Real.exp (3+e+Real.log L) := by
  have hl : 0 < L := by linarith
  obtain ⟨K,hK,hprice⟩ := SqAnFinalGrid (Q:=1) (by decide)
    (by norm_num : (0:ℝ) < 1) hL hu hu' hu'' (H:=Real.log L) (by
      rw [Real.exp_log hl]; norm_num)
  rw [Nat.cast_one,one_mul] at hprice
  rw [Nat.cast_one,one_mul,div_one,mul_one] at hK
  exact ⟨K,SqAnScalarCover_trivial (div_pos hu hl) (by linarith),hprice⟩


end


section
open Finset

open scoped Classical BigOperators

theorem SqAnGrid_real {X : ℝ} (h : 1 ≤ X) :
    ∃ (L : ℕ) (u : ℝ), 0 < u ∧ 1 < L*u ∧ X*u ≤ 1/300 ∧
      (L:ℝ) ≤ Real.exp (11 + Real.log X) := by
  have hp : 0 < X := by linarith
  refine ⟨⌈600*X⌉₊,1/(300*X),by positivity,?_,?_,?_⟩
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (Nat.le_ceil (600*X)) (by positivity : 0 ≤ 1/(300*X)))
    field_simp
    norm_num
  · field_simp
    norm_num
  · rw [Real.exp_add,Real.exp_log hp]
    have he := SqAnExp_pow 11
    norm_num at he
    exact (SqAnCeil_bound (by linarith : 1 ≤ 600*X)).trans (by
      linarith [mul_le_mul_of_nonneg_right he hp.le])

theorem SqAnGrid_price {q B L N d n : ℕ} {R : ℝ}
    (hl : (L:ℝ) ≤ Real.exp (11 + Real.log (q*(B:ℝ))))
    (hn : (N:ℝ) ≤ Real.exp (11 + Real.log (2*R)))
    (hbound : d*(11+Real.log (q*(B:ℝ))) + 21 + Real.log (2*R) ≤ (n:ℝ)/200) :
    (L:ℝ)^d * N * 1000 ≤ Real.exp (n/200) := by
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) hl d
  rw [← Real.exp_nat_mul] at h₁
  have h₂ : (1000:ℝ) ≤ Real.exp 10 := by
    have hu := SqAnExp_pow 10
    norm_num at hu
    linarith
  refine (mul_le_mul (mul_le_mul h₁ hn (Nat.cast_nonneg _) (Real.exp_pos _).le)
    h₂ (by norm_num) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith

noncomputable def SqAnCoarseH (d q h : ℕ) : ℝ := 4 * (40*h*d/(q:ℝ))

theorem SqAnCoarse_ρ {q d : ℕ} (h : ℕ) (hq : 0 < q) (hd : 0 < d) :
    Real.exp (-(q * ((40*h*d/(q:ℝ))/d/4))) ≤ SqAnTestError h := by
  rw [SqAnTestError,Real.exp_le_exp]
  field_simp
  norm_num
  linarith

variable {ι I D J : Type*} [Fintype ι] [Fintype D]
    {B h n : ℕ} {R : ℝ}

def SqAnCoarseAll (z : J → ℤ) (n h : ℕ) (x : I → SqAnPop ι D J B) : Prop :=
  ∀ T : Finset I, 2*n ≤ T.card → ∀ E : ℝ, 50000*E ≤ T.card →
    SqAnCoarse (fun i => SqAnWord (x i).1) (fun i => z (x i).2) T B
      (SqAnCoarseH (Fintype.card ι) (Fintype.card D) h) E (SqAnTestCount h)

theorem SqAnCoarse_probability [Nonempty ι] [Nonempty D]
    [Fintype J] [Nonempty J] [Fintype I] [DecidableEq I]
    (hB : 2 ≤ B) (hh : 1 ≤ h) (hn : 2 ≤ n) (hN : (Fintype.card I:ℝ) ≤ Real.exp h)
    (z : J → ℤ) (hr : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ 2*R)
    (hbound : Fintype.card ι*(11+Real.log (Fintype.card D*(B:ℝ))) + 21 +
      Real.log (2*R) ≤ (n:ℝ)/200) :
    SqAnProb (fun x : I → SqAnPop ι D J B => ¬ SqAnCoarseAll z n h x) ≤
      Real.exp (-(5*h)) := by
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  have hq : 1 ≤ (Fintype.card D:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=D))
  obtain ⟨L,u,hu,hL,hw,hl⟩ := SqAnGrid_real (one_le_mul_of_one_le_of_one_le hq hb)
  obtain ⟨N,v,hv,hv',hz',hc⟩ := SqAnGrid_real (by linarith : 1 ≤ 2*R)
  have hz'' (i : J) : ‖z i‖*v ≤ 1/300 :=
    (mul_le_mul_of_nonneg_right (hz i) hv.le).trans hz'
  have he := SqAnCoarse_ρ h (Fintype.card_pos (α:=D)) (Fintype.card_pos (α:=ι))
  refine (SqAnCoarse_smoothed (I:=I) (D:=D) (ι:=ι) hB z hu hv hL hv' hw hz''
    (by omega : 0 < 500*h) he (by positivity) (SqAnTestBudget hh) n).trans ?_
  exact SqAnTest_union hN hn (by positivity) (SqAnGrid_price hl hc hbound)


end


section
open Finset

open scoped Classical BigOperators

variable {ι W D : Type*} [Fintype D]

noncomputable def SqAnLoad (i : W → D → ι) (S : Finset W) (a : ι) : ℕ :=
  ∑ w ∈ S, SqPrHits (i w) {a}

noncomputable def SqAnSigned (i : W → D → ι) (c : W → D → ℝ)
    (S : Finset W) (a : ι) : ℝ :=
  ∑ w ∈ S, ∑ j, if i w j = a then c w j else 0

theorem SqAnLoad_eq (i : W → D → ι) (S : Finset W) (a : ι) :
    (SqAnLoad i S a:ℝ) = ∑ w ∈ S, ∑ j, if i w j = a then (1:ℝ) else 0 := by
  simp [SqAnLoad,SqPrHits]

theorem SqAnSigned_load (i : W → D → ι) {c : W → D → ℝ}
    (hc : ∀ w j, |c w j| ≤ 1) (S : Finset W) (a : ι) :
    |SqAnSigned i c S a| ≤ SqAnLoad i S a := by
  rw [SqAnLoad_eq]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun w _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ => ?_))))
  by_cases h : i w j = a
  · simpa only [ite_eq_left h] using hc w j
  simp [h]

theorem SqAnLoad_sum (i : W → D → ι) (S : Finset W) (I : Finset ι) :
    ∑ a ∈ I, (SqAnLoad i S a:ℝ) = SqPrHitSum i I S := by
  simp_rw [SqAnLoad_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  simp [SqPrHits]

variable [Fintype ι]

theorem SqAnLoad_total (i : W → D → ι) (S : Finset W) :
    ∑ a, (SqAnLoad i S a:ℝ) = Fintype.card D * (S.card:ℝ) := by
  rw [SqAnLoad_sum]
  simp [SqPrHitSum,SqPrHits,mul_comm]

theorem SqAnSigned_eval (i : W → D → ι) (c : W → D → ℝ) (S : Finset W) (x : ι → ℝ) :
    SqPrDot (SqAnSigned i c S) x = ∑ w ∈ S, SqPrEval (i w) (c w) x := by
  simp only [SqPrDot,SqAnSigned,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  simp [SqPrEval]

theorem SqAnLoad_weight (i : W → D → ι) (S : Finset W) (x : ι → ℝ) :
    ∑ w ∈ S, ∑ j, x (i w j) = ∑ a, (SqAnLoad i S a:ℝ) * x a := by
  simpa only [SqAnSigned,SqAnLoad_eq,SqPrEval,one_mul,SqPrDot] using
    (SqAnSigned_eval i (fun _ _ => 1) S x).symm

noncomputable def SqAnLowLoad (i : W → D → ι) (S : Finset W) : Finset ι :=
  univ.filter (fun a => (SqAnLoad i S a:ℝ) * Fintype.card ι ≤
    Real.exp 16 * Fintype.card D * S.card)

noncomputable def SqAnCut (I : Finset ι) (x : ι → ℝ) (a : ι) : ℝ :=
  if a ∈ I then x a else 0

theorem SqAnCut_sq (I : Finset ι) (x : ι → ℝ) :
    SqPrSq (SqAnCut I x) = ∑ a ∈ I, (x a)^2 := by
  simp [SqAnCut,SqPrSq,ite_pow]

theorem SqAnCut_dot (I : Finset ι) (x y : ι → ℝ) :
    SqPrDot (SqAnCut I x) y = SqPrDot x (SqAnCut I y) := by
  simp [SqAnCut,SqPrDot,ite_mul,mul_ite]


end


section
open Finset

open scoped Classical BigOperators

variable {ι W D : Type*} [Fintype W] [Fintype ι] [Fintype D]

def SqAnMedium (h : ℝ) (y : ℕ) (I : Finset ι) (S : Finset W) (i : W → D → ι) : Prop :=
  2 ≤ y ∧
  Real.exp 16 * Fintype.card D * S.card ≤ (Fintype.card ι:ℝ)*y ∧
  Fintype.card D * (S.card:ℝ) ≤ I.card * (2:ℝ)^y ∧
  h*S.card ≤ I.card ∧ (y:ℝ)*I.card ≤ SqPrHitSum i I S

def SqAnOccupancy (h : ℕ) (i : W → D → ι) : Prop :=
  ∀ (I : Finset ι) (S : Finset W), 1 ≤ I.card → 1 ≤ S.card →
    ¬ SqAnCrowded h I S i ∧ ∀ y ≤ h, ¬ SqAnMedium h y I S i

variable [DecidableEq W] [DecidableEq D] [Nonempty ι] [Nonempty D]

theorem SqAnMedium_bound {h : ℝ} (hh : 0 ≤ h)
    (hN : (Fintype.card W:ℝ) ≤ Real.exp h) (y : ℕ)
    {z n : ℕ} (hn : 1 ≤ n) :
    SqPrProb (fun i : W → D → ι => ∃ I S, I.card = z ∧ S.card = n ∧
      SqAnMedium h y I S i) ≤ Real.exp (-(5*h)) := by
  by_cases hp : ∃ i : W → D → ι, ∃ I S, I.card = z ∧ S.card = n ∧ SqAnMedium h y I S i
  · obtain ⟨i,I,S,rfl,rfl,hy,hd,hz,hs,_⟩ := hp
    have hy' : 2 ≤ (y:ℝ) := by exact_mod_cast hy
    have hn' : 1 ≤ (S.card:ℝ) := by exact_mod_cast hn
    have hz' : Fintype.card D * (S.card:ℝ) ≤ I.card * Real.exp y := by
      refine hz.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [← mul_one (y:ℝ),Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    obtain ⟨r,hr,he,hc⟩ := SqAnMedium_tilt (by linarith : 0 < (S.card:ℝ))
      (by positivity) hy' hd hz'
    apply SqAnRectangle_union (r := (1+r+y+6)*I.card)
    · intro I' S' hi hs'
      apply SqPrProb_exp _ (SqPrHit_mgf I' S' r)
      intro i' hb
      have hm := mul_le_mul_of_nonneg_left hb.2.2.2.2 (by linarith : 0 ≤ r)
      have hd' : Real.exp r * Fintype.card D * I'.card * S'.card / Fintype.card ι =
          (y:ℝ)*I'.card := by
        rw [hs',show Real.exp r * Fintype.card D * I'.card * S.card =
          Real.exp r * Fintype.card D * S.card * I'.card by ring, he]
        field_simp
      rw [hd',← hi]
      linarith [mul_le_mul_of_nonneg_right (SqAnMedium_rate hr hy') (Nat.cast_nonneg (α:=ℝ) I'.card)]
    refine (mul_le_mul (SqPr_choose_exp hc) (SqAnChoose hN)
      (Nat.cast_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hn' hh]
  · rw [SqPrProb_empty (fun i hi => hp ⟨i,hi⟩)]
    exact (Real.exp_pos _).le

theorem SqAnOccupancy_bound {h : ℕ} (hd : (Fintype.card ι:ℝ) ≤ Real.exp h)
    (hN : (Fintype.card W:ℝ) ≤ Real.exp h) :
    SqPrProb (fun i : W → D → ι => ¬ SqAnOccupancy h i) ≤
      (Fintype.card ι:ℝ) * Fintype.card W * ((h:ℝ)+2) * Real.exp (-(5*h)) := by
  let s := Icc 1 (Fintype.card ι) ×ˢ Icc 1 (Fintype.card W)
  let P (p : ℕ × ℕ) (i : W → D → ι) := ∃ I S, I.card = p.1 ∧ S.card = p.2 ∧
    SqAnCrowded h I S i
  let Q (p : ℕ × ℕ) (y : ℕ) (i : W → D → ι) := ∃ I S, I.card = p.1 ∧ S.card = p.2 ∧
    SqAnMedium h y I S i
  let U (p : ℕ × ℕ) (i : W → D → ι) := P p i ∨ ∃ y ∈ range (h+1), Q p y i
  refine (SqPrProb_union_le s U (r := ((h:ℝ)+2)*Real.exp (-(5*h))) ?_ ?_).trans ?_
  · intro i hi
    unfold SqAnOccupancy at hi
    push Not at hi
    obtain ⟨I,S,hi,hs,hb⟩ := hi
    refine ⟨(I.card,S.card),mem_product.mpr ⟨mem_Icc.mpr ⟨hi,card_le_univ I⟩,
      mem_Icc.mpr ⟨hs,card_le_univ S⟩⟩,?_⟩
    by_cases hI : SqAnCrowded h I S i
    · exact Or.inl ⟨I,S,rfl,rfl,hI⟩
    obtain ⟨y,hy,hy'⟩ := hb hI
    exact Or.inr ⟨y,mem_range.mpr (by omega),I,S,rfl,rfl,hy'⟩
  · intro p hp
    have hn := (mem_Icc.mp (mem_product.mp hp).2).1
    refine (SqPrProb_or (P p) (fun i => ∃ y ∈ range (h+1), Q p y i)).trans ?_
    refine (add_le_add (SqAnCrowded_bound (D:=D) (z:=p.1) (Nat.cast_nonneg _) hd hN hn)
      (SqPrProb_union_le (range (h+1)) (Q p) (fun _ => id)
        (fun y _ => SqAnMedium_bound (Nat.cast_nonneg _) hN y hn))).trans ?_
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (by ring)
  · simp only [s,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul]
    exact le_of_eq (by ring)


end


section
open Finset

open scoped Classical BigOperators

theorem SqAnGeometric_sq (m : ℕ) :
    ∑ y ∈ range m, (y:ℝ)^2 / (2:ℝ)^y ≤ 6 := by
  let f (y : ℕ) := (2*(y:ℝ)^2 + 4*y + 6) / 2^y
  have he (y : ℕ) : (y:ℝ)^2 / 2^y = f y - f (y+1) := by
    unfold f
    rw [pow_succ,Nat.cast_succ]
    field_simp
    ring
  simp_rw [he]
  rw [sum_range_sub']
  have hp : 0 ≤ f m := by unfold f; positivity
  simpa [f] using sub_le_self (f 0) hp

theorem SqAnMedium_series {h : ℕ} (hh : 1 ≤ h) {q n : ℝ} (hn : 0 ≤ n)
    (hq : 2*(h:ℝ)^4 ≤ q) :
    ∑ y ∈ range (h+1), (2*(q*n)*((y:ℝ)^2 / 2^y) + h*n*h^2) ≤ 13 * (q*n) := by
  have h1 : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have h2 : (h:ℝ)^3 ≤ (h:ℝ)^4 := pow_le_pow_right₀ h1 (by decide)
  have hq' : 0 ≤ q := le_trans (by positivity) hq
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  apply le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (SqAnGeometric_sq (h+1)) (by positivity : 0 ≤ 2*(q*n))) _)
  linarith [mul_le_mul_of_nonneg_right hq hn, mul_le_mul_of_nonneg_right h2 hn]

variable {ι W D : Type*} [Fintype ι] [Fintype D]
    {h y : ℕ} {S : Finset W} {I : Finset ι} {i : W → D → ι}


theorem SqAnOccupancy_high (ho : SqAnOccupancy h i) (hs : 1 ≤ S.card)
    (hi : ∀ a ∈ I, a ∉ SqAnLowLoad i S)
    (hy : ∀ a ∈ I, h ≤ SqAnLoad i S a) :
    ∑ a ∈ I, (SqAnLoad i S a:ℝ) ≤ h*(S.card:ℝ) := by
  by_cases he : I = ∅
  · rw [he,sum_empty]; positivity
  have hz : 1 ≤ I.card := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  rw [SqAnLoad_sum]
  by_contra! hbad
  apply (ho I S hz hs).1
  refine ⟨?_,hbad.le,?_⟩
  · rw [← SqAnLoad_sum]
    simpa [mul_comm] using sum_le_sum (s:=I)
      (fun a ha => (Nat.cast_le (α:=ℝ)).mpr (hy a ha))
  · rw [← SqAnLoad_sum,sum_mul]
    have hu (a : ι) (ha : a ∈ I) :
        Real.exp 16 * Fintype.card D * S.card ≤
          (SqAnLoad i S a:ℝ) * Fintype.card ι :=
      le_of_not_ge (fun h => hi a ha (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact le_trans (le_of_eq (by rw [sum_const,nsmul_eq_mul]; ring)) (sum_le_sum hu)

theorem SqAnOccupancy_level (ho : SqAnOccupancy h i) (hs : 1 ≤ S.card)
    (hi : ∀ a ∈ I, a ∉ SqAnLowLoad i S) (hy : y ≤ h)
    (hy' : ∀ a ∈ I, SqAnLoad i S a = y) :
    ∑ a ∈ I, (SqAnLoad i S a:ℝ)^2 ≤
      2*(Fintype.card D*(S.card:ℝ))*((y:ℝ)^2 / 2^y) + h*(S.card:ℝ)*h^2 := by
  have hsum : ∑ a ∈ I, (SqAnLoad i S a:ℝ)^2 = I.card * (y:ℝ)^2 := by
    rw [sum_congr rfl (g:=fun _ => (y:ℝ)^2) (fun a ha => by rw [hy' a ha]),
      sum_const,nsmul_eq_mul]
  have hsum' : (y:ℝ)*I.card = SqPrHitSum i I S := by
    rw [← SqAnLoad_sum,sum_congr rfl (g:=fun _ => (y:ℝ)) (fun a ha => by rw [hy' a ha]),
      sum_const,nsmul_eq_mul,mul_comm]
  rw [hsum]
  by_cases he : I = ∅
  · rw [he,card_empty,Nat.cast_zero,zero_mul]; positivity
  by_cases h0 : y = 0
  · rw [h0,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]; positivity
  by_cases h1 : y = 1
  · have hl := sum_le_sum_of_subset_of_nonneg (f := fun a => (SqAnLoad i S a:ℝ))
      (subset_univ I) (fun _ _ _ => Nat.cast_nonneg _)
    rw [SqAnLoad_total,SqAnLoad_sum,← hsum',h1,Nat.cast_one,one_mul] at hl
    rw [h1,Nat.cast_one]
    linarith [show 0 ≤ (h:ℝ)*S.card*h^2 by positivity]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr he
  have hdy : Real.exp 16 * Fintype.card D * S.card ≤ (Fintype.card ι:ℝ)*y := by
    rw [← hy' a ha,mul_comm (Fintype.card ι:ℝ)]
    exact le_of_not_ge (fun h => hi a ha (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hz : (I.card:ℝ) ≤ Fintype.card D * (S.card:ℝ) / 2^y + h*S.card := by
    by_contra! hz
    have hl := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hz
    have hr := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hz
    exact (ho I S (card_pos.mpr ⟨a,ha⟩) hs).2 y hy
      ⟨by omega,hdy,(div_lt_iff₀ (by positivity)).mp hl |>.le,hr.le,hsum'.le⟩
  have hy'' : (y:ℝ)^2 ≤ (h:ℝ)^2 := by gcongr
  refine (mul_le_mul_of_nonneg_right hz (sq_nonneg _)).trans ?_
  rw [add_mul]
  apply add_le_add
  · have hp : 0 ≤ Fintype.card D * (S.card:ℝ) / 2^y * (y:ℝ)^2 := by positivity
    refine (le_add_of_nonneg_right hp).trans (le_of_eq ?_)
    ring
  exact mul_le_mul_of_nonneg_left hy'' (by positivity)



theorem SqAnOccupancy_medium (ho : SqAnOccupancy h i) (hs : 1 ≤ S.card)
    (hh : 1 ≤ h) (hq : 2*(h:ℝ)^4 ≤ Fintype.card D)
    (hi : ∀ a ∈ I, a ∉ SqAnLowLoad i S)
    (hy : ∀ a ∈ I, SqAnLoad i S a ≤ h) :
    ∑ a ∈ I, (SqAnLoad i S a:ℝ)^2 ≤ 13 * (Fintype.card D*(S.card:ℝ)) := by
  have hm : ∀ a ∈ I, SqAnLoad i S a ∈ range (h+1) :=
    fun a ha => mem_range.mpr (Nat.lt_succ_of_le (hy a ha))
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (sum_le_sum ?_) (SqAnMedium_series hh (Nat.cast_nonneg _) hq)
  intro y hy'
  exact SqAnOccupancy_level ho hs (fun a ha => hi a (mem_filter.mp ha).1)
    (Nat.le_of_lt_succ (mem_range.mp hy')) (fun _ ha => (mem_filter.mp ha).2)

end





section
open Finset
open scoped Classical BigOperators ComplexConjugate

section

noncomputable def SqPrPhase (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)

lemma SqPrPhase_add (x y : ℝ) : SqPrPhase (x+y) = SqPrPhase x * SqPrPhase y := by
  simp only [SqPrPhase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma SqPrPhase_neg (x : ℝ) : SqPrPhase (-x) = conj (SqPrPhase x) := by
  simp only [SqPrPhase,Complex.ofReal_neg,← Complex.exp_conj,map_mul,
    Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

lemma SqPrPhase_sub (x y : ℝ) : SqPrPhase (x-y) = SqPrPhase x * conj (SqPrPhase y) := by
  rw [sub_eq_add_neg, SqPrPhase_add, SqPrPhase_neg]

lemma SqPrPhase_norm (x : ℝ) : ‖SqPrPhase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma SqPrPhase_re (x : ℝ) : (SqPrPhase x).re = Real.cos x := Complex.exp_ofReal_mul_I_re _

lemma SqPrPhase_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    SqPrPhase (∑ i ∈ s, f i) = ∏ i ∈ s, SqPrPhase (f i) := by
  simp only [SqPrPhase,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

lemma SqPrPhase_difference {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    (𝔼 p : Ω × Ω, SqPrPhase (f p.1 - f p.2)) = (‖𝔼 x, SqPrPhase (f x)‖^2 : ℝ) := by
  have hc : conj (𝔼 x, SqPrPhase (f x)) = 𝔼 x, conj (SqPrPhase (f x)) := by
    simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', hc, Fintype.expect_mul_expect,
    SqPrExpect_pair]
  simp only [SqPrPhase_sub]

lemma SqPr_cos_gap {t : ℝ} (ht : |t| ≤ 1) : Real.cos t ≤ 1 - t^2/8 := by
  have hp : |t| ≤ Real.pi := ht.trans (by linarith [Real.two_le_pi])
  have hl : (1:ℝ)/8 ≤ 2/Real.pi^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_lt_four,Real.pi_pos]
  exact (Real.cos_le_one_sub_mul_cos_sq hp).trans
    (by linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg t)])

def SqPrLaw {Ω : Type*} [Fintype Ω] (c : Ω → ℝ) : Prop :=
  (∀ a, |c a| ≤ 1) ∧ ∀ t : ℝ, |t| ≤ 1 →
    ‖𝔼 a, SqPrPhase (c a * t)‖ ≤ 1 - t^2 / 64

lemma SqPrLaw_of_variance {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (hb : ∀ p : Ω × Ω, |f p.1 - f p.2| ≤ 1)
    (hv : (1:ℝ)/8 ≤ 𝔼 p : Ω × Ω, (f p.1 - f p.2)^2) :
    SqPrLaw (fun p : Ω × Ω => f p.1 - f p.2) := by
  refine ⟨hb,?_⟩
  intro t ht
  have he := SqPrPhase_difference (fun a => f a * t)
  simp only [← sub_mul] at he
  have hr : ‖𝔼 p : Ω × Ω, SqPrPhase ((f p.1-f p.2)*t)‖ =
      𝔼 p : Ω × Ω, Real.cos ((f p.1-f p.2)*t) := by
    simp_rw [← SqPrPhase_re]
    rw [← Complex.re_expect, he, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (sq_nonneg _),Complex.ofReal_re]
  rw [hr]
  calc
    _ ≤ 𝔼 p : Ω × Ω, (1 - (f p.1 - f p.2)^2 * (t^2/8)) := by
      refine expect_le_expect fun p _ => ?_
      rw [← mul_div_assoc, ← mul_pow]
      exact SqPr_cos_gap (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans ht)
    _ ≤ _ := by
      rw [expect_sub_distrib,Fintype.expect_const,← expect_mul]
      linarith [mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

lemma SqPr_fin_sum (b : ℕ) :
    (∑ i : Fin b, (i.val:ℝ)) = b * ((b:ℝ)-1)/2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

lemma SqPr_fin_sum_sq (b : ℕ) :
    (∑ i : Fin b, (i.val:ℝ)^2) = b * ((b:ℝ)-1) * (2*b-1)/6 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih,Nat.cast_succ]
    ring

noncomputable def SqPrUniform {b : ℕ} (a : Fin b) : ℝ := a.val / (b:ℝ)

noncomputable def SqPrDifference {b : ℕ} (p : Fin b × Fin b) : ℝ :=
  SqPrUniform p.1 - SqPrUniform p.2

lemma SqPrUniform_range {b : ℕ} (a : Fin b) : 0 ≤ SqPrUniform a ∧ SqPrUniform a ≤ 1 := by
  have hb : (0:ℝ) < b := by exact_mod_cast (Nat.zero_le _).trans_lt a.isLt
  unfold SqPrUniform
  exact ⟨by positivity, (div_le_one hb).mpr (by exact_mod_cast a.isLt.le)⟩

lemma SqPrDifference_bound {b : ℕ} (p : Fin b × Fin b) : |SqPrDifference p| ≤ 1 := by
  obtain ⟨h1,h2⟩ := SqPrUniform_range p.1
  obtain ⟨h3,h4⟩ := SqPrUniform_range p.2
  rw [SqPrDifference,abs_le]
  constructor <;> linarith

lemma SqPrDifference_var {b : ℕ} (hb : 0 < b) :
    (𝔼 p : Fin b × Fin b, (SqPrDifference p)^2) =
      ((b:ℝ)^2-1)/(6*b^2) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have : NeZero b := ⟨hb.ne'⟩
  have he : (𝔼 i : Fin b, SqPrUniform i) = ((b:ℝ)-1)/(2*b) := by
    simp only [SqPrUniform,Fintype.expect_eq_sum_div_card,← sum_div,SqPr_fin_sum,Fintype.card_fin]
    field_simp
  have he2 : (𝔼 i : Fin b, (SqPrUniform i)^2) =
      ((b:ℝ)-1)*(2*b-1)/(6*b^2) := by
    simp only [SqPrUniform,Fintype.expect_eq_sum_div_card,div_pow,← sum_div,SqPr_fin_sum_sq,
      Fintype.card_fin]
    field_simp
  rw [SqPrExpect_pair]
  simp only [SqPrDifference,sub_sq,expect_add_distrib,expect_sub_distrib,
    Fintype.expect_const,← mul_expect,← expect_mul,he2,he]
  field_simp
  ring

theorem SqPr_smooth_law {b : ℕ} (hb : 2 ≤ b) : SqPrLaw (SqPrDifference (b := b)) := by
  have : NeZero b := ⟨by omega⟩
  apply SqPrLaw_of_variance SqPrUniform SqPrDifference_bound
  change (1:ℝ)/8 ≤ 𝔼 p : Fin b × Fin b, (SqPrDifference p)^2
  rw [SqPrDifference_var (by omega)]
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith

end
end
