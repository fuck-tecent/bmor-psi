import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part027

section
open Matrix

structure SqTwLayer (b k : ℕ) where
  T : Matrix (Fin b) (Fin b) ℤ
  v : Fin b → ℤ
  R : SqTwHalf b
  C : SqTwGraph b k
  S : SqTwHalf k
  w : Fin b → ℤ
  z : Fin k → ℤ

section
variable {b k d r L l : ℕ} {Z U H F : ℝ}

def SqTwLayer.mat (X : SqTwLayer b k) := SqTwMatrix X.T X.R X.C X.S

def SqTwLayer.val (X : SqTwLayer b k) := SqMdTowerEval X.v X.w X.C X.z

def SqTwIn (b k : ℕ) : Fin b ↪ SqTwAlphabet b k :=
  ((SqTwLeft (Fin b)).trans (SqTwLeft (Fin k))).trans (SqTwLeft (Fin k))

theorem SqTwIn_apply (i : Fin b) : SqTwIn b k i = SqTwB (Sum.inl i) := rfl

theorem SqTwLayer_det (X : SqTwLayer b k) :
    X.mat.det = X.T.det * (SqMdRight X.R).det * (SqMdRight X.S).det :=
  SqTwMixed_det _ _ _ _ _

theorem SqTwLayer_extension {X : SqTwLayer b k} (h : SqTwPair L H F X.R X.C X.S) :
    SqTwExtension 1 X.T X.v X.mat X.val (SqTwIn b k) := by
  let y := Sum.elim X.v X.w
  let u := Sum.elim y (X.C *ᵥ y)
  have h₀ := SqTwExtension_adjoin (A := X.T) (u := X.v) (c := 1)
    (SqMdLeft X.R) h.base.det y (fun i => by simp [y])
  have h₁ := SqTwExtension_adjoin (A := SqTwAdjoin X.T (SqMdLeft X.R) (SqMdRight X.R))
    (u := y) (c := 1) (-X.C) (D := 1) (by simp) u (fun i => by simp [u])
  have h₂ := SqTwExtension_adjoin (A :=
    SqTwAdjoin (SqTwAdjoin X.T (SqMdLeft X.R) (SqMdRight X.R)) (-X.C) 1)
    (u := u) (c := 1) (Matrix.of fun i => Sum.elim (fun _ => 0) (SqMdLeft X.S i))
    h.mix.det X.val (fun i => by simp [SqTwLayer.val, SqMdTowerEval, u, y])
  exact SqTwExtension_mul (SqTwExtension_mul h₀ h₁) h₂


def SqTwLink (c : ℕ) (X : SqTwLayer d r) (Y : SqTwLayer b k) : Prop :=
  ∃ e : SqTwAlphabet d r ↪ Fin b, SqTwExtension c X.mat X.val Y.T Y.v e

theorem SqTwLink_full {c : ℕ} {X : SqTwLayer d r} {Y : SqTwLayer b k}
    (h : SqTwLink c X Y) (hy : SqTwPair L H F Y.R Y.C Y.S) :
    ∃ e : SqTwAlphabet d r ↪ Fin b,
      SqTwExtension c X.mat X.val Y.mat Y.val (e.trans (SqTwIn b k)) := by
  obtain ⟨e,he⟩ := h
  exact ⟨e, by simpa only [one_mul] using SqTwExtension_mul he (SqTwLayer_extension hy)⟩

theorem SqTwLink_mul {c a b' k' : ℕ} {X : SqTwLayer d r} {Y : SqTwLayer b k}
    {W : SqTwLayer b' k'} (h : SqTwLink c X Y) (hy : SqTwPair L H F Y.R Y.C Y.S)
    (g : SqTwLink a Y W) : SqTwLink (a*c) X W := by
  obtain ⟨e,he⟩ := SqTwLink_full h hy
  obtain ⟨f,hf⟩ := g
  exact ⟨_,SqTwExtension_mul he hf⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {p : I → ℕ} {P : SqTwProperty b k}


structure SqTwGood (p : I → ℕ) (l L : ℕ) (Z H F U : ℝ) (P : SqTwProperty b k)
    (X : SqTwLayer b k) : Prop where
  base : SqTwLocal X.T (SqTwProduct p ^ l) L X.v
  small : SqTwBound X.T Z Z
  pair : SqTwPair L H F X.R X.C X.S
  extra : P X.T X.v X.R X.C X.S
  full : SqTwLocal X.mat (SqTwProduct p ^ l) L X.val
  bound : SqTwBound X.mat U U
  minor : Nat.Coprime (SqTwProduct p ^ l) ((SqTwR X.mat).submatrix id SqTwE).det.natAbs
  first : ∃ f : I ↪ Fin b, ∀ i, X.v (f i) = ((SqTwOther p i ^ l : ℕ) : ℤ)

theorem SqTwGood_first {X : SqTwLayer b k} (h : SqTwGood p l L Z H F U P X) :
    ∃ f : I ↪ SqTwAlphabet b k, ∀ i, X.val (f i) = ((SqTwOther p i ^ l : ℕ) : ℤ) := by
  obtain ⟨f,hf⟩ := h.first
  exact ⟨f.trans (SqTwIn b k),hf⟩



theorem SqTwInstall (hp : ∀ i, (p i).Prime) (hl : ∀ i, p i ≤ L)
    {T : Matrix (Fin b) (Fin b) ℤ} {v : Fin b → ℤ}
    (ha : SqTwLocal T (SqTwProduct p ^ l) L v) (ht : SqTwBound T Z Z)
    (hs : ∃ f : I ↪ Fin b, ∀ i, v (f i) = ((SqTwOther p i ^ l : ℕ) : ℤ))
    (hf : 0 ≤ F) (hu : Z + H + 2*(F+1) + H ≤ U) (hv : 4*Z*(1+2*(1+F)) ≤ U)
    (h : SqTwSupply b k (SqTwProduct p ^ l) L Z H F P) :
    ∃ X : SqTwLayer b k, SqTwGood p l L Z H F U P X ∧ X.T = T ∧ X.v = v := by
  obtain ⟨R,C,S,hr,hx⟩ := h T v ha ht.upper
  obtain ⟨w,z,hw⟩ := SqTwMixed_exists T R C (SqMdLeft S) (SqMdRight S) hp hl ha
    hr.base.det hr.base.rough hr.mix.det hr.mix.rough
  refine ⟨⟨T,v,R,C,S,w,z⟩, ⟨ha,ht,hr,hx,hw,
    SqTwBound_mono (SqTwPair_bound ht hr hf) hu hv, ?_,hs⟩,rfl,rfl⟩
  exact SqTwMixed_coprime T R C (SqMdLeft S) (SqMdRight S)
    (SqTwProduct_coprime hp hl hr.base.rough l) (SqTwProduct_coprime hp hl hr.mix.rough l)

end
end




section
open Matrix
section
variable {I : Type*}

structure SqTwRadices (p y : I → ℕ) (n : ℕ) (Y : ℝ) (L : ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  cut : ∀ i, p i ≤ L
  one : 1 ≤ Y
  pos : ∀ i, 0 < y i
  low : ∀ i, p i < y i ^ (n+1)
  high : ∀ i, y i ^ (n+1) ≤ 2 ^ (n+1) * p i
  size : ∀ i, (y i:ℝ) ≤ Y

structure SqTwFits (Z H F U : ℝ) : Prop where
  nonneg : 0 ≤ F
  upper : Z + H + 2*(F+1) + H ≤ U
  lower : 4*Z*(1+2*(1+F)) ≤ U

def SqTwDigitHead (I : Type*) (n : ℕ) : I ↪ Fin (n+1) × I :=
  ⟨fun i => (0,i), fun _ _ h => congrArg Prod.snd h⟩

theorem SqTwAlphabet_card (b k : ℕ) :
    Fintype.card (SqTwAlphabet b k) = 2*b + 2*k := by
  simp only [SqTwAlphabet, SqTwSlots, Fintype.card_sum, Fintype.card_fin]
  omega

variable [Fintype I] [DecidableEq I] {p y : I → ℕ} {n L b k d r l : ℕ}
    {Y Z H F U W : ℝ} {P : SqTwProperty b k}


theorem SqTwStart (a : SqTwRadices p y n Y L)
    (hb : (n+1) * Fintype.card I ≤ b) (hz : (((n:ℝ)+1)*Y)^2 ≤ Z)
    (he : (SqTwDigitConst n:ℝ)^2 ≤ Z) (hf : SqTwFits Z H F U)
    (hs : SqTwSupply b k (SqTwProduct p ^ 1) L Z H F P) :
    ∃ X : SqTwLayer b k, SqTwGood p 1 L Z H F U P X ∧ X.T.det = (SqTwProduct p:ℤ) := by
  have ha := SqTwBottom L a.prime a.inj a.pos a.low
  have ht := SqTwBound_mono (SqTwChains_bound a.one a.pos (fun i => (a.prime i).pos)
    a.low a.high a.size) hz he
  obtain ⟨T,v,e,hv,hT,hd,hx⟩ := SqTwRepack ha ht (b := b) (by
    rwa [Fintype.card_prod, Fintype.card_fin])
  have hh (i : I) : v ((SqTwDigitHead I n).trans e i) = ((SqTwOther p i ^ 1 : ℕ) : ℤ) := by
    change v (e (0,i)) = _
    rw [hx.code, Nat.cast_one, one_mul, SqTwChainVals_first]
  obtain ⟨X,hX,h₁,_⟩ := SqTwInstall a.prime a.cut hv hT ⟨_,hh⟩ hf.nonneg hf.upper hf.lower hs
  exact ⟨X,hX, by rw [h₁,hd,SqTwChains_det a.pos a.low]⟩



theorem SqTwPrepend (a : SqTwRadices p y n Y L)
    (hb : 2*d + 2*r + (n+1) * Fintype.card I ≤ b)
    (hz : W + 2*(1+(((n:ℝ)+1)*Y)^2) ≤ Z)
    (he : W*(1+4*(SqTwDigitConst n:ℝ)^2) ≤ Z)
    (hf : SqTwFits Z H F U)
    (hs : SqTwSupply b k (SqTwProduct p ^ (l+1)) L Z H F P)
    {Z' H' F' : ℝ} {P' : SqTwProperty d r} {X : SqTwLayer d r}
    (hX : SqTwGood p l L Z' H' F' W P' X) :
    ∃ Y' : SqTwLayer b k, SqTwGood p (l+1) L Z H F U P Y' ∧
      Y'.T.det = X.mat.det * (SqTwProduct p:ℤ) ∧ SqTwLink (SqTwProduct p) X Y' := by
  obtain ⟨f,hf'⟩ := SqTwGood_first hX
  have ha := SqTwAscend_select a.prime a.inj a.pos a.low hX.full f hf'
  have ht := SqTwBound_mono (SqTwCarry_bound hX.bound f a.one a.pos
    (fun i => (a.prime i).pos) a.low a.high a.size) hz he
  obtain ⟨T,v,e,hv,hT,hd,hx⟩ := SqTwRepack ha ht (b := b) (by
    rwa [Fintype.card_sum, SqTwAlphabet_card, Fintype.card_prod, Fintype.card_fin])
  let g := ((SqTwDigitHead I n).trans
    (SqTwRight (SqTwAlphabet d r) (Fin (n+1) × I))).trans e
  have hh (i : I) : v (g i) = ((SqTwOther p i ^ (l+1) : ℕ) : ℤ) := by
    change v (e (.inr (0,i))) = _
    rw [hx.code, Nat.cast_one, one_mul, Sum.elim_inr, SqTwChainVals_first]
  obtain ⟨Y',hY,h₁,h₂⟩ := SqTwInstall a.prime a.cut hv hT ⟨g,hh⟩ hf.nonneg hf.upper hf.lower hs
  refine ⟨Y', hY, by rw [h₁,hd,SqTwAdjoin_det,SqTwChains_det a.pos a.low], ?_⟩
  have hD : (SqTwChains p y n).det ≠ 0 := by
    rw [SqTwChains_det a.pos a.low]
    exact Int.ofNat_ne_zero.mpr (SqTwProduct_pos a.prime).ne'
  have h₃ := SqTwExtension_adjoin (A := X.mat) (u := X.val) (c := SqTwProduct p)
    (SqTwCarries n (SqTwSelect f)) hD
    (Sum.elim ((SqTwProduct p:ℤ) • X.val) (SqTwChainVals p y n (l+1))) (fun _ => rfl)
  unfold SqTwLink
  rw [h₁, h₂]
  exact ⟨_,by simpa only [one_mul] using SqTwExtension_mul h₃ hx⟩

end
end




section
open Matrix

structure SqTwRanks (J N : ℕ) (b k : ℕ → ℕ) : Prop where
  last : ∀ i, i+1 = J → N ≤ b i
  next : ∀ i, i+1 < J → 2*b (i+1) + 2*k (i+1) + N ≤ b i

structure SqTwBudget (J n : ℕ) (Y H : ℝ) (Z F U : ℕ → ℝ) : Prop where
  fits : ∀ i < J, SqTwFits (Z i) H (F i) (U i)
  last : ∀ i, i+1 = J → (((n:ℝ)+1)*Y)^2 ≤ Z i ∧ (SqTwDigitConst n:ℝ)^2 ≤ Z i
  next : ∀ i, i+1 < J →
    U (i+1) + 2*(1+(((n:ℝ)+1)*Y)^2) ≤ Z i ∧
    U (i+1) * (1+4*(SqTwDigitConst n:ℝ)^2) ≤ Z i

abbrev SqTwExtra (b k : ℕ → ℕ) := ∀ i, SqTwProperty (b i) (k i)

abbrev SqTwLayers (b k : ℕ → ℕ) := ∀ i, SqTwLayer (b i) (k i)

section
variable {I : Type*} [Fintype I] [DecidableEq I] {b k : ℕ → ℕ}

structure SqTwNode (p : I → ℕ) (J L : ℕ) (H : ℝ) (Z F U : ℕ → ℝ)
    (P : SqTwExtra b k) (X : SqTwLayers b k) (i : ℕ) : Prop where
  good : SqTwGood p (J-i) L (Z i) H (F i) (U i) (P i) (X i)
  last : i+1 = J → (X i).T.det = (SqTwProduct p:ℤ)
  next : i+1 < J → (X i).T.det = (X (i+1)).mat.det * (SqTwProduct p:ℤ) ∧
    SqTwLink (SqTwProduct p) (X (i+1)) (X i)

def SqTwTower (p : I → ℕ) (J L : ℕ) (H : ℝ) (Z F U : ℕ → ℝ)
    (P : SqTwExtra b k) (X : SqTwLayers b k) : Prop :=
  ∀ i < J, SqTwNode p J L H Z F U P X i

variable {p y : I → ℕ} {n L J : ℕ} {Y H : ℝ} {Z F U : ℕ → ℝ}
    {P : SqTwExtra b k} {X : SqTwLayers b k}

theorem SqTwNode_update {i j : ℕ} (h : SqTwNode p J L H Z F U P X j)
    (hij : i < j) (x : SqTwLayer (b i) (k i)) :
    SqTwNode p J L H Z F U P (Function.update X i x) j := by
  refine ⟨?_,?_,?_⟩ <;> rw [Function.update_of_ne hij.ne']
  · exact h.good
  · exact h.last
  rw [Function.update_of_ne (show j+1 ≠ i by omega)]
  exact h.next



theorem SqTwNode_make (a : SqTwRadices p y n Y L)
    (hr : SqTwRanks J ((n+1)*Fintype.card I) b k)
    (hc : SqTwBudget J n Y H Z F U) {i : ℕ} (hi : i < J)
    (hs : SqTwSupply (b i) (k i) (SqTwProduct p ^ (J-i)) L (Z i) H (F i) (P i))
    (hX : i+1 < J → SqTwNode p J L H Z F U P X (i+1)) :
    ∃ x : SqTwLayer (b i) (k i), SqTwNode p J L H Z F U P (Function.update X i x) i := by
  by_cases hj : i+1 = J
  · have hm : J-i = 1 := by omega
    rw [hm] at hs
    obtain ⟨hz,he⟩ := hc.last i hj
    obtain ⟨x,hx,hd⟩ := SqTwStart a (hr.last i hj) hz he (hc.fits i hi) hs
    refine ⟨x, ⟨?_,?_,fun h => False.elim (by omega)⟩⟩
    · rwa [Function.update_self,hm]
    rw [Function.update_self]
    exact fun _ => hd
  have hj' : i+1 < J := by omega
  have hm : J-i = (J-(i+1))+1 := by omega
  rw [hm] at hs
  obtain ⟨hz,he⟩ := hc.next i hj'
  obtain ⟨x,hx,hd,he'⟩ := SqTwPrepend a (hr.next i hj') hz he (hc.fits i hi) hs
    (hX hj').good
  refine ⟨x,⟨?_,fun h => False.elim (hj h),?_⟩⟩
  · rwa [Function.update_self,hm]
  rw [Function.update_self, Function.update_of_ne (show i+1 ≠ i by omega)]
  exact fun _ => ⟨hd,he'⟩

theorem SqTwBuild (a : SqTwRadices p y n Y L)
    (hr : SqTwRanks J ((n+1)*Fintype.card I) b k)
    (hc : SqTwBudget J n Y H Z F U)
    (hs : ∀ i < J, SqTwSupply (b i) (k i) (SqTwProduct p ^ (J-i)) L (Z i) H (F i) (P i)) :
    ∃ X : SqTwLayers b k, SqTwTower p J L H Z F U P X := by
  suffices hh : ∀ d ≤ J, ∃ X : SqTwLayers b k, ∀ j, d ≤ j → j < J →
      SqTwNode p J L H Z F U P X j by
    obtain ⟨X,hX⟩ := hh 0 (Nat.zero_le _)
    exact ⟨X,fun j hj => hX j (Nat.zero_le _) hj⟩
  intro d hd
  induction hd using Nat.decreasingInduction with
  | self =>
    exact ⟨fun _ => ⟨0,0,0,0,0,0,0⟩, fun j hj hj' => False.elim (by omega)⟩
  | of_succ i hi ih =>
    obtain ⟨X,hX⟩ := ih
    obtain ⟨x,hx⟩ := SqTwNode_make a hr hc hi (hs i hi) (hX (i+1) le_rfl)
    refine ⟨Function.update X i x, ?_⟩
    intro j hj hj'
    rcases hj.eq_or_lt with rfl | hij
    · exact hx
    exact SqTwNode_update (hX j hij hj') hij x

theorem SqTwTower_lift (h : SqTwTower p J L H Z F U P X) {i j : ℕ}
    (hij : i < j) (hj : j < J) :
    SqTwLink (SqTwProduct p ^ (j-i)) (X j) (X i) := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [show i.succ - i = 1 by omega, pow_one]
    exact ((h i (by omega)).next hj).2
  | succ j hij ih =>
    rw [show j+1-i = (j-i)+1 by omega, pow_succ]
    exact SqTwLink_mul ((h j (by omega)).next hj).2 (h j (by omega)).good.pair (ih (by omega))

theorem SqTwTower_nested (h : SqTwTower p J L H Z F U P X) {i j : ℕ}
    (hij : i ≤ j) (hj : j < J) :
    ∃ e : SqTwAlphabet (b j) (k j) ↪ SqTwAlphabet (b i) (k i),
      SqTwExtension (SqTwProduct p ^ (j-i)) (X j).mat (X j).val (X i).mat (X i).val e := by
  rcases hij.eq_or_lt with rfl | hij
  · rw [Nat.sub_self, pow_zero]
    exact ⟨_,SqTwExtension_id _ _⟩
  obtain ⟨_,he⟩ := SqTwLink_full (SqTwTower_lift h hij hj) (h i (hij.trans hj)).good.pair
  exact ⟨_,he⟩

end
end




section
open Filter

noncomputable def SqTwY (n t : ℕ) := (t:ℝ)^(2/((n:ℝ)+1))

noncomputable def SqTwH (α : ℝ) (t : ℕ) := (SqMdQ α t:ℝ)^(1/12:ℝ)

noncomputable def SqTwZ (μ : ℕ → ℝ) (t i : ℕ) := (t:ℝ)^(μ i / 10)

noncomputable def SqTwF (μ : ℕ → ℝ) (t i : ℕ) := (t:ℝ)^(3*μ i)

noncomputable def SqTwU (μ : ℕ → ℝ) (t i : ℕ) := (t:ℝ)^(4*μ i)

structure SqTwExponents (J n : ℕ) (μ : ℕ → ℝ) (α : ℝ) : Prop where
  pos : 0 < α
  low : ∀ i < J, α ≤ μ i
  high : ∀ i < J, μ i ≤ 1/1000
  digit : ∀ i < J, 4/((n:ℝ)+1) < μ i/10
  step : ∀ i, i+1 < J → 4*μ (i+1) < μ i/10

section
variable {J n t L : ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqTwY_pow (n t : ℕ) : (SqTwY n t)^(n+1) = (t:ℝ)^2 := by
  rw [SqTwY, ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity), Real.rpow_two]

theorem SqTwY_sq (n t : ℕ) : (((n:ℝ)+1)*SqTwY n t)^2 =
    ((n:ℝ)+1)^2 * (t:ℝ)^(4/((n:ℝ)+1)) := by
  rw [mul_pow, SqTwY, ← Real.rpow_mul_natCast (by positivity)]
  push_cast
  congr 2
  ring

theorem SqTwRadices_exists {I : Type*} {p : I → ℕ} (ht : 1 ≤ t)
    (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (hl : ∀ i, p i ≤ L)
    (hc : ∀ i, 2^(n+1) * p i ≤ t^2) :
    ∃ y : I → ℕ, SqTwRadices p y n (SqTwY n t) L := by
  choose y hy hb he using fun i => SqTwRadix (p i) n (hp i).pos
  refine ⟨y, hp, hi, hl, Real.one_le_rpow (by exact_mod_cast ht) (by positivity),
    fun i => Nat.zero_lt_of_lt (hy i), hb, he, ?_⟩
  intro i
  have hY : 0 ≤ SqTwY n t := by unfold SqTwY; positivity
  apply (pow_le_pow_iff_left₀ (by positivity) hY (Nat.succ_ne_zero n)).mp
  rw [SqTwY_pow]
  exact_mod_cast (he i).trans (hc i)

theorem SqTwH_le (hα : 0 < α) {v : ℝ} (hv : α ≤ v) :
    ∀ᶠ t : ℕ in atTop, SqTwH α t ≤ (t:ℝ)^(v/10) := by
  filter_upwards [SqMdQ_bounds hα, eventually_ge_atTop (1:ℕ)] with t h ht
  refine le_trans (Real.rpow_le_rpow (by positivity) h.2.2 (by norm_num : (0:ℝ) ≤ 1/12)) ?_
  rw [← Real.rpow_mul (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht) (by linarith)

theorem SqTwScale_fits (hα : 0 < α) {i : ℕ} (hv : α ≤ μ i) :
    ∀ᶠ t : ℕ in atTop, SqTwFits (SqTwZ μ t i) (SqTwH α t) (SqTwF μ t i) (SqTwU μ t i) ∧
      2 * SqTwZ μ t i ≤ (t:ℝ)^(μ i / 5) ∧ SqTwH α t ≤ SqTwZ μ t i := by
  have h : 0 < μ i := hα.trans_le hv
  filter_upwards [SqTwH_le hα hv, eventually_ge_atTop (1:ℕ),
    SqMdPower_const (show 3*μ i < 4*μ i by linarith) 7,
    SqMdPower_const (show μ i/10+3*μ i < 4*μ i by linarith) 20,
    SqMdPower_const (show μ i/10 < μ i/5 by linarith) 2] with t hh ht hu hd he
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have ha := Real.rpow_le_rpow_of_exponent_le ht' (show μ i/10 ≤ 3*μ i by linarith)
  have hb := Real.one_le_rpow ht' (show 0 ≤ 3*μ i by linarith)
  have hc := mul_le_mul_of_nonneg_left hb (show 0 ≤ (t:ℝ)^(μ i/10) by positivity)
  rw [Real.rpow_add (by positivity)] at hd
  refine ⟨⟨by unfold SqTwF; positivity, ?_, ?_⟩,he,hh⟩
  · unfold SqTwZ SqTwF SqTwU
    linarith only [hh, ha, hb, hu]
  unfold SqTwZ SqTwF SqTwU
  linarith only [hc, hd]

theorem SqTwScale_digit {v : ℝ} (hv : 4/((n:ℝ)+1) < v/10) :
    ∀ᶠ t : ℕ in atTop,
      4*(1+(((n:ℝ)+1)*SqTwY n t)^2) ≤ (t:ℝ)^(v/10) ∧
      (SqTwDigitConst n:ℝ)^2 ≤ (t:ℝ)^(v/10) := by
  have h : 0 < v/10 := lt_trans (by positivity) hv
  filter_upwards [SqMdPower_const hv (8*((n:ℝ)+1)^2),
    SqMdPower_eventually h 8, SqMdPower_eventually h ((SqTwDigitConst n:ℝ)^2)] with t ha hb hc
  rw [SqTwY_sq]
  exact ⟨by linarith only [ha,hb], hc⟩

theorem SqTwScale_next {v w : ℝ} (hv : 4/((n:ℝ)+1) < v/10) (hw : 4*w < v/10) :
    ∀ᶠ t : ℕ in atTop,
      (t:ℝ)^(4*w) + 2*(1+(((n:ℝ)+1)*SqTwY n t)^2) ≤ (t:ℝ)^(v/10) ∧
      (t:ℝ)^(4*w) * (1+4*(SqTwDigitConst n:ℝ)^2) ≤ (t:ℝ)^(v/10) := by
  filter_upwards [SqTwScale_digit hv, SqMdPower_const hw 2,
    SqMdPower_const hw (1+4*(SqTwDigitConst n:ℝ)^2)] with t ha hb hc
  exact ⟨by linarith only [ha.1,hb], by rwa [mul_comm]⟩

theorem SqTwEventually_lt {P : ℕ → ℕ → Prop} (h : ∀ i < J, ∀ᶠ t in atTop, P i t) :
    ∀ᶠ t in atTop, ∀ i < J, P i t :=
  (eventually_all_finite (Set.finite_Iio J)).mpr h

theorem SqTwBudget_eventually (h : SqTwExponents J n μ α) :
    ∀ᶠ t : ℕ in atTop, SqTwBudget J n (SqTwY n t) (SqTwH α t)
      (SqTwZ μ t) (SqTwF μ t) (SqTwU μ t) ∧
      ∀ i < J, 2 * SqTwZ μ t i ≤ (t:ℝ)^(μ i / 5) ∧ SqTwH α t ≤ SqTwZ μ t i := by
  have ha := SqTwEventually_lt fun i hi => SqTwScale_fits h.pos (h.low i hi)
  have hb := SqTwEventually_lt fun i hi => SqTwScale_digit (h.digit i hi)
  have hc := SqTwEventually_lt (J := J-1) fun i hi =>
    SqTwScale_next (h.digit i (by omega)) (h.step i (by omega))
  filter_upwards [ha,hb,hc] with t h₁ h₂ h₃
  refine ⟨⟨fun i hi => (h₁ i hi).1, ?_, fun i hi => h₃ i (by omega)⟩,fun i hi => (h₁ i hi).2⟩
  intro i hi
  obtain ⟨hx,hy⟩ := h₂ i (by omega)
  refine ⟨?_,hy⟩
  unfold SqTwZ
  linarith only [hx, sq_nonneg (((n:ℝ)+1)*SqTwY n t)]

end
end




section
open Filter Matrix

noncomputable def SqTwMu (J i : ℕ) : ℝ := (1/1000)/(10000^(J+1) : ℝ)^i

theorem SqTwMu_pos (J i : ℕ) : 0 < SqTwMu J i := by unfold SqTwMu; positivity

theorem SqTwMu_anti (J : ℕ) : Antitone (SqTwMu J) := by
  intro i j hij
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hij)

theorem SqTwMu_step (J i : ℕ) : 4*SqTwMu J (i+1) < SqTwMu J i/10 := by
  have ha : (10000:ℝ) ≤ 10000^(J+1) := le_self_pow₀ (by norm_num) (by omega)
  have he : SqTwMu J (i+1) * 10000^(J+1) = SqTwMu J i := by
    rw [SqTwMu,SqTwMu,pow_succ,← div_div,div_mul_cancel₀ _ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left ha (SqTwMu_pos J (i+1)).le
  linarith only [hh,he,SqTwMu_pos J (i+1)]


theorem SqTwExponents_eventually (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < SqTwMu J J / 10000 ∧
      ∀ α : ℝ, 0 < α → α ≤ SqTwMu J J → SqTwExponents J n (SqTwMu J) α := by
  have hp := SqTwMu_pos J J
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (10000 / SqTwMu J J)] with n hn
  have h : 1/((n:ℝ)+1) < SqTwMu J J / 10000 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_lt_iff₀ hp).mp hn,hp]
  refine ⟨h,fun α ha hb => ⟨ha, fun i hi => hb.trans (SqTwMu_anti J hi.le), ?_, ?_,
    fun i _ => SqTwMu_step J i⟩⟩
  · intro i _
    simpa [SqTwMu] using SqTwMu_anti J (Nat.zero_le i)
  intro i hi
  rw [show 4/((n:ℝ)+1) = 4 * (1/((n:ℝ)+1)) by ring]
  linarith only [h, hp, SqTwMu_anti J hi.le]

section
variable {J n i t R : ℕ} {μ : ℕ → ℝ} {α : ℝ}

theorem SqTwU_small (h : SqTwExponents J n μ α) (hi : i < J)
    (hr : 1 ≤ R) : SqTwU μ (R^1000) i ≤ (R:ℝ)^4 := by
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  rw [SqTwU, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hr'
  push_cast
  linarith only [h.high i hi]

theorem SqTwBase_small {b k l L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → ℕ} {P : SqTwProperty b k} {X : SqTwLayer b k} {F U : ℝ}
    (h : SqTwGood p l L (SqTwZ μ t i) (SqTwH α t) F U P X)
    (ha : 2*SqTwZ μ t i ≤ (t:ℝ)^(μ i / 5)) (hb : SqTwH α t ≤ SqTwZ μ t i) :
    SqTwBound (SqTwAdjoin X.T (SqMdLeft X.R) (SqMdRight X.R))
      ((t:ℝ)^(μ i / 5)) ((t:ℝ)^(μ i / 5)) :=
  SqTwBound_mono (SqTwStable_adjoin h.small h.pair.base.stable) (by linarith) ha

theorem SqTwAll_small {b k l L : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {p : I → ℕ} {P : SqTwProperty b k} {X : SqTwLayer b k} {Z H F : ℝ}
    (h : SqTwGood p l L Z H F (SqTwU μ (R^1000) i) P X)
    (he : SqTwExponents J n μ α) (hi : i < J) (hr : 1 ≤ R) :
    SqTwBound X.mat ((R:ℝ)^4) ((R:ℝ)^4) :=
  SqTwBound_mono h.bound (SqTwU_small he hi hr) (SqTwU_small he hi hr)



theorem SqTwSchur_eventually {i : ℕ} (hi : 0 < μ i) (D E : ℝ) (hd : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop, ∀ {b k : ℕ} {C : SqTwGraph b k},
      (∀ j, ∑ u, |(C j u:ℝ)| ≤ D * (t:ℝ)^(μ i)) →
      (∀ u, ∑ j, |(C j u:ℝ)| ≤ E * (t:ℝ)^(μ i)) →
      SqAnOperator C (SqTwF μ t i) := by
  filter_upwards [SqMdPower_const (show μ i + μ i < 3*μ i by linarith) (D*E),
    eventually_gt_atTop (0:ℕ)] with t ht ht'
  intro b k C hr hc
  apply SqAnOperator_mono (SqTwSchur (by positivity) hr hc)
  rw [Real.rpow_add (by positivity)] at ht
  exact le_trans (le_of_eq (mul_mul_mul_comm _ _ _ _)) ht

end
end




section
open Filter Finset

noncomputable def SqTwPrimes (α : ℝ) (D t : ℕ) :=
  (D*t).primesLE.filter fun p => sqMJumpTop α t < p

noncomputable abbrev SqTwP (α : ℝ) (D t : ℕ) : ↥(SqTwPrimes α D t) → ℕ := Subtype.val

noncomputable def SqTwG (α : ℝ) (D t : ℕ) := SqTwProduct (SqTwP α D t)

section
variable {α : ℝ} {D t p q : ℕ}

theorem SqTwPrimes_mem :
    p ∈ SqTwPrimes α D t ↔ (p ≤ D*t ∧ p.Prime) ∧ sqMJumpTop α t < p := by
  rw [SqTwPrimes, mem_filter, Nat.mem_primesLE]

theorem SqTwPrimes_real :
    p ∈ SqTwPrimes α D t ↔ p.Prime ∧ (t:ℝ)^(1-α/1000) < p ∧ p ≤ D*t := by
  rw [SqTwPrimes_mem, sqMJumpTop, Nat.floor_lt (by positivity)]
  tauto

theorem SqTwP_prime (i : ↥(SqTwPrimes α D t)) : (SqTwP α D t i).Prime :=
  (SqTwPrimes_mem.mp i.prop).1.2

theorem SqTwP_inj (α : ℝ) (D t : ℕ) : Function.Injective (SqTwP α D t) := Subtype.val_injective

theorem SqTwG_pos (α : ℝ) (D t : ℕ) : 0 < SqTwG α D t := SqTwProduct_pos SqTwP_prime

theorem SqTwG_eq (α : ℝ) (D t : ℕ) :
    SqTwG α D t = ∏ p ∈ SqTwPrimes α D t, p :=
  prod_attach (SqTwPrimes α D t) id

theorem SqTwG_dvd (hp : p.Prime) :
    p ∣ SqTwG α D t ↔ sqMJumpTop α t < p ∧ p ≤ D*t := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := SqTwProduct_dvd SqTwP_prime hp
      (show p ∣ SqTwProduct (SqTwP α D t)^1 by rwa [pow_one])
    exact ⟨(SqTwPrimes_mem.mp i.prop).2,(SqTwPrimes_mem.mp i.prop).1.1⟩
  rintro ⟨hh,hd⟩
  rw [SqTwG_eq]
  exact dvd_prod_of_mem id (SqTwPrimes_mem.mpr ⟨⟨hd,hp⟩,hh⟩)

theorem SqTwG_rough (α : ℝ) (D t l : ℕ) :
    SqTwRough (sqMJumpTop α t) (SqTwG α D t ^ l) :=
  SqTwRough_of_primes fun _ hp h hd =>
    (not_lt_of_ge h) ((SqTwG_dvd hp).mp (hp.dvd_of_dvd_pow hd)).1

theorem SqTwG_jump (h : sqMJumpBase α t ≤ sqMJumpTop α t) (D l i : ℕ) :
    Nat.Coprime (sqMSteps (sqMJumpBase α t) (sqMJumpTop α t) i) (SqTwG α D t ^ l) :=
  sqMSteps_coprime (SqTwG_rough α D t l) h i

theorem SqTwG_jump_divisor (h : sqMJumpBase α t ≤ sqMJumpTop α t) (D l i : ℕ)
    (hq : q ∣ sqMSteps (sqMJumpBase α t) (sqMJumpTop α t) i) :
    Nat.Coprime q (SqTwG α D t ^ l) :=
  Nat.Coprime.of_dvd_left hq (SqTwG_jump h D l i)


theorem SqTwPrime_sum {s : Finset ℕ} {N : ℕ} (h : s ⊆ N.primesLE) :
    ∑ p ∈ s, Real.log (p:ℝ) ≤ 3*(N:ℝ) := by
  have ha := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) N)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at ha
  have hb : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg h ?_) (ha.trans
    (mul_le_mul_of_nonneg_right hb (by positivity)))
  intro p hp _
  exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)

theorem SqTwG_log (α : ℝ) (D t : ℕ) :
    Real.log (SqTwG α D t : ℝ) ≤ 3*D*(t:ℝ) := by
  rw [SqTwG_eq, Nat.cast_prod, Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (SqTwPrimes_mem.mp hp).1.2.ne_zero)]
  simpa only [Nat.cast_mul,mul_assoc] using
    SqTwPrime_sum (s := SqTwPrimes α D t) (N := D*t) (filter_subset _ _)

theorem SqTwPrimes_card (ha : α ≤ 1) (ht : 1 ≤ t) (D : ℕ) :
    ((SqTwPrimes α D t).card:ℝ) * Real.log (t:ℝ) ≤ 6*D*(t:ℝ) := by
  have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h (p : ℕ) (hp : p ∈ SqTwPrimes α D t) :
      1/2 * Real.log (t:ℝ) ≤ Real.log (p:ℝ) := by
    have hu := (SqTwPrimes_real.mp hp).2.1
    rw [← Real.log_rpow (by positivity : 0 < (t:ℝ))]
    exact Real.log_le_log (by positivity)
      ((Real.rpow_le_rpow_of_exponent_le ht' (by linarith : (1:ℝ)/2 ≤ 1-α/1000)).trans hu.le)
  have hc := (sum_le_sum h).trans (SqTwPrime_sum (N := D*t) (filter_subset _ _))
  rw [sum_const, nsmul_eq_mul, Nat.cast_mul] at hc
  linarith only [hc]

theorem SqTwPrimes_radices {n L : ℕ} (ht : 1 ≤ t) (hD : 2^(n+1)*D ≤ t) (hl : D*t ≤ L) :
    ∃ y, SqTwRadices (SqTwP α D t) y n (SqTwY n t) L := by
  have hb (i : ↥(SqTwPrimes α D t)) := (SqTwPrimes_mem.mp i.prop).1.1
  apply SqTwRadices_exists ht SqTwP_prime (SqTwP_inj _ _ _) (fun i => (hb i).trans hl)
  intro i
  exact le_trans (Nat.mul_le_mul_left _ (hb i))
    (by rw [← mul_assoc, pow_two]; exact Nat.mul_le_mul_right _ hD)

end
end




section
open Finset
open scoped Classical

section

variable {T : SqAnTower} {u₀ i j l d B p y G₀ : ℕ} {A A' Γ : Type} [Fintype A]
    [AddCommGroup Γ] {letter : A → Γ} {e g : Γ}
    {G : Finset UnitAddCircle} {ζ : UnitAddCircle}



noncomputable def SqCgLiftTargets (T : SqAnTower) (u₀ d B : ℕ)
    (letter : A → Γ) (e g : Γ) : Finset Γ :=
  ((univ : Finset (Fin d → SqMdDraw A B)) ×ˢ range (T.start u₀+1)).image
    (fun z => SqAnForm letter e g (SqAnWord z.1) (z.2:ℤ) 0)

lemma SqCgLift_mem (ht : 2 ≤ T.t) (hF : 3 ≤ T.F) (hl : l < T.J)
    (ι : A' → A) (w : T.Sample A' d B l) (hu : u₀ < T.index l w.2) :
    SqAnForm letter e g (SqAnWord (sqMLiftWord ι w.1.1))
      (sqMLiftDigit T l u₀ w : ℤ) 0 ∈ SqCgLiftTargets T u₀ d B letter e g := by
  have hh : 0 < T.t^2 := pow_pos (by omega) _
  have hle := (Nat.le_mul_of_pos_right _ hh).trans (SqCgDigitCost ht hF hl w hu)
  exact mem_image.mpr ⟨(sqMLiftWord ι w.1.1,sqMLiftDigit T l u₀ w),
    mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le hle)⟩,rfl⟩

def SqCgPrimeCover (G₀ : ℕ) (α Δ : ℝ) (t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → sqMJumpTop α t < p → (p:ℝ) < 100*Δ*t → p ∣ G₀

lemma SqCgPrimeCover_tower {α Δ : ℝ} {D t : ℕ} (hD : 100*Δ ≤ D) :
    SqCgPrimeCover (SqTwG α D t) α Δ t := by
  intro p hp htop hsmall
  refine (SqTwG_dvd hp).mpr ⟨htop,?_⟩
  exact_mod_cast hsmall.le.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))

lemma SqCgDeepKill (hj : j < l) (j₀ : Fin T.L) (hi : i ≤ T.index j j₀)
    (σ : A' → ℤ) (w : T.Sample A' d B l)
    (hiso : SqMdIsolated G.card y p T.base T.cut (T.index j j₀)) (hp : p ∣ G₀)
    (hg : SqCgGroup G) (hz : T.ratio i (T.index j j₀) • ζ ∈ G) :
    sqMNormalized T G₀ j l i σ w • ζ = 0 := by
  have hlt : T.index j j₀ < T.index l w.2 :=
    (T.index_lt j j₀).trans_le (T.before hj w.2.val)
  have hd := sqMNormalized_dvd hj (T.index_lt j j₀) σ w hiso hp
  rw [sqMNormalized_change G₀ j σ w hi hlt.le,mul_comm,mul_smul,natCast_zsmul]
  exact SqCgIntKill hz hg hd

end
end




section
open Finset

section



lemma SqCgUnwrap {l d a t δ : ℝ} (hl : |l| ≤ 1/4) (hd : |d| ≤ 1/8)
    (ha : |a| ≤ 1/16) (ht : |t| ≤ 1/16)
    (he : ‖(l : UnitAddCircle) - ((d : UnitAddCircle) + (a : UnitAddCircle) +
      (t : UnitAddCircle))‖ ≤ δ) : |l - (d+a+t)| ≤ δ := by
  have hh : |l - (d+a+t)| ≤ 1/2 := by
    refine (abs_sub _ _).trans ((add_le_add hl ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hd ha)) ht))).trans ?_)
    norm_num
  rw [← SqCgShortLift hh, AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_add]
  exact he

variable {W : Type*} {S : Finset W} {p : ℕ} {X δ : ℝ}
    {x l f t : S → ℝ} {a τ θ : UnitAddCircle}

lemma SqCgSumSubtract (hg : ∑ i, x i = (p:ℝ)) (hf : ∑ i, x i * f i = 0)
    (l t : S → ℝ) (d : ℝ) :
    (∑ i, x i * (l i - (d + f i + t i))) =
      (∑ i, x i * l i) - p*d - ∑ i, x i*t i := by
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hg,hf]
  ring



theorem SqCgCancel (hX : 0 ≤ X) (hδ : 0 ≤ δ)
    (he : S.card * (X*δ) ≤ 1/128) (hb : ∀ i, |x i| ≤ X)
    (hg : ∑ i, x i = (p:ℝ)) (hf : ∑ i, x i * f i = 0)
    (ht : |∑ i, x i * t i| ≤ 1/128)
    (ha : p • a = 0) (hn : ‖a + τ‖ ≤ 1/8)
    (hθ : ‖θ - p • τ‖ ≤ 1/128)
    (hl : ∀ i, x i ≠ 0 → |l i| ≤ 1/4)
    (hm : ∀ i, x i ≠ 0 → |f i| ≤ 1/16)
    (hr : ∀ i, x i ≠ 0 → |t i| ≤ 1/16)
    (hu : ∀ i, x i ≠ 0 → ‖(l i : UnitAddCircle) -
      (a + τ + (f i : UnitAddCircle) + (t i : UnitAddCircle))‖ ≤ δ) :
    ‖θ - (↑(∑ i, x i * l i) : UnitAddCircle)‖ ≤ 1/32 := by
  obtain ⟨d,hd,hd'⟩ := SqCgLift (a+τ)
  have he' (i : S) (hi : x i ≠ 0) : |l i - (d + f i + t i)| ≤ δ :=
    SqCgUnwrap (hl i hi) (hd'.trans_le hn) (hm i hi) (hr i hi) (by rw [hd]; exact hu i hi)
  have hs : |∑ i, x i * (l i - (d + f i + t i))| ≤ 1/128 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hu' (i : S) : |x i * (l i - (d + f i + t i))| ≤ X*δ := by
      by_cases hi : x i = 0
      · simpa only [hi,zero_mul,abs_zero] using mul_nonneg hX hδ
      rw [abs_mul]
      exact mul_le_mul (hb i) (he' i hi) (abs_nonneg _) hX
    refine (sum_le_sum (fun i _ => hu' i)).trans ?_
    simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul] using he
  rw [SqCgSumSubtract hg hf] at hs
  have hsum : |(∑ i, x i*l i) - p*d| ≤ 1/64 := by
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp hs).1,(abs_le.mp hs).2,
      (abs_le.mp ht).1,(abs_le.mp ht).2]
  have hcast : ((p*d:ℝ) : UnitAddCircle) = p • τ := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul,hd,smul_add,ha,zero_add]
  have hdiff := (SqTr_mod_le _).trans hsum
  rw [AddCircle.coe_sub,hcast,norm_sub_rev] at hdiff
  refine (norm_sub_le_norm_sub_add_norm_sub θ (p • τ) _).trans ?_
  linarith only [hθ,hdiff]

end
end




section
open Finset

section

variable {W Γ E F K : Type*} [AddCommGroup Γ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype K]
    {A : E →ₗ[ℝ] (Γ →+ ℝ)} {S U : Finset W} {u : W → Γ}
    {r a h k N P R d C : ℕ} {n : Fin r → W → ℤ} {v : Fin r → E}
    {B D ε α : ℝ} {Z : Finset (SqTgGroup Γ r)} {b : W → ℤ} {π grade : Γ →+ ℤ} {g : Γ}
    {κ : K → Γ} {L : F →ₗ[ℝ] (Γ →+ ℝ)} {q : SqTrFamily Γ F S r}
    {θ : SqTgGroup Γ r →+ UnitAddCircle} {f : SqTrParts Γ F r} {param : SqTgParams}

lemma SqCgTagCount (hα : α ≤ 1)
    (hs : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (ht : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      A u U S n v) : r ≤ R :=
  (ht.few.le.trans hs.cap).trans (SqTgScale_root hα rfl hs)


lemma SqCgGradeTest (hR : 1100 ≤ R) (hr : r ≤ R)
    (hf : f.Valid θ A v L grade g κ P (R^998) B)
    (hg : grade g = 1) (hl : ∀ x, L x g = 0) (p : ℕ) :
    ‖θ (SqTgRounded A v ((p:ℤ) • g)) - p • (f.tau : UnitAddCircle)‖ ≤ 1/128 := by
  have he := hf.eq (SqTgRounded A v ((p:ℤ) • g))
  change θ _ = f.Y ((p:ℤ) • g) + grade ((p:ℤ) • g) • (f.tau : UnitAddCircle) +
    (L f.phi ((p:ℤ) • g) : UnitAddCircle) + _ at he
  simp only [map_zsmul,hf.axis,hg,hl,smul_zero,zero_add,zsmul_eq_mul,
    Int.cast_id,mul_one,AddCircle.coe_zero,add_zero] at he
  rw [he, natCast_zsmul, add_sub_cancel_left]
  exact (SqTr_mod_le _).trans ((SqTrResid_round (SqTgWeighted_eta (by omega : 0 < R)
    hf.tags) _).trans (SqCgRoundRate hR hr))

lemma SqCgNearBare (hR : 1100 ≤ R) (hr : r ≤ R)
    (hf : f.Valid θ A v L grade g κ P (R^998) B)
    (hg : grade g = 1) (hl : ∀ x, L x g = 0) {c : UnitAddCircle}
    (hn : ‖c + θ (SqTgRounded A v g)‖ ≤ 2/(R:ℝ)^470) :
    ‖c + (f.tau : UnitAddCircle)‖ ≤ 1/8 := by
  apply SqCgNearRate hR hn
  simpa only [Nat.cast_one,one_zsmul,one_smul] using SqCgGradeTest hR hr hf hg hl 1



lemma SqCgRowLift (hq : q.Valid A u v n L b π grade g κ a h k N P (R^998) B D ε Z)
    (hg : ∀ i ∈ S, grade (u i) = 1)
    {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good) (i : S) (c : UnitAddCircle) :
    (q.sample.lift t i : UnitAddCircle) - (c + ((q.part t).tau : UnitAddCircle) +
      (L (q.part t).phi (u i) : UnitAddCircle) +
      (SqTrResid A v (q.part t).eta (SqTgRows u n i) : UnitAddCircle)) =
      (q.part t).Y (u i) - c := by
  rw [← hq.accurate.lifts t ht i, (hq.parts t ht).eq]
  simp only [SqTgRows,hg i i.property,one_zsmul,add_sub_add_right_eq_sub]

lemma SqCgRowTag (hR : 1100 ≤ R) (hα : α ≤ 1)
    (hs : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (hq : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      A u U S n v) {η : Fin r → ℝ} (hη : ∀ j, |η j| ≤ 1/(R:ℝ)^998)
    (i : S) : |SqTrResid A v η (SqTgRows u n i)| ≤ 1/16 := by
  have hr := SqCgTagCount hα hs hq
  have h : |SqTrResid A v η (SqTgRows u n i)| ≤ r*(1/(R:ℝ)^998*R) :=
    SqTrResid_le hη (fun j => SqTgScale_row hα rfl hs hq i.property j)
  exact h.trans ((SqCgTagRate hR hr).trans (by norm_num))

lemma SqCgValid_rep (hq : q.Valid A u v n L b π grade g κ a h k N P (R^998) B D ε Z)
    (he : ε ≤ 1/4) (hh : h ≤ 2*a) (hD : (R:ℝ)^502 ≤ D)
    {z : Γ} (hz : SqTgRounded A v z ∈ Z) {x : S → ℝ} (hx : ∀ i, |x i| ≤ (h:ℝ)/4)
    (hd : SqTrCenter (SqTgRows u n) S (SqTgAdj A v) ((R:ℝ)^502) (SqTgRounded A v z) x)
    (ht : ∀ t ∈ q.sample.law.good,
      ‖q.sample.theta t (SqTgRounded A v z) -
        (↑(∑ i, x i * q.sample.lift t i) : UnitAddCircle)‖ ≤ 1/32) :
    SqAmRep (SqAmCharged b) S h (π z,grade z) := by
  have hm := hq.accurate.mass
  have hh' : (h:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast hh
  exact hq.support.represent (by linarith only [hm,he]) hz
    (fun i => (hx i).trans (by linarith only [hh'])) (hd.mono hD) ht

end
end




section
open Finset
open scoped Classical

section

variable {W : Type} {A I J K Γ Ω : Type*} [Fintype A] [Fintype I] [Fintype K]
    [AddCommGroup Γ] {rel : J → A → ℤ}
    {s L : ℝ} {β : A → ℝ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {M R r B h p k N P a d C : ℕ} {v : Fin r → SqAnSpace rel}
    {α F D ε B₁ : ℝ} {X : W → Ω} {U S : Finset W} {param : SqTgParams}
    {draw : Ω → I → SqMdDraw A B} {z : W → ℤ} {b : W → ℤ} {n : Fin r → W → ℤ}
    {q : SqTrFamily Γ (SqAnKer rel) S r} {Z : Finset Γ} {mask : Ω → Prop}

theorem SqCgShift (hq : q.Valid E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) v n
      (SqTrMainEval E s) b π grade g κ a h k N P (R^998) B₁ D ε
      (SqTrTargets E v g (R^998) (SqCgTargets g R Z)))
    (hl : SqTrLattice rel β letter e g E s L π grade M)
    (hsize : SqCgSize R h S.card F) (hα : α ≤ 1) (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) U S n v)
    (hI : Fintype.card I ≤ R) (hB : B ≤ R)
    {x : S → ℝ} (hx : SqCgCombination rel X S draw mask h p q.sample x)
    {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good)
    (hφ : ∑ j, (q.coeff t j)^2 ≤ 1/(R:ℝ)^960)
    {c : UnitAddCircle} (hc : p • c = 0)
    (hn : ‖c + q.gradePhase E v g t‖ ≤ 2/(R:ℝ)^470)
    (hy : ∀ i : S, mask (X i) →
      ‖(q.part t).Y (SqAnForm letter e g (SqAnWord (draw (X i))) (z i) 1) - c‖ ≤
        SqCgError R + SqCgError R) :
    ‖q.sample.theta t (SqTgRounded E v ((p:ℤ) • g)) -
      (↑(∑ i, x i * q.sample.lift t i) : UnitAddCircle)‖ ≤ 1/32 := by
  let u := SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z
  let f (i : S) := SqAnDot (SqAnWord (draw (X i))) (q.coeff t)
  let rtag (i : S) := SqTrResid E v (q.part t).eta (SqTgRows u n i)
  have hr := SqCgTagCount hα hsc htg
  have hR : 0 < R := lt_of_lt_of_le (by decide : 0 < 1100) hsize.large
  have hparts := hq.parts t ht
  have hη := SqTgWeighted_eta hR hparts.tags
  have htag : |∑ i, x i * rtag i| ≤ 1/128 :=
    (SqTgWeighted_test hα rfl hsc htg hx.bound hsize.upper
      (SqCgSize_tag hsize) _ hη).trans ((SqCgInvPower hsize.large (by decide : 1 ≤ 496)).trans
        (by norm_num))
  have hmain : ∑ i, x i * f i = 0 := hx.main (q.part t).phi
  have hnear := SqCgNearBare hsize.large hr hparts hl.grade_one hl.main_grade hn
  have hgrade := SqCgGradeTest hsize.large hr hparts hl.grade_one hl.main_grade p
  apply SqCgCancel (by positivity : 0 ≤ (h:ℝ)/4)
    (by unfold SqCgError; positivity) (SqCgSize_error hsize) hx.bound hx.grade
    hmain htag hc hnear hgrade (hx.short t ht)
  · intro i _
    unfold f
    rw [SqAnWord_eval]
    exact (SqMdWord_abs hR hI hB hφ _).trans
      ((SqCgInvPower hsize.large (by decide : 1 ≤ 470)).trans (by norm_num))
  · intro i _
    exact SqCgRowTag hsize.large hα hsc htg hη i
  · intro i hi
    have hu : ∀ i ∈ S, grade (u i) = 1 := fun i _ => hl.grade_form _ _ _
    have he := SqCgRowLift hq hu ht i c
    have he' : SqTrMainEval E s (q.part t).phi (u i) = f i :=
      SqTrMainEval_form hl.model hl.mainScale _ _ _ _
    change (q.sample.lift t i : UnitAddCircle) - (c + ((q.part t).tau : UnitAddCircle) +
      (SqTrMainEval E s (q.part t).phi (u i) : UnitAddCircle) + (rtag i : UnitAddCircle)) =
      (q.part t).Y (u i) - c at he
    rw [he'] at he
    rw [he]
    exact hy i (hx.mask i hi)

end
end




section
open Finset
open scoped Classical

section

variable {W : Type} {A I J K Γ Ω : Type*} [Fintype A] [Fintype I] [Fintype K]
    [AddCommGroup Γ] {rel : J → A → ℤ}
    {s L : ℝ} {β : A → ℝ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {M R r B h p k N P a d C : ℕ} {v : Fin r → SqAnSpace rel}
    {α F D ε B₁ : ℝ} {X : W → Ω} {U S : Finset W} {param : SqTgParams}
    {draw : Ω → I → SqMdDraw A B} {z : W → ℤ} {b : W → ℤ} {n : Fin r → W → ℤ}
    {q : SqTrFamily Γ (SqAnKer rel) S r} {Z : Finset Γ} {mask : Ω → Prop}
    {Q : ℕ} {B' : Type*} [AddCommGroup B'] [Module ℝ B'] {V : Ω → B'}

theorem SqCgGradeCenter (hl : SqTrLattice rel ((Q:ℝ) • β) letter e g E s L π grade M)
    (hsize : SqCgSize R h S.card F) (hα : α ≤ 1) (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) U S n v)
    (hB : B ≤ Fintype.card I) (hL : 0 < L)
    (hQ : (Fintype.card I:ℝ)^2*Q*((R^1000:ℕ):ℝ)^2 ≤ L)
    (hβ : ∀ i, |β i| ≤ 1)
    (hz : ∀ i : S, mask (X i) → |(z i:ℝ)| * ((R^1000:ℕ):ℝ)^2 ≤ L)
    {x : S → ℝ} (hx : SqCgCombination rel X S draw mask h p q.sample x) :
    SqTrCenter (SqTgRows (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) n)
      S (SqTgAdj E v) ((R:ℝ)^502) (SqTgRounded E v ((p:ℤ) • g)) x := by
  have hr : 0 < R := lt_of_lt_of_le (by decide : 0 < 1100) hsize.large
  have hscalar := SqTgWeighted_late (W:=draw ∘ X) (z:=z)
    (by positivity : 0 < R^1000) hL hx.bound (by positivity)
    hsize.upper (SqCgSize_late hsize) hB hQ hβ (fun i hi => hz i (hx.mask i hi))
  exact SqTgWeighted_grade_bound hα rfl hsc htg hl.model hx.bound hsize.upper
    (SqCgSize_tag hsize) (k:=(p:ℤ)) (by rw [Int.cast_natCast];exact hx.grade) hx.main hscalar

theorem SqCgWeighted_rep (hq : q.Valid E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) v n
      (SqTrMainEval E s) b π grade g κ a h k N P (R^998) B₁ D ε
      (SqTrTargets E v g (R^998) (SqCgTargets g R Z)))
    (hl : SqTrLattice rel ((Q:ℝ) • β) letter e g E s L π grade M)
    (hsize : SqCgSize R h S.card F) (hα : α ≤ 1) (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) U S n v)
    (hI : Fintype.card I ≤ R) (hB : B ≤ Fintype.card I) (hL : 0 < L)
    (hQ : (Fintype.card I:ℝ)^2*Q*((R^1000:ℕ):ℝ)^2 ≤ L)
    (hβ : ∀ i, |β i| ≤ 1)
    (hcost : SqTrCost k N ≤ (R:ℝ)^10) (he : ε ≤ 1/4) (hh : h ≤ 2*a)
    (hD : (R:ℝ)^502 ≤ D)
    (hφ : ∀ t ∈ q.sample.law.good, ∑ j, (q.coeff t j)^2 ≤ 1/(R:ℝ)^960)
    (hz : ∀ i : S, mask (X i) → |(z i:ℝ)| * ((R^1000:ℕ):ℝ)^2 ≤ L)
    (hv : SqCgFactors rel V draw) (hw : SqMdWeighted mask X S V p h)
    (hp : p ≤ R^1006)
    (hphase : ∀ t ∈ q.sample.law.good, ∃ c : UnitAddCircle, p • c = 0 ∧
      ‖c + q.gradePhase E v g t‖ ≤ 2/(R:ℝ)^470 ∧
      ∀ i : S, mask (X i) →
        ‖(q.part t).Y (SqAnForm letter e g (SqAnWord (draw (X i))) (z i) 1) - c‖ ≤
          SqCgError R + SqCgError R) :
    SqAmRep (SqAmCharged b) S h (0,(p:ℤ)) := by
  obtain ⟨x,hx⟩ := SqCgCombination_exists hw hsize.amp hq.accurate
    (SqCgSize_trim hsize hcost) hv
  have hd := SqCgGradeCenter hl hsize hα hsc htg hB hL hQ hβ hz hx
  have ht : ∀ t ∈ q.sample.law.good,
      ‖q.sample.theta t (SqTgRounded E v ((p:ℤ) • g)) -
        (↑(∑ i, x i * q.sample.lift t i) : UnitAddCircle)‖ ≤ 1/32 := by
    intro t ht
    obtain ⟨c,hc,hn,hy⟩ := hphase t ht
    exact SqCgShift hq hl hsize hα hsc htg hI (hB.trans hI) hx ht (hφ t ht) hc hn hy
  have rep := SqCgValid_rep hq he hh hD (SqTrTargets_round (SqCgTargets_grade g Z hp))
    hx.bound hd ht
  rw [map_zsmul,map_zsmul,hl.phys_grade,hl.grade_one,smul_zero,zsmul_eq_mul,Int.cast_id,
    mul_one] at rep
  exact rep

end
end





section
open Finset
open scoped Classical

section

variable {W : Type} {A I J K Γ Ω : Type*} [Fintype A] [Fintype I] [Fintype K]
    [AddCommGroup Γ] {rel : J → A → ℤ}
    {s L : ℝ} {β : A → ℝ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {M R r B h p k N P a d C : ℕ} {v : Fin r → SqAnSpace rel}
    {α F D ε B₁ : ℝ} {X : W → Ω} {U S : Finset W} {param : SqTgParams}
    {draw : Ω → I → SqMdDraw A B} {z : W → ℤ} {b : W → ℤ} {n : Fin r → W → ℤ}
    {q : SqTrFamily Γ (SqAnKer rel) S r} {Z : Finset Γ} {mask : Ω → Prop}
    {Q : ℕ} {B' : Type*} [AddCommGroup B'] [Module ℝ B'] {V : Ω → B'}
    {Λ : Type} [AddCommGroup Λ] {J₀ : Type*} [Fintype J₀] [DecidableEq J₀]
    {j₀ : J₀} {p₀ i y H₀ : ℕ} {u : ℝ} {G : Finset UnitAddCircle}
    {level : Ω → J₀} {idx : J₀ → ℕ} {lbl : J₀ → Ω → ℤ}
    {row : Ω → Λ} {μ : Λ →+ ℤ} {Y : J₀ → W → ℕ}
    {ζ : q.sample.law.ι → UnitAddCircle} {η : q.sample.law.ι → ℝ}
    {f : q.sample.law.ι → Λ →+ UnitAddCircle} {Δ A₀ m : ℝ}

theorem SqCgPost (hq : q.Valid E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) v n
      (SqTrMainEval E s) b π grade g κ a h k N P (R^998) B₁ D ε
      (SqTrTargets E v g (R^998) (SqCgTargets g R Z)))
    (hl : SqTrLattice rel ((Q:ℝ) • β) letter e g E s L π grade M)
    (hsize : SqCgSize R h S.card F) (hα : α ≤ 1) (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) U S n v)
    (hI : Fintype.card I ≤ R) (hB : B ≤ Fintype.card I) (hL : 0 < L)
    (hQ : (Fintype.card I:ℝ)^2*Q*((R^1000:ℕ):ℝ)^2 ≤ L)
    (hβ : ∀ i, |β i| ≤ 1)
    (hcost : SqTrCost k N ≤ (R:ℝ)^10) (he : ε ≤ 1/4) (hh : h ≤ 2*a)
    (hD : (R:ℝ)^502 ≤ D)
    (hφ : ∀ t ∈ q.sample.law.good, ∑ j, (q.coeff t j)^2 ≤ 1/(R:ℝ)^960)
    (hz : ∀ w ∈ S, i < idx (level (X w)) → |(z w:ℝ)| * ((R^1000:ℕ):ℝ)^2 ≤ L)
    (hv : SqCgFactors rel V draw) (hnc : SqTrNoCharge b S h)
    (hr : SqMdReadout q.sample.law f μ R H₀ u p₀ ζ η)
    (hx : SqMdChosen q.sample.law (q.gradePhase E v g) (fun t => SqMdInitial α (R^1000) i idx j₀ • ζ t)
      R i level idx X S lbl (SqMdRatio α (R^1000) idx) Y j₀ G y)
    (halt : SqMdCases α Δ A₀ F R i level idx X S lbl (SqMdRatio α (R^1000) idx)
      j₀ G y V m h (SqCgOrder G.card y))
    (hm : ∀ w ∈ S, i < idx (level (X w)) →
      μ (row (X w)) = (SqMdInitial α (R^1000) i idx (level (X w)):ℤ)*lbl (level (X w)) (X w))
    (hsmall : ∀ w ∈ S, i < idx (level (X w)) →
      |(μ (row (X w)):ℝ)| * (sqMMaxError R H₀ * u) ≤ SqCgError R)
    (hgrid : ∀ t ∈ q.sample.law.good, ∀ w ∈ S, i < idx (level (X w)) →
      ‖(q.part t).Y (SqAnForm letter e g (SqAnWord (draw (X w))) (z w) 1) -
        f t (row (X w))‖ ≤ SqCgError R) :
    sqMJumpTop α (R^1000) < SqCgOrder G.card y ∧ m < F*((R^1000:ℕ):ℝ) := by
  rcases halt.cases with hsmallList|⟨_,hw⟩
  · exact hsmallList
  have hp := (Nat.le_of_dvd (SqCgPos hx.actual.group)
    (SqCgOrder_dvd (a:=y) (SqCgPos hx.actual.group))).trans hx.actual.cap
  have rep := SqCgWeighted_rep hq hl hsize hα hsc htg hI hB hL hQ hβ hcost he hh hD hφ
    (mask:=SqMdMask level lbl (SqMdRatio α (R^1000) idx) j₀
      (SqMdLater S (level ∘ X) idx i R) G.card y)
    (fun w hmask => hz w w.property (SqMdLater_mem.mp hmask.1).1) hv hw hp
  have hrep : SqAmRep (SqAmCharged b) S h (0,(SqCgOrder G.card y:ℤ)) := by
    apply rep
    intro t ht
    refine ⟨_,SqCgOrder_kills hx.actual.group y (hx.actual.mem t ht),hx.actual.near t ht,?_⟩
    intro w hmask
    have hg := hgrid t ht w w.property (SqMdLater_mem.mp hmask.1).1
    have hc := SqCgReadClose hr hx hm hsmall ht w.property hmask
    exact (norm_sub_le_norm_sub_add_norm_sub _ (f t (row (X w))) _).trans (add_le_add hg hc)
  exact False.elim ((Int.natCast_ne_zero.mpr halt.isolate.prime.ne_zero) (hnc _ hrep))

end
end




section
open Finset
open scoped Classical

section

variable {A I J Γ : Type*} [Fintype A] [Fintype I] [AddCommGroup Γ]
    {rel : J → A → ℤ} {β : A → ℝ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {R t Q B r : ℕ}
    {D s L : ℝ} {v : Fin r → SqAnSpace rel} {z : ℤ}

lemma SqCgScalar_late (ht : 2 ≤ t) (hL : 0 < L)
    (hB : B ≤ Fintype.card I) (hQ : (Fintype.card I:ℝ)^2*Q*(t:ℝ)^2 ≤ L)
    (hβ : ∀ i, |β i| ≤ 1) (hz : |(z:ℝ)| * (t:ℝ)^2 ≤ L)
    (w : I → SqMdDraw A B) :
    |((z:ℝ)+SqAnDot (SqAnWord w) ((Q:ℝ) • β))/L| ≤ 1 := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have ht2 : (2:ℝ) ≤ (t:ℝ)^2 := ht'.trans (le_self_pow₀ (by linarith) (by decide))
  have hb : (Fintype.card I:ℝ)*B ≤ (Fintype.card I:ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hB) (by positivity)
  have he := (SqTgScalar_primary w (SqTgScalar_multiple Q hβ)).trans
    (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
  have hd := (mul_le_mul_of_nonneg_right he (sq_nonneg (t:ℝ))).trans hQ
  rw [abs_div,abs_of_pos hL,div_le_one hL]
  refine (abs_add_le _ _).trans ?_
  have h2 := add_le_add hz hd
  rw [← add_mul] at h2
  have hc := (mul_le_mul_of_nonneg_left ht2 (add_nonneg
    (abs_nonneg (z:ℝ)) (abs_nonneg (SqAnDot (SqAnWord w) ((Q:ℝ) • β))))).trans h2
  linarith only [hc]

lemma SqCgShort_word (x : SqAnSpace rel) (w : I → SqMdDraw A B) :
    |SqAnDot (SqAnWord w) (fun i => x.fst.val i)| ≤ (Fintype.card I:ℝ)*B*‖x‖ := by
  have ha (i : A) : ‖x.fst.val i‖ ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Real.norm_eq_abs,sq_abs]
    exact (single_le_sum (f:=fun i => (x.fst.val i)^2) (fun _ _ => sq_nonneg _)
      (mem_univ i)).trans (SqTgSpace_bounds x).1
  rw [← Real.norm_eq_abs]
  exact (SqAnDot_norm _ _ ha).trans
    (mul_le_mul_of_nonneg_right (SqAnWord_length w) (norm_nonneg _))

lemma SqCgShort_price (hR : 1100 ≤ R) (hr : r ≤ R)
    (hD : (R:ℝ)^505 ≤ D) :
    ((R:ℝ)^503+1)^2 + (r:ℝ)/4 ≤ D^2 := by
  have hh := SqCgLarge hR
  have h1 : (1:ℝ) ≤ R := by linarith
  have h2 : (R:ℝ) ≤ (R:ℝ)^503 := le_self_pow₀ h1 (by decide)
  have h3 : 2*((R:ℝ)^503+1) ≤ D := by
    have hc : (R:ℝ)^503*R ≤ (R:ℝ)^505 := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ h1 (by decide)
    linarith only [hh,h2,hc,hD,mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (R:ℝ)^503 by positivity)]
  have hx : (R:ℝ)^503+1 ≤ ((R:ℝ)^503+1)^2 :=
    le_self_pow₀ (by linarith only [hh,h2]) (by decide)
  have hs := pow_le_pow_left₀ (by positivity) h3 2
  rw [mul_pow] at hs
  linarith only [(Nat.cast_le.mpr hr : (r:ℝ) ≤ R),hh,h2,hx,hs]

theorem SqCgShort (hl : SqAnModel rel β letter e g E s L)
    (hR : 1100 ≤ R) (hr : r ≤ R) (hI : Fintype.card I ≤ R) (hB : B ≤ R)
    (hs : |s| ≤ (R:ℝ)^501) (hD : (R:ℝ)^505 ≤ D)
    {w : I → SqMdDraw A B} (hz : |((z:ℝ)+SqAnDot (SqAnWord w) β)/L| ≤ 1) :
    SqTrShort (SqTgAdj E v) D (SqTgRounded E v (SqAnForm letter e g (SqAnWord w) z 0)) := by
  apply SqTr_round_short _ (sq_nonneg _) (le_trans (by positivity) hD)
    (SqCgShort_price hR hr hD)
  intro x
  rw [hl,SqAnBaseMap_eval,Int.cast_zero,zero_mul,add_zero,← mul_pow]
  apply sq_le_sq.mpr
  rw [abs_of_nonneg (by positivity : 0 ≤ ((R:ℝ)^503+1)*‖x‖)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  apply add_le_add
  · have hh := mul_le_mul hs (SqCgShort_word x w) (abs_nonneg _) (by positivity)
    refine hh.trans ?_
    have he : (R:ℝ)^503 = (R:ℝ)^501*(R*R) := by
      rw [← pow_two,← pow_add]
    rw [he,mul_assoc ((R:ℝ)^501) ((R:ℝ)*R)]
    gcongr
  · exact mul_le_mul hz (SqTgSpace_bounds x).2.1 (abs_nonneg _) zero_le_one

end
end




section
open Finset
open scoped Classical

section

variable {W : Type} {A I J K Γ Ω : Type*} [Fintype A] [Fintype I] [Fintype K]
    [AddCommGroup Γ] {rel : J → A → ℤ}
    {s L : ℝ} {β : A → ℝ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {M R r B h p k N P a d C : ℕ} {v : Fin r → SqAnSpace rel}
    {α F D ε B₁ : ℝ} {X : W → Ω} {U S : Finset W} {param : SqTgParams}
    {draw : Ω → I → SqMdDraw A B} {z : W → ℤ} {b : W → ℤ} {n : Fin r → W → ℤ}
    {q : SqTrFamily Γ (SqAnKer rel) S r} {Z : Finset Γ} {mask : Ω → Prop}
    {Q : ℕ} {l : ℤ} {w : I → SqMdDraw A B}

lemma SqCgDeepEstimate (hq : q.Valid E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) v n
      (SqTrMainEval E s) b π grade g κ a h k N P (R^998) B₁ D ε
      (SqTrTargets E v g (R^998) (SqCgTargets g R Z)))
    (hl : SqTrLattice rel β letter e g E s L π grade M)
    (hR : 1100 ≤ R) (hr : r ≤ R) (hI : Fintype.card I ≤ R) (hB : B ≤ R)
    {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good)
    (hφ : ∑ j, (q.coeff t j)^2 ≤ 1/(R:ℝ)^960)
    (hraw : ‖(q.part t).Y (SqAnForm letter e g (SqAnWord w) l 0)‖ ≤
      SqCgError R + SqCgError R) :
    ‖q.sample.theta t (SqTgRounded E v (SqAnForm letter e g (SqAnWord w) l 0))‖ ≤ 1/16 := by
  let u := SqAnForm letter e g (SqAnWord w) l 0
  have hp := hq.parts t ht
  have hh : 0 < R := by omega
  have ht' := (SqTr_mod_le _).trans ((SqTrResid_round (A:=E) (v:=v) (SqTgWeighted_eta hh hp.tags)
    u).trans (SqCgRoundRate hR hr))
  have hm : ‖(SqTrMainEval E s (q.part t).phi u:UnitAddCircle)‖ ≤ 1/1100 := by
    apply (SqTr_mod_le _).trans
    unfold u
    rw [SqTrMainEval_form hl.model hl.mainScale,SqAnWord_eval]
    exact (SqMdWord_abs hh hI hB hφ w).trans (SqCgInvPower hR (by decide : 1 ≤ 470))
  have hg : grade u = 0 := hl.grade_form _ _ _
  have he := hp.eq (SqTgRounded E v u)
  change q.sample.theta t _ = (q.part t).Y u + grade u • ((q.part t).tau:UnitAddCircle) +
    (SqTrMainEval E s (q.part t).phi u:UnitAddCircle) +
      (SqTrResid E v (q.part t).eta (SqTgRounded E v u):UnitAddCircle) at he
  rw [hg,zero_smul,add_zero] at he
  change ‖q.sample.theta t (SqTgRounded E v u)‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hraw hm)) ht').trans ?_)
  unfold SqCgError
  linarith only [SqCgInvPower hR (by decide : 1 ≤ 1100)]

lemma SqCgTwoPow {m n : ℕ} (hm : 1100 ≤ m) (hn : n ≠ 0) : 2 ≤ m^n :=
  le_trans (by omega : 2 ≤ m) (Nat.le_self_pow hn m)

theorem SqCgDeepRep (hq : q.Valid E (SqAnRows letter e g (SqAnWord ∘ draw ∘ X) z) v n
      (SqTrMainEval E s) b π grade g κ a h k N P (R^998) B₁ D ε
      (SqTrTargets E v g (R^998) (SqCgTargets g R Z)))
    (hl : SqTrLattice rel ((Q:ℝ) • β) letter e g E s L π grade M)
    (hR : 1100 ≤ R) (hr : r ≤ R)
    (hI : Fintype.card I ≤ R) (hB : B ≤ Fintype.card I) (hL : 0 < L)
    (hQ : (Fintype.card I:ℝ)^2*Q*((R^1000:ℕ):ℝ)^2 ≤ L)
    (hβ : ∀ i, |β i| ≤ 1) (hs : |s| ≤ (R:ℝ)^501)
    (he : ε ≤ 1/4) (hD : (R:ℝ)^505 ≤ D)
    (hφ : ∀ t ∈ q.sample.law.good, ∑ j, (q.coeff t j)^2 ≤ 1/(R:ℝ)^960)
    (hz : |(l:ℝ)| * ((R^1000:ℕ):ℝ)^2 ≤ L)
    (hz' : SqAnForm letter e g (SqAnWord w) l 0 ∈ Z)
    (hraw : ∀ t ∈ q.sample.law.good, ‖(q.part t).Y (SqAnForm letter e g (SqAnWord w) l 0)‖ ≤
      SqCgError R + SqCgError R) :
    SqAmRep (SqAmCharged b) S h (π (SqAnForm letter e g (SqAnWord w) l 0),0) := by
  have ht : 2 ≤ R^1000 := SqCgTwoPow hR (by decide)
  have hc := SqCgScalar_late ht hL hB hQ hβ hz w
  have hd := SqCgShort (v:=v) hl.model hR hr hI (hB.trans hI) hs hD hc
  by_contra hn
  have htarget := hq.target (SqCgTargets_more g R hz') (by rwa [hl.grade_form]) hd
  refine q.sample.law.moment_ne_zero (by linarith only [hq.accurate.mass,he]) _ ?_ htarget
  intro t ht
  exact SqCgDeepEstimate hq hl hR hr hI (hB.trans hI) ht (hφ t ht) (hraw t ht)

end
end


section
open Finset

open scoped Classical BigOperators

variable {W A E : Type} [Fintype W] [DecidableEq W] [AddCommGroup E] [Module ℝ E]
    {T : SqAnTower} {R j m k h : ℕ} {α D U F ε : ℝ} {S I I₀ : Finset W}

noncomputable def SqAnTower.masks (T : SqAnTower) (j m k : ℕ) {q B : ℕ}
    (ρ : A → ℤ) (v : A → E) (x : W → T.Sample A q B j) (I : Finset W) :=
  SqMdMasks (fun w : T.Sample A q B j => w.2) (T.localLabel j m ρ)
    (T.weight j) (fun w => SqMdEval v w.1.1) (T.t^k) x I

theorem SqAnTower.Root.list (hr : T.Root α R)
    {ρ : A → ℤ} {v : A → E} {x : W → T.Sample A (SqMdQ α (R^1000)) (SqMdB α (R^1000)) j}
    (hs : SqMdDecisionScale α D U 2 R h k) (ha : 0 < α) (ha' : α ≤ 1) (hu : 100 ≤ U)
    (hf : 1 ≤ F) (hc : 10^10*D*U ≤ F^2) (hn : (Fintype.card W:ℝ) ≤ D*(T.t:ℝ)^2)
    (he : T.Test j m k (T.t^10000) α D U 4 F ρ v x)
    (ht : (I₀.card:ℝ) = T.t ∨ (I₀.card:ℝ) = F*T.t) (hh : 0 < h)
    (hret : 99*(I₀.card:ℝ)/100 ≤ h*S.card)
    (hm : ∀ M ∈ T.masks j m k ρ v x I₀,
      |(h:ℝ)*(I ∩ M).card-(I₀ ∩ M).card| ≤ ε*I₀.card)
    (hi : S ⊆ I) (hi' : I ⊆ I₀) (hε : ε ≤ 1/1000) :
    SqMdList α D U 2 F R h k (fun w : T.Sample A (SqMdQ α (R^1000))
      (SqMdB α (R^1000)) j => w.2) (T.index j) x I₀ S (T.localLabel j m ρ)
      (fun w => SqMdEval v w.1.1) (fun w => w.1.1) := by
  rw [hr.time] at hn ht
  refine ⟨hs,ha,ha',hu,hf,hc,T.index_injective j,?_,?_,hn,Fintype.card_fin _,ht,
    hh,hret,⟨I,T.masks j m k ρ v x I₀,ε,hm,hi,hi',?_,hε⟩,?_⟩
  · rw [hr.card]
    exact Nat.le_mul_of_pos_left _ (by decide)
  · rw [hr.levels]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · unfold SqAnTower.masks
    rw [hr.weight,hr.time]
  unfold SqAnTower.Test at he
  rw [hr.weight,hr.time] at he
  rw [Fintype.card_fin]
  exact he

end




section

def SqTrPriceExp (k E : ℕ) : ℕ := 2+1000*E + ((5+k + 1000*(152+E) + 2)*k)

def SqTrLength (p R : ℕ) : ℕ := 1000*((Nat.log 2 R+1)*(p+10000))

def SqTrSteps (p R : ℕ) : ℕ := (SqTrLength p R + 1)^2

variable {R N k d M p E : ℕ}

lemma SqTrFactor_le (hr : 2 ≤ R) (hn : N ≤ R) (k : ℕ) : SqTrFactor k N ≤ R^(5+k) := by
  calc
    _ ≤ 4*R*(4*R^k) := Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr _))
    _ = 2^4 * R * R^k := by ring
    _ ≤ R^4 * R * R^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left hr _))
    _ = _ := by rw [← pow_succ,← pow_add]

lemma SqTr_side_le (hr : 2 ≤ R) (hn : N ≤ R) (k E : ℕ) :
    SqTrFactor k N * (R^1000)^(152+E) + 1 + N + 1 ≤ R^(5+k + 1000*(152+E) + 2) := by
  let l := 5+k + 1000*(152+E)
  have he : SqTrFactor k N * (R^1000)^(152+E) ≤ R^l := by
    unfold l
    conv_rhs => rw [pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (SqTrFactor_le hr hn k)
  have hr' : R ≤ R^l := by
    have hh := Nat.pow_le_pow_right (by omega : 0 < R) (by unfold l; omega : 1 ≤ l)
    simpa using hh
  calc
    _ ≤ R^l * 4 := by omega
    _ ≤ R^l * R^2 := Nat.mul_le_mul_left _ (by simpa using Nat.pow_le_pow_left hr 2)
    _ = _ := (pow_add R l 2).symm

lemma SqTr_price_le (hr : 2 ≤ R) (hn : N ≤ R) (k E : ℕ) :
    SqTrPrice k N (4*(R^1000)^E) ((R^1000)^(152+E)) ≤ R^SqTrPriceExp k E := by
  rw [SqTrPrice]
  conv_rhs => rw [SqTrPriceExp,pow_add,pow_mul R _ k,pow_add R 2,pow_mul R 1000]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left hr 2))
    (Nat.pow_le_pow_left (SqTr_side_le hr hn k E) _)

lemma SqTr_growth_factor : (2:ℝ) ≤ (1001/1000:ℝ)^1000 := by
  have he := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/1000) 1000
  rw [show (1001/1000:ℝ) = 1+1/1000 by norm_num]
  exact le_trans (by norm_num) he

set_option maxRecDepth 16384 in
lemma SqTr_growth (hr : 2 ≤ R) (p : ℕ) :
    (R:ℝ)^p < (1001/1000:ℝ)^SqTrLength p R := by
  have hlt : (R:ℝ) < 2^(Nat.log 2 R + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  have hr' : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have aux (n : ℕ) (hn : p ≤ n) (hn' : n ≠ 0) :
      (R:ℝ)^p < (1001/1000:ℝ)^(1000*((Nat.log 2 R+1)*n)) := by
    calc
      _ ≤ (R:ℝ)^n := pow_le_pow_right₀ hr' hn
      _ < ((2:ℝ)^(Nat.log 2 R + 1))^n := pow_lt_pow_left₀ hlt (by positivity) hn'
      _ ≤ _ := by
        rw [pow_mul (1001/1000:ℝ),← pow_mul]
        exact pow_le_pow_left₀ (by norm_num) SqTr_growth_factor _
  exact aux (p+10000) (by omega) (by omega)

lemma SqTr_tail_price (hr : 2 ≤ R) (p : ℕ) :
    (R:ℝ)^p ≤ 1/(R:ℝ)^10000 * ((2:ℝ)^SqTrLength p R)^2 := by
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (R:ℝ) < 2^(Nat.log 2 R + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) R
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),← pow_add,← pow_mul]
  refine (pow_le_pow_left₀ hr'.le hlt.le (p+10000)).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by unfold SqTrLength; omega)

set_option maxRecDepth 16384 in
theorem SqTr_budget (hr : 2 ≤ R) (hN : N = SqTrSteps p R)
    (hc : SqTrPrice k N d M ≤ R^p) :
    SqTrBudget k N d M (1/(R:ℝ)^10000) := by
  have hc' : (SqTrPrice k N d M:ℝ) ≤ (R:ℝ)^p := by exact_mod_cast hc
  refine ⟨by positivity,SqTrLength p R,SqTrLength p R,?_,?_,
    hc'.trans_lt (SqTr_growth hr p),hc'.trans (SqTr_tail_price hr p)⟩
  · rw [hN,SqTrSteps,pow_two]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [hN,SqTrSteps,pow_two]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem SqTr_price_ok (hr : 2 ≤ R)
    (hN : N = SqTrSteps (SqTrPriceExp k (SqTgColorExp d E)) R) (hn : N ≤ R) :
    SqTrPriceOK (R^1000) d E k N (1/(R:ℝ)^10000) :=
  SqTr_budget hr hN (SqTr_price_le hr hn _ _)

end




section
open Filter

noncomputable def SqTrLogFactor (p : ℕ) : ℝ :=
  (2000*((p:ℝ)+10000)+1) / Real.log 2

noncomputable def SqTrRowFactor (k : ℕ) : ℝ :=
  (k:ℝ) * (6*(4*2^k)+1)

lemma SqTr_steps_pos (p R : ℕ) : 1 ≤ SqTrSteps p R := by
  unfold SqTrSteps
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

lemma SqTr_steps_log {R : ℕ} (hR : 2 ≤ R) (p : ℕ) :
    (SqTrSteps p R:ℝ) ≤ (SqTrLogFactor p)^2 * (Real.log R)^2 := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (Nat.log 2 R:ℝ) * Real.log 2 ≤ Real.log R := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (show R ≠ 0 by omega))
  have hl := Real.log_le_log (by norm_num) hr
  rw [SqTrSteps,Nat.cast_pow,← mul_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  rw [SqTrLogFactor,div_mul_eq_mul_div,le_div_iff₀ h2,SqTrLength]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (p:ℝ)+10000),
    mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (p:ℝ)+10000),hl]

lemma SqTr_cost_steps (k p R : ℕ) :
    SqTrCost k (SqTrSteps p R) ≤ SqTrRowFactor k * SqTrSteps p R := by
  let N := SqTrSteps p R
  have hn : (1:ℝ) ≤ N := by exact_mod_cast SqTr_steps_pos p R
  rw [SqTrCost,SqTrFactor_cast,SqTrRowFactor,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change (2*(N:ℝ)+4)*(4*2^k)+1 ≤ (6*(4*2^k)+1)*N
  linarith only [hn,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 4*(2:ℝ)^k)]

lemma SqTr_cost_log {R : ℕ} (hR : 2 ≤ R) (k p : ℕ) :
    SqTrCost k (SqTrSteps p R) ≤
      SqTrRowFactor k * ((SqTrLogFactor p)^2 * (Real.log R)^2) :=
  (SqTr_cost_steps k p R).trans (mul_le_mul_of_nonneg_left (SqTr_steps_log hR p)
    (by unfold SqTrRowFactor; positivity))

theorem SqTr_steps_eventually (p : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ R : ℕ in atTop, c * SqTrSteps p R ≤ (R:ℝ) := by
  let b := c * (SqTrLogFactor p)^2
  have hb : 0 ≤ b := by unfold b; positivity
  have he := (Real.isLittleO_pow_log_id_atTop (n:=2)).bound
    (by positivity : 0 < 1 / (b+1))
  filter_upwards [eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually he] with R hr hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div,one_mul,
    le_div_iff₀ (by positivity)] at hh
  refine (mul_le_mul_of_nonneg_left (SqTr_steps_log hr p) hc).trans ?_
  rw [← mul_assoc]
  change b * (Real.log R)^2 ≤ (R:ℝ)
  linarith only [hh,sq_nonneg (Real.log R)]

theorem SqTr_cost_eventually (k p : ℕ) :
    ∀ᶠ R : ℕ in atTop, SqTrCost k (SqTrSteps p R) ≤ (R:ℝ) := by
  filter_upwards [SqTr_steps_eventually p
    (by unfold SqTrRowFactor; positivity : 0 ≤ SqTrRowFactor k)] with R h
  exact (SqTr_cost_steps k p R).trans h

end




section
open Filter

def SqTrCount (R d C k : ℕ) :=
  SqTrSteps (SqTrPriceExp k (SqTgColorExp d C)) R

noncomputable def SqTrSeedRadius (R d : ℕ) : ℝ := ((d:ℝ)+2)*(R:ℝ)^998
noncomputable def SqTrTestRadius (R : ℕ) : ℝ := (R:ℝ)^999 / 8
noncomputable def SqTrRho (R : ℕ) : ℝ := 1/(R:ℝ)^999
noncomputable def SqTrError (R : ℕ) : ℝ := 1/(R:ℝ)^10000

structure SqTrSized (R d C k : ℕ) : Prop where
  large : 2 ≤ R
  room : (SqTrCount R d C k:ℝ) * ((d:ℝ)+2) * 16 ≤ R
  cost : SqTrCost k (SqTrCount R d C k) ≤ (R:ℝ)

variable {R d C k r : ℕ}

theorem SqTr_sized (d C k : ℕ) : ∀ᶠ R : ℕ in atTop, SqTrSized R d C k := by
  let p := SqTrPriceExp k (SqTgColorExp d C)
  filter_upwards [eventually_ge_atTop 2,SqTr_cost_eventually k p,
    SqTr_steps_eventually p (by positivity : 0 ≤ ((d:ℝ)+2)*16)] with R hR hc he
  exact ⟨hR,by rw [mul_assoc,mul_comm]; exact he,hc⟩

lemma SqTrSized.large_real (h : SqTrSized R d C k) : (2:ℝ) ≤ R := by exact_mod_cast h.large

lemma SqTrSized.count (h : SqTrSized R d C k) : SqTrCount R d C k ≤ R := by
  have hn := Nat.cast_nonneg (α:=ℝ) (SqTrCount R d C k)
  exact_mod_cast (show (SqTrCount R d C k:ℝ) ≤ R by
    linarith only [h.room,hn,mul_nonneg hn (Nat.cast_nonneg (α:=ℝ) d)])

lemma SqTrSized.dim (h : SqTrSized R d C k) : ((d:ℝ)+2)*16 ≤ R := by
  have hn : (1:ℝ) ≤ SqTrCount R d C k := by
    exact_mod_cast SqTr_steps_pos (SqTrPriceExp k (SqTgColorExp d C)) R
  linarith only [h.room,mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (d:ℝ)+2)]

lemma SqTrSized.axes (h : SqTrSized R d C k) (hr : r ≤ d) : r ≤ R^998 := by
  have hd : d ≤ R := by
    exact_mod_cast (show (d:ℝ) ≤ R by linarith [h.dim,Nat.cast_nonneg (α:=ℝ) d])
  refine hr.trans (hd.trans ?_)
  have hp := h.large
  simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 1 ≤ 998)

set_option maxRecDepth 16384 in
lemma SqTrSized.seed (h : SqTrSized R d C k) (hr : r ≤ d) :
    (((R^494:ℕ):ℝ)^2 * ((R:ℝ)^504)^2 + (r:ℝ)/4 ≤ (SqTrSeedRadius R d)^2) ∧
    ((r:ℝ)*((R^998:ℕ):ℝ)^2 ≤ (SqTrSeedRadius R d)^2) := by
  have hk : 1 ≤ ((R:ℝ)^998)^2 :=
    one_le_pow₀ (one_le_pow₀ (by linarith [h.large_real]))
  have hr' : (r:ℝ) ≤ d := by exact_mod_cast hr
  have hd := Nat.cast_nonneg (α:=ℝ) d
  have he : (r:ℝ)+1 ≤ ((d:ℝ)+2)^2 := by nlinarith
  have hh := mul_le_mul_of_nonneg_right he (sq_nonneg ((R:ℝ)^998))
  rw [SqTrSeedRadius,mul_pow,Nat.cast_pow,Nat.cast_pow,← mul_pow,← pow_add]
  change ((R:ℝ)^998)^2 + (r:ℝ)/4 ≤ _ ∧ _
  constructor <;> linarith only [hh,hk,mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) r),
    Nat.cast_nonneg (α:=ℝ) r]

lemma SqTrSized.packet (h : SqTrSized R d C k) :
    (SqTrCount R d C k:ℝ) * SqTrSeedRadius R d ≤ (R:ℝ)^999 / 16 := by
  rw [SqTrSeedRadius,show (R:ℝ)^999 = R*(R:ℝ)^998 by rw [pow_succ' (R:ℝ) 998]]
  linarith only [mul_le_mul_of_nonneg_right h.room (by positivity : 0 ≤ (R:ℝ)^998)]

lemma SqTrSized.grade (h : SqTrSized R d C k) (hr : r ≤ d) :
    ((R^998:ℕ):ℝ) * (r+1:ℝ) ≤ SqTrTestRadius R := by
  have hr' : (r:ℝ) ≤ d := by exact_mod_cast hr
  have he : ((r:ℝ)+1)*8 ≤ R := by linarith [h.dim,Nat.cast_nonneg (α:=ℝ) d]
  rw [SqTrTestRadius,Nat.cast_pow,show (R:ℝ)^999 = R*(R:ℝ)^998 by rw [pow_succ' (R:ℝ) 998]]
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (R:ℝ)^998)]

theorem SqTrSized.bounds (h : SqTrSized R d C k) (hr : r ≤ d) :
    SqTrBounds (R^1000) d C k (SqTrCount R d C k) (R^494) (R^998) r
      ((R:ℝ)^504) (SqTrSeedRadius R d) (SqTrTestRadius R) (SqTrRho R) (SqTrError R) := by
  have hr1 : (1:ℝ) ≤ R := by linarith [h.large_real]
  have hr0 : (0:ℝ) < R := by linarith
  have hr' := h.large
  refine ⟨?_,?_,h.axes hr,by unfold SqTrSeedRadius; positivity,(h.seed hr).1,(h.seed hr).2,
    ?_,?_,SqTr_price_ok h.large rfl h.count⟩
  · have hh := Nat.pow_le_pow_right (by omega : 0 < R) (by decide : 1 ≤ 494)
    simpa only [pow_one] using (show 2 ≤ R^1 by simpa using hr').trans hh
  · have hh : 0 < R := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · rw [Nat.cast_pow,← pow_mul]
    exact h.packet.trans ((div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 16)).trans
      (pow_le_pow_right₀ hr1 (by decide)))
  · rw [SqTrTestRadius,SqTrRho,show 1/(4*(1/(R:ℝ)^999)) = (R:ℝ)^999 / 4 by field_simp]
    linarith only [h.packet]

end






section
open Finset
open scoped Classical RealInnerProductSpace

variable {ι J I Γ : Type*} [Fintype ι] [AddCommGroup Γ]
    {R : J → ι → ℤ} {s L : ℝ} {b : ι → ℝ} {a : ι → Γ} {e g : Γ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {M : ℕ}
    {r k m c n : ℕ} {S : Finset I} {w : I → ι → ℤ} {z : I → ℤ}
    {v : Fin r → SqAnSpace R} {l : Fin r → I → ℤ} {ρ δ C : ℝ}

noncomputable def SqTrSide (R : J → ι → ℤ) (r : ℕ) :
    SqTgDual (SqAnSpace R) r →ₗ[ℝ] ((Fin 2 → ℝ) × (Fin r → ℝ)) where
  toFun p := (fun j => p.fst.snd j,fun j => p.snd j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma SqTrSide_zero {p : SqTgDual (SqAnSpace R) r} (h : p ∈ LinearMap.ker (SqTrSide R r)) :
    p.fst.snd = 0 ∧ p.snd = 0 := by
  have he := LinearMap.mem_ker.mp h
  exact ⟨congrArg (fun x => WithLp.toLp 2 x.1) he,congrArg (fun x => WithLp.toLp 2 x.2) he⟩

lemma SqTrSide_inner {p q : SqTgDual (SqAnSpace R) r}
    (h : p ∈ LinearMap.ker (SqTrSide R r)) :
    ⟪p,q⟫ = ⟪p.fst.fst,q.fst.fst⟫ := by
  change ⟪p.fst.fst,q.fst.fst⟫ + ⟪p.fst.snd,q.fst.snd⟫ + ⟪p.snd,q.snd⟫ = _
  rw [(SqTrSide_zero h).1,(SqTrSide_zero h).2,inner_zero_left,inner_zero_left,add_zero,add_zero]

lemma SqTrSide_orthonormal {p : Fin m → SqTgDual (SqAnSpace R) r}
    (hp : Orthonormal ℝ p) (h : ∀ j, p j ∈ LinearMap.ker (SqTrSide R r)) :
    Orthonormal ℝ (fun j => (p j).fst.fst) := by
  refine ⟨fun i => ?_,fun i j hij => (SqTrSide_inner (q := p j) (h i)).symm.trans (hp.2 hij)⟩
  have he := SqTrSide_inner (q := p i) (h i)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hp.1 i] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp he.symm

lemma SqTrSide_eval (ha : SqAnModel R b a e g A s L)
    {p : SqTgDual (SqAnSpace R) r} (hp : p ∈ LinearMap.ker (SqTrSide R r)) (i : I) :
    SqTgAdj A v p (SqTgRows (SqAnRows a e g w z) l i) =
      s*SqAnDot (w i) (fun j => p.fst.fst.val j) := by
  rw [SqTgAdj_row, SqAnModel_row ha,(SqTrSide_zero hp).1,(SqTrSide_zero hp).2]
  simp


def SqTrNoBox (R : J → ι → ℤ) (w : I → ι → ℤ) (s δ : ℝ) (n m : ℕ) : Prop :=
  ∀ x : Fin m → SqAnKer R, Orthonormal ℝ x → ∀ T : Finset I, n ≤ T.card →
    (∀ i ∈ T, ∀ j, |s*SqAnDot (w i) (fun l => (x j).val l)| ≤ δ) → False

omit [Fintype ι] in
lemma SqTr_trim_frame (y : Fin m → I → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hy : ∀ j, ρ * ∑ i ∈ S, |y j i| ≤ C)
    (hs : (n:ℝ)*(ρ*δ) + m*C ≤ S.card*(ρ*δ)) :
    ∃ T ⊆ S, n ≤ T.card ∧ ∀ i ∈ T, ∀ j, |y j i| ≤ δ := by
  let T := S.filter fun i => ∀ j, |y j i| ≤ δ
  have ht : T ⊆ S := filter_subset _ _
  refine ⟨T,ht,?_,fun i hi => (mem_filter.mp hi).2⟩
  have hbad (i : I) (hi : i ∈ S \ T) : δ ≤ ∑ j, |y j i| := by
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    have hh : ¬ ∀ j, |y j i| ≤ δ := fun h => hni (mem_filter.mpr ⟨hi,h⟩)
    obtain ⟨j,hj⟩ := not_forall.mp hh
    exact (le_of_not_ge hj).trans
      (single_le_sum (f := fun j => |y j i|) (fun _ _ => abs_nonneg _) (mem_univ j))
  have hb : ((S.card:ℝ) - T.card) * (ρ*δ) ≤ m*C := by
    rw [← Nat.cast_sub (card_le_card ht), ← card_sdiff_of_subset ht, mul_left_comm,
      ← nsmul_eq_mul, ← sum_const]
    refine (mul_le_mul_of_nonneg_left ((sum_le_sum hbad).trans
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ =>
        sum_nonneg fun _ _ => abs_nonneg _))) hρ.le).trans ?_
    rw [sum_comm,mul_sum]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := univ) (fun j _ => hy j)
  exact_mod_cast le_of_mul_le_mul_right
    (by linarith only [hs,hb] : (n:ℝ)*(ρ*δ) ≤ T.card*(ρ*δ)) (mul_pos hρ hδ)

theorem SqTr_no_frame (ha : SqAnModel R b a e g A s L)
    (hb : SqTrNoBox R w s δ n m) (hc : 0 < c) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hs : (n:ℝ)*(ρ*c*δ) + m*C ≤ S.card*(ρ*c*δ)) :
    ¬ SqCvFrame ((SqCvAllEval (fun i : S => SqTgRows (SqAnRows a e g w z) l i)).comp
      (SqTgAdj A v)) c ρ C (LinearMap.ker (SqTrSide R r)) m := by
  rintro ⟨p,hp,hker,ht⟩
  let y (j : Fin m) (i : I) := s*SqAnDot (w i) (fun u => (p j).fst.fst.val u)
  have hy (j : Fin m) : ρ*c * ∑ i ∈ S, |y j i| ≤ C := by
    rw [mul_assoc, ← sum_attach S]
    have he := ht j
    change ρ*((c:ℝ)*∑ i : S, |SqTgAdj A v (p j) (SqTgRows (SqAnRows a e g w z) l i)|)
      ≤ C at he
    simpa only [SqTrSide_eval ha (hker j),univ_eq_attach,y] using he
  obtain ⟨T,_,hn,hw⟩ := SqTr_trim_frame y (by positivity) hδ hy hs
  exact hb _ (SqTrSide_orthonormal hp hker) T hn hw

theorem SqTr_polar_tests (ha : SqAnModel R b a e g A s L) (hs : s ≠ 0) (hL : L ≠ 0)
    {Q : ℕ} {rel : J → ℤ} (hr : SqAnRelations R rel Q a e)
    (hu : SqCvGroupRound (fun i : S => SqTgRows (SqAnRows a e g w z) l i) c)
    (hb : SqTrNoBox R w s δ n m) (hc : 0 < c) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hsize : (n:ℝ)*(ρ*c*δ) + m*(((k+1:ℕ):ℝ)*2^k) ≤ S.card*(ρ*c*δ))
    (hk : m+(2+r) ≤ k+1) (v : Fin r → SqAnSpace R) :
    ∃ j ≤ k, ∃ ν : Fin j → SqTgDual (SqAnSpace R) r,
      SqCvFiniteTests (fun i : S => SqTgRows (SqAnRows a e g w z) l i)
        (SqTgAdj A v) c k ρ ν := by
  have hf := ((SqCvAn_full (SqAnModel_dual ha hs hL) hr w z).adjusted l v).reindex
    (fun i : S => i.val)
  exact hu.tests hf hc hρ (SqTrSide R r) (m := m)
    (by simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin] using hk)
    (SqTr_no_frame ha hb hc hρ hδ hsize)

end





section
open Finset
open scoped BigOperators

variable {ι J I Γ K : Type*} [Fintype ι] [Fintype K] [AddCommGroup Γ]
    {rel : J → ι → ℤ} {s L : ℝ} {β : ι → ℝ} {α : ι → Γ} {e g : Γ}
    {A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {M R T r a h k d C : ℕ} {v : Fin r → SqAnSpace rel} {l : Fin r → I → ℤ}
    {S : Finset I} {w : I → ι → ℤ} {z : I → ℤ} {b : I → ℤ} {Z : Finset Γ}

structure SqTrResult (q : SqTrFamily Γ (SqAnKer rel) S r)
    (A : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)) (α : ι → Γ) (e g : Γ)
    (v : Fin r → SqAnSpace rel) (l : Fin r → I → ℤ) (w : I → ι → ℤ) (z : I → ℤ)
    (b : I → ℤ) (π grade : Γ →+ ℤ) (κ : K → Γ)
    (M R T a h k d C : ℕ) (s L : ℝ) (Z : Finset Γ) : Prop where
  valid : q.Valid A (SqAnRows α e g w z) v l (SqTrMainEval A s) b π grade g κ a h k
    (SqTrCount R d C k) (R^494) (R^998) ((R:ℝ)^4) (SqTrTestRadius R) (SqTrError R)
    (SqTrTargets A v g (R^998) Z)
  good : 3/4 ≤ q.sample.law.prob q.sample.law.good
  flat : ∀ j : ℤ, j ≠ 0 → |j| ≤ ((R^998:ℕ):ℤ) →
    q.sample.law.moment (fun t => j • q.gradePhase A v g t) = 0
  energy : ∀ t ∈ q.sample.law.good,
    ∑ i ∈ S, ‖q.sample.theta t (SqTgRows (SqAnRows α e g w z) l i)‖ ≤
      SqTrRowFactor k * ((SqTrLogFactor (SqTrPriceExp k (SqTgColorExp d C)))^2 *
        (Real.log R)^2)
  genuine : ∀ t ∈ q.sample.law.good,
    ∃ (ξ : SqTrMain κ g e →+ UnitAddCircle) (c : ℝ),
      |c| = ‖(q.part t).Y e‖ ∧
        ∀ x, (q.part t).Y x = ξ (SqTrMainMap κ g e x) +
          (↑(c * SqTrScalarMap A L x) : UnitAddCircle)
  corrected : ∃ (f : q.sample.law.ι → Γ →+ UnitAddCircle) (err : q.sample.law.ι → ℝ),
    SqTrCorrected q f err κ e g A v π grade M R (R^998) T s L

lemma SqTr_error_le (hR : 2 ≤ R) : SqTrError R ≤ 1/4 := by
  have hr : (2:ℝ) ≤ R := by exact_mod_cast hR
  apply one_div_le_one_div_of_le (by norm_num)
  exact (show (4:ℝ) ≤ (R:ℝ)^2 by nlinarith).trans (pow_le_pow_right₀ (by linarith) (by decide))

theorem SqTr_result {q : SqTrFamily Γ (SqAnKer rel) S r}
    (hq : q.Valid A (SqAnRows α e g w z) v l (SqTrMainEval A s) b π grade g κ a h k
      (SqTrCount R d C k) (R^494) (R^998) ((R:ℝ)^4) (SqTrTestRadius R) (SqTrError R)
      (SqTrTargets A v g (R^998) Z))
    (hl : SqTrLattice rel β α e g A s L π grade M)
    (hk : ∀ j, π (κ j) = 0) (hM : 0 < M) (hT : 0 < T)
    (hs : SqTrSized R d C k) (hr : r ≤ d) (hd : Fintype.card K ≤ R^1000)
    (hz : SqTrNoCharge b S h) :
    SqTrResult q A α e g v l w z b π grade κ M R T a h k d C s L Z := by
  refine ⟨hq,?_,hq.flat hz hl.phys_grade hl.grade_one (SqTrGradeBase hl.model) (hs.grade hr),
    fun t ht => (hq.energy ht).trans (SqTr_cost_log hs.large _ _),
    fun t ht => ?_,hq.corrected hl hk hM hT hs.large rfl (by rw [abs_of_nonneg (by positivity)]) hd⟩
  · linarith only [hq.accurate.mass,SqTr_error_le hs.large]
  · exact SqTr_split (hq.parts t ht).vanishes (hq.parts t ht).axis
      (fun j => hl.scalar_zero hM (hk j)) hl.scalar_grade hl.scalar_unit

structure SqTrOperator (rel : J → ι → ℤ) (β : ι → ℝ) (rows : K → ι → ℤ)
    (offset : K → ℤ) (R : ℕ) : Prop where
  scalar : ∀ i, (offset i:ℝ) + SqAnDot (rows i) β = 0
  upper : ∀ x : SqAnKer rel,
    ∑ i, (SqAnDot (rows i) (fun j => x.val j))^2 ≤ ((R:ℝ)^4)^2 * ‖x‖^2
  inverse : ∀ x : SqAnKer rel,
    ‖x‖^2 ≤ ((R:ℝ)^4)^2 * ∑ i, (SqAnDot (rows i) (fun j => x.val j))^2
  square : Module.finrank ℝ (SqAnKer rel) = Fintype.card K
  dim : Fintype.card K ≤ R^1000

theorem SqTr_operator {rows : K → ι → ℤ} {offset : K → ℤ}
    (hl : SqTrLattice rel β α e g A s L π grade M)
    (hs : |s| ≤ (R:ℝ)^500) (ho : SqTrOperator rel β rows offset R) :
    SqTrKernels A (SqTrMainEval A s) π grade (SqTrKernelRows α e g rows offset)
      ((R:ℝ)^504) ((R:ℝ)^4) := by
  apply hl.kernels ho.scalar ho.upper ho.inverse ho.square
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at he
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg ((R:ℝ)^4))).trans_eq
    (by rw [← mul_pow,← pow_add])

end



section
open Finset
open scoped Classical

section

variable {R d C k n : ℕ}

lemma SqCgRadius (hR : 1100 ≤ R) (hn : n ≤ 505) :
    (R:ℝ)^n ≤ SqTrTestRadius R := by
  have hh := SqCgLarge hR
  rw [SqTrTestRadius,le_div_iff₀ (by norm_num)]
  refine (mul_le_mul_of_nonneg_left (by linarith : (8:ℝ) ≤ R)
    (show 0 ≤ (R:ℝ)^n by positivity)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by omega)

lemma SqCgCost (hs : SqTrSized R d C k) :
    SqTrCost k (SqTrCount R d C k) ≤ (R:ℝ)^10 :=
  hs.cost.trans (le_self_pow₀ (by linarith only [hs.large_real]) (by decide))

lemma SqCgMdB_le (α : ℝ) (t : ℕ) : SqMdB α t ≤ SqMdQ α t := by
  rw [SqMdB,Nat.ceil_le]
  by_cases he : SqMdQ α t = 0
  · rw [he,Nat.cast_zero,Real.zero_rpow (by norm_num : (1:ℝ)/100 ≠ 0)]
  have hh : (1:ℝ) ≤ SqMdQ α t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
  exact (Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1:ℝ)/100 ≤ 1)).trans
    (Real.rpow_one _).le

lemma SqCgTime {T : SqAnTower} (ht : T.t = R^1000) : R ≤ T.t := by
  have h (m : ℕ) (hm : m ≠ 0) : R ≤ R^m := Nat.le_self_pow hm R
  exact (h 1000 (by decide)).trans_eq ht.symm

variable {A J Γ K I : Type*} [Fintype A] [AddCommGroup Γ] {rel : J → A → ℤ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {e g : Γ}
    {π grade : Γ →+ ℤ} {κ : K → Γ} {r M H P : ℕ} {s L : ℝ}
    {v : Fin r → SqAnSpace rel} {q : SqTrFamily Γ (SqAnKer rel) I r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}

lemma SqCgCoeff (hc : SqTrCorrected q f err κ e g E v π grade M R H P s L) :
    ∀ t ∈ q.sample.law.good, ∑ i, (q.coeff t i)^2 ≤ 1/(R:ℝ)^960 := by
  intro t ht
  have hh := hc.coefficientEnergy ht
  rw [div_pow,one_pow,← pow_mul] at hh
  exact hh

end
end




section
open Finset
open scoped BigOperators Classical

variable {R r m h k d C : ℕ} {F X : ℝ}

lemma sqMCode_count (hc : SqCgSize R h m F) : (m:ℝ) ≤ (R:ℝ)^1001 := by
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hc.amp
  have he : F ≤ (R:ℝ) :=
    (le_mul_of_one_le_right (zero_le_one.trans hc.factor) (one_le_pow₀ hh)).trans hc.fixedBounds
  rw [pow_succ',←Nat.cast_pow]
  exact hc.upper.trans (mul_le_mul_of_nonneg_right he (by positivity))

lemma sqMCode_residual (hc : SqCgSize R h m F) {b : SqTgParams} {a : ℕ}
    (hs : SqTgScaleInput b (R^1000) a d C) (hr : r ≤ d) :
    (m:ℝ) * (SqTgSchedule b (R^1000) a d C).residual r ≤ ((R:ℝ)^1001)^2 := by
  have he : (SqTgSchedule b (R^1000) a d C).residual r ≤ (R:ℝ)^1001 := by
    refine (SqTgScale_residual hs hr).trans ?_
    have hl := SqCgLarge hc.large
    exact (Nat.cast_le.mpr hs.order).trans ((Nat.cast_pow _ _).le.trans
      (pow_le_pow_right₀ (by linarith) (by decide)))
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (sqMCode_count hc) (by positivity))

lemma sqMCode_price (hc : SqCgSize R h m F) :
    (R:ℝ)^6/2+(m:ℝ)*(1/(R:ℝ)^1100) ≤ (R:ℝ)^10 := by
  have hr := SqCgLarge hc.large
  have hr' : 1 ≤ (R:ℝ) := by linarith
  have he : (m:ℝ)*(1/(R:ℝ)^1100) ≤ 1 := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact (sqMCode_count hc).trans (pow_le_pow_right₀ hr' (by decide))
  linarith only [he,one_le_pow₀ hr' (n:=6),
    pow_le_pow_right₀ hr' (show 7 ≤ 10 by decide),
    show (3:ℝ)*R^6 ≤ (R:ℝ)^7 by
      rw [pow_succ' _ 6];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)]

lemma sqMCode_tag_bill (hc : SqCgSize R h m F)
    (hs : SqTrSized R d C k) (hr : r ≤ d) (hx : X ≤ 1/(R:ℝ)^1100) :
    SqTrCost k (SqTrCount R d C k) + r * (1/(1000*↑(R^998:ℕ):ℝ)*(R:ℝ)^1001) +
        m * (X + r*(1/(1000*↑(R^998:ℕ):ℝ)/2:ℝ)) ≤ (R:ℝ)^6/2 := by
  have hR := SqCgLarge hc.large
  have hr' : 1 ≤ (R:ℝ) := by linarith
  have hv : (r:ℝ) ≤ R := (Nat.cast_le.mpr hr).trans (by linarith only [hs.dim,Nat.cast_nonneg (α:=ℝ) d])
  let y : ℝ := 1/(1000*↑(R^998:ℕ):ℝ)
  have hy : 0 ≤ y := by unfold y; positivity
  have hb : (r:ℝ)*(y*R^1001) ≤ (R:ℝ)^4 := by
    rw [show (R:ℝ)^1001 = R^998*(R:ℝ)^3 by rw [←pow_add]]
    have hw : y*(R:ℝ)^998 ≤ 1 := by
      rw [show y = 1/(1000*(R:ℝ)^998) by simp [y],div_mul_eq_mul_div,
        div_le_iff₀ (by positivity),one_mul,one_mul]
      linarith only [pow_nonneg (show (0:ℝ) ≤ R by linarith) 998]
    rw [←mul_assoc y]
    exact (mul_le_mul hv (mul_le_of_le_one_left (by positivity) hw)
      (by positivity) (by positivity)).trans_eq (pow_succ' _ 3).symm
  have ht : (m:ℝ)*(r*(y/2)) ≤ (R:ℝ)^4 := by
    rw [mul_left_comm,mul_comm (m:ℝ)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : y/2 ≤ y)
      (sqMCode_count hc) (by positivity) hy) (Nat.cast_nonneg _)).trans hb
  have he : (m:ℝ)*X ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans ?_
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact (sqMCode_count hc).trans (pow_le_pow_right₀ hr' (by decide))
  change _ + (m:ℝ)*(X+r*(y/2)) ≤ _
  rw [mul_add (m:ℝ)]
  have hw : 10*(R:ℝ)^4 ≤ (R:ℝ)^6 := by
    rw [show (R:ℝ)^6 = R^2*(R:ℝ)^4 by rw [←pow_add]]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hR]) (by positivity)
  unfold y at *
  linarith only [hw,hs.cost,he,ht,hb,hr',le_self_pow₀ hr' (by decide : 4 ≠ 0)]

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {I K Γ Λ : Type} [AddCommGroup Γ] {M R H u r : ℕ}
    {s L : ℝ} {v : J → Γ} {e g : Γ}
    {D : I → J → ℤ} {W : SqAnSpace D →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ}
    {κ : K → Γ} {y : Fin r → SqAnSpace D}
    {q : SqTrFamily Γ (SqAnKer D) Λ r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    {a : q.sample.law.ι → SqTwQuot A →+ UnitAddCircle} {n : q.sample.law.ι → ℤ}

lemma sqMCode_scalar_map (h : SqTwKills A m ρ)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (hm : 0 < m) (w : J → ℤ) (z b : ℤ) :
    (m:ℝ)*SqTrScalarMap W L (SqAnForm v e g w z b) =
      (sqMCodeL h _ (sqMCodeMap h (T.ratio u T.V) (w,z)):ℝ) :=
  sqMCode_scalar hl hm w z b

lemma sqMCode_abs_bound (h : SqTwKills A m ρ)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (hm : 0 < m) (w : J → ℤ) (z b : ℤ)
    (hz : |(sqMCodeL h _ (sqMCodeMap h (T.ratio u T.V) (w,z)):ℝ)| ≤
      3*(T.R u:ℝ)/T.Q u*m) :
    |SqTrScalarMap W L (SqAnForm v e g w z b)| ≤ 3*(T.R u:ℝ)/T.Q u := by
  rw [← sqMCode_scalar_map h hl hm w z b,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    mul_comm] at hz
  exact le_of_mul_le_mul_right hz (by positivity)

lemma sqMCodeScale.charge_error (c : sqMCodeScale T m P R j)
    (hc : SqTrCorrected q f err κ e g W y π grade M R H (T.grid P u) s L)
    (hu : u < T.V) {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good)
    (x : Γ) (hx : |SqTrScalarMap W L x| ≤ 3*(T.R u:ℝ)/T.Q u) :
    ‖(q.part t).Y x - f t x‖ ≤ 1/(R:ℝ)^1100 := by
  rw [hc.split t ht,add_sub_cancel_left]
  refine (SqAnMod_norm _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul (hc.error t ht) hx (abs_nonneg _) (by positivity)).trans ?_
  rw [one_div,inv_mul_eq_div]
  exact T.grid_unit c.height c.time c.refineGrid hu

lemma sqMCodeRep.readout {h : SqTwKills A m ρ}
    (hr : sqMCodeRep T h P u v e g q.sample.law f a n)
    (c : sqMCodeScale T m P R j) (hm : 0 < m)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (hc : SqTrCorrected q f err κ e g W y π grade M R H (T.grid P u) s L)
    (hi : u ≤ i) (hv : i ≤ T.V) (hu : u < T.V)
    {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good) (w : J → ℤ) (z b : ℤ)
    (hz : |(sqMCodeL h _ (sqMCodeMap h (T.ratio u T.V) (w,(T.ratio u i:ℤ)*z)):ℝ)| ≤
      3*(T.R u:ℝ)/T.Q u*m) :
    ‖(q.part t).Y (SqAnForm v e g w ((T.ratio u i:ℤ)*z) b) -
      sqMCodeAt T h P i (a t) (n t) (sqMCodeMap h (T.ratio i T.V) (w,z))‖ ≤
        1/(R:ℝ)^1100 := by
  have he := c.charge_error hc hu ht _ (sqMCode_abs_bound h hl hm _ _ b hz)
  have heq := T.ratio_chain hi hv
  have hf := sqMCodeChange_freq h heq (T.pitch_chain m P hi hv) (a t) (n t)
  rw [hr t ht,←sqMCodeMap_inc h heq] at he
  unfold sqMCodeAt
  rw [←hf]
  exact he

end
