import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part018

section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {R : ℕ}

structure sqMCodeSize (J : Type) [Fintype J] (R d B : ℕ) : Prop where
  large : 8*(15^1100) < R
  minimum : 40000 ≤ R
  letters : R^990 ≤ Fintype.card J
  slots : d ≤ R
  digits : B ≤ R
  lower : 2 ≤ B

lemma sqMCodeSize.high (c : sqMCodeSize J R d B) : 40000 ≤ (R:ℝ) := by
  exact_mod_cast c.minimum

lemma sqMCodeSize.one (c : sqMCodeSize J R d B) : 1 ≤ (R:ℝ) :=
  (sqMRealLarge c.large).le

lemma sqMCodeSize.small (c : sqMCodeSize J R d B) :
    1/(R:ℝ)^1100 ≤ 1/(R:ℝ)^975 ∧
    3*(1/(R:ℝ)^975) ≤ 1/(R:ℝ)^958 ∧
    3*(1/(R:ℝ)^975) ≤ (1/(R:ℝ)^930)/2 ∧
    1100*(↑(R^900:ℕ)*(2*(1/(R:ℝ)^975))) ≤ 1/16 := by
  have hr := c.high
  have hr' : 0 < (R:ℝ) := by linarith
  have h (u : ℕ) (hu : u < 975) : 40000*(R:ℝ)^u ≤ (R:ℝ)^975 :=
    (mul_le_mul_of_nonneg_right hr (by positivity)).trans
      ((pow_succ' _ u).symm.le.trans (pow_le_pow_right₀ c.one hu))
  refine ⟨one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ c.one (by decide)),?_,?_,?_⟩
  · rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h 958 (by decide),pow_nonneg hr'.le 958]
  · rw [←mul_div_assoc,mul_one,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h 930 (by decide),pow_nonneg hr'.le 930]
  · rw [Nat.cast_pow,←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h 900 (by decide),pow_nonneg hr'.le 900]

lemma sqMCodeSize.cost (c : sqMCodeSize J R d B) :
    (d:ℝ)^2 * ((B:ℝ)^2 * (4*(1/(R:ℝ)^1950))) ≤ (1/(R:ℝ)^958)^2 := by
  have hr := c.high
  have hr' : 0 < (R:ℝ) := by linarith
  have hd : (d:ℝ) ≤ R := by exact_mod_cast c.slots
  have hb : (B:ℝ) ≤ R := by exact_mod_cast c.digits
  rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,div_pow,one_pow,←pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he : (4:ℝ)*1 ≤ R := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hd 2)
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2) he (by norm_num)
        (by positivity)) (by positivity) (by positivity)) (by positivity)) ?_
  rw [←pow_succ,←pow_add,←pow_add]
  exact pow_le_pow_right₀ c.one (by decide)

lemma sqMCodeSize.mean (c : sqMCodeSize J R d B) {x : J → ℝ}
    (hx : (∑ a, (x a)^2) ≤ 1/(R:ℝ)^960) :
    (𝔼 b, (x b)^2) ≤ 1/(R:ℝ)^1950 := by
  have hr := c.high
  have hr' : 0 < (R:ℝ) := by linarith
  have hh : (R:ℝ)^990 ≤ Fintype.card J := by exact_mod_cast c.letters
  have hh' : 0 < (Fintype.card J:ℝ) := lt_of_lt_of_le (by positivity) hh
  rw [Fintype.expect_eq_sum_div_card]
  refine (div_le_div_of_nonneg_right hx hh'.le).trans ?_
  rw [div_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact (pow_add (R:ℝ) 960 990).le.trans (mul_le_mul_of_nonneg_left hh (by positivity))

end




section
open Finset
open scoped BigOperators Classical

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι]

def sqMPosBox (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ => Ico (0:ℤ) (N:ℤ))

lemma sqMPosBoxSpec {N : ℕ} {a : ι → ℤ} :
    a ∈ sqMPosBox ι N ↔ ∀ i, 0 ≤ a i ∧ a i < N := by
  simp [sqMPosBox,Fintype.mem_piFinset]

lemma sqMPosBoxCard (N : ℕ) :
    (sqMPosBox ι N).card = N^(Fintype.card ι) := by
  simp [sqMPosBox,Fintype.card_piFinset,Int.card_Ico]

lemma sqMPosBoxDiff {N : ℕ} {a b : ι → ℤ} (ha : a ∈ sqMPosBox ι N)
    (hb : b ∈ sqMPosBox ι N) : a - b ∈ sqMVec ι N := by
  refine sqMVecSpec.mpr fun i => ?_
  have := sqMPosBoxSpec.mp ha i
  have := sqMPosBoxSpec.mp hb i
  rw [Pi.sub_apply,abs_le]
  omega

lemma sqMPosBoxNear {N : ℕ} {a : ι → ℤ} {s : ι → UnitAddCircle} {δ : ℝ}
    (hd : 0 ≤ δ) (h : ∀ i, ‖s i‖ ≤ δ) (ha : a ∈ sqMPosBox ι N) :
    ‖sqMForm s a‖ ≤ (Fintype.card ι:ℝ)*(N*δ) := by
  change ‖∑ i, a i • s i‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hh (i : ι) : ‖a i • s i‖ ≤ (N:ℝ)*δ := by
    obtain ⟨hl,hu⟩ := sqMPosBoxSpec.mp ha i
    have he : a i = ↑(a i).toNat := (Int.toNat_of_nonneg hl).symm
    rw [he,Nat.cast_smul_eq_nsmul]
    exact norm_nsmul_le.trans (mul_le_mul (by exact_mod_cast
      (show (a i).toNat ≤ N by omega)) (h i) (norm_nonneg _) (by positivity))
  simpa using sum_le_sum (s:=univ) (fun i _ => hh i)

noncomputable def sqMCoef (S : Finset Ω) (f : Ω → ι → UnitAddCircle)
    (a : ι → ℤ) : ℂ :=
  𝔼 x ∈ S, SqTrExp (sqMForm (f x) a)

noncomputable def sqMEnergy (S : Finset Ω) (f : Ω → ι → UnitAddCircle)
    (B : Finset (ι → ℤ)) : ℝ := 𝔼 x ∈ S, ‖sqMTest B (sqMForm (f x))‖^2

lemma sqMCoefBound (S : Finset Ω) (f : Ω → ι → UnitAddCircle) (a : ι → ℤ) :
    ‖sqMCoef S f a‖ ≤ 1 := by
  unfold sqMCoef
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [expect_eq_sum_div_card,norm_div,Complex.norm_natCast,
      div_le_iff₀ (by exact_mod_cast h.card_pos : 0 < (S.card:ℝ)),one_mul]
  exact (norm_sum_le _ _).trans (by simp [SqTrExp_norm])

lemma sqMEnergyExpand (S : Finset Ω) (f : Ω → ι → UnitAddCircle) (B : Finset (ι → ℤ)) :
    ((sqMEnergy S f B):ℂ) = ∑ a ∈ B, ∑ b ∈ B, sqMCoef S f (a-b) := by
  unfold sqMEnergy sqMCoef
  simp only [map_sub, Complex.ofReal_expect, sqMTestSquare, expect_sum_comm]

lemma sqMEnergyLower {N : ℕ} (S : Finset Ω) (f : Ω → ι → UnitAddCircle)
    {δ : ℝ} (hd : 0 ≤ δ) (h : (Fintype.card ι:ℝ)*(N*δ) ≤ 1/16) :
    (𝔼 x ∈ S, if ∀ i, ‖f x i‖ ≤ δ then (1:ℝ) else 0) *
        (((sqMPosBox ι N).card:ℝ)/2)^2 ≤ sqMEnergy S f (sqMPosBox ι N) := by
  rw [expect_mul]
  refine expect_le_expect fun x _ => ?_
  split
  · next hx =>
    rw [one_mul]
    exact pow_le_pow_left₀ (by positivity) (sqMTestStrong _ _
      (fun a ha => (sqMPosBoxNear hd hx ha).trans h)) _
  · rw [zero_mul]; positivity
end



section
open Finset
open scoped BigOperators Classical

variable {ι Ω : Type} [Fintype ι] [DecidableEq ι]

noncomputable def sqMLarge (S : Finset Ω) (f : Ω → ι → UnitAddCircle)
    (N : ℕ) (ε : ℝ) : Finset (ι → ℤ) :=
  (sqMVec ι N).filter (fun a => ε < ‖sqMCoef S f a‖)

lemma sqMEnergyRow {N : ℕ} (S : Finset Ω) (f : Ω → ι → UnitAddCircle)
    {ε : ℝ} (he : 0 ≤ ε) {a : ι → ℤ} (ha : a ∈ sqMPosBox ι N) :
    ‖∑ b ∈ sqMPosBox ι N, sqMCoef S f (a-b)‖ ≤
      ((sqMLarge S f N ε).card:ℝ) + (sqMPosBox ι N).card * ε := by
  let B := sqMPosBox ι N
  let Q := fun b => a-b ∈ sqMLarge S f N ε
  have hc : (B.filter Q).card ≤ (sqMLarge S f N ε).card :=
    card_le_card_of_injOn (fun b => a-b) (fun _ hb => (mem_filter.mp hb).2)
      (fun _ _ _ _ h => sub_right_inj.mp h)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ b ∈ B, ((if Q b then (1:ℝ) else 0)+ε) := by
      apply sum_le_sum
      intro b hb
      split
      · exact (sqMCoefBound _ _ _).trans (le_add_of_nonneg_right he)
      · next h =>
        rw [zero_add]
        exact le_of_not_gt fun h' => h (mem_filter.mpr ⟨sqMPosBoxDiff ha hb,h'⟩)
    _ = ((B.filter Q).card:ℝ) + B.card*ε := by
      rw [sum_add_distrib,←sum_filter]
      simp
    _ ≤ _ := add_le_add_left (by exact_mod_cast hc) _

lemma sqMEnergyUpper (S : Finset Ω) (f : Ω → ι → UnitAddCircle)
    (N : ℕ) {ε : ℝ} (he : 0 ≤ ε) :
    sqMEnergy S f (sqMPosBox ι N) ≤ (sqMPosBox ι N).card *
       (((sqMLarge S f N ε).card:ℝ) + (sqMPosBox ι N).card * ε) := by
  refine le_trans (le_abs_self _) ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, sqMEnergyExpand]
  refine (norm_sum_le _ _).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=sqMPosBox ι N) (fun a ha => sqMEnergyRow S f he ha)

lemma sqMWindowCoef {N : ℕ} (S : Finset Ω) (f : Ω → ι → UnitAddCircle)
    {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 ≤ ε) (hn : 0 < N)
    (h : (Fintype.card ι:ℝ)*(N*δ) ≤ 1/16) :
    (𝔼 x ∈ S, if ∀ i, ‖f x i‖ ≤ δ then (1:ℝ) else 0) ≤
      4*(((sqMLarge S f N ε).card:ℝ)/(N:ℝ)^(Fintype.card ι)+ε) := by
  have hh := (sqMEnergyLower S f hd h).trans (sqMEnergyUpper S f N he)
  rw [sqMPosBoxCard,Nat.cast_pow] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((N:ℝ)^Fintype.card ι / 2)^2 by positivity)
  refine hh.trans (le_of_eq ?_)
  field_simp
  <;> ring
end



section
open Finset
open scoped Classical BigOperators

variable {G Ω : Type} [AddCommGroup G] [DecidableEq G] {R W k : ℕ}

def sqMStable (a : Fin k → G) (s : G) (W R : ℕ)
    (S : Finset (Fin k → ℤ)) : Prop :=
  ∃ (T : Finset (Fin k → ℤ)) (D H : ℤ)
    (w : Fin k → Fin k → ℤ) (p : (Fin k → ℤ) → Fin k → ℤ),
    T ⊆ sqMVec (Fin k) (2*R^900) ∧ SqMxFrame T H D w p ∧
      sqMFrameNear a s W T D p (1/(R:ℝ)^520) ∧
      1728 * sqMFramePrice k * S.card ≤ (R:ℝ)*T.card

lemma sqMContractSpectrum {a : Fin k → G} {s : G} {S : Finset (Fin k → ℤ)}
    (hr : 1 ≤ (R:ℝ)) (h : sqMStable a s W R S) :
    4*((S.card:ℝ) / ((R^900:ℕ):ℝ)^k) ≤ (R:ℝ)/(12*(6*sqMVol a s (R^380) W)) := by
  obtain ⟨T,D,H,w,p,hT,hf,hnear,hc⟩ := h
  have hr' : 0 < R := by exact_mod_cast hr
  have hm : 1 ≤ R^380 := show 0 < R^380 by positivity
  have he : ((R^380:ℕ):ℝ) = 1/(R:ℝ)^520 * ↑(R^900:ℕ) := by
    push_cast
    field_simp
  have ht := sqMContract hf (by positivity)
    (div_le_self (by norm_num) (one_le_pow₀ hr)) hm he hT hnear
  let V := sqMVol a s (R^380) W
  have hv : 0 < V := div_pos
    (by exact_mod_cast card_pos.mpr ⟨_,sqMPacketZero _ _ _ _⟩) (by positivity)
  have hc' : 0 < sqMFramePrice k := by unfold sqMFramePrice; positivity
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (show 0 < 12*(6*V) by positivity)]
  apply le_of_mul_le_mul_left _ hc'
  have h1 := mul_le_mul_of_nonneg_right hc hv.le
  have h2 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) R)
  dsimp [V] at *
  linarith only [h1,h2]

lemma sqMFejerRate {a : Fin k → G} {s : G} {δ : ℝ} (hr : 1000 ≤ (R:ℝ)) (hd : 0 ≤ δ)
    (hw : (k:ℝ)*(↑(R^900:ℕ)*δ) ≤ 1/16)
    (S : Finset Ω) (f : Ω → Fin k → UnitAddCircle)
    (hc : sqMStable a s W R (sqMLarge S f (R^900) (1/(R:ℝ)^6000))) :
    (𝔼 x ∈ S, if ∀ i, ‖f x i‖ ≤ δ then (1:ℝ) else 0) ≤
      sqMPopulation R (6 * sqMVol a s (R^380) W) := by
  have hr' : 1 ≤ (R:ℝ) := by linarith
  have hn : 0 < R := by exact_mod_cast hr'
  have hu := (sqMWindowCoef S f hd (by positivity : 0 ≤ 1/(R:ℝ)^6000)
    (by positivity : 0 < R^900) (by simpa using hw))
  refine le_trans (le_of_eq ?_) (hu.trans ?_)
  · exact expect_congr rfl fun x _ => by congr 1
  rw [Fintype.card_fin,mul_add]
  refine add_le_add (sqMContractSpectrum hr' hc) ?_
  have hi : 4 ≤ (R:ℝ)^1000 :=
    (show (4:ℝ) ≤ R by linarith).trans (by simpa using pow_le_pow_right₀ hr' (by decide : 1 ≤ 1000))
  field_simp
  <;> linarith

end



section
open Finset
open scoped Classical Pointwise

variable {G J : Type} [AddCommGroup G] [Fintype J] {k R W : ℕ}

noncomputable def sqMLargeDifference (S : Finset (Fin k → ℤ)) (χ : (Fin k → ℤ) → G)
    (P : G → Prop) : Finset (Fin k → ℤ) :=
  (S ×ˢ S).filter (fun xy => P (χ xy.1 - χ xy.2)) |>.image (fun xy => xy.1 - xy.2)

lemma sqMLargeDifferenceSpec {S : Finset (Fin k → ℤ)} {χ : (Fin k → ℤ) → G}
    {P : G → Prop} {x : Fin k → ℤ} :
    x ∈ sqMLargeDifference S χ P ↔
      ∃ u ∈ S, ∃ v ∈ S, P (χ u-χ v) ∧ u-v=x := by
  simp only [sqMLargeDifference,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

lemma sqMStableOfDifferences {S : Finset (Fin k → ℤ)} {a : Fin k → G} {s : G}
    {π : G →+ UnitAddCircle} {Z : G →+ (J → UnitAddCircle)}
    {P : G → Prop} {m : ℕ} {χ : (Fin k → ℤ) → G} {e : (Fin k → ℤ) → ℤ}
    (hr : 1 ≤ (R:ℝ)) (hS : S ⊆ sqMVec (Fin k) (R^900)) (hne : S.Nonempty)
    (he : ∀ x ∈ S, sqMForm a x = χ x + e x • s)
    (hw : ∀ x ∈ S, 2 * |e x| ≤ (W:ℤ))
    (hπ : ∀ x ∈ S, π (χ x) = 0)
    (hp : P 0)
    (hcount : 1728 * sqMFramePrice k * S.card ≤ (R:ℝ) * (sqMLargeDifference S χ P).card)
    (hd : sqMDetect π s (((k:ℤ)+1)*SqMxHeight k (2*R^900)*W))
    (hsp : SqMxSparse (Option (Option (Fin k))) Z P (SqMxHeight k (2*R^900)) m)
    (hiso : sqMIsolate π Z m ((k:ℝ)*(1/(R:ℝ)^520)*(1/2))) :
    sqMStable a s W R S := by
  let T := sqMLargeDifference S χ P
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨_,sqMLargeDifferenceSpec.mpr ⟨x,hx,x,hx,by simpa using hp,rfl⟩⟩
  have hh : ∀ x ∈ T, ∃ u v, u ∈ S ∧ v ∈ S ∧ P (χ u-χ v) ∧ u-v=x := by
    intro x hx
    obtain ⟨u,hu,v,hv,hp',he'⟩ := sqMLargeDifferenceSpec.mp hx
    exact ⟨u,v,hu,hv,hp',he'⟩
  choose! u v hu hv hp' hsub using hh
  have hbox : T ⊆ sqMVec (Fin k) (2*R^900) := by
    intro x hx
    rw [← hsub _ hx]
    apply sqMVecSpec.mpr
    intro i
    have := sqMVecSpec.mp (hS (hu x hx)) i
    have := sqMVecSpec.mp (hS (hv x hx)) i
    rw [Pi.sub_apply]
    exact (abs_sub _ _).trans (by omega)
  have hr' : 0 < R := by exact_mod_cast hr
  obtain ⟨D,w,p,hf⟩ := SqMxFrameExists ht (show 1 ≤ 2*R^900 from
    show 0 < 2*R^900 by positivity) (fun x hx => sqMVecSpec.mp (hbox hx))
  rw [Fintype.card_fin] at hf
  let f := fun x => χ (u x) - χ (v x)
  let d := fun x => e (u x) - e (v x)
  have hc : sqMCorrected T a s π W f d := by
    constructor
    · intro x hx
      calc
        _ = sqMForm a (u x-v x) := congrArg _ (hsub _ hx).symm
        _ = _ := by
          unfold f d
          rw [map_sub,he _ (hu _ hx),he _ (hv _ hx),sub_smul]
          abel
    · intro x hx
      have := hw _ (hu _ hx)
      have := hw _ (hv _ hx)
      exact (abs_sub _ _).trans (by omega)
    · intro x hx
      unfold f
      rw [map_sub,hπ _ (hu _ hx),hπ _ (hv _ hx),sub_zero]
  exact ⟨T,D,_,w,p,hbox,hf,sqMFrameSparse hf hc hd hp' hsp hiso
    (by positivity) (div_le_self (by norm_num) (one_le_pow₀ hr)),hcount⟩

end



section
open Finset
open scoped Classical Pointwise

variable {G : Type} [AddCommGroup G] {P : G → Prop} {k m : ℕ}

lemma sqMDifferenceCount {S : Finset (Fin k → ℤ)} {χ : (Fin k → ℤ) → G}
    (h0 : P 0) (hn : ∀ a, P a → P (-a))
    (hpair : ∀ w : Fin m → Fin k → ℤ, (∀ i, w i ∈ S) →
      ∃ i j, i ≠ j ∧ P (χ (w i) - χ (w j))) :
    S.card ≤ m * (sqMLargeDifference S χ P).card := by
  let good := fun A : Finset (Fin k → ℤ) => ∀ x ∈ A, ∀ y ∈ A, P (χ x - χ y) → x = y
  let T := S.powerset.filter good
  have ht : T.Nonempty := ⟨∅,by simp [T,good]⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image T Finset.card ht
  obtain ⟨has, hs⟩ := mem_filter.mp hA
  have hAS := mem_powerset.mp has
  have hcover (x : Fin k → ℤ) (hx : x ∈ S) : ∃ a ∈ A, P (χ x-χ a) := by
    by_contra! h
    have hex : x ∉ A := fun hxa => h x hxa (by simpa using h0)
    have hi : insert x A ∈ T := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hAS),?_⟩
      intro y hy' z hz' hp
      rcases mem_insert.mp hy' with rfl|hy <;> rcases mem_insert.mp hz' with rfl|hz
      · rfl
      · exact (h z hz hp).elim
      · exact (h y hy (by simpa using hn _ hp)).elim
      · exact hs y hy z hz hp
    have hc := hmax _ hi
    rw [card_insert_of_notMem hex] at hc
    omega
  have hsize : A.card ≤ m := by
    by_contra! h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin m) ≤ Fintype.card ↥A by simpa using h.le)
    obtain ⟨i,j,hij,hp⟩ := hpair (fun i => (e i).val) (fun i => hAS (e i).prop)
    exact hij (e.injective (Subtype.ext (hs _ (e i).prop _ (e j).prop hp)))
  have hsub : S ⊆ A + sqMLargeDifference S χ P := by
    intro x hx
    obtain ⟨a,ha,hp⟩ := hcover x hx
    refine mem_add.mpr ⟨a,ha,x-a,sqMLargeDifferenceSpec.mpr
      ⟨x,hx,a,hAS ha,hp,rfl⟩,?_⟩
    abel
  exact (card_le_card hsub).trans (card_add_le.trans (Nat.mul_le_mul_right _ hsize))

end




section
open Finset
open scoped Classical BigOperators

variable {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
    {U E Ω : Type} [Fintype U] [Fintype E] [Fintype Ω] [Nonempty U] [Nonempty E]
    {P : SqTrLaw} {f : P.ι → Ω → UnitAddCircle}
    {b : ∀ i, P.ι → X i →+ UnitAddCircle} {L : ∀ i, X i →+ ℤ}
    {e : ℕ → ℝ} {K R d : ℕ} {W N : ℕ → ℕ}
    {q : ∀ i, sqMDraws U E d × Fin (N i) → Ω}
    {ψ : P.ι → sqMDraws U E d → ℝ} {δ : ℝ}

def sqMOneDeleted (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle)
    (b : ∀ i, P.ι → X i →+ UnitAddCircle) (L : ∀ i, X i →+ ℤ) (e : ℕ → ℝ)
    (W : ℕ → ℕ) (R K : ℕ) {N : ℕ → ℕ} (q : ∀ i, sqMDraws U E d × Fin (N i) → Ω)
    (δ : ℝ) : Prop :=
  ∀ i ≤ K, ∀ k ≤ 1100, ∀ z : Fin k → P.ι, (∀ t, z t ∈ P.good) →
    ∀ j : Fin d, ∀ y : U, sqMIntervalMean
      (sqMOn (fun p => sqMWindows P f z (2*δ) (q i (sqMChange j y p.1,p.2))) (fun _ => 1))
      (1/(R:ℝ)^2000) (sqMPopulation R (6 * sqMWindowVol P b L e W R i z))

def sqMRealShifts (P : SqTrLaw) (ψ : P.ι → sqMDraws U E d → ℝ) (R : ℕ) : Prop :=
  ∀ r ∈ P.good, ∀ t ∈ P.good,
    ∃ v : U → ℝ, (∀ x, ψ r x - ψ t x = ∑ j, v (x.1 j)) ∧
        (d:ℝ)^2 * (𝔼 y, (v y)^2) ≤ (1/(R:ℝ)^958)^2

lemma sqMRateOfOne (hd : 0 < d)
    (h : sqMOneDeleted P f b L e W R K q δ) (hp : sqMRealShifts P ψ R) :
    sqMRate P f b L e W R K q ψ δ := by
  constructor
  · intro i hi k hk z hz
    exact sqMUnweightedInterval (sqMChangeRate ⟨0,hd⟩ (h i hi k hk z hz _))
  · intro i hi k hk z hz r hr t ht
    obtain ⟨v,hv,hbound⟩ := hp r hr t ht
    let B := sqMPopulation R (6 * sqMWindowVol P b L e W R i z)
    have hB : 0 ≤ B := by unfold B sqMPopulation sqMWindowVol sqMVol; positivity
    have hh := sqMDrawEnergy ((sqMWindows P f z (2*δ)) ∘ q i)
      (fun j : Fin d => fun x => x.1 j) hB
      (fun j => sqMChangeRate j (h i hi k hk z hz j)) v
      (fun j => (sqMChangeUniform (E:=E) j (fun u => (v u)^2)).le)
      (ψ r-ψ t) hv
    exact sqMIntervalMono hh (mul_le_mul_of_nonneg_left hbound hB)

end



section
open Finset
open scoped Classical BigOperators

variable {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
    {U E Ω : Type} [Fintype U] [Fintype E] [Fintype Ω] [Nonempty U] [Nonempty E]
    {P : SqTrLaw} {f : P.ι → Ω → UnitAddCircle}
    {b : ∀ i, P.ι → X i →+ UnitAddCircle} {L : ∀ i, X i →+ ℤ}
    {e : ℕ → ℝ} {K R d : ℕ} {W N : ℕ → ℕ}
    {q : ∀ i, sqMDraws U E d × Fin (N i) → Ω}
    {ψ : P.ι → sqMDraws U E d → ℝ} {δ : ℝ}

noncomputable def sqMLargeTest (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle)
    {k : ℕ} (h : Fin k → P.ι) (j : Fin d) (y : U)
    {n : ℕ} (q : sqMDraws U E d × Fin n → Ω) (p : sqMDraws U E d × Fin n) (i : Fin k) :=
  f (h i) (q (sqMChange j y p.1,p.2))

def sqMSpectral (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle)
    (b : ∀ i, P.ι → X i →+ UnitAddCircle) (L : ∀ i, X i →+ ℤ) (e : ℕ → ℝ)
    (W : ℕ → ℕ) (R K : ℕ) {N : ℕ → ℕ} (q : ∀ i, sqMDraws U E d × Fin (N i) → Ω) : Prop :=
  ∀ i ≤ K, ∀ k ≤ 1100, ∀ z : Fin k → P.ι, (∀ t, z t ∈ P.good) →
    ∀ j : Fin d, ∀ y : U, ∀ l r : Fin (N i),
    (1/(R:ℝ)^2000)*(N i) ≤ ((Icc l r).card:ℝ) →
    sqMStable (b i ∘ z) (sqMLabel (L i) (e i)) (W i) R
      (sqMLarge (univ ×ˢ Icc l r) (sqMLargeTest P f z j y (q i)) (R^900) (1/(R:ℝ)^6000))

lemma sqMRateOfSpectral (hd : 0 < d) (hr : 1000 ≤ (R:ℝ)) (hδ : 0 < δ)
    (hw : 1100*(↑(R^900:ℕ)*(2*δ)) ≤ 1/16)
    (h : sqMSpectral P f b L e W R K q) (hp : sqMRealShifts P ψ R) :
    sqMRate P f b L e W R K q ψ δ := by
  refine sqMRateOfOne hd ?_ hp
  intro i hi k hk z hz j y l r hl
  have hw' : (k:ℝ)*(↑(R^900:ℕ)*(2*δ)) ≤ 1/16 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k:ℝ) ≤ 1100) (by positivity)).trans hw
  have hh := sqMFejerRate hr (by positivity) hw' _ _ (h i hi k hk z hz j y l r hl)
  rw [expect_product,expect_comm] at hh
  refine le_trans (le_of_eq ?_) hh
  refine expect_congr rfl fun u _ => expect_congr rfl fun v _ => ?_
  unfold sqMOn sqMWindows sqMLargeTest
  congr 1

end



section
open Finset
open scoped Classical BigOperators

variable {N : ℕ}

lemma sqMIccChar (l r : Fin N) (x : UnitAddCircle) :
    (𝔼 i ∈ Icc l r, SqMdE (i.val • x)) =
      SqMdE (l.val • x) * SqMdDir (Icc l r).card x := by
  rw [SqMdDir, mul_expect]
  refine expect_bij (fun i hi => ⟨i.val-l.val,by rw [Fin.card_Icc]; rw [mem_Icc] at hi; omega⟩)
    (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro i hi
    rw [mem_Icc] at hi
    rw [← SqMdE_add, ← add_smul]
    exact congrArg (fun n : ℕ => SqMdE (n • x)) (by simp; omega)
  · intro a ha b hb he
    rw [mem_Icc] at ha hb
    have := congrArg Fin.val he
    dsimp at this
    omega
  · intro i _
    have hi := i.isLt
    have hcard := Fin.card_Icc l r
    refine ⟨⟨l.val+i.val, by omega⟩,by rw [mem_Icc]; change l.val ≤ l.val+i.val ∧ l.val+i.val ≤ r.val; omega,?_⟩
    ext
    simp

lemma sqMIccCharNorm (l r : Fin N) (x : UnitAddCircle) :
    ‖𝔼 i ∈ Icc l r, SqMdE (i.val • x)‖ = ‖SqMdDir (Icc l r).card x‖ := by
  rw [sqMIccChar, norm_mul, SqMdE_norm, one_mul]

variable {U E : Type} [Fintype U] [Fintype E] [Nonempty U] [Nonempty E]
    {d k : ℕ}

lemma sqMChangedChar (j : Fin d) (y : U) (v : U → UnitAddCircle) :
    (𝔼 w : Fin d → U, SqMdE (∑ i, v (Function.update w j y i))) =
      (𝔼 z, SqMdE (v z))^(d-1) * SqMdE (v y) := by
  let f (i : Fin d) (z : U) := if i=j then SqMdE (v y) else SqMdE (v z)
  have he (w : Fin d → U) : SqMdE (∑ i, v (Function.update w j y i)) =
      ∏ i, f i (w i) := by
    rw [SqMdE_sum]
    apply prod_congr rfl
    intro i _
    by_cases h : i=j <;> simp [h, f, Function.update]
  simp_rw [he]
  rw [SqMdExpectPi, ← prod_erase_mul _ _ (mem_univ j)]
  have he' : (∏ i ∈ univ.erase j, 𝔼 z, f i z) =
      ∏ _i ∈ univ.erase j, 𝔼 z, SqMdE (v z) := by
    refine prod_congr rfl fun i hi => ?_
    simp only [f, ite_eq_right (mem_erase.mp hi).1]
  rw [he',prod_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin]
  simp [f]

lemma sqMChangedCoeff (j : Fin d) (y : U) (v : U → UnitAddCircle) (x g : UnitAddCircle)
    (l r : Fin N) :
    ‖𝔼 w ∈ (univ : Finset (sqMDraws U E d)) ×ˢ Icc l r, SqMdE
      (g + (∑ i, v ((sqMChange j y w.1).1 i)) + w.2.val • x)‖ =
      ‖𝔼 z, SqMdE (v z)‖^(d-1) * ‖SqMdDir (Icc l r).card x‖ := by
  simp only [expect_product,SqMdE_add, ← mul_expect, ← expect_mul]
  rw [norm_mul, sqMIccCharNorm, norm_mul, SqMdE_norm, one_mul]
  unfold sqMDraws
  rw [SqMdExpectProd]
  simp only [sqMChange, Fintype.expect_const]
  rw [sqMChangedChar,norm_mul,norm_pow,SqMdE_norm,mul_one]

end



section
open Finset
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G] {k H W L : ℕ}

lemma sqMDirTail {x : UnitAddCircle} {T : ℝ} (ht : 0 < T)
    (h : 1/T < ‖SqMdDir L x‖) : 2 * L * ‖x‖ < T := by
  have hh := (div_lt_iff₀ ht).mp h
  have hn := (lt_trans (by positivity : 0 < 1/T) h)
  apply lt_of_mul_lt_mul_right _ hn.le
  rw [mul_comm T]
  exact lt_of_le_of_lt (SqMdDir_tail L x) hh

lemma sqMScalarAdjust {π : G →+ UnitAddCircle} {s a : G}
    (hh : (0:ℝ) < H) (hπ : π s = SqMxMod (1/H))
    (ha : H • π a = 0) (hw : 2*(H:ℝ) * ‖π a‖ ≤ W) :
    ∃ c : G, ∃ e : ℤ, a = c + e • s ∧ 2 * |e| ≤ (W:ℤ) ∧ π c = 0 := by
  have hx : SqMxMod (H • SqMxCenter (π a)) = 0 := by
    rw [map_nsmul,SqMxCenterMod,ha]
  obtain ⟨e,he⟩ := SqMxModZero.mp hx
  rw [nsmul_eq_mul] at he
  refine ⟨a-e • s,e,by abel,?_,?_⟩
  · have hb : 2 * |(e:ℝ)| ≤ W := by
      rw [← he,abs_mul,abs_of_pos hh,SqMxCenterAbs,←mul_assoc]
      exact hw
    exact_mod_cast hb
  · rw [map_sub,map_zsmul,hπ,←map_zsmul,zsmul_eq_mul,←he,
      show (H:ℝ)*SqMxCenter (π a)*(1/H) = SqMxCenter (π a) by field_simp,
      SqMxCenterMod,sub_self]

lemma sqMScalarCorrect {π : G →+ UnitAddCircle} {s : G} {a : Fin k → G} {T : ℝ}
    (hh : (0:ℝ) < H) (hπ : π s = SqMxMod (1/H))
    (ha : ∀ i, H • π (a i) = 0)
    (hl : (0:ℝ) < L) (ht : 0 < T) (hw : (H:ℝ)*T ≤ W*L)
    {n : Fin k → ℤ} (h : 1/T < ‖SqMdDir L (π (sqMForm a n))‖) :
    ∃ c : G, ∃ e : ℤ, sqMForm a n = c + e • s ∧ 2 * |e| ≤ (W:ℤ) ∧ π c = 0 := by
  apply sqMScalarAdjust hh hπ
  · rw [sqMFormSum,map_sum,smul_sum]
    exact sum_eq_zero fun i _ => by rw [map_zsmul,smul_comm,ha,smul_zero]
  · have h1 := mul_le_mul_of_nonneg_left (sqMDirTail ht h).le hh.le
    apply le_of_mul_le_mul_right _ hl
    linarith only [h1,hw]

end



section
open Finset
open scoped Classical BigOperators

variable {G J E : Type} [AddCommGroup G] [Fintype J] [Nonempty J] [Fintype E] [Nonempty E]
    {k d B N : ℕ}

noncomputable def sqMLine (v : J → UnitAddCircle) (x g : UnitAddCircle)
    (w : (Fin d → SqMdDraw J B) × Fin N) : UnitAddCircle :=
  g + SqMdEval v w.1 + w.2.val • x

lemma sqMFormLine (v : Fin k → J → UnitAddCircle) (x g : Fin k → UnitAddCircle)
    (w : (Fin d → SqMdDraw J B) × Fin N) (n : Fin k → ℤ) :
    sqMForm (fun i => sqMLine (v i) (x i) (g i) w) n =
      sqMLine (sqMForm v n) (sqMForm x n) (sqMForm g n) w := by
  simp only [sqMLine, SqMdEval, sqMFormSum, smul_add, smul_sum, sum_add_distrib,
    Finset.sum_apply, Pi.smul_apply]
  congr 2
  · rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
  · funext i
    exact smul_comm _ _ _

lemma sqMFormMap {A : Type} [AddCommGroup A] (π : G →+ A) (a : Fin k → G)
    (n : Fin k → ℤ) : sqMForm (π ∘ a) n = π (sqMForm a n) := by
  simp only [sqMFormSum,map_sum,map_zsmul,Function.comp_apply]

lemma sqMLineCoeff [NeZero B] (j : Fin d) (y : SqMdDraw J B) (v : Fin k → J → UnitAddCircle)
    (x g : Fin k → UnitAddCircle) (n : Fin k → ℤ) (l r : Fin N)
    (f : sqMDraws (SqMdDraw J B) E d × Fin N → Fin k → UnitAddCircle)
    (hf : ∀ w i, f w i = sqMLine (v i) (x i) (g i) ((sqMChange j y w.1).1, w.2)) :
    ‖sqMCoef (univ ×ˢ Icc l r) f n‖ =
      (𝔼 b, ‖SqMdDir B (sqMForm v n b)‖^2)^(d-1) *
        ‖SqMdDir (Icc l r).card (sqMForm x n)‖ := by
  let z := sqMForm v n
  let p := fun w : SqMdDraw J B => SqMdEps w.2 • z w.1
  have he := sqMChangedCoeff (E:=E) j y p (sqMForm x n) (sqMForm g n) l r
  have hh : (𝔼 b, SqMdE (p b)) = ↑(𝔼 b, ‖SqMdDir B (z b)‖^2) := SqMdDraw_char B z
  rw [hh, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at he
  refine Eq.trans ?_ he
  unfold sqMCoef
  apply congrArg norm
  refine expect_congr rfl fun w _ => ?_
  rw [show f w = _ from funext (hf w),sqMFormLine]
  rfl

end



section
open Finset
open scoped Classical BigOperators

variable {G J E : Type} [AddCommGroup G] [Fintype J] [Nonempty J] [Fintype E] [Nonempty E]
    {k d B N H W L : ℕ} {T : ℝ}

lemma sqMLargeSplit {x : UnitAddCircle} {v : J → UnitAddCircle}
    (hB : 2 ≤ B) (hl : 0 < L) (ht : 0 < T)
    (h : 1/T < (𝔼 b, ‖SqMdDir B (v b)‖^2)^(d-1) * ‖SqMdDir L x‖) :
    1/T < ‖SqMdDir L x‖ ∧
      (↑(d-1:ℕ) : ℝ) * (𝔼 b, ‖v b‖^2) < Real.log T := by
  constructor
  · have hh : (𝔼 b, ‖SqMdDir B (v b)‖^2) ≤ 1 := by
      refine expect_le univ_nonempty (fun b _ => ?_)
      simpa using pow_le_pow_left₀ (norm_nonneg _) (SqMdDir_le (by omega : 0 < B) (v b)) 2
    exact h.trans_le (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) hh))
  · have hh := h.trans_le (mul_le_of_le_one_right (by positivity) (SqMdDir_le hl x))
    have hg := SqMdMean_gap hB (v:=v) le_rfl
    have hh' := hh.trans_le (SqMdPower_bound (by positivity) hg _)
    have he : 1/T = Real.exp (-Real.log T) := by rw [Real.exp_neg,Real.exp_log ht,one_div]
    rw [he, Real.exp_lt_exp, neg_lt_neg_iff] at hh'
    exact hh'

lemma sqMLargeNonempty {Ω : Type} {S : Finset Ω} {N : ℕ} {ε : ℝ}
    (hs : S.Nonempty) (he : ε < 1) (f : Ω → Fin k → UnitAddCircle) :
    (sqMLarge S f N ε).Nonempty := by
  refine ⟨0,mem_filter.mpr ⟨sqMVecSpec.mpr (by simp),?_⟩⟩
  simp only [sqMCoef,map_zero,SqTrExp_zero, expect_const hs,norm_one]
  exact he

lemma sqMLineLarge [NeZero B] {π : G →+ UnitAddCircle} {s : G} {a : Fin k → G}
    (hh : (0:ℝ) < H) (hπ : π s = SqMxMod (1/H))
    (ha : ∀ i, H • π (a i) = 0)
    (j : Fin d) (y : SqMdDraw J B) (v : Fin k → J → UnitAddCircle) (g : Fin k → UnitAddCircle)
    {l r : Fin N}
    (f : sqMDraws (SqMdDraw J B) E d × Fin N → Fin k → UnitAddCircle)
    (hf : ∀ w i, f w i = sqMLine (v i) (π (a i)) (g i) ((sqMChange j y w.1).1, w.2))
    (hB : 2 ≤ B) (hl : 0 < (Icc l r).card) (ht : 0 < T)
    (hw : (H:ℝ)*T ≤ W*(Icc l r).card)
    {M : ℕ} {n : Fin k → ℤ}
    (hn : n ∈ sqMLarge (univ ×ˢ Icc l r) f M (1/T)) :
    ∃ c : G, ∃ e : ℤ, sqMForm a n = c + e • s ∧ 2 * |e| ≤ (W:ℤ) ∧ π c = 0 ∧
      (↑(d-1:ℕ) : ℝ) * (𝔼 b, ‖sqMForm v n b‖^2) < Real.log T := by
  have he := (mem_filter.mp hn).2
  rw [sqMLineCoeff j y v (π ∘ a) g n l r f hf,sqMFormMap] at he
  obtain ⟨h1,h2⟩ := sqMLargeSplit hB hl ht he
  obtain ⟨c,e,h3,h4,h5⟩ :=
    sqMScalarCorrect hh hπ ha (by exact_mod_cast hl) ht hw h1
  exact ⟨c,e,h3,h4,h5,h2⟩

end




section
open Finset
open scoped Classical BigOperators

variable {J G : Type} [Fintype J] [AddCommGroup G] {k : ℕ}

noncomputable def sqMAngular (v : J → UnitAddCircle) : ℝ := 𝔼 b, ‖v b‖^2

lemma sqMAngularSub (u v : J → UnitAddCircle) :
    sqMAngular (u-v) ≤ 2*(sqMAngular u + sqMAngular v) := by
  unfold sqMAngular
  rw [← expect_add_distrib, mul_expect]
  apply expect_le_expect
  intro b _
  rw [Pi.sub_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖u b‖-‖v b‖)]

lemma sqMAngularSmul {u : J → UnitAddCircle} {z : ℤ} {M : ℕ}
    (h : |z| ≤ (M:ℤ)) : sqMAngular (z • u) ≤ (M:ℝ)^2 * sqMAngular u := by
  unfold sqMAngular
  rw [mul_expect]
  refine expect_le_expect fun b _ => ?_
  have h1 : ‖z‖ ≤ (M:ℝ) := by rw [Int.norm_eq_abs]; exact_mod_cast h
  rw [Pi.smul_apply, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_zsmul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) 2

lemma sqMAngularForm {n : Fin k → ℤ} {M : ℕ} {u : Fin k → J → UnitAddCircle} {σ : ℝ}
    (hn : ∀ i, |n i| ≤ (M:ℤ)) (hu : ∀ i, sqMAngular (u i) ≤ σ) :
    sqMAngular (sqMForm u n) ≤ (k:ℝ)^2 * (M:ℝ)^2 * σ := by
  calc
    _ ≤ (k:ℝ) * ∑ i, sqMAngular (n i • u i) := by
      unfold sqMAngular
      rw [← expect_sum_comm, mul_expect]
      refine expect_le_expect fun b _ => ?_
      rw [sqMFormSum,Finset.sum_apply]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simpa only [card_univ,Fintype.card_fin] using
        (sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i => ‖(n i • u i) b‖))
    _ ≤ (k:ℝ) * ∑ _i : Fin k, (M:ℝ)^2 * σ := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
        (sqMAngularSmul (hn i)).trans (mul_le_mul_of_nonneg_left (hu i) (sq_nonneg _)))
        (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

lemma sqMAngularCorrect {a : Fin k → G} {Z : G →+ (J → UnitAddCircle)}
    {v : Fin k → J → UnitAddCircle} {n : Fin k → ℤ} {W M : ℕ} {c s : G} {e : ℤ} {σ : ℝ}
    (hn : ∀ i, |n i| ≤ (M:ℤ))
    (hv : ∀ i, sqMAngular (v i - Z (a i)) ≤ σ)
    (he : sqMForm a n = c + e • s) (hw : 2*|e| ≤ (W:ℤ)) :
    sqMAngular (Z c) ≤ 2*(2*(sqMAngular (sqMForm v n) + (k:ℝ)^2 * (M:ℝ)^2 * σ)
      + (W:ℝ)^2 * sqMAngular (Z s)) := by
  have hh : Z c = sqMForm v n - sqMForm (v - Z ∘ a) n - e • Z s := by
    have hg : sqMForm (v - Z ∘ a) n = sqMForm v n - sqMForm (Z ∘ a) n := by
      simp only [sqMFormSum,Pi.sub_apply,smul_sub,sum_sub_distrib]
    rw [hg, sqMFormMap, he, map_add, map_zsmul]
    abel
  rw [hh]
  refine (sqMAngularSub _ _).trans ?_
  have h1 := sqMAngularForm (u:=v-Z ∘ a) hn hv
  have h2 := sqMAngularSub (sqMForm v n) (sqMForm (v-Z ∘ a) n)
  have h3 := sqMAngularSmul (u:=Z s) (show |e| ≤ (W:ℤ) by omega)
  linarith only [h1,h2,h3]

end



section
open Finset
open scoped Classical BigOperators ComplexConjugate

variable {J I : Type} [Fintype J] [Nonempty J] [Fintype I] [Nonempty I]
    {m L : ℕ} [NeZero m]

abbrev sqMRow (J : Type) (L : ℕ) := Fin L → SqMdDraw J 2

def sqMBroad (Y : Fin m → J → UnitAddCircle) (r : ℝ) (w : sqMRow J L) : Prop :=
  4/5 < SqAnProb (fun i => ‖SqMdEval (Y i) w‖ ≤ r)

lemma sqMBroadBound {Y : Fin m → J → UnitAddCircle} {τ ρ : ℝ}
    (hρ : Real.exp (-(L*τ)) ≤ ρ)
    (hy : ∀ i j, i ≠ j → τ ≤ sqMAngular (Y i - Y j)) :
    SqPrProb (sqMBroad (L:=L) Y (1/20)) ≤ 4 * (1/(m:ℝ) + ρ) := by
  let f (i : Fin m) (w : sqMRow J L) := SqMdE (SqMdEval (Y i) w)
  conv_rhs => rw [← Fintype.card_fin m]
  refine SqAnBroad (fun i w => ‖SqMdEval (Y i) w‖ ≤ 1/20) f
    (fun _ _ => (SqMdE_norm _).le) (fun _ _ h => SqAnRoot_near h)
    ((Real.exp_pos _).le.trans hρ) ?_
  intro i j hij
  have he (w : sqMRow J L) : f i w * conj (f j w) = SqMdE (SqMdEval (Y i-Y j) w) := by
    unfold f
    rw [← SqMdE_sub, ← SqAnWord_eval, ← SqAnWord_eval,
      ← SqAnDot_sub, SqAnWord_eval]
  simp_rw [he]
  refine (SqMdEval_gap _ (by norm_num : 2 ≤ 2) (hy i j hij)).trans ?_
  simpa only [Fintype.card_fin] using
    (show Real.exp (-(Fintype.card (Fin L) * τ)) ≤ ρ by rw [Fintype.card_fin]; exact hρ)

lemma sqMBroadPoint (Y : Fin m → J → UnitAddCircle) (w : sqMRow J L) :
    1 ≤ SqAnInd (sqMBroad Y (1/40) w) + 8000 * 𝔼 i, ‖SqMdEval (Y i) w‖^2 := by
  by_cases h : sqMBroad Y (1/40) w
  · rw [SqAnInd_true h]
    exact le_add_of_nonneg_right (by positivity)
  have he (i : Fin m) :
      1 ≤ SqAnInd (‖SqMdEval (Y i) w‖ ≤ 1/40) + 1600*‖SqMdEval (Y i) w‖^2 := by
    by_cases hz : ‖SqMdEval (Y i) w‖ ≤ 1/40
    · rw [SqAnInd_true hz]; exact le_add_of_nonneg_right (by positivity)
    rw [SqAnInd_false hz]
    push Not at hz
    nlinarith
  have hh := le_expect univ_nonempty (fun i _ => he i)
  rw [expect_add_distrib, ← mul_expect] at hh
  rw [SqAnInd_false h]
  unfold sqMBroad SqAnProb at h
  linarith

lemma sqMBroadMany {Y : Fin m → J → UnitAddCircle} {C : I → sqMRow J L}
    (h : ∀ i, sqMAngular (fun b => SqMdEval (Y i) (C b)) ≤ 1/16000) :
    Fintype.card I / 2 ≤ (univ.filter fun b => sqMBroad Y (1/40) (C b)).card := by
  let f (b : I) := sqMBroad Y (1/40) (C b)
  have hh := le_expect univ_nonempty (fun b _ => sqMBroadPoint Y (C b))
  rw [expect_add_distrib, ←mul_expect,expect_comm] at hh
  have h1 := expect_le univ_nonempty (fun i _ => h i)
  unfold sqMAngular at h1
  have hp : (1:ℝ)/2 ≤ SqAnProb f := by
    unfold SqAnProb f
    linarith
  rw [SqAnProb_card] at hp
  have he : (0:ℝ) < Fintype.card I := by positivity
  have hs := (le_div_iff₀ he).mp hp
  apply Nat.le_of_mul_le_mul_left _ (by norm_num : 0 < 2)
  exact (Nat.mul_div_le _ _).trans (by exact_mod_cast
    (show (Fintype.card I : ℝ) ≤ 2*(univ.filter f).card by linarith only [hs]))

end




section
open Finset
open scoped Classical BigOperators

variable {J I : Type} [Fintype J] [Fintype I] {m k L N D : ℕ} {u δ : ℝ}

structure sqMBranches (J : Type) (m k N : ℕ) (u : ℝ) where
  a : Fin k → J → UnitAddCircle
  y : Fin m → J → UnitAddCircle
  p : Fin m → Fin k → ℤ
  hp : ∀ i, p i ∈ sqMVec (Fin k) N
  near : ∀ i b, ‖y i b - sqMForm a (p i) b‖ ≤ u

lemma sqMFormNear {a b : Fin k → J → UnitAddCircle} {p : Fin k → ℤ} (hδ : 0 ≤ δ)
    (hp : p ∈ sqMVec (Fin k) N) (hab : ∀ i j, ‖a i j-b i j‖ ≤ δ) (j : J) :
    ‖sqMForm a p j - sqMForm b p j‖ ≤ k * ((N:ℝ)*δ) := by
  simp only [sqMFormSum,Finset.sum_apply,Pi.smul_apply, ← sum_sub_distrib, ← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin k, (N:ℝ)*δ := by
      refine sum_le_sum fun i _ => (norm_zsmul_le _ _).trans
        (mul_le_mul ?_ (hab i j) (norm_nonneg _) (Nat.cast_nonneg _))
      rw [Int.norm_eq_abs]
      exact_mod_cast sqMVecSpec.mp hp i
    _ = _ := by simp

lemma sqMBranchesCover (hδ : 0 < δ) (hd : 1 < D*δ) (hu : 0 ≤ u)
    (he : (L:ℝ) * 2 * (u + k*(N*δ) + u) ≤ 1/40) :
    SqAnCover (((2*N+1)^k)^m * D^(k * Fintype.card J))
      (fun x z : sqMBranches J m k N u =>
        ∀ w : sqMRow J L, sqMBroad x.y (1/40) w → sqMBroad z.y (1/20) w) := by
  let code := fun x : sqMBranches J m k N u => fun i : Fin m =>
    (⟨x.p i,x.hp i⟩ : ↥(sqMVec (Fin k) N))
  have h1 : SqAnCover (((2*N+1)^k)^m)
      (fun x z : sqMBranches J m k N u => x.p = z.p) := by
    have hc : Fintype.card (Fin m → ↥(sqMVec (Fin k) N)) = ((2*N+1)^k)^m := by
      rw [Fintype.card_fun,Fintype.card_coe,sqMVecCard,Fintype.card_fin,Fintype.card_fin]
    rw [← hc]
    exact SqAnCover_codes code fun x z h => funext (fun i => congrArg Subtype.val (congrFun h i))
  have h2 : SqAnCover (D^(k * Fintype.card J))
      (fun x z : sqMBranches J m k N u => ∀ ij : Fin k × J,
        ‖x.a ij.1 ij.2 - z.a ij.1 ij.2‖ ≤ δ) := by
    rw [show k * Fintype.card J = Fintype.card (Fin k × J) by simp]
    exact SqAnCover_vector (r:=fun ij : Fin k × J => fun x z : sqMBranches J m k N u =>
      ‖x.a ij.1 ij.2 - z.a ij.1 ij.2‖ ≤ δ)
      (fun ij => SqAnCircleMesh (fun x : sqMBranches J m k N u => x.a ij.1 ij.2) hδ hd)
  refine SqAnCover_mono (SqAnCover_prod h1 h2) le_rfl ?_
  rintro x z ⟨hp,ha⟩ w hw
  refine lt_of_lt_of_le hw (SqAnProb_mono ?_)
  intro i hi
  have hh (j : J) : ‖(z.y i - x.y i) j‖ ≤ u + k*(N*δ) + u := by
    have h3 := sqMFormNear hδ.le (x.hp i) (fun l b => ha (l,b)) j
    rw [hp] at h3
    rw [Pi.sub_apply,norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (sqMForm z.a (z.p i) j) _).trans
      (add_le_add ?_ (by rw [norm_sub_rev]; exact z.near i j))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (sqMForm x.a (x.p i) j) _).trans
      (add_le_add (x.near i j) ?_)
    rwa [hp]
  have hc : ‖SqMdEval (z.y i) w - SqMdEval (x.y i) w‖ ≤ 1/40 := by
    rw [← SqAnWord_eval, ← SqAnWord_eval, ← SqAnDot_sub]
    refine (SqAnDot_norm _ _ hh).trans (le_trans ?_ he)
    exact mul_le_mul_of_nonneg_right (by simpa using SqAnWord_length w) (by positivity)
  have ht := norm_sub_norm_le (SqMdEval (z.y i) w) (SqMdEval (x.y i) w)
  linarith

end



section
open Finset
open scoped Classical BigOperators

variable {J I : Type} [Fintype J] [Nonempty J] [Fintype I] [Nonempty I]
    {m k L N D : ℕ} {u δ τ : ℝ}

def sqMRich (k m N : ℕ) (u τ : ℝ) (C : I → sqMRow J L) : Prop :=
  ∀ x : sqMBranches J m k N u,
    (∀ i, sqMAngular (fun b => SqMdEval (x.y i) (C b)) ≤ 1/16000) →
    ∃ i j, i ≠ j ∧ sqMAngular (x.y i - x.y j) ≤ τ

noncomputable def sqMRowsCost (k m N D b c : ℕ) : ℝ :=
  ((((2*N+1)^k)^m * D^(k * b) : ℕ):ℝ) *
    ((Nat.choose c (c/2) : ℝ) * (10/(m:ℝ))^(c/2))

lemma sqMRichProb [NeZero m] [DecidableEq I] (hδ : 0 < δ) (hd : 1 < D*δ) (hu : 0 ≤ u)
    (he : (L:ℝ) * 2 * (u + k*(N*δ) + u) ≤ 1/40)
    (hτ : Real.exp (-(L*τ)) ≤ 1/(m:ℝ)) :
    SqPrProb (fun C : I → sqMRow J L => ¬sqMRich k m N u τ C) ≤
      sqMRowsCost k m N D (Fintype.card J) (Fintype.card I) := by
  let f (x : sqMBranches J m k N u) := sqMBroad (L:=L) x.y (1/40)
  let g (x : sqMBranches J m k N u) := sqMBroad (L:=L) x.y (1/20)
  have hc := sqMRegularProb (I:=I) (f:=f) (g:=g)
    (sqMBranchesCover hδ hd hu he) (Fintype.card I / 2)
    (show (0:ℝ) ≤ 10/m by positivity)
  refine (SqPrProb_mono ?_).trans hc
  intro C h hr
  apply h
  intro x hx
  have hh := hr x (sqMBroadMany hx)
  by_contra! hbad
  have hl := sqMBroadBound (Y:=x.y) hτ (fun i j hij => (hbad i j hij).le)
  have hb : (10:ℝ)/m ≤ 4*(1/(m:ℝ)+1/m) := hh.trans hl
  have hm : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  field_simp at hb
  norm_num at hb

end



section
open Finset
open scoped Classical BigOperators

variable {G J B I : Type} [AddCommGroup G] [Fintype J] [Fintype B] [Fintype I]
    {k m L N W : ℕ} {u σ τ : ℝ} {a : Fin k → G} {s : G}
    {π : G →+ UnitAddCircle} {Z : G →+ (J → UnitAddCircle)}
    {A : G →+ (B → UnitAddCircle)} {C : I → sqMRow B L}

def sqMLow (π : G →+ UnitAddCircle) (Z : G →+ (J → UnitAddCircle))
    (A : G →+ (B → UnitAddCircle)) (σ τ : ℝ) (c : G) : Prop :=
  π c = 0 ∧ sqMAngular (Z c) ≤ 4*σ ∧ sqMAngular (A c) ≤ τ

lemma sqMLowZero (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) : sqMLow π Z A σ τ 0 := by
  simp [sqMLow,sqMAngular,hσ,hτ]

lemma sqMLowNeg {c : G} (h : sqMLow π Z A σ τ c) : sqMLow π Z A σ τ (-c) := by
  simpa only [sqMLow,map_neg,neg_eq_zero,sqMAngular,Pi.neg_apply,norm_neg] using h

def sqMFeed (π : G →+ UnitAddCircle) (Z : G →+ (J → UnitAddCircle))
    (A : G →+ (B → UnitAddCircle)) (C : I → sqMRow B L) (σ : ℝ) : Prop :=
  ∀ c, π c = 0 → sqMAngular (Z c) ≤ σ →
    sqMAngular (fun b => SqMdEval (A c) (C b)) ≤ 1/16000

lemma sqMLowNear {e : ℤ} {c : G} {n : Fin k → ℤ}
    (hu : ∀ b, W * ‖A s b‖ ≤ u)
    (he : sqMForm a n = c + e • s)
    (hw : 2*|e| ≤ (W:ℤ)) (b : B) :
    ‖A c b - sqMForm (A ∘ a) n b‖ ≤ u := by
  rw [sqMFormMap,he,map_add,map_zsmul,Pi.add_apply,Pi.smul_apply,
    sub_add_cancel_left,norm_neg]
  refine (norm_zsmul_le _ _).trans (le_trans ?_ (hu b))
  exact mul_le_mul_of_nonneg_right
    (by rw [Int.norm_eq_abs]; exact_mod_cast (show |e| ≤ (W:ℤ) by omega)) (norm_nonneg _)

lemma sqMLowCount {S : Finset (Fin k → ℤ)}
    {χ : (Fin k → ℤ) → G} {e : (Fin k → ℤ) → ℤ}
    (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hu : ∀ b, W * ‖A s b‖ ≤ u)
    (hS : S ⊆ sqMVec (Fin k) N)
    (he : ∀ x ∈ S, sqMForm a x = χ x + e x • s)
    (hw : ∀ x ∈ S, 2 * |e x| ≤ (W:ℤ))
    (hπ : ∀ x ∈ S, π (χ x) = 0)
    (hcost : ∀ x ∈ S, sqMAngular (Z (χ x)) ≤ σ)
    (hrich : sqMRich k m N u τ C) (hfeed : sqMFeed π Z A C σ) :
    S.card ≤ m * (sqMLargeDifference S χ (sqMLow π Z A σ τ)).card := by
  apply sqMDifferenceCount (sqMLowZero hσ hτ) (fun _ h => sqMLowNeg h)
  intro w h
  let x : sqMBranches B m k N u := {
    a := A ∘ a
    y := fun i => A (χ (w i))
    p := w
    hp := fun i => hS (h i)
    near := fun i => sqMLowNear hu (he _ (h i)) (hw _ (h i))
  }
  obtain ⟨i,j,hij,hpair⟩ := hrich x
    (fun i => hfeed _ (hπ _ (h i)) (hcost _ (h i)))
  refine ⟨i,j,hij,?_,?_,?_⟩
  · rw [map_sub,hπ _ (h i),hπ _ (h j),sub_zero]
  · rw [map_sub]
    refine (sqMAngularSub _ _).trans ?_
    linarith only [hcost _ (h i),hcost _ (h j)]
  · rw [map_sub]; exact hpair

end



section
open Finset
open scoped Classical BigOperators

variable {G J B I : Type} [AddCommGroup G] [Fintype J] [Fintype B] [Fintype I]
    {k m L N W R z : ℕ} {u σ τ : ℝ} {a : Fin k → G} {s : G}
    {π : G →+ UnitAddCircle} {Z : G →+ (J → UnitAddCircle)}
    {A : G →+ (B → UnitAddCircle)} {C : I → sqMRow B L}

lemma sqMFeedOfInj [Nonempty J] [Nonempty I] {f : I → J} (hf : Function.Injective f)
    (h : ∀ c, π c = 0 → ∀ i, Z c (f i) = SqMdEval (A c) (C i))
    (hsize : σ * (Fintype.card J:ℝ) ≤ 1/16000 * (Fintype.card I:ℝ)) :
    sqMFeed π Z A C σ := by
  intro c hc hz
  simp only [sqMAngular,Fintype.expect_eq_sum_div_card] at hz ⊢
  rw [div_le_iff₀ (by positivity : 0 < (Fintype.card J:ℝ))] at hz
  rw [div_le_iff₀ (by positivity : 0 < (Fintype.card I:ℝ))]
  simp only [← h c hc]
  refine le_trans ?_ (hz.trans hsize)
  have he : (∑ j ∈ univ.image f, ‖Z c j‖^2) = ∑ i, ‖Z c (f i)‖^2 := sum_image hf.injOn
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

structure sqMMixer (π : G →+ UnitAddCircle) (Z : G →+ (J → UnitAddCircle))
    (A : G →+ (B → UnitAddCircle)) (C : I → sqMRow B L)
    (s : G) (k R W m z : ℕ) (u σ τ : ℝ) : Prop where
  pos : 1 ≤ (R:ℝ)
  allCost : 0 ≤ σ
  baseCost : 0 ≤ τ
  mesh : ∀ b, W * ‖A s b‖ ≤ u
  price : 1728 * sqMFramePrice k * m ≤ (R:ℝ)
  rich : sqMRich k m (R^900) u τ C
  feed : sqMFeed π Z A C σ
  detect : sqMDetect π s (((k:ℤ)+1)*SqMxHeight k (2*R^900)*W)
  sparse : SqMxSparse (Option (Option (Fin k))) Z (sqMLow π Z A σ τ) (SqMxHeight k (2*R^900)) z
  isolate : sqMIsolate π Z z ((k:ℝ)*(1/(R:ℝ)^520)*(1/2))

lemma sqMMixerStable (h : sqMMixer π Z A C s k R W m z u σ τ)
    {S : Finset (Fin k → ℤ)}
    (hS : S ⊆ sqMVec (Fin k) (R^900)) (hne : S.Nonempty)
    (hc : ∀ x ∈ S, ∃ c : G, ∃ e : ℤ,
      sqMForm a x = c + e • s ∧ 2 * |e| ≤ (W:ℤ) ∧ π c = 0 ∧ sqMAngular (Z c) ≤ σ) :
    sqMStable a s W R S := by
  choose! χ e he hw hπ hcost using hc
  have hh := sqMLowCount h.allCost h.baseCost h.mesh hS he hw hπ hcost h.rich h.feed
  refine sqMStableOfDifferences h.pos hS hne he hw hπ (sqMLowZero h.allCost h.baseCost)
    ?_ h.detect h.sparse h.isolate
  have pp : 0 ≤ 1728 * sqMFramePrice k := by unfold sqMFramePrice; positivity
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) pp) ?_
  rw [Nat.cast_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.price (Nat.cast_nonneg _)

end



section
open Finset
open scoped Classical BigOperators

variable {G J B I E : Type} [AddCommGroup G] [Fintype J] [Fintype B] [Fintype I] [Fintype E]
    [Nonempty J] [Nonempty E] {k m L N W R z d D H : ℕ} [NeZero D]
    {u σ τ θ : ℝ} {a : Fin k → G} {s : G}
    {π : G →+ UnitAddCircle} {Z : G →+ (J → UnitAddCircle)}
    {A : G →+ (B → UnitAddCircle)} {C : I → sqMRow B L}

set_option maxRecDepth 65536 in
lemma sqMLineStable (h : sqMMixer π Z A C s k R W m z u σ τ)
    (hh : (0:ℝ) < H) (hπ : π s = SqMxMod (1/H))
    (ha : ∀ i, H • π (a i) = 0)
    (j : Fin d) (y : SqMdDraw J D) (v : Fin k → J → UnitAddCircle) (g : Fin k → UnitAddCircle)
    {l r : Fin N}
    (f : sqMDraws (SqMdDraw J D) E d × Fin N → Fin k → UnitAddCircle)
    (hf : ∀ w i, f w i = sqMLine (v i) (π (a i)) (g i) ((sqMChange j y w.1).1, w.2))
    (hD : 2 ≤ D) (hl : 0 < (Icc l r).card) (ht : 1 < (R:ℝ)^6000)
    (hw : (H:ℝ)*R^6000 ≤ W*(Icc l r).card) (hd : 1 < d)
    (hv : ∀ i, sqMAngular (v i - Z (a i)) ≤ θ)
    (hp : 2*(2*(Real.log ((R:ℝ)^6000) / ↑(d-1:ℕ) + (k:ℝ)^2 * (↑(R^900:ℕ):ℝ)^2 * θ)
      + (W:ℝ)^2 * sqMAngular (Z s)) ≤ σ) :
    sqMStable a s W R (sqMLarge (univ ×ˢ Icc l r) f (R^900) (1/(R:ℝ)^6000)) := by
  apply sqMMixerStable h (filter_subset _ _)
  · apply sqMLargeNonempty (univ_nonempty.product (card_pos.mp hl))
    have aux (x : ℝ) (hx : 1 < x) : 1/x < 1 :=
      (div_lt_iff₀ (zero_lt_one.trans hx)).mpr (by rwa [one_mul])
    exact aux _ ht
  intro n hn
  obtain ⟨c,e,he,hb,hc,hz⟩ :=
    sqMLineLarge hh hπ ha j y v g f hf hD hl (zero_lt_one.trans ht) hw hn
  refine ⟨c,e,he,hb,hc,?_⟩
  have hn' := sqMVecSpec.mp (mem_filter.mp hn).1
  refine (sqMAngularCorrect hn' hv he hb).trans (le_trans ?_ hp)
  have hc' : sqMAngular (sqMForm v n) ≤ Real.log ((R:ℝ)^6000)/↑(d-1:ℕ) := by
    rw [le_div_iff₀ (by exact_mod_cast (show 0 < d-1 by omega) : (0:ℝ) < ↑(d-1:ℕ)),mul_comm]
    exact hz.le
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_left hc' _) (by norm_num)) _) (by norm_num)

end



section
open Finset
open scoped Classical BigOperators

variable {X J B I E Ω : Type} [AddCommGroup X] [Fintype J] [Fintype B] [Fintype I] [Fintype E]
    [Nonempty J] [Nonempty E] {m F N W R z d D H : ℕ} [NeZero D]
    {u σ τ θ : ℝ} {a : X →+ UnitAddCircle}
    {π : (X →+ UnitAddCircle) →+ UnitAddCircle}
    {Z : (X →+ UnitAddCircle) →+ (J → UnitAddCircle)}
    {A : (X →+ UnitAddCircle) →+ (B → UnitAddCircle)} {C : I → sqMRow B F}
    {P : SqTrLaw} {b : P.ι → X →+ UnitAddCircle} {f : P.ι → Ω → UnitAddCircle}
    {q : sqMDraws (SqMdDraw J D) E d × Fin N → Ω}

structure sqMLinearLevel (P : SqTrLaw) (f : P.ι → Ω → UnitAddCircle)
    (b : P.ι → X →+ UnitAddCircle) (q : sqMDraws (SqMdDraw J D) E d × Fin N → Ω)
    (π : (X →+ UnitAddCircle) →+ UnitAddCircle)
    (Z : (X →+ UnitAddCircle) →+ (J → UnitAddCircle))
    (v : P.ι → J → UnitAddCircle) (g : P.ι → UnitAddCircle) (H : ℕ) (θ : ℝ) : Prop where
  grid : ∀ i ∈ P.good, H • π (b i) = 0
  cost : ∀ i ∈ P.good, sqMAngular (v i - Z (b i)) ≤ θ
  line : ∀ i ∈ P.good, ∀ w, f i (q w) = sqMLine (v i) (π (b i)) (g i) (w.1.1,w.2)

set_option maxRecDepth 65536 in
structure sqMLevelCost (π : (X →+ UnitAddCircle) →+ UnitAddCircle)
    (Z : (X →+ UnitAddCircle) →+ (J → UnitAddCircle))
    (a : X →+ UnitAddCircle) (R W d H N : ℕ) (θ σ : ℝ) : Prop where
  large : 1 < (R:ℝ)^6000
  mesh : (0:ℝ) < H
  step : π a = SqMxMod (1/H)
  length : 0 < N
  draws : 1 < d
  width : (H:ℝ)*R^6000 ≤ (W:ℝ)*((1/(R:ℝ)^2000)*N)
  energy : ∀ k : ℕ, k ≤ 1100 →
    2*(2*(Real.log ((R:ℝ)^6000)/↑(d-1:ℕ) + (k:ℝ)^2 * (↑(R^900:ℕ):ℝ)^2 * θ)
      + (W:ℝ)^2 * sqMAngular (Z a)) ≤ σ

set_option maxRecDepth 65536 in
lemma sqMStableLevel {v : P.ι → J → UnitAddCircle} {g : P.ι → UnitAddCircle}
    (hD : 2 ≤ D)
    (hs : sqMLinearLevel P f b q π Z v g H θ)
    (hc : sqMLevelCost π Z a R W d H N θ σ)
    (hm : ∀ k ≤ 1100, sqMMixer π Z A C a k R W m z u σ τ)
    (k : ℕ) (hk : k ≤ 1100) (t : Fin k → P.ι) (ht : ∀ i, t i ∈ P.good)
    (j : Fin d) (y : SqMdDraw J D) (l r : Fin N)
    (hl : (1/(R:ℝ)^2000)*N ≤ ((Icc l r).card:ℝ)) :
    sqMStable (b ∘ t) a W R (sqMLarge (univ ×ˢ Icc l r)
      (sqMLargeTest P f t j y q) (R^900) (1/(R:ℝ)^6000)) := by
  have hr := (hm k hk).pos
  have hr' : 0 < (R:ℝ) := by linarith
  have hn := hc.length
  have hl' : 0 < (Icc l r).card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (1/(R:ℝ)^2000)*N) hl)
  exact sqMLineStable (hm k hk) hc.mesh hc.step (fun i => hs.grid _ (ht i))
    j y (v ∘ t) (g ∘ t) _ (fun w i => hs.line _ (ht i) _) hD hl' hc.large
    (hc.width.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))) hc.draws
    (fun i => hs.cost _ (ht i)) (hc.energy k hk)

end


section
open Finset
open scoped Classical BigOperators

variable {X J E Ω : Type} [AddCommGroup X] [Fintype J] [Fintype E]
    [Nonempty J] [Nonempty E] {N d D H R : ℕ} [NeZero D]
    {θ : ℝ} {a : X →+ UnitAddCircle}
    {π : (X →+ UnitAddCircle) →+ UnitAddCircle}
    {Z : (X →+ UnitAddCircle) →+ (J → UnitAddCircle)}
    {P : SqTrLaw} {b : P.ι → X →+ UnitAddCircle} {f : P.ι → Ω → UnitAddCircle}
    {q : sqMDraws (SqMdDraw J D) E d × Fin N → Ω}

noncomputable def sqMDefect (Z : (X →+ UnitAddCircle) →+ (J → UnitAddCircle))
    (b : X →+ UnitAddCircle) (x : J → ℝ) : J → UnitAddCircle := Z b + SqMxMod ∘ x

lemma sqMDefectCost {x : J → ℝ} (h : (𝔼 b, (x b)^2) ≤ θ) :
    sqMAngular (sqMDefect Z a x - Z a) ≤ θ := by
  rw [sqMDefect, add_sub_cancel_left]
  refine le_trans (expect_le_expect (fun i _ => ?_)) h
  exact (pow_le_pow_left₀ (norm_nonneg _) (SqMxModNorm (x i)) 2).trans (sq_abs _).le

lemma sqMRealShiftsOfLetters {x : P.ι → J → ℝ} {ψ : P.ι → sqMDraws (SqMdDraw J D) E d → ℝ}
    (hψ : ∀ t ∈ P.good, ∀ w, ψ t w = SqMdEval (x t) w.1)
    (hx : ∀ t ∈ P.good, (𝔼 b, (x t b)^2) ≤ θ)
    (hcost : (d:ℝ)^2 * ((D:ℝ)^2 * (4*θ)) ≤ (1/(R:ℝ)^958)^2) :
    sqMRealShifts P ψ R := by
  intro r hr t ht
  let v (y : SqMdDraw J D) := SqMdEps y.2 • (x r y.1 - x t y.1)
  refine ⟨v,?_,?_⟩
  · intro w
    simp only [hψ r hr,hψ t ht,SqMdEval,←sum_sub_distrib,v,smul_sub]
  · have hb : (𝔼 i, (x r i - x t i)^2) ≤ 4*θ := by
      calc
        _ ≤ 𝔼 i, 2*((x r i)^2 + (x t i)^2) := expect_le_expect fun i _ => by
          nlinarith [sq_nonneg (x r i + x t i)]
        _ ≤ _ := by
          rw [← mul_expect,expect_add_distrib]
          linarith only [hx r hr,hx t ht]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hcost
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
    rw [SqMdExpectProd,mul_expect]
    refine expect_le_expect fun i _ => expect_le univ_nonempty fun e _ => ?_
    rw [← mul_pow]
    exact SqMdEps_sq _ _

lemma sqMRowLine (w : Fin d → SqMdDraw J D) (n : Fin N) (U : J → X)
    (a : X →+ UnitAddCircle) (g : UnitAddCircle) (x : J → ℝ) (o y : X)
    (hz : Z a = a ∘ U) (hp : π a = a y) :
    a (o + SqMdEval U w + n.val • y) + g + SqMxMod (SqMdEval x w) =
      sqMLine (sqMDefect Z a x) (π a) (a o + g) (w,n) := by
  simp only [sqMLine,sqMDefect,hz,hp,SqMdEval,map_sum,map_add,map_nsmul,
    Pi.add_apply,Function.comp_apply,smul_add,map_zsmul,sum_add_distrib]
  abel

lemma sqMLinearOfDisplay {φ : P.ι → Ω → ℝ} {g : P.ι → UnitAddCircle}
    {row : Ω → X} {l : Ω → ℕ} {i : ℕ} {x : P.ι → J → ℝ}
    {U : J → X} {o y : X}
    (h : sqMDisplay P g b f φ row l i)
    (hl : ∀ w, l (q w) = i)
    (hrow : ∀ w, row (q w) = o + SqMdEval U w.1.1 + w.2.val • y)
    (hφ : ∀ t ∈ P.good, ∀ w, φ t (q w) = SqMdEval (x t) w.1.1)
    (hx : ∀ t ∈ P.good, (𝔼 j, (x t j)^2) ≤ θ)
    (hp : ∀ a, π a = a y) (hz : ∀ a, Z a = a ∘ U)
    (hg : ∀ t ∈ P.good, H • π (b t) = 0) :
    sqMLinearLevel P f b q π Z (fun t => sqMDefect Z (b t) (x t))
      (fun t => b t o + g t) H θ := by
  refine ⟨hg,fun t ht => sqMDefectCost (hx t ht),?_⟩
  intro t ht w
  rw [h t ht _ (hl w).ge, hrow,hφ t ht]
  exact sqMRowLine _ _ _ _ _ _ _ _ (hz _) (hp _)

end



section
open Finset
open scoped Classical BigOperators

variable {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
    {A Ω : Type} [Fintype A] [Fintype Ω]
    {P : SqTrLaw} {f : P.ι → Ω → UnitAddCircle}
    {b : ∀ i, P.ι → X i →+ UnitAddCircle} {L : ∀ i, X i →+ ℤ}
    {e : ℕ → ℝ} {K R : ℕ} {W N : ℕ → ℕ} {q : ∀ i, A × Fin (N i) → Ω}
    {l : Ω → ℕ} {ψ : P.ι → A → ℝ} {φ : P.ι → Ω → ℝ} {δ : ℝ}

lemma sqMDisintegrateBounds (hd : sqMDisintegrate K q)
    (hl : ∀ i ≤ K, ∀ y, l (q i y) = i) {C : Ω → Prop} {U : ℝ} {i j : ℕ}
    (hj : j ≤ K) (hK : K+1=R^100) (hu : 0 ≤ U)
    (h : ∀ z, z ≤ j → SqPrProb (C ∘ q z) ≤ U) :
    SqPrProb (sqMRestrict l i j C) ≤ U ∧
      (R:ℝ)^100 * SqPrProb (sqMRestrict l j j C) ≤ U := by
  constructor
  · exact sqMDisintegrateUpper hd hl C (fun _ => 1) hj hu (fun z _ hz => h z hz)
  · have hh := sqMDisintegrateOne hd hl C (fun _ => 1) hj
    rw [show (K:ℝ)+1 = (R:ℝ)^100 by exact_mod_cast hK] at hh
    exact hh.trans_le (h _ le_rfl)

lemma sqMRate.both (h : sqMRate P f b L e W R K q ψ δ)
    (hres : sqMRestriction P b L e W K) (hd : sqMDisintegrate K q)
    (hl : ∀ i ≤ K, ∀ y, l (q i y) = i) (hn : ∀ i ≤ K, 0 < N i)
    (hr : 1 ≤ (R:ℝ)) (hK : K+1=R^100) (i j : ℕ) (hj : j ≤ K) :
    sqMLayerBound P f (b j) l (sqMLabel (L j) (e j)) i j R (W j) δ 1 ∧
    sqMLayerBound P f (b j) l (sqMLabel (L j) (e j)) j j R (W j) δ ((R:ℝ)^100) := by
  have hh (k : ℕ) (hk : k ≤ 1100) (z : Fin k → P.ι) (hz : ∀ t, z t ∈ P.good) :=
    sqMDisintegrateBounds (C:=sqMWindows P f z (2*δ)) (i:=i) hd hl hj hK
      (U:=sqMPopulation R (sqMWindowVol P b L e W R j z))
      (by unfold sqMPopulation sqMWindowVol sqMVol; positivity)
      (by
        intro a ha
        have hδ : 1/(R:ℝ)^2000 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hr)
        exact (sqMMeanAll (hn a (ha.trans hj)) hδ (h.mass _ (ha.trans hj) k hk z hz)).trans
          (hres.estimate R ha hj hz))
  constructor
  · intro k hk z hz
    rw [one_mul]
    exact (hh k hk z hz).1
  · exact fun k hk z hz => (hh k hk z hz).2

lemma sqMRate.perturbation (h : sqMRate P f b L e W R K q ψ δ)
    (hres : sqMRestriction P b L e W K) (hd : sqMDisintegrate K q)
    (hl : ∀ i ≤ K, ∀ y, l (q i y) = i) (hn : ∀ i ≤ K, 0 < N i)
    (hr : 1 ≤ (R:ℝ))
    (hind : ∀ i ≤ K, ∀ t ∈ P.good, ∀ x, φ t (q i x) = ψ t x.1)
    (i j : ℕ) (hj : j ≤ K) :
    sqMLayerMoment P f φ (b j) l (sqMLabel (L j) (e j)) i j R (W j) δ := by
  intro k hk z hz r hr' t ht
  let C := sqMWindows P f z (2*δ)
  let F : Ω → ℝ := fun w => (φ r w - φ t w)^2
  refine sqMDisintegrateUpper (i:=i) hd hl C F hj
    (by unfold sqMPopulation sqMVol; positivity) ?_
  intro a _ ha
  have hk' := ha.trans hj
  have hh := h.moment a hk' k hk z hz r hr' t ht
  have hδ : 1/(R:ℝ)^2000 ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ hr)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hres.estimate R ha hj hz) (sq_nonneg _))
  have he : (fun y => sqMOn C F (q a y)) =
      sqMOn (C ∘ q a) (fun y => (ψ r y.1 - ψ t y.1)^2) := by
    funext y
    simp only [sqMOn,F,hind a hk' r hr',hind a hk' t ht,Function.comp_apply]
  rw [he]
  exact sqMMeanAll (hn _ hk') hδ hh

end




section
open Finset
open scoped Classical BigOperators

variable {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
    {A Ω : Type} [Fintype A] [Fintype Ω]
    {P : SqTrLaw} {f : P.ι → Ω → UnitAddCircle}
    {b : ∀ i, P.ι → X i →+ UnitAddCircle} {L : ∀ i, X i →+ ℤ}
    {e : ℕ → ℝ} {K R : ℕ} {W N : ℕ → ℕ} {q : ∀ i, A × Fin (N i) → Ω}
    {l : Ω → ℕ} {ψ : P.ι → A → ℝ} {φ : P.ι → Ω → ℝ} {δ : ℝ}

theorem sqMStratify [Nonempty A] {D I : Type} [Fintype I] [Fintype D]
    {g : P.ι → UnitAddCircle}
    (row : ∀ i, Ω → X i) (a : ℕ → ℝ)
    {n u : ℕ} {B : ℝ} {v : Ω → D → ℤ} {x : I → Ω} {T : Finset I}
    (hr : 8*(15^1100) < R) (hu : 0 < u) (htot : 1000*u ≤ T.card) (hl : ∀ w, l w ≤ K)
    (hK : K+1=R^100) (hg : 1/2 ≤ P.prob P.good) (h : sqMFlat P g (R^998))
    (hres : sqMRestriction P b L e W K)
    (hrough : ∀ i ≤ K, SqTwRough (sqMMaxDet R * R) (Nat.card (L i).ker))
    (hδ : 3*δ ≤ 1/(R:ℝ)^958) (hδ' : 3*δ ≤ (1/(R:ℝ)^930)/2)
    (ho : sqMObserved v l x T K R n u B δ)
    (hf : ∀ t ∈ P.good, sqMObservedPhase v x T (B/2) (f t))
    (hφ : ∀ r ∈ P.good, ∀ t ∈ P.good, ∀ w, |φ r w - φ t w| ≤ 1/16)
    (hdisp : ∀ i ≤ K, sqMDisplay P g (b i) f φ (row i) l i)
    (hsmall : ∀ i ≤ K, ∀ w, i < l w →
      2*(W i:ℝ) * |(L i (row i w):ℝ)*e i| ≤ δ)
    (hfib : ∀ i ≤ K, sqMFiber P l i R (N i) (q i) φ ψ (row i) (L i) (e i) (a i) δ (W i))
    (hd : sqMDisintegrate K q)
    (hpop : sqMRate P f b L e W R K q ψ δ) :
    ∃ i ≤ K, 200*u ≤ sqMCumul T (l ∘ x) i ∧ sqMCumul T (l ∘ x) i ≤ 801*u ∧
       sqMResult P (b i) (L i) R (W i) (e i) := by
  have hr' := (sqMRealLarge hr).le
  have hpos := fun i hi => (hfib i hi).positive
  have hlev := fun i hi => (hfib i hi).level
  have hb := hpop.both hres hd hlev hpos hr' hK
  exact sqMReduce b L row W N e a q φ ψ hr hu htot hl hg h hres.onto hres.positive
    hres.width hrough hδ hδ' ho hf hφ hdisp hsmall hfib
    (fun i j _ hj => (hb i j hj).1)
    (fun i j _ hj => hpop.perturbation hres hd hlev hpos hr'
      (fun z hz => (hfib z hz).independent) i j hj)
    (fun i hi => (hb i i hi).2)
    (fun i hi => hpop.interval hres hr' hlev hi)
end




section
open Finset
open scoped Classical BigOperators

variable {X : ℕ → Type} [∀ i, AddCommGroup (X i)]
    {J B I E Ω : Type} [Fintype J] [Fintype B] [Fintype I] [Fintype E] [Fintype Ω]
    [Nonempty J] [Nonempty E]
    {m F K R z d D : ℕ} [NeZero D] {H N W : ℕ → ℕ}
    {u σ τ θ δ : ℝ} {e : ℕ → ℝ} {L : ∀ i, X i →+ ℤ}
    {π : ∀ i, (X i →+ UnitAddCircle) →+ UnitAddCircle}
    {Z : ∀ i, (X i →+ UnitAddCircle) →+ (J → UnitAddCircle)}
    {A : ∀ i, (X i →+ UnitAddCircle) →+ (B → UnitAddCircle)} {C : I → sqMRow B F}
    {P : SqTrLaw} {b : ∀ i, P.ι → X i →+ UnitAddCircle} {f : P.ι → Ω → UnitAddCircle}
    {q : ∀ i, sqMDraws (SqMdDraw J D) E d × Fin (N i) → Ω}
    {φ : P.ι → Ω → ℝ} {g : P.ι → UnitAddCircle}
    {row : ∀ i, Ω → X i} {l : Ω → ℕ} {x : P.ι → J → ℝ}
    {U : ∀ i, J → X i} {o y : ∀ i, X i} {ψ : P.ι → sqMDraws (SqMdDraw J D) E d → ℝ}

theorem sqMRateMixer
    (hD : 2 ≤ D) (hr : 1000 ≤ (R:ℝ)) (hδ : 0 < δ)
    (hw : 1100*(↑(R^900:ℕ)*(2*δ)) ≤ 1/16)
    (hψ : ∀ t ∈ P.good, ∀ w, ψ t w = SqMdEval (x t) w.1)
    (hx : ∀ t ∈ P.good, (𝔼 b, (x t b)^2) ≤ θ)
    (hcost : (d:ℝ)^2 * ((D:ℝ)^2 * (4*θ)) ≤ (1/(R:ℝ)^958)^2)
    (hdisp : ∀ i ≤ K, sqMDisplay P g (b i) f φ (row i) l i)
    (hl : ∀ i ≤ K, ∀ w, l (q i w) = i)
    (hind : ∀ i ≤ K, ∀ t ∈ P.good, ∀ w, φ t (q i w) = ψ t w.1)
    (hrow : ∀ i ≤ K, ∀ w, row i (q i w) = o i + SqMdEval (U i) w.1.1 + w.2.val • y i)
    (hp : ∀ i ≤ K, ∀ a, π i a = a (y i)) (hz : ∀ i ≤ K, ∀ a, Z i a = a ∘ U i)
    (hg : ∀ i ≤ K, ∀ t ∈ P.good, H i • π i (b i t) = 0)
    (hc : ∀ i ≤ K, sqMLevelCost (π i) (Z i) (sqMLabel (L i) (e i)) R (W i) d (H i) (N i) θ σ)
    (hm : ∀ i ≤ K, ∀ k ≤ 1100,
      sqMMixer (π i) (Z i) (A i) C (sqMLabel (L i) (e i)) k R (W i) m z u σ τ) :
    sqMRate P f b L e W R K q ψ δ := by
  refine sqMRateOfSpectral (lt_trans Nat.zero_lt_one (hc 0 (Nat.zero_le _)).draws)
    hr hδ hw ?_ (sqMRealShiftsOfLetters hψ hx hcost)
  intro i hi
  have he := sqMLinearOfDisplay (hdisp i hi) (hl i hi) (hrow i hi)
    (fun t ht w => (hind i hi t ht w).trans (hψ t ht w.1)) hx (hp i hi) (hz i hi) (hg i hi)
  exact sqMStableLevel hD he (hc i hi) (hm i hi)

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {R : ℕ}

def sqMCodeBaseRead (h : SqTwKills A m ρ) (r : ℕ) (b : E → J) :
    (sqMCode h r →+ UnitAddCircle) →+ (E → UnitAddCircle) :=
  AddMonoidHom.mk' (fun c => sqMCodeZ h r c ∘ b) (fun _ _ => rfl)

def sqMCodeReady (T : SqAnTower) (h : SqTwKills A m ρ) (j P R d : ℕ) : Prop :=
  ∃ (b k L z n : ℕ) (u σ τ : ℝ) (base : Fin b ⊕ Fin b → J)
    (C : Fin k → sqMRow (Fin b ⊕ Fin b) L),
    (∀ i ≤ T.K, let l := T.level j i
                 let r := T.ratio l T.V
                 sqMLevelCost (sqMCodePi h r) (sqMCodeZ h r)
                   (sqMLabel (sqMCodeL h r) (T.pitch m P l))
                   R (T.window P l) d (T.grid P l) (T.N j i) (1/(R:ℝ)^1950) σ) ∧
    ∀ i ≤ T.K, ∀ e ≤ 1100, let l := T.level j i
                             let r := T.ratio l T.V
                             sqMMixer (sqMCodePi h r) (sqMCodeZ h r) (sqMCodeBaseRead h r base)
                               C (sqMLabel (sqMCodeL h r) (T.pitch m P l)) e R
                               (T.window P l) n z u σ τ

theorem sqMCodeReady.rate [Nonempty J] (h : SqTwKills A m ρ)
    (c : sqMCodeScale T m P R j) (hm : 0 < m)
    (hs : sqMCodeSize J R d B) (hc : sqMCodeReady T h j P R d)
    (p : SqTrLaw) (a : p.ι → SqTwQuot A →+ UnitAddCircle) (n : p.ι → ℤ)
    (g : p.ι → UnitAddCircle) (x : p.ι → J → ℝ)
    (hx : ∀ t ∈ p.good, (∑ b, (x t b)^2) ≤ 1/(R:ℝ)^960) :
    sqMRate p (fun t => sqMCodeTest T h P j (a t) (n t) (g t) (x t))
      (fun i t => sqMCodeAt T h P (T.level j i) (a t) (n t))
      (fun i => sqMCodeL h (T.ratio (T.level j i) T.V))
      (fun i => T.pitch m P (T.level j i)) (fun i => T.window P (T.level j i))
      R T.K (T.atLevel J d B j) (fun t w => SqMdEval (x t) w.1) (1/(R:ℝ)^975) := by
  obtain ⟨b,k,L,z,v,u,σ,τ,base,C,hl,hmix⟩ := hc
  have : NeZero B := ⟨(Nat.zero_lt_two.trans_le hs.lower).ne'⟩
  have : ∀ i, NeZero (T.N j i) := fun i => ⟨(T.N_pos j i).ne'⟩
  have hr := hs.high
  have hr' : 0 < (R:ℝ) := by linarith
  refine sqMRateMixer (E:=SqAnUnused T.K (T.N j)) (x:=x)
    (l:=fun w => w.2.val)
    (U:=fun i => sqMCodeU h (T.ratio (T.level j i) T.V))
    (y:=fun i => sqMCodeY h (T.ratio (T.level j i) T.V))
    (o:=fun i => T.start (T.level j i) • sqMCodeY h (T.ratio (T.level j i) T.V))
    hs.lower (by linarith) (by positivity) hs.small.2.2.2 (fun _ _ _ => rfl)
    (fun t ht => hs.mean (hx t ht)) hs.cost
    (fun i _ => sqMCodeTest_display h P c.layer i p a n g x)
    (fun _ hi => T.atLevel_index j hi) ?_ (fun _ hi => sqMCodeRow_at h j hi)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ hi t _ => c.grid h hm hi (a t) (n t)) hl hmix
  intro i hi t _ w
  exact congrArg (SqMdEval (x t)) (T.atLevel_word j hi w)

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {R : ℕ}

lemma sqMCodeScale.relax (c : sqMCodeScale T m P R j) : 2 ≤ T.F :=
  (by decide : 2 ≤ 1000).trans c.gap

lemma sqMCodeScale.down (c : sqMCodeScale T m P R j)
    (hi : i ≤ l) (hl : l < T.V) :
    3*(T.R l:ℝ)/T.Q i ≤ 3*(T.R i:ℝ)/T.Q i := by
  rcases hi.eq_or_lt with rfl|hil
  · exact le_rfl
  have he : T.R l ≤ T.R i :=
    (Nat.le_mul_of_pos_left _ (pow_pos c.pos _)).trans (T.R_separate c.pos hil hl)
  gcongr

lemma sqMNormalized_height (hG : 0 < G)
    (c : sqMCodeScale T (sqMLayerMod T G j) P R j)
    (hj : j ≤ k) (hk : k < T.J) (hd : d ≤ T.t) (hB : B ≤ T.t) (σ : E → ℤ)
    (w : T.Sample E d B k) (hi : i ≤ T.index k w.2) :
    |(sqMNormalized T G j k i σ w:ℝ)| ≤
      3*(T.R (T.index k w.2):ℝ)/T.Q i * sqMLayerMod T G j := by
  have he := T.grid_label c.two c.relax hk (sqMLayerMod_pos hG T k) hd hB σ w hi rfl
  rw [sqMNormalized,mul_assoc,Int.cast_mul,Int.cast_natCast,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),sqMLayerMod_chain G hj hk.le,Nat.cast_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

lemma sqMNormalized_later (hG : 0 < G)
    (c : sqMCodeScale T (sqMLayerMod T G j) P R j)
    (hj : j ≤ k) (hk : k < T.J) (hd : d ≤ T.t) (hB : B ≤ T.t) (σ : E → ℤ)
    (w : T.Sample E d B k) (hi : i < T.index k w.2) :
    |(sqMNormalized T G j k i σ w:ℝ)| *
       ((sqMMaxError R (T.window P i):ℝ)*T.pitch (sqMLayerMod T G j) P i) ≤ 1/(R:ℝ)^1100 := by
  have hv := SqAnTower.index_valid hk w.2
  have ht := T.pitch_pos c.pos c.fine (sqMLayerMod_pos hG T j) (hi.trans hv).le
  exact (mul_le_mul_of_nonneg_right
    (sqMNormalized_height hG c hj hk hd hB σ w hi.le) (by positivity)).trans
    (T.grid_error c.height c.time c.gap c.fine (sqMLayerMod_pos hG T j) hi hv)

lemma sqMCodeScale.local_height (c : sqMCodeScale T m P R j)
    (hm : 0 < m) (hd : d ≤ T.t) (hB : B ≤ T.t) (w : T.Sample J d B j)
    (hi : i ≤ T.index j w.2) (h : SqTwKills A m ρ) :
    |(sqMCodeL h _ (sqMCodeRow T h j i w):ℝ)| ≤ 3*(T.R i:ℝ)/T.Q i * m := by
  refine (T.grid_label c.two c.relax c.layer hm hd hB ρ w hi
    (sqMCodeRow_label h c.layer w hi)).trans ?_
  exact mul_le_mul_of_nonneg_right (c.down hi (SqAnTower.index_valid c.layer w.2))
    (Nat.cast_nonneg _)

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {R : ℕ}

def sqMCodeMesh (T : SqAnTower) : Option (Option J) → ℕ
  | none => 4*T.t^2*T.R 0
  | some _ => 4*T.t^4

lemma sqMCodeScale.raw (c : sqMCodeScale T m P R j) (w : T.Sample J d B j) :
    |(T.raw j w:ℝ)| ≤ 2*(T.R 0:ℝ) := by
  let i := T.index j w.2
  have hi := SqAnTower.index_valid c.layer w.2
  have he : T.R i ≤ T.R 0 := by
    rcases (Nat.zero_le i).eq_or_lt with h|h
    · exact le_of_eq (congrArg T.R h.symm)
    exact (Nat.le_mul_of_pos_left _ (pow_pos c.pos _)).trans (T.R_separate c.pos h hi)
  have hz : (w.1.2 w.2).val ≤ T.start i := Nat.le_of_lt_succ (w.1.2 w.2).isLt
  have hh : T.Q i*T.digit j w ≤ 2*T.R 0 := by
    rw [SqAnTower.digit,mul_add,SqAnTower.start_mul hi.le]
    refine le_trans (Nat.add_le_add he ((Nat.mul_le_mul_left _ hz).trans_eq
      (SqAnTower.start_mul hi.le) |>.trans he)) (by omega)
  rw [SqAnTower.raw,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (by positivity)]
  exact_mod_cast hh

lemma sqMCodeScale.origin (c : sqMCodeScale T m P R j) : 0 < T.R 0 := by
  rw [T.R_eq]
  exact Nat.mul_pos (T.Q_pos _) (pow_pos c.pos _)

lemma sqMCodeScale.mesh (c : sqMCodeScale T m P R j) (x : Option (Option J)) :
    0 < sqMCodeMesh T x := by
  have := c.origin
  have := c.pos
  cases x <;> simp only [sqMCodeMesh] <;> positivity

lemma sqMCodeScale.mesh_sum (c : sqMCodeScale T m P R j)
    (hd : d ≤ T.t) (hB : B ≤ T.t) (w : T.Sample J d B j) :
    ∑ x, |(sqMCodeData T j w x:ℝ)| * (2/(sqMCodeMesh T x:ℝ)) ≤ 1/(T.t:ℝ) := by
  have ht : 2 ≤ (T.t:ℝ) := by exact_mod_cast c.two
  have ht' : 0 < (T.t:ℝ) := by linarith
  have hv : 0 < (T.R 0:ℝ) := Nat.cast_pos.mpr c.origin
  have hh := SqAnWord_length w.1.1
  rw [SqAnLength,Fintype.card_fin] at hh
  simp_rw [Int.norm_eq_abs] at hh
  have hb : (d:ℝ)*B ≤ (T.t:ℝ)^2 := by rw [pow_two];gcongr
  have hw : 1 + ∑ b, |(SqAnWord w.1.1 b:ℝ)| ≤ 2*(T.t:ℝ)^2 := by
    linarith only [hh,hb,one_le_pow₀ (show (1:ℝ) ≤ T.t by linarith) (n:=2)]
  rw [Fintype.sum_option,Fintype.sum_option]
  simp only [sqMCodeData,sqMCodeMesh,Int.cast_one,abs_one,←sum_mul,←add_mul]
  push_cast
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right (c.raw w) (by positivity))
    (mul_le_mul_of_nonneg_right hw (by positivity))) ?_
  field_simp
  nlinarith

lemma sqMCodeMesh_product (T : SqAnTower) :
    (∏ x : Option (Option J), sqMCodeMesh T x) =
      4*T.t^2*T.R 0*(4*T.t^4)^(Fintype.card J+1) := by
  rw [Fintype.prod_option]
  simp [sqMCodeMesh,Fintype.card_option]

end




section
open Finset Real
open scoped BigOperators Classical

variable {T : SqAnTower} {R m P j : ℕ} {C : ℝ}

def sqMOriginCost (J F : ℕ) : ℝ := 1+1000*F*(J+1:ℝ)
def sqMNetCost (J F : ℕ) (C : ℝ) : ℝ := 2+1101*(sqMOriginCost J F+10+6*C)

lemma sqMCodeScale.raw_cost (c : sqMCodeScale T m P R j)
    (hK : T.L = R^100) (hq : Real.log (T.Q T.V) ≤ (T.t:ℝ)) :
    Real.log (T.R 0) ≤ sqMOriginCost T.J T.F*T.t := by
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R from Nat.le_of_succ_le c.height)
  have he : T.exponent 0 = T.F*(T.J*R^100+1) := by
    have hv : 0 < T.V := Nat.mul_pos ((Nat.zero_le _).trans_lt c.layer) (Nat.succ_pos _)
    rw [SqAnTower.exponent,SqAnLevelPower,ite_eq_right hv.ne,Nat.sub_zero,SqAnTower.V,hK]
  have hw : (T.J:ℝ)*R^100+1 ≤ (T.J+1:ℝ)*R^100 := by
    linarith only [one_le_pow₀ hr (n:=100)]
  have hl : Real.log T.t ≤ 1000*(R:ℝ) := by
    rw [c.time,Nat.cast_pow,Real.log_pow]
    push_cast
    gcongr
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hp : (R:ℝ)^100*R ≤ T.t := by
    rw [←pow_succ,c.time,Nat.cast_pow]
    exact pow_le_pow_right₀ hr (by decide)
  have ht := c.pos
  have hQ := T.Q_pos T.V
  rw [T.R_eq,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,he]
  push_cast
  refine (add_le_add hq (mul_le_mul (mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg T.F)) hl (Real.log_natCast_nonneg _) (by positivity))).trans ?_
  unfold sqMOriginCost
  linarith only [mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 1000*(T.F:ℝ)*(T.J+1:ℝ))]

lemma sqMCodeScale.mesh_cost (c : sqMCodeScale T m P R j)
    (hK : T.L = R^100) (hq : Real.log (T.Q T.V) ≤ (T.t:ℝ))
    {D : ℕ} (hD : (D:ℝ)*Real.log T.t ≤ C*T.t) :
    Real.log ((4:ℝ)*T.t^2*T.R 0*(4*(T.t:ℝ)^4)^(D+1)) ≤
      (sqMOriginCost T.J T.F+10+6*C)*T.t := by
  have ht : 2 ≤ (T.t:ℝ) := by exact_mod_cast c.two
  have ht' : 0 < (T.t:ℝ) := by linarith
  have hv := c.origin
  have hf : Real.log 4 ≤ 2*Real.log T.t := by
    rw [←show ((2:ℕ):ℝ) = 2 by norm_num,←Real.log_pow]
    exact Real.log_le_log (by norm_num) (by nlinarith)
  have hlog := (Real.log_le_sub_one_of_pos ht').trans (sub_le_self _ zero_le_one)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  linarith only [c.raw_cost hK hq,hD,hf,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg D),hlog]

end




section
open Finset Real
open scoped BigOperators Classical

variable {T : SqAnTower} {R m P j n N : ℕ} {C B : ℝ}

lemma sqMCodeScale.net_cost (c : sqMCodeScale T m P R j)
    (hK : T.L = R^100) (hq : Real.log (T.Q T.V) ≤ (T.t:ℝ))
    {J : Type} [Fintype J] (hD : (Fintype.card J:ℝ)*Real.log T.t ≤ C*T.t) :
    (↑(Fintype.card (Fin (T.K+1) × Fin (T.K+1)) *
        (∏ x : Option (Option J), sqMCodeMesh T x)^1101 : ℕ):ℝ) ≤
          Real.exp (sqMNetCost T.J T.F C*T.t) := by
  have ht := c.pos
  have ho := c.origin
  have hv : T.K+1 ≤ T.t := by
    rw [c.time]
    exact hK.le.trans (Nat.pow_le_pow_right (by have := c.height; omega) (by decide))
  have hk : Real.log (↑(T.K+1):ℝ) ≤ T.t :=
    ((Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)).trans
      (by exact_mod_cast hv)
  rw [Fintype.card_prod,Fintype.card_fin,sqMCodeMesh_product]
  push_cast
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  push_cast at hk
  unfold sqMNetCost
  linarith only [c.mesh_cost hK hq hD,hk]

lemma sqMHitTail (hr : 0 < R) (hn : N ≤ n*R^1001) (hc : C ≤ (n:ℝ)*(Real.log R-2))
    (hb : B ≤ Real.exp C) :
    B*((N.choose n:ℝ)*(1/(R:ℝ)^1002)^n) ≤ Real.exp (-(n:ℝ)) := by
  have hh : (N:ℝ) ≤ n*Real.exp (1001*Real.log R) := by
    rw [←show ((1001:ℕ):ℝ) = 1001 by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
    exact_mod_cast hn
  have he : 1/(R:ℝ)^1002 = Real.exp (-(1002*Real.log R)) := by
    rw [Real.exp_neg,←show ((1002:ℕ):ℝ) = 1002 by norm_num,
      Real.exp_nat_mul,Real.exp_log (by positivity),one_div]
  refine (mul_le_mul hb (mul_le_mul_of_nonneg_right (SqPr_choose_exp hh) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [he,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [hc]

end




section
open Finset Real
open scoped BigOperators Classical

variable {T : SqAnTower} {W J : Type} [Fintype W] [Fintype J] [DecidableEq J]
    {R m P j n d B : ℕ} {C : ℝ}

def sqMRegularLayer (T : SqAnTower) (j R n : ℕ) (x : W → T.Sample J d B j) : Prop :=
  sqMUniform (sqMCodeData T j) (sqMLayerMask (K:=T.K) fun w => w.2.val)
    1101 n (1/(R:ℝ)^1002) (1/(R:ℝ)^975) x

lemma sqMCodeScale.delta (c : sqMCodeScale T m P R j) :
    1/(T.t:ℝ) ≤ 1/(R:ℝ)^975 := by
  have hr : 1 ≤ R := Nat.le_of_succ_le c.height
  have hp : R^975 ≤ T.t := (Nat.pow_le_pow_right hr (by decide : 975 ≤ 1000)).trans_eq c.time.symm
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hp)

lemma sqMCodeScale.regular [DecidableEq W] [Nonempty J] [NeZero B]
    (c : sqMCodeScale T m P R j)
    (hK : T.L = R^100) (hq : Real.log (T.Q T.V) ≤ (T.t:ℝ))
    (hD : (Fintype.card J:ℝ)*Real.log T.t ≤ C*T.t)
    (hd : d ≤ T.t) (hB : B ≤ T.t)
    (hn : Fintype.card W ≤ n*R^1001)
    (hc : sqMNetCost T.J T.F C*T.t ≤ (n:ℝ)*(Real.log R-2)) :
    SqAnProb (fun x : W → T.Sample J d B j => ¬sqMRegularLayer T j R n x) ≤
      Real.exp (-(n:ℝ)) := by
  have : ∀ i, NeZero (T.N j i) := fun i => ⟨(T.N_pos j i).ne'⟩
  have hp (x : Option (Option J)) : (0:ℝ) < (sqMCodeMesh T x:ℝ) :=
    Nat.cast_pos.mpr (c.mesh x)
  have he (x : Option (Option J)) : 1 < (sqMCodeMesh T x:ℝ)*(2/sqMCodeMesh T x) := by
    rw [mul_div_cancel₀ _ (hp x).ne']
    norm_num
  have hh := sqMUniformBound (I:=W) (sqMCodeData T j (J:=J) (d:=d) (B:=B))
    (sqMLayerMask (K:=T.K) fun w => w.2.val)
    1101 n (u:=1/(R:ℝ)^1002) (by positivity)
    (fun x => 2/(sqMCodeMesh T x:ℝ)) (sqMCodeMesh T)
    (fun x => div_pos (by norm_num) (hp x)) he (fun w => (c.mesh_sum hd hB w).trans c.delta)
  exact hh.trans (sqMHitTail (Nat.zero_lt_two.trans_le c.height) hn hc (c.net_cost hK hq hD))

lemma sqMRegularLayer.observed {x : W → T.Sample J d B j}
    (h : sqMRegularLayer T j R n x) (hR : 1101 ≤ R)
    (hn : R^982 ≤ n) {u : ℕ} (hu : n+n ≤ u) (S : Finset W) :
    sqMObserved (sqMCodeData T j) (fun w => w.2.val) x S T.K R n u
      ((R:ℝ)^6) (1/(R:ℝ)^975) := by
  have hr : 0 < R := by omega
  refine ⟨h,?_,by positivity,by positivity,hu⟩
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_assoc,←pow_add]
  have ht : 1101 * R ^ (6+975) ≤ n := by
    refine le_trans (Nat.mul_le_mul_right _ hR) ?_
    rw [← pow_succ']
    exact hn
  exact_mod_cast ht

end




section
open Finset Filter Real
open scoped BigOperators Classical

variable {J F R h n : ℕ} {C D : ℝ}

def sqMCount (t h : ℕ) := t/(4000*h)

structure sqMSampleBudget (J F R h : ℕ) (C D : ℝ) : Prop where
  height : 1101 ≤ R
  amp : 0 < h
  lower : R^982 ≤ sqMCount (R^1000) h
  sample : D*((R^1000:ℕ):ℝ)^2 ≤ (sqMCount (R^1000) h:ℝ)*R^1001
  cost : sqMNetCost J F C*((R^1000:ℕ):ℝ) ≤
    (sqMCount (R^1000) h:ℝ)*(Real.log R-2)
  small : D ≤ (R:ℝ)

lemma sqMCount_lower (hh : 0 < h) (hr : 4000*h ≤ R) :
    R^982 ≤ sqMCount (R^1000) h ∧ R^1000 ≤ sqMCount (R^1000) h*(8000*h) := by
  have hp : 0 < R := by omega
  have ht : 0 < 4000*h := by omega
  have hn : R^982 ≤ sqMCount (R^1000) h := by
    refine (Nat.le_div_iff_mul_le ht).mpr ?_
    exact (Nat.mul_le_mul_left _ hr).trans
      ((pow_succ R 982).symm.le.trans (Nat.pow_le_pow_right hp (by decide)))
  have he := Nat.mod_add_div (R^1000) (4000*h)
  have hc := Nat.mod_lt (R^1000) ht
  have hs : 1 ≤ R^1000/(4000*h) := (pow_pos hp _).trans_le hn
  have hg := Nat.le_mul_of_pos_right (4000*h) hs
  refine ⟨hn,?_⟩
  rw [sqMCount,mul_comm,show 8000*h = 4000*h+4000*h by omega,add_mul]
  omega

theorem sqMSampleEventually (J F : ℕ) {h : ℕ} (hh : 0 < h) (C D : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ R : ℕ in atTop, sqMSampleBudget J F R h C D := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (4000*h), eventually_ge_atTop 1101,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (8000*h*D:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop D),
    hlog.eventually (eventually_ge_atTop (8000*h*sqMNetCost J F C+2))]
    with R hr hr' hd hd' hcost
  obtain ⟨hn,hh'⟩ := sqMCount_lower hh hr
  have he : (((R^1000:ℕ):ℝ)) ≤ sqMCount (R^1000) h*(8000*h:ℝ) := by exact_mod_cast hh'
  change 8000*h*sqMNetCost J F C+2 ≤ Real.log (R:ℝ) at hcost
  refine ⟨hr',hh,hn,?_,?_,hd'⟩
  · have hb : D*((R^1000:ℕ):ℝ) ≤ sqMCount (R^1000) h*(R:ℝ) := by
      by_cases hp : 0 ≤ D
      · linarith only [mul_le_mul_of_nonneg_left he hp,
          mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (sqMCount (R^1000) h))]
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (Nat.cast_nonneg _)).trans
        (by positivity)
    rw [pow_two,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [mul_assoc,Nat.cast_pow,←pow_succ']
  · have hp : 0 ≤ sqMNetCost J F C := by unfold sqMNetCost sqMOriginCost;positivity
    linarith only [mul_le_mul_of_nonneg_left he hp,
      mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (sqMCount (R^1000) h))]

end


section
open Finset

open Filter
open scoped Classical BigOperators

variable {T : SqAnTower} {W A E : Type} {q j B m C D₀ : ℕ} {γ α D U H J F : ℝ}
    {ρ : A → ℤ}

abbrev SqAnTower.obs (T : SqAnTower) (A : Type) (q B j : ℕ)
    (l : Fin T.L) (w : T.Sample A q B j) :=
  SqMdObserve (N:=fun i : Fin T.L => T.N j i.val) l w

theorem SqAnTower.nonempty (T : SqAnTower) (A : Type) [Nonempty A] (q j : ℕ) (hb : 0 < B) :
    Nonempty (T.Sample A q B j) := by
  let : NeZero B := ⟨hb.ne'⟩
  let : ∀ i : Fin T.L, Nonempty (Fin (T.N j i.val)) := fun i => ⟨⟨0,T.N_pos j i.val⟩⟩
  unfold SqAnTower.Sample SqAnSample sqMSample sqMBackground
  infer_instance

variable [Fintype A]

theorem SqAnTower.population (T : SqAnTower) (hj : j < T.J)
    (ht : 0 < T.t) (hF : 3*C ≤ 2*T.F)
    (hc : Nat.Coprime (T.Q T.V) m)
    (hv : SqMdSpread ρ m (T.t^C) γ) (hr : SqMdReady q B (T.t^C) γ) :
    SqMdPopulation (SqMdRep ρ m) m (T.t^C) γ (fun w : T.Sample A q B j => w.2)
      (T.obs A q B j) (T.localRatio j) := by
  exact SqMdPopulation_tower (I:=Fin q) (H:=T.localStep j) (s:=T.localPower j) hc
    (T.Q_pos T.V) (T.localStep_dvd hj) ht (fun i => hF.trans (T.localPower_ge hj i)) hv
    (by simpa only [Fintype.card_fin] using hr)

variable [Fintype W] [DecidableEq W] [AddCommGroup E] [Module ℝ E]

def SqAnTower.Test (T : SqAnTower) (j m C D₀ : ℕ) (α D U H F : ℝ)
    (ρ : A → ℤ) (v : A → E) (x : W → T.Sample A q B j) : Prop :=
  SqMdOutcome (fun w : T.Sample A q B j => w.2) (T.localLabel j m ρ)
    (T.weight j) (fun w => SqMdEval v w.1.1) (fun _ a w => SqMdHit a w.1.1)
    T.t q B C D₀ α D U H F x

theorem SqAnTower.test_probability (T : SqAnTower) (hj : j < T.J)
    [Nonempty A] [Module.Finite ℝ E] (v : A → E) (ht : 0 < T.t) (hF : 3*C ≤ 2*T.F)
    (hc : Nat.Coprime (T.Q T.V) m) (hv : SqMdSpread ρ m (T.t^C) γ)
    (hr : SqMdReady q B (T.t^C) γ)
    (hs : SqMdSampleScale α D U H J T.t (Fintype.card W) T.L (Fintype.card A) q
      (Module.finrank ℝ E) C)
    (hd : D₀*D₀ ≤ T.t^C) (hf : 1 ≤ F) :
    SqAnProb (fun x : W → T.Sample A q B j => ¬ T.Test j m C D₀ α D U H F ρ v x) ≤
      SqMdSampleErr T.t := by
  have hn := T.nonempty A q j (Nat.zero_lt_two.trans_le hr.digits)
  have he := T.population hj ht hF hc hv hr
  have hu := SqMdOutcome_prob W he (T.localOrigin j m) (T.weight j)
    (V:=fun w => SqMdEval v w.1.1) (v:=v) (fun _ => rfl)
    (J:=J) (D:=D) (R:=U) (H:=H) (α:=α) (by simpa only [Fintype.card_fin] using hs) hd hf
  rw [Fintype.card_fin] at hu
  exact hu

end


section
open Finset
open scoped BigOperators Classical

variable {B H t : ℕ}

def sqMJumpCount (B H : ℕ) :=
  B*3 + ∑ k ∈ range (H/B+1), (B/(k+1)+1)

lemma sqMJump_le (hB : B ≤ H) (hH : 0 < H) (j : ℕ) :
    sqMJump B H j ≤ H ^ sqMJumpCount B H := by
  rw [sqMJump,sqMJumpCount,pow_add,pow_mul,← Finset.prod_pow_eq_pow_sum]
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_left
    refine le_trans (b := ∏ _r ∈ range B, H) (prod_le_prod' ?_) (by simp)
    exact fun i hi => (mem_range.mp hi).trans_le hB
  · apply prod_le_prod'
    intro k _
    refine le_trans (b := ∏ _r ∈ sqMPort B H j k, H) (prod_le_prod' ?_) ?_
    · exact fun i hi => (mem_filter.mp hi).2.2
    rw [prod_const]
    exact Nat.pow_le_pow_right hH (sqMPort_bound _ _ _ _)

lemma sqMJump_sum (B n : ℕ) :
    ((∑ k ∈ range n, (B/(k+1)+1):ℕ):ℝ) ≤ B*(1+Real.log n)+(n:ℝ) := by
  have hh : (∑ k ∈ range n, ((k:ℝ)+1)⁻¹) ≤ 1 + Real.log n := by
    simpa [harmonic,Rat.cast_sum] using harmonic_le_one_add_log n
  push_cast
  refine le_trans (b := ∑ k ∈ range n, ((B:ℝ)*((k:ℝ)+1)⁻¹+1)) (sum_le_sum ?_) ?_
  · intro k _
    apply add_le_add_left
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self B (k+1)
  rw [sum_add_distrib,← mul_sum]
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using add_le_add_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg B)) (n:ℝ)

lemma sqMJump_count (hB : 0 < B) (hH : H ≤ B^2) (ht : B+1 ≤ t)
    (hl : 1 ≤ Real.log (t:ℝ)) :
    (sqMJumpCount B H:ℝ) ≤ 7 * B * Real.log (t:ℝ) := by
  have h : H/B ≤ B := by
    have hh := Nat.div_le_div_right (c:=B) hH
    rw [pow_two, Nat.mul_div_cancel _ hB] at hh
    exact hh
  have he : Real.log ((H/B+1:ℕ):ℝ) ≤ Real.log (t:ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show H/B+1 ≤ t by omega))
  have hv : ((H/B+1:ℕ):ℝ) ≤ 2*B := by exact_mod_cast (show H/B+1 ≤ 2*B by omega)
  rw [sqMJumpCount,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  refine (add_le_add le_rfl (sqMJump_sum B (H/B+1))).trans ?_
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg B),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg B)]

lemma sqMJump_cost (hB : 0 < B) (h : B ≤ H) (hH : H ≤ B^2)
    (hu : H ≤ t) (ht : B+1 ≤ t) (hl : 1 ≤ Real.log (t:ℝ)) (j : ℕ) :
    Real.log (sqMJump B H j) ≤ 7 * B * Real.log (t:ℝ)^2 := by
  have hp := hB.trans_le h
  have he := Real.log_le_log (Nat.cast_pos.mpr (sqMJump_pos B H j) : (0:ℝ) < _)
    (Nat.cast_le.mpr ((sqMJump_le h hp j).trans (Nat.pow_le_pow_left hu _)))
  rw [Nat.cast_pow,Real.log_pow] at he
  refine he.trans ((mul_le_mul_of_nonneg_right (sqMJump_count hB hH ht hl)
    (by linarith : 0 ≤ Real.log (t:ℝ))).trans ?_)
  exact le_of_eq (by ring)
end
