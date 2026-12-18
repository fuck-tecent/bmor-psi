import Conjectures.Erdos.P124.Part39
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFDepositChoice
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {c : epfR → ℕ} {H J b N U : ℕ} {θ γ P Q : ℝ}
variable (s : epfStory Ω B a K n m r v F D C δ)

lemma epf_series_choice {q : ℕ} (f : ℕ → ℝ) (X : ℝ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ C*X)
    (hp : 0 ≤ P) (hx : 0 ≤ X) (hq : 0 < q)
    (he : P*C ≤ (q:ℝ)*(δ/2)) :
    ∃ i < q, P*(f i - f (i+1)) ≤ δ/2*X := by
  by_contra! h
  have hh : ∑ _ ∈ range q, δ/2*X < ∑ i ∈ range q, P*(f i - f (i+1)) :=
    sum_lt_sum_of_nonempty ⟨0,mem_range.mpr hq⟩ (fun i hi => h i (mem_range.mp hi))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_range_sub'] at hh
  have h₀ := mul_le_mul_of_nonneg_left (hf 0).2 hp
  have h₁ := mul_nonneg hp (hf q).1
  linarith [mul_le_mul_of_nonneg_right he hx]

lemma epf_fee_cut (hd : 0 < δ) (Q : ℝ) (c : epfR → ℕ) :
    ∃ U : ℕ, ∀ {N K : ℕ}, (U:ℝ)*epfLL N ≤ K →
      Q*epfLL N+epfTagFee c δ ≤ δ/4*K := by
  obtain ⟨U,hU⟩ := exists_nat_gt ((Q+epfTagFee c δ)/(δ/4))
  refine ⟨U,?_⟩
  intro N K hK
  have ht : 0 ≤ epfTagFee c δ := by unfold epfTagFee;positivity
  have hh := (div_lt_iff₀ (by positivity : 0 < δ/4)).mp hU
  have hL : 0 ≤ epfLL N := zero_le_one.trans (epf_ll_one _)
  linarith [mul_le_mul_of_nonneg_left (epf_ll_one N) ht,
    mul_le_mul_of_nonneg_right hh.le hL,mul_le_mul_of_nonneg_left hK hd.le]

lemma epf_uniform_fees (hd : 0 < δ) (Q : ℕ → ℝ) (c : ℕ → epfR → ℕ)
    (b : ℕ → ℕ) (q : ℕ) :
    ∃ U : ℕ, 1 ≤ U ∧ ∀ i < q, b i ≤ U ∧
      ∀ {N K : ℕ}, (U:ℝ)*epfLL N ≤ K →
        Q i*epfLL N+epfTagFee (c i) δ ≤ δ/4*K := by
  choose L hL using fun i => epf_fee_cut hd (Q i) (c i)
  let U := 1 + (range q).sup fun i => b i + L i
  refine ⟨U,by unfold U;omega,?_⟩
  intro i hi
  have hh : b i+L i ≤ (range q).sup fun i => b i+L i :=
    le_sup (f:=fun i => b i+L i) (mem_range.mpr hi)
  have he : b i+L i ≤ U := hh.trans (Nat.le_add_left _ _)
  refine ⟨by omega,?_⟩
  intro N K hk
  apply hL
  exact (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show L i ≤ U by omega)) (zero_le_one.trans (epf_ll_one N))).trans hk

end EPFDepositChoice

section EPFLedgerFinish
open Finset
open scoped Classical

variable {B : Finset ℕ} {a i K n m r j l u k d : ℕ} {v : ℕ → ℕ} {F : epfG m → ℂ}
    {D C δ τ R ε h α : ℝ} {Ω β : Type} [Fintype Ω]  {ω : Ω}
    {G : ℕ → epfG m → ℝ} {V : epfG m → ℂ} {A : ℕ → ℝ} {p : ℕ → ℕ → ℝ}
    {T : ℕ → ℝ} {L : ℕ} [NeZero L] {hm : 2^m ∣ L}

variable {c : epfR → ℕ} {H J b N U : ℕ} {θ γ P Q : ℝ}
variable (s : epfStory Ω B a K n m r v F D C δ)

lemma epfCatalogPlan.rule (h : epfCatalogPlan B p d τ) :
    epfLedgerRule B p τ (epfAlpha d) epdMargin := by
  intro C δ hc hd
  have hc' : 0 < C := zero_lt_one.trans_le hc
  let θ := δ/(12*C)
  have ht : 0 < θ := by unfold θ;positivity
  have hθ : 3*θ*C ≤ δ/4 := by unfold θ; field_simp <;> linarith
  obtain ⟨γ,P,hγ,hP,hcat⟩ := h θ ht
  choose H c b Q hJ hQ hstage using hcat
  let J (i : ℕ) := (H^[i]) 1
  have hstep (i : ℕ) : J (i+1) = H (J i) := Function.iterate_succ_apply' H i 1
  obtain ⟨q,hq⟩ := exists_nat_gt (P*C/(δ/2))
  have hq' := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp hq
  have hpos : 0 < q := Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : 0 < P*C/(δ/2)).trans hq)
  obtain ⟨U,hU,hfees⟩ := epf_uniform_fees hd (fun i => Q (J i)) (fun i => c (J i))
    (fun i => b (J i)) q
  refine ⟨U,hU,?_⟩
  intro Ω hΩ a K n m r v F D L hL hm s hv ha hsize hk hmesh hx
  let R := epfTripRatio (epfAlpha d) epdMargin
  have hα : 3/2 ≤ epfAlpha d := by unfold epfAlpha;split <;> norm_num
  have hα' : epfAlpha d ≤ 2 := by unfold epfAlpha;split <;> norm_num
  obtain ⟨_,_,hR,_,_,_⟩ := epf_ratio_data hα hα'
    (by norm_num [epdMargin] : 0 < epdMargin) (by norm_num [epdMargin])
  have hr : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 1/2).trans hR
  obtain ⟨i,hi,he⟩ := epf_series_choice (fun i => s.deposit R γ (J i)) (epfDisc R n s.spend)
    (fun i => s.deposit_max γ (J i) hr hx) hP.le (epf_disc_nn hr s.spend_nn) hpos hq'.le
  rw [hstep] at he
  exact s.stage_apply hx hv ha ht.le (hQ _) (hJ _) hθ ((hfees i hi).2 hk) hd hr he
    (hstage _) ((Nat.mul_le_mul_right (2^(v n)) (hfees i hi).1).trans hsize) hmesh

lemma epf_ledger_rule (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hd : epdRule B p d τ) (hh : epgHash B p τ) (hg : epfDecoder B) :
    epfLedgerRule B p τ (epfAlpha d) epdMargin :=
  (epf_catalog_plan hb ht hd hh hg).rule

lemma epf_trip_of_dense (hb : epfModel B p) (ha : epfMeans A) (ht : epfTrials B p i A)
    (hs : epfTriple B p d τ) (hc : epfClockCover B) (hd : epdRule B p d τ)
    (hh : epgHash B p τ) (hg : epfDecoder B) :
    epfTripChain B i A d :=
  epf_trip_of_ledger hb ha ht hs hc (by norm_num [epdMargin] : 0 < epdMargin)
    (by norm_num [epdMargin]) (epf_ledger_rule hb hs hd hh hg)

end EPFLedgerFinish
section EPDPatchHighAPI
open Finset
open scoped Classical

noncomputable def epdActive (B : Finset ℕ) (d : ℕ) (Y Z : ℕ → ℝ) :=
  36 - (11*epgDelta false d + epgDelta true d) + 11*(∑ b∈B,Y b) + (∑ b∈B,Z b)

noncomputable def epdInactive (B : Finset ℕ) (X : ℕ → ℝ) :=
  12 * ∑ b∈B,epgPower b * X b

def epdOffer {m L : ℕ} [NeZero L] (hm : 2^m ∣ L)
    (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (W : Finset ℕ) (c : epfR → ℕ)
    (X : ℝ → Prop) (u v N : ℕ) (K : ℝ) : Prop :=
  ∃ (f : epfSigned (epfDeck B L)) (D E : ℝ), D+E ≤ K ∧
    epfChannel hm B p (fun _ => True) u v N f ∧ epfOffer hm W c X u v N f D E

def epdHigh (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) (τ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ (c : epfR → ℕ), (∀ j, 0 < c j) → ∀ C : ℝ, 1 ≤ C →
  epdHashAt B p τ c δ C →
  ∃ U : ℕ, 1 ≤ U ∧ ∀ {m L u v N : ℕ} [NeZero L] (hm : 2^m ∣ L),
    U*2^N ≤ 2^m → (∀ b : B, epfQ b N ∣ L) → u ≤ v → v ≤ N →
    ∀ W : Finset ℕ, Ico u v ⊆ W →
      epdOffer hm B p W c (fun _ => True) u v N ((U:ℝ) + 200 * epgWidth u v) ∧
      ∀ η : ℝ, 0 < η → η ≤ δ → ∀ X Y Z : ℕ → ℝ, ∀ R : ℝ → Prop,
        (∀ x, R x → epgFees B p τ η u v X Y Z x) →
        epdOffer hm B p W c R u v N ((U:ℝ) + (epdActive B d Y Z + ε) * epgWidth u v) ∧
        epdOffer hm B p W c R u v N ((U:ℝ) + (epdInactive B X + ε) * epgWidth u v)

end EPDPatchHighAPI
section EPFitPin
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

def efiTag {α : Type} (f : ℕ → α → ℤ) (g : α → ℝ) :=
  ∀ n x, |(f n x:ℝ) - g x * 2^n| ≤ 1

lemma efi_cell : efiTag epfCell id := by
  intro n x
  have hh := epf_cell_mem n x
  rw [id_eq,abs_le]
  constructor <;> linarith

lemma efi_tag (c : epfR → ℕ) : efiTag (epfSTag c) (epgScalar c) := by
  intro n x
  rw [epfSTag,epfFloorTag,mul_comm (epgScalar c x),abs_le]
  constructor <;> linarith [Int.floor_le ((2:ℝ)^n*epgScalar c x),
    Int.lt_floor_add_one ((2:ℝ)^n*epgScalar c x)]

variable {α : Type} {f : ℕ → α → ℤ} {g : α → ℝ} {P : α → Prop}

lemma efi_close (hf : efiTag f g) {x y : α} (hu : f u x = f u y) :
    |g x - g y| * 2^u ≤ 2 := by
  have ht := abs_le.mp (hf u x)
  rw [hu] at ht
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^u),← abs_mul,abs_le,sub_mul]
  constructor <;> linarith only [ht,abs_le.mp (hf u y)]

def efiZone (z : ℤ) (u v : ℕ) :=
  Icc ((z-2)*2^(v-u)) ((z+2)*2^(v-u))

lemma efi_zone (hf : efiTag f g) (hu : u ≤ v) (x : α) : f v x ∈ efiZone (f u x) u v := by
  have he : g x * 2^v = g x * 2^u * 2^(v-u) := by rw [mul_assoc,epf_dyad_split_r hu]
  have hh := abs_le.mp (hf v x)
  rw [he] at hh
  have ha := mul_le_mul_of_nonneg_right (abs_le.mp (hf u x)).1
    (by positivity : 0 ≤ (2:ℝ)^(v-u))
  have hb := mul_le_mul_of_nonneg_right (abs_le.mp (hf u x)).2
    (by positivity : 0 ≤ (2:ℝ)^(v-u))
  have hc : (1:ℝ) ≤ 2^(v-u) := one_le_pow₀ one_le_two
  rw [efiZone,mem_Icc]
  constructor
  · have hh' : ((f u x:ℝ)-2)*2^(v-u) ≤ (f v x:ℝ) := by linarith only [ha,hb,hc,hh]
    exact_mod_cast hh'
  · have hh' : (f v x:ℝ) ≤ ((f u x:ℝ)+2)*2^(v-u) := by linarith only [ha,hb,hc,hh]
    exact_mod_cast hh'

lemma efi_zone_size (z : ℤ) (u v : ℕ) :
    ((efiZone z u v).card:ℝ) ≤ Real.exp (6 + epgWidth u v) := by
  have he : (efiZone z u v).card = 4*2^(v-u)+1 := by
    rw [efiZone,Int.card_Icc,show (z+2)*2^(v-u)+1-(z-2)*2^(v-u) =
      4*2^(v-u)+1 by ring]
    norm_cast
  rw [he,Real.exp_add,epgWidth,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  push_cast
  have ha : 5 ≤ Real.exp 6 := by linarith [Real.add_one_le_exp 6]
  linarith [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (2:ℝ)^(v-u)),
    one_le_pow₀ (n:=v-u) (one_le_two : (1:ℝ) ≤ 2)]

lemma efi_free (hf : efiTag f g) (hu : u ≤ v) (P : α → Prop) :
    epfQuota f P u v (6 + epgWidth u v) :=
  fun z => ⟨efiZone z u v,efi_zone_size z u v,fun x _ hx => hx ▸ efi_zone hf hu x⟩

end EPFitPin

section EPFitQuota
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

variable {α : Type} {f : ℕ → α → ℤ} {g : α → ℝ} {P : α → Prop}

noncomputable def efiNear (v : ℕ) (y : ℝ) :=
  Icc (⌊y*2^v⌋-3) (⌊y*2^v⌋+3)

lemma efi_near (hf : efiTag f g) {x : α} (hy : |g x-y| *2^v ≤ 1) :
    f v x ∈ efiNear v y := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^v),← abs_mul,abs_le,sub_mul] at hy
  have hh := abs_le.mp (hf v x)
  have he : (⌊y*2^v⌋:ℝ)-3 ≤ f v x ∧ (f v x:ℝ) ≤ (⌊y*2^v⌋:ℝ)+3 := by
    constructor <;> linarith only [hy,hh,Int.floor_le (y*2^v),Int.lt_floor_add_one (y*2^v)]
  rw [efiNear,mem_Icc]
  exact_mod_cast he

lemma efi_near_size (v : ℕ) (y : ℝ) : ((efiNear v y).card:ℝ) ≤ Real.exp 6 := by
  rw [efiNear,Int.card_Icc,show ⌊y*2^v⌋+3+1-(⌊y*2^v⌋-3) = 7 by omega]
  norm_num
  linarith [Real.add_one_le_exp 6]

lemma efi_quota [Nonempty α] (hf : efiTag f g) (hu : u ≤ v)
    (hc : ∀ S : Finset ℝ, epfSep v S → epfSpan u S →
      (∀ y ∈ S, ∃ x, P x ∧ g x = y) → (S.card:ℝ) ≤ Real.exp H) :
    epfQuota f P u v (H+6) := by
  intro z
  let L (t : ℤ) (x : α) := P x ∧ f u x = z ∧ f v x = t
  let I := (efiZone z u v).filter (fun t => ∃ x, L t x)
  have hh (t : ℤ) : ∃ x, t ∈ I → L t x := by
    by_cases h : t ∈ I
    · obtain ⟨x,hx⟩ := (mem_filter.mp h).2
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary α,fun ht => (h ht).elim⟩
  choose X hX using hh
  let S := I.image (fun i => g (X i))
  have hs (y : ℝ) (hy : y ∈ S) : ∃ x, (P x ∧ f u x = z) ∧ g x = y := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact ⟨_,⟨(hX i hi).1,(hX i hi).2.1⟩,rfl⟩
  obtain ⟨T,ht,ht',he⟩ := epf_pack_max S v
  have hs' : epfSpan u T := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := hs x (ht hx)
    obtain ⟨b,hb,rfl⟩ := hs y (ht hy)
    exact efi_close hf (ha.2.trans hb.2.symm)
  have hn := hc T ht' hs' fun y hy => by
    obtain ⟨x,hx,rfl⟩ := hs y (ht hy)
    exact ⟨x,hx.1,rfl⟩
  refine ⟨T.biUnion (efiNear v),epf_union_count hn (fun i _ => efi_near_size v i),?_⟩
  intro x hp hu'
  have hi : f v x ∈ I := mem_filter.mpr ⟨hu' ▸ efi_zone hf hu x,⟨x,hp,hu',rfl⟩⟩
  obtain ⟨y,hy,hxy⟩ := epf_pack_cover ht ht' he _ (mem_image_of_mem (fun i => g (X i)) hi)
  exact mem_biUnion.mpr ⟨y,hy,(hX _ hi).2.2 ▸ efi_near hf hxy⟩

end EPFitQuota

section EPFitDom
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

lemma efi_aux (hb : epfModel B p) (ht : epfTriple B p 6 τ) (ha : b ∈ B) (x : ℝ) :
    epfFloor b (p b) τ x ^ 2 ≤ epfVA b x := by
  by_cases h : b = 4
  · subst b
    have hh := ht.dominated rfl 4 ha x
    norm_num [epfVA,epfVM] at hh ⊢
    have hx : epfCos x ≤ 1 := Real.cos_le_one _
    linarith
  rw [epfVA,if_neg h]
  exact pow_le_one₀ (epf_floor_pos ht.floor_pos _ _ _).le (epf_floor_le hb ha ht.floor_lt.le x)

lemma efi_mask (ht : 0 < τ) (V : ℕ → ℝ → ℝ) (hc : 0 < C)
    (h : ∀ x : ℝ, epfFloor b (p b) τ x ^ 2 ≤ C * V b x) (n : ℕ) (x : ℝ) :
    epgMaskRow V b n x ≤ n * Real.log C + 2 * epfRow b (p b) τ n x := by
  rw [epgMaskRow,epfRow,mul_sum,show (n:ℝ)*Real.log C = ∑ _i ∈ range n, Real.log C by rw [sum_const,card_range,nsmul_eq_mul]]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let y := (b:ℝ)^i*x
  have ha := epf_floor_pos ht b (p b) y
  have hh := Real.log_le_log (pow_pos ha 2) (h y)
  have he := (pow_pos ha 2).trans_le (h y)
  rw [Real.log_pow,Real.log_mul hc.ne' (pos_of_mul_pos_right he hc.le).ne'] at hh
  norm_num at hh
  change -Real.log (V b y) ≤ Real.log C + 2 * -Real.log (epfFloor b (p b) τ y)
  linarith

lemma efi_ternary (hu : u ≤ v) :
    ((epfQIdx 81 v-epfQIdx 81 u:ℕ):ℝ)*Real.log 3 ≤ epgWidth u v/4 + 2000 := by
  have hh := (abs_le.mp (epf_depth_log (L:=1) le_rfl (b:=81) (by norm_num) hu)).2
  have he : Real.log 81 = 4 * Real.log 3 := by
    rw [show (81:ℝ) = 3^4 by norm_num,Real.log_pow]
    norm_num
  norm_num [epfDepth,he] at hh
  unfold epgWidth
  linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]

lemma efi_sum (ht : epfTriple B p d τ) (f : ℕ → ℝ) :
    ∑ b ∈ B, f b = f 81 + (f 4 + f d) := by
  rw [ht.radices]
  rcases ht.last with rfl | rfl <;> norm_num

lemma efi_fee (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hf : epgFees B p τ η u v X Y Z x) :
    (∑ b ∈ B, X b)*epgWidth u v - 3*(η*epgWidth u v) ≤ epfPrice B p τ u v x := by
  have hh : ∑ b∈B,(X b*epgWidth u v - η*epgWidth u v) ≤ ∑ b∈B, epgCost p τ u v b x :=
    sum_le_sum fun b h => by linarith only [(abs_le.mp (hf b h).1).1]
  rw [sum_sub_distrib,←sum_mul,efi_sum ht (fun _ => η * epgWidth u v)] at hh
  rw [epf_price_rows hb]
  unfold epgCost at hh
  linarith only [hh]

end EPFitDom

section EPFitTotal
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

lemma efi_side (hb : epfModel B p) (ht : epfTriple B p 6 τ)
    (hf : epgFees B p τ η u v X Y Z x) (h : b ∈ B) :
    11 * (Y b * epgWidth u v) + Z b * epgWidth u v ≤
      24 * (X b * epgWidth u v) + 36 * (η*epgWidth u v) +
      11 * (((epfQIdx b v - epfQIdx b u:ℕ):ℝ)*Real.log (if b = 81 then 3 else 1)) := by
  obtain ⟨h₁,h₂,h₃⟩ := hf b h
  let n := epfQIdx b v - epfQIdx b u
  let y := (epfQ b u:ℝ) * x
  have ha := efi_mask ht.floor_pos epfVM (by split <;> norm_num)
    (ht.dominated rfl b h) n y
  have he := efi_mask ht.floor_pos epfVA (C:=1) one_pos
    (fun z => (efi_aux hb ht h z).trans_eq (one_mul _).symm) n y
  rw [Real.log_one,mul_zero,zero_add] at he
  unfold epgCost at h₁
  dsimp [n,y] at ha he
  linarith only [ha,he,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₃).1]

lemma efi_total (hb : epfModel B p) (ht : epfTriple B p 6 τ) (hu : u ≤ v)
    (hf : epgFees B p τ η u v X Y Z x) :
    (11 * (∑ b∈B,Y b) + ∑ b∈B,Z b)*epgWidth u v ≤
      24 * ((∑ b∈B,X b)*epgWidth u v) + 108*(η*epgWidth u v) +
      2.75*epgWidth u v + 22000 := by
  have ha := efi_side hb ht hf (b:=81) (by rw [ht.radices]; simp)
  have he := efi_side hb ht hf (b:=4) (by rw [ht.radices]; simp)
  have hh := efi_side hb ht hf (b:=6) (by rw [ht.radices]; simp)
  norm_num at ha he hh
  rw [efi_sum ht Y,efi_sum ht Z,efi_sum ht X]
  linarith only [ha,he,hh,efi_ternary hu]

lemma efi_inactive (ht : epfTriple B p d τ) (hx : ∀ b∈B, 0 ≤ X b) :
    0 ≤ X 81 + X 4 ∧ 0 ≤ X d ∧
    epdInactive B X = 96 * (X 81 + X 4) + (144*epfAlpha d - 0.012) * X d := by
  refine ⟨add_nonneg (hx 81 (by rw [ht.radices]; simp)) (hx 4 (by rw [ht.radices]; simp)),
    hx d (by rw [ht.radices]; simp),?_⟩
  rw [epdInactive,efi_sum ht]
  rcases ht.last with rfl | rfl <;> norm_num [epgPower,epfOrder,epfAlpha] <;> ring

end EPFitTotal

section EPFitCap
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

lemma efi_mask_floor (b : ℕ) (x : ℝ) :
    (1/5:ℝ)^4 ≤ epfVM b x ∧ (1/5:ℝ)^4 ≤ epfVA b x := by
  have ha (t : ℝ) : -1 ≤ epfCos t := Real.neg_one_le_cos _
  have he (t : ℝ) : 1/5 ≤ (50 + 31 * epfCos t)/81 := by linarith [ha t]
  constructor
  · rw [epfVM]
    split
    · rw [show (1/5:ℝ)^4 = ∏ _i ∈ range 4, (1/5:ℝ) by simp]
      exact prod_le_prod₀ (fun _ _ => by norm_num) (fun _ _ => he _)
    linarith [he x]
  rw [epfVA]
  split <;> linarith [ha x]

lemma efi_rows (V : ℕ → ℝ → ℝ) (hV : ∀ t, (1/5:ℝ)^4 ≤ V b t)
    (n : ℕ) (x : ℝ) : epgMaskRow V b n x ≤ n * 16 := by
  have hh (t) : -Real.log (V b t) ≤ 16 := by
    have hc := Real.log_le_log (by norm_num) (hV t)
    rw [Real.log_pow,one_div,Real.log_inv] at hc
    norm_num at hc
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  simpa only [epgMaskRow,sum_const,card_range,nsmul_eq_mul] using
    sum_le_sum (s:=range n) (fun j _ => hh ((b:ℝ)^j*x))

lemma efi_len (ha : 2 ≤ b) (hb : b ≤ 81) (hu : u ≤ v) :
    ((epfQIdx b v - epfQIdx b u:ℕ):ℝ) ≤ 2*epgWidth u v+14000 := by
  have hh := (abs_le.mp (epf_depth_log (L:=1) le_rfl ha hu)).2
  have he : (b:ℝ)^2 ≤ 81^2 := by gcongr; exact_mod_cast hb
  have hl : 1/2 ≤ Real.log b := by
    have hp : (2:ℝ) ≤ b := by exact_mod_cast ha
    exact (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hp)
  norm_num [epfDepth] at hh
  unfold epgWidth
  linarith [mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α:=ℝ) (epfQIdx b v - epfQIdx b u))]

lemma efi_top (hb : epfModel B p) (ht : epfTriple B p d τ) (hu : u ≤ v)
    (hf : epgFees B p τ η u v X Y Z x) (h : b ∈ B) :
    11 * (Y b * epgWidth u v) + Z b * epgWidth u v ≤
      384*epgWidth u v + 2688000 + 12*(η*epgWidth u v) := by
  obtain ⟨_,h₂,h₃⟩ := hf b h
  have he : b ≤ 81 := by
    have hh := ht.last
    rw [ht.radices] at h
    simp only [mem_insert,mem_singleton] at h
    omega
  let n := epfQIdx b v - epfQIdx b u
  let y := (epfQ b u:ℝ)*x
  have hl := efi_len (hb.radix _ h) he hu
  have h₄ := efi_rows epfVM (fun z => (efi_mask_floor b z).1) n y
  have h₅ := efi_rows epfVA (fun z => (efi_mask_floor b z).2) n y
  dsimp [n,y] at h₄ h₅
  linarith only [h₄,h₅,hl,(abs_le.mp h₂).1,(abs_le.mp h₃).1]

lemma efi_cap (hb : epfModel B p) (ht : epfTriple B p d τ) (hu : u ≤ v)
    (hf : epgFees B p τ η u v X Y Z x) :
    (11 * (∑ b∈B,Y b) + ∑ b∈B,Z b)*epgWidth u v ≤
      1152*epgWidth u v + 8064000 + 36*(η*epgWidth u v) := by
  rw [efi_sum ht Y,efi_sum ht Z]
  linarith only [efi_top hb ht hu hf (b:=81) (by rw [ht.radices]; simp),
    efi_top hb ht hu hf (b:=4) (by rw [ht.radices]; simp),
    efi_top hb ht hu hf (b:=d) (by rw [ht.radices]; simp)]

end EPFitCap

section EPFitGain
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

lemma efi_row_const (ht : epfTriple B p d τ) :
    0.01929 ≤ (∑ b ∈ B,epfLow b)-1 ∧ 0.035 ≤ (∑ b ∈ B,epfBeta b)-1 ∧
    (d=6 → epdActive B d Y Z = 2.68852 + (11*(∑ b∈B,Y b)+(∑ b∈B,Z b)) ∧
      0.04421 ≤ (∑ b ∈ B,epfLow b)-1 ∧ 0.07221 ≤ (∑ b ∈ B,epfLowA b)-1) ∧
    (d=7 → epdActive B d Y Z = 3.42693 + (11*(∑ b∈B,Y b)+(∑ b∈B,Z b)) ∧
      0.04671 ≤ (∑ b ∈ B,epfLowA b)-1) := by
  rw [efi_sum ht epfLow,efi_sum ht epfBeta,efi_sum ht epfLowA]
  rcases ht.last with rfl | rfl <;>
    norm_num [epfLow,epfLowA,epfBeta,epfSel,epdActive,epgDelta] <;> ring

lemma efi_low (ht : epfTriple B p d τ) (ha : epgActive B X Y Z η h)
    (hh : 0 < h) (he : 0 ≤ η) :
    132*h + 1 ≤ (144 - 2*epdMargin)*(∑ b∈B,X b) + 12*η := by
  obtain ⟨hl,hb,_⟩ := efi_row_const (Y:=Y) (Z:=Z) ht
  obtain ⟨hx,_,hy,_⟩ := ha.2.2 hh
  unfold epdMargin
  linarith only [hx,hy,hl,hb,ha.2.1,he]

lemma efi_main6 (ht : epfTriple B p 6 τ) (ha : epgActive B X Y Z η h)
    (hh : 0 < h) :
    252*h + epdActive B 6 Y Z + 9 ≤ 288*(∑ b∈B,X b) + 12*η := by
  obtain ⟨he,h₁,h₂⟩ := (efi_row_const (Y:=Y) (Z:=Z) ht).2.2.1 rfl
  obtain ⟨hx,hy,_⟩ := ha.2.2 hh
  linarith only [hx,hy,he,h₁,h₂]

lemma efi_main7 (ht : epfTriple B p 7 τ) (ha : epgActive B X Y Z η h)
    (hh : 0 < h) :
    252*h + epdActive B 7 Y Z + 2.009 ≤ 288*(∑ b∈B,X b) + 12*η := by
  obtain ⟨hl,_,_,hh'⟩ := efi_row_const (Y:=Y) (Z:=Z) ht
  obtain ⟨he,h₂⟩ := hh' rfl
  obtain ⟨hx,hy,_⟩ := ha.2.2 hh
  linarith only [hx,hy,he,hl,h₂]

end EPFitGain

section EPFitHigh
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

lemma efi_high (hb : epfModel B p) (ht : epfTriple B p d τ) (hu : u ≤ v)
    (ha : epgActive B X Y Z η h) (hh : 0 < h) (he : 0 ≤ η)
    (hf : epgFees B p τ η u v X Y Z x) :
    (epdActive B d Y Z + (132*epfAlpha d-12)*h + epfAlpha d)*epgWidth u v ≤
      (144*epfAlpha d - 2*epdMargin)*((∑ b∈B,X b)*epgWidth u v) +
      100*(η * epgWidth u v) + 10000 := by
  have hw := epf_width_nn u v
  have hh' := mul_le_mul_of_nonneg_right ha.2.1 hw
  have he' := mul_nonneg he hw
  unfold epdMargin
  rcases ht.last with rfl | rfl
  · have hc := efi_total hb ht hu hf
    have hg := mul_le_mul_of_nonneg_right (efi_main6 ht ha hh) hw
    have hd := congrArg (fun z => z * epgWidth u v)
      ((efi_row_const (Y:=Y) (Z:=Z) ht).2.2.1 rfl).1
    norm_num [epfAlpha]
    linarith only [hh',hc,hg,hd,he',hw]
  · have hc := efi_cap hb ht hu hf
    have hg := mul_le_mul_of_nonneg_right (efi_main7 ht ha hh) hw
    have hd := congrArg (fun z => z * epgWidth u v)
      ((efi_row_const (Y:=Y) (Z:=Z) ht).2.2.2 rfl).1
    norm_num [epfAlpha]
    linarith only [hh',hc,hg,hd,he',hw]

noncomputable def efiTax (U : ℕ) (η ε : ℝ) (u v : ℕ) :=
  (U:ℝ) + 100000 + (2000*η + ε)*epgWidth u v

lemma efi_tax (U : ℕ) (he : 0 ≤ η) (hd : 0 ≤ ε) (u v : ℕ) : 0 ≤ efiTax U η ε u v := by
  unfold efiTax
  have hw := epf_width_nn u v
  positivity

lemma efi_active (hb : epfModel B p) (ht : epfTriple B p d τ) (hu : u ≤ v)
    (ha : epgActive B X Y Z η h) (hh : 0 < h) (he : 0 ≤ η) (hd : 0 ≤ ε)
    (hf : ∀ x, R x → epgFees B p τ η u v X Y Z x) (U : ℕ) :
    epfFit B p τ (epfAlpha d) epdMargin R u v ((h+η)*epgWidth u v+6) (6+epgWidth u v)
      ((U:ℝ) + (epdActive B d Y Z + ε)*epgWidth u v) (efiTax U η ε u v) := by
  have hw := epf_width_nn u v
  have he' := mul_nonneg he hw
  refine ⟨by positivity,by positivity,efi_tax U he hd u v,fun x hx => ?_⟩
  have hf' := efi_fee hb ht (hf x hx)
  constructor
  · have hl := mul_le_mul_of_nonneg_right (efi_low ht ha hh he) hw
    unfold epdMargin at *
    unfold efiTax
    linarith only [hf',hl,he',mul_nonneg hd hw,Nat.cast_nonneg (α:=ℝ) U]
  have hl := efi_high hb ht hu ha hh he (hf x hx)
  unfold efiTax
  unfold epdMargin at *
  rcases ht.last with rfl | rfl <;> norm_num [epfAlpha] at hl ⊢ <;>
    linarith only [hf',hl,he']

end EPFitHigh

section EPFitCost
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

lemma efi_idle (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hx : ∀ b∈B, 0 ≤ X b) (he : 0 ≤ η) (hd : 0 ≤ ε)
    (hf : ∀ x, R x → epgFees B p τ η u v X Y Z x) (U : ℕ) :
    epfFit B p τ (epfAlpha d) epdMargin R u v ((0+η)*epgWidth u v+6)
      ((12*5.6*(X 81+X 4)+η)*epgWidth u v+6)
      ((U:ℝ) + (epdInactive B X + ε)*epgWidth u v) (efiTax U η ε u v) := by
  obtain ⟨hl,hr,hq⟩ := efi_inactive ht hx
  have hw := epf_width_nn u v
  have he' := mul_nonneg he hw
  have hl' := mul_nonneg hl hw
  have hr' := mul_nonneg hr hw
  refine ⟨by positivity,by positivity,efi_tax U he hd u v,fun x hy => ?_⟩
  have hf' := efi_fee hb ht (hf x hy)
  rw [efi_sum ht X] at hf'
  rw [hq]
  unfold efiTax epdMargin
  constructor
  · linarith only [hf',he',hl',hr',mul_nonneg hd hw,Nat.cast_nonneg (α:=ℝ) U]
  rcases ht.last with rfl | rfl <;> norm_num [epfAlpha] <;> linarith only [hf',he',hl',hr']

lemma efi_bad (hb : epfModel B p) (ht : epfTriple B p d τ) (R : ℝ → Prop)
    (U : ℕ) (u v : ℕ) :
    epfFit B p τ (epfAlpha d) epdMargin R u v (6+epgWidth u v) (6+epgWidth u v)
      ((U:ℝ) + 200*epgWidth u v) ((U:ℝ) + 100000 + 1000*epgWidth u v) := by
  have hw := epf_width_nn u v
  refine ⟨by positivity,by positivity,by positivity,fun x _ => ?_⟩
  have hh := epf_price_nn hb ht.floor_pos ht.floor_lt.le u v x
  rcases ht.last with rfl | rfl <;> norm_num [epfAlpha,epdMargin] <;>
    constructor <;> linarith only [hw,hh,Nat.cast_nonneg (α:=ℝ) U]

lemma efi_quota_tile (hu : u ≤ v) (A : ℝ → Prop)
    (h : ∀ S : Finset ℝ, epfSep v S → epfSpan u S →
      ((∀ x ∈ S, A x) → (S.card:ℝ) ≤ Real.exp H) ∧
      ((∀ x ∈ S, ∃ y : Fin 12 → ℝ, epgScalar c y = x ∧ ∀ j, A (y j)) →
        (S.card:ℝ) ≤ Real.exp J)) :
    epfQuota epfCell A u v (H+6) ∧ epfQuota (epfSTag c) (epfAll A) u v (J+6) := by
  constructor
  · apply efi_quota efi_cell hu
    intro S hs hs' hf
    apply (h S hs hs').1
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hf y hy
    exact hx
  · apply efi_quota (efi_tag c) hu
    intro S hs hs' hf
    apply (h S hs hs').2
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hf y hy
    exact ⟨x,rfl,hx⟩

end EPFitCost

section EPFitUnit
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

variable {U : ℕ} [NeZero L] {hm : 2^m ∣ L}

def efiMenu (hm : 2^m ∣ L) (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ)
    (τ ε η : ℝ) (c : epfR → ℕ) (W : Finset ℕ) (U u v N : ℕ) : Prop :=
  epdOffer hm B p W c (fun _ => True) u v N ((U:ℝ) + 200 * epgWidth u v) ∧
  ∀ X Y Z : ℕ → ℝ, ∀ R : ℝ → Prop, (∀ x, R x → epgFees B p τ η u v X Y Z x) →
    epdOffer hm B p W c R u v N ((U:ℝ) + (epdActive B d Y Z + ε) * epgWidth u v) ∧
    epdOffer hm B p W c R u v N ((U:ℝ) + (epdInactive B X + ε) * epgWidth u v)

lemma efi_good (hb : epfModel B p) (ht : epfTriple B p d τ) (hu : u ≤ v)
    (he : 0 ≤ η) (hd : 0 ≤ ε) (ho : efiMenu hm B p d τ ε η c W U u v N)
    (ha : epgTile B p τ η c u v R) :
    epfClosed hm B p τ (epfAlpha d) epdMargin W c R (fun _ => True) u v N
      (efiTax U η ε u v) := by
  obtain ⟨X,Y,Z,h,hx,hg,hf,hs⟩ := ha
  obtain ⟨hl,hr⟩ := efi_quota_tile hu R hs
  obtain ⟨h₁,h₂⟩ := ho.2 X Y Z R hf
  by_cases hh : 0 < h
  · exact ⟨_,_,_,⟨hl,efi_free (efi_tag c) hu (epfAll R),h₁⟩,efi_active hb ht hu hg hh he hd hf U⟩
  have hh' : h = 0 := le_antisymm (not_lt.mp hh) hg.1
  subst h
  exact ⟨_,_,_,⟨hl,hr,h₂⟩,efi_idle hb ht hx he hd hf U⟩

lemma efi_rough (hb : epfModel B p) (ht : epfTriple B p d τ) (hu : u ≤ v)
    (ho : efiMenu hm B p d τ ε η c W U u v N) (R : ℝ → Prop) :
    epfClosed hm B p τ (epfAlpha d) epdMargin W c R (fun _ => True) u v N
      ((U:ℝ) + 100000 + 1000*epgWidth u v) := by
  have hh : epfClosed hm B p τ (epfAlpha d) epdMargin W c (fun _ => True)
      (fun _ => True) u v N ((U:ℝ) + 100000 + 1000*epgWidth u v) :=
    ⟨_,_,_,⟨efi_free efi_cell hu _,efi_free (efi_tag c) hu _,ho.1⟩,efi_bad hb ht _ _ _ _⟩
  exact hh.mono (fun _ _ => trivial) (fun _ _ => trivial) le_rfl

end EPFitUnit

section EPFitBill
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

variable {w : ℕ → ℕ} {S : Finset ℕ} {U : ℕ}

lemma efi_tel (hw : Monotone w) (n : ℕ) :
    ∑ j ∈ range n, epgWidth (w j) (w (j+1)) = epgWidth (w 0) (w n) := by
  induction n with
  | zero => simp [epgWidth]
  | succ n ih =>
    rw [sum_range_succ,ih,epf_width_add (hw (Nat.zero_le n)) (hw (Nat.le_succ n))]

noncomputable def efiBill (U : ℕ) (η ε : ℝ) (w : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) :=
  efiTax U η ε (w j) (w (j+1)) + (if j ∈ S then 1000*epgWidth (w j) (w (j+1)) else 0)

noncomputable def efiOver (U : ℕ) (C : ℝ) := ((U:ℝ) + 101000)*C

noncomputable def efiSlope (U : ℕ) (η ε : ℝ) := ((U:ℝ)+103000)*η + ε

lemma efi_bill (hw : Monotone w) (h₁ : w 0 = u) (h₂ : w n = v)
    (hn : (n:ℝ) ≤ C + η*epgWidth u v) (hs : S ⊆ range n)
    (hb : ∑ j ∈ S, epgWidth (w j) (w (j+1)) ≤ C + η*epgWidth u v) (U : ℕ) (ε : ℝ) :
    ∑ j ∈ range n, efiBill U η ε w S j ≤ efiOver U C + efiSlope U η ε * epgWidth u v := by
  have he : (range n).filter (fun j => j ∈ S) = S := by
    ext j
    rw [mem_filter,and_iff_right_of_imp (fun h => hs h)]
  simp only [efiBill,efiTax,sum_add_distrib,← sum_filter,he,← mul_sum,
    efi_tel hw,h₁,h₂,sum_const,card_range,nsmul_eq_mul,efiOver,efiSlope]
  linarith only [hb, mul_le_mul_of_nonneg_left hn
    (by positivity : 0 ≤ (U:ℝ)+100000),hn]

lemma efi_trade (hb : epfModel B p) (ht : epfTriple B p d τ) (he : 0 ≤ η) (hd : 0 ≤ ε)
    [NeZero L] {hm : 2^m ∣ L}
    (hc : epgChart B p τ η C c u v R)
    (ho : ∀ i j : ℕ, u ≤ i → i ≤ j → j ≤ v → efiMenu hm B p d τ ε η c W U i j N) :
    epfClosed hm B p τ (epfAlpha d) epdMargin W c R (fun _ => True) u v N
      (efiOver U C + efiSlope U η ε * epgWidth u v) := by
  obtain ⟨n,w,hw,h₁,h₂,hn,S,hs,hb',ha⟩ := hc
  have hh (j : ℕ) (hj : j < n) :
      epfClosed hm B p τ (epfAlpha d) epdMargin W c R (fun _ => True) (w j) (w (j+1)) N
        (efiBill U η ε w S j) := by
    have hu := hw (Nat.le_succ j)
    have hh := ho _ _ (h₁ ▸ hw (Nat.zero_le j)) hu ((hw hj).trans_eq h₂)
    have hx := epf_width_nn (w j) (w (j+1))
    by_cases h : j ∈ S
    · apply (efi_rough hb ht hu hh R).mono (fun _ h => h) (fun _ h => h)
      rw [efiBill,ite_eq_left h,efiTax]
      exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
    rw [efiBill,ite_eq_right h,add_zero]
    exact efi_good hb ht hu he hd hh (ha j hj h)
  have hz := epfClosed.chain hb hw hh
  rw [h₁,h₂] at hz
  exact hz.mono (fun _ h => h) (fun _ h => h) (efi_bill hw h₁ h₂ hn hs hb' U ε)

end EPFitBill

section EPFitRule
open Finset Filter
open scoped Classical

variable {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b d n m L u v N : ℕ} {τ x y δ ε η C h H J K : ℝ}
    {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {W : Finset ℕ} {c : epfR → ℕ}

lemma efi_pick (U : ℕ) (hd : 0 < δ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ ε ∧ efiSlope U η (ε/2) ≤ ε := by
  let η := min (min δ ε) ((ε/2)/((U:ℝ)+103000))
  refine ⟨η,by unfold η; positivity,
    (min_le_left _ _).trans (min_le_left _ _),(min_le_left _ _).trans (min_le_right _ _),?_⟩
  have hh : η * ((U:ℝ)+103000) ≤ ε/2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  unfold efiSlope
  linarith

theorem epd_rule (hb : epfModel B p) (ht : epfTriple B p d τ) (ha : epgAtlas B p τ)
    (hh : epdHigh B p d τ) : epdRule B p d τ := by
  intro ε he
  obtain ⟨δ,hd,h⟩ := hh (ε/2) (by positivity)
  refine ⟨δ,hd,fun c hc C hC hh' => ?_⟩
  obtain ⟨U,hU,ho⟩ := h c hc C hC hh'
  obtain ⟨η,hη,hδ,hε,hs⟩ := efi_pick U hd he
  obtain ⟨D,_hD,ha'⟩ := ha η hη c
  obtain ⟨T,hT⟩ := exists_nat_gt (max (U:ℝ) (max D (efiOver U D)))
  obtain ⟨hu,ht'⟩ := max_lt_iff.mp hT
  obtain ⟨hd',ht''⟩ := max_lt_iff.mp ht'
  have hu' : U ≤ T := by exact_mod_cast hu.le
  refine ⟨T,hU.trans hu',?_⟩
  intro m L u v N _ hm hl hq h₁ h₂ W hw
  obtain ⟨I,R,hI,hR,hA⟩ := ha' u v h₁
  have hn := epf_width_nn u v
  refine ⟨I,R,hI.trans (Real.exp_le_exp.mpr
    (add_le_add hd'.le (mul_le_mul_of_nonneg_right hε hn))),hR,fun i hi => ?_⟩
  have hg (a b : ℕ) (h₁ : u ≤ a) (h₂' : a ≤ b) (h₃ : b ≤ v) :
      efiMenu hm B p d τ (ε/2) η c W U a b N := by
    obtain ⟨h₄,h₅⟩ := ho hm ((Nat.mul_le_mul_right _ hu').trans hl) hq h₂' (h₃.trans h₂)
      W ((Ico_subset_Ico h₁ h₃).trans hw)
    exact ⟨h₄,h₅ η hη hδ⟩
  exact (efi_trade hb ht hη.le (by positivity) (hA i hi) hg).mono (fun _ h => h)
    (fun _ h => h) (add_le_add ht''.le (mul_le_mul_of_nonneg_right hs hn))

end EPFitRule

section EPFFitBridge
open Finset
open scoped Classical

lemma epf_trip_with_high
    (hhg : ∀ {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {d : ℕ} {τ : ℝ},
      epfModel B p → epfTriple B p d τ → epgLift B p d → epdChannel B p →
      epdFejer → epdHigh B p d τ)
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {d : ℕ} {τ : ℝ}
    (hb : epfModel B p) (ht : epfTriple B p d τ) (hc : epfClockCover B)
    (hh : epgHash B p τ) (ha : epgAtlas B p τ) (hl : epgLift B p d)
    (i : ℕ) (A : ℕ → ℝ) (hA : epfMeans A) (he : epfTrials B p i A) :
    epfTripChain B i A d :=
  epf_trip_of_dense hb hA he ht hc
    (epd_rule hb ht ha (hhg hb ht hl (epf_dense_channel hb) epf_dense_fejer))
    hh (eh_decoder hb)

end EPFFitBridge

section EPDColour
open Finset AddChar ZMod
open scoped Classical
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {u v m L M N : ℕ}
    [NeZero M] {A C D E H J K r s : ℝ} {a b : ℤ} {Z : Ω → ι → ℤ}
    {X : Finset Ω} {P : Ω → ℝ} {q : epLaw (epfVec ι M)}

noncomputable def epdColour (r : ℝ) (a : ℤ) : Fin 4 :=
  ⟨(⌊(a:ℝ)/r⌋ % 4).toNat,by omega⟩

lemma epd_colour (hr : 0 < r) (ha : |(a:ℝ)-b| ≤ 2*r) (h : epdColour r a = epdColour r b) :
    |(a:ℝ)-b| < r := by
  have he := congrArg Fin.val h
  simp only [epdColour] at he
  rw [← div_lt_one hr,← abs_of_pos hr,← abs_div]
  rw [sub_div]
  have hw : |(a:ℝ)/r-b/r| ≤ 2 := by
    rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact ha
  have hh (x y : ℝ) (h : x-y ≤ 2) : ⌊x⌋-⌊y⌋ < 4 := by
    have hh : (⌊x⌋:ℝ)-⌊y⌋ < 4 := by
      linarith only [Int.floor_le x,Int.lt_floor_add_one y,h]
    exact_mod_cast hh
  have h₁ := hh _ _ (abs_le.mp hw).2
  rw [abs_sub_comm] at hw
  have h₂ := hh _ _ (abs_le.mp hw).2
  have heq : ⌊(a:ℝ)/r⌋ = ⌊(b:ℝ)/r⌋ := by omega
  have h₃ := congrArg (fun z : ℤ => (z:ℝ)) heq
  rw [abs_lt]
  constructor <;> linarith only [h₃,Int.floor_le ((a:ℝ)/r),Int.lt_floor_add_one ((a:ℝ)/r),
    Int.floor_le ((b:ℝ)/r),Int.lt_floor_add_one ((b:ℝ)/r)]

lemma epd_from_mod (hM : 4*C ≤ M) (ha : |(a:ℝ)| ≤ C) (hb : |(b:ℝ)| ≤ C) :
    epfLen ((a : ZMod M)-(b : ZMod M)) = |(a:ℝ)-b| := by
  have hh : 2*|(a:ℝ)-b| ≤ M := by
    have hl := abs_sub_le (a:ℝ) 0 (b:ℝ)
    rw [sub_zero,zero_sub,abs_neg] at hl
    linarith only [hl,hM,ha,hb]
  have hw : ((a-b).natAbs:ℝ)=|(a:ℝ)-b| := by
    rw [← Int.cast_sub,← Int.cast_abs,← Int.natCast_natAbs]
    simp
  rw [← hw] at hh
  have hz : (2:ℕ)*(a-b).natAbs ≤ M := by exact_mod_cast hh
  rw [← Int.cast_sub,epf_len_abs _ (by omega),hw]

def epdNarrow (Z : Ω → ι → ℤ) (r : ℝ) (X : Finset Ω) :=
  ∀ x∈X,∀ y∈X,∀ i, |(Z x i:ℝ)-Z y i| < r

omit [Fintype Ω] [Fintype ι] [DecidableEq ι] in
lemma epd_small_subset (h : epdNarrow Z r X) {S : Finset Ω} (hs : S ⊆ X) :
    epdNarrow Z r S := fun _ hx _ hy => h _ (hs hx) _ (hs hy)

omit [Fintype Ω] in
lemma epd_colour_limit {X : Finset Ω} (hr : 0 < r) (hM : 4*C ≤ M)
    (hz : ∀ x i, |(Z x i:ℝ)| ≤ C)
    (hb : ∀ S : Finset Ω, epdNarrow Z r S → ∑ x∈S,P x ≤ K)
    (z : epfVec ι M) (hx : ∀ x∈X,∀ i,epfLen ((Z x i:ZMod M)-z i) ≤ r) :
    ∑ x∈X,P x ≤ (4:ℝ)^Fintype.card ι * K := by
  let f := fun x i => epdColour r (Z x i)
  rw [← sum_fiberwise_of_maps_to (g:=f) (t:=univ) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _i : ι → Fin 4,K := by
      refine sum_le_sum (fun i _ => hb _ ?_)
      intro x hx' y hy' j
      obtain ⟨hx',he⟩ := mem_filter.mp hx'
      obtain ⟨hy',hf⟩ := mem_filter.mp hy'
      refine epd_colour hr ?_ (congrFun (he.trans hf.symm) j)
      rw [← epd_from_mod hM (hz _ _) (hz _ _),two_mul]
      exact (epf_len_tri _ (z j) _).trans
        (add_le_add (hx _ hx' _) ((epf_len_sub_comm _ _).le.trans (hx _ hy' _)))
    _ = _ := by simp

end EPDColour

section EPDCap
open Finset AddChar ZMod
open scoped Classical
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] {u v m L M N : ℕ}
    [NeZero M] {A C D E H J K r s : ℝ} {a b : ℤ} {Z : Ω → ι → ℤ}
    {X : Finset Ω} {P : Ω → ℝ} {q : epLaw (epfVec ι M)}

def epdRaw (q : epLaw (epfVec ι M)) (Z : Ω → ι → ℤ) (P : Ω → ℝ) (A : ℝ) : Prop :=
  ∀ F : epfVec ι M → ℝ, q.E F = A * ∑ x,P x * F (fun i => (Z x i:ZMod M))

lemma epd_raw_cube (h : epdRaw q Z P A)
    (hz : ∀ x i,|(Z x i:ℝ)| ≤ C) (y : epfVec ι M) (hy : 0 < q.w y) : epfCube C y := by
  let F := fun z : epfVec ι M => if z=y then (1:ℝ) else 0
  have he : q.E F = q.w y := by simp [epLaw.E,F]
  rw [← he,h F] at hy
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (mul_ne_zero_iff.mp hy.ne').2
  obtain ⟨_,hx⟩ := mul_ne_zero_iff.mp hx
  have hh : (fun i => (Z x i:ZMod M)) = y := by
    by_contra ht
    exact hx (ite_eq_right ht)
  rw [← hh]
  exact fun i => (epf_len_zcast _).trans (hz x i)

lemma epd_raw_box (h : epdRaw q Z P A) (ha : 0 ≤ A) (hr : 0 < r)
    (hM : 4*C ≤ M) (hz : ∀ x i, |(Z x i:ℝ)| ≤ C)
    (hb : ∀ S : Finset Ω,epdNarrow Z r S → ∑ x∈S,P x ≤ K) :
    epfBox q r (A*(4^Fintype.card ι * K)) := by
  intro z
  rw [h _]
  apply mul_le_mul_of_nonneg_left _ ha
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  exact epd_colour_limit hr hM hz hb z (fun x hx => (mem_filter.mp hx).2)

noncomputable def epdEnlarge (ι : Type) [Fintype ι] (C : ℝ) :=
  (16*(1+(C+1))^2)^Fintype.card ι

lemma epd_raw_mix (h : epdRaw q Z P A) (ha : 0 ≤ A) (hu : u ≤ v)
    (hc : 1 ≤ C) (hM : 4*(C*2^v) ≤ M) (hz : ∀ x i, |(Z x i:ℝ)| ≤ C*2^v)
    (hb : ∀ S : Finset Ω,epdNarrow Z (2^u) S → ∑ x∈S,P x ≤ K)
    {q' : epLaw (epfVec ι M)} (hq : epfBox q' (2^v) D) :
    epfBox (q.mix q') (2^u) ((A*(4^Fintype.card ι*K))*(epdEnlarge ι C*D)) := by
  have hv : 2^v ≤ M := by
    have hh : (2:ℝ)^v ≤ M := (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 4*C by linarith)).trans (by rwa [mul_assoc])
    exact_mod_cast hh
  rw [← show ((2^v:ℕ):ℝ)=2^v by norm_cast] at hq
  have ht := hq.enlarge (by positivity) hv (show 0≤C+1 by linarith)
  push_cast at ht
  apply (epd_raw_box h ha (by positivity) hM hz hb).mix ht
  intro x hx i
  rw [add_mul,one_mul]
  exact add_le_add (epd_raw_cube h hz _ hx i) (pow_le_pow_right₀ one_le_two hu)

end EPDCap

section EPDCarry
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

noncomputable def epdOver (B : Finset ℕ) (C : ℝ) :=
  (4:ℝ)^Fintype.card (epfLiftCoord B)*epdEnlarge (epfLiftCoord B) C

lemma epd_transport_aux (hD : 0 ≤ D) (B : Finset ℕ) :
    (Real.exp J*(4^Fintype.card (epfLiftCoord B)*Real.exp H))*
      (epdEnlarge (epfLiftCoord B) C*D) ≤
    Real.exp (epdOver B C+J+H+180*epgWidth u v-180*epgWidth u v)*D := by
  rw [add_sub_cancel_right,Real.exp_add,Real.exp_add]
  have h : epdOver B C ≤ Real.exp (epdOver B C) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (Real.exp_pos J).le) (Real.exp_pos H).le) hD)
  unfold epdOver
  exact le_of_eq (by ring)

lemma epd_future (hw : Ico u v ⊆ W)
    (q q' : epLaw (epfVec (epfLiftCoord B) (2^m))) (hq : epfFuture W v N q') :
    epfFuture W u N (q.mix q') := by
  intro t ht e i hi
  rw [epLaw.vhat_mix] at ht
  obtain ⟨hl,hh⟩ := mem_filter.mp hi
  obtain ⟨hu,hn⟩ := mem_Ico.mp hl
  rcases lt_or_ge i v with h|h
  · exact hw (mem_Ico.mpr ⟨hu,h⟩)
  · exact hq _ (mul_ne_zero_iff.mp ht).2 e (mem_filter.mpr ⟨mem_Ico.mpr ⟨h,hn⟩,hh⟩)

lemma epd_transport (hw : Ico u v ⊆ W) (hu : u ≤ v)
    {q : epLaw (epfVec (epfLiftCoord B) (2^m))}
    {Z : Ω → epfLiftCoord B → ℤ}
    (h : epdRaw q Z P (Real.exp J))
    (hc : 1 ≤ C) (hM : 4*(C*2^v) ≤ (2:ℝ)^m)
    (hz : ∀ x i, |(Z x i:ℝ)| ≤ C*2^v)
    (hb : ∀ S : Finset Ω,epdNarrow Z (2^u) S → ∑ x∈S,P x ≤ Real.exp H) :
    epfCarry W u v N q (epdOver B C+J+H+180*epgWidth u v) := by
  intro q' hq
  refine ⟨epd_future hw q q' hq,fun D hD => ?_⟩
  have hm' : 4*(C*2^v) ≤ ((2^m:ℕ):ℝ) := by simpa using hM
  exact (epd_raw_mix h (Real.exp_pos _).le hu hc hm' hz hb hD).mono
    (epd_transport_aux (epf_box_nn hD) B)

end EPDCarry

section EPDImage
open Finset AddChar ZMod
open scoped Classical
variable {Ω Γ α β ι : Type} [Fintype Ω] [Fintype Γ] [Fintype α] [Fintype β]
    [Fintype ι] [DecidableEq ι] {q : epLaw α} {r : epLaw β} {A D H : ℝ}
    {P : Ω → ℝ} {Q : Γ → ℝ} {g : Ω → α} {f : Γ → β}

def epdImage (q : epLaw α) (g : Ω → α) (P : Ω → ℝ) (A : ℝ) :=
  ∀ F : α → ℝ, q.E F = Real.exp A * ∑ x,P x * F (g x)

noncomputable def epdLaw (A : ℝ) (P : Ω → ℝ) (hp : ∀ x,0 ≤ P x) : epLaw Ω :=
  ⟨fun x => Real.exp A * P x,fun x => mul_nonneg (Real.exp_pos A).le (hp x)⟩

lemma epdImage.push (h : epdImage q g P A) (hp : ∀ x,0 ≤ P x) :
    q = (epdLaw A P hp).push g := by
  apply epLaw.ext
  funext y
  let F := fun z => if z=y then (1:ℝ) else 0
  have he (r : epLaw α) : r.E F = r.w y := by simp [epLaw.E,F]
  rw [← he,← he ((epdLaw A P hp).push g),h _,epLaw.push_E]
  simp only [epdLaw,epLaw.E,mul_sum,mul_assoc]

lemma epdImage.tuple (h : epdImage q g P A) (hp : ∀ x,0 ≤ P x) :
    epdImage (epLaw.tuple (fun _ : ι => q))
      (fun x : ι → Ω => fun i => g (x i)) (fun x => ∏ i,P (x i)) (Fintype.card ι*A) := by
  intro F
  rw [h.push hp,epLaw.tuple_push (fun _ : ι => epdLaw A P hp) (fun _ => g),epLaw.push_E]
  simp only [epLaw.E,epLaw.tuple,epdLaw,prod_mul_distrib,prod_const,card_univ,
    Real.exp_nat_mul,mul_sum,mul_assoc]

lemma epdImage.prod (h : epdImage q g P A) (h' : epdImage r f Q D) :
    epdImage (q.prod r) (fun x : Ω × Γ => (g x.1,f x.2)) (fun x => P x.1*Q x.2) (A+D) := by
  intro F
  rw [epLaw.E_prod,h _,Fintype.sum_prod_type,Real.exp_add]
  simp only [h' _,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

lemma epdImage.map (h : epdImage q g P A) (T : α → β) :
    epdImage (q.push T) (fun x => T (g x)) P A := by
  intro F
  rw [epLaw.push_E,h _]

end EPDImage

section EPDCoordinates
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {T : Ω → epfR × B → ℤ} {G : Ω → ℂ}

abbrev epdSamples (B : Finset ℕ) (u v : ℕ) (Ω : Type) :=
  (epfR × epfR → epdWord B u v) × Ω

def epdRowSign (i : epfR) : ℤ := epfSign i (1:ℤ)

lemma epd_row_abs (i : epfR) : |epdRowSign i|=1 := by
  unfold epdRowSign epfSign
  split <;> norm_num

def epdSum {B : Finset ℕ} {u v : ℕ} (x : epdWord B u v) : ℤ :=
  ∑ b : B, (epfQ b u:ℤ) * epNatRay b (x b)

def epdSignedIndex {B : Finset ℕ} {u v : ℕ}
    (x : epfR × epfR → epdWord B u v) (e : epfR × B) : ℤ :=
  ∑ i,epdRowSign i * epNatRay e.2 (x (e.1,i) e.2)

def epdPlate {B : Finset ℕ} (u : ℕ) (L : ℕ) (z : epfR × B → ℤ) : epfTray B L :=
  fun i => (epfQ i.2 u:ZMod L) * (z i : ZMod L)

def epdCoordinates (u v : ℕ) (T : Ω → epfR × B → ℤ)
    (x : epdSamples B u v Ω) : epfLiftCoord B → ℤ :=
  Sum.elim (fun i => epdSum (x.1 i))
    (fun e => epfQ e.2 u * (epdSignedIndex x.1 e + T x.2 e))

noncomputable def epdWeight (p : ℕ → ℕ → ℝ) (P : Ω → ℝ)
    (x : epdSamples B u v Ω) : ℝ :=
  (∏ i,epBWeight p (x.1 i)) * P x.2

omit [NeZero L] in
lemma epd_base_nn (hb : epfModel B p) (x : epdWord B u v) : 0 ≤ epBWeight p x :=
  prod_nonneg (fun b _ => prod_nonneg (fun _ _ => hb.nonneg _ b.2 _))

lemma epd_deck_total (hm : 2^m ∣ L) (x : epdWord B u v) :
    epfTotal hm (epdDeck x) = (epdSum x : ZMod (2^m)) := by
  simp only [epfTotal,epdDeck,map_mul,map_natCast,Nat.cast_mul,epdSum,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast]

lemma epd_plate_sign (hm : 2^m ∣ L)
    (x : epfR × epfR → epdWord B u v) (e : epfR × B) (i : epfR) :
    epfDown hm (epfSign i (epdDeck (x (e.1,i)) e.2)) =
      (epfQ e.2 u:ZMod (2^m)) * ((epdRowSign i:ZMod (2^m)) * (epNatRay e.2 (x (e.1,i) e.2):ZMod (2^m))) := by
  unfold epdRowSign epfSign
  split <;> simp only [epdDeck,map_neg,map_natCast,Nat.cast_mul,map_mul,Int.cast_one,Int.cast_neg,neg_mul,one_mul,mul_neg]

omit [Fintype Ω] in
lemma epd_lift_coords (hm : 2^m ∣ L) (T : Ω → epfR × B → ℤ) (x : epdSamples B u v Ω) :
    epfProjection hm ((fun i => epdDeck (x.1 i)),epdPlate u L (T x.2)) =
      (fun i => (epdCoordinates u v T x i:ZMod (2^m))) := by
  funext i
  cases i with
  | inl i => exact epd_deck_total hm (x.1 i)
  | inr e =>
    simp only [epfProjection,Sum.elim_inr,epfTotals,map_add,map_sum,
      epd_plate_sign hm x.1 e,epdPlate,map_mul,map_natCast,map_intCast,
      epdCoordinates,epdSignedIndex,Int.cast_mul,Int.cast_add,Int.cast_natCast,
      Int.cast_sum,mul_add,mul_sum]

end EPDCoordinates

section EPDCoordinatesImage
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {T : Ω → epfR × B → ℤ} {G : Ω → ℂ}

lemma epd_image_lift (hm : 2^m ∣ L) (hb : epfModel B p)
    (hf : epdImage f.p (@epdDeck B u v L _) (epBWeight p) A)
    (hg : epdImage g.p (fun x => epdPlate u L (T x)) P D) :
    epdRaw (epfLiftLaw hm f.p g.p) (epdCoordinates u v T)
      (epdWeight p P) (Real.exp (144*A+D)) := by
  have hh := ((hf.tuple (ι:=epfR × epfR) (epd_base_nn hb)).prod hg).map (epfProjection hm)
  have he : Fintype.card (epfR × epfR) = 144 := by simp [epfR]
  rw [he,Nat.cast_ofNat] at hh
  intro F
  exact (hh F).trans (congrArg (fun r => Real.exp (144*A+D)*r) (sum_congr rfl
    (fun x _ => congrArg (fun i => epdWeight p P x * F i) (epd_lift_coords hm T x))))

def epdFrame (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (u v : ℕ)
    (T : Ω → epfR × B → ℤ) (P : Ω → ℝ) (H : ℝ) :=
  ∀ S : Finset (epdSamples B u v Ω), epdNarrow (epdCoordinates u v T) (2^u) S →
    ∑ x∈S,epdWeight p P x ≤ Real.exp H

omit [Fintype Ω] in
lemma epd_frame_left {S : Finset (epdSamples B u v Ω)}
    (h : epdNarrow (epdCoordinates u v T) (2^u) S)
    {x y : epdSamples B u v Ω} (hx : x∈S) (hy : y∈S) (e : epfR × epfR) :
    |(epdSum (x.1 e):ℝ)-epdSum (y.1 e)| < 2^u := h x hx y hy (.inl e)

omit [Fintype Ω] in
lemma epd_frame_right (hb : epfModel B p) {S : Finset (epdSamples B u v Ω)}
    (h : epdNarrow (epdCoordinates u v T) (2^u) S)
    {x y : epdSamples B u v Ω} (hx : x∈S) (hy : y∈S) (e : epfR × B) :
    epdSignedIndex x.1 e + T x.2 e = epdSignedIndex y.1 e + T y.2 e := by
  have hh := h x hx y hy (.inr e)
  simp only [epdCoordinates,Sum.elim_inr,← Int.cast_sub,← mul_sub,Int.cast_mul,
    abs_mul,Int.cast_natCast,abs_of_nonneg (show (0:ℝ) ≤ epfQ e.2 u from Nat.cast_nonneg _)] at hh
  by_contra ht
  have he : 1 ≤ |epdSignedIndex x.1 e + T x.2 e - (epdSignedIndex y.1 e + T y.2 e)| :=
    by have h₀ := abs_pos.mpr (sub_ne_zero.mpr ht);omega
  exact hh.not_ge ((epfQ_ge_real (hb.radix _ e.2.2) _).trans
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast he)))

end EPDCoordinatesImage

section EPDScale
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {T : Ω → epfR × B → ℤ} {G : Ω → ℂ}

noncomputable def epdRadSum (B : Finset ℕ) := ∑ b : B,(b.val:ℝ)
noncomputable def epdSize (B : Finset ℕ) (C : ℝ) := 1+C+12*epdRadSum B

def epdBound (u v : ℕ) (T : Ω → epfR × B → ℤ) (C : ℝ) : Prop :=
  ∀ x e,(epfQ e.2 u:ℝ) * |(T x e:ℝ)| ≤ C * 2^v

lemma epd_rad_sum_pos (B : Finset ℕ) : 0 ≤ epdRadSum B :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma epd_rad_sum_ge (b : B) : (b.val:ℝ) ≤ epdRadSum B :=
  single_le_sum (f:=fun i : B => (i.val:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ b)

lemma epd_size_one (B : Finset ℕ) (hc : 0 ≤ C) : 1 ≤ epdSize B C := by
  unfold epdSize
  linarith only [hc,epd_rad_sum_pos B]

lemma epd_ray_bound (hb : epfModel B p) (hu : u ≤ v) (x : epdWord B u v) (b : B) :
    (epfQ b u:ℝ)*epNatRay b (x b) ≤ b.val * (2:ℝ)^v := by
  have he := Nat.mul_le_mul_left (epfQ b u)
    (epNatRay_lt (zero_lt_two.trans_le (hb.radix _ b.2)) (x b)).le
  have hh := epfQ_lt (hb.radix _ b.2) v
  rw [epfQ_ratio b hu] at hh
  exact_mod_cast he.trans hh.le

lemma epd_sum_bound (hb : epfModel B p) (hu : u ≤ v) (x : epdWord B u v) :
    |(epdSum x:ℝ)| ≤ epdRadSum B * (2:ℝ)^v := by
  rw [epdSum,Int.cast_sum,epdRadSum,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun b _ => ?_)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,abs_of_nonneg (by positivity)]
  exact epd_ray_bound hb hu x b

lemma epd_index_bound (hb : epfModel B p) (hu : u ≤ v)
    (x : epfR × epfR → epdWord B u v) (e : epfR × B) :
    (epfQ e.2 u:ℝ) * |(epdSignedIndex x e:ℝ)| ≤
      12*epdRadSum B*(2:ℝ)^v := by
  rw [epdSignedIndex,Int.cast_sum]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans
  rw [mul_sum]
  calc
    _ ≤ ∑ _i : epfR,epdRadSum B*(2:ℝ)^v := by
      refine sum_le_sum (fun i _ => ?_)
      rw [Int.cast_mul,abs_mul,← Int.cast_abs,epd_row_abs,Int.cast_one,one_mul,
        Int.cast_natCast,Nat.abs_cast]
      exact (epd_ray_bound hb hu (x (e.1,i)) e.2).trans
        (mul_le_mul_of_nonneg_right (epd_rad_sum_ge e.2) (by positivity))
    _ = _ := by simp [epfR,mul_assoc]

omit [Fintype Ω] in
lemma epd_coordinates_bound (hb : epfModel B p) (hu : u ≤ v) (hc : 0 ≤ C)
    (h : epdBound u v T C) (x : epdSamples B u v Ω) (i : epfLiftCoord B) :
    |(epdCoordinates u v T x i:ℝ)| ≤ epdSize B C * 2^v := by
  unfold epdSize
  cases i with
  | inl e =>
    apply (epd_sum_bound hb hu (x.1 e)).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hc,epd_rad_sum_pos B]) (by positivity)
  | inr e =>
    simp only [epdCoordinates,Sum.elim_inr,Int.cast_mul,Int.cast_natCast,
      Int.cast_add,abs_mul,Nat.abs_cast]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)).trans
    rw [mul_add]
    linarith only [h x.2 e,epd_index_bound hb hu x.1 e,
      show 0 ≤ (2:ℝ)^v by positivity]

end EPDScale

section EPDMake
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {T : Ω → epfR × B → ℤ} {G : Ω → ℂ}

noncomputable def epdSwell (B : Finset ℕ) (C : ℝ) :=
  ((1+C) ^ Fintype.card (epfR × B))^2

noncomputable def epdMake (L u : ℕ) [NeZero L] (T : Ω → epfR × B → ℤ)
    (G : Ω → ℂ) (P : Ω → ℝ) (hp : ∀ x,0 ≤ P x) (C J : ℝ) :=
  epfSigned.push ⟨G,epdLaw (J+epdSwell B C) P hp⟩ (fun x => epdPlate u L (T x))

lemma epd_make_image (L u : ℕ) [NeZero L] (T : Ω → epfR × B → ℤ)
    (G : Ω → ℂ) (P : Ω → ℝ) (hp : ∀ x,0 ≤ P x) (C J : ℝ) :
    epdImage (epdMake L u T G P hp C J).p (fun x => epdPlate u L (T x)) P (J+epdSwell B C) := by
  intro F
  change ((epdLaw _ P hp).push _).E F = _
  rw [epLaw.push_E]
  simp only [epdLaw,epLaw.E,mul_sum,mul_assoc]

omit [NeZero L] in
lemma epd_plate_mesh (z : epfR × B → ℤ) : epfMeshRows B u (epdPlate u L z) :=
  fun _ _ => dvd_mul_right _ _

omit [Fintype Ω] in
lemma epd_plate_cube (hc : 0 ≤ C) (hv : v ≤ N)
    (h : epdBound u v T C) (x : Ω) : epfCube (C*2^N) (epdPlate u L (T x)) := by
  intro e
  rw [epdPlate]
  apply (epf_len_mul _ _).trans
  apply (mul_le_mul (epf_len_cast _) (epf_len_zcast _) (epf_len_nonneg _) (Nat.cast_nonneg _)).trans
  exact (h x e).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hv) hc)

lemma epd_make_bound (hc : 0 ≤ C) (hv : v ≤ N) (h : epdBound u v T C)
    (hp : ∀ x,0 ≤ P x) (hg : ∀ x, ‖G x‖ ≤ Real.exp J*P x) :
    epfMaskData (epdMake L u T G P hp C J) u N := by
  have hh : epfBound (⟨G,epdLaw (J+epdSwell B C) P hp⟩ : epfSigned Ω)
      (fun _ => epdSwell B C) := by
    intro x
    change ‖G x‖*epdSwell B C ≤ Real.exp (J+epdSwell B C)*P x
    rw [Real.exp_add]
    have hn : 0 ≤ epdSwell B C := sq_nonneg _
    apply (mul_le_mul_of_nonneg_right (hg _) hn).trans
    rw [mul_right_comm (Real.exp J) (P x)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
      (Real.exp_pos _).le) (hp x)
  refine ⟨hh.push (fun x => epdPlate u L (T x)) _ (fun _ => sq_nonneg _) ?_,?_⟩
  · intro x _
    exact pow_le_pow_left₀ (epf_vecwt_pos (by positivity) _).le
      ((epd_plate_cube hc hv h x).weight (by positivity)) _
  intro y hy
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hy
  by_cases he : epdPlate u L (T x)=y
  · rw [← he]
    exact epd_plate_mesh _
  exact False.elim (hx (ite_eq_right he))

end EPDMake

section EPDKernel
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {T : Ω → epfR × B → ℤ} {G : Ω → ℂ}

noncomputable def epdTone (u : ℕ) (z : epfR × B → ℤ) (y : epfR → ℝ) :=
  ∏ i : epfR, ∏ b : B, epfUnit ((z (i,b):ℝ)*((epfQ b u:ℝ)*y i))

noncomputable def epdKernel (u : ℕ) (T : Ω → epfR × B → ℤ)
    (G : Ω → ℂ) (y : epfR → ℝ) :=
  ∑ x, G x * epdTone u (T x) y

def epdPositive (u : ℕ) (T : Ω → epfR × B → ℤ) (G : Ω → ℂ) : Prop :=
  ∀ y, ∃ a : ℝ, 0 ≤ a ∧ epdKernel u T G y = (a:ℂ)

def epdPass (u N : ℕ) (T : Ω → epfR × B → ℤ) (G : Ω → ℂ) (y : epfR → ℝ) :=
  ∀ z, (∀ i, |z i-y i| * 2^N ≤ 1) → 1 ≤ (epdKernel u T G z).re

lemma epd_unit_int (x : epfG m) (k : ℤ) :
    epfUnit (k * epfAngle x) = stdAddChar ((k : epfG m)*x) := by
  have he : (k : epfG m)*x = ↑(k*x.valMinAbs) := by rw [Int.cast_mul,coe_valMinAbs]
  rw [he,stdAddChar_coe,epfAngle,epfUnit]
  congr 1
  push_cast
  ring

omit [NeZero L] in
lemma epd_plate_wave (hm : 2^m ∣ L) (u : ℕ) (z : epfR × B → ℤ)
    (t : epfVec epfR (2^m)) :
    epfWaveRow hm (epdPlate u L z) t = epdTone u z (fun i => epfAngle (t i)) := by
  rw [epfWaveRow,epdTone]
  apply prod_congr rfl
  intro i _
  rw [epfTotal,sum_mul,epf_char_sum]
  apply prod_congr rfl
  intro b _
  rw [epfRowVec,epdPlate,map_mul (epfDown hm),map_natCast (epfDown hm),map_intCast (epfDown hm),
    ← mul_assoc (z (i,b):ℝ),← Int.cast_natCast (epfQ b u) (R:=ℝ),← Int.cast_mul,epd_unit_int,Int.cast_mul,Int.cast_natCast]
  rw [mul_comm (epfQ b u:epfG m)]

lemma epd_make_wave (hm : 2^m ∣ L) (hp : ∀ x,0 ≤ P x) (t : epfVec epfR (2^m)) :
    epfMaskPattern hm (epdMake L u T G P hp C J) t =
      epdKernel u T G (fun i => epfAngle (t i)) := by
  rw [epfMaskPattern,epdMake,epfSigned.push_val]
  exact sum_congr rfl (fun x _ => congrArg (G x * ·) (epd_plate_wave hm _ _ _))

lemma epd_make_paint (hm : 2^m ∣ L) (hp : ∀ x,0 ≤ P x) (h : epdPositive u T G) :
    epfPaint hm (epdMake L u T G P hp C J) := by
  intro t
  obtain ⟨a,ha,he⟩ := h (fun i => epfAngle (t i))
  rw [epfShade,epd_make_wave,he,Complex.ofReal_re]
  exact ⟨rfl,ha⟩

lemma epd_make_pass (hm : 2^m ∣ L) (hp : ∀ x,0 ≤ P x) (h : epdPass u N T G y) :
    epfAccept hm N (epdMake L u T G P hp C J) y := by
  intro t ht
  rw [epfShade,epd_make_wave]
  exact h _ ht

end EPDKernel

section EPDIssue
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {T : Ω → epfR × B → ℤ} {G : Ω → ℂ}

noncomputable def epdInstall (B : Finset ℕ) (A C : ℝ) :=
  epdOver B (epdSize B C)+144*A+epdSwell B C

structure epdStation (hm : 2^m ∣ L) (B : Finset ℕ) (p : ℕ → ℕ → ℝ)
    (u v N : ℕ) (W : Finset ℕ) (A C : ℝ) (f : epfSigned (epfDeck B L)) : Prop where
  model : epfModel B p
  start : u ≤ v
  stop : v ≤ N
  dense : Ico u v ⊆ W
  pos : 0 ≤ C
  room : 4*(epdSize B C*2^v) ≤ (2:ℝ)^m
  channel : epfChannel hm B p (fun _ => True) u v N f
  image : epdImage f.p (@epdDeck B u v L _) (epBWeight p) A

lemma epd_issue (h : epdStation hm B p u v N W A C f)
    (hb : epdBound u v T C) (hp : ∀ x,0 ≤ P x) (hh : epdFrame B p u v T P H)
    (hg : ∀ x,‖G x‖ ≤ Real.exp J*P x) (hg' : epdPositive u T G) :
    epfIssue hm W u v N f (epdMake L u T G P hp C J)
      (epdInstall B A C+H+J+180*epgWidth u v) := by
  refine ⟨epd_make_bound h.pos h.stop hb hp hg,epd_make_paint hm hp hg',?_⟩
  have he := epd_image_lift hm h.model h.image (epd_make_image L u T G P hp C J)
  refine (epd_transport h.dense h.start he (epd_size_one _ h.pos) h.room
    (epd_coordinates_bound h.model h.start h.pos hb) hh).mono ?_
  unfold epdInstall
  exact le_of_eq (by ring)

def epdBins {α : Type} (c : epfR → ℕ) (R : ℝ → Prop)
    (σ : (epfR → ℝ) → α) (u v : ℕ) (D : ℝ) :=
  ∀ z, ∃ S : Finset (epfR → ℝ), (S.card:ℝ) ≤ Real.exp D ∧ (∀ x∈S,epfAll R x) ∧
    ∀ x, epfAll R x → epfSTag c u x = z →
      ∃ y∈S,epfSTag c v x = epfSTag c v y ∧ σ x=σ y

def epdBatch {α : Type} (c : epfR → ℕ) (R : ℝ → Prop)
    (σ : (epfR → ℝ) → α) (u v N : ℕ) (T : Ω → epfR × B → ℤ) (P : Ω → ℝ) (J : ℝ) :=
  ∀ y,epfAll R y → ∃ G : Ω → ℂ, (∀ x,‖G x‖ ≤ Real.exp J*P x) ∧ epdPositive u T G ∧
    ∀ x,epfAll R x → epfSTag c v x = epfSTag c v y → σ x=σ y → epdPass u N T G x

lemma epd_offer {α : Type} {σ : (epfR → ℝ) → α}
    (h : epdStation hm B p u v N W A C f)
    (hs : epdBins c R σ u v D) (hb : epdBound u v T C) (hp : ∀ x,0 ≤ P x)
    (hh : epdFrame B p u v T P H) (hg : epdBatch c R σ u v N T P J)
    (he : D + (epdInstall B A C+H+J+180*epgWidth u v) ≤ E) :
    epdOffer hm B p W c R u v N E := by
  refine ⟨f,D,_,he,h.channel,?_⟩
  intro z
  obtain ⟨S,hS,hR,hcover⟩ := hs z
  choose G h₁ h₂ h₃ using hg
  let V := fun y => if hy : epfAll R y then G y hy else 0
  let U := fun y => (epfSTag c v y,epdMake L u T (V y) P hp C J)
  refine ⟨S.image U,(Nat.cast_le.mpr card_image_le).trans hS,?_,?_⟩
  · intro j hj
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    simp only [U,V,dite_eq_left (hR y hy)]
    exact epd_issue h hb hp hh (h₁ y (hR y hy)) (h₂ y (hR y hy))
  intro x hx ht
  obtain ⟨y,hy,hy',ht'⟩ := hcover x hx ht
  refine ⟨U y,mem_image_of_mem _ hy,hy',?_⟩
  simp only [U,V,dite_eq_left (hR y hy)]
  exact epd_make_pass hm hp (h₃ y (hR y hy) x hx hy' ht')

end EPDIssue

section EPDProduct
open Finset AddChar ZMod
open scoped Classical
variable {Ω ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i,DecidableEq (β i)]
    {S : Finset Ω} {q : ∀ i,Ω → β i} {w : ∀ i,β i → ℝ} {D : ι → ℝ} {j : ι}

lemma epd_product (hi : ∀ x∈S,∀ y∈S,(∀ i,q i x=q i y) → x=y)
    (hp : ∀ i z,0 ≤ w i z)
    (hc : ∀ i,∑ z∈S.image (q i),w i z ≤ D i) :
    ∑ x∈S,∏ i,w i (q i x) ≤ ∏ i,D i := by
  let f := fun x i => q i x
  have hh : Set.InjOn f S := fun x hx y hy he => hi _ hx _ hy (congrFun he)
  have he : S.image f ⊆ Fintype.piFinset (fun i => S.image (q i)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ hx)
  apply le_trans _ (prod_le_prod₀ (s:=univ) (fun i _ =>
    sum_nonneg (fun z _ => hp i z)) (fun i _ => hc i))
  rw [prod_univ_sum (fun i => S.image (q i)) w]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg he
    (fun z _ _ => prod_nonneg (fun i _ => hp i (z i))))
  rw [sum_image hh]

lemma epd_product_at (D : ι → ℝ) (j : ι) (d : ℝ) :
    (∏ i, if i=j then d else D i) = d * ∏ i∈univ.erase j,D i := by
  rw [← mul_prod_erase _ _ (mem_univ j),ite_eq_left rfl]
  exact congrArg (d * ·) (prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1)

lemma epd_product_cond (hi : ∀ x∈S,∀ y∈S,(∀ i,q i x=q i y) → x=y)
    (hp : ∀ i z,0 ≤ w i z) (hd : ∀ i,0 ≤ D i)
    (hu : ∑ z∈S.image (q j),w j z ≤ D j)
    (hc : ∀ T : Finset Ω,T ⊆ S → (∀ x∈T,∀ y∈T,q j x=q j y) →
      ∀ i,i ≠ j → ∑ z∈T.image (q i),w i z ≤ D i) :
    ∑ x∈S,∏ i,w i (q i x) ≤ ∏ i,D i := by
  rw [← sum_fiberwise_of_maps_to
    (show ∀ x∈S,q j x∈S.image (q j) from fun _ hx => mem_image_of_mem _ hx)]
  have he : (∏ i,D i) = D j * ∏ i∈univ.erase j,D i := (mul_prod_erase _ _ (mem_univ j)).symm
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (prod_nonneg (fun i _ => hd i)))
  rw [sum_mul]
  refine sum_le_sum (fun z hz => ?_)
  rw [← epd_product_at]
  let T := S.filter (fun x => q j x=z)
  have ht : T ⊆ S := filter_subset _ _
  refine epd_product (S:=T) (fun x hx y hy => hi x (ht hx) y (ht hy)) hp ?_
  intro i
  by_cases hh : i=j
  · subst i
    have hh : T.image (q j) = {z} := by
      obtain ⟨x,hx,he⟩ := mem_image.mp hz
      exact eq_singleton_iff_unique_mem.mpr ⟨mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,he⟩,he⟩,
        by rintro y hy;obtain ⟨x,hx,rfl⟩ := mem_image.mp hy;exact (mem_filter.mp hx).2⟩
    rw [hh,sum_singleton,ite_eq_left rfl]
  rw [ite_eq_right hh]
  exact hc T ht (fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) i hh

end EPDProduct

section EPDSlab
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_base_card (ht : epfTriple B p d τ) : Fintype.card B = 3 := by
  rw [Fintype.card_coe,ht.radices]
  rcases ht.last with rfl|rfl <;> norm_num

lemma epd_base_min (ht : epfTriple B p d τ) (b : B) : 3 ≤ b.val := by
  obtain ⟨b,hh⟩ := b
  change 3 ≤ b
  rw [ht.radices] at hh
  simp only [mem_insert,mem_singleton] at hh
  rcases ht.last with rfl|rfl <;> omega

lemma epd_base_admissible (hb : epfModel B p) (ht : epfTriple B p d τ) : epBAdmissible B p := by
  refine ⟨⟨fun b => hb.radix _ b.2,
    fun i j h => hb.independent _ i.2 _ j.2 (fun he => h (Subtype.ext he))⟩,
    fun b h x _ => hb.nonneg b h x,hb.mass,epfAtom,?_,?_⟩
  · rw [ht.radices]
    rcases ht.last with rfl|rfl <;> norm_num [epfAtom,epfSel]
  intro b h x hx
  have hh := hb.radix b h
  refine (ht.atom _ h _ hx).trans_eq ?_
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]

def epdSlab (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (u v : ℕ) (H : ℝ) :=
  ∀ S : Finset (epdWord B u v), (∀ x∈S,∀ y∈S,|(epdSum x:ℝ)-epdSum y| < 2^u) →
    ∑ x∈S,epBWeight p x ≤ Real.exp H

lemma epd_sum_value (x : epdWord B u v) :
    epdSum x = epBValue (fun b : B => epfQIdx b u) x := by
  simp only [epdSum,epBValue,epfQ,epNatRay,pow_add,mul_sum,← mul_assoc,
    Nat.cast_sum,Nat.cast_mul]

lemma epd_edge (hb : epfModel B p) (b : B) (u : ℕ) :
    2^u ≤ b.val^epfQIdx b u ∧ b.val^epfQIdx b u < b.val*2^u :=
  ⟨epfQ_ge (hb.radix _ b.2) _,epfQ_lt (hb.radix _ b.2) _⟩

lemma epd_slab (hb : epfModel B p) (ht : epfTriple B p d τ) (he : 0 < ε) :
    ∃ C : ℝ, ∀ {u v : ℕ}, u ≤ v → epdSlab B p u v (C+(ε-1)*epgWidth u v) := by
  obtain ⟨C,hC,h⟩ := epB_upper (epd_base_admissible hb ht) ε he
  refine ⟨Real.log C,?_⟩
  intro u v hu S hs
  rw [Real.exp_add,Real.exp_log hC,epgWidth,Nat.cast_sub hu,← mul_assoc]
  refine h u v hu (fun b => epfQIdx b u) (epdN u v) (fun b => epd_edge hb b _) ?_ S ?_
  · intro b
    rw [epdN,Nat.add_sub_of_le (epfQIdx_mono _ hu)]
    exact epd_edge hb b _
  intro x hx y hy
  have hh := (abs_lt.mp (hs _ hx _ hy)).2
  rw [epd_sum_value,epd_sum_value,Int.cast_natCast,Int.cast_natCast,sub_lt_iff_lt_add,
    (add_comm)] at hh
  exact_mod_cast hh.le

lemma epd_slab_one (hb : epfModel B p) (u v : ℕ) : epdSlab B p u v 0 := by
  intro S _
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun x _ _ => epd_base_nn hb x))
  rw [Real.exp_zero]
  have h (b : B) : (∑ x : Fin b.val,p b x.val) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => p b i)]
    exact hb.mass _ b.2
  unfold epBWeight
  rw [← Fintype.prod_sum (fun b : B => fun z : Fin (epdN u v b) → Fin b.val => ∏ i,p b (z i).val)]
  apply prod_le_one₀
  · exact fun b _ => sum_nonneg (fun _ _ => prod_nonneg (fun _ _ => hb.nonneg _ b.2 _))
  intro b _
  rw [← Fintype.prod_sum (fun _ : Fin (epdN u v b) => fun z : Fin b.val => p b z.val)]
  simp [h]

end EPDSlab

section EPDUnmasked
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {T : Ω → epfR × B → ℤ} {G : Ω → ℂ}

omit [Fintype Ω] in
lemma epd_base_inj (hb : epfModel B p)
    {S : Finset (epdSamples B u v Ω)} (h : epdNarrow (epdCoordinates u v T) (2^u) S)
    (ht : Function.Injective T) :
    ∀ x∈S,∀ y∈S,(∀ i,x.1 i=y.1 i) → x=y := by
  intro x hx y hy he
  refine Prod.ext (funext he) (ht ?_)
  funext e
  have hh := epd_frame_right hb h hx hy e
  rw [funext he] at hh
  exact add_left_cancel hh

omit [Fintype Ω] in
lemma epd_base_image {S : Finset (epdSamples B u v Ω)}
    (h : epdNarrow (epdCoordinates u v T) (2^u) S) (hs : epdSlab B p u v H)
    (e : epfR × epfR) :
    ∑ y∈S.image (fun x => x.1 e),epBWeight p y ≤ Real.exp H := by
  refine hs _ ?_
  intro x hx y hy
  obtain ⟨x₀,hx₀,rfl⟩ := mem_image.mp hx
  obtain ⟨y₀,hy₀,rfl⟩ := mem_image.mp hy
  exact epd_frame_left h hx₀ hy₀ e

omit [Fintype Ω] in
lemma epd_unmasked (hb : epfModel B p) (ht : Function.Injective T)
    (hs : epdSlab B p u v H) (hp : ∀ x,P x ≤ Real.exp J) :
    epdFrame B p u v T P (144*H+J) := by
  intro S h
  have hh := epd_product (β:=fun _ : epfR × epfR => epdWord B u v)
    (q:=fun i x => x.1 i) (w:=fun _ => epBWeight p) (D:=fun _ => Real.exp H)
    (S:=S) (epd_base_inj hb h ht) (fun _ x => epd_base_nn hb x) (epd_base_image h hs)
  rw [prod_const,card_univ,show Fintype.card (epfR × epfR) = 144 by simp [epfR],
    ← Real.exp_nat_mul,Nat.cast_ofNat] at hh
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (Real.exp_pos J).le)
  rw [sum_mul]
  exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hp _)
    (prod_nonneg fun _ _ => epd_base_nn hb _))

lemma epd_frame_zero (hb : epfModel B p) (u v : ℕ) :
    epdFrame B p u v (fun _ : Unit => 0) (fun _ => 1) 0 := by
  simpa only [mul_zero,add_zero] using epd_unmasked hb
    (T:=fun _ : Unit => (0:epfR × B → ℤ)) (fun _ _ _ => Subsingleton.elim _ _) (epd_slab_one hb u v)
    (P:=fun _ => 1) (J:=0) (fun _ => Real.exp_zero.ge)

end EPDUnmasked

section EPDLift
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

abbrev epdRow (aux : Bool) (B : Finset ℕ) (u v : ℕ) := epgLiftWord aux B (epdN u v)

def epdRowBase {aux : Bool} (x : epdRow aux B u v) (j : epfR) : epdWord B u v :=
  fun b i => (x b i).1 j

def epdLiftReady (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (d : ℕ) (aux : Bool) (u v : ℕ) (H : ℝ) :=
  ∀ S : Finset (epdRow aux B u v),
    (∀ x∈S,∀ y∈S,∀ j,|(epdSum (epdRowBase x j):ℝ)-epdSum (epdRowBase y j)| < 2^u) →
    (∀ x∈S,∀ y∈S,∀ b : B, (aux=false ∨ b.val ≠ d) →
      epgLiftIndex epdRowSign (x b) = epgLiftIndex epdRowSign (y b)) →
    ∑ x∈S,epgLiftMass p x ≤ Real.exp H

lemma epd_base_difference {aux : Bool} (x y : epdRow aux B u v) (j : epfR) :
    ∑ b : B, epBScale u (fun b => epfQIdx b u) b *
      ((epgLiftNum (x b) j:ℝ) - epgLiftNum (y b) j) =
      ((epdSum (epdRowBase x j):ℝ)-epdSum (epdRowBase y j)) / 2^u := by
  rw [epdSum,epdSum,Int.cast_sum,Int.cast_sum,← sum_sub_distrib,sum_div]
  refine sum_congr rfl (fun b _ => ?_)
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    Int.cast_natCast,← mul_sub,epBScale,div_mul_eq_mul_div,
    epfQ,Nat.cast_pow]
  rfl

lemma epd_row_depth (hb : epfModel B p) (hu : u ≤ v) (b : B)
    (hk : (b.val:ℝ) ≤ K) :
    |(epdN u v b:ℝ) * Real.log b.val - epgWidth u v| ≤ K := by
  have ha := hb.radix _ b.2
  obtain ⟨hl,hh⟩ := epB_log_edge ha (epd_edge hb b u)
  obtain ⟨hl',hh'⟩ := epB_log_edge ha (epd_edge hb b v)
  have he := (Real.log_le_self (Nat.cast_nonneg (α:=ℝ) b.val)).trans hk
  rw [epdN,epgWidth,Nat.cast_sub (epfQIdx_mono _ hu),Nat.cast_sub hu,abs_le]
  constructor <;> linarith only [hl,hh,hl',hh',he]

lemma epd_row_limit (hb : epfModel B p) (hl : epgLift B p d) (he : 0 < ε) :
    ∃ C : Bool → ℝ, ∀ {u v : ℕ}, u ≤ v → ∀ aux : Bool,
      epdLiftReady B p d aux u v (C aux-(12+epgDelta aux d-ε)*epgWidth u v) := by
  obtain ⟨K,hK,hB⟩ := ep_finite_bound (fun b : B => (b.val:ℝ))
  choose C hC hh using fun aux => hl aux epdRowSign epd_row_abs ε K he hK
  refine ⟨C,?_⟩
  intro u v hu aux S hs ht
  apply hh aux _ (epf_width_nn _ _) _ (fun b => epd_row_depth hb hu b (hB b))
    (epBScale u (fun b => epfQIdx b u)) (fun b => epBScale_bounds hK _ _ (hB b) (epd_edge hb b u))
    S _ ht
  intro x hx y hy j
  rw [epd_base_difference,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^u)]
  exact (div_le_one_of_le₀ (hs _ hx _ hy j).le (by positivity)).trans hK

end EPDLift

section EPDMarks
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

def epdAux (i : epfR) := decide (i=0)

abbrev epdStrip (B : Finset ℕ) (u v : ℕ) (i : epfR) :=
  ∀ b : B, Fin (epdN u v b) → epgMaskDigit (epdAux i) b.val

abbrev epdStrips (B : Finset ℕ) (u v : ℕ) := ∀ i,epdStrip B u v i

abbrev epdMarks (B : Finset ℕ) (u v : ℕ) := epdStrips B u v × ↥(epdFreq (v-u))

noncomputable def epdMaskWeight (x : epdStrips B u v) :=
  ∏ i : epfR, ∏ b : B,epgMaskWt (x i b)

def epdTranslate (d : ℕ) (c : epfR → ℕ) (k : ℤ) (e : epfR × B) : ℤ :=
  if e.2.val=d then k*(c e.1) else 0

def epdMove (d : ℕ) (c : epfR → ℕ) (x : epdMarks B u v) (e : epfR × B) : ℤ :=
  epgMaskTotal (x.1 e.1 e.2) + epdTranslate d c x.2.val e

def epdJoin (i : epfR) (x : epdSamples B u v (epdMarks B u v)) :
    epdRow (epdAux i) B u v :=
  fun b l => ((fun j => x.1 (i,j) b l),x.2.1 i b l)

lemma epd_join_index (i : epfR) (x : epdSamples B u v (epdMarks B u v)) (b : B)
    (d : ℕ) (c : epfR → ℕ) :
    epdSignedIndex x.1 (i,b)+epdMove d c x.2 (i,b) =
    epgLiftIndex epdRowSign (epdJoin i x b) + epdTranslate d c x.2.2.val (i,b) := by
  rw [epdMove,← add_assoc]
  rfl

lemma epd_mask_weight_pos (x : epdStrips B u v) : 0 ≤ epdMaskWeight x :=
  prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => (epg_mask_wt_positive _).le))

lemma epd_join_mass (p : ℕ → ℕ → ℝ) (i : epfR) (x : epdSamples B u v (epdMarks B u v)) :
    epgLiftMass p (epdJoin i x) =
      (∏ j,epBWeight p (x.1 (i,j))) * ∏ b : B,epgMaskWt (x.2.1 i b) := by
  unfold epgLiftMass
  change (∏ b : B,epgLocalWt p (epdJoin i x b)) = _
  simp only [epg_local_wt,prod_mul_distrib]
  congr 1
  rw [prod_comm]
  rfl

lemma epd_join_total (p : ℕ → ℕ → ℝ) (x : epdSamples B u v (epdMarks B u v)) :
    (∏ i : epfR,epgLiftMass p (epdJoin i x)) =
      (∏ i,epBWeight p (x.1 i)) * epdMaskWeight x.2.1 := by
  simp only [epd_join_mass,prod_mul_distrib,epdMaskWeight,Fintype.prod_prod_type]

lemma epd_join_nn (hb : epfModel B p) {aux : Bool} (x : epdRow aux B u v) :
    0 ≤ epgLiftMass p x :=
  prod_nonneg (fun b _ => prod_nonneg (fun _ _ => epg_lift_prob_nonneg hb b.2 _))

end EPDMarks

section EPDResolve
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {S : Finset (epdSamples B u v (epdMarks B u v))}
    {a b : epdSamples B u v (epdMarks B u v)} {i : epfR}

lemma epd_fix_join (hb : epfModel B p)
    (h : epdNarrow (epdCoordinates u v (epdMove d c)) (2^u) S)
    (ha : a∈S) (hb' : b∈S) (i : epfR) (r : B) :
    epgLiftIndex epdRowSign (epdJoin i a r) + epdTranslate d c a.2.2.val (i,r) =
      epgLiftIndex epdRowSign (epdJoin i b r) + epdTranslate d c b.2.2.val (i,r) := by
  rw [← epd_join_index,← epd_join_index]
  exact epd_frame_right hb h ha hb' (i,r)

lemma epd_fix_aux (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hc : ∀ j,0<c j)
    (h : epdNarrow (epdCoordinates u v (epdMove d c)) (2^u) S)
    (ha : a∈S) (hb' : b∈S) (he : epdJoin 0 a = epdJoin 0 b) :
    a.2.2=b.2.2 := by
  let r : B := ⟨d,by rw [ht.radices];simp⟩
  have hh := epd_fix_join hb h ha hb' 0 r
  rw [he] at hh
  have he' := add_left_cancel hh
  simp only [epdTranslate,show r.val=d by rfl] at he'
  have hn : (c 0:ℤ) ≠ 0 := by exact_mod_cast (hc 0).ne'
  exact Subtype.ext (mul_right_cancel₀ hn he')

lemma epd_join_inj (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hc : ∀ j,0<c j)
    (h : epdNarrow (epdCoordinates u v (epdMove d c)) (2^u) S)
    (ha : a∈S) (hb' : b∈S) (he : ∀ i,epdJoin i a = epdJoin i b) : a=b := by
  refine Prod.ext ?_ (Prod.ext ?_ (epd_fix_aux hb ht hc h ha hb' (he 0)))
  · funext e r l
    exact congrFun (Prod.mk.inj (congrFun (congrFun (he e.1) r) l)).1 e.2
  · funext i r l
    exact (Prod.mk.inj (congrFun (congrFun (he i) r) l)).2

lemma epd_join_cap (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hc : ∀ j,0<c j)
    (h : epdNarrow (epdCoordinates u v (epdMove d c)) (2^u) S)
    (hi : epdLiftReady B p d (epdAux i) u v H)
    (hs : i ≠ 0 → ∀ a∈S,∀ b∈S,epdJoin 0 a=epdJoin 0 b) :
    ∑ y∈S.image (epdJoin i),epgLiftMass p y ≤ Real.exp H := by
  apply hi
  · intro x hx y hy j
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
    exact epd_frame_left h ha hb' (i,j)
  intro x hx y hy r hr
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hy
  have hh := epd_fix_join hb h ha hb' i r
  rcases hr with hi|hr
  · have hi' : i≠0 := by simpa [epdAux] using hi
    rw [epd_fix_aux hb ht hc h ha hb' (hs hi' _ ha _ hb')] at hh
    exact add_right_cancel hh
  simpa only [epdTranslate,ite_eq_right hr,add_zero] using hh

end EPDResolve

section EPDFrame
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}
variable {S : Finset (epdSamples B u v (epdMarks B u v))}
    {a b : epdSamples B u v (epdMarks B u v)} {i : epfR}

lemma epd_sum_aux (F : Bool → ℝ) :
    ∑ i : epfR,F (epdAux i) = 11 * F false + F true := by
  rw [← sum_erase_add _ _ (mem_univ (0 : epfR))]
  have hh : ∑ i ∈ univ.erase (0:epfR), F (epdAux i) = ∑ _i∈univ.erase (0:epfR),F false :=
    sum_congr rfl fun i hi => by simp [epdAux,(mem_erase.mp hi).1]
  rw [hh,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul]
  norm_num [epfR,epdAux]

noncomputable def epdMainWt (x : epdMarks B u v) :=
  epdMaskWeight x.1 * Real.exp (-epgWidth u v)

lemma epd_marks_frame (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hc : ∀ j,0<c j) (F : Bool → ℝ)
    (hs : ∀ aux,epdLiftReady B p d aux u v (F aux)) :
    epdFrame B p u v (epdMove (u:=u) (v:=v) d c) epdMainWt (11*F false + F true - epgWidth u v) := by
  intro S h
  have hh : ∑ x∈S,∏ i : epfR,epgLiftMass p (epdJoin i x) ≤
      ∏ i : epfR,Real.exp (F (epdAux i)) := by
    refine epd_product_cond (β:=fun i => epdRow (epdAux i) B u v)
      (j:=0) (q:=epdJoin) (w:=fun _ => epgLiftMass p)
      (D:=fun i => Real.exp (F (epdAux i)))
      (fun _ ha _ hb' => epd_join_inj hb ht hc h ha hb') (fun _ => epd_join_nn hb)
      (fun _ => (Real.exp_pos _).le) ?_ ?_
    · exact epd_join_cap hb ht hc h (hs _) (fun hh => False.elim (hh rfl))
    · intro T ht' hj i _
      exact epd_join_cap hb ht hc (epd_small_subset h ht') (hs _) (fun _ => hj)
  rw [← Real.exp_sum,epd_sum_aux] at hh
  rw [sub_eq_add_neg,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
  rw [sum_mul]
  exact le_of_eq (sum_congr rfl fun x _ => by
    rw [epd_join_total,epdWeight,epdMainWt,mul_assoc])

noncomputable def epdLiftRate (d : ℕ) (ε : ℝ) :=
  145 + (11*epgDelta false d + epgDelta true d) - 12*ε

lemma epd_main_frame (hb : epfModel B p) (ht : epfTriple B p d τ)
    (hl : epgLift B p d) (he : 0<ε) :
    ∃ C : ℝ, ∀ {u v : ℕ}, u ≤ v → ∀ {c : epfR → ℕ}, (∀ j,0<c j) →
      epdFrame B p u v (epdMove (u:=u) (v:=v) d c) epdMainWt (C-epdLiftRate d ε * epgWidth u v) := by
  obtain ⟨C,hC⟩ := epd_row_limit hb hl he
  refine ⟨11*C false+C true,?_⟩
  intro u v hu c hc
  have hh := epd_marks_frame hb ht hc _ (hC hu)
  convert hh using 1
  unfold epdLiftRate
  ring

end EPDFrame

section EPDShift
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

abbrev epdTicks (B : Finset ℕ) (u v : ℕ) := epfR × B → ↥(epdFreq (v-u))

def epdTick (x : epdTicks B u v) (e : epfR × B) : ℤ := (x e).val

noncomputable def epdTickWt (_x : epdTicks B u v) :=
  Real.exp (-36*epgWidth u v)

lemma epd_tick_frame (hb : epfModel B p) {ε : ℝ} (h : epdSlab B p u v (H+(ε-1)*epgWidth u v)) :
    epdFrame B p u v (@epdTick B u v) epdTickWt (144*H+(144*ε-180)*epgWidth u v) := by
  have he : Function.Injective (@epdTick B u v) :=
    fun x y h => funext (fun i => Subtype.ext (congrFun h i))
  have hh := epd_unmasked hb he h (P:=epdTickWt) (J:=-36*epgWidth u v) (fun _ => le_rfl)
  convert hh using 1
  ring

lemma epd_width_exp (u v : ℕ) : Real.exp (epgWidth u v) = 2^(v-u) := by
  rw [epgWidth,Real.exp_nat_mul,Real.exp_log (by norm_num)]

lemma epd_width_mul (hu : u ≤ v) : (2:ℝ)^u * 2^(v-u) = 2^v := by
  rw [← pow_add,Nat.add_sub_of_le hu]

lemma epd_tick_abs {r : ℕ} (k : ↥(epdFreq r)) : |(k.val:ℝ)| ≤ 2^r := by
  have h : |k.val| ≤ (2:ℤ)^r := abs_le.mpr (mem_Icc.mp k.2)
  exact_mod_cast h

lemma epd_tick_bound (hb : epfModel B p) (hu : u ≤ v) (b : B) (k : ↥(epdFreq (v-u))) :
    (epfQ b u:ℝ) * |(k.val:ℝ)| ≤ epdRadSum B * 2^v := by
  apply (mul_le_mul (epfQ_lt_real (hb.radix _ b.2) u).le (epd_tick_abs k)
    (abs_nonneg _) (by positivity)).trans
  rw [mul_assoc,epd_width_mul hu]
  exact mul_le_mul_of_nonneg_right (epd_rad_sum_ge b) (by positivity)

lemma epd_mask_bound (hb : epfModel B p) (ht : epfTriple B p d τ) (hu : u ≤ v)
    (x : epdStrips B u v) (e : epfR × B) :
    (epfQ e.2 u:ℝ) * |(epgMaskTotal (x e.1 e.2):ℝ)| ≤ epdRadSum B * 2^v := by
  apply (mul_le_mul_of_nonneg_left (epg_mask_abs (epd_base_min ht e.2) _)
    (Nat.cast_nonneg (epfQ e.2 u))).trans
  rw [← Nat.cast_mul,epdN,← epfQ_ratio e.2.val hu]
  exact (epfQ_lt_real (hb.radix _ e.2.2) v).le.trans
    (mul_le_mul_of_nonneg_right (epd_rad_sum_ge _) (by positivity))

noncomputable def epdCoef (c : epfR → ℕ) := ∑ i,(c i:ℝ)

lemma epd_coef_nn (c : epfR → ℕ) : 0 ≤ epdCoef c := sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma epd_coef_le (c : epfR → ℕ) (i : epfR) : (c i:ℝ) ≤ epdCoef c :=
  single_le_sum (f:=fun i => (c i:ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)

noncomputable def epdRadius (B : Finset ℕ) (c : epfR → ℕ) :=
  epdRadSum B * (1+epdCoef c)

lemma epd_rad_sum_le (B : Finset ℕ) (c : epfR → ℕ) : epdRadSum B ≤ epdRadius B c :=
  le_mul_of_one_le_right (epd_rad_sum_pos _) (le_add_of_nonneg_right (epd_coef_nn _))

lemma epd_radius_nonneg (B : Finset ℕ) (c : epfR → ℕ) : 0 ≤ epdRadius B c :=
  (epd_rad_sum_pos _).trans (epd_rad_sum_le _ _)

lemma epd_radius_tick (hb : epfModel B p) (hu : u ≤ v) (c : epfR → ℕ) :
    epdBound u v (@epdTick B u v) (epdRadius B c) := by
  intro x e
  exact (epd_tick_bound hb hu e.2 (x e)).trans
    (mul_le_mul_of_nonneg_right (epd_rad_sum_le _ _) (by positivity))

lemma epd_radius_main (hb : epfModel B p) (ht : epfTriple B p d τ) (hu : u ≤ v)
    (c : epfR → ℕ) : epdBound u v (epdMove (B:=B) (u:=u) (v:=v) d c) (epdRadius B c) := by
  intro x e
  rw [epdMove,Int.cast_add]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)).trans
  rw [mul_add,epdRadius,mul_add,mul_one,add_mul]
  apply add_le_add (epd_mask_bound hb ht hu x.1 e)
  rw [mul_right_comm _ (epdCoef c)]
  unfold epdTranslate
  split
  · rw [Int.cast_mul,abs_mul,Int.cast_natCast,Nat.abs_cast,← mul_assoc]
    exact mul_le_mul (epd_tick_bound hb hu e.2 x.2) (epd_coef_le c _) (Nat.cast_nonneg _)
      (mul_nonneg (epd_rad_sum_pos _) (by positivity))
  · rw [Int.cast_zero,abs_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (epd_rad_sum_pos _) (by positivity)) (epd_coef_nn _)

end EPDShift

section EPDBins
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_reps {α β : Type} (P : α → Prop) (φ : α → β)
    (h : ∀ S : Finset α, (∀ x∈S,P x) → Set.InjOn φ ↑S → (S.card:ℝ) ≤ A) :
    ∃ S : Finset α,(S.card:ℝ) ≤ A ∧ (∀ x∈S,P x) ∧ ∀ x,P x → ∃ y∈S,φ x=φ y := by
  let Q : ℕ → Prop := fun n => ∃ S : Finset α, S.card=n ∧ (∀ x∈S,P x) ∧ Set.InjOn φ ↑S
  have h₀ : Q 0 := ⟨∅,rfl,by simp,by simp⟩
  obtain ⟨S,hs,hp,hi⟩ := Nat.findGreatest_spec (Nat.zero_le ⌊A⌋₊) h₀
  refine ⟨S,h S hp hi,hp,?_⟩
  intro x hx
  by_contra! hh
  have hx' : x∉S := fun ht => hh _ ht rfl
  have hp' : ∀ y∈insert x S,P y := by
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hx
    · exact hp _ hy
  have hi' : Set.InjOn φ ↑(insert x S) := by
    intro y hy z hz he
    rcases mem_insert.mp hy with rfl|hy₀ <;> rcases mem_insert.mp hz with rfl|hz₀
    · rfl
    · exact False.elim (hh _ hz₀ he)
    · exact False.elim (hh _ hy₀ he.symm)
    · exact hi hy₀ hz₀ he
  have hu := Nat.le_findGreatest (P:=Q) (Nat.le_floor (h _ hp' hi')) ⟨_,rfl,hp',hi'⟩
  rw [card_insert_of_notMem hx',hs] at hu
  exact Nat.not_succ_le_self _ hu

lemma epd_bins_of_cap {α : Type} (σ : (epfR → ℝ) → α)
    (h : ∀ z,∀ S : Finset (epfR → ℝ),(∀ x∈S,epfAll R x ∧ epfSTag c u x=z) →
      Set.InjOn (fun x => (σ x,epfSTag c v x)) ↑S → (S.card:ℝ) ≤ Real.exp D) :
    epdBins c R σ u v D := by
  intro z
  obtain ⟨S,hS,hp,hc⟩ := epd_reps _ _ (h z)
  refine ⟨S,hS,fun x hx => (hp x hx).1,?_⟩
  intro x hx ht
  obtain ⟨y,hy,he⟩ := hc x ⟨hx,ht⟩
  exact ⟨y,hy,(Prod.mk.inj he).2,(Prod.mk.inj he).1⟩

lemma epd_floor_span {x y : ℝ} (h : epfFloorTag u x = epfFloorTag u y) :
    |x-y| * 2^u ≤ 1 := by
  have hx := Int.floor_eq_iff.mp h
  have hy := Int.floor_eq_iff.mp (show ⌊(2:ℝ)^u*y⌋ = epfFloorTag u y from rfl)
  rw [← abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^u),← abs_mul,abs_le,sub_mul]
  constructor <;> linarith

lemma epd_floor_interval (hu : u ≤ v) (x : ℝ) :
    epfFloorTag v x ∈ Ico ((2:ℤ)^(v-u)*epfFloorTag u x)
      ((2:ℤ)^(v-u)*(epfFloorTag u x+1)) := by
  let z := epfFloorTag u x
  have hz := Int.floor_eq_iff.mp (show ⌊(2:ℝ)^u*x⌋=z from rfl)
  rw [epfFloorTag,epfFloorTag,mem_Ico,Int.le_floor,Int.floor_lt]
  push_cast
  rw [← epd_width_mul hu,mul_comm (2^u:ℝ) (2^(v-u):ℝ),mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hz.1 (by positivity : 0 ≤ (2:ℝ)^(v-u)),
    mul_lt_mul_of_pos_left hz.2 (by positivity : 0 < (2:ℝ)^(v-u))⟩

lemma epd_bins_plain (c : epfR → ℕ) (R : ℝ → Prop) (hu : u ≤ v) :
    epdBins c R (fun _ => ()) u v (epgWidth u v) := by
  apply epd_bins_of_cap
  intro z S hs hi
  let I := Ico ((2:ℤ)^(v-u)*z) ((2:ℤ)^(v-u)*(z+1))
  have he : S.image (epfSTag c v) ⊆ I := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    unfold I
    rw [← (hs x hx).2]
    exact epd_floor_interval hu _
  have hf : Set.InjOn (epfSTag c v) ↑S := fun x hx y hy h => hi hx hy (Prod.ext rfl h)
  have hc := card_le_card he
  rw [card_image_of_injOn hf] at hc
  refine (Nat.cast_le.mpr hc).trans_eq ?_
  rw [epd_width_exp]
  unfold I
  rw [Int.card_Ico,mul_add,mul_one,add_sub_cancel_left]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by positivity),Int.cast_pow,Int.cast_ofNat]

end EPDBins

section EPDHashFee
open Finset AddChar ZMod
open scoped Classical
variable {Ω : Type} [Fintype Ω] {B : Finset ℕ} {u v N m L d : ℕ} [NeZero L]
    {hm : 2^m ∣ L} {p : ℕ → ℕ → ℝ} {c : epfR → ℕ} {A C D E H J K ε η δ τ : ℝ}
    {f : epfSigned (epfDeck B L)} {g : epfSigned (epfTray B L)}
    {W : Finset ℕ} {X Y Z : ℕ → ℝ} {R : ℝ → Prop} {P : Ω → ℝ} {y : epfR → ℝ}

lemma epd_power_bounds (b : ℕ) : 0 ≤ epgPower b ∧ epgPower b ≤ 24 := by
  unfold epgPower epfOrder
  split_ifs <;> norm_num

lemma epd_template_cost (ht : epfTriple B p d τ) (he : 0 < η)
    (hf : ∀ i,epgFees B p τ η u v X Y Z (y i)) :
    ∑ i,∑ b∈B,epgPower b * epgCost p τ u v b (y i) ≤
      (epdInactive B X + 864*η)*epgWidth u v := by
  have hw := epf_width_nn u v
  have hb : (B.card:ℝ)=3 := by exact_mod_cast (Fintype.card_coe B).symm.trans (epd_base_card ht)
  calc
    _ ≤ ∑ _i : epfR,∑ b∈B,(epgPower b * X b * epgWidth u v + 24*(η*epgWidth u v)) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro b h
      rw [mul_assoc]
      have h' := (abs_le.mp (hf i b h).1).2
      have hh := mul_le_mul_of_nonneg_left h' (epd_power_bounds b).1
      have hh' := mul_le_mul_of_nonneg_right (epd_power_bounds b).2
        (mul_nonneg he.le hw)
      rw [mul_sub] at hh
      linarith only [hh,hh']
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul,
        hb,← sum_mul,epdInactive]
      norm_num [epfR]
      ring

lemma epd_bins_hash (ht : epfTriple B p d τ) (hh : epdHashAt B p τ c δ C)
    (hu : u ≤ v) (he : 0 < η)
    (hf : ∀ x,R x → epgFees B p τ η u v X Y Z x) :
    epdBins c R (epgTemplate B u v) u v
      (C + (epdInactive B X + 864*η+δ)*epgWidth u v) := by
  apply epd_bins_of_cap
  intro z S hs hi
  have hp : epfSpan u (S.image (epgScalar c)) := by
    intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact (epd_floor_span (x:=epgScalar c a) (y:=epgScalar c b)
      ((hs a ha).2.trans (hs b hb).2.symm)).trans one_le_two
  have hc := hh u v hu S hp hi
  let F := (epdInactive B X + 864*η)*epgWidth u v
  have h' : (S.card:ℝ)*Real.exp (-F) ≤ Real.exp (C+δ*epgWidth u v) := by
    apply le_trans _ hc
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    exact Real.exp_le_exp.mpr (neg_le_neg (epd_template_cost ht he
      (fun i => hf _ ((hs x hx).1 i))))
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-F))
  rw [← Real.exp_add,show C + (epdInactive B X + 864*η+δ)*epgWidth u v + -F =
    C+δ*epgWidth u v by unfold F;ring]
  exact h'

end EPDHashFee
