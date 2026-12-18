import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part028

section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {I K Γ Λ : Type} [Fintype K] [AddCommGroup Γ]
    {M R u r a₀ h₀ d₀ C₀ : ℕ} {s L F : ℝ} {v : J → Γ} {e g : Γ}
    {D : I → J → ℤ} {W : SqAnSpace D →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ}
    {κ : K → Γ} {y : Fin r → SqAnSpace D} {l₀ : Fin r → Λ → ℤ}
    {S U : Finset Λ} {X : Λ → T.Sample J d B j} {q : SqTrFamily Γ (SqAnKer D) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    {a : q.sample.law.ι → SqTwQuot A →+ UnitAddCircle} {n : q.sample.law.ι → ℤ}

lemma sqMCodeScale.raw_bound (c : sqMCodeScale T m P R j)
    (h : SqTwKills A m ρ) (hm : 0 < m)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (hd : d ≤ T.t) (hB : B ≤ T.t) (w : T.Sample J d B j) (hi : u ≤ T.index j w.2) :
    |(T.norm j u w:ℝ) + SqAnDot (SqAnWord w.1.1) ((T.ratio u T.V:ℝ) • T.phase m ρ)| ≤
      3*(T.R u:ℝ)/T.Q u := by
  rw [←SqTrScalarMap_form hl.model hl.scalarScale (k:=1)]
  exact sqMCode_abs_bound h hl hm _ _ _ (c.local_height hm hd hB w hi h)

theorem sqMCodeObserved {h : SqTwKills A m ρ} {Z : Finset Γ} {b : Λ → ℤ}
    {param : SqTgParams} {t₀ : ℕ}
    (c : sqMCodeScale T m P R j) (hm : 0 < m) (hs : sqMCodeSize J R d B)
    (hu : u < T.V) (hi : ∀ i ∈ S, u ≤ T.index j (X i).2)
    (hsize : SqCgSize R h₀ S.card F) (hr : SqTrSized R d₀ C₀ k)
    (hsc : SqTgScaleInput param (R^1000) t₀ d₀ C₀)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) t₀ d₀ C₀)
      W (SqAnRows v e g (fun i => SqAnWord (X i).1.1) (T.norm j u ∘ X)) U S l₀ y)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (hq : SqTrResult q W v e g y l₀ (fun i => SqAnWord (X i).1.1) (T.norm j u ∘ X)
      b π grade κ M R (T.grid P u) a₀ h₀ k d₀ C₀ s L Z)
    (hc : SqTrCorrected q f err κ e g W y π grade M R (R^998) (T.grid P u) s L)
    (hcode : sqMCodeRep T h P u v e g q.sample.law f a n) :
    ∀ t ∈ q.sample.law.good, sqMObservedPhase (sqMCodeData T j) X S ((R:ℝ)^6/2)
      (sqMCodeTest T h P j (a t) (n t) (q.gradePhase W y g t) (q.coeff t)) := by
  intro t ht
  have hh : r ≤ d₀ := htg.few.le
  have hv : 1/(2*(T.grid P u:ℝ))*(3*(T.R u:ℝ)/T.Q u) ≤ 1/(R:ℝ)^1100 := by
    rw [one_div,inv_mul_eq_div]
    exact T.grid_unit c.height c.time c.refineGrid hu
  obtain ⟨hd,hB⟩ := hs.bound c
  apply hcode.observed c.layer ht hi
  refine le_trans ?_ (sqMCode_tag_bill hsize hr hh hv)
  exact hq.valid.test_energy (w:=fun i => (X i).1.1) hc hl htg.residual
    (by positivity) (sqMCode_residual hsize hsc hh)
    (fun i hi' => c.raw_bound h hm hl hd hB (X i) (hi i hi')) ht

end




section
open Finset Filter Erdos789
open scoped Asymptotics



def sqMainTower (J D F t : ℕ) (U : Fin J → Finset ℤ) : Prop :=
  (∀ i, (U i).card = D * t ^ 2) ∧
  (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
  (∀ i, HasCapacityBound (U i) (F * t)) ∧
  ∀ i j, i < j → ∀ T ⊆ U i, T.card = t → SeparatesSizes T →
    ∀ z ∈ U j, ¬SeparatesSizes (insert z T)

lemma sqMainTower.card {J D F t : ℕ} {U : Fin J → Finset ℤ}
    (hu : sqMainTower J D F t U) :
    (univ.biUnion U).card = J * (D * t ^ 2) := by
  rw [card_biUnion (fun i _ j _ hne => hu.2.1 i j hne)]
  simp [hu.1]

lemma sqMainTower.bound {J D F t : ℕ} {U : Fin J → Finset ℤ}
    (hu : sqMainTower J D F t U) :
    HasCapacityBound (univ.biUnion U) (J * t + F * t) := by
  classical
  intro B hB hs
  have hc : B.card ≤ ∑ j : Fin J, (B ∩ U j).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := univ) (t := fun j => B ∩ U j))
    intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp (hB hz)
    exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨hz, hzj⟩⟩
  let L : Finset (Fin J) := univ.filter (fun i => t ≤ (B ∩ U i).card)
  by_cases hn : L.Nonempty
  · let i := L.min' hn
    have hi : t ≤ (B ∩ U i).card := (mem_filter.mp (L.min'_mem hn)).2
    obtain ⟨T, ht, hct⟩ := Finset.exists_subset_card_eq hi
    have htb : T ⊆ B := ht.trans inter_subset_left
    have huv : ∀ j, i < j → B ∩ U j = ∅ := by
      intro j hij
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have ⟨hzB, hzj⟩ := mem_inter.mp hz
      exact hu.2.2.2 i j hij T (ht.trans inter_subset_right) hct (hs.of_subset htb)
        z hzj (hs.of_subset (insert_subset hzB htb))
    have hj : ∀ j, (B ∩ U j).card ≤ t + if i = j then F * t else 0 := by
      intro j
      rcases lt_trichotomy j i with h | h | h
      · have : ¬t ≤ (B ∩ U j).card := by
          intro hlarge
          have hm : j ∈ L := mem_filter.mpr ⟨mem_univ _, hlarge⟩
          exact (not_le_of_gt h) (L.min'_le j hm)
        omega
      · subst j
        have hcap := hu.2.2.1 i (B ∩ U i) inter_subset_right
          (hs.of_subset inter_subset_left)
        simpa using hcap.trans (Nat.le_add_left (F * t) t)
      · rw [huv j h, card_empty]
        exact Nat.zero_le _
    refine hc.trans ((sum_le_sum (fun j _ => hj j)).trans ?_)
    simp [sum_add_distrib]
  · have hj : ∀ j, (B ∩ U j).card ≤ t := by
      intro j
      by_contra! h
      exact hn ⟨j, mem_filter.mpr ⟨mem_univ _, h.le⟩⟩
    refine hc.trans ((sum_le_sum (s := univ) (fun j _ => hj j)).trans ?_)
    simp

end




section
open Finset
open scoped BigOperators Classical

variable {A E : Type} {T : SqAnTower} {G j k q B i l : ℕ}

lemma sqMPhysical_room (ht : 2 ≤ T.t) (hF : 2 ≤ T.F) (hi : i < T.V)
    (hq : q ≤ T.t) (hB : B ≤ T.t) :
    2*(T.Q T.V*q*B) ≤ T.R i := by
  have he := SqAnTower.exponent_ge hi
  rw [T.R_eq,show 2*(T.Q T.V*q*B) = T.Q T.V*(2*q*B) by ring]
  refine Nat.mul_le_mul_left _ (le_trans (b := T.t^3) ?_ (Nat.pow_le_pow_right (by omega)
    (by omega)))
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul ht hq) hB

lemma sqMPhysical_error (hG : 0 < G) (hj : j < T.J) (ht : 2 ≤ T.t) (hF : 2 ≤ T.F)
    (hq : q ≤ T.t) (hB : B ≤ T.t) (ρ : A → ℤ) (w : T.Sample A q B j) :
    2*|((G^j:ℕ):ℤ)*T.Q T.V*SqMdEval (SqMdRep ρ (sqMLayerMod T G j)) w.1.1| ≤
      ((G^T.J:ℕ):ℤ)*T.R (T.index j w.2) := by
  let m := sqMLayerMod T G j
  have hb := SqMdEval_int_bound (SqMdRep_bound ρ (sqMLayerMod_pos hG T j)) w.1.1
  rw [Fintype.card_fin] at hb
  have hr : (2:ℤ)*(T.Q T.V*q*B) ≤ T.R (T.index j w.2) := by
    exact_mod_cast sqMPhysical_room ht hF (SqAnTower.index_valid hj w.2) hq hB
  rw [abs_mul,abs_of_nonneg (by positivity),←sqMLayerMod_mul G hj.le,Nat.cast_mul]
  have hs := mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ ((G^j:ℕ):ℤ)*T.Q T.V)
  have hc := mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ ((G^j:ℕ):ℤ)*(sqMLayerMod T G j:ℤ))
  linarith only [hs,hc]

lemma sqMPhysical_interval (hG : 0 < G) (hj : j < T.J) (ht : 2 ≤ T.t) (hF : 2 ≤ T.F)
    (hq : q ≤ T.t) (hB : B ≤ T.t) (ρ : A → ℤ) (w : T.Sample A q B j) :
    ((G^T.J:ℕ):ℤ)*T.R (T.index j w.2) ≤ 2*sqMPhysical T G j ρ w ∧
    sqMPhysical T G j ρ w ≤ 3*((G^T.J:ℕ):ℤ)*T.R (T.index j w.2) := by
  have he := sqMPhysical_error hG hj ht hF hq hB ρ w
  have hu : (w.1.2 w.2).val ≤ T.start (T.index j w.2) :=
    Nat.le_of_lt_succ (w.1.2 w.2).isLt
  have hh : (T.localStep j w.2:ℤ)*(w.1.2 w.2).val ≤ T.R (T.index j w.2) := by
    exact_mod_cast (Nat.mul_le_mul_left _ hu).trans_eq
      (SqAnTower.start_mul (SqAnTower.index_valid hj w.2).le)
  have hs := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ ((G^T.J:ℕ):ℤ))
  rw [sqMPhysical_eval hj]
  rw [←abs_of_nonneg (show (0:ℤ) ≤ 2 by norm_num),←abs_mul,abs_le] at he
  constructor
  · linarith only [he.1,show (0:ℤ) ≤ ((G^T.J:ℕ):ℤ)*(T.localStep j w.2*(w.1.2 w.2).val) by positivity]
  · linarith only [he.2,hs,show (0:ℤ) ≤ ((G^T.J:ℕ):ℤ)*T.R (T.index j w.2) by positivity]

lemma sqMPhysical_spacing (ht : 2 ≤ T.t) (hF : 3 ≤ T.F) (hi : i < l) (hl : l < T.V) :
    6*T.R l < T.R i := by
  have hr := T.Q_pos T.V
  have hv : T.exponent l + 3 ≤ T.exponent i := by
    unfold SqAnTower.exponent SqAnLevelPower
    rw [if_neg hl.ne,if_neg (hi.trans hl).ne]
    have hh := Nat.mul_le_mul_left T.F (show T.V-l+1+1 ≤ T.V-i+1 by omega)
    rw [mul_add,mul_one] at hh
    omega
  rw [T.R_eq,T.R_eq,mul_left_comm]
  apply Nat.mul_lt_mul_of_pos_left _ hr
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega : 0 < T.t) hv)
  rw [pow_add,mul_comm 6]
  exact Nat.mul_lt_mul_of_pos_left
    (lt_of_lt_of_le (by norm_num : 6 < (2:ℕ)^3) (Nat.pow_le_pow_left ht _)) (by positivity)

theorem sqMPhysical_lt (hG : 0 < G) (hj : j < k) (hk : k < T.J)
    (ht : 2 ≤ T.t) (hF : 3 ≤ T.F) (hq : q ≤ T.t) (hB : B ≤ T.t)
    (ρ : A → ℤ) (σ : E → ℤ) (w : T.Sample A q B j) (z : T.Sample E q B k) :
    sqMPhysical T G k σ z < sqMPhysical T G j ρ w := by
  have hi : T.index j w.2 < T.index k z.2 :=
    (T.index_lt j w.2).trans_le (T.before hj z.2.val)
  have hs : (6:ℤ)*T.R (T.index k z.2) < T.R (T.index j w.2) := by
    exact_mod_cast sqMPhysical_spacing ht hF hi (SqAnTower.index_valid hk z.2)
  linarith only [(sqMPhysical_interval hG (hj.trans hk) ht (by omega) hq hB ρ w).1,
    (sqMPhysical_interval hG hk ht (by omega) hq hB σ z).2,
    mul_lt_mul_of_pos_left hs (by positivity : (0:ℤ) < ((G^T.J:ℕ):ℤ))]

end




section
open Finset
open scoped BigOperators Classical

variable {W A E : Type} [Fintype W] {T : SqAnTower} {G D F j k q B : ℕ}


def sqMDeeper (T : SqAnTower) (G j q B : ℕ) (ρ : A → ℤ) (b : ℤ) : Prop :=
  ∃ (k : ℕ) (_ : j < k) (_ : k < T.J) (E : Type) (e : E ↪ A) (σ : E → ℤ)
    (w : T.Sample E q B k),
    (∀ a, ρ (e a) = ((G^(k-j):ℕ):ℤ)*σ a) ∧ b = sqMPhysical T G k σ w

structure sqMLayerValid (T : SqAnTower) (G F j q B : ℕ)
    (ρ : A → ℤ) (s : W → T.Sample A q B j) : Prop where
  inj : Function.Injective (sqMPhysical T G j ρ ∘ s)
  cap : ∀ I : Finset W, I.card = F*T.t →
    ¬SqAmAdmissible (I.image (sqMPhysical T G j ρ ∘ s))
  deeper : ∀ I : Finset W, I.card = T.t →
    SqAmAdmissible (I.image (sqMPhysical T G j ρ ∘ s)) →
    ∀ b, sqMDeeper T G j q B ρ b →
    ¬SqAmAdmissible (insert b (I.image (sqMPhysical T G j ρ ∘ s)))

lemma sqMIndexedSet {a : W → ℤ} (hi : Function.Injective a) {S : Finset ℤ}
    (hs : S ⊆ univ.image a) : ∃ I : Finset W, I.card = S.card ∧ I.image a = S := by
  let I := univ.filter fun i => a i ∈ S
  have he : I.image a = S := by
    ext z
    constructor
    · rintro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hz)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hz⟩,rfl⟩
  exact ⟨I,by rw [←he,card_image_of_injective I hi],he⟩

lemma sqMLayerValid.capacity {ρ : A → ℤ} {s : W → T.Sample A q B j}
    (h : sqMLayerValid T G F j q B ρ s) :
    HasCapacityBound (univ.image (sqMPhysical T G j ρ ∘ s)) (F*T.t) := by
  intro S hs hadm
  by_contra! hbig
  obtain ⟨V,hv,hcard⟩ := exists_subset_card_eq hbig.le
  obtain ⟨I,hI,he⟩ := sqMIndexedSet h.inj (hv.trans hs)
  apply h.cap I (hI.trans hcard)
  rw [he]
  exact hadm.of_subset hv

lemma sqMLayerValid.after {ρ : A → ℤ} {s : W → T.Sample A q B j}
    (h : sqMLayerValid T G F j q B ρ s)
    (S : Finset ℤ) (hs : S ⊆ univ.image (sqMPhysical T G j ρ ∘ s))
    (hcard : S.card = T.t) (hadm : SeparatesSizes S) (b : ℤ) (hb : sqMDeeper T G j q B ρ b) :
    ¬SeparatesSizes (insert b S) := by
  obtain ⟨I,hI,he⟩ := sqMIndexedSet h.inj hs
  have hh := h.deeper I (hI.trans hcard)
  rw [he] at hh
  exact hh hadm b hb

def sqMLinks (G : ℕ) {J : ℕ} {X : Fin J → Type} (ρ : ∀ j, X j → ℤ) :=
  ∀ j k : Fin J, j < k → ∃ e : X k ↪ X j, ∀ a, ρ j (e a) = ((G^(k.val-j.val):ℕ):ℤ)*ρ k a

theorem sqMLayers (hG : 0 < G) (ht : 2 ≤ T.t) (hF : 3 ≤ T.F)
    (hq : q ≤ T.t) (hB : B ≤ T.t) {X : Fin T.J → Type}
    {ρ : ∀ j, X j → ℤ} (hl : sqMLinks G ρ)
    (h : ∀ j : Fin T.J, ∃ s : Fin (D*T.t^2) → T.Sample (X j) q B j.val,
      sqMLayerValid T G F j.val q B (ρ j) s) :
    ∃ U : Fin T.J → Finset ℤ, sqMainTower T.J D F T.t U := by
  choose s hs using h
  let f (j : Fin T.J) := sqMPhysical T G j.val (ρ j) ∘ s j
  let U (j : Fin T.J) := univ.image (f j)
  have he (j k : Fin T.J) (hjk : j < k) : Disjoint (U j) (U k) := by
    apply disjoint_left.mpr
    intro b hb hbk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    obtain ⟨l,_,he⟩ := mem_image.mp hbk
    exact (sqMPhysical_lt hG hjk k.isLt ht hF hq hB (ρ j) (ρ k) (s j i) (s k l)).ne he
  refine ⟨U,fun j => ?_,fun j k hjk => ?_,fun j => (hs j).capacity,?_⟩
  · rw [show U j = _ from rfl,card_image_of_injective _ (hs j).inj,card_univ,Fintype.card_fin]
  · rcases lt_or_gt_of_ne hjk with h|h
    · exact he j k h
    · exact (he k j h).symm
  · intro j k hjk S hS hc ha b hb
    obtain ⟨e,he'⟩ := hl j k hjk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact (hs j).after S hS hc ha _ ⟨k.val,hjk,k.isLt,X k,e,ρ k,s k i,he',rfl⟩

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

noncomputable def sqMCodeDeep (T : SqAnTower) (k u : ℕ) (emb : E → J)
    (v : J → Γ) (e g : Γ) (w : T.Sample E d B k) :=
  SqAnForm v e g (SqAnWord (sqMLiftWord emb w.1.1)) (sqMLiftDigit T k u w) 0

variable {emb : E → J} {σ : E → ℤ}

lemma sqMCodeDeep.physical (hG : 0 < G)
    (h : SqTwKills A (sqMLayerMod T G j) ρ) (hj : j ≤ k) (hk : k < T.J)
    (he : ∀ a, ρ (emb a) = ((G^(k-j):ℕ):ℤ)*σ a)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G j) ρ)
      v e g W s L π grade (G^T.J*T.Q u))
    (w : T.Sample E d B k) (hu : u ≤ T.index k w.2) :
    π (sqMCodeDeep T k u emb v e g w) = sqMPhysical T G k σ w ∧
      grade (sqMCodeDeep T k u emb v e g w) = 0 := by
  refine ⟨?_,hl.grade_form _ _ _⟩
  have hh := sqMCode_scalar_map h hl (sqMLayerMod_pos hG T j)
    (SqAnWord (sqMLiftWord emb w.1.1)) (sqMLiftDigit T k u w) 0
  rw [sqMCodeRow_lift h hG hj hk he w hu] at hh
  apply Int.cast_injective (α:=ℝ)
  rw [hl.physical,←sqMPhysical_normalized G hj _ w hu,←sqMLayerMod_mul G (hj.trans hk.le)]
  push_cast
  unfold sqMCodeDeep
  rw [←hh]
  ring

lemma sqMCodeRep.deep {h : SqTwKills A (sqMLayerMod T G j) ρ}
    (hr : sqMCodeRep T h P u v e g q.sample.law f a n)
    (hG : 0 < G) (c : sqMCodeScale T (sqMLayerMod T G j) P R j)
    (hj : j ≤ k) (hk : k < T.J) (he : ∀ b, ρ (emb b) = ((G^(k-j):ℕ):ℤ)*σ b)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G j) ρ)
      v e g W s L π grade M)
    (hc : SqTrCorrected q f err κ e g W y π grade M R H (T.grid P u) s L)
    (hd : d ≤ T.t) (hB : B ≤ T.t) (w : T.Sample E d B k) (hi : u ≤ i)
    (hu : i < T.index k w.2) {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good) :
    ‖(q.part t).Y (sqMCodeDeep T k u emb v e g w) -
      sqMCodeAt T h P i (a t) (n t) (sqMCodeMap h (T.ratio i T.V)
        (SqAnWord (sqMLiftWord emb w.1.1),sqMLiftDigit T k i w))‖ ≤ 1/(R:ℝ)^1100 := by
  have hv := SqAnTower.index_valid hk w.2
  have hs := hi.trans hu.le
  have heq : (sqMLiftDigit T k u w:ℤ) = (T.ratio u i:ℤ)*sqMLiftDigit T k i w := by
    exact_mod_cast sqMLiftDigit_change w hi hu.le
  rw [sqMCodeDeep,heq]
  apply hr.readout c (sqMLayerMod_pos hG T j) hl hc hi (hu.trans hv).le (hs.trans_lt hv) ht
  rw [←heq,sqMCodeRow_lift h hG hj hk he w hs]
  exact (sqMNormalized_height hG c hj hk hd hB σ w hs).trans
    (mul_le_mul_of_nonneg_right (c.down hs hv) (Nat.cast_nonneg _))

lemma sqMCodeRep.retained {h : SqTwKills A m ρ}
    (hr : sqMCodeRep T h P u v e g q.sample.law f a n)
    (c : sqMCodeScale T m P R j) (hm : 0 < m)
    (hl : SqTrLattice D ((T.ratio u T.V:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (hc : SqTrCorrected q f err κ e g W y π grade M R H (T.grid P u) s L)
    (hd : d ≤ T.t) (hB : B ≤ T.t) (w : T.Sample J d B j) (hi : u ≤ i)
    (hu : i ≤ T.index j w.2) {t : q.sample.law.ι} (ht : t ∈ q.sample.law.good) (b : ℤ) :
    ‖(q.part t).Y (SqAnForm v e g (SqAnWord w.1.1) (T.norm j u w) b) -
      sqMCodeAt T h P i (a t) (n t) (sqMCodeRow T h j i w)‖ ≤ 1/(R:ℝ)^1100 := by
  have hv := hu.trans_lt (SqAnTower.index_valid c.layer w.2)
  rw [sqMCodeRow,T.norm_chain j w hi hu]
  apply hr.readout c hm hl hc hi hv.le (hi.trans_lt hv) ht
  rw [←T.norm_chain j w hi hu]
  exact c.local_height hm hd hB w (hi.trans hu) h

end




section
open Finset
open scoped Classical

section

variable {W A J K Γ : Type} [Fintype A] [DecidableEq A] [Fintype K] [AddCommGroup Γ]
    {T : SqAnTower} {G₀ R j i u P q₀ B r h a k d C : ℕ} {α Δ A₀ F s m : ℝ}
    {ρ : A → ℤ} {mat : Matrix A A ℤ} {hk : SqTwKills mat (sqMLayerMod T G₀ j) ρ}
    {rel : J → A → ℤ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {S U : Finset W} {v : Fin r → SqAnSpace rel} {n : Fin r → W → ℤ}
    {param : SqTgParams} {q : SqTrFamily Γ (SqAnKer rel) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    {χ : q.sample.law.ι → SqTwQuot mat →+ UnitAddCircle} {ν : q.sample.law.ι → ℤ}
    {p₀ y : ℕ} {ζ : q.sample.law.ι → UnitAddCircle} {η : q.sample.law.ι → ℝ}
    {G : Finset UnitAddCircle} {j₀ : Fin T.L} {Y : Fin T.L → W → ℕ}
    {X : W → T.Sample A q₀ B j} {Z : Finset Γ} {b : W → ℤ}
    {B' : Type} [AddCommGroup B'] [Module ℝ B'] {V : T.Sample A q₀ B j → B'}

theorem SqCgCodePost (ht : T.Root α R) (hG : 0 < G₀) (c : sqMCodeScale T (sqMLayerMod T G₀ j) P R j)
    (hi : u ≤ i)
    (hsize : SqCgSize R h S.card F) (hα : α ≤ 1) (hd : q₀ ≤ R) (hB : B ≤ q₀)
    (hh : h ≤ 2*a) (hs : SqTrSized R d C k)
    (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)) U S n v)
    (hl : SqTrLattice rel ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G₀ j) ρ)
      letter e g E s (SqAnScales T.Q T.R u 0) π grade (G₀^T.J*T.Q u))
    (hq : SqTrResult q E letter e g v n (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)
      b π grade κ (G₀^T.J*T.Q u) R (T.grid P u) a h k d C s (SqAnScales T.Q T.R u 0)
      (SqCgTargets g R Z))
    (hc : SqTrCorrected q f err κ e g E v π grade (G₀^T.J*T.Q u) R (R^998)
      (T.grid P u) s (SqAnScales T.Q T.R u 0))
    (hcode : sqMCodeRep T hk P u letter e g q.sample.law f χ ν)
    (hr : SqMdReadout q.sample.law (fun t => sqMCodeAt T hk P i (χ t) (ν t))
      (sqMCodeL hk (T.ratio i T.V)) R (T.window P i) (T.pitch (sqMLayerMod T G₀ j) P i)
      p₀ ζ η)
    (hx : SqMdChosen q.sample.law (q.gradePhase E v g)
      (fun t => SqMdInitial α (R^1000) i (T.index j) j₀ • ζ t) R i
      (fun w : T.Sample A q₀ B j => w.2) (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) Y j₀ G y)
    (halt : SqMdCases α Δ A₀ F R i (fun w : T.Sample A q₀ B j => w.2)
      (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) j₀ G y V m h (SqCgOrder G.card y))
    (hv : SqCgFactors rel V (fun w => w.1.1)) (hnc : SqTrNoCharge b S h) :
    sqMJumpTop α (R^1000) < SqCgOrder G.card y ∧ m < F*((R^1000:ℕ):ℝ) := by
  have hm := sqMLayerMod_pos hG T j
  have hu := (hi.trans_lt (SqMdLater_mem.mp hx.first).1).trans
    (SqAnTower.index_valid c.layer j₀)
  have hq₀ := hd.trans (SqCgTime ht.time)
  have hQ := SqCgScalarQ c.two c.relax hu hq₀
  rw [ht.time] at hQ
  refine SqCgPost (draw:=fun w : T.Sample A q₀ B j => w.1.1)
    (X:=X) (row:=sqMCodeRow T hk j i) hq.valid hl hsize hα hsc htg
    (by simpa only [Fintype.card_fin]) (by simpa only [Fintype.card_fin])
    (SqCgScales_pos c.two hu.le) (by simpa only [Fintype.card_fin] using hQ)
    (T.phase_bound hm ρ) (SqCgCost hs) (SqTr_error_le c.height) hh
    (SqCgRadius hsize.large (by decide)) (SqCgCoeff hc) ?_ hv hnc hr hx halt ?_ ?_ ?_
  · intro w _ hw
    have hh := SqCgNorm_late c.two ((by decide : 3 ≤ 1000).trans c.gap)
      c.layer (X w) (hi.trans_lt hw)
    rw [ht.time] at hh
    exact hh
  · intro w _ hw
    rw [← ht.initial j i]
    exact sqMCodeRow_label hk c.layer (X w) hw.le
  · intro w _ hw
    exact (T.grid_later c.height c.time c.gap c.fine c.layer hm hq₀ (hB.trans hq₀)
      ρ (X w) hw (sqMCodeRow_label hk c.layer (X w) hw.le)).2
  · intro t hgood w _ hw
    exact hcode.retained c hm hl hc hq₀ (hB.trans hq₀) (X w) hi hw.le hgood 1

end
end




section
open Finset
open scoped Classical

section

variable {W A J K Γ : Type} [Fintype A] [DecidableEq A] [Fintype K] [AddCommGroup Γ]
    {T : SqAnTower} {G₀ R j i u P q₀ B r h a k d C : ℕ} {α Δ A₀ F s m : ℝ}
    {ρ : A → ℤ} {mat : Matrix A A ℤ} {hk : SqTwKills mat (sqMLayerMod T G₀ j) ρ}
    {rel : J → A → ℤ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {S U : Finset W} {v : Fin r → SqAnSpace rel} {n : Fin r → W → ℤ}
    {param : SqTgParams} {q : SqTrFamily Γ (SqAnKer rel) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    {χ : q.sample.law.ι → SqTwQuot mat →+ UnitAddCircle} {ν : q.sample.law.ι → ℤ}
    {p₀ y : ℕ} {ζ : q.sample.law.ι → UnitAddCircle} {η : q.sample.law.ι → ℝ}
    {G : Finset UnitAddCircle} {j₀ : Fin T.L} {Y : Fin T.L → W → ℕ}
    {X : W → T.Sample A q₀ B j} {Z : Finset Γ} {b : W → ℤ}
    {B' : Type} [AddCommGroup B'] [Module ℝ B'] {V : T.Sample A q₀ B j → B'}
    {A' : Type} {ι : A' → A} {l : ℕ} {σ : A' → ℤ}

omit [Fintype K] in
theorem SqCgCodeZero (ht : T.Root α R) (hG : 0 < G₀) (c : sqMCodeScale T (sqMLayerMod T G₀ j) P R j)
    (hi : u ≤ i)
    (hd : q₀ ≤ R) (hB : B ≤ q₀)
    (hl : SqTrLattice rel ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G₀ j) ρ)
      letter e g E s (SqAnScales T.Q T.R u 0) π grade (G₀^T.J*T.Q u))
    (hc : SqTrCorrected q f err κ e g E v π grade (G₀^T.J*T.Q u) R (R^998)
      (T.grid P u) s (SqAnScales T.Q T.R u 0))
    (hcode : sqMCodeRep T hk P u letter e g q.sample.law f χ ν)
    (hr : SqMdReadout q.sample.law (fun t => sqMCodeAt T hk P i (χ t) (ν t))
      (sqMCodeL hk (T.ratio i T.V)) R (T.window P i) (T.pitch (sqMLayerMod T G₀ j) P i)
      p₀ ζ η)
    (hx : SqMdChosen q.sample.law (q.gradePhase E v g)
      (fun t => SqMdInitial α (R^1000) i (T.index j) j₀ • ζ t) R i
      (fun w : T.Sample A q₀ B j => w.2) (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) Y j₀ G y)
    (halt : SqMdCases α Δ A₀ F R i (fun w : T.Sample A q₀ B j => w.2)
      (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) j₀ G y V m h (SqCgOrder G.card y))
    (hcover : SqCgPrimeCover G₀ α Δ (R^1000))
    (htop : sqMJumpTop α (R^1000) < SqCgOrder G.card y)
    (hj : j < l) (hl' : l < T.J) (he : ∀ a, ρ (ι a) = ((G₀^(l-j):ℕ):ℤ)*σ a)
    (w : T.Sample A' q₀ B l) :
    ∀ t ∈ q.sample.law.good, ‖(q.part t).Y (sqMCodeDeep T l u ι letter e g w)‖ ≤
      SqCgError R + SqCgError R := by
  intro t ht'
  have hi₀ := (SqMdLater_mem.mp hx.first).1
  have hw : i < T.index l w.2 :=
    hi₀.trans ((T.index_lt j j₀).trans_le (T.before hj w.2.val))
  have hp := hcover _ halt.isolate.prime htop halt.upper
  have hiso : SqMdIsolated G.card y (SqCgOrder G.card y) T.base T.cut (T.index j j₀) := by
    rw [ht.base,ht.top]
    exact halt.isolate
  have hz : T.ratio i (T.index j j₀) • ζ t ∈ G := by
    rw [ht.initial]
    exact hx.actual.mem t ht'
  have heq := SqCgDeepKill hj j₀ hi₀.le σ w hiso hp hx.actual.group hz
  have hq₀ := hd.trans (SqCgTime ht.time)
  have he' := hcode.deep hG c hj.le hl' he hl hc hq₀ (hB.trans hq₀) w hi hw ht'
  have hsmall := sqMNormalized_later hG c hj.le hl' hq₀ (hB.trans hq₀) σ w hw
  have hclose := SqMdReadout_close hr ht' (sqMCodeMap hk (T.ratio i T.V)
    (SqAnWord (sqMLiftWord ι w.1.1),sqMLiftDigit T l i w))
  rw [sqMCodeRow_lift hk hG hj.le hl' he w hw.le,heq,sub_zero] at hclose
  exact (norm_le_norm_sub_add _ _).trans (add_le_add he' (hclose.trans hsmall))

theorem SqCgCodeDeepRep (ht : T.Root α R) (hG : 0 < G₀) (c : sqMCodeScale T (sqMLayerMod T G₀ j) P R j)
    (hi : u ≤ i)
    (hR : 1100 ≤ R) (hd : q₀ ≤ R) (hB : B ≤ q₀) (hs : |s| ≤ (R:ℝ)^501)
    (htagr : r ≤ R)
    (hl : SqTrLattice rel ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G₀ j) ρ)
      letter e g E s (SqAnScales T.Q T.R u 0) π grade (G₀^T.J*T.Q u))
    (hq : SqTrResult q E letter e g v n (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)
      b π grade κ (G₀^T.J*T.Q u) R (T.grid P u) a h k d C s (SqAnScales T.Q T.R u 0)
      (SqCgTargets g R Z))
    (hc : SqTrCorrected q f err κ e g E v π grade (G₀^T.J*T.Q u) R (R^998)
      (T.grid P u) s (SqAnScales T.Q T.R u 0))
    (hcode : sqMCodeRep T hk P u letter e g q.sample.law f χ ν)
    (hr : SqMdReadout q.sample.law (fun t => sqMCodeAt T hk P i (χ t) (ν t))
      (sqMCodeL hk (T.ratio i T.V)) R (T.window P i) (T.pitch (sqMLayerMod T G₀ j) P i)
      p₀ ζ η)
    (hx : SqMdChosen q.sample.law (q.gradePhase E v g)
      (fun t => SqMdInitial α (R^1000) i (T.index j) j₀ • ζ t) R i
      (fun w : T.Sample A q₀ B j => w.2) (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) Y j₀ G y)
    (halt : SqMdCases α Δ A₀ F R i (fun w : T.Sample A q₀ B j => w.2)
      (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) j₀ G y V m h (SqCgOrder G.card y))
    (hcover : SqCgPrimeCover G₀ α Δ (R^1000))
    (htop : sqMJumpTop α (R^1000) < SqCgOrder G.card y)
    (hj : j < l) (hl' : l < T.J) (he : ∀ a, ρ (ι a) = ((G₀^(l-j):ℕ):ℤ)*σ a)
    (w : T.Sample A' q₀ B l)
    (htarget : sqMCodeDeep T l u ι letter e g w ∈ Z) :
    SqAmRep (SqAmCharged b) S h (sqMPhysical T G₀ l σ w,0) := by
  have hi₀ := (SqMdLater_mem.mp hx.first).1
  have hw : u < T.index l w.2 :=
    hi.trans_lt (hi₀.trans ((T.index_lt j j₀).trans_le (T.before hj w.2.val)))
  have hu := hw.trans (SqAnTower.index_valid hl' w.2)
  have hz := SqCgLiftDigit_late c.two ((by decide : 3 ≤ 1000).trans c.gap) hl' w hw
  have hQ := SqCgScalarQ c.two c.relax hu (hd.trans (SqCgTime ht.time))
  rw [ht.time] at hz hQ
  have hraw := SqCgCodeZero ht hG c hi hd hB hl hc hcode hr hx halt hcover htop hj hl' he w
  have hp := (sqMCodeDeep.physical hG hk hj.le hl' he hl w hw.le).1
  rw [← hp]
  exact SqCgDeepRep (draw:=fun w : T.Sample A q₀ B j => w.1.1) (X:=X)
    (w:=sqMLiftWord ι w.1.1) (l:=(sqMLiftDigit T l u w:ℤ))
    hq.valid hl hR htagr (by simpa only [Fintype.card_fin])
    (by simpa only [Fintype.card_fin]) (SqCgScales_pos c.two hu.le)
    (by simpa only [Fintype.card_fin] using hQ) (T.phase_bound (sqMLayerMod_pos hG T j) ρ)
    hs (SqTr_error_le c.height) (SqCgRadius hR (by decide)) (SqCgCoeff hc) hz htarget hraw

end
end




section
open Finset
open scoped Classical

section

variable {W A J K Γ : Type} [Fintype A] [DecidableEq A] [Fintype K] [AddCommGroup Γ]
    {T : SqAnTower} {G₀ R j i u P q₀ B r h a k d C : ℕ} {α Δ A₀ F s m : ℝ}
    {ρ : A → ℤ} {mat : Matrix A A ℤ} {hk : SqTwKills mat (sqMLayerMod T G₀ j) ρ}
    {rel : J → A → ℤ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {S U : Finset W} {v : Fin r → SqAnSpace rel} {n : Fin r → W → ℤ}
    {param : SqTgParams} {q : SqTrFamily Γ (SqAnKer rel) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    {χ : q.sample.law.ι → SqTwQuot mat →+ UnitAddCircle} {ν : q.sample.law.ι → ℤ}
    {p₀ y : ℕ} {ζ : q.sample.law.ι → UnitAddCircle} {η : q.sample.law.ι → ℝ}
    {G : Finset UnitAddCircle} {j₀ : Fin T.L} {Y : Fin T.L → W → ℕ}
    {X : W → T.Sample A q₀ B j} {Z : Finset Γ} {b : W → ℤ}
    {B' : Type} [AddCommGroup B'] [Module ℝ B'] {V : T.Sample A q₀ B j → B'}
    {S₀ S₁ : Finset W}

theorem SqCgFinal (ht : T.Root α R) (hG : 0 < G₀) (c : sqMCodeScale T (sqMLayerMod T G₀ j) P R j)
    (hi : u ≤ i)
    (hsize : SqCgSize R h S.card F) (hα : α ≤ 1) (hd : q₀ ≤ R) (hB : B ≤ q₀)
    (hh : h ≤ 2*a) (hs : SqTrSized R d C k)
    (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)) U S n v)
    (hl : SqTrLattice rel ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G₀ j) ρ)
      letter e g E s (SqAnScales T.Q T.R u 0) π grade (G₀^T.J*T.Q u))
    (hq : SqTrResult q E letter e g v n (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)
      (sqMPhysical T G₀ j ρ ∘ X) π grade κ (G₀^T.J*T.Q u) R (T.grid P u) a h k d C s (SqAnScales T.Q T.R u 0)
      (SqCgTargets g R (SqCgLiftTargets T u q₀ B letter e g)))
    (hc : SqTrCorrected q f err κ e g E v π grade (G₀^T.J*T.Q u) R (R^998)
      (T.grid P u) s (SqAnScales T.Q T.R u 0))
    (hcode : sqMCodeRep T hk P u letter e g q.sample.law f χ ν)
    (hr : SqMdReadout q.sample.law (fun t => sqMCodeAt T hk P i (χ t) (ν t))
      (sqMCodeL hk (T.ratio i T.V)) R (T.window P i) (T.pitch (sqMLayerMod T G₀ j) P i)
      p₀ ζ η)
    (hx : SqMdChosen q.sample.law (q.gradePhase E v g)
      (fun t => SqMdInitial α (R^1000) i (T.index j) j₀ • ζ t) R i
      (fun w : T.Sample A q₀ B j => w.2) (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) Y j₀ G y)
    (halt : SqMdCases α Δ A₀ F R i (fun w : T.Sample A q₀ B j => w.2)
      (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) j₀ G y V (S₀.card:ℝ) h (SqCgOrder G.card y))
    (hv : SqCgFactors rel V (fun w => w.1.1))
    (hcover : SqCgPrimeCover G₀ α Δ (R^1000)) (hscale : |s| ≤ (R:ℝ)^501)
    (hamp : SqAmCovers (SqAmCharged (sqMPhysical T G₀ j ρ ∘ X)) S₀ S₁ h)
    (hsub : S ⊆ S₁) (hinj : Set.InjOn (sqMPhysical T G₀ j ρ ∘ X) ↑S₀)
    (hadm : SqAmAdmissible (S₀.image (sqMPhysical T G₀ j ρ ∘ X))) :
    (S₀.card:ℝ) < F*T.t ∧
    ∀ z, sqMDeeper T G₀ j q₀ B ρ z →
      ¬ SqAmAdmissible (insert z (S₀.image (sqMPhysical T G₀ j ρ ∘ X))) := by
  have hq₀ := hd.trans (SqCgTime ht.time)
  have hB' := hB.trans hq₀
  have hp (w : W) (_ : w ∈ S₀) : 0 < (sqMPhysical T G₀ j ρ ∘ X) w :=
    sqMPhysical_pos hG c.layer c.two c.relax hq₀ hB' ρ (X w)
  have hnc := SqTr_no_charge hamp hinj hp hadm hsub
  obtain ⟨htop,hlt⟩ := SqCgCodePost ht hG c hi hsize hα hd hB hh hs hsc htg hl hq hc
    hcode hr hx halt hv hnc
  refine ⟨by rw [ht.time];exact hlt,?_⟩
  rintro z ⟨l,hj,hl',A',ι,σ,w,he,rfl⟩
  have hgap := (by decide : 3 ≤ 1000).trans c.gap
  have hw : u < T.index l w.2 := hi.trans_lt (((SqMdLater_mem.mp hx.first).1).trans
    ((T.index_lt j j₀).trans_le (T.before hj w.2.val)))
  have hz := SqCgCodeDeepRep ht hG c hi hsize.large hd hB hscale
    (SqCgTagCount hα hsc htg) hl hq hc hcode hr hx halt hcover htop
    (ι:=ι) hj hl' he w (SqCgLift_mem c.two hgap hl' ι w hw)
  have hp' := sqMPhysical_pos hG hl' c.two c.relax hq₀ hB' σ w
  refine SqAm_deeper hamp hinj hp hp' ?_ hsub hz
  intro hz'
  obtain ⟨x,_,hx⟩ := mem_image.mp hz'
  exact (sqMPhysical_lt hG hj hl' c.two hgap hq₀ hB' ρ σ (X x) w).ne hx.symm

end
end




section
open Finset
open scoped Classical

section

variable {W A J K Γ : Type} [Fintype A] [DecidableEq A] [Fintype K] [AddCommGroup Γ]
    {T : SqAnTower} {G₀ R j i u P q₀ r h a k d C : ℕ} {α Δ A₀ F s : ℝ}
    {ρ : A → ℤ} {mat : Matrix A A ℤ} {hk : SqTwKills mat (sqMLayerMod T G₀ j) ρ}
    {rel : J → A → ℤ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {S U : Finset W} {v : Fin r → SqAnSpace rel} {n : Fin r → W → ℤ}
    {param : SqTgParams} {q : SqTrFamily Γ (SqAnKer rel) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    {χ : q.sample.law.ι → SqTwQuot mat →+ UnitAddCircle} {ν : q.sample.law.ι → ℤ}
    {p₀ y : ℕ} {ζ : q.sample.law.ι → UnitAddCircle} {η : q.sample.law.ι → ℝ}
    {G : Finset UnitAddCircle} {j₀ : Fin T.L} {Y : Fin T.L → W → ℕ}
    {X : W → T.Sample A q₀ (SqMdB α (R^1000)) j}
    [Fintype W] [DecidableEq W] {H : ℝ} {C₀ : ℕ}
    {S₀ S₁ : Finset W}

theorem SqCgTerminal (ht : T.Root α R) (hG : 0 < G₀) (c : sqMCodeScale T (sqMLayerMod T G₀ j) P R j)
    (hi : u ≤ i)
    (hlist : SqMdList α Δ A₀ H F R h C₀ (fun w : T.Sample A q₀ (SqMdB α (R^1000)) j => w.2)
      (T.index j) X S₀ S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (fun w => SqMdEval (SqCgBasis A) w.1.1) (fun w => w.1.1))
    (hconst : F*(h:ℝ)^2 ≤ R)
    (hh : h ≤ 2*a) (hs : SqTrSized R d C k)
    (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)) U S n v)
    (hl : SqTrLattice rel ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G₀ j) ρ)
      letter e g E s (SqAnScales T.Q T.R u 0) π grade (G₀^T.J*T.Q u))
    (hq : SqTrResult q E letter e g v n (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)
      (sqMPhysical T G₀ j ρ ∘ X) π grade κ (G₀^T.J*T.Q u) R (T.grid P u) a h k d C s (SqAnScales T.Q T.R u 0)
      (SqCgTargets g R (SqCgLiftTargets T u q₀ (SqMdB α (R^1000)) letter e g)))
    (hc : SqTrCorrected q f err κ e g E v π grade (G₀^T.J*T.Q u) R (R^998)
      (T.grid P u) s (SqAnScales T.Q T.R u 0))
    (hcode : sqMCodeRep T hk P u letter e g q.sample.law f χ ν)
    (hr : SqMdReadout q.sample.law (fun t => sqMCodeAt T hk P i (χ t) (ν t))
      (sqMCodeL hk (T.ratio i T.V)) R (T.window P i) (T.pitch (sqMLayerMod T G₀ j) P i)
      p₀ ζ η)
    (hx : SqMdChosen q.sample.law (q.gradePhase E v g)
      (fun t => SqMdInitial α (R^1000) i (T.index j) j₀ • ζ t) R i
      (fun w : T.Sample A q₀ (SqMdB α (R^1000)) j => w.2) (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) Y j₀ G y)
    (halt : SqMdCases α Δ A₀ F R i (fun w : T.Sample A q₀ (SqMdB α (R^1000)) j => w.2)
      (T.index j) X S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (SqMdRatio α (R^1000) (T.index j)) j₀ G y (fun w => SqMdEval (SqCgBasis A) w.1.1) (S₀.card:ℝ) h (SqCgOrder G.card y))
    (hcover : SqCgPrimeCover G₀ α Δ (R^1000)) (hscale : |s| ≤ (R:ℝ)^500)
    (hamp : SqAmCovers (SqAmCharged (sqMPhysical T G₀ j ρ ∘ X)) S₀ S₁ h)
    (hsub : S ⊆ S₁) (hinj : Set.InjOn (sqMPhysical T G₀ j ρ ∘ X) ↑S₀)
    (hadm : SqAmAdmissible (S₀.image (sqMPhysical T G₀ j ρ ∘ X))) :
    (S₀.card:ℝ) < F*T.t ∧
    ∀ z, sqMDeeper T G₀ j q₀ (SqMdB α (R^1000)) ρ z →
      ¬ SqAmAdmissible (insert z (S₀.image (sqMPhysical T G₀ j ρ ∘ X))) := by
  have hsize := SqCgSize_list hlist hconst
  have he : q₀ = SqMdQ α (R^1000) := by simpa only [Fintype.card_fin] using hlist.slots
  have hB := (SqCgMdB_le α (R^1000)).trans_eq he.symm
  have hd := he.le.trans hlist.scale.slots
  have hs' : |s| ≤ (R:ℝ)^501 :=
    hscale.trans (pow_le_pow_right₀ (by linarith only [hs.large_real]) (by decide))
  exact SqCgFinal ht hG c hi hsize hlist.exponent hd hB hh hs hsc htg hl hq hc
    hcode hr hx halt (SqCgFactors_basis _ _) hcover hs' hamp hsub hinj hadm

end
end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {I : Type} [Fintype I] [DecidableEq I] {α Δ A₀ F : ℝ} {R h₀ u : ℕ}
    {X : I → T.Sample J d (SqMdB α (R^1000)) j} {S₀ S : Finset I}
    {p : SqTrLaw} {a : p.ι → SqTwQuot A →+ UnitAddCircle} {n : p.ι → ℤ}
    {g : p.ι → UnitAddCircle} {x : p.ι → J → ℝ}

def sqMCodeOutcome (T : SqAnTower) (h : SqTwKills A m ρ)
    (j P R u : ℕ) (α Δ A₀ F : ℝ) (h₀ : ℕ)
    (X : I → T.Sample J d (SqMdB α (R^1000)) j) (S₀ S : Finset I)
    (p : SqTrLaw) (g : p.ι → UnitAddCircle)
    (a : p.ι → SqTwQuot A →+ UnitAddCircle) (n : p.ι → ℤ) : Prop :=
  ∃ (i : ℕ) (_ : u ≤ i), ∃ p₀ ζ η j₀ G y,
    SqMdReadout p (fun t => sqMCodeAt T h P i (a t) (n t))
      (sqMCodeL h (T.ratio i T.V)) R (T.window P i) (T.pitch m P i) p₀ ζ η ∧
    SqMdChosen p g (fun t => SqMdInitial α (R^1000) i (T.index j) j₀ • ζ t) R i
      (fun w : T.Sample J d (SqMdB α (R^1000)) j => w.2)
      (T.index j) X S (T.localLabel j m ρ) (SqMdRatio α (R^1000) (T.index j))
      (fun l z => (T.localLabel j m ρ l (X z)).toNat) j₀ G y ∧
    SqMdCases α Δ A₀ F R i (fun w : T.Sample J d (SqMdB α (R^1000)) j => w.2)
      (T.index j) X S (T.localLabel j m ρ) (SqMdRatio α (R^1000) (T.index j))
      j₀ G y (fun w => SqMdEval (SqCgBasis J) w.1.1) (S₀.card:ℝ) h₀ (SqCgOrder G.card y)

theorem sqMCodeLast {h : SqTwKills A m ρ} (ht : T.Root α R)
    (c : sqMCodeScale T m P R j) (hm : 0 < m)
    (hs : sqMCodeSize J R d (SqMdB α (R^1000)))
    (hl : SqMdList α Δ A₀ 2 F R h₀ k
      (fun w : T.Sample J d (SqMdB α (R^1000)) j => w.2) (T.index j) X S₀ S
      (T.localLabel j m ρ) (fun w => SqMdEval (SqCgBasis J) w.1.1) (fun w => w.1.1))
    (hf : F*(h₀:ℝ)^2 ≤ R)
    (hx : ∀ t ∈ p.good, (∑ b, (x t b)^2) ≤ 1/(R:ℝ)^960)
    (hg : 1/2 ≤ p.prob p.good) (hflat : sqMFlat p g (R^998))
    (he : ∀ t ∈ p.good, sqMObservedPhase (sqMCodeData T j) X S ((R:ℝ)^6/2)
      (sqMCodeTest T h P j (a t) (n t) (g t) (x t)))
    (hstart : u ≤ T.level j i)
    {r : ℕ} (hr : 0 < r) (htot : 1000*r ≤ S.card)
    (hcut : sqMCumul S (fun z => (X z).2.val) i ≤ 801*r)
    (hres : sqMResult p (fun t => sqMCodeAt T h P (T.level j i) (a t) (n t))
        (sqMCodeL h (T.ratio (T.level j i) T.V)) R
        (T.window P (T.level j i)) (T.pitch m P (T.level j i))) :
    sqMCodeOutcome T h j P R u α Δ A₀ F h₀ X S₀ S p g a n := by
  obtain ⟨hd,hB⟩ := hs.bound c
  have hh := (T.display_iff j i g _ _ _ _).mpr
    (sqMCodeTest_display (d:=d) (B:=SqMdB α (R^1000)) h P c.layer i p a n g x)
  rw [←T.cumul j i X S] at hcut
  refine ⟨T.level j i,hstart,?_⟩
  refine SqMdLast (Y:=fun l z => (T.localLabel j m ρ l (X z)).toNat)
    (δ:=1/(R:ℝ)^1100) (e:=(R:ℝ)^6/2) hl hflat hg hx hr htot hcut
    hres hh (fun z _ _ => T.localLabel_nat c.layer hm c.two c.relax hd hB ρ _ (X z))
    ?_ (fun _ _ _ _ _ => rfl) ?_ (fun t ht => (he t ht).2)
    (by positivity) (sqMCode_price (SqCgSize_list hl hf))
  · intro z _ hz
    rw [sqMCodeRow_label h c.layer (X z) hz.le,ht.initial]
  intro z _ hz
  exact (T.grid_later c.height c.time c.gap c.fine c.layer hm hd hB ρ (X z) hz
    (sqMCodeRow_label h c.layer (X z) hz.le)).2

end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J E : Type} [Fintype J] [DecidableEq J] {m P G j k i l d B : ℕ}
    {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}

variable {I : Type} [Fintype I] [DecidableEq I] {α Δ A₀ F : ℝ} {R h₀ u : ℕ}
    {X : I → T.Sample J d (SqMdB α (R^1000)) j} {S₀ S : Finset I}
    {p : SqTrLaw} {a : p.ι → SqTwQuot A →+ UnitAddCircle} {n : p.ι → ℤ}
    {g : p.ι → UnitAddCircle} {x : p.ι → J → ℝ}

theorem sqMCodeFind [Nonempty J] (h : SqTwLocal A m (T.t^k) ρ) (hk : 20000 ≤ k)
    (ht : T.Root α R) (c : sqMCodeScale T m P R j)
    (hs : sqMCodeSize J R d (SqMdB α (R^1000))) (hc : sqMCodeReady T h.kills j P R d)
    {C : ℝ} (hb : sqMSampleBudget T.J T.F R h₀ C Δ)
    (hreg : sqMRegularLayer T j R (sqMCount T.t h₀) X)
    (hl : SqMdList α Δ A₀ 2 F R h₀ k
      (fun w : T.Sample J d (SqMdB α (R^1000)) j => w.2) (T.index j) X S₀ S
      (T.localLabel j m ρ) (fun w => SqMdEval (SqCgBasis J) w.1.1) (fun w => w.1.1))
    (hf : F*(h₀:ℝ)^2 ≤ R)
    (hstart : ∀ i ∈ S, u ≤ T.index j (X i).2)
    (hx : ∀ t ∈ p.good, (∑ b, (x t b)^2) ≤ 1/(R:ℝ)^960)
    (hg : 1/2 ≤ p.prob p.good) (hflat : sqMFlat p g (R^998))
    (he : ∀ t ∈ p.good, sqMObservedPhase (sqMCodeData T j) X S ((R:ℝ)^6/2)
      (sqMCodeTest T h.kills P j (a t) (n t) (g t) (x t))) :
    sqMCodeOutcome T h.kills j P R u α Δ A₀ F h₀ X S₀ S p g a n := by
  let r := sqMCount T.t h₀
  have hn : R^982 ≤ r := by unfold r;rw [ht.time];exact hb.lower
  have hr : 0 < r+r := Nat.add_pos_left ((pow_pos ht.positive _).trans_le hn) _
  have htot := sqMCount_retained hl.amp (ht.time.le.trans (SqMdList_size hl)) hl.retained
  have ho := hreg.observed hb.height hn (le_refl (r+r)) S
  obtain ⟨i,_,hlo,hup,hres⟩ :=
    sqMCodeSelect h hk c ht.count hs hc hx hg hflat ho he hr htot
  have hi := sqMCode_start hstart ((Nat.mul_pos (by decide : 0 < 200) hr).trans_le hlo)
  exact sqMCodeLast ht c h.pos hs hl hf hx hg hflat he hi hr htot hup hres

end



section
open Finset
open scoped Classical

section

variable {W A J K Γ : Type} [Fintype A] [DecidableEq A] [Fintype K] [AddCommGroup Γ]
    {T : SqAnTower} {G₀ R j i u P q₀ r h a k d C : ℕ} {α Δ A₀ F s : ℝ}
    {ρ : A → ℤ} {mat : Matrix A A ℤ} {hk : SqTwKills mat (sqMLayerMod T G₀ j) ρ}
    {rel : J → A → ℤ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {S U : Finset W} {v : Fin r → SqAnSpace rel} {n : Fin r → W → ℤ}
    {param : SqTgParams} {q : SqTrFamily Γ (SqAnKer rel) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    {χ : q.sample.law.ι → SqTwQuot mat →+ UnitAddCircle} {ν : q.sample.law.ι → ℤ}
    {p₀ y : ℕ} {ζ : q.sample.law.ι → UnitAddCircle} {η : q.sample.law.ι → ℝ}
    {G : Finset UnitAddCircle} {j₀ : Fin T.L} {Y : Fin T.L → W → ℕ}
    {X : W → T.Sample A q₀ (SqMdB α (R^1000)) j}
    [Fintype W] [DecidableEq W] {H : ℝ} {C₀ : ℕ}
    {S₀ S₁ : Finset W}

theorem sqMCodeTerminal [Nonempty A] (ht : T.Root α R) (hG : 0 < G₀) (c : sqMCodeScale T (sqMLayerMod T G₀ j) P R j)
    (hmat : SqTwLocal mat (sqMLayerMod T G₀ j) (T.t^C₀) ρ) (hk' : 20000 ≤ C₀)
    (hsmall : sqMCodeSize A R q₀ (SqMdB α (R^1000)))
    (hready : sqMCodeReady T hmat.kills j P R q₀)
    {C' : ℝ} (hb : sqMSampleBudget T.J T.F R h C' Δ)
    (hreg : sqMRegularLayer T j R (sqMCount T.t h) X)
    (hu : u < T.V) (hstart : ∀ i ∈ S, u ≤ T.index j (X i).2)
    (hlist : SqMdList α Δ A₀ 2 F R h C₀ (fun w : T.Sample A q₀ (SqMdB α (R^1000)) j => w.2)
      (T.index j) X S₀ S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (fun w => SqMdEval (SqCgBasis A) w.1.1) (fun w => w.1.1))
    (hconst : F*(h:ℝ)^2 ≤ R)
    (hh : h ≤ 2*a) (hs : SqTrSized R d C k)
    (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)) U S n v)
    (hl : SqTrLattice rel ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G₀ j) ρ)
      letter e g E s (SqAnScales T.Q T.R u 0) π grade (G₀^T.J*T.Q u))
    (hq : SqTrResult q E letter e g v n (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)
      (sqMPhysical T G₀ j ρ ∘ X) π grade κ (G₀^T.J*T.Q u) R (T.grid P u) a h k d C s (SqAnScales T.Q T.R u 0)
      (SqCgTargets g R (SqCgLiftTargets T u q₀ (SqMdB α (R^1000)) letter e g)))
    (hc : SqTrCorrected q f err κ e g E v π grade (G₀^T.J*T.Q u) R (R^998)
      (T.grid P u) s (SqAnScales T.Q T.R u 0))
    (hcode : sqMCodeRep T hmat.kills P u letter e g q.sample.law f χ ν)
    (hcover : SqCgPrimeCover G₀ α Δ (R^1000)) (hscale : |s| ≤ (R:ℝ)^500)
    (hamp : SqAmCovers (SqAmCharged (sqMPhysical T G₀ j ρ ∘ X)) S₀ S₁ h)
    (hsub : S ⊆ S₁) (hinj : Set.InjOn (sqMPhysical T G₀ j ρ ∘ X) ↑S₀)
    (hadm : SqAmAdmissible (S₀.image (sqMPhysical T G₀ j ρ ∘ X))) :
    (S₀.card:ℝ) < F*T.t ∧
    ∀ z, sqMDeeper T G₀ j q₀ (SqMdB α (R^1000)) ρ z →
      ¬ SqAmAdmissible (insert z (S₀.image (sqMPhysical T G₀ j ρ ∘ X))) := by
  have he := sqMCodeObserved c hmat.pos hsmall hu hstart (SqCgSize_list hlist hconst)
    hs hsc htg hl hq hc hcode
  obtain ⟨i,hi,p₀,ζ,η,j₀,G,y,hr,hx,halt⟩ :=
    sqMCodeFind hmat hk' ht c hsmall hready hb hreg hlist hconst hstart
      (SqCgCoeff hc) ((by norm_num : (1:ℝ)/2 ≤ 3/4).trans hq.good) hq.flat he
  exact SqCgTerminal ht hG c hi hlist hconst hh hs hsc htg hl hq hc hcode
    hr hx halt hcover hscale hamp hsub hinj hadm

end
end




section
open Finset
variable {B I K : Type*} [Fintype B] [Fintype I] [Fintype K]
    {A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ}
    {U V : ℝ} {β : SqTwSlots B I K → ℝ} {δ : B ⊕ K → ℤ} {R : ℕ}

noncomputable def SqRdShortMap (A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ) :
    SqAnKer (SqTwR A) →ₗ[ℝ] (B ⊕ K → ℝ) where
  toFun x := SqTwAction (SqTwShort A) (fun j => x.val j)
  map_add' x y := by
    funext j
    exact SqAnDot_add _ (fun i => x.val i) (fun i => y.val i)
  map_smul' t x := by
    funext j
    exact SqAnDot_scale _ (fun i => x.val i) t

theorem SqRdShortMap.zero (x : SqAnKer (SqTwR A)) :
    SqTwAction (SqTwR A) (fun j => x.val j) = 0 :=
  funext (SqAnKer_zero x)

theorem SqRdShortMap.injective (h : SqTwBound A U V) :
    Function.Injective (SqRdShortMap A) := by
  intro x y he
  have hh : (fun i => x.val i) = (fun i => y.val i) := by
    apply SqTwLower_injective h.lower
    funext j
    exact SqTwSplit id (fun i => SqTwAction A (fun j => x.val j) i =
      SqTwAction A (fun j => y.val j) i)
      (fun i => (SqAnKer_zero x i).trans (SqAnKer_zero y i).symm)
      (fun i => congrFun he i) j
  exact Subtype.ext (congrArg (WithLp.toLp 2) hh)

variable [DecidableEq B] [DecidableEq I] [DecidableEq K]

theorem SqRdShortMap.surjective (h : SqTwBound A U V) (hd : A.det ≠ 0) :
    Function.Surjective (SqRdShortMap A) := by
  intro v
  obtain ⟨x,⟨he,hv,_⟩,_⟩ := SqTwShort_solve h hd v
  exact ⟨⟨WithLp.toLp 2 x,fun i => congrFun he i⟩,hv⟩

theorem SqRdShortMap.dimension (h : SqTwBound A U V) (hd : A.det ≠ 0) :
    Module.finrank ℝ (SqAnKer (SqTwR A)) = Fintype.card (B ⊕ K) := by
  let e := LinearEquiv.ofBijective (SqRdShortMap A)
    ⟨SqRdShortMap.injective h,SqRdShortMap.surjective h hd⟩
  rw [e.finrank_eq,Module.finrank_pi]

theorem SqRd_short_operator (h : SqTwBound A ((R:ℝ)^4) ((R:ℝ)^4)) (hd : A.det ≠ 0)
    (hn : Fintype.card (B ⊕ K) ≤ R^1000)
    (hδ : ∀ i, (δ i:ℝ)+SqAnDot (SqTwShort A i) β = 0) :
    SqTrOperator (SqTwR A) β (SqTwShort A) δ R := by
  have hu : (R:ℝ)^4 ≤ ((R:ℝ)^4)^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (by positivity) h.up_one
  have h' := SqTwBound_mono h hu hu
  refine ⟨hδ,fun x => ?_,fun x => ?_,SqRdShortMap.dimension h hd,hn⟩
  · exact (SqTwShort_upper h' (fun j => x.val j)).trans_eq
      (congrArg (((R:ℝ)^4)^2 * ·) (SqAnKer_norm x).symm)
  · exact (SqAnKer_norm x).trans_le (SqTwShort_lower h' _ (SqRdShortMap.zero x))

end




section
open Finset
variable {A π Ω Γ : Type*} [Fintype A] {r : A → ℝ} {M k Q : ℕ}

def SqRdIntegral (M : ℕ) (r : A → ℝ) : Prop :=
  ∀ i, ∃ n : ℤ, (M:ℝ)*r i = (n:ℝ)

noncomputable def SqRdLabel (M Q : ℕ) (r : A → ℝ) (w : A → ℤ) (z : ℤ) : ℤ :=
  ⌊(M:ℝ)*SqAnPhysical r Q w z⌋

omit [Fintype A] in
theorem SqRdIntegral.mul (h : SqRdIntegral M r) (k : ℕ) : SqRdIntegral (M*k) r := by
  intro i
  obtain ⟨n,hn⟩ := h i
  refine ⟨(k:ℤ)*n,?_⟩
  push_cast
  rw [← hn]
  ring

theorem SqRdIntegral.dot (h : SqRdIntegral M r) (w : A → ℤ) :
    ∃ n : ℤ, (M:ℝ)*SqAnDot w r = (n:ℝ) := by
  choose v hv using h
  refine ⟨∑ i, w i*v i,?_⟩
  rw [SqAnDot_apply,mul_sum,Int.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Int.cast_mul,← hv i]; ring

theorem SqRdIntegral.label (h : SqRdIntegral M r) (Q : ℕ) (w : A → ℤ) (z : ℤ) :
    (SqRdLabel M Q r w z:ℝ) = M*SqAnPhysical r Q w z := by
  obtain ⟨n,hn⟩ := h.dot w
  have he : (M:ℝ)*SqAnPhysical r Q w z = (((M:ℤ)*z + (Q:ℤ)*n:ℤ):ℝ) := by
    rw [SqAnPhysical,SqAnDot_scale]
    push_cast
    rw [← hn]
    ring
  rw [SqRdLabel,he,Int.floor_intCast]

theorem SqRdIntegral.exact (h : SqRdIntegral M r) (Q : ℕ)
    (w : A → ℤ) (z : ℤ) (n : ℤ) :
    SqRdLabel M Q r w z = n ↔ (M:ℝ)*SqAnPhysical r Q w z = (n:ℝ) := by
  rw [← h.label]
  exact (Int.cast_injective (α := ℝ)).eq_iff.symm

theorem SqRd_label_start {Q L : ℕ → ℕ} {w : Ω → ℕ} {s V : ℕ} {H : ℝ}
    (h : SqAnIntegerLevels Q L V H) (M : ℕ) (r : A → ℝ)
    (u : A → ℤ) (x : SqAnLevelDraw Q L w) (hs : s ≤ w x.1) (hv : w x.1 ≤ V) :
    SqRdLabel (M*Q s) (SqAnSteps Q s (V-s)) r u (SqAnNormScalar Q L w s x) =
      SqRdLabel M (Q V) r u (SqAnRawScalar Q L w x) := by
  rw [SqRdLabel,SqRdLabel,Nat.cast_mul,mul_assoc,SqAnPhysical_exact h u x hs hv]

variable [AddCommGroup Γ]

omit [Fintype A] in
theorem SqRd_integer_map (f : Γ →+ ℝ) (h : ∀ x, ∃ k : ℤ, f x = (k:ℝ)) :
    ∃ g : Γ →+ ℤ, ∀ x, (g x:ℝ) = f x := by
  choose g hg using h
  have h₀ : g 0 = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [← hg,map_zero,Int.cast_zero]
  have hadd (x y : Γ) : g (x+y) = g x + g y := by
    apply Int.cast_injective (α := ℝ)
    rw [← hg,map_add,Int.cast_add,← hg,← hg]
  exact ⟨⟨⟨g,h₀⟩,hadd⟩,fun x => (hg x).symm⟩

end




section
variable {A π Γ : Type*} [Fintype A] [AddCommGroup Γ]
    {R : π → A → ℤ} {r : A → ℝ} {M Q N : ℕ} {σ Y : ℝ}
    {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {φ ψ : Γ →+ ℤ}

structure SqRdCoordinates (v : A → Γ) (e g : Γ) (M Q : ℕ) (r : A → ℝ)
    (φ ψ : Γ →+ ℤ) : Prop where
  label : ∀ w z k, φ (SqAnForm v e g w z k) = SqRdLabel M Q r w z
  grade : ∀ w z k, ψ (SqAnForm v e g w z k) = k

theorem SqRd_read_integer (hgen : SqAnGenerate v e g) (f : Γ →+ ℝ)
    (n : (A → ℤ) → ℤ → ℤ → ℤ)
    (h : ∀ w z k, f (SqAnForm v e g w z k) = (n w z k:ℝ)) :
    ∃ φ : Γ →+ ℤ, ∀ w z k, φ (SqAnForm v e g w z k) = n w z k := by
  have hh (x : Γ) : ∃ k : ℤ, f x = (k:ℝ) := by
    obtain ⟨w,z,k,he⟩ := hgen x
    exact ⟨n w z k,by rw [← he,h]⟩
  obtain ⟨φ,hφ⟩ := SqRd_integer_map f hh
  exact ⟨φ,fun w z k => Int.cast_injective (α := ℝ) ((hφ _).trans (h w z k))⟩

theorem SqRd_coordinates (hw : SqAnModel R ((Q:ℝ) • r) v e g W σ Y)
    (hg : SqAnGenerate v e g) (hy : Y ≠ 0) (hm : SqRdIntegral M r) :
    ∃ φ ψ : Γ →+ ℤ, SqRdCoordinates v e g M Q r φ ψ := by
  let a := SqTgPair (0 : SqAnKer R) ![(M:ℝ)*Y,0]
  let b := SqTgPair (0 : SqAnKer R) ![0,1]
  have h₀ (w : A → ℤ) : SqAnDot w (fun _ => (0:ℝ)) = 0 := by simp [SqAnDot]
  have hl (w : A → ℤ) (z k : ℤ) :
      W a (SqAnForm v e g w z k) = (SqRdLabel M Q r w z:ℝ) := by
    rw [hw,SqAnBaseMap_eval,hm.label,SqAnPhysical]
    change σ*SqAnDot w (fun _ => (0:ℝ)) +
      ((z:ℝ)+SqAnDot w ((Q:ℝ) • r))/Y * (M*Y) + k*0 = _
    rw [h₀]
    field_simp
    ring
  have hgrade (w : A → ℤ) (z k : ℤ) :
      W b (SqAnForm v e g w z k) = (k:ℝ) := by
    rw [hw,SqAnBaseMap_eval]
    change σ*SqAnDot w (fun _ => (0:ℝ)) +
      ((z:ℝ)+SqAnDot w ((Q:ℝ) • r))/Y * 0 + (k:ℝ)*1 = _
    rw [h₀]
    ring
  obtain ⟨φ,hφ⟩ := SqRd_read_integer hg (W a) (fun w z _ => SqRdLabel M Q r w z) hl
  obtain ⟨ψ,hψ⟩ := SqRd_read_integer hg (W b) (fun _ _ k => k) hgrade
  exact ⟨φ,ψ,hφ,hψ⟩

omit [Fintype A] in
def SqRdUntag (φ : Γ →+ ℤ) (N : ℕ) : SqTgGroup Γ N →+ ℤ :=
  φ.comp (AddMonoidHom.fst Γ (Fin N → ℤ))

theorem SqRdCoordinates.tagged (h : SqRdCoordinates v e g M Q r φ ψ)
    (w : A → ℤ) (z k : ℤ) (t : Fin N → ℤ) :
    SqRdUntag φ N (SqAnForm v e g w z k,t) = SqRdLabel M Q r w z ∧
      SqRdUntag ψ N (SqAnForm v e g w z k,t) = k :=
  ⟨h.label w z k,h.grade w z k⟩

end




section
open Finset
variable {ι Γ T A π : Type*} [Fintype T] [Fintype A] [AddCommGroup Γ]
    [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
    {t Q B N h M : ℕ} {S U I J : Finset ι}
    {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ} {z labels : ι → ℤ}
    {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {x : ι → T → SqMdDraw A B} {φ ψ : Γ →+ ℤ}

noncomputable def SqRdZone (u : ι → Γ) (tags : Fin N → ι → ℤ) (S : Finset ι)
    (W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) (y : Fin N → SqAnSpace R) (a : ℕ) :=
  (SqTgSpan (SqTgRows u tags) S : Set (SqTgGroup Γ N)) ∩
    SqCvZone (SqTgRows u tags) S (SqTgAdj W y) a

variable {tags : Fin N → ι → ℤ} {y : Fin N → SqAnSpace R}

omit [DecidableEq ι] in
theorem SqRdWitness.inclusion (hr : SqRdWitness p c t x z U S v e g W tags y)
    (hh : 2*p.a ≤ h) :
    SqRdZone (SqRdBaseRows v e g x z) tags S W y p.a ⊆
      {d | SqAmRep (SqTgRows (SqRdBaseRows v e g x z) tags) S h d} :=
  fun d hd => hr.rounding.rep (w := SqTgRows (SqRdBaseRows v e g x z) tags) hr.full hh d hd

structure SqRdCharged (D : Set (SqTgGroup Γ N)) (φ ψ : Γ →+ ℤ)
    (J : Finset ι) (labels : ι → ℤ) : Prop where
  zero : ∀ d ∈ D, φ d.1 = 0 → ψ d.1 = 0
  insert : ∀ d ∈ D, 0 < φ d.1 → φ d.1 ∉ J.image labels → ψ d.1 = 0 →
    ¬ SqAmAdmissible (insert (φ d.1) (J.image labels))

omit [DecidableEq ι] in
theorem SqRdWitness.charged (hr : SqRdWitness p c t x z U S v e g W tags y)
    (hh : 2*p.a ≤ h) (hm : SqRdCoordinates v e g M Q r φ ψ)
    (hc : SqAmCovers (SqAmCharged labels) J I h)
    (hi : Set.InjOn labels (↑J)) (hb : ∀ i ∈ J, 0 < labels i)
    (ha : SqAmAdmissible (J.image labels)) (hs : S ⊆ I)
    (hl : ∀ i ∈ S, SqRdLabel M Q r (SqAnWord (x i)) (z i) = labels i) :
    SqRdCharged (SqRdZone (SqRdBaseRows v e g x z) tags S W y p.a) φ ψ J labels := by
  let w := SqTgRows (SqRdBaseRows v e g x z) tags
  have hp (i : ι) (h : i ∈ S) : SqRdUntag φ N (w i) = labels i :=
    (hm.label _ _ 1).trans (hl i h)
  have hg (i : ι) (_ : i ∈ S) : SqRdUntag ψ N (w i) = 1 :=
    hm.grade _ _ 1
  obtain ⟨h₁,h₂⟩ := hr.rounding.charged (w := w) hr.full hh hc hi hb ha hs _ _ hp hg
  exact ⟨h₁,h₂⟩

end




section
open Finset
universe uι uΓ uA
variable {ι : Type uι} {Γ : Type uΓ} {A : Type uA} {T π Ω : Type*}
  [Fintype T] [Fintype A] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
  {t B n h J V M s : ℕ} {S U I : Finset ι} {Q L : ℕ → ℕ} {w : Ω → ℕ}
  {H loss Z : ℝ} {X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ}
    {J₀ : Finset ι} {labels : ι → ℤ}

noncomputable def SqRdPopLabels (m V : ℕ) (r : A → ℝ)
    (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) : ι → ℤ :=
  fun i => SqRdLabel m (Q V) r (SqAnWord (X i).1) (SqRdPopRaw X i)

def SqRdConsequence (p : SqRdSetup) (c : SqPrSizes) (t V s m : ℕ)
    (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) (U S J₀ : Finset ι)
    (R : π → A → ℤ) (r : A → ℝ) (labels : ι → ℤ) : Prop :=
  let q := SqAnSteps Q s (V-s)
  let a := (q:ℝ) • r
  let σ := c.s/B
  let Y := SqAnScales Q L s 0
  let v := SqAnLetter R a σ Y
  let e := SqAnUnit R a σ Y
  let g := SqAnGrade R a σ Y
  let W := SqAnAction R a σ Y
  ∃ (N : ℕ) (tags : Fin N → ι → ℤ) (y : Fin N → SqAnSpace R) (φ ψ : SqAnImage R a σ Y →+ ℤ),
    SqRdWitness p c t (SqRdPopMain X) (SqRdPopNorm X s) U S v e g W tags y ∧
    SqRdCoordinates v e g (m*Q s) q r φ ψ ∧
    SqRdCharged (SqRdZone (SqRdBaseRows v e g (SqRdPopMain X) (SqRdPopNorm X s))
      tags S W y p.a) φ ψ J₀ labels

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem SqRdCanonical.charge (hc : SqRdCanonical p c t V s X U S R r)
    (ht : SqRdTrim p c t (SqRdPopMain X) (SqRdPopRaw X) (SqRdPopLevel X) J V s loss I U)
    (hj : J ≤ V) (hQ : SqAnIntegerLevels Q L V H) (hw : ∀ i, w i ≤ V)
    (hm : SqRdIntegral M r) (hh : 2*p.a ≤ h)
    (hcover : SqAmCovers (SqAmCharged labels) J₀ I h)
    (hinj : Set.InjOn labels (↑J₀)) (hpos : ∀ i ∈ J₀, 0 < labels i)
    (hadm : SqAmAdmissible (J₀.image labels))
    (hl : ∀ i ∈ I, SqRdPopLabels M V r X i = labels i) :
    SqRdConsequence p c t V s M X U S J₀ R r labels := by
  let q := SqAnSteps Q s (V-s)
  let a := (q:ℝ) • r
  let σ := c.s/B
  let Y := SqAnScales Q L s 0
  let v := SqAnLetter R a σ Y
  let e := SqAnUnit R a σ Y
  let g := SqAnGrade R a σ Y
  let W := SqAnAction R a σ Y
  change SqRdApplied p c t (SqRdPopMain X) (SqRdPopNorm X s) U S v e g W at hc
  obtain ⟨N,tags,y,hc'⟩ := hc.witness
  have hs := ht.start.trans_le hj
  have hy : 0 < Y := SqAnStagger_pos (SqAnNormalize_stagger hQ hs.le) (Nat.zero_le _)
  have he := SqAnImage_model R a σ Y
  have hr := SqAnImage_generate R a σ Y
  obtain ⟨φ,ψ,hcoord⟩ := SqRd_coordinates (Q := q) he hr hy.ne' (hm.mul (Q s))
  have hsub := hc.sub.trans ht.sub
  refine ⟨N,tags,y,φ,ψ,hc',hcoord,hc'.charged hh hcoord hcover hinj hpos hadm hsub ?_⟩
  intro i hi
  exact (SqRd_label_start hQ M r (SqAnWord (X i).1) (X i).2
    (ht.start_le i (hc.sub hi)) (hw _)).trans (hl i (hsub hi))

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem SqRdList.charge (hc : SqRdList p c t J V loss X R r I)
    (hj : J ≤ V) (hQ : SqAnIntegerLevels Q L V H) (hw : ∀ i, w i ≤ V)
    (hm : SqRdIntegral M r) (hh : 2*p.a ≤ h)
    (hcover : SqAmCovers (SqAmCharged labels) J₀ I h)
    (hinj : Set.InjOn labels (↑J₀)) (hpos : ∀ i ∈ J₀, 0 < labels i)
    (hadm : SqAmAdmissible (J₀.image labels))
    (hl : ∀ i ∈ I, SqRdPopLabels M V r X i = labels i) :
    ∃ (s : ℕ) (U S : Finset ι),
      SqRdTrim p c t (SqRdPopMain X) (SqRdPopRaw X) (SqRdPopLevel X) J V s loss I U ∧
      SqRdCanonical p c t V s X U S R r ∧
      SqRdSurvives p c t (SqRdPopMain X) (SqRdPopLevel X) J V s loss I S ∧
      SqAnPrefix S (SqRdPopScalarPrefix X s) (V-s) (SqPrRate t p.α) ∧
      SqRdConsequence p c t V s M X U S J₀ R r labels := by
  obtain ⟨s,U,S,ht,hc,hs,hp⟩ := hc
  exact ⟨s,U,S,ht,hc,hs,hp,hc.charge ht hj hQ hw hm hh hcover hinj hpos hadm hl⟩

end




section
variable {ι π A : Type} [Fintype A] {T : SqAnTower} {G j q B m s M N h : ℕ}
    {ρ : A → ℤ} {x : ι → T.Sample A q B j}
    {R : π → A → ℤ} {p : SqRdSetup} {c : SqPrSizes} {loss H : ℝ}

omit [Fintype A] in
theorem SqRd_phase_integral (T : SqAnTower) (hm : 0 < m) (ρ : A → ℤ) :
    SqRdIntegral m (T.phase m ρ) :=
  fun i => ⟨SqMdRep ρ m i,congrFun (T.phase_mul hm ρ) i⟩

omit [Fintype A] in
theorem SqRd_tower_integral (hG : 0 < G) (hj : j < T.J) (ρ : A → ℤ) :
    SqRdIntegral (G^T.J) (T.phase (sqMLayerMod T G j) ρ) := by
  have hh := (SqRd_phase_integral T (sqMLayerMod_pos hG T j) ρ).mul (G^j)
  rwa [mul_comm _ (G^j),sqMLayerMod_mul G hj.le] at hh

theorem SqRd_tower_label (hG : 0 < G) (hj : j < T.J) (ρ : A → ℤ)
    (w : T.Sample A q B j) :
    SqRdLabel (G^T.J) (T.Q T.V) (T.phase (sqMLayerMod T G j) ρ)
      (SqAnWord w.1.1) (T.raw j w) = sqMPhysical T G j ρ w := by
  rw [(SqRd_tower_integral hG hj ρ).exact]
  rw [← sqMLayerMod_mul G hj.le,Nat.cast_mul,mul_assoc,SqAnPhysical,SqAnDot_scale,
    mul_add,mul_left_comm (sqMLayerMod T G j:ℝ),T.phase_dot (sqMLayerMod_pos hG T j),
    SqAnWord_eval,sqMPhysical,mul_assoc,T.localLabel_raw hj]
  push_cast
  rfl

theorem SqRd_tower_labels (hG : 0 < G) (hj : j < T.J) (ρ : A → ℤ)
    (x : ι → T.Sample A q B j) :
    SqRdPopLabels (G^T.J) T.V (T.phase (sqMLayerMod T G j) ρ)
      (fun i => T.shuffle hj A q B (x i)) = sqMPhysical T G j ρ ∘ x := by
  ext i
  rw [SqRdPopLabels,SqRdPopRaw,T.shuffle_raw hj]
  exact SqRd_tower_label hG hj ρ (x i)

theorem SqRd_tower_label_start (hG : 0 < G) (hj : j < T.J) (ρ : A → ℤ)
    (w : T.Sample A q B j) (hs : s ≤ T.index j w.2) :
    SqRdLabel (G^T.J*T.Q s) (SqAnSteps T.Q s (T.V-s)) (T.phase (sqMLayerMod T G j) ρ)
      (SqAnWord w.1.1) (T.norm j s w) = sqMPhysical T G j ρ w := by
  have hh := (SqRd_tower_integral hG hj ρ).mul (T.Q s)
  rw [hh.exact,T.ratio_end (hs.trans (SqAnTower.index_valid hj w.2).le),
    ← sqMLayerMod_mul G hj.le,Nat.cast_mul,Nat.cast_mul,mul_right_comm _ _ (T.Q s:ℝ),
    mul_assoc,T.localLabel_real hj (sqMLayerMod_pos hG T j) ρ w hs,sqMPhysical,
    ← mul_assoc, mul_assoc (G^j:ℕ).cast (T.Q s:ℝ),← Nat.cast_mul,T.ratio_mul hs]
  push_cast
  rfl

end





section
variable {A J : Type} [Fintype A] {ρ : A → ℤ} {rel : J → A → ℤ} {m R : ℕ}

noncomputable def SqRdSyndrome (rel : J → A → ℤ) (m : ℕ) (ρ : A → ℤ) (i : J) : ℤ :=
  SqAnDot (rel i) (SqMdRep ρ m) / (m:ℤ)

noncomputable def SqRdOffset (rel : J → A → ℤ) (m Q : ℕ) (ρ : A → ℤ) (i : J) : ℤ :=
  -((Q:ℤ)*SqRdSyndrome rel m ρ i)

theorem SqRd_syndrome (T : SqAnTower) (hm : 0 < m)
    (h : SqTwKills (Matrix.of rel) m ρ) (i : J) :
    SqAnDot (rel i) (T.phase m ρ) = (SqRdSyndrome rel m ρ i:ℝ) := by
  obtain ⟨b,hb⟩ := T.phase_relations hm ρ rel h
  have he : SqAnDot (rel i) (SqMdRep ρ m) = (m:ℤ)*b i := by
    have hh := T.phase_dot hm ρ (rel i)
    rw [hb i] at hh
    exact_mod_cast hh.symm
  rw [SqRdSyndrome,he,Int.mul_ediv_cancel_left _ (by positivity)]
  exact hb i

theorem SqRd_relations (T : SqAnTower) (hm : 0 < m)
    (h : SqTwKills (Matrix.of rel) m ρ) (Q : ℕ) (s L : ℝ) :
    SqAnRelations rel (SqRdSyndrome rel m ρ) Q (SqAnLetter rel ((Q:ℝ) • T.phase m ρ) s L)
      (SqAnUnit rel ((Q:ℝ) • T.phase m ρ) s L) :=
  SqAnImage_relations Q s L (SqRd_syndrome T hm h)

theorem SqRd_offset (T : SqAnTower) (hm : 0 < m)
    (h : SqTwKills (Matrix.of rel) m ρ) (Q : ℕ) (i : J) :
    (SqRdOffset rel m Q ρ i:ℝ)+SqAnDot (rel i) ((Q:ℝ) • T.phase m ρ) = 0 := by
  rw [SqRdOffset,SqAnDot_scale,SqRd_syndrome T hm h,Int.cast_neg,Int.cast_mul,
    Int.cast_natCast,neg_add_cancel]

variable {B I K : Type} [Fintype B] [Fintype I] [Fintype K]
    [DecidableEq B] [DecidableEq I] [DecidableEq K]
    {M : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ} {v : SqTwSlots B I K → ℤ}
    {L : ℕ}

theorem SqRd_operator (T : SqAnTower) (h : SqTwLocal M m L v)
    (hc : SqTwBound M ((R:ℝ)^4) ((R:ℝ)^4)) (hd : Fintype.card (B ⊕ K) ≤ R^1000) (Q : ℕ) :
    SqTrOperator (SqTwR M) ((Q:ℝ) • T.phase m v)
      (SqTwShort M) (SqRdOffset (SqTwShort M) m Q v) R :=
  SqRd_short_operator hc h.det_ne hd
    (SqRd_offset T h.pos (rel := SqTwShort M) (SqTwKills_split h.kills).2 Q)

end



section
open Finset
open scoped Classical

section

variable {W A J K Γ : Type} [Fintype A] [DecidableEq A] [Fintype K] [AddCommGroup Γ]
    {T : SqAnTower} {G₀ R j i u P q₀ r h a k d C : ℕ} {α Δ A₀ F s : ℝ}
    {ρ : A → ℤ} {mat : Matrix A A ℤ} {hk : SqTwKills mat (sqMLayerMod T G₀ j) ρ}
    {rel : J → A → ℤ} {letter : A → Γ} {e g : Γ}
    {E : SqAnSpace rel →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ} {κ : K → Γ}
    {S U : Finset W} {v : Fin r → SqAnSpace rel} {n : Fin r → W → ℤ}
    {param : SqTgParams} {q : SqTrFamily Γ (SqAnKer rel) S r}
    {f : q.sample.law.ι → Γ →+ UnitAddCircle} {err : q.sample.law.ι → ℝ}
    {χ : q.sample.law.ι → SqTwQuot mat →+ UnitAddCircle} {ν : q.sample.law.ι → ℤ}
    {p₀ y : ℕ} {ζ : q.sample.law.ι → UnitAddCircle} {η : q.sample.law.ι → ℝ}
    {G : Finset UnitAddCircle} {j₀ : Fin T.L} {Y : Fin T.L → W → ℕ}
    {X : W → T.Sample A q₀ (SqMdB α (R^1000)) j}
    [Fintype W] [DecidableEq W] {H : ℝ} {C₀ : ℕ}
    {S₀ S₁ : Finset W}

theorem sqMCodeClosed [Nonempty A] (ht : T.Root α R) (hG : 0 < G₀) (c : sqMCodeScale T (sqMLayerMod T G₀ j) P R j)
    (hmat : SqTwLocal mat (sqMLayerMod T G₀ j) (T.t^C₀) ρ) (hk' : 20000 ≤ C₀)
    (hsmall : sqMCodeSize A R q₀ (SqMdB α (R^1000)))
    (hready : sqMCodeReady T hmat.kills j P R q₀)
    {C' : ℝ} (hb : sqMSampleBudget T.J T.F R h C' Δ)
    (hreg : sqMRegularLayer T j R (sqMCount T.t h) X)
    (hu : u < T.V) (hstart : ∀ i ∈ S, u ≤ T.index j (X i).2)
    (hlist : SqMdList α Δ A₀ 2 F R h C₀ (fun w : T.Sample A q₀ (SqMdB α (R^1000)) j => w.2)
      (T.index j) X S₀ S (T.localLabel j (sqMLayerMod T G₀ j) ρ)
      (fun w => SqMdEval (SqCgBasis A) w.1.1) (fun w => w.1.1))
    (hconst : F*(h:ℝ)^2 ≤ R)
    (hh : h ≤ 2*a) (hs : SqTrSized R d C k)
    (hsc : SqTgScaleInput param (R^1000) (SqTgScale α d (R^1000)) d C)
    (htg : SqTgChosen param (SqTgSchedule param (R^1000) (SqTgScale α d (R^1000)) d C)
      E (SqAnRows letter e g (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)) U S n v)
    (hl : SqTrLattice rel ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G₀ j) ρ)
      letter e g E s (SqAnScales T.Q T.R u 0) π grade (G₀^T.J*T.Q u))
    {Z : K → A → ℤ} {z : K → ℤ}
    (hrows : ∀ i, (∃ j, mat i = rel j) ∨ ∃ j, mat i = Z j)
    {b : J → ℤ} (hrel : SqAnRelations rel b (T.ratio u T.V) letter e)
    (hz : ∀ i, (z i:ℝ) + SqAnDot (Z i)
      ((T.ratio u T.V:ℝ) • T.phase (sqMLayerMod T G₀ j) ρ) = 0)
    (hq : SqTrResult q E letter e g v n (fun w => SqAnWord (X w).1.1) (T.norm j u ∘ X)
      (sqMPhysical T G₀ j ρ ∘ X) π grade (SqTrKernelRows letter e g Z z) (G₀^T.J*T.Q u) R (T.grid P u) a h k d C s (SqAnScales T.Q T.R u 0)
      (SqCgTargets g R (SqCgLiftTargets T u q₀ (SqMdB α (R^1000)) letter e g)))
    (hcover : SqCgPrimeCover G₀ α Δ (R^1000)) (hscale : |s| ≤ (R:ℝ)^500)
    (hamp : SqAmCovers (SqAmCharged (sqMPhysical T G₀ j ρ ∘ X)) S₀ S₁ h)
    (hsub : S ⊆ S₁) (hinj : Set.InjOn (sqMPhysical T G₀ j ρ ∘ X) ↑S₀)
    (hadm : SqAmAdmissible (S₀.image (sqMPhysical T G₀ j ρ ∘ X))) :
    (S₀.card:ℝ) < F*T.t ∧
    ∀ z, sqMDeeper T G₀ j q₀ (SqMdB α (R^1000)) ρ z →
      ¬ SqAmAdmissible (insert z (S₀.image (sqMPhysical T G₀ j ρ ∘ X))) := by
  have hm : 0 < G₀^T.J*T.Q u := Nat.mul_pos (pow_pos hG _) (T.Q_pos _)
  have he (i : K) : π (SqTrKernelRows letter e g Z z i) = 0 := by
    apply Int.cast_injective (α:=ℝ)
    rw [hl.physical,SqTrKernelRows,SqTrScalarMap_form hl.model hl.scalarScale,hz,
      mul_zero,Int.cast_zero]
  obtain ⟨f,err,hc⟩ := hq.corrected
  obtain ⟨χ,ν,hcode⟩ := sqMCodeBridge c hmat.kills hmat.pos hm hu.le hl hrows hrel he hc
  exact sqMCodeTerminal ht hG c hmat hk' hsmall hready hb hreg hu hstart hlist
    hconst hh hs hsc htg hl hq hc hcode hcover hscale hamp hsub hinj hadm

end
end




section
variable {A π Γ : Type*} [Fintype A] [AddCommGroup Γ]
    {R : π → A → ℤ} {r : A → ℝ} {M Q : ℕ} {σ Y : ℝ}
    {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {φ ψ φ' ψ' : Γ →+ ℤ}

theorem SqRdCoordinates.lattice (h : SqRdCoordinates v e g M Q r φ ψ)
    (hw : SqAnModel R ((Q:ℝ) • r) v e g W σ Y)
    (hg : SqAnGenerate v e g) (hs : σ ≠ 0) (hy : Y ≠ 0) (hm : SqRdIntegral M r) :
    SqTrLattice R ((Q:ℝ) • r) v e g W σ Y φ ψ M := by
  refine ⟨hw,hg,hs,hy,?_,?_⟩
  · intro x
    obtain ⟨u,z,k,rfl⟩ := hg x
    rw [h.label,hm.label,SqTrScalarMap_form hw hy]
    rfl
  · intro x
    obtain ⟨u,z,k,rfl⟩ := hg x
    rw [h.grade,SqTrGradeReal_form hw]

theorem SqRdCoordinates.of_lattice (h : SqTrLattice R ((Q:ℝ) • r) v e g W σ Y φ ψ M)
    (hm : SqRdIntegral M r) :
    SqRdCoordinates v e g M Q r φ ψ := by
  refine ⟨?_,h.grade_form⟩
  intro u z k
  apply Int.cast_injective (α := ℝ)
  rw [h.phys_form,hm.label]
  rfl

theorem SqRdCoordinates.unique (h : SqRdCoordinates v e g M Q r φ ψ)
    (h' : SqRdCoordinates v e g M Q r φ' ψ') (hg : SqAnGenerate v e g) :
    φ = φ' ∧ ψ = ψ' := by
  constructor
  · ext x
    obtain ⟨u,z,k,rfl⟩ := hg x
    rw [h.label,h'.label]
  · ext x
    obtain ⟨u,z,k,rfl⟩ := hg x
    rw [h.grade,h'.grade]

theorem SqRdCoordinates.eval (h : SqRdCoordinates v e g M Q r φ ψ)
    (hm : SqRdIntegral M r) (u : A → ℤ) (z k : ℤ) :
    (φ (SqAnForm v e g u z k):ℝ) = M*SqAnPhysical r Q u z ∧
      ψ (SqAnForm v e g u z k) = k := by
  rw [h.label,hm.label,h.grade]
  exact ⟨rfl,rfl⟩

end




section
open Finset
variable {ι Γ T A π : Type*} [Fintype T] [Fintype A] [AddCommGroup Γ]
    [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
    {t Q B N h M n : ℕ} {S U I J : Finset ι}
    {R : π → A → ℤ} {r : A → ℝ} {z labels : ι → ℤ}
    {v : A → Γ} {e g : Γ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {x : ι → T → SqMdDraw A B} {φ ψ : Γ →+ ℤ} {Y H : ℝ}
    {tags : Fin N → ι → ℤ} {y : Fin N → SqAnSpace R}

omit [Fintype T] [Fintype A] [AddCommGroup Γ] [DecidableEq ι] in
theorem SqRdStage.tag_input (hs : SqRdStage p c t B n h H) :
    SqTgScaleInput (SqTgList c t p.colors p.κ) t (SqTgScale p.α p.K t) p.K p.colors :=
  (hs.tags 0 1 (by simp) zero_lt_one).scale

omit [Fintype T] [Fintype A] [AddCommGroup Γ] [DecidableEq ι] in
theorem SqRdStage.scale_pos (hs : SqRdStage p c t B n h H) : 0 < c.s/B :=
  div_pos hs.calibration.sized.norm (Nat.cast_pos.mpr (by have := hs.calibration.range; omega))

structure SqRdRealization (p : SqRdSetup) (c : SqPrSizes) (t M Q : ℕ) (Y : ℝ) (r : A → ℝ)
    (x : ι → T → SqMdDraw A B) (z : ι → ℤ) (U S : Finset ι) (v : A → Γ) (e g : Γ)
    (W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)) (tags : Fin N → ι → ℤ) (y : Fin N → SqAnSpace R)
    (φ ψ : Γ →+ ℤ) (labels : ι → ℤ) : Prop where
  scale : SqTgScaleInput (SqTgList c t p.colors p.κ) t (SqTgScale p.α p.K t) p.K p.colors
  inputs : SqTgInputs (SqTgList c t p.colors p.κ) W (SqRdBaseRows v e g x z) U
  sub : S ⊆ U
  thin : (U \ S).card ≤ c.sample.r
  witness : SqRdWitness p c t x z U S v e g W tags y
  lattice : SqTrLattice R ((Q:ℝ) • r) v e g W (c.s/B) Y φ ψ M
  integral : SqRdIntegral M r
  labels : ∀ i ∈ S, φ (SqRdBaseRows v e g x z i) = labels i
  grade : ∀ i ∈ S, ψ (SqRdBaseRows v e g x z i) = 1

theorem SqRdApplied.realize (hc : SqRdApplied p c t x z U S v e g W)
    (hs : SqRdStage p c t B n h H)
    (hw : SqAnModel R ((Q:ℝ) • r) v e g W (c.s/B) Y) (hg : SqAnGenerate v e g)
    (hy : Y ≠ 0) (hm : SqRdIntegral M r)
    (hl : ∀ i ∈ S, SqRdLabel M Q r (SqAnWord (x i)) (z i) = labels i) :
    ∃ (N : ℕ) (tags : Fin N → ι → ℤ) (y : Fin N → SqAnSpace R) (φ ψ : Γ →+ ℤ),
      SqRdRealization p c t M Q Y r x z U S v e g W tags y φ ψ labels := by
  obtain ⟨N,tags,y,hc'⟩ := hc.witness
  obtain ⟨φ,ψ,hco⟩ := SqRd_coordinates hw hg hy hm
  exact ⟨N,tags,y,φ,ψ,hs.tag_input,hc.inputs,hc.sub,hc.thin,hc',
    hco.lattice hw hg hs.scale_pos.ne' hy hm,hm,
    fun i hi => (hco.label _ _ 1).trans (hl i hi),fun _ _ => hco.grade _ _ 1⟩

theorem SqRdRealization.charged
    (hr : SqRdRealization p c t M Q Y r x z U S v e g W tags y φ ψ labels)
    (hh : 2*p.a ≤ h) (hc : SqAmCovers (SqAmCharged labels) J I h)
    (hi : Set.InjOn labels (↑J)) (hb : ∀ i ∈ J, 0 < labels i)
    (ha : SqAmAdmissible (J.image labels)) (hs : S ⊆ I) :
    SqRdCharged (SqRdZone (SqRdBaseRows v e g x z) tags S W y p.a) φ ψ J labels := by
  have he := SqRdCoordinates.of_lattice hr.lattice hr.integral
  exact hr.witness.charged hh he hc hi hb ha hs fun i h₀ =>
    (he.label _ _ 1).symm.trans (hr.labels i h₀)

end




section
open Finset
variable {ι π A : Type} [Fintype A] {T : SqAnTower} {G j q B m s M N h : ℕ}
    {ρ : A → ℤ} {x : ι → T.Sample A q B j}
    {R : π → A → ℤ} {p : SqRdSetup} {c : SqPrSizes} {loss H : ℝ}
    [DecidableEq ι] {S U I : Finset ι} {n d : ℕ} {cap : ℝ}

def SqRdTowerWitness (p : SqRdSetup) (c : SqPrSizes) (T : SqAnTower) (G j s : ℕ)
    (ρ : A → ℤ) (x : ι → T.Sample A q B j) (U S : Finset ι)
    (R : π → A → ℤ) : Prop :=
  let r := T.phase (sqMLayerMod T G j) ρ
  let a := (T.ratio s T.V:ℝ) • r
  let σ := c.s/B
  let Y := SqAnScales T.Q T.R s 0
  let v := SqAnLetter R a σ Y
  let e := SqAnUnit R a σ Y
  let g := SqAnGrade R a σ Y
  let W := SqAnAction R a σ Y
  ∃ (l : ℕ) (tags : Fin l → ι → ℤ) (y : Fin l → SqAnSpace R) (φ ψ : SqAnImage R a σ Y →+ ℤ),
    SqRdRealization p c T.t (G^T.J*T.Q s) (T.ratio s T.V) Y r
      (fun i => (x i).1.1) (T.norm j s ∘ x) U S v e g W tags y φ ψ (sqMPhysical T G j ρ ∘ x)

omit [Fintype A] [DecidableEq ι] in
theorem SqRd_tower_positive (ht : 0 < T.t) (s : ℕ) : 0 < SqAnScales T.Q T.R s 0 := by
  rw [SqAnScales,add_zero,T.R_eq]
  have hq := T.Q_pos s
  have hv := T.Q_pos T.V
  positivity

theorem SqRdCanonical.tower (hG : 0 < G) (hj : j < T.J)
    (hs : SqRdStage p c T.t B n h H)
    (hc : SqRdCanonical p c T.t T.V s (fun k => T.shuffle hj A q B (x k)) U S R
      (T.phase (sqMLayerMod T G j) ρ))
    (hv : s ≤ T.V) (hl : ∀ i ∈ S, s ≤ T.index j (x i).2) :
    SqRdTowerWitness p c T G j s ρ x U S R := by
  have he : SqRdPopNorm (fun k => T.shuffle hj A q B (x k)) s = T.norm j s ∘ x :=
    funext (fun i => T.shuffle_norm hj s (x i))
  have hm := (SqRd_tower_integral hG hj ρ).mul (T.Q s)
  have hy := SqRd_tower_positive hs.time s
  unfold SqRdCanonical at hc
  dsimp only at hc
  rw [he,T.ratio_end hv] at hc
  refine hc.realize hs (SqAnImage_model _ _ _ _) (SqAnImage_generate _ _ _ _) hy.ne' hm ?_
  intro i hi
  rw [← T.ratio_end hv]
  exact SqRd_tower_label_start hG hj ρ (x i) (hl i hi)

end




section
open Finset
variable {ι π A : Type} [Fintype A] {T : SqAnTower} {G j q B m s M N h : ℕ}
    {ρ : A → ℤ} {x : ι → T.Sample A q B j}
    {R : π → A → ℤ} {p : SqRdSetup} {c : SqPrSizes} {loss H : ℝ}
    [DecidableEq ι] {S U I : Finset ι} {n d : ℕ} {cap : ℝ}

structure SqRdTowerList (p : SqRdSetup) (c : SqPrSizes) (T : SqAnTower) (G j s : ℕ)
    (loss : ℝ) (ρ : A → ℤ) (x : ι → T.Sample A q B j) (I U S : Finset ι)
    (R : π → A → ℤ) : Prop where
  start : s < T.endLevel j
  sub : S ⊆ I
  first : ∃ i ∈ S, T.index j (x i).2 = s
  lower : ∀ i ∈ S, s ≤ T.index j (x i).2
  mass : (1-loss)*I.card ≤ (S.card:ℝ)
  total : (I.card:ℝ) ≤ S.card + 2*(T.endLevel j*SqPrRate T.t p.α) + 2*c.d
  trim : SqRdTrim p c T.t (fun i => (x i).1.1) (T.raw j ∘ x) (fun i => T.index j (x i).2)
    (T.endLevel j) T.V s loss I U
  survives : SqRdSurvives p c T.t (fun i => (x i).1.1) (fun i => T.index j (x i).2)
    (T.endLevel j) T.V s loss I S
  prefixes : SqAnPrefix S (fun k i => SqAnBand (T.index j) s k (x i).2) (T.V-s) (SqPrRate T.t p.α)
  witness : SqRdTowerWitness p c T G j s ρ x U S R

theorem SqRdList.tower (hG : 0 < G) (hj : j < T.J) (hs : SqRdStage p c T.t B n h H)
    (hc : SqRdList p c T.t (T.endLevel j) T.V loss
      (fun i => T.shuffle hj A q B (x i)) R (T.phase (sqMLayerMod T G j) ρ) I) :
    ∃ (s : ℕ) (U S : Finset ι), SqRdTowerList p c T G j s loss ρ x I U S R := by
  obtain ⟨s,U,S,ht,hc,hv,hp⟩ := hc
  have hw := SqRdCanonical.tower hG hj hs hc
    (ht.start.le.trans (SqAnTower.end_le hj)) hv.prefixes.2.1
  unfold SqRdCanonical at hc
  dsimp only at hc
  refine ⟨s,U,S,ht.start,hv.sub,hv.first,hv.prefixes.2.1,by linarith only [hv.mass],
    ht.total hc.sub hc.thin hs.calibration.sized,?_,hv,hp,hw⟩
  have he : SqRdPopRaw (fun k => T.shuffle hj A q B (x k)) = T.raw j ∘ x :=
    funext (fun i => T.shuffle_raw hj (x i))
  rw [← he]
  exact ht

theorem SqRd_round_tower (hG : 0 < G) (hj : j < T.J)
    (hs : SqRdStage p (SqRdAt p cap T.t d N) T.t B n h H)
    (hd : T.Round p cap loss d N hj x) (R : π → A → ℤ) (ρ : A → ℤ)
    (hr : SqTwKills (Matrix.of R) (sqMLayerMod T G j) ρ)
    (hrob : SqAnRobust R (SqTgErase (SqTgQ p.α T.t) d) p.D)
    (hlen : ∀ i, SqAnLength (R i) ≤ (SqTgQ p.α T.t:ℝ)^(1/12:ℝ))
    (I : Finset ι) (hI : p.β*T.t ≤ I.card) (hI' : (I.card:ℝ) ≤ p.f*T.t) :
    ∃ (s : ℕ) (U S : Finset ι),
      SqRdTowerList p (SqRdAt p cap T.t d N) T G j s loss ρ x I U S R :=
  SqRdList.tower hG hj hs (T.round_list hj hd R (sqMLayerMod_pos hG T j)
    ρ hr hrob hlen I hI hI')

end




section
open Finset
universe uι uΓ uA
variable {ι : Type uι} {Γ : Type uΓ} {A : Type uA} {T π Ω : Type*}
  [Fintype T] [Fintype A] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
  [DecidableEq ι] {p : SqRdSetup} {c : SqPrSizes}
  {t B n h J V M s : ℕ} {S U I : Finset ι} {Q L : ℕ → ℕ} {w : Ω → ℕ}
  {H loss Z : ℝ} {X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B}
  {R : π → A → ℤ} {b : π → ℤ} {r : A → ℝ}

def SqRdInclusion (p : SqRdSetup) (c : SqPrSizes) (t V s : ℕ)
    (X : ι → SqAnPop A T (SqAnLevelDraw Q L w) B) (U S : Finset ι)
    (R : π → A → ℤ) (r : A → ℝ) : Prop :=
  let b := (SqAnSteps Q s (V-s):ℝ) • r
  let σ := c.s/B
  let Y := SqAnScales Q L s 0
  let v := SqAnLetter R b σ Y
  let e := SqAnUnit R b σ Y
  let g := SqAnGrade R b σ Y
  let W := SqAnAction R b σ Y
  let u := SqRdBaseRows v e g (SqRdPopMain X) (SqRdPopNorm X s)
  ∃ (N : ℕ) (tags : Fin N → ι → ℤ) (y : Fin N → SqAnSpace R),
    SqRdWitness p c t (SqRdPopMain X) (SqRdPopNorm X s) U S v e g W tags y ∧
    SqRdZone u tags S W y p.a ⊆ {d | SqAmRep (SqTgRows u tags) S (2*p.a) d}

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem SqRdCanonical.inclusion (hc : SqRdCanonical p c t V s X U S R r) :
    SqRdInclusion p c t V s X U S R r := by
  unfold SqRdCanonical at hc
  dsimp only at hc
  obtain ⟨N,tags,y,h⟩ := hc.witness
  exact ⟨N,tags,y,h,h.inclusion le_rfl⟩

omit [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] in
theorem SqRdList.inclusion (hc : SqRdList p c t J V loss X R r I) :
    ∃ (s : ℕ) (U S : Finset ι), S ⊆ I ∧ (1-loss)*I.card ≤ (S.card:ℝ) ∧ s < J ∧
      (∃ i ∈ S, SqRdPopLevel X i = s) ∧ (∀ i ∈ S, s ≤ SqRdPopLevel X i) ∧
      SqRdTrim p c t (SqRdPopMain X) (SqRdPopRaw X) (SqRdPopLevel X) J V s loss I U ∧
      SqRdCanonical p c t V s X U S R r ∧
      SqRdSurvives p c t (SqRdPopMain X) (SqRdPopLevel X) J V s loss I S ∧
      SqAnPrefix S (SqRdPopScalarPrefix X s) (V-s) (SqPrRate t p.α) ∧
      SqRdInclusion p c t V s X U S R r := by
  obtain ⟨s,U,S,ht,hc,hs,hp⟩ := hc
  exact ⟨s,U,S,hs.sub,by linarith only [hs.mass],ht.start,hs.first,hs.prefixes.2.1,
    ht,hc,hs,hp,hc.inclusion⟩

end




section
open Filter Finset

structure SqRdTowerEvent (p : SqRdSetup) (T : SqAnTower) (cap C C' loss γ W ε : ℝ) :
    Prop where
  round : T.RoundBound p cap C C' loss γ W
  stage : ∀ d N : ℕ, (d:ℝ)*Real.log T.t ≤ C*T.t → (T.t:ℝ) ≤ C'*d*Real.log T.t →
    (N:ℝ) ≤ W*(T.t:ℝ)^2 → SqRdStageAt p cap T.t d N
  total : ∀ d N j : ℕ, (d:ℝ)*Real.log T.t ≤ C*T.t → (T.t:ℝ) ≤ C'*d*Real.log T.t →
    (N:ℝ) ≤ W*(T.t:ℝ)^2 → j < T.J → ∀ m : ℝ, p.β*T.t ≤ m →
      2*(T.endLevel j*SqPrRate T.t p.α) + 2*d ≤ ε*m

variable {p : SqRdSetup} {T : SqAnTower} {cap C C' loss γ W ε : ℝ} {F : ℕ}

theorem SqRdRegime.tower (h : SqRdRegime p cap C C')
    (hcurve : SqRdCurve.{0,0} p.Λ p.u p.a) (hc : 0 < C')
    (hl : 0 < loss) (hu : loss ≤ 1/4) (hγ : 0 < γ) (W : ℝ) (J : ℕ)
    (hF : 4 ≤ F) (he : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, SqRdTowerEvent p (SqAnTower.actual p.α t J F) cap C C' loss γ W ε := by
  filter_upwards [SqAnTower.round_probability h hcurve hc hl hu hγ W J hF,
    h.events hl hu (4*J),SqRd_envelope hc C W,h.total_loss he (4*J),
    eventually_ge_atTop (1:ℕ)] with t hr hs henv hloss ht
  refine ⟨hr,fun d N hd hd' hN => (hs d N (henv d N hd hd' hN) hd').stage,?_⟩
  intro d N j hd hd' hN hj m hm
  exact hloss d N _ _ m (henv d N hd hd' hN) (SqAnTower.actual_height p.α ht F hj) hm

variable {ι π A : Type} [Fintype A] [DecidableEq ι] {G j d N : ℕ}
    {x : ι → T.Sample A (SqTgQ p.α T.t) (SqRdDigits p T.t) j}

theorem SqRdTowerEvent.realize (he : SqRdTowerEvent p T cap C C' loss γ W ε)
    (hd : (d:ℝ)*Real.log T.t ≤ C*T.t) (hd' : (T.t:ℝ) ≤ C'*d*Real.log T.t)
    (hN : (N:ℝ) ≤ W*(T.t:ℝ)^2) (hG : 0 < G) (hj : j < T.J)
    (hx : T.Round p cap loss d N hj x) (R : π → A → ℤ) (ρ : A → ℤ)
    (hr : SqTwKills (Matrix.of R) (sqMLayerMod T G j) ρ)
    (hrob : SqAnRobust R (SqTgErase (SqTgQ p.α T.t) d) p.D)
    (hlen : ∀ i, SqAnLength (R i) ≤ (SqTgQ p.α T.t:ℝ)^(1/12:ℝ))
    (I : Finset ι) (hI : p.β*T.t ≤ I.card) (hI' : (I.card:ℝ) ≤ p.f*T.t) :
    ∃ (s : ℕ) (U S : Finset ι), (1-ε)*I.card ≤ (S.card:ℝ) ∧
      SqRdTowerList p (SqRdAt p cap T.t d N) T G j s loss ρ x I U S R := by
  obtain ⟨s,U,S,hs⟩ := SqRd_round_tower hG hj (he.stage d N hd hd' hN)
    hx R ρ hr hrob hlen I hI hI'
  have ht : (I.card:ℝ) ≤ S.card+2*(T.endLevel j*SqPrRate T.t p.α)+2*d := hs.total
  exact ⟨s,U,S,by linarith only [ht,he.total d N j hd hd' hN hj _ hI],hs⟩

end




section
open Finset
variable {ι π A : Type} [Fintype A] {T : SqAnTower} {G j q B m s M N h : ℕ}
    {ρ : A → ℤ} {x : ι → T.Sample A q B j}
    {R : π → A → ℤ} {p : SqRdSetup} {c : SqPrSizes} {loss H : ℝ}
    [DecidableEq ι] {S U I : Finset ι} {n d : ℕ} {cap : ℝ}

theorem SqRd_R (hr : SqRdTowerList p c T G j s loss ρ x I U S R) :
    let r := T.phase (sqMLayerMod T G j) ρ
    let a := (T.ratio s T.V:ℝ) • r
    let σ := c.s/B
    let Y := SqAnScales T.Q T.R s 0
    let v := SqAnLetter R a σ Y
    let e := SqAnUnit R a σ Y
    let g := SqAnGrade R a σ Y
    let W := SqAnAction R a σ Y
    let u := SqRdBaseRows v e g (fun i => (x i).1.1) (T.norm j s ∘ x)
    let labels := sqMPhysical T G j ρ ∘ x
    ∃ (l : ℕ) (tags : Fin l → ι → ℤ) (y : Fin l → SqAnSpace R) (φ ψ : SqAnImage R a σ Y →+ ℤ),
      SqRdRealization p c T.t (G^T.J*T.Q s) (T.ratio s T.V) Y r
        (fun i => (x i).1.1) (T.norm j s ∘ x) U S v e g W tags y φ ψ labels ∧
      l < p.K ∧
      SqRdZone u tags S W y p.a ⊆ {d | SqAmRep (SqTgRows u tags) S (2*p.a) d} ∧
      ∀ (J : Finset ι) (h : ℕ), 2*p.a ≤ h → SqAmCovers (SqAmCharged labels) J I h →
        Set.InjOn labels (↑J) → (∀ i ∈ J, 0 < labels i) → SqAmAdmissible (J.image labels) →
          SqRdCharged (SqRdZone u tags S W y p.a) φ ψ J labels := by
  obtain ⟨l,tags,y,φ,ψ,h⟩ := hr.witness
  exact ⟨l,tags,y,φ,ψ,h,h.witness.cap,h.witness.inclusion le_rfl,
    fun _ _ hh hc hi hb ha => h.charged hh hc hi hb ha hr.sub⟩

end
