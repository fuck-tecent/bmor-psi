import Conjectures.Erdos.P124.Part43
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFQuotaWeight
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

lemma efq_row_cost (j : ℕ) :
    ((2:ℝ)^j+1)*Real.exp (-efqFee j) ≤ (1/2:ℝ)^(j+1) := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have he : (4:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have hh : (4:ℝ)^(j+1) ≤ Real.exp (efqFee j) := by
    refine (pow_le_pow_left₀ (by norm_num) he (j+1)).trans ?_
    rw [← Real.exp_nat_mul,efqFee,Nat.cast_succ,mul_comm]
  refine le_trans (b:=(1/2:ℝ)^(j+1)*4^(j+1)) ?_
    (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [← mul_pow,show ((1:ℝ)/2)*4 = 2 by norm_num,pow_succ]
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]

lemma efq_row_budget (m j : ℕ) :
    ∑ x ∈ efqRows m j, Real.exp (-efqAmount x) ≤ (m:ℝ)*(1/2:ℝ)^(j+1) := by
  have he : ∑ x ∈ efqRows m j, Real.exp (-efqAmount x) =
      ∑ _ ∈ efqRows m j, Real.exp (-efqFee j) := by
    exact sum_congr rfl fun x hx => by rw [efqAmount,efq_row_mark hx]
  rw [he,sum_const,nsmul_eq_mul,efqRows,card_product,card_product,
    card_singleton,card_range,card_range,one_mul,Nat.cast_mul,mul_assoc]
  push_cast
  exact mul_le_mul_of_nonneg_left (efq_row_cost j) (Nat.cast_nonneg _)

lemma efq_universe_budget (m v : ℕ) :
    ∑ x ∈ efqUniverse m v, Real.exp (-efqAmount x) ≤ m := by
  unfold efqUniverse
  rw [sum_biUnion (efq_row_disjoint (range (4*v)) (efqRows m) (fun _ _ => Subset.rfl))]
  refine (sum_le_sum (fun j _ => efq_row_budget m j)).trans ?_
  have h (j : ℕ) : (m:ℝ)*(1/2:ℝ)^(j+1) =
      m*(1/2:ℝ)^j - m*(1/2:ℝ)^(j+1) := by rw [pow_succ];ring
  rw [sum_congr rfl (fun j (_ : j ∈ range (4*v)) => h j)]
  rw [sum_range_sub',pow_zero,mul_one]
  exact sub_le_self _ (by positivity)

lemma efq_mass (m v : ℕ) :
    ∑ P ∈ (efqUniverse m v).powerset, Real.exp (-(∑ z ∈ P, efqAmount z)) ≤
      Real.exp m := by
  simp_rw [← sum_neg_distrib,Real.exp_sum]
  rw [← prod_one_add]
  refine le_trans (b:=∏ x ∈ efqUniverse m v, Real.exp (Real.exp (-efqAmount x))) ?_ ?_
  · apply prod_le_prod₀
    · intro x _; positivity
    · intro x _
      rw [add_comm]
      exact Real.add_one_le_exp _
  · rw [← Real.exp_sum]
    exact Real.exp_le_exp.mpr (efq_universe_budget m v)

lemma efq_plan_size (m v k : ℕ) (ε : ℝ) :
    ((efqPlan m v k ε).card:ℝ) ≤ Real.exp (m+ε*k) := by
  let R := efqPlan m v k ε
  have hh : ∑ _ ∈ R, Real.exp (-(ε*k)) ≤
      ∑ P ∈ R, Real.exp (-(∑ z ∈ P, efqAmount z)) := by
    apply sum_le_sum
    intro P hP
    exact Real.exp_le_exp.mpr (neg_le_neg (mem_filter.mp hP).2)
  have he := hh.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun P _ _ => (Real.exp_pos _).le)).trans (efq_mass m v))
  rw [sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),← Real.exp_add] at he
  exact he

end EPFQuotaWeight

section EPFQuotaQuota
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

lemma efq_quota_mono (hs : S ⊆ T) (u j : ℕ) :
    efsQuota S u j ≤ efsQuota T u j := by
  apply card_le_card
  intro i hi
  obtain ⟨hl,y,hy,hy'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hl,y,hs hy,hy'⟩

lemma efqRoute.comp (hx : efqRoute m J f S P) (hy : efqRoute m J g T P)
    (hf : Monotone f) (hi : i < m) (he : ∀ l ≤ i, f l = g l)
    (ht : (T ∩ Ico (f i) t).card ≤ H)
    (hk : 16 ≤ K) (hj : 2^J ≤ K) (hl : K*(H+1)^2 ≤ 2^j)
    (hr : f i + 2^(2^j) ≤ t + (t-f i)) :
    efsQuota S (f i) j < 2^(j/2) := by
  by_contra! h
  have hh : J ≤ j := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact hj.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans hl)
  obtain ⟨l,r,hp,hli,hlt⟩ := hx.locate i hi j hh h
  have hD := hy.certify l j r hp
  rw [← he l hli] at hD
  have hb : f l + 2^(2^j/2) ≤ t :=
    (Nat.add_le_add_right (hf hli) _).trans (efq_reach hk hl hr)
  have hs : T ∩ Ico (f l+2^r) (f l+2^(2^j/2)) ⊆ T ∩ Ico (f i) t :=
    inter_subset_inter Subset.rfl (Ico_subset_Ico hlt.le hb)
  exact (efq_half_big hk hl).not_ge (hD.2.2.trans ((card_le_card hs).trans ht))

lemma efqRoute.quota {x y : ℝ} (hx : efqRoute m J f (epfSupport B a v x) P)
    (hy : efqRoute m J g (epfSupport B a v y) P) (hf : Monotone f)
    (hi : i < m) (he : ∀ l ≤ i, f l = g l) (ha : a ≤ f i) (hv : t ≤ v)
    (ht : (epfSupport B (f i) t y).card ≤ H)
    (hk : 16 ≤ K) (hj : 2^J ≤ K) (hl : K*(H+1)^2 ≤ 2^j)
    (hr : f i + 2^(2^j) ≤ t + (t-f i)) :
    efsQuota (epfSupport B (f i) v x) (f i) j < 2^(j/2) := by
  have hS : epfSupport B (f i) v x ⊆ epfSupport B a v x :=
    filter_subset_filter _ (Ico_subset_Ico ha le_rfl)
  have hT : epfSupport B a v y ∩ Ico (f i) t ⊆ epfSupport B (f i) t y := by
    intro l hl
    obtain ⟨hy,hi⟩ := mem_inter.mp hl
    exact mem_filter.mpr ⟨hi,(mem_filter.mp hy).2⟩
  exact (efq_quota_mono hS _ _).trans_lt
    (hx.comp hy hf hi he ((card_le_card hT).trans ht) hk hj hl hr)

lemma efq_lists (he : 0 < ε) : ∃ J : ℕ, 4 ≤ J ∧ ∀ m v k : ℕ,
    ((efqPlan m v k ε).card:ℝ) ≤ Real.exp (m+ε*k) ∧
    ∀ S : Finset ℕ, S ⊆ range v → S.card ≤ k → ∀ f : ℕ → ℕ,
      ∃ P ∈ efqPlan m v k ε, efqRoute m J f S P := by
  obtain ⟨J,hJ,hE⟩ := efq_threshold he
  exact ⟨J,hJ,fun m v k => ⟨efq_plan_size _ _ _ _,fun _ hS hs f =>
    efq_plan hS hs (by omega) hE f m⟩⟩

end EPFQuotaQuota

section EPFMetaAPI
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

def efqMeta (ε : ℝ) (K : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (m : ℕ) (X : Finset ℝ) (M : ℝ → ℕ → efsMeta)
    (F : ℝ → ℕ → ℕ) (A : ℝ),
    (∀ x∈X, (∑ i∈range m, (((M x i).h:ℝ) + (M x i).e + (M x i).p +
      (M x i).b + (M x i).z + (M x i).l)) ≤ A) →
    (∀ x∈X, ∀ i < m, F x i ≤ K*((M x i).h+(M x i).p+1)^2) →
    ∃ tag : ℝ → ℕ, ((X.image tag).card:ℝ) ≤ Real.exp (C*m + ε*A) ∧
      ∀ x∈X, ∀ y∈X, tag x = tag y → ∀ i < m, M x i = M y i ∧ F x i = F y i

end EPFMetaAPI

section EPFMetaCost
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

noncomputable def efqNorm (ε : ℝ) := 1/(1-Real.exp (-ε))

lemma efq_norm_pos (he : 0 < ε) : 0 < efqNorm ε :=
  one_div_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he)))

lemma efq_norm (he : 0 < ε) (k : ℕ) :
    ∑ i ∈ range k, Real.exp ((i:ℝ)*(-ε)) ≤ efqNorm ε := by
  simp_rw [Real.exp_nat_mul]
  have hp : 0 < 1-Real.exp (-ε) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr he))
  rw [efqNorm,le_div_iff₀ hp,geom_sum_mul_neg]
  exact sub_le_self _ (by positivity)

lemma efq_product {ι : Type} [Fintype ι] (he : 0 < ε) (S : Finset (ι → ℕ)) :
    ∑ x ∈ S, Real.exp ((∑ i, (x i:ℝ))*(-ε)) ≤
      Real.exp (Fintype.card ι * Real.log (efqNorm ε)) := by
  let k := S.sup (fun x => univ.sup x)+1
  let Q : Finset (ι → ℕ) := Fintype.piFinset (fun _ => range k)
  have hh : S ⊆ Q := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ.mpr ((le_sup (s:=univ) (f:=x) (mem_univ i)).trans
      (le_sup (f:=fun y => univ.sup y) hx)))
  simp_rw [sum_mul,Real.exp_sum]
  refine (sum_le_sum_of_subset_of_nonneg hh (fun x _ _ => prod_nonneg
    (fun i _ => (Real.exp_pos _).le))).trans ?_
  unfold Q
  rw [sum_prod_piFinset (range k) (fun (_ : ι) i => Real.exp ((i:ℝ)*(-ε))),
    prod_const,card_univ,Real.exp_nat_mul,Real.exp_log (efq_norm_pos he)]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (Real.exp_pos _).le) (efq_norm he _) _

lemma efq_array_count {ι : Type} [Fintype ι] {A : ℝ} (he : 0 < ε)
    (S : Finset (ι → ℕ)) (hs : ∀ x ∈ S, ∑ i, (x i:ℝ) ≤ A) :
    (S.card:ℝ) ≤ Real.exp (Fintype.card ι * Real.log (efqNorm ε)+ε*A) := by
  have hh (x : ι → ℕ) (hx : x ∈ S) : Real.exp (-(ε*A)) ≤
      Real.exp ((∑ i, (x i:ℝ))*(-ε)) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (hs _ hx) he.le]
  have hc := (sum_le_sum hh).trans (efq_product he S)
  rw [sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),← Real.exp_add] at hc
  exact hc

end EPFMetaCost

section EPFMetaWord
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

def efqWord (M : efsMeta) (F : ℕ) : Fin 8 → ℕ :=
  ![M.h,M.e,M.p,M.b,M.z,M.l,F/(M.h+M.p+1),F % (M.h+M.p+1)]

noncomputable def efqRow (M : efsMeta) :=
  (M.h:ℝ)+M.e+M.p+M.b+M.z+M.l

lemma efq_word_inj {M T : efsMeta} {F G : ℕ} (h : efqWord M F = efqWord T G) :
    M = T ∧ F = G := by
  have he : M = T := by
    have hh : M.h = T.h := congrFun h 0
    have he : M.e = T.e := congrFun h 1
    have hp : M.p = T.p := congrFun h 2
    have hb : M.b = T.b := congrFun h 3
    have hz : M.z = T.z := congrFun h 4
    have hl : M.l = T.l := congrFun h 5
    cases M
    cases T
    simp_all only [efsMeta.mk.injEq]
  subst T
  have hq : F/(M.h+M.p+1) = G/(M.h+M.p+1) := congrFun h 6
  have hr : F % (M.h+M.p+1) = G % (M.h+M.p+1) := congrFun h 7
  refine ⟨rfl,?_⟩
  have hx := Nat.div_add_mod F (M.h+M.p+1)
  rw [hq,hr,Nat.div_add_mod] at hx
  exact hx.symm

lemma efq_word_sum (M : efsMeta) (F : ℕ) (h : F ≤ K*(M.h+M.p+1)^2) :
    (∑ i, (efqWord M F i:ℝ)) ≤ ((K:ℝ)+2)*efqRow M+K := by
  let W := M.h+M.p+1
  have hh : F ≤ K*W*W := by rw [mul_assoc,← pow_two]; exact h
  have hp : 0 < W := Nat.succ_pos _
  have hx : F/W ≤ K*W := by
    exact (Nat.div_le_div_right hh).trans (Nat.mul_div_cancel _ hp).le
  have hy : F % W ≤ M.h+M.p := Nat.le_of_lt_succ (Nat.mod_lt _ hp)
  have he : M.h+M.e+M.p+M.b+M.z+M.l+F/W+F % W ≤
      (K+2)*(M.h+M.e+M.p+M.b+M.z+M.l)+K := by
    have hl : W ≤ M.h+M.e+M.p+M.b+M.z+M.l+1 := by unfold W;omega
    have h₀ := hx.trans (Nat.mul_le_mul_left K hl)
    rw [Nat.mul_add,Nat.mul_one] at h₀
    rw [Nat.add_mul]
    omega
  unfold efqRow
  simp only [Fin.sum_univ_succ,efqWord,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [show W = M.h+M.p+1 from rfl] at he
  have he' : (M.h:ℝ)+M.e+M.p+M.b+M.z+M.l+↑(F/(M.h+M.p+1))+↑(F % (M.h+M.p+1)) ≤
      ((K:ℝ)+2)*(M.h+M.e+M.p+M.b+M.z+M.l:ℝ)+K := by exact_mod_cast he
  linarith

end EPFMetaWord

section EPFMetaResult
open Finset
open scoped Classical

variable {B S T : Finset ℕ} {a b k i j l n m r s t u v J K H L : ℕ} {ε C : ℝ}
    {f g : ℕ → ℕ} {P Q : Finset (ℕ × ℕ × ℕ)}

def efqTape (m : ℕ) (M : ℕ → efsMeta) (F : ℕ → ℕ) :=
  fun i : Fin m × Fin 8 => efqWord (M i.1) (F i.1) i.2

lemma efq_tape_sum {A : ℝ} (M : ℕ → efsMeta) (F : ℕ → ℕ)
    (ht : ∑ i ∈ range m, efqRow (M i) ≤ A)
    (hf : ∀ i < m, F i ≤ K*((M i).h+(M i).p+1)^2) :
    (∑ i, (efqTape m M F i:ℝ)) ≤ ((K:ℝ)+2)*A+(m:ℝ)*K := by
  rw [Fintype.sum_prod_type]
  have hh (i : Fin m) (_ : i ∈ univ) := efq_word_sum _ _ (hf i i.2)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,← mul_sum,Fin.sum_univ_eq_sum_range
    (fun i => efqRow (M i)),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ht (by positivity)) _

lemma efq_meta (he : 0 < ε) (K : ℕ) : efqMeta ε K := by
  let δ := ε/((K:ℝ)+2)
  have hd : 0 < δ := by unfold δ;positivity
  have he' : δ*((K:ℝ)+2) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C,hC,hC'⟩ := exists_ge_ge (1:ℝ) (8*Real.log (efqNorm δ) + δ*K)
  refine ⟨C,hC,?_⟩
  intro m X M F A ht hf
  let t (x : ℝ) := efqTape m (M x) (F x)
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (Fin m × Fin 8 → ℕ)
  refine ⟨g ∘ t,?_,?_⟩
  · have hs : ∀ z ∈ X.image t, (∑ i, (z i : ℝ)) ≤ ((K:ℝ)+2)*A+(m:ℝ)*K := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact efq_tape_sum _ _ (ht x hx) (hf x hx)
    rw [← image_image,card_image_of_injective _ hg]
    refine (efq_array_count hd _ hs).trans (Real.exp_le_exp.mpr ?_)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul]
    push_cast
    linarith [congrArg (fun y : ℝ => y*A) he',
      mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg (α:=ℝ) m)]
  · intro x _ y _ hh i hi
    have hh' : t x = t y := hg hh
    apply efq_word_inj
    exact funext fun j => congrFun hh' (⟨i,hi⟩,j)

end EPFMetaResult

section EPStageStrip
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

lemma est_bin (h : 0 < r) (ha : a/r = b/r) (hb : b + r ≤ a) : False := by
  have hh := Nat.mod_add_div a r
  have hh' := Nat.mod_add_div b r
  rw [ha] at hh
  have hl := Nat.mod_lt a h
  omega

lemma est_few {F : ℕ → ℕ} (h : 0 < r)
    (hp : ∀ i ∈ T, ∀ j ∈ T, i < j → 4*F i + r ≤ 4*F j) (z : ℕ) :
    (T.filter (fun i => z ∈ epfStrip S (F i) (F i+r))).card ≤ 4 := by
  let I := T.filter (fun i => z ∈ epfStrip S (F i) (F i+r))
  let p (i) := (4*(z-F i)-1)/r
  have hi (i) (ha : i ∈ I) : i ∈ T ∧ F i < z ∧ z ≤ F i+r :=
    ⟨(mem_filter.mp ha).1,(mem_filter.mp (mem_filter.mp ha).2).2⟩
  have hh {i j} (ha : i ∈ I) (hb : j ∈ I) (hl : i < j) : p i ≠ p j := by
    obtain ⟨ha,h₁,h₂⟩ := hi i ha
    obtain ⟨hb,h₃,h₄⟩ := hi j hb
    intro he
    have := hp i ha j hb hl
    exact est_bin h (show (4*(z-F i)-1)/r = (4*(z-F j)-1)/r from he) (by omega)
  change I.card ≤ 4
  rw [← card_range 4]
  apply card_le_card_of_injOn p
  · intro i ha
    have := hi i ha
    change p i ∈ range 4
    unfold p
    rw [mem_range,Nat.div_lt_iff_lt_mul h]
    omega
  · intro i ha j hb he
    exact le_antisymm (le_of_not_gt (fun hl => hh hb ha hl he.symm))
      (le_of_not_gt (fun hl => hh ha hb hl he))

lemma est_strip {F : ℕ → ℕ} (h : 0 < r)
    (hp : ∀ i ∈ T, ∀ j ∈ T, i < j → 4*F i + r ≤ 4*F j)
    (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ i ∈ T, ∑ z ∈ epfStrip S (F i) (F i+r), f z ≤ 4*∑ z ∈ S,f z := by
  simp only [epfStrip,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro z hz
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf z)
  have hh := est_few (S:=S) h hp z
  simp only [epfStrip,mem_filter,hz,true_and] at hh
  exact_mod_cast hh

end EPStageStrip

section EPStageCharge
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

noncomputable def estPot (S : Finset ℕ) (u t d i : ℕ) :=
  if 4*u+2^(i+d) ≤ 4*t then
    ⌊2*(∑ z ∈ epfStrip S t (t+2^(i+d)),ecCharge S i d z)⌋₊ else 0

lemma est_rich (ht : t ∈ S) (hr : 4*u + 2^(i+d) ≤ 4*t)
    (h : ecRich V (t+2^i) (t+2^(i+d)) (2^i) n) (hv : V ⊆ S) :
    n ≤ estPot S u t d i := by
  obtain ⟨U,hU,hb,hs,hc⟩ := h
  have hn : t ∉ U := by
    intro hm
    have := (hb _ hm).1
    have : 0 < 2^i := by positivity
    omega
  have ha : insert t U ⊆ S := insert_subset ht (hU.trans hv)
  have he : t+2^(i+d) ≤ t+2^d*2^i := by rw [add_comm i d,pow_add]
  have hb' (j) (hj : j ∈ insert t U) : t ≤ j ∧ j ≤ t+2^(i+d) := by
    rcases mem_insert.mp hj with rfl|hj
    · exact ⟨le_rfl,Nat.le_add_right _ _⟩
    exact ⟨(Nat.le_add_right _ _).trans (hb _ hj).1,(hb _ hj).2.le⟩
  have hs' (j) (hj : j ∈ insert t U) (l) (hl : l ∈ insert t U) (hjl : j < l) :
      j+2^i ≤ l := by
    rcases mem_insert.mp hl with rfl|hl'
    · exact (hjl.not_ge (hb' _ hj).1).elim
    rcases mem_insert.mp hj with rfl|hj
    · exact (hb l hl').1
    exact hs j hj l hl' hjl
  have hh := ecCharge_card ha he hb' hs'
  rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one] at hh
  rw [estPot,ite_eq_left hr]
  exact hc.trans (Nat.le_floor (by linarith only [hh]))

lemma est_paid (ht : t ∈ S) (hr : u + 2^i ≤ t+(t-u)) (hu : u ≤ t)
    (h : ecAnn V t i) (hv : V ⊆ S) : 1 ≤ estPot S u t 1 i := by
  obtain ⟨z,hz,h₁,h₂⟩ := h
  apply est_rich ht _ _ hv
  · rw [pow_succ]; omega
  · refine ⟨{z},singleton_subset_iff.mpr hz,?_,?_,by simp⟩
    · simpa only [mem_singleton,forall_eq,pow_succ',true_implies] using ⟨h₁,h₂⟩
    · simp

lemma est_zero (ht : t ≤ v) (hi : v+4 ≤ i) (S : Finset ℕ) (u d : ℕ) :
    estPot S u t d i = 0 := by
  have h : 4*t < 2^(i+d) := by
    have hl : t < 2^t := Nat.lt_two_pow_self
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+2 ≤ i+d by omega)
    rw [pow_add] at hh
    omega
  exact ite_eq_right (by omega : ¬4*u+2^(i+d) ≤ 4*t)

end EPStageCharge

section EPStagePot
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {F G : ℕ → ℕ}

lemma est_pot_one (S : Finset ℕ) (h : ∀ i j, i < j → j < m → F i ≤ G j)
    (d r : ℕ) :
    ∑ i ∈ range m, (estPot S (G i) (F i) d r:ℝ) ≤
      8*(epfGapTotal S r-epfGapTotal S (r+(d+1))) := by
  let T := (range m).filter fun i => 4*G i+2^(r+d) ≤ 4*F i
  have hh (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hij : i < j) : 4*F i + 2^(r+d) ≤ 4*F j := by
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (h i j hij (mem_range.mp hj))) _).trans hj'
  have ht := est_strip (S:=S) (by positivity) hh (ecCharge S r d) (ecCharge_nonneg S r d)
  let f (i) := 2*(∑ z ∈ epfStrip S (F i) (F i+2^(r+d)),ecCharge S r d z)
  have he : ∑ i ∈ range m, (estPot S (G i) (F i) d r:ℝ) ≤ ∑ i ∈ T, f i := by
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    unfold estPot
    split
    · exact Nat.floor_le (mul_nonneg zero_le_two (sum_nonneg fun z _ => ecCharge_nonneg _ _ _ _))
    exact Nat.cast_zero.le
  apply he.trans
  unfold f epfGapTotal
  rw [←mul_sum,←sum_sub_distrib]
  unfold ecCharge at *
  linarith only [ht]

noncomputable def estCount (S : Finset ℕ) (u t d v : ℕ) :=
  ∑ r ∈ range (v+4), estPot S u t d r

lemma est_pot_total (S : Finset ℕ) (h : ∀ i j, i < j → j < m → F i ≤ G j)
    (d v : ℕ) :
    ∑ i ∈ range m, estCount S (G i) (F i) d v ≤ 8*(d+1)*S.card := by
  have hh := sum_le_sum (s:=range (v+4)) (fun r _ => est_pot_one S h d r)
  rw [←mul_sum,sum_comm] at hh
  have hs := epfGapTotal_sum S (v+4) (d+1)
  have he : (∑ i ∈ range m, (estCount S (G i) (F i) d v:ℝ)) ≤
      8*((d+1:ℕ):ℝ)*S.card := by
    simp only [estCount,Nat.cast_sum]
    linarith only [hh,hs]
  exact_mod_cast he

lemma est_pot_mono (ht : t ≤ v) (S : Finset ℕ) (u d m : ℕ) :
    ∑ r ∈ range m, estPot S u t d r ≤ estCount S u t d v := by
  by_cases h : m ≤ v+4
  · exact sum_le_sum_of_subset (range_mono h)
  exact (sum_subset (range_mono (not_le.mp h).le)
    (fun r _ hr => est_zero ht (not_lt.mp (mt mem_range.mpr hr)) S u d)).symm.le

end EPStagePot

section EPStageAnchors
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {F G : ℕ → ℕ}

noncomputable def estP (S : Finset ℕ) (u t v : ℕ) :=
  estCount S u t 1 v

noncomputable def estB (S : Finset ℕ) (u t d v : ℕ) :=
  estCount S u t d v / (d+1) + 1

lemma est_p (ht : t ∈ S) (hu : u ≤ t) (hv : t ≤ v) (hs : V ⊆ S) (m : ℕ) :
    ((range m).filter (fun i => u+2^i ≤ t+(t-u) ∧ ecAnn V t i)).card ≤
    estP S u t v := by
  apply le_trans _ (est_pot_mono hv S u 1 m)
  let I := (range m).filter (fun i => u+2^i ≤ t+(t-u) ∧ ecAnn V t i)
  have he : I.card = ∑ _i ∈ I, (1:ℕ) := by simp
  rw [he]
  apply le_trans _ (sum_le_sum_of_subset (f:=estPot S u t 1) (show I ⊆ range m from filter_subset _ _))
  apply sum_le_sum
  intro i hi
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hi
  exact est_paid ht h₁ hu h₂ hs

lemma est_b (ht : t ∈ S) (hu : u ≤ t) (hv : t ≤ v) (hs : V ⊆ S) (d : ℕ) :
    efsRich V u t d (estB S u t d v) := by
  refine ⟨estPot S u t d,fun i hi n hn => est_rich ht ?_ hn hs,fun m => ?_⟩
  · omega
  apply (est_pot_mono hv S u d m).trans
  unfold estB
  have hh := Nat.mod_add_div (estCount S u t d v) (d+1)
  have he := Nat.mod_lt (estCount S u t d v) (by omega : 0 < d+1)
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma est_p_sum (S : Finset ℕ) (h : ∀ i j, i < j → j < m → F i ≤ G j)
    (v : ℕ) :
    ∑ i ∈ range m, estP S (G i) (F i) v ≤ 16*S.card :=
  est_pot_total S h 1 v

lemma est_b_sum (S : Finset ℕ) (h : ∀ i j, i < j → j < m → F i ≤ G j)
    (d v : ℕ) :
    ∑ i ∈ range m, estB S (G i) (F i) d v ≤ 8*S.card + m := by
  simp only [estB,sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < d+1)
  rw [mul_sum]
  exact le_trans (sum_le_sum fun i _ => Nat.mul_div_le _ _)
    ((est_pot_total S h d v).trans_eq (by ring))

end EPStageAnchors

section EPStagePart
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {F G : ℕ → ℕ}

def estPart (S : Finset ℕ) (u v : ℕ) := (S ∩ Ico u v).card

lemma est_part_mono (h : S ⊆ T) (hu : a ≤ u) (hv : v ≤ b) :
    estPart S u v ≤ estPart T a b :=
  card_le_card (inter_subset_inter h (Ico_subset_Ico hu hv))

lemma est_part_add (S : Finset ℕ) (hu : u ≤ t) (hv : t ≤ v) :
    estPart S u t + estPart S t v = estPart S u v := by
  have he : S ∩ Ico u t ∪ S ∩ Ico t v = S ∩ Ico u v := by
    ext x
    simp only [mem_union,mem_inter,mem_Ico]
    grind
  have hd : Disjoint (S ∩ Ico u t) (S ∩ Ico t v) := by
    rw [disjoint_left]
    exact fun _ h h' => (mem_Ico.mp (mem_inter.mp h).2).2.not_ge
      (mem_Ico.mp (mem_inter.mp h').2).1
  unfold estPart
  rw [←card_union_of_disjoint hd,he]

lemma est_part_sum (S : Finset ℕ) (h : Monotone G) (m : ℕ) :
    ∑ i ∈ range m, estPart S (G i) (G (i+1)) = estPart S (G 0) (G m) := by
  induction m with
  | zero => simp [estPart]
  | succ m ih =>
    rw [sum_range_succ,ih,est_part_add S (h (Nat.zero_le m)) (h (Nat.le_succ m))]

lemma est_part_total (S : Finset ℕ) (h : Monotone G)
    (hu : ∀ i < m, G i ≤ F i) (hv : ∀ i < m, F i ≤ G (i+1)) :
    ∑ i ∈ range m, estPart S (G i) (F i) ≤ S.card ∧
    ∑ i ∈ range m, estPart S (F i) (G (i+1)) ≤ S.card := by
  have hh : ∑ i ∈ range m, estPart S (G i) (G (i+1)) ≤ S.card := by
    rw [est_part_sum S h]
    exact card_le_card inter_subset_left
  exact ⟨le_trans (sum_le_sum fun i hi =>
    est_part_mono (Subset.refl _) le_rfl (hv i (mem_range.mp hi))) hh,
    le_trans (sum_le_sum fun i hi =>
      est_part_mono (Subset.refl _) (hu i (mem_range.mp hi)) le_rfl) hh⟩

noncomputable def estHot (S : Finset ℕ) (a W : ℕ) :=
  S.filter (fun t => ∃ r : ℕ, W ≤ r ∧ r ≤ a*estPart S t (t+r))

lemma est_hot_mono (S : Finset ℕ) (ha : a ≤ b) (hw : L ≤ W) :
    estHot S a W ⊆ estHot S b L := by
  intro t ht
  obtain ⟨ht,r,hr,he⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ht,r,hw.trans hr,he.trans (Nat.mul_le_mul_right _ ha)⟩

lemma est_support (B : Finset ℕ) (x : ℝ) (hu : u ≤ a) (hv : b ≤ v) :
    epfSupport B a b x = epfSupport B u v x ∩ Ico a b := by
  ext t
  simp only [epfSupport,mem_filter,mem_inter,mem_Ico]
  grind

end EPStagePart

section EPStageHot
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

lemma est_thin (he : E ⊆ S) (hg : g ≤ b)
    (h : ∀ t ∈ S ∩ Ico u v, t ∈ estHot S b L → t ∈ E) :
    efsThin (S ∩ Ico u v) L g (estPart E u v) := by
  refine ⟨E ∩ Ico u v,inter_subset_inter he (Subset.refl _),le_rfl,fun i j => ?_⟩
  let T := ((S ∩ Ico u v) \ (E ∩ Ico u v)) ∩ Ico i j
  change g*T.card ≤ _
  by_cases hn : T.Nonempty
  · let z := T.min' hn
    have hz : z ∈ T := min'_mem T hn
    obtain ⟨hz',hx⟩ := mem_inter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz'
    obtain ⟨hi,hj⟩ := mem_Ico.mp hx
    have hs : T ⊆ S ∩ Ico z j := by
      intro t ht
      obtain ⟨ha,hb⟩ := mem_inter.mp ht
      exact mem_inter.mpr ⟨(mem_inter.mp (mem_sdiff.mp ha).1).1,mem_Ico.mpr
        ⟨T.min'_le t ht,(mem_Ico.mp hb).2⟩⟩
    by_cases hw : L ≤ j-z
    · have hh : b*estPart S z j < j-z := by
        by_contra! h'
        apply h₂
        refine mem_inter.mpr ⟨h z h₁ (mem_filter.mpr ⟨(mem_inter.mp h₁).1,j-z,hw,?_⟩),
          (mem_inter.mp h₁).2⟩
        rwa [Nat.add_sub_of_le hj.le]
      exact (Nat.mul_le_mul hg (card_le_card hs)).trans (hh.le.trans (by omega))
    have ht : T.card ≤ j-z := by
      simpa using card_le_card (hs.trans inter_subset_right)
    exact (Nat.mul_le_mul_left g (ht.trans (by omega : j-z ≤ L))).trans (Nat.le_add_left _ _)
  rw [not_nonempty_iff_eq_empty.mp hn,card_empty,mul_zero]
  exact Nat.zero_le _

lemma est_cut (hs : S ⊆ Ico a v) (hw : 1 ≤ W) (hu : u ≤ v) (b : ℕ) :
    ∃ t w : ℕ, u ≤ t ∧ t ≤ w ∧ w ≤ v ∧ t ∈ insert v S ∧
      (∀ j ∈ S ∩ Ico u t, j ∉ estHot S b W) ∧
      w-t ≤ b * estPart S t w ∧ (w < v → W ≤ w-t) := by
  let I := insert v (estHot S b W ∩ Ico u v)
  have hn : I.Nonempty := insert_nonempty _ _
  let t := I.min' hn
  have ht : t ∈ I := min'_mem _ _
  have hv : t ≤ v := I.min'_le _ (mem_insert_self _ _)
  have ha (j) (hj : j ∈ S ∩ Ico u t) (h : j ∈ estHot S b W) : False := by
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj'
    exact h₂.not_ge (I.min'_le _ (mem_insert_of_mem
      (mem_inter.mpr ⟨h,mem_Ico.mpr ⟨h₁,h₂.trans_le hv⟩⟩)))
  by_cases he : t = v
  · refine ⟨t,t,he.symm ▸ hu,le_rfl,hv,mem_insert.mpr (.inl he),ha,?_,?_⟩ <;> omega
  obtain ⟨ht',hj⟩ := mem_inter.mp ((mem_insert.mp ht).resolve_left he)
  obtain ⟨ht',r,hr,hb⟩ := mem_filter.mp ht'
  let w := min (t+r) v
  have hh : estPart S t w = estPart S t (t+r) := by
    unfold estPart w
    congr 1
    ext z
    simp only [mem_inter,mem_Ico]
    have hz := fun h : z ∈ S => (mem_Ico.mp (hs h)).2
    grind
  refine ⟨t,w,(mem_Ico.mp hj).1,le_min (Nat.le_add_right _ _) hv,min_le_right _ _,
    mem_insert_of_mem ht',ha,?_,?_⟩
  · rw [hh]
    unfold w
    omega
  · unfold w
    omega

end EPStageHot

section EPStageRoute
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n r a c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {F G : ℕ → ℕ}

structure estRoute (S : Finset ℕ) (u v m : ℕ) where
  G : ℕ → ℕ
  F : ℕ → ℕ
  head : G 0 = u
  tail : G m = v
  mono : Monotone G
  low : ∀ i < m, G i ≤ F i
  high : ∀ i < m, F i ≤ G (i+1)
  fire : ∀ i < m, F i ∈ insert v S

variable (R : estRoute S u v m)

lemma estRoute.order (i j : ℕ) (h : i < j) (h' : j < m) : R.F i ≤ R.G j :=
  (R.high i (h.trans h')).trans (R.mono h)

lemma estRoute.first (i : ℕ) : u ≤ R.G i := R.head.symm.trans_le (R.mono (Nat.zero_le _))

lemma estRoute.end_le (h : i ≤ m) : R.G i ≤ v := (R.mono h).trans_eq R.tail

lemma estRoute.last (h : i < m) : R.F i ≤ v := (R.high i h).trans (R.end_le h)

def estRoute.l (i : ℕ) := R.G (i+1)-R.F i
def estRoute.h (i : ℕ) := estPart S (R.G i) (R.F i)
def estRoute.e (E : Finset ℕ) (i : ℕ) := estPart E (R.G i) (R.F i)
def estRoute.z (i : ℕ) := ecDepth v (R.G i)-ecDepth v (R.F i)
noncomputable def estRoute.p (i : ℕ) := estP (insert v S) (R.G i) (R.F i) v
noncomputable def estRoute.b (d i : ℕ) := estB (insert v S) (R.G i) (R.F i) d v

lemma estRoute.hsum : ∑ i ∈ range m, R.h i ≤ S.card :=
  (est_part_total S R.mono R.low R.high).1

lemma estRoute.esum (E : Finset ℕ) : ∑ i ∈ range m, R.e E i ≤ E.card :=
  (est_part_total E R.mono R.low R.high).1

lemma estRoute.psum : ∑ i ∈ range m, R.p i ≤ 16*(S.card+1) :=
  (est_p_sum (insert v S) R.order v).trans
    (Nat.mul_le_mul_left _ (card_insert_le _ _))

lemma estRoute.bsum (d : ℕ) : ∑ i ∈ range m, R.b d i ≤ 8*(S.card+1)+m :=
  (est_b_sum (insert v S) R.order d v).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_insert_le _ _)) _)

lemma estRoute.zsum : ∑ i ∈ range m, R.z i ≤ ecDepth v u := by
  have hh (n : ℕ) (hn : n ≤ m) : (∑ i ∈ range n, R.z i) + ecDepth v (R.G n) ≤ ecDepth v u := by
    induction n with
    | zero => simp [R.head]
    | succ n ih =>
      have h := ih (by omega)
      have hh := ecDepth_anti v (R.low n hn)
      have hl := ecDepth_anti v (R.high n hn)
      rw [sum_range_succ,estRoute.z]
      omega
  exact le_trans (Nat.le_add_right _ _) (hh m le_rfl)

def estRoute.clean (E : Finset ℕ) (g L : ℕ) :=
  ∀ i < m, efsThin (S ∩ Ico (R.G i) (R.F i)) L g (R.e E i)

end EPStageRoute

section EPStageBuild
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

def estSteps (a k W : ℕ) := a*k/W+1

lemma est_full (hw : 1 ≤ W) : a*k < estSteps a k W * W := by
  have hh := Nat.div_add_mod (a*k) W
  unfold estSteps
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (a*k/W)]
  have he := Nat.mod_lt (a*k) hw
  omega

lemma est_build (hs : S ⊆ Ico u v) (hw : 1 ≤ W) (hu : u ≤ v)
    (hk : S.card ≤ k) (hg : g ≤ b) (a L : ℕ) :
    ∃ R : estRoute S u v (estSteps a k W),
      R.clean (estHot S b L \ estHot S a W) g L ∧ ∑ i ∈ range (estSteps a k W), R.l i ≤ a*k := by
  choose F' G' hh using fun z => est_cut hs hw (min_le_right z v) a
  let G (i : ℕ) := Nat.rec (motive:=fun _ => ℕ) u (fun _ z => G' z) i
  let F (i : ℕ) := F' (G i)
  let m := estSteps a k W
  have hsuc (i : ℕ) : G (i+1) = G' (G i) := rfl
  have hv (i : ℕ) : G i ≤ v := by
    cases i with
    | zero => exact hu
    | succ i => exact (hh (G i)).2.2.1
  have h₁ (i : ℕ) : G i ≤ F i := by
    have := (hh (G i)).1
    rwa [min_eq_left (hv i)] at this
  have h₂ (i : ℕ) : F i ≤ G (i+1) := (hh (G i)).2.1
  have hG : Monotone G := monotone_nat_of_le_succ (fun i => (h₁ i).trans (h₂ i))
  have hl : ∑ i ∈ range m, (G (i+1)-F i) ≤ a*k := by
    have he := (est_part_total (F:=F) (m:=m) S hG (fun i _ => h₁ i) (fun i _ => h₂ i)).2
    have hh' := Nat.mul_le_mul_left a (he.trans hk)
    rw [mul_sum] at hh'
    exact le_trans (sum_le_sum (fun i _ => (hh (G i)).2.2.2.2.2.1)) hh'
  have hend : G m = v := by
    refine le_antisymm (hv m) (le_of_not_gt fun h => ?_)
    apply (est_full (a:=a) (k:=k) hw).not_ge
    apply le_trans _ hl
    have he : m * W = ∑ _i ∈ range m, W := by simp
    rw [show estSteps a k W = m from rfl,he]
    exact sum_le_sum fun i hi => (hh (G i)).2.2.2.2.2.2 ((hG (mem_range.mp hi)).trans_lt h)
  let R : estRoute S u v m := ⟨G,F,rfl,hend,hG,fun i _ => h₁ i,fun i _ => h₂ i,
    fun i _ => (hh (G i)).2.2.2.1⟩
  refine ⟨R,fun i _ => est_thin (sdiff_subset.trans (filter_subset _ _)) hg ?_,hl⟩
  intro t ht ht'
  have ha := (hh (G i)).2.2.2.2.1
  rw [min_eq_left (hv i)] at ha
  exact mem_sdiff.mpr ⟨ht',ha t ht⟩

end EPStageBuild

section EPStageFacts
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {J D : ℕ} {P : Finset (ℕ × ℕ × ℕ)}
    {R : estRoute (epfSupport B u v x) u v m} {M : efsMeta}

noncomputable def estRoute.registers (H : estRoute S u v m) (E : Finset ℕ) (d i : ℕ) : efsMeta :=
  ⟨H.h i,H.e E i,H.p i,H.b d i,H.z i,H.l i⟩

noncomputable def estRoute.cap (H : estRoute S u v m) (K i : ℕ) :=
  min (Nat.log 2 (H.F i-H.G i+1)) (K*(H.h i+H.p i+1)^2)

structure estFacts (B : Finset ℕ) (a t v g d K L Z : ℕ) (x : ℝ) (M : efsMeta) : Prop where
  low : a ≤ t
  high : t+M.l ≤ v
  fire : t < v → epfFires B x t
  hidden : (epfSupport B a t x).card ≤ M.h
  thin : efsThin (epfSupport B a t x) L g M.e
  depth : ecDepth v a - ecDepth v t ≤ M.z
  paid : ∀ m : ℕ, ((range m).filter (fun i =>
    a+2^i ≤ t+(t-a) ∧ ecAnn (insert v (epfSupport B a v x)) t i)).card ≤ M.p
  rich : efsRich (insert v (epfSupport B a v x)) a t d M.b
  cap : min (Nat.log 2 (t-a+1)) (K*(M.h+M.p+1)^2) = Z

lemma est_facts (hi : i < m) (hc : R.clean E g L)
    (hu : R.G i = a) (he : R.registers E d i = M) (hz : R.cap K i = D) :
    estFacts B a (R.F i) v g d K L D x M := by
  subst a M D
  have hh := R.low i hi
  have hv := R.last hi
  have hs : insert v (epfSupport B (R.G i) v x) ⊆ insert v (epfSupport B u v x) :=
    insert_subset_insert v (filter_subset_filter _ (Ico_subset_Ico (R.first i) le_rfl))
  have he := est_support B x (R.first i) hv
  refine ⟨hh,?_,?_,?_,?_,le_rfl,est_p (R.fire _ hi) hh hv hs,
    est_b (R.fire _ hi) hh hv hs d,rfl⟩
  · change R.F i + (R.G (i+1)-R.F i) ≤ v
    rw [Nat.add_sub_of_le (R.high i hi)]
    exact R.end_le hi
  · intro ht
    exact (mem_filter.mp ((mem_insert.mp (R.fire i hi)).resolve_left ht.ne)).2
  · rw [he];exact le_rfl
  · rw [he];exact hc i hi

lemma est_end (H : estRoute S u v m) (hi : i < m) (he : H.registers E d i = M) :
    H.G (i+1) = H.F i + M.l := by
  subst M
  exact (Nat.add_sub_of_le (H.high i hi)).symm

end EPStageFacts

section EPStageMatch
open Finset Filter
open scoped Classical

abbrev estBundle (B : Finset ℕ) (u v m : ℕ) :=
  ∀ x : ℝ, estRoute (epfSupport B u v x) u v m

structure estMatch {B : Finset ℕ} {u v m : ℕ} (R : estBundle B u v m)
    (A₀ : ℝ → Finset ℕ) (g d L K J : ℕ) (X : Finset ℝ) (M : ℕ → efsMeta) (Z : ℕ → ℕ)
    (P : Finset (ℕ × ℕ × ℕ)) : Prop where
  clean : ∀ x∈X, (R x).clean (A₀ x) g L
  same : ∀ x∈X, ∀ i < m, (R x).registers (A₀ x) d i = M i ∧ (R x).cap K i = Z i
  mark : ∀ x∈X, efqRoute m J (R x).G (epfSupport B u v x) P
  large : 16 ≤ K
  quota : 2^J ≤ K

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {J : ℕ} {P : Finset (ℕ × ℕ × ℕ)} {A₀ : ℝ → Finset ℕ}
    {M : ℕ → efsMeta} {Z : ℕ → ℕ} {R : estBundle B u v m}

lemma estMatch.stage (H : estMatch R A₀ g d L K J X M Z P) (hy : Y ⊆ X)
    (hi : i < m) (ha : ∀ x∈Y, (R x).G i = a)
    (he : ∀ x∈Y, ∀ y∈Y, ∀ l ≤ i, (R x).G l = (R y).G l) :
    efsStage B a v g d K L Y (fun x => (R x).F i) (M i) := by
  have hh (x) (hx : x ∈ Y) :=
    est_facts hi (H.clean _ (hy hx)) (ha _ hx) (H.same _ (hy hx) i hi).1
      (H.same _ (hy hx) i hi).2
  refine ⟨fun x h => ⟨(hh x h).low,(hh x h).high⟩,fun x h => (hh x h).fire,
    fun x h => (hh x h).hidden,fun x h => (hh x h).thin,fun x h => (hh x h).depth,
    fun x h => (hh x h).paid,fun x h => (hh x h).rich,
    fun x hx y hy => (hh x hx).cap.trans (hh y hy).cap.symm,?_⟩
  intro x hx y hz j hj hr
  have hc : K*((M i).h+1)^2 ≤ 2^j := le_trans
    (Nat.mul_le_mul_left K (Nat.pow_le_pow_left (by omega) 2)) hj
  have ht := (hh y hz).hidden
  rw [← ha _ hx] at ht hr ⊢
  exact (H.mark _ (hy hx)).quota (H.mark _ (hy hz)) (R x).mono hi (he _ hx _ hz)
    ((R x).first i) ((R y).last hi) ht H.large H.quota hc hr

noncomputable def estPrice (ε C : ℝ) (q K : ℕ) (M : efsMeta) :=
  ε*2^q*(M.h+M.p+M.b:ℝ) + C*2^q*M.e + C*(q+1)*M.l + K*(M.z+1:ℝ)

def estRule (B : Finset ℕ) (ε C : ℝ) (q g d L K : ℕ) :=
  ∀ u v : ℕ, ∀ X : Finset ℝ, ∀ t : ℝ → ℕ, ∀ M : efsMeta,
    efsStage B u v g d K L X t M →
    ∃ H : ℝ, H ≤ estPrice ε C q K M ∧
      efaCover B (2^q) u X t H ∧
      ∀ j ∈ X.image t, efaAppend B (2^q) u (j+M.l) (X.filter (fun x => t x = j)) H

end EPStageMatch

section EPStagePath
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {J : ℕ} {P : Finset (ℕ × ℕ × ℕ)} {A₀ : ℝ → Finset ℕ}
    {M : ℕ → efsMeta} {Z : ℕ → ℕ} {R : estBundle B u v m}

lemma estMatch.pathStep (H : estMatch R A₀ g d L K J X M Z P) (hr : estRule B ε C q g d L K)
    (hy : Y ⊆ X) (hn : Y.Nonempty) (hi : i+n=m) (ha : ∀ x∈Y, (R x).G i = a)
    (he : ∀ x∈Y, ∀ y∈Y, ∀ l ≤ i, (R x).G l = (R y).G l)
    (hw : ∑ l ∈ range m, estPrice ε C q K (M l) ≤
      (∑ l ∈ range i, estPrice ε C q K (M l)) + A) :
    efaPath B v (2^q) n a Y A := by
  induction n generalizing i a Y A with
  | zero =>
    rw [add_zero] at hi
    subst i
    obtain ⟨x,hx⟩ := hn
    rw [efaPath]
    exact ⟨(ha x hx).symm.trans (R x).tail,by linarith only [hw]⟩
  | succ n ih =>
    have hi' : i < m := by omega
    let t (x : ℝ) := (R x).F i
    obtain ⟨D,hD,hc,hd⟩ := hr a v Y t (M i) (H.stage hy hi' ha he)
    rw [efaPath]
    refine ⟨t,fun j => j+(M i).l,D,fun _ => A-D,hc,fun j hj => ?_⟩
    refine ⟨by linarith,hd _ hj,?_⟩
    have hh (x : ℝ) (hx : x ∈ Y.filter (fun x => t x = j)) :
        (R x).G (i+1) = j+(M i).l := by
      obtain ⟨hx',ht⟩ := mem_filter.mp hx
      rw [est_end (R x) hi' (H.same _ (hy hx') i hi').1]
      exact congrArg (fun z => z+(M i).l) ht
    apply ih (i:=i+1) ((filter_subset _ _).trans hy) _ (by omega) hh
    · intro x hx y hz r h
      by_cases h' : r ≤ i
      · exact he _ (mem_filter.mp hx).1 _ (mem_filter.mp hz).1 r h'
      rw [show r = i+1 by omega,hh _ hx,hh _ hz]
    · rw [sum_range_succ]
      linarith only [hw,hD]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩

lemma estMatch.path (H : estMatch R A₀ g d L K J X M Z P) (hr : estRule B ε C q g d L K)
    (hn : X.Nonempty) (hw : (∑ l ∈ range m, estPrice ε C q K (M l)) ≤ A) :
    efaPath B v (2^q) m u X A := by
  apply H.pathStep hr (Subset.refl _) hn (i:=0) (zero_add _) (fun x _ => (R x).head)
  · intro x _ y _ l hl
    rw [show l = 0 by omega,(R x).head,(R y).head]
  simpa using hw

end EPStagePath

section EPStageTotal
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

noncomputable def estMass (M : efsMeta) :=
  (M.h:ℝ)+M.e+M.p+M.b+M.z+M.l

structure estTotal (M : ℕ → efsMeta) (m u v k a : ℕ) (e : ℕ) : Prop where
  basic : (∑ i∈range m, ((M i).h+(M i).p+(M i).b:ℝ)) ≤ 50*k
  exceptions : (∑ i∈range m, ((M i).e:ℝ)) ≤ e
  lengths : (∑ i∈range m, ((M i).l:ℝ)) ≤ (a:ℝ)*k
  depths : (∑ i∈range m, ((M i).z:ℝ)) ≤ 4*epfLL (v-u)

lemma est_total (R : estRoute S u v m) (hk : S.card ≤ k) (hm : m ≤ k) (hk' : 1 ≤ k)
    (hl : (∑ i∈range m, R.l i) ≤ a*k) (E : Finset ℕ) (d : ℕ) :
    estTotal (R.registers E d) m u v k a E.card := by
  constructor
  · simp only [estRoute.registers,sum_add_distrib,←Nat.cast_sum]
    have hh := R.hsum
    have hp := R.psum
    have hb := R.bsum d
    exact_mod_cast (show (∑ i∈range m,R.h i) + (∑ i∈range m,R.p i) + (∑ i∈range m,R.b d i)
      ≤ 50*k by omega)
  · exact_mod_cast R.esum E
  · exact_mod_cast hl
  · refine le_trans ?_ (ecDepth_real u v)
    exact_mod_cast R.zsum

variable {M : ℕ → efsMeta} {e : ℕ}

lemma estTotal.mass (H : estTotal M m u v k a e) (hk : epfLL (v-u) ≤ (k:ℝ)) (he : e ≤ k) :
    (∑ i ∈ range m, estMass (M i)) ≤ ((a:ℝ)+100)*k := by
  have hh := H.basic
  simp only [estMass,sum_add_distrib] at hh ⊢
  linarith only [hh,H.exceptions,H.lengths,H.depths,hk,
    show (e:ℝ) ≤ k by exact_mod_cast he,Nat.cast_nonneg (α:=ℝ) k]

lemma estTotal.price (H : estTotal M m u v k a e) (hδ : 0 < δ) (hc : 1 ≤ C)
    (hq : C*((q:ℝ)+1)*a ≤ δ*2^q) (he : C*e ≤ δ*k)
    (hm : (K:ℝ)*(4*epfLL (v-u)+m) ≤ δ*k) :
    (∑ i ∈ range m, estPrice δ C q K (M i)) ≤ (53*δ)*(2:ℝ)^q*k := by
  have ha := mul_le_mul_of_nonneg_left H.basic (by positivity : 0 ≤ δ*2^q)
  have hb := mul_le_mul_of_nonneg_left H.exceptions (by positivity : 0 ≤ C*2^q)
  have hd := mul_le_mul_of_nonneg_left H.lengths (by positivity : 0 ≤ C*((q:ℝ)+1))
  have hz := mul_le_mul_of_nonneg_left H.depths (Nat.cast_nonneg (α:=ℝ) K)
  have hp := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (2:ℝ)^q)
  have hu := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℝ) k)
  have hh := le_mul_of_one_le_right (by positivity : 0 ≤ δ*k) (one_le_pow₀ (n:=q) (one_le_two : (1:ℝ) ≤ 2))
  simp only [estPrice,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at ha ⊢
  linarith only [ha,hb,hd,hz,hp,hu,hh,hm]

end EPStageTotal

section EPStagePick
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

lemma est_pick {α β : Type} [DecidableEq β] {S : Finset α} (hs : S.Nonempty)
    (f : α → β) (h : ((S.image f).card:ℝ) ≤ Real.exp A) :
    ∃ a∈S, ∃ T : Finset α, T ⊆ S ∧ T.Nonempty ∧ (∀ b∈T, f b = f a) ∧
      (S.card:ℝ) ≤ T.card*Real.exp A := by
  let w (j) := (S.filter (fun x => f x = j)).card
  obtain ⟨j,hj,hmax⟩ := exists_max_image (S.image f) w (hs.image f)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
  refine ⟨a,ha,_,filter_subset (fun x => f x = f a) S,⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩,
    fun _ h => (mem_filter.mp h).2,?_⟩
  have he : (∑ j∈S.image f,(w j:ℝ)) = S.card := by
    simpa [w] using sum_fiberwise_of_maps_to
      (show ∀ x∈S,f x ∈ S.image f from fun x hx => mem_image_of_mem _ hx) (fun _ => (1:ℝ))
  rw [←he]
  refine le_trans (sum_le_sum fun i hi => Nat.cast_le.mpr (hmax i hi)) ?_
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

lemma est_picks {α β : Type} [DecidableEq β] {S : Finset α} (hs : S.Nonempty)
    (f : α → ℕ) (g : α → β) (h : ((S.image f).card:ℝ) ≤ Real.exp A)
    (h' : ((S.image g).card:ℝ) ≤ Real.exp C) :
    ∃ a∈S, ∃ T : Finset α, T ⊆ S ∧ T.Nonempty ∧ (∀ b∈T, f b = f a ∧ g b = g a) ∧
      (S.card:ℝ) ≤ T.card*Real.exp (A+C) := by
  have he : (S.image (fun x => (f x,g x))) ⊆ (S.image f ×ˢ S.image g) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem f hx,mem_image_of_mem g hx⟩
  have hh : ((S.image (fun x => (f x,g x))).card:ℝ) ≤ Real.exp (A+C) := by
    apply (Nat.cast_le.mpr (card_le_card he)).trans
    rw [card_product,Nat.cast_mul,Real.exp_add]
    exact mul_le_mul h h' (Nat.cast_nonneg _) (Real.exp_pos _).le
  obtain ⟨a,ha,T,hT,ht,hb,hc⟩ := est_pick hs _ hh
  exact ⟨a,ha,T,hT,ht,fun b h => Prod.mk.inj (hb _ h),hc⟩

def estRegisters (δ : ℝ) (K : ℕ) (D : ℝ) :=
  ∀ (m : ℕ) (X : Finset ℝ) (M : ℝ → ℕ → efsMeta)
    (F : ℝ → ℕ → ℕ) (A : ℝ),
    (∀ x∈X, (∑ i∈range m, estMass (M x i)) ≤ A) →
    (∀ x∈X, ∀ i < m, F x i ≤ K*((M x i).h+(M x i).p+1)^2) →
    ∃ tag : ℝ → ℕ, ((X.image tag).card:ℝ) ≤ Real.exp (D*m + δ*A) ∧
      ∀ x∈X, ∀ y∈X, tag x = tag y → ∀ i < m, M x i = M y i ∧ F x i = F y i

def estMarks (δ : ℝ) (J : ℕ) :=
  ∀ m v k : ℕ, ((efqPlan m v k δ).card:ℝ) ≤ Real.exp (m+δ*k) ∧
    ∀ S : Finset ℕ, S ⊆ range v → S.card ≤ k → ∀ f : ℕ → ℕ,
      ∃ P ∈ efqPlan m v k δ, efqRoute m J f S P

end EPStagePick

section EPStageBook
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {J : ℕ} {P : Finset (ℕ × ℕ × ℕ)} {A₀ : ℝ → Finset ℕ}
    {M : ℕ → efsMeta} {Z : ℕ → ℕ} {R : estBundle B u v m}

variable {D : ℝ}

lemma est_book (hX : X.Nonempty) (hx : ∀ x∈X, (epfSupport B u v x).card ≤ k)
    (hc : ∀ x∈X, (R x).clean (A₀ x) g L) (hd : 16 ≤ K) (hj : 2^J ≤ K)
    (hh : estMarks δ J) (hr : estRegisters η K D)
    (hm : ∀ x∈X, (∑ i∈range m,estMass ((R x).registers (A₀ x) d i)) ≤ A) :
    ∃ x∈X, ∃ Y : Finset ℝ, Y ⊆ X ∧ Y.Nonempty ∧
      (X.card:ℝ) ≤ Y.card*Real.exp (D*m + η*A + (m+δ*k)) ∧
      ∃ P, estMatch R A₀ g d L K J Y ((R x).registers (A₀ x) d) ((R x).cap K) P := by
  let U (x : ℝ) := (R x).registers (A₀ x) d
  let F (x : ℝ) := (R x).cap K
  obtain ⟨tag,h₁,h₂⟩ := hr m X U F A hm (fun x _ i _ => min_le_right _ _)
  have he (x : ℝ) (hz : x ∈ X) :
      ∃ P ∈ efqPlan m v k δ, efqRoute m J (R x).G (epfSupport B u v x) P := by
    refine (hh m v k).2 _ ?_ (hx _ hz) _
    intro i hi
    exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hi).1).2
  choose! T hT hT' using he
  have ht : ((X.image T).card:ℝ) ≤ Real.exp (m+δ*k) := by
    apply le_trans _ (hh m v k).1
    apply Nat.cast_le.mpr
    apply card_le_card
    exact image_subset_iff.mpr hT
  obtain ⟨x,hx,Y,hY,hy,hs,hc'⟩ := est_picks hX tag T h₁ ht
  refine ⟨x,hx,Y,hY,hy,hc',T x,fun y h => hc y (hY h),
    fun y h => h₂ y (hY h) x hx (hs y h).1,fun y h => ?_,hd,hj⟩
  rw [← (hs y h).2]
  exact hT' _ (hY h)

structure estBudget (δ C D : ℝ) (q K k u v a m : ℕ) : Prop where
  positive : 0 < δ
  base : 1 ≤ C
  dense : C*((q:ℝ)+1)*a ≤ δ*2^q
  slots : m ≤ k
  debt : (K:ℝ)*(4*epfLL (v-u)+m) ≤ δ*k
  incurs : (D+1)*m ≤ δ*k
  first : 1 ≤ k
  span : epfLL (v-u) ≤ (k:ℝ)

lemma est_packed (hX : X.Nonempty) (hx : ∀ x∈X, (epfSupport B u v x).card ≤ k)
    (hc : ∀ x∈X, (R x).clean (A₀ x) g L) (hd : 16 ≤ K) (hj : 2^J ≤ K)
    (hh : estMarks δ J) (hr : estRegisters (δ/((a:ℝ)+100)) K D)
    (ht : ∀ x∈X, estTotal ((R x).registers (A₀ x) d) m u v k a (A₀ x).card)
    (he : ∀ x∈X, (A₀ x).card ≤ k ∧ C*(A₀ x).card ≤ δ*k)
    (hb : estBudget δ C D q K k u v a m) (hs : estRule B δ C q g d L K) :
    ∃ Y : Finset ℝ, Y ⊆ X ∧ (X.card:ℝ) ≤ Y.card*Real.exp (3*δ*k) ∧
      efaPath B v (2^q) m u Y (53*δ*(2:ℝ)^q*k) := by
  obtain ⟨x,hx,Y,hY,hy,hz,P,hP⟩ := est_book hX hx hc hd hj hh hr
    (fun x h => (ht x h).mass hb.span (he x h).1)
  have hp := (ht x hx).price hb.positive hb.base hb.dense (he x hx).2 hb.debt
  refine ⟨Y,hY,hz.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (Nat.cast_nonneg _)),hP.path hs hy hp⟩
  rw [←mul_assoc (δ/_) _ _,div_mul_cancel₀ _ (by positivity)]
  linarith only [hb.incurs]

end EPStageBook

section EPStageAssemble
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {J : ℕ} {D : ℝ}

lemma est_dummy (S : Finset ℕ) (hu : u ≤ v) (hm : 1 ≤ m) : Nonempty (estRoute S u v m) := by
  let G (i : ℕ) := if i=0 then u else v
  refine ⟨G,fun _ => v,by simp [G],by simp [G,show m ≠ 0 by omega],?_,?_,?_,?_⟩
  · intro i j h
    unfold G
    split_ifs <;> omega
  · intro i _
    unfold G
    split <;> omega
  · simp [G]
  · simp

noncomputable def estDiff (B : Finset ℕ) (u v a W b L : ℕ) (x : ℝ) :=
  estHot (epfSupport B u v x) b L \ estHot (epfSupport B u v x) a W

lemma est_assemble (hX : X.Nonempty) (hx : ∀ x∈X, (epfSupport B u v x).card ≤ k)
    (hu : u ≤ v) (hw : 1 ≤ W) (hg : g ≤ b) (hd : 16 ≤ K) (hj : 2^J ≤ K)
    (hh : estMarks δ J) (hr : estRegisters (δ/((a:ℝ)+100)) K D)
    (he : ∀ x∈X, C*(estDiff B u v a W b L x).card ≤ δ*k)
    (hb : estBudget δ C D q K k u v a (estSteps a k W)) (hs : estRule B δ C q g d L K) :
    ∃ Y : Finset ℝ, Y ⊆ X ∧ (X.card:ℝ) ≤ Y.card*Real.exp (3*δ*k) ∧
      ∃ m : ℕ, efaPath B v (2^q) m u Y (53*δ*(2:ℝ)^q*k) := by
  let m := estSteps a k W
  let E := estDiff B u v a W b L
  have ht (x : ℝ) : ∃ R : estRoute (epfSupport B u v x) u v m,
      x ∈ X → R.clean (E x) g L ∧ ∑ i ∈ range m, R.l i ≤ a*k := by
    by_cases h : x ∈ X
    · obtain ⟨R,hR⟩ := est_build (u:=u) (v:=v) (filter_subset _ _) hw hu (hx _ h) hg a L
      exact ⟨R,fun _ => hR⟩
    obtain ⟨R⟩ := est_dummy (epfSupport B u v x) hu (show 1 ≤ m from Nat.succ_pos _)
    exact ⟨R,fun ht => (h ht).elim⟩
  choose R hR using ht
  have hz (x : ℝ) (h : x ∈ X) : (E x).card ≤ k := by
    apply le_trans _ (hx _ h)
    exact card_le_card (sdiff_subset.trans (filter_subset _ _))
  obtain ⟨Y,hY,hy,hp⟩ := est_packed (R:=R) (A₀:=E) hX hx (fun x h => (hR x h).1)
    hd hj hh hr (fun x h => est_total (R x) (hx x h) hb.slots hb.first (hR x h).2 (E x) d)
    (fun x h => ⟨hz x h,he x h⟩) hb hs
  exact ⟨Y,hY,hy,m,hp⟩

end EPStageAssemble

section EPStageSize
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {D : ℝ} {N : ℕ}

lemma est_order (hδ : 0 < δ) (C : ℝ) (a : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ C*((q:ℝ)+1)*a ≤ δ*2^q := by
  have hh (i : ℕ) := tendsto_pow_const_div_const_pow_of_one_lt i (one_lt_two : (1:ℝ)<2)
  have he := ((hh 1).add (hh 0)).const_mul (C*a)
  simp only [zero_add,mul_zero,pow_one,pow_zero,←add_div] at he
  obtain ⟨q,hq,h⟩ := ((eventually_ge_atTop (1:ℕ)).and (he.eventually (gt_mem_nhds hδ))).exists
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)] at h
  exact ⟨q,hq,by linarith only [h]⟩

lemma est_steps (ha : 1 ≤ a) (hw : N*a ≤ W) (hk : N ≤ k) :
    N * estSteps a k W ≤ 2*k := by
  have he := (Nat.mul_le_mul_right (a*k/W) hw).trans (Nat.mul_div_le (a*k) W)
  rw [Nat.mul_comm N a,Nat.mul_assoc] at he
  have ht := Nat.le_of_mul_le_mul_left he ha
  rw [estSteps,Nat.mul_add,Nat.mul_one]
  omega

lemma est_cuts (hδ : 0 < δ) (hD : 1 ≤ D) (K : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ 6*(K:ℝ) ≤ δ*N ∧ 2*(D+1) ≤ δ*N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 ((6*(K:ℝ)+2*(D+1))/δ))
  obtain ⟨hn,hs⟩ := max_lt_iff.mp hN
  rw [div_lt_iff₀ hδ] at hs
  exact ⟨N,by exact_mod_cast hn.le,by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) K]⟩

lemma est_budget (ha : 1 ≤ a) (hδ : 0 < δ) (hc : 1 ≤ C) (hD : 1 ≤ D)
    (hq : C*((q:ℝ)+1)*a ≤ δ*2^q) (hn : 2 ≤ N) (hs : 6*(K:ℝ) ≤ δ*N)
    (hr : 2*(D+1) ≤ δ*N) (hw : N*a ≤ W) (hk : (N:ℝ)*epfLL (v-u) ≤ k) :
    1 ≤ δ*k ∧ estBudget δ C D q K k u v a (estSteps a k W) := by
  have hL := ecLL_one (v-u)
  have hn' : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hl : N ≤ k := by exact_mod_cast (le_mul_of_one_le_right (by positivity) hL).trans hk
  have hp := est_steps ha hw hl
  have hp' : (N:ℝ)*estSteps a k W ≤ 2*k := by exact_mod_cast hp
  have hf : 0 < (N:ℝ) := zero_lt_one.trans_le hn'
  refine ⟨le_trans (by linarith : 1 ≤ δ*N) (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hl) hδ.le),hδ,hc,hq,?_,?_,?_,by omega,?_⟩
  · have := (Nat.mul_le_mul_right _ hn).trans hp
    omega
  · apply le_of_mul_le_mul_left _ hf
    linarith only [mul_le_mul_of_nonneg_left hp' (Nat.cast_nonneg (α:=ℝ) K),
      mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) K),
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) k)]
  · apply le_of_mul_le_mul_left _ hf
    linarith only [mul_le_mul_of_nonneg_left hp' (show 0 ≤ D+1 by linarith),
      mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α:=ℝ) k)]
  · exact (le_mul_of_one_le_left (by linarith) hn').trans hk

end EPStageSize

section EPStageLevel
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

noncomputable def estLevel (B : Finset ℕ) (u v a W : ℕ) (X : Finset ℝ) :=
  ∑ x ∈ X, ((estHot (epfSupport B u v x) a W).card:ℝ)

noncomputable def estGroup (B : Finset ℕ) (u v a W b L k : ℕ) (C δ : ℝ) (X : Finset ℝ) :=
  X.filter (fun x => C*(estDiff B u v a W b L x).card ≤ δ*k)

lemma est_level_le (h : ∀ x∈X, (epfSupport B u v x).card ≤ k) (a W : ℕ) :
    estLevel B u v a W X ≤ k*(X.card:ℝ) := by
  rw [estLevel,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans (h _ hx))

lemma est_level_nn (B : Finset ℕ) (u v a W : ℕ) (X : Finset ℝ) :
    0 ≤ estLevel B u v a W X :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma est_level (ha : a ≤ b) (hw : L ≤ W) (B : Finset ℕ) (u v : ℕ) (X : Finset ℝ) :
    (∑ x∈X, ((estDiff B u v a W b L x).card:ℝ)) + estLevel B u v a W X =
      estLevel B u v b L X := by
  rw [estLevel,estLevel,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [estDiff,←Nat.cast_add,card_sdiff_add_card_eq_card (est_hot_mono _ ha hw)]

lemma est_small (ha : a ≤ b) (hw : L ≤ W) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hg : 2*(estGroup B u v a W b L k C δ X).card < X.card) :
    C*estLevel B u v a W X + δ*k*X.card/2 ≤ C*estLevel B u v b L X := by
  have hh (x : ℝ) (_hx : x∈X) :
      δ*k ≤ C*(estDiff B u v a W b L x).card +
        (if C*(estDiff B u v a W b L x).card ≤ δ*k then δ*k else 0) := by
    split
    · exact le_add_of_nonneg_left (by positivity)
    rename_i h
    simpa using (not_le.mp h).le
  have h := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul] at h
  have he : 2*((estGroup B u v a W b L k C δ X).card:ℝ) ≤ X.card := by exact_mod_cast hg.le
  have he' := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ δ*k)
  rw [← est_level ha hw]
  unfold estGroup at he'
  linarith only [h,he']

def estDebt (B : Finset ℕ) (u v k a W n : ℕ) (C δ : ℝ) (X : Finset ℝ) :=
  C*estLevel B u v a W X + n*(δ*k*X.card/2) ≤ C*k*X.card

lemma est_debt (ha : a ≤ b) (hw : L ≤ W) (hC : 1 ≤ C) (hδ : 0 < δ)
    (hg : 2*(estGroup B u v a W b L k C δ X).card < X.card)
    (ht : estDebt B u v k b L n C δ X) : estDebt B u v k a W (n+1) C δ X := by
  unfold estDebt at *
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [ht,est_small ha hw hC hδ hg]

end EPStageLevel

section EPStageWin
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

variable {Q J N : ℕ} {D : ℝ}

def estWin (B : Finset ℕ) (u v k Q : ℕ) (δ : ℝ) (X : Finset ℝ) :=
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧ ∃ Y : Finset ℝ, Y ⊆ X ∧ (X.card:ℝ) ≤ Y.card*Real.exp (53*δ*k) ∧
    ∃ m : ℕ, efaPath B v (2^q) m u Y (53*δ*(2:ℝ)^q*k)

lemma estWin.mono (h : estWin B u v k q δ X) (hq : q ≤ Q) : estWin B u v k Q δ X := by
  obtain ⟨i,hi,hi',he⟩ := h
  exact ⟨i,hi,hi'.trans hq,he⟩

lemma est_double {S : Finset ℝ} (h : X.card ≤ 2*S.card) (hg : (S.card:ℝ) ≤ Y.card*Real.exp (3*δ*k))
    (hk : 1 ≤ δ*k) : (X.card:ℝ) ≤ Y.card*Real.exp (53*δ*k) := by
  have hh : (2:ℝ) ≤ Real.exp (50*δ*k) := by linarith [Real.add_one_le_exp (50*δ*k)]
  apply le_trans (b:=(S.card:ℝ)*2) (by rw [mul_comm]; exact_mod_cast h)
  apply (mul_le_mul hg hh (by norm_num) (by positivity)).trans_eq
  rw [mul_assoc,←Real.exp_add]
  ring_nf

lemma est_win (hX : X.Nonempty) (hx : ∀ x∈X, (epfSupport B u v x).card ≤ k)
    (hu : u ≤ v) (hw : 1 ≤ W) (hg : g ≤ b) (hd : 16 ≤ K) (hj : 2^J ≤ K)
    (hh : estMarks δ J) (hr : estRegisters (δ/((a:ℝ)+100)) K D)
    (he : X.card ≤ 2*(estGroup B u v a W b L k C δ X).card)
    (hk : 1 ≤ δ*k) (hb : estBudget δ C D q K k u v a (estSteps a k W))
    (hs : estRule B δ C q g d L K) (hq : 1 ≤ q) :
    estWin B u v k q δ X := by
  let T := estGroup B u v a W b L k C δ X
  have hn : T.Nonempty := by
    apply card_pos.mp
    have := card_pos.mpr hX
    change X.card ≤ 2*T.card at he
    omega
  have hT : T ⊆ X := filter_subset _ _
  obtain ⟨Y,hY,hy,hp⟩ := est_assemble hn (fun x h => hx x (hT h)) hu hw hg hd hj
    hh hr (b:=b) (fun x h => (mem_filter.mp h).2) hb hs
  exact ⟨q,hq,le_rfl,Y,hY.trans hT,est_double he hy hk,hp⟩

def estMany (B : Finset ℕ) (δ C : ℝ) (d : ℕ) :=
  ∀ q : ℕ, 1 ≤ q → ∃ g : ℕ, 1 ≤ g ∧
    ∀ L K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ estRule B δ C q g d L K

def estRun (B : Finset ℕ) (δ C : ℝ) (n a : ℕ) :=
  ∃ (W Q : ℕ) (D : ℝ), 1 ≤ W ∧ 1 ≤ D ∧
    ∀ u v k : ℕ, u ≤ v → D*epfLL (v-u) ≤ (k:ℝ) →
    ∀ X : Finset ℝ, X.Nonempty → (∀ x∈X, (epfSupport B u v x).card ≤ k) →
      estWin B u v k Q δ X ∨ estDebt B u v k a W n C δ X

end EPStageWin

section EPStageRun
open Finset Filter
open scoped Classical

variable {S T E B U V : Finset ℕ} {u v t j i k m n l r a b c g d L K W q : ℕ}
    {X Y : Finset ℝ} {x y A C δ ε η : ℝ}

lemma est_run (hδ : 0 < δ) (hC : 1 ≤ C) (hH : estMany B δ C d)
    (ht : ∀ {η : ℝ}, 0 < η → ∀ K : ℕ, efqMeta η K) (n : ℕ) (ha : 1 ≤ a) :
    estRun B δ C n a := by
  induction n generalizing a with
  | zero =>
    refine ⟨1,1,1,le_rfl,le_rfl,fun u v k _ _ X _ hx => .inr ?_⟩
    rw [estDebt,Nat.cast_zero,zero_mul,add_zero,mul_assoc]
    exact mul_le_mul_of_nonneg_left (est_level_le hx a 1) (by linarith)
  | succ n ih =>
    obtain ⟨q,hq,hq'⟩ := est_order hδ C a
    obtain ⟨g,_hg,hg'⟩ := hH q hq
    let b := max a g
    obtain ⟨L,Q,D₀,hL,hD₀,hP⟩ := ih (ha.trans (show a ≤ b from le_max_left _ _))
    obtain ⟨J,_hJ,hJ'⟩ := efq_lists hδ
    obtain ⟨K,hK,hs⟩ := hg' L (max 16 (2^J))
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hK
    obtain ⟨D,hD,hr⟩ := ht (by positivity : 0 < δ/((a:ℝ)+100)) K
    obtain ⟨N,hN,h₃,h₄⟩ := est_cuts hδ hD K
    let W := max L (N*a)
    have hw : L ≤ W := le_max_left _ _
    have hw' : N*a ≤ W := le_max_right _ _
    refine ⟨W,max q Q,max D₀ N,hL.trans hw,hD₀.trans (le_max_left _ _),?_⟩
    intro u v k hu hk X hX hx
    have hl := zero_le_one.trans (ecLL_one (v-u))
    have h₅ := (mul_le_mul_of_nonneg_right (le_max_left D₀ (N:ℝ)) hl).trans hk
    have h₆ := (mul_le_mul_of_nonneg_right (le_max_right D₀ (N:ℝ)) hl).trans hk
    rcases hP u v k hu h₅ X hX hx with hp|hp
    · exact .inl (hp.mono (le_max_right _ _))
    by_cases he : X.card ≤ 2*(estGroup B u v a W b L k C δ X).card
    · obtain ⟨h₇,h₈⟩ := est_budget ha hδ hC hD hq' hN h₃ h₄ hw' h₆
      exact .inl ((est_win hX hx hu (hL.trans hw) (le_max_right a g) h₁ h₂
        hJ' hr he h₇ h₈ hs hq).mono (le_max_left _ _))
    exact .inr (est_debt (le_max_left a g) hw hC hδ (not_le.mp he) hp)

lemma est_no_debt (hC : 1 ≤ C) (hn : 2*C < n*δ) (hk : 0 < k) (hx : X.Nonempty) :
    ¬ estDebt B u v k a W n C δ X := by
  intro hh
  have ht := mul_lt_mul_of_pos_right hn
    (by have := card_pos.mpr hx; positivity : 0 < (k:ℝ)*X.card)
  have he := mul_nonneg (by linarith : 0 ≤ C) (est_level_nn B u v a W X)
  unfold estDebt at hh
  linarith only [ht,he,hh]

theorem est_setup (hs : efsStages B)
    (ht : ∀ {η : ℝ}, 0 < η → ∀ K : ℕ, efqMeta η K) : efaSetup B := by
  intro ε A he _hA
  let δ := ε/53
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨d,_hd,C,hC,hH⟩ := hs δ hd
  obtain ⟨n,hn⟩ := exists_nat_gt (2*C/δ)
  rw [div_lt_iff₀ hd] at hn
  obtain ⟨W,Q,D,_hw,hD,hh⟩ := est_run (B:=B) (d:=d) hd hC hH ht n (a:=1) le_rfl
  refine ⟨D,hD,Q,fun u v k hu hk X hx hy => ?_⟩
  have hp : (1:ℝ) ≤ k := (one_le_mul_of_one_le_of_one_le hD (ecLL_one (v-u))).trans hk
  have hl : 0 < k := by exact_mod_cast hp
  have hw := (hh u v k hu hk X hx (fun x h => (hy x h).2)).resolve_right
    (est_no_debt hC hn hl hx)
  unfold estWin at hw
  rwa [show 53*δ = ε by unfold δ; ring] at hw

end EPStageRun

section EPStageClose
open Finset Filter
open scoped Pointwise

theorem est_clock {B : Finset ℕ} {p : ℕ → ℕ → ℝ} (hb : epfModel B p)
    (hs : efsStages B) : epfClockCover B :=
  efEnergy.clock hb.radix (efa_energy hb (est_setup hs efq_meta))

theorem ep_suffices_stages
    (hc : ∀ {B : Finset ℕ} {p : ℕ → ℕ → ℝ}, epfModel B p → efsStages B)
    (k : ℕ) (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k :=
  ep_suffices_cover (fun hb => est_clock hb (hc hb)) k D hd hs hg

end EPStageClose

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

def emStep (F : ℕ → ℕ → ℤ) (b t : ℕ) :=
  F b (epfQIdx b (t+1)) - (b:ℤ)^(epfQIdx b (t+1) - epfQIdx b t)*F b (epfQIdx b t)

noncomputable def emErr (F : ℕ → ℕ → ℤ) (x : ℝ) (b t : ℕ) :=
  |epfQ b t*x - F b (epfQIdx b t)|

noncomputable def emNear (x : ℝ) (b n : ℕ) := epfRound ((b:ℝ)^n*x)

lemma emErr_near (x : ℝ) (b t : ℕ) : emErr (emNear x) x b t ≤ 1/2 := by
  rw [emErr,emNear,epfQ_real]
  exact epfRound_err _

lemma emIdx (hb : 2 ≤ b) (h : epfTime b n = t) :
    epfQIdx b t = n ∧ epfQIdx b (t+1) = n+1 := by
  subst t
  refine ⟨epfQIdx_time hb n,?_⟩
  have hh := epfQIdx_succ hb (epfTime b n)
  have : n < epfQIdx b (epfTime b n+1) := (epfTime_lt_QIdx hb).mpr (Nat.lt_succ_self _)
  rw [epfQIdx_time hb] at hh
  omega

lemma emIdx' (hb : 2 ≤ b) (h : epfQIdx b (t+1) = epfQIdx b t + 1) :
    epfTime b (epfQIdx b t) = t := by
  have h₁ := (epfQIdx_le_time hb).mp (le_refl (epfQIdx b t))
  have h₂ := (epfTime_lt_QIdx hb).mp (by omega : epfQIdx b t < epfQIdx b (t+1))
  omega

lemma emStep_near (hb : 2 ≤ b) (h : epfTime b n = t) :
    emStep (emNear x) b t = epfDigit b n x := by
  obtain ⟨h₁,h₂⟩ := emIdx hb h
  simp [emStep,emNear,h₁,h₂,epfDigit]

lemma emStep_idle (F : ℕ → ℕ → ℤ) (h : epfQIdx b (t+1) = epfQIdx b t) :
    emStep F b t = 0 := by simp [emStep,h]

lemma emStep_bound (hb : 2 ≤ b) (x : ℝ) (t : ℕ) : |emStep (emNear x) b t| ≤ b := by
  rcases epfQIdx_succ hb t with h|h
  · simp [emStep_idle _ h]
  rw [emStep_near hb (emIdx' hb h)]
  exact epfDigit_bound hb _ x

lemma emStep_quiet (hb : 2 ≤ b) (hB : b ∈ B) (h : ¬epfFires B x t) :
    emStep (emNear x) b t = 0 := by
  rcases epfQIdx_succ hb t with he|he
  · exact emStep_idle _ he
  rw [emStep_near hb (emIdx' hb he)]
  exact by_contra (fun hn => h ⟨b,hB,_,emIdx' hb he,hn⟩)

lemma emStep_drift (F : ℕ → ℕ → ℤ) (x : ℝ) (t : ℕ)
    (h : epfQIdx b (t+1) = epfQIdx b t + 1) :
    b * emErr F x b t ≤ emErr F x b (t+1) + |(emStep F b t:ℝ)| := by
  have he : b*((epfQ b t:ℝ)*x - F b (epfQIdx b t)) =
      (epfQ b (t+1):ℝ)*x - F b (epfQIdx b (t+1)) + emStep F b t := by
    simp only [emStep,epfQ_real,h,Nat.add_sub_cancel_left,pow_succ]
    push_cast
    ring
  unfold emErr
  rw [←Nat.abs_cast (R:=ℝ) b,←abs_mul,he]
  exact abs_add_le _ _

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emStep_fires (hb : 2 ≤ b) (h : epfTime b n = t)
    (hx : epfDigit b n x ≠ 0) (F : ℕ → ℕ → ℤ) :
    1 ≤ 2*b * emErr F x b t := by
  let R (t : ℕ) := (epfQ b t:ℝ)*x - emNear x b (epfQIdx b t)
  have he : (epfDigit b n x : ℝ) = b * R t - R (t+1) := by
    obtain ⟨h₁,h₂⟩ := emIdx hb h
    simp only [R,emNear,epfQ_real,h₁,h₂,epfDigit]
    push_cast
    ring
  have h₀ : (1:ℝ) ≤ |(epfDigit b n x:ℝ)| := by
    have := abs_pos.mpr hx
    exact_mod_cast (show (1:ℤ) ≤ |epfDigit b n x| by omega)
  rw [he] at h₀
  have h₁ := h₀.trans (abs_sub _ _)
  rw [abs_mul,Nat.abs_cast] at h₁
  have h₂ : |R (t+1)| ≤ 1/2 := emErr_near x b _
  have h₃ : |R t| ≤ emErr F x b t := by
    rw [emErr]
    simp only [R,emNear,epfQ_real]
    exact efNearest _ _
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) b)]

noncomputable def emFuel (F : ℕ → ℕ → ℤ) (x : ℝ) (b t : ℕ) :=
  emErr F x b (t+1) - emErr F x b t + |(emStep F b t:ℝ)|

lemma emFuel_step (hb : 2 ≤ b) (F : ℕ → ℕ → ℤ) (x : ℝ)
    (h : epfQIdx b (t+1) = epfQIdx b t + 1) : emErr F x b t ≤ emFuel F x b t := by
  have hp : 0 ≤ emErr F x b t := abs_nonneg _
  have he := emStep_drift F x t h
  unfold emFuel
  linarith only [he,mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ b by exact_mod_cast hb) hp]

lemma emFuel_nonneg (hb : 2 ≤ b) (F : ℕ → ℕ → ℤ) (x : ℝ) (t : ℕ) :
    0 ≤ emFuel F x b t := by
  rcases epfQIdx_succ hb t with h|h
  · simp [emFuel,emStep_idle _ h,emErr,epfQ_real,h]
  exact (abs_nonneg _).trans (emFuel_step hb F x h)

lemma emFuel_fires (hr : ∀ b ∈ B, 2 ≤ b) (hD : ∀ b ∈ B, b ≤ D)
    (F : ℕ → ℕ → ℤ) (hx : epfFires B x t) :
    1 ≤ 2*D*(∑ b ∈ B, emFuel F x b t) := by
  obtain ⟨b,hb,n,ht,hn⟩ := hx
  refine (emStep_fires (hr _ hb) ht hn F).trans (mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity))
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hD _ hb)) (by norm_num)
  exact (emFuel_step (hr _ hb) F x (by rw [(emIdx (hr _ hb) ht).1,(emIdx (hr _ hb) ht).2])).trans
    (single_le_sum (f:=fun b => emFuel F x b t)
      (fun b hb => emFuel_nonneg (hr _ hb) _ _ _) hb)

lemma emFuel_total (hu : u ≤ v) (F : ℕ → ℕ → ℤ) (x : ℝ) (b : ℕ) :
    ∑ t ∈ Ico u v, emFuel F x b t ≤
      emErr F x b v + ∑ t ∈ Ico u v, |(emStep F b t:ℝ)| := by
  induction v,hu using Nat.le_induction with
  | base => simp [emErr]
  | succ v h ih =>
    rw [sum_Ico_succ_top h,sum_Ico_succ_top h,emFuel]
    linarith only [ih]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {σ : ι → ℤ} {f g : ι → ℝ} {M : ι → Finset ℕ}

noncomputable def emRoots (σ : ι → ℤ) (f : ι → ℝ) (b n : ℕ) :=
  ∑ i, σ i * emNear (f i) b n

noncomputable def emAngle (σ : ι → ℤ) (f : ι → ℝ) :=
  ∑ i, (σ i:ℝ)*f i

lemma emRoots_step (σ : ι → ℤ) (f : ι → ℝ) (b t : ℕ) :
    emStep (emRoots σ f) b t = ∑ i, σ i * emStep (emNear (f i)) b t := by
  unfold emStep emRoots
  rw [mul_sum,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma emRoots_error (hs : ∀ i, |σ i| ≤ 1) (f : ι → ℝ) (b t : ℕ) :
    emErr (emRoots σ f) (emAngle σ f) b t ≤ Fintype.card ι := by
  rw [emErr,emRoots,emAngle,mul_sum]
  push_cast
  rw [←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : ι, (1:ℝ))
  · apply sum_le_sum
    intro i _
    rw [show (epfQ b t:ℝ)*((σ i:ℝ)*f i) - σ i*(emNear (f i) b (epfQIdx b t):ℝ) =
      σ i * ((epfQ b t:ℝ)*f i - emNear (f i) b (epfQIdx b t)) by ring,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast hs i)).trans
      ((emErr_near (f i) b t).trans (by norm_num))
  simp

lemma emRoots_charge (hs : ∀ i, |σ i| ≤ 1) (hb : 2 ≤ b) (hB : b ∈ B)
    (he : ∀ t ∈ Ico u v, emStep (emRoots σ f) b t ≠ 0 →
      ∀ i, epfFires B (f i) t → t ∈ M i) :
    ∑ t ∈ Ico u v, |(emStep (emRoots σ f) b t:ℝ)| ≤
      ∑ i, (M i).card * (b:ℝ) := by
  classical
  apply le_trans (b:=∑ t ∈ Ico u v, ∑ i, if t ∈ M i then (b:ℝ) else 0)
  · apply sum_le_sum
    intro t ht
    by_cases hz : emStep (emRoots σ f) b t = 0
    · simp only [hz,Int.cast_zero,abs_zero]
      exact sum_nonneg fun _ _ => by split <;> positivity
    rw [emRoots_step]
    push_cast
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    by_cases hm : t ∈ M i
    · rw [ite_eq_left hm]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (show |(σ i:ℝ)| ≤ 1 by exact_mod_cast hs i)).trans
          (by exact_mod_cast emStep_bound hb (f i) t)
    have hh := emStep_quiet hb hB (mt (he t ht hz i) hm)
    simp [hm,hh]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card fun _ h => (mem_filter.mp h).2)) (Nat.cast_nonneg _)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {σ : ι → ℤ} {f g : ι → ℝ} {M : ι → Finset ℕ}

def emD (B : Finset ℕ) := B.sup id + 1
def emCoefficient (B : Finset ℕ) := 2*emD B*B.card*emD B

lemma emD_pos (B : Finset ℕ) : 1 ≤ emD B := Nat.succ_pos _
lemma emD_le (hb : b ∈ B) : b ≤ emD B :=
  (le_sup (f:=id) hb).trans (Nat.le_succ _)

lemma emRoots_fuel (hs : ∀ i, |σ i| ≤ 1) (hb : 2 ≤ b) (hB : b ∈ B) (hu : u ≤ v)
    (he : ∀ t ∈ Ico u v, emStep (emRoots σ f) b t ≠ 0 →
      ∀ i, epfFires B (f i) t → t ∈ M i) :
    ∑ t ∈ Ico u v, emFuel (emRoots σ f) (emAngle σ f) b t ≤
      (emD B:ℝ)*(Fintype.card ι + ∑ i, ((M i).card:ℝ)) := by
  apply (emFuel_total hu _ _ _).trans
  rw [mul_add,mul_sum]
  apply add_le_add
  · exact (emRoots_error hs _ _ _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by exact_mod_cast emD_pos B))
  apply (emRoots_charge hs hb hB he).trans
  apply sum_le_sum
  intro i _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (emD_le hB)) (Nat.cast_nonneg _)

lemma emRoots_count (hs : ∀ i, |σ i| ≤ 1) (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ v)
    (he : ∀ b ∈ B, ∀ t ∈ Ico u v, emStep (emRoots σ f) b t ≠ 0 →
      ∀ i, epfFires B (f i) t → t ∈ M i) :
    (epfSupport B u v (emAngle σ f)).card ≤
      emCoefficient B*(Fintype.card ι + ∑ i, (M i).card) := by
  let G (t b : ℕ) := emFuel (emRoots σ f) (emAngle σ f) b t
  have hh (t) (_ht : t ∈ Ico u v) :
      (if epfFires B (emAngle σ f) t then (1:ℝ) else 0) ≤
        2*emD B * ∑ b ∈ B, G t b := by
    split
    · exact emFuel_fires hr (fun _ => emD_le) _ (by assumption)
    exact mul_nonneg (by positivity) (sum_nonneg fun b hb => emFuel_nonneg (hr _ hb) _ _ _)
  have hc := sum_le_sum hh
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,←mul_sum,sum_comm] at hc
  have hz := sum_le_sum (s:=B) (fun b hb => emRoots_fuel hs (hr _ hb) hb hu (he b hb))
  rw [sum_const,nsmul_eq_mul] at hz
  have hl := hc.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  rw [←mul_assoc,←mul_assoc] at hl
  exact_mod_cast hl

lemma emRoots_interval (hs : ∀ i, |σ i| ≤ 1) (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ v) :
    (epfSupport B u v (emAngle σ f)).card ≤
      emCoefficient B*(Fintype.card ι + ∑ i, (epfSupport B u v (f i)).card) :=
  emRoots_count hs hr hu fun _ _ _ ht _ _ hh => mem_filter.mpr ⟨ht,hh⟩

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {γ : Type} [DecidableEq β] [DecidableEq γ] {s z' : Finset α} {t' : Finset β} {κ : α → β} {π : α → γ}

lemma emFiber_nat (hk : (s.image κ).card ≤ k)
    (h : ∀ X ⊆ s, X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, κ x = κ y) → (X.image π).card ≤ n) :
    (s.image π).card ≤ k*n := by
  let G (j) := (s.filter fun x => κ x = j).image π
  have he : s.image π ⊆ (s.image κ).biUnion G := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact mem_biUnion.mpr ⟨κ x,mem_image_of_mem _ hx,mem_image_of_mem π (mem_filter.mpr ⟨hx,rfl⟩)⟩
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  apply le_trans (b:= ∑ _ ∈ s.image κ, n)
  · apply sum_le_sum
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact h _ (filter_subset _ _) ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
      (fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hk

lemma emFiber (hk : ((s.image κ).card:ℝ) ≤ p) (hq : 0 ≤ q)
    (h : ∀ X ⊆ s, X.Nonempty → (∀ x ∈ X, ∀ y ∈ X, κ x = κ y) → ((X.image π).card:ℝ) ≤ q) :
    ((s.image π).card:ℝ) ≤ p*q := by
  have he := emFiber_nat (le_refl (s.image κ).card)
    (fun X hs hn h' => Nat.le_floor (h X hs hn h'))
  apply le_trans _ (mul_le_mul hk (Nat.floor_le hq) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hk))
  exact_mod_cast he

lemma emImage_change {π' : α → β}
    (h : ∀ x ∈ s, ∀ y ∈ s, π' x = π' y → π x = π y) :
    (s.image π).card ≤ (s.image π').card := by
  rw [←Nat.mul_one (s.image π').card]
  apply emFiber_nat le_rfl
  rintro X hx ⟨x,hx'⟩ hh
  apply le_trans _ (card_singleton (π x)).le
  apply card_le_card
  intro i hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
  exact mem_singleton.mpr (h _ (hx hy) _ (hx hx') (hh _ hy _ hx'))

lemma emImage_code {ι : Type} [Fintype ι] {f : α → ι → ℤ}
    (h : ∀ x ∈ s, ∀ i, |f x i| ≤ n) :
    (s.image f).card ≤ (2*n+1)^Fintype.card ι := by
  let T := Icc (-(n:ℤ)) n
  have hh : T.card = 2*n+1 := by rw [Int.card_Icc];omega
  have ha : s.image f ⊆ Fintype.piFinset (fun _ => T) := by
    intro g hg
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp (h x hx i))
  refine (card_le_card ha).trans ?_
  rw [Fintype.card_piFinset]
  simp [hh]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {γ : Type} {s z' : Finset α} {t' : Finset β} {κ : α → β} {π : α → γ}

noncomputable def emCell (v : ℕ) (x : ℝ) := ⌊(2:ℝ)^v*x⌋

lemma emCell_close (h : emCell v x = emCell v y) : |x-y| * 2^v ≤ 1 := by
  have hx : (emCell v x : ℝ) ≤ 2^v*x := Int.floor_le _
  have hx' : (2:ℝ)^v*x < emCell v x+1 := Int.lt_floor_add_one _
  have hy : (emCell v y : ℝ) ≤ 2^v*y := Int.floor_le _
  have hy' : (2:ℝ)^v*y < emCell v y+1 := Int.lt_floor_add_one _
  rw [h] at hx hx'
  rw [←abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^v),←abs_mul,abs_le]
  constructor <;> linarith

lemma emCell_dist (h : |x-y| * 2^v ≤ n) : |emCell v x-emCell v y| ≤ (n:ℤ)+1 := by
  have hx : (emCell v x : ℝ) ≤ 2^v*x := Int.floor_le _
  have hx' : (2:ℝ)^v*x < emCell v x+1 := Int.lt_floor_add_one _
  have hy : (emCell v y : ℝ) ≤ 2^v*y := Int.floor_le _
  have hy' : (2:ℝ)^v*y < emCell v y+1 := Int.lt_floor_add_one _
  rw [←abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^v),←abs_mul,abs_le] at h
  have he : |(emCell v x:ℝ)-emCell v y| ≤ (n:ℝ)+1 := by
    rw [abs_le]
    constructor <;> linarith
  exact_mod_cast he

lemma emCell_card {f : α → ℝ} (hn : s.Nonempty)
    (h : ∀ x ∈ s, ∀ y ∈ s, |f x-f y| * 2^v ≤ n) :
    (s.image (fun i => emCell v (f i))).card ≤ 2*n+3 := by
  obtain ⟨x,hx⟩ := hn
  let z := emCell v (f x)
  let W := Icc (z-((n:ℤ)+1)) (z+((n:ℤ)+1))
  have hh : W.card = 2*n+3 := by rw [Int.card_Icc];omega
  rw [←hh]
  apply card_le_card
  intro j hj
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  have he := emCell_dist (h _ hy _ hx)
  change |emCell v (f y)-z| ≤ _ at he
  rw [abs_le] at he
  exact mem_Icc.mpr (by omega)

lemma emCode_change {ι : Type} [Fintype ι] {f : α → ι → ℤ}
    (hn : s.Nonempty) (h : ∀ x ∈ s, ∀ y ∈ s, ∀ i, |f x i-f y i| ≤ n) :
    (s.image f).card ≤ (2*n+1)^Fintype.card ι := by
  obtain ⟨x,hx⟩ := hn
  let g (u) (i) := f u i - f x i
  apply le_trans _ (emImage_code (f:=g) (fun u hu i => h _ hu _ hx i))
  apply emImage_change
  intro y _ z _ he
  exact funext fun i => sub_left_inj.mp (congrFun he i)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emNext_mem (B : Finset ℕ) (u v : ℕ) (x : ℝ) :
    epfNext B u v x ∈ insert v (epfSupport B u v x) :=
  Finset.min'_mem _ _

lemma emNext_le (B : Finset ℕ) (u v : ℕ) (x : ℝ) : epfNext B u v x ≤ v :=
  Finset.min'_le _ _ (mem_insert_self _ _)

lemma emNext_quiet (hu : u ≤ j) (v : ℕ) (x : ℝ) :
    ecQuiet (epfSupport B u v x) j (epfNext B j v x) := by
  intro i hi hj
  obtain ⟨h,hf⟩ := mem_filter.mp hi
  exact Finset.min'_le _ _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨hj,(mem_Ico.mp h).2⟩,hf⟩))

lemma emNext_before (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ j)
    (hx : epfNext B j v x = t) (hy : epfNext B j v y = t)
    (hh : ecLink B u j x y)
    (he : ∀ b ∈ B, emStep (emNear x) b t = emStep (emNear y) b t) :
    ecLink B u (t+1) x y := by
  have ht := hx ▸ emNext_le B j v x
  have h₁ := emNext_quiet (B:=B) hu v x
  have h₂ := emNext_quiet (B:=B) hu v y
  rw [hx] at h₁
  rw [hy] at h₂
  have hh' := ecQuiet.link hh hu ht h₁ h₂
  refine ⟨hh.1,?_⟩
  intro b hb i had hbd
  by_cases h : epfTime b i = t
  · rw [←emStep_near (hr _ hb) h,←emStep_near (hr _ hb) h,he b hb]
  exact hh'.2 b hb i had (by omega)

lemma emNext_drop (hx : epfNext B j v x = t) (ht : t < v) :
    j ≤ t ∧ (epfSupport B (t+1) v x).card < (epfSupport B j v x).card := by
  have hh := emNext_mem B j v x
  rw [hx,mem_insert] at hh
  have h := hh.resolve_left ht.ne
  have hj := (mem_Ico.mp (mem_filter.mp h).1).1
  refine ⟨hj,card_lt_card ⟨?_,?_⟩⟩
  · intro i hi
    obtain ⟨h,hf⟩ := mem_filter.mp hi
    rw [mem_Ico] at h
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,h.2⟩,hf⟩
  intro hh
  exact (Nat.not_succ_le_self _) (mem_Ico.mp (mem_filter.mp (hh h)).1).1

lemma emLink_trace (h : ecLink B u j x y) :
    epfTrace B u j x = epfTrace B u j y := by
  ext ⟨b,i⟩
  simp only [epfTrace]
  split
  · rename_i h'
    have h₁ := mem_filter.mp h'
    have h₂ := (mem_product.mp h₁.1).1
    have hh := h₁.2
    exact h.2 b h₂ _ (Nat.le_log_of_pow_le (by decide) hh.1)
      (Nat.log_lt_of_lt_pow ((Nat.two_pow_pos u).trans_le hh.1).ne' hh.2)
  rfl

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

def emBranch (B : Finset ℕ) (u v M : ℕ) (X : Finset ℝ) :=
  ∀ j ∈ Icc u v, ∀ T ⊆ X, (∀ x ∈ T, ∀ y ∈ T, ecLink B u j x y) →
    (T.image (epfNext B j v)).card ≤ M

def emAlphabet (B : Finset ℕ) := (2*emD B+1)^B.card

noncomputable def emLetter (B : Finset ℕ) (t : ℕ) (x : ℝ) (b : B) :=
  emStep (emNear x) b t

lemma emLetter_card (hr : ∀ b ∈ B, 2 ≤ b) (t : ℕ) (X : Finset ℝ) :
    (X.image (emLetter B t)).card ≤ emAlphabet B := by
  rw [emAlphabet,←Fintype.card_coe B]
  apply emImage_code
  intro x _ b
  exact (emStep_bound (hr _ b.property) _ _).trans (Int.ofNat_le.mpr (emD_le b.property))

lemma emLink_end (hr : ∀ b ∈ B, 2 ≤ b) (hb : B.Nonempty)
    {f : ℝ → ℝ} (hf : ∀ x ∈ X, ∀ y ∈ X, f x - f y = x-y)
    (hu : u ≤ v) (hx : X.Nonempty)
    (he : ∀ x ∈ X, ∀ y ∈ X, ecLink B u v x y) :
    (X.image (fun i => emCell v (f i))).card ≤ 5 := by
  obtain ⟨b,hb⟩ := hb
  apply emCell_card (n:=1) hx
  intro x h y h'
  rw [hf _ h _ h',mul_comm,Nat.cast_one]
  exact ecLink.upper (hr _ hb) hb (he _ h _ h') hu

lemma emLink_stop (hr : ∀ b ∈ B, 2 ≤ b) (hb : B.Nonempty)
    {f : ℝ → ℝ} (hf : ∀ x ∈ X, ∀ y ∈ X, f x - f y = x-y)
    (hu : u ≤ j) (hv : j ≤ v) (hx : X.Nonempty)
    (he : ∀ x ∈ X, ∀ y ∈ X, ecLink B u j x y)
    (h : ∀ x ∈ X, epfNext B j v x = v) :
    (X.image (fun i => emCell v (f i))).card ≤ 5 := by
  apply emLink_end hr hb hf (hu.trans hv) hx
  intro x h₁ y h₂
  apply ecQuiet.link (v:=v) (he _ h₁ _ h₂) hu le_rfl
  · have := emNext_quiet (B:=B) hu v x
    rwa [h _ h₁] at this
  have := emNext_quiet (B:=B) hu v y
  rwa [h _ h₂] at this

lemma emBranch.count (hr : ∀ b ∈ B, 2 ≤ b) (hb : B.Nonempty)
    {f : ℝ → ℝ} (hf : ∀ x ∈ X, ∀ y ∈ X, f x - f y = x-y)
    (hu : u ≤ j) (hv : j ≤ v) (hx : X.Nonempty)
    (hh : emBranch B u v m X) (hm : 1 ≤ m)
    (he : ∀ x ∈ X, ∀ y ∈ X, ecLink B u j x y)
    (hn : ∀ x ∈ X, (epfSupport B j v x).card ≤ n) :
    (X.image (fun i => emCell v (f i))).card ≤ (m*emAlphabet B)^n*5 := by
  induction n generalizing X j with
  | zero =>
    rw [pow_zero,one_mul]
    apply emLink_stop hr hb hf hu hv hx he
    intro x h
    exact (mem_insert.mp (emNext_mem B j v x)).resolve_right
      (fun h' => (hn x h).not_gt (card_pos.mpr ⟨_,h'⟩))
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    apply emFiber_nat (hh j (mem_Icc.mpr ⟨hu,hv⟩) _ Subset.rfl he)
    rintro T ht ⟨x,hx⟩ h
    by_cases hz : epfNext B j v x = v
    · have h₁ := emLink_stop hr hb (f:=f) (fun _ ha _ hb => hf _ (ht ha) _ (ht hb)) hu hv
        ⟨_,hx⟩ (fun _ ha _ hb => he _ (ht ha) _ (ht hb)) (fun _ hy => (h _ hy _ hx).trans hz)
      have h₂ : 0 < emAlphabet B := by rw [emAlphabet]; positivity
      exact h₁.trans ((Nat.le_mul_of_pos_left 5 (by positivity : 0 < (m*emAlphabet B)^n)).trans
        (Nat.le_mul_of_pos_left _ h₂))
    let t := epfNext B j v x
    have hg : t < v := lt_of_le_of_ne (emNext_le _ _ _ _) hz
    have ht' : j ≤ t := (emNext_drop rfl hg).1
    apply emFiber_nat (emLetter_card hr t T)
    intro Y hy hy' hy''
    have hs := hy.trans ht
    apply ih (j:=t+1) (fun _ ha _ hb => hf _ (hs ha) _ (hs hb)) (by omega) hg hy'
      (fun _ hj _ hs' => hh _ hj _ (hs'.trans hs))
    · intro a ha b hb
      exact emNext_before hr hu (h _ (hy ha) _ hx) (h _ (hy hb) _ hx) (he _ (hs ha) _ (hs hb))
        (fun d hd => congrFun (hy'' _ ha _ hb) ⟨d,hd⟩)
    intro a ha
    exact Nat.le_of_lt_succ ((emNext_drop (h _ (hy ha) _ hx) hg).2.trans_le (hn _ (hs ha)))

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emExp_self (x : ℝ) : x ≤ Real.exp x := by linarith only [Real.add_one_le_exp x]

lemma emPower_exp {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ Real.exp y) (n : ℕ) :
    x^n ≤ Real.exp (n*y) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ hx h n

lemma emRoot_card (hr : ∀ b ∈ B, 2 ≤ b) (hx : ∀ x ∈ X, |x| * 2^u ≤ r) :
    ((X.image (ecRoot B u)).card:ℝ) ≤
      Real.exp (B.card*((2*emD B+3)*((r:ℝ)+1))) := by
  have he : (X.image (ecRoot B u)).card ≤ (2*(emD B*r+1)+1)^B.card := by
    rw [←Fintype.card_coe B]
    apply emImage_code
    intro x h b
    have hh := Fintype.mem_piFinset.mp (ecRoot.mem hr (hx x h)) b
    have h₀ := abs_le.mpr (mem_Icc.mp hh)
    refine h₀.trans (Int.ceil_le.mpr ?_)
    push_cast
    gcongr
    exact emD_le b.property
  apply (Nat.cast_le.mpr he).trans
  push_cast
  apply emPower_exp (by positivity)
  apply le_trans _ (emExp_self _)
  nlinarith only [Nat.cast_nonneg (α:=ℝ) (emD B),Nat.cast_nonneg (α:=ℝ) r]

def emMesh (B : Finset ℕ) (C : ℝ) : Prop :=
  ∀ u v k r : ℕ, u ≤ v → ∀ X : Finset ℝ, ∀ z : ℝ,
    (∀ x ∈ X, |x| * 2^u ≤ r ∧ (epfSupport B u v x).card ≤ k) →
    ((X.image (fun i => emCell v (i+z))).card:ℝ) ≤
      Real.exp (C*(r+1+k+(ecDepth v u:ℝ)))

lemma emMesh_exists (hl : ecLaw B a b C) : ∃ K : ℝ, 1 ≤ K ∧ emMesh B K := by
  obtain ⟨D,hD,hr⟩ := ecRate_exists (show (0:ℝ) < 1 by norm_num)
  obtain ⟨g⟩ := ecGuide.exists hl hD
  let V := (B.card:ℝ)*(2*emD B+3)
  let W := ((g.L+1)*emAlphabet B:ℕ)
  have hv : 0 ≤ V := by dsimp [V]; positivity
  have hw : (0:ℝ) ≤ W := Nat.cast_nonneg _
  refine ⟨V+W+71,by linarith,?_⟩
  intro u v k r hu X z hx
  have he := emRoot_card hl.radix (fun _ h => (hx _ h).1)
  let L := ((r:ℝ)+1)
  apply le_trans (b:=Real.exp (V*L)*(Real.exp (66*k+ecDepth v u)*Real.exp (W*(k:ℝ)+5)))
  · apply emFiber (κ:=ecRoot B u) (by rwa [←mul_assoc] at he) (by positivity)
    intro Y hy _ h
    have hg := ecFull.count (u:=u) (v:=v) (k:=k) g hD hr
      (fun _ h => (hx _ (hy h)).2)
    rw [one_mul,show ((k:ℝ)+(65*k+ecDepth v u))=66*k+ecDepth v u by ring] at hg
    apply emFiber hg (by positivity)
    intro T ht hn hh
    have hT := ht.trans hy
    have h₁ : emBranch B u v (g.L+1) T := by
      intro j hj S hs hs'
      exact ecFull.branch g hD (mem_Icc.mp hj).1 (fun _ hx' => (hx _ (hT (hs hx'))).2)
        (fun _ ha _ hb => ⟨hs' _ ha _ hb,hh _ (hs ha) _ (hs hb)⟩)
    have h₂ : ∀ x ∈ T, ∀ y ∈ T, ecLink B u u x y :=
      fun _ hₓ _ hᵧ => ⟨ecRoot.init (h _ (ht hₓ) _ (ht hᵧ)),fun _ _ _ a b => by omega⟩
    have h₃ := emBranch.count (f:=fun i => i+z) hl.radix ⟨_,hl.left⟩
      (fun _ _ _ _ => by ring) le_rfl hu hn h₁ (Nat.succ_pos _) h₂
      (fun _ h => (hx _ (hT h)).2)
    apply (Nat.cast_le.mpr h₃).trans
    rw [Nat.cast_mul,Nat.cast_pow,Real.exp_add,mul_comm (W:ℝ)]
    exact mul_le_mul (emPower_exp hw (emExp_self _) _) (by exact_mod_cast emExp_self 5)
      (by positivity) (Real.exp_pos _).le
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  dsimp [L]
  nlinarith [Nat.cast_nonneg (α:=ℝ) (ecDepth v u),Nat.cast_nonneg (α:=ℝ) r,
    Nat.cast_nonneg (α:=ℝ) k]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {σ : ι → ℤ} {f g : ι → ℝ} {M : ι → Finset ℕ}

def emBal (ι : Type) : ι ⊕ ι → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

lemma emBal_abs (j : ι ⊕ ι) : |emBal ι j| = 1 := by cases j <;> simp [emBal]

lemma emBal_angle (f g : ι → ℝ) :
    emAngle (emBal ι) (Sum.elim f g) = (∑ i, f i) - ∑ i, g i := by
  rw [emAngle,Fintype.sum_sum_type]
  simp [emBal,sub_eq_add_neg]

lemma emBal_step (f g : ι → ℝ) (b t : ℕ) :
    emStep (emRoots (emBal ι) (Sum.elim f g)) b t =
    (∑ i, emStep (emNear (f i)) b t) - ∑ i, emStep (emNear (g i)) b t := by
  rw [emRoots_step,Fintype.sum_sum_type]
  simp [emBal,sub_eq_add_neg]

noncomputable def emTable (B V : Finset ℕ) (f : ι → ℝ) (j : B × V) :=
  ∑ i, emStep (emNear (f i)) j.1 j.2

lemma emTable_card (hr : ∀ b ∈ B, 2 ≤ b) (R : Finset (ι → ℝ)) (V : Finset ℕ) :
    (R.image (emTable B V)).card ≤ (2*(Fintype.card ι*emD B)+1)^(B.card*V.card) := by
  rw [←Fintype.card_coe B,←Fintype.card_coe V,←Fintype.card_prod]
  apply emImage_code
  intro f _ j
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : ι, (emD B:ℤ))
  · exact sum_le_sum fun i _ => (emStep_bound (hr _ j.1.property) _ _).trans
      (Int.ofNat_le.mpr (emD_le j.1.property))
  simp

lemma emTable_compare (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ v)
    (hx : ∀ i, ((epfSupport B u v (f i)) \ V).card ≤ k)
    (hy : ∀ i, ((epfSupport B u v (g i)) \ V).card ≤ k)
    (he : emTable B V f = emTable B V g) :
    (epfSupport B u v ((∑ i, f i) - ∑ i, g i)).card ≤
      emCoefficient B*((Fintype.card ι+Fintype.card ι)*(k+1)) := by
  let M (i : ι ⊕ ι) := (epfSupport B u v (Sum.elim f g i)) \ V
  have hm (i) : (M i).card ≤ k := by
    cases i
    · exact hx _
    exact hy _
  rw [←emBal_angle]
  apply le_trans (b:=emCoefficient B*(Fintype.card (ι ⊕ ι) + ∑ i, (M i).card))
  · apply emRoots_count (fun i => (emBal_abs i).le) hr hu
    intro b hb t ht hs i hi
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht,hi⟩,?_⟩
    intro ht'
    apply hs
    rw [emBal_step]
    exact sub_eq_zero.mpr (congrFun he (⟨b,hb⟩,⟨t,ht'⟩))
  apply Nat.mul_le_mul_left
  have h := sum_le_sum (s:=univ) (fun i _ => hm i)
  simpa only [sum_const,card_univ,smul_eq_mul,Fintype.card_sum,Nat.mul_succ,
    (add_comm) (Fintype.card ι + Fintype.card ι)] using
    Nat.add_le_add_left h (Fintype.card (ι ⊕ ι))

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

noncomputable def emJoint (v : ℕ) (f : ι → ℝ) := emCell v (∑ i, f i)

lemma emGrid_compare (hm : emMesh B p) (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ v)
    (hx : ∀ x ∈ X, ((epfSupport B u v x) \ V).card ≤ k)
    (hy : ∀ x ∈ X, ∀ y ∈ X, |x-y| * 2^u ≤ 1) {R : Finset (ι → ℝ)}
    (hs : R ⊆ efBox (fun _ => X)) (hn : R.Nonempty)
    (he : ∀ f ∈ R, ∀ g ∈ R, emTable B V f = emTable B V g) :
    ((R.image (emJoint v)).card:ℝ) ≤
      Real.exp (p*((Fintype.card ι:ℝ)+1+
        (emCoefficient B:ℝ)*(2*Fintype.card ι*(k+1:ℝ))+(ecDepth v u:ℝ))) := by
  obtain ⟨g,hg⟩ := hn
  let z := ∑ i, g i
  let F (f : ι → ℝ) := (∑ i, f i) - z
  have hh : R.image (emJoint v) = (R.image F).image (fun x => emCell v (x+z)) := by
    rw [image_image]
    apply image_congr
    intro f _
    simp [Function.comp,F,emJoint]
  rw [hh]
  let r := Fintype.card ι
  let K := emCoefficient B*((r+r)*(k+1))
  have hk : (K:ℝ) = emCoefficient B*(2*Fintype.card ι*(k+1:ℝ)) := by
    unfold K r
    push_cast
    ring
  rw [←hk]
  apply hm u v K _ hu
  intro x hx'
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx'
  have hf' := efBox.mem.mp (hs hf)
  have hg' := efBox.mem.mp (hs hg)
  refine ⟨?_,emTable_compare hr hu (fun i => hx _ (hf' i)) (fun i => hx _ (hg' i))
    (he f hf g hg)⟩
  unfold F z
  rw [←sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [sum_mul]
  simpa using sum_le_sum (s:=univ) (fun i _ => hy _ (hf' i) _ (hg' i))

lemma emJoint_count (hm : emMesh B p) (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ v)
    (hx : ∀ x ∈ X, ((epfSupport B u v x) \ V).card ≤ k)
    (hy : ∀ x ∈ X, ∀ y ∈ X, |x-y| * 2^u ≤ 1) (r : ℕ) :
    (((efBox (fun _ : Fin r => X)).image (emJoint v)).card:ℝ) ≤
      (2*((r:ℝ)*emD B)+1)^(B.card*V.card) *
      Real.exp (p*((r:ℝ)+1+(emCoefficient B:ℝ)*(2*r*(k+1:ℝ))+(ecDepth v u:ℝ))) := by
  have he := emTable_card hr (efBox (fun _ : Fin r => X)) V
  rw [Fintype.card_fin] at he
  apply emFiber (κ:=emTable B V) (by exact_mod_cast he) (by positivity)
  intro R hs hn hh
  simpa using emGrid_compare hm hr hu hx hy hs hn hh

end
