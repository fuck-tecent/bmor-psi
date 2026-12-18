import Conjectures.Erdos.P124.Part44
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emMax {α β : Type} [DecidableEq β] {s : Finset α} (hs : s.Nonempty)
    (F : α → β) {z : ℝ} (hz : ((s.image F).card:ℝ) ≤ z) :
    ∃ T ⊆ s, T.Nonempty ∧ (s.card:ℝ) ≤ T.card*z ∧ (∀ x ∈ T, ∀ y ∈ T, F x = F y) := by
  let G (j) := (s.filter fun x => F x = j)
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image (s.image F) (fun j => (G j).card) (hs.image F)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  refine ⟨G (F x),filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩,?_,
    fun _ ha _ hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm⟩
  have he : s.card ≤ (s.image F).card*(G (F x)).card := by
    have hh := emFiber_nat (n:=(G (F x)).card) (π:=id) (le_refl (s.image F).card)
    rw [image_id] at hh
    apply hh
    rintro T ht ⟨y,hy⟩ h'
    rw [image_id]
    refine le_trans ?_ (h _ (mem_image_of_mem _ (ht hy)))
    exact card_le_card fun _ ha => mem_filter.mpr ⟨ht ha,h' _ ha _ hy⟩
  rw [mul_comm]
  exact le_trans (by exact_mod_cast he) (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))

noncomputable def emPairs (R : Finset (ι → ℝ)) :=
  (R ×ˢ R).image (fun p => Sum.elim p.1 p.2)

lemma emPairs_card (R : Finset (ι → ℝ)) : (emPairs R).card = R.card^2 := by
  unfold emPairs
  rw [card_image_of_injective,card_product,sq]
  intro f g h
  exact Prod.ext (funext fun i => congrFun h (Sum.inl i))
    (funext fun i => congrFun h (Sum.inr i))

lemma emPairs_box {R : Finset (ι → ℝ)} (hs : R ⊆ efBox (fun _ => X)) :
    emPairs R ⊆ efBox (fun _ => X) := by
  intro f hf
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hf
  apply efBox.mem.mpr
  rintro (i|i)
  · exact efBox.mem.mp (hs (mem_product.mp h).1) _
  exact efBox.mem.mp (hs (mem_product.mp h).2) _

lemma emPairs_close {R : Finset (ι → ℝ)}
    (he : ∀ f ∈ R, ∀ g ∈ R, emJoint v f = emJoint v g) :
    ∀ f ∈ emPairs R, efClose (emBal ι) v f := by
  intro f hf
  obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hf
  change (2:ℝ)^v*|emAngle (emBal ι) (Sum.elim a b)| ≤ 1
  rw [emBal_angle,mul_comm]
  exact emCell_close (he _ (mem_product.mp h).1 _ (mem_product.mp h).2)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emCup (hr : ∀ b ∈ B, 2 ≤ b) (hR : 1 ≤ r)
    (hw : efWidth B (r+r) w) (hw' : 1 ≤ w)
    (hn : X.Nonempty) (hx : ∀ x ∈ X, (epfSupport B u v x).card ≤ h)
    (he : (((efBox (fun _ : Fin r => X)).image (emJoint v)).card:ℝ) ≤
      (Real.exp p)^r) (hp : (h:ℝ) ≤ p) :
    ∃ U : Finset ℕ, (U.card:ℝ) ≤ efCap (r+r) w 1*h+w ∧
      ∃ Y ⊆ X, Y.Nonempty ∧ (∀ x ∈ Y, epfSupport B u v x ⊆ U) ∧
      (X.card:ℝ) ≤ Y.card * Real.exp (5*p) := by
  let : Nonempty (Fin r) := ⟨⟨0,hR⟩⟩
  let T := efBox (fun _ : Fin r => X)
  obtain ⟨x,hx'⟩ := hn
  have ht : T.Nonempty := ⟨fun _ => x,efBox.mem.mpr (fun _ => hx')⟩
  obtain ⟨R,hR',h₀,h₁,h₂⟩ := emMax ht (emJoint v) he
  rw [efBox.const,Fintype.card_fin] at h₁
  have hn' : (emPairs R).Nonempty :=
    card_pos.mp (by rw [emPairs_card]; exact pow_pos (card_pos.mpr h₀) _)
  have hc : Fintype.card (Fin r ⊕ Fin r) = r+r := by simp
  obtain ⟨U,_,hu,Y,hy,hy',hq,h₃⟩ :=
    efAngular (ε:=1) hr (show efWidth B (Fintype.card (Fin r ⊕ Fin r)) w by rwa [hc]) hw'
      hx emBal_abs (emPairs_box hR') hn' (emPairs_close h₂) zero_lt_one
  rw [hc] at hu h₃
  refine ⟨U,hu,Y,hy,hy',hq,?_⟩
  apply efEnergy.invert (r:=r+r) (z:=(emPairs R).card) (by omega)
    (by exact_mod_cast card_pos.mpr (show X.Nonempty from ⟨_,hx'⟩)) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)
  · rw [emPairs_card,Nat.cast_pow,pow_add,pow_add,←sq,←sq,←mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ _
  apply h₃.trans
  rw [one_mul]
  gcongr

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emSupport_card (hx : ∀ x ∈ X, epfSupport B u v x ⊆ U)
    (hy : ∀ x ∈ X, (epfSupport B u v x).card ≤ h) :
    (X.image (epfSupport B u v)).card ≤ (U.card+1)^h := by
  let F (x : ℝ) (i : Fin h) := efPad v (epfSupport B u v x) i
  have he (x) (ha : x ∈ X) (y) (_ : y ∈ X) (h' : F x = F y) :
      epfSupport B u v x ⊆ epfSupport B u v y := by
    intro t ht
    let i : Fin h := ⟨_,(ecOrd_lt ht).trans_le (hy x ha)⟩
    have hh : t = efPad v (epfSupport B u v y) i :=
      (efPad.get v ht).symm.trans (congrFun h' i)
    rcases mem_insert.mp (efPad.mem v (epfSupport B u v y) i) with h1|h1
    · exact False.elim ((mem_Ico.mp (mem_filter.mp ht).1).2.ne (hh.trans h1))
    exact hh.symm ▸ h1
  apply (emImage_change (π':=F) (fun x ha y hb hh =>
    Subset.antisymm (he _ ha _ hb hh) (he _ hb _ ha hh.symm))).trans
  apply le_trans (b:=(efBox (fun _ : Fin h => insert v U)).card)
  · apply card_le_card
    intro f hf
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hf
    exact efBox.mem.mpr (fun i => insert_subset_insert v (hx _ hx') (efPad.mem _ _ _))
  simp only [efBox,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_insert_le _ _) _

lemma emTrace_eq (hr : ∀ b ∈ B, 2 ≤ b) (hx : epfSupport B u v x ⊆ U)
    (hy : epfSupport B u v y ⊆ U)
    (h : ∀ t ∈ U, ∀ b ∈ B, emStep (emNear x) b t = emStep (emNear y) b t) :
    epfTrace B u v x = epfTrace B u v y := by
  ext ⟨b,i⟩
  simp only [epfTrace]
  split
  · rename_i h'
    have hb := (mem_product.mp (mem_filter.mp h').1).1
    obtain ⟨_,hu,hv⟩ := (epfPlace_iff (hr _ hb)).mp h'
    have ht := mem_Ico.mpr ⟨hu,hv⟩
    rw [←emStep_near (hr _ hb) (refl (epfTime b i)),
      ←emStep_near (hr _ hb) (refl (epfTime b i))]
    by_cases hm : epfTime b i ∈ U
    · exact h _ hm _ hb
    rw [emStep_quiet (hr _ hb) hb (fun he => hm (hx (mem_filter.mpr ⟨ht,he⟩))),
      emStep_quiet (hr _ hb) hb (fun he => hm (hy (mem_filter.mpr ⟨ht,he⟩)))]
  rfl

lemma emTrace_cover (hr : ∀ b ∈ B, 2 ≤ b) (hx : ∀ x ∈ X, epfSupport B u v x ⊆ U) :
    (X.image (epfTrace B u v)).card ≤ emAlphabet B^U.card := by
  let F (x : ℝ) (i : B × U) := emStep (emNear x) i.1 i.2
  apply (emImage_change (π':=F) (fun _ ha _ hb h =>
    emTrace_eq hr (hx _ ha) (hx _ hb) (fun _ ht _ hd => congrFun h (⟨_,hd⟩,⟨_,ht⟩)))).trans
  rw [emAlphabet,←pow_mul,←Fintype.card_coe B,←Fintype.card_coe U,←Fintype.card_prod]
  apply emImage_code
  exact fun _ _ i => (emStep_bound (hr _ i.1.property) _ _).trans
    (Int.ofNat_le.mpr (emD_le i.1.property))

lemma emTrace_sparse (hr : ∀ b ∈ B, 2 ≤ b) (hx : ∀ x ∈ X, epfSupport B u v x ⊆ U)
    (hy : ∀ x ∈ X, (epfSupport B u v x).card ≤ h) :
    (X.image (epfTrace B u v)).card ≤ ((U.card+1)*emAlphabet B)^h := by
  rw [mul_pow]
  apply emFiber_nat (emSupport_card hx hy)
  rintro T ht ⟨x,hx⟩ hh
  apply le_trans _ (Nat.pow_le_pow_right (by rw [emAlphabet];positivity) (hy _ (ht hx)))
  exact emTrace_cover hr (fun y hy => (hh _ hy _ hx).subset)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emSq_cost (n : ℕ) {m : ℕ} (hm : m ≤ 2^n) (D c : ℕ) :
    (2*((2:ℝ)^(n+n)*D)+1)^(c*m) ≤
      Real.exp ((2*D+5:ℝ)*c*2^(n+n)) := by
  have he : 2*((2:ℝ)^(n+n)*D)+1 ≤ Real.exp (2*D+1+2*(n+n:ℝ)) := by
    apply le_trans (b:=(2*D+1)*(2:ℝ)^(n+n))
    · linarith only [one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n:=n+n)]
    have hh := emPower_exp (by norm_num : (0:ℝ) ≤ 2) (emExp_self _) (n+n)
    rw [Nat.cast_add,mul_comm (n+n:ℝ)] at hh
    rw [Real.exp_add]
    exact mul_le_mul (emExp_self _) hh (by positivity) (Real.exp_pos _).le
  apply (emPower_exp (by positivity) he _).trans
  rw [Real.exp_le_exp,Nat.cast_mul,pow_add]
  have h₁ : (n:ℝ) ≤ 2^n := by exact_mod_cast Nat.lt_two_pow_self.le
  have h₂ : (1:ℝ) ≤ 2^n := one_le_pow₀ one_le_two
  have h₃ : (m:ℝ) ≤ 2^n := by exact_mod_cast hm
  have h₄ : (2*D+1:ℝ)+2*(n+n:ℝ) ≤ (2*D+5:ℝ)*2^n := by
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 2*D+1 by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)) h₄
    (by positivity) (by positivity)).trans (by ring_nf;exact le_rfl)

def emBudget (B : Finset ℕ) (p : ℝ) :=
  (2*(emD B:ℝ)+5)*B.card+p*(3+2*(emCoefficient B:ℝ))

lemma emBudget_ge (B : Finset ℕ) (hp : 1 ≤ p) : 1 ≤ emBudget B p := by
  apply le_add_of_nonneg_of_le (by positivity)
  exact one_le_mul_of_one_le_of_one_le hp (by linarith [Nat.cast_nonneg (α:=ℝ) (emCoefficient B)])

lemma emJoint_cost (hm : emMesh B p) (hp : 1 ≤ p) (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ v)
    (hx : ∀ x ∈ X, ((epfSupport B u v x) \ V).card ≤ k)
    (hy : ∀ x ∈ X, ∀ y ∈ X, |x-y| * 2^u ≤ 1) (hv : V.card ≤ 2^n)
    (hz : ecDepth v u ≤ 2^n) :
    (((efBox (fun _ : Fin (2^(n+n)) => X)).image (emJoint v)).card:ℝ) ≤
      (Real.exp (emBudget B p*(k+1:ℝ)))^(2^(n+n)) := by
  have he := emJoint_count hm hr hu hx hy (2^(n+n))
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  apply he.trans
  apply (mul_le_mul_of_nonneg_right (emSq_cost _ hv _ _) (Real.exp_pos _).le).trans
  rw [←Real.exp_add,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_pow,Nat.cast_ofNat]
  have h₁ : (ecDepth v u:ℝ) ≤ 2^(n+n) := by
    exact_mod_cast hz.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have h₂ := one_le_pow₀ (one_le_two : (1:ℝ) ≤ 2) (n:=n+n)
  have he' : (0:ℝ) ≤ ((2*emD B+5)*B.card+p*3)*k*2^(n+n) :=
    by have := zero_le_one.trans hp; positivity
  unfold emBudget
  linarith only [he',mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hp),
    mul_le_mul_of_nonneg_left h₂ (zero_le_one.trans hp)]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

def emWidth (B : Finset ℕ) := 6*emD B*emD B+1

lemma emWidth_pos (B : Finset ℕ) : 1 ≤ emWidth B := Nat.succ_pos _

lemma emWidth_valid (B : Finset ℕ) (hr : 1 ≤ r) :
    efWidth B (r+r) (emWidth B*r) := by
  intro b hb
  apply le_trans _ Nat.lt_two_pow_self.le
  apply le_trans (b:=2*emD B*emD B*(3*r))
  · have := emD_le hb
    gcongr;omega
  unfold emWidth
  nlinarith only [Nat.zero_le r]

noncomputable def emCap (B : Finset ℕ) :=
  ((1+(256*(emWidth B:ℝ))^4)+emWidth B+1)*emAlphabet B

lemma emCup_limit (h : (U.card:ℝ) ≤ efCap (2^(n+n)+2^(n+n))
    (emWidth B*2^(n+n)) 1*k + emWidth B*(2:ℝ)^(n+n))
    (hk : k ≤ 2^n) :
    (U.card+1:ℝ)*emAlphabet B ≤ Real.exp ((emCap B+52)*(n+1:ℝ)) := by
  let r := (2:ℝ)^(n+n)
  have he : efCap (2^(n+n)+2^(n+n)) (emWidth B*2^(n+n)) 1 =
      1+(256*(emWidth B:ℝ))^4*r^12 := by
    unfold r efCap
    push_cast
    ring
  rw [he] at h
  have hr : 1 ≤ r := one_le_pow₀ one_le_two
  have hk' : (k:ℝ) ≤ r := by
    unfold r
    exact_mod_cast hk.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have h₁ : 1+(256*(emWidth B:ℝ))^4*r^12 ≤ (1+(256*(emWidth B:ℝ))^4)*r^12 :=
    by linarith only [one_le_pow₀ hr (n:=12)]
  have h₂ : (emWidth B:ℝ)*r + 1 ≤ ((emWidth B:ℝ)+1)*r^13 := by
    have := pow_le_pow_right₀ hr (show 1 ≤ 13 by norm_num)
    rw [pow_one] at this
    linarith only [hr,this,mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α:=ℝ) (emWidth B))]
  have h₃ : U.card+1 ≤ ((1+(256*(emWidth B:ℝ))^4)+emWidth B+1)*r^13 := by
    change (_:ℝ) ≤ _ + (emWidth B:ℝ)*r at h
    linarith only [h,h₂,mul_le_mul h₁ hk' (Nat.cast_nonneg _)
      (by have := zero_le_one.trans hr; positivity)]
  have h₄ : r^13 ≤ Real.exp (52*(n:ℝ)) := by
    unfold r
    rw [←pow_mul]
    have := emPower_exp (by norm_num : (0:ℝ) ≤ 2) (emExp_self _) ((n+n)*13)
    push_cast at this
    convert this using 2
    ring
  apply (mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg _)).trans
  rw [mul_right_comm]
  apply (mul_le_mul (emExp_self (emCap B)) h₄ (by have := zero_le_one.trans hr; positivity)
    (Real.exp_pos _).le).trans
  rw [←Real.exp_add,Real.exp_le_exp]
  have hh : 0 ≤ emCap B := by unfold emCap;positivity
  nlinarith

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

def emGuard (B : Finset ℕ) (p : ℝ) :=
  ∀ u l v n h k : ℕ, u ≤ l → l ≤ v → h ≤ 2^n → ecDepth v u ≤ 2^n →
    ∀ V : Finset ℕ, V.card ≤ 2^n → ∀ X : Finset ℝ, X.Nonempty →
    (∀ x ∈ X, ∀ y ∈ X, |x-y| * 2^u ≤ 1) →
    (∀ x ∈ X, ((epfSupport B u v x) \ V).card ≤ k) →
    (∀ x ∈ X, (epfSupport B l v x).card ≤ h) →
    ∃ Y ⊆ X, Y.Nonempty ∧
      (X.card:ℝ) ≤ Y.card * Real.exp (p*((k:ℝ)+1+(n+1)*h)) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, epfTrace B l v x = epfTrace B l v y

lemma emGuard_exists (hl : ecLaw B a b C) : ∃ K : ℝ, 1 ≤ K ∧ emGuard B K := by
  obtain ⟨p,hp,hm⟩ := emMesh_exists hl
  have hp' := emBudget_ge B hp
  have hc : 0 ≤ emCap B := by unfold emCap;positivity
  let E := 5*emBudget B p+emCap B+52
  refine ⟨E,by dsimp [E];linarith,?_⟩
  intro u l v n h k hu hv hh hz V hV X hn hy hx hh'
  let r := 2^(n+n)
  have he := emJoint_cost hm hp hl.radix (hu.trans hv) hx hy hV hz
  have hr : 1 ≤ r := Nat.two_pow_pos _
  let M := emBudget B p*((k:ℝ)+1)+(n+1:ℝ)*h
  have h₀ : (h:ℝ) ≤ M := by
    unfold M
    have := zero_le_one.trans hp'
    linarith only [show 0 ≤ emBudget B p*((k:ℝ)+1) by positivity,
      show 0 ≤ (n:ℝ)*h by positivity]
  have h₁ : (((efBox (fun _ : Fin r => X)).image (emJoint v)).card:ℝ) ≤ (Real.exp M)^r := by
    apply he.trans
    exact pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity))) _
  obtain ⟨U,hU,T,ht,ht',ht'',h₁⟩ := emCup hl.radix hr (emWidth_valid B hr)
    (one_le_mul_of_one_le_of_one_le (emWidth_pos B) hr) hn hh' h₁ h₀
  rw [Nat.cast_mul] at hU
  have h₃ := emCup_limit (B:=B) (n:=n) (by simpa [r] using hU) hh
  have h₄ : ((T.image (epfTrace B l v)).card:ℝ) ≤
      Real.exp (h*((emCap B+52)*(n+1:ℝ))) := by
    apply (Nat.cast_le.mpr (emTrace_sparse hl.radix ht'' (fun x ha => hh' _ (ht ha)))).trans
    push_cast
    exact emPower_exp (by positivity) h₃ _
  obtain ⟨Y,hs,hn',hc',he'⟩ := emMax ht' _ h₄
  refine ⟨Y,hs.trans ht,hn',?_,he'⟩
  apply h₁.trans
  apply (mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le).trans
  rw [mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  unfold E M
  have hn' : 0 ≤ (n+1:ℝ)*h := by positivity
  have hk : 0 ≤ (k+1:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_right hp' hn',hk,mul_nonneg hc hk]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

def emDistinct (x y : ℝ) (t L : ℕ) :=
  |x-y| * 2^t ≤ 1 ∧ 1 ≤ |x-y| * 2^(t+L)

def emPhase1 (B : Finset ℕ) (g : ℕ) : Prop :=
  ∀ L K : ℕ, ∃ C : ℕ, ∀ u H : ℕ, ∀ S ⊆ Ico u (u+H),
    (∀ t ∈ S, ∃ x y : ℝ, emDistinct x y t L ∧
      ∀ h ≤ H, g*((epfSupport B t (t+h) x).card+(epfSupport B t (t+h) y).card) ≤ h+K) →
    S.card ≤ C*2^(Nat.log 2 H/32)

def emSmall (H : ℕ) := 2^(Nat.log 2 H/32)
def emWeight (H : ℕ) := 2^(Nat.log 2 (Nat.log 2 H+1)/4)

def emPhase2 (B : Finset ℕ) : Prop :=
  ∀ L K : ℕ, ∃ C : ℕ, ∀ u H : ℕ, ∀ S ⊆ Ico u (u+H),
    (∀ t ∈ S, ∃ x y : ℝ, emDistinct x y t L ∧
      ∀ h ≤ H, (epfSupport B t (t+h) x).card+(epfSupport B t (t+h) y).card ≤ K*emSmall h) →
    S.card ≤ 2^(C*emWeight H)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

noncomputable def emFloor (d : ℕ) (x : ℝ) : ℤ := ⌊x+(1:ℝ)/d⌋

noncomputable def emLift (x : ℝ) (b n : ℕ) := emFloor (b+1) ((b:ℝ)^n*x)

noncomputable def emBias (B : Finset ℕ) (t : ℕ) (x : ℝ) (b : B) :=
  emStep (emLift x) b t

noncomputable def emSlots (B : Finset ℕ) (u v : ℕ) (x : ℝ) :=
  (Ico u v).filter (fun t => emBias B t x ≠ 0)

noncomputable def emState (B : Finset ℕ) (t : ℕ) (x : ℝ) (b : B) :=
  emFloor (b.val+1) ((epfQ b t:ℝ)*x)

def emLink (B : Finset ℕ) (u v : ℕ) (x y : ℝ) :=
  emState B u x = emState B u y ∧
  ∀ t ∈ Ico u v, emBias B t x = emBias B t y

lemma emFloor_err (hd : 2 ≤ d) (x : ℝ) :
    |x - emFloor d x| ≤ 1 - 1/(d:ℝ) := by
  rw [emFloor,abs_le]
  have h : (1:ℝ)/d ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  constructor <;> linarith only [h,Int.floor_le (x+1/d),Int.lt_floor_add_one (x+1/d)]

lemma emFloor_one (hd : 2 ≤ d) (x : ℝ) :
    |x - emFloor d x| ≤ 1 :=
  (emFloor_err hd x).trans (sub_le_self _ (by positivity))

lemma emFloor_close (hd : 2 ≤ d) {m : ℤ}
    (h : |x - (m:ℝ)| < 1/(d:ℝ)) : emFloor d x = m := by
  rw [emFloor,Int.floor_eq_iff]
  have hd' : (1:ℝ)/d ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  rw [abs_lt] at h
  constructor <;> linarith

lemma emFloor_same (h : emFloor d x = emFloor d y) : |x-y| ≤ 1 := by
  have hx : (emFloor d x:ℝ) ≤ x+1/d := Int.floor_le _
  have hx' : x+(1:ℝ)/d < emFloor d x + 1 := Int.lt_floor_add_one _
  have hy : (emFloor d y:ℝ) ≤ y+1/d := Int.floor_le _
  have hy' : y+(1:ℝ)/d < emFloor d y + 1 := Int.lt_floor_add_one _
  rw [h] at hx hx'
  rw [abs_le]
  constructor <;> linarith

lemma emState_eq (B : Finset ℕ) (t : ℕ) (x : ℝ) (b : B) :
    emState B t x b = emLift x b (epfQIdx b t) := by
  rw [emState,emLift,epfQ_real]

lemma emLink_state (hu : u ≤ v) (hh : emLink B u v x y) :
    emState B v x = emState B v y := by
  induction v,hu using Nat.le_induction with
  | base => exact hh.1
  | succ v h ih =>
    have hp := ih ⟨hh.1,fun j hj => hh.2 j (Ico_subset_Ico_right (Nat.le_succ _) hj)⟩
    ext b
    have h₁ := congrFun hp b
    have h₂ := congrFun (hh.2 v (mem_Ico.mpr ⟨h,Nat.lt_succ_self _⟩)) b
    rw [emState_eq,emState_eq] at h₁ ⊢
    rw [emBias,emBias,emStep,emStep,h₁] at h₂
    exact sub_left_inj.mp h₂

lemma emLink_size (hb : B.Nonempty) (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ v)
    (hh : emLink B u v x y) : |x-y| * 2^v ≤ 1 := by
  obtain ⟨b,hb⟩ := hb
  have hh' := emFloor_same (congrFun (emLink_state hu hh) ⟨b,hb⟩)
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right (epfQ_ge_real (hr _ hb) _) (abs_nonneg _)).trans
  rw [←Nat.abs_cast (R:=ℝ),←abs_mul,mul_sub]
  exact hh'

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emStep_transport (hu : u ≤ v) (h : ∀ t ∈ Ico u v, emStep F b t = 0) :
    F b (epfQIdx b v) = (b:ℤ)^(epfQIdx b v - epfQIdx b u)*F b (epfQIdx b u) := by
  induction v,hu using Nat.le_induction with
  | base => simp
  | succ v h' ih =>
    have h₀ := sub_eq_zero.mp (h v (mem_Ico.mpr ⟨h',Nat.lt_succ_self _⟩))
    rw [h₀,ih (fun _ ht => h _ (Ico_subset_Ico_right (Nat.le_succ _) ht)),←mul_assoc,←pow_add]
    have := epfQIdx_mono b h'
    have : epfQIdx b v ≤ epfQIdx b v.succ := epfQIdx_mono b (Nat.le_succ _)
    rw [show epfQIdx b v.succ - epfQIdx b v + (epfQIdx b v - epfQIdx b u) =
      epfQIdx b v.succ - epfQIdx b u by omega]

lemma emStep_silent (hb : 2 ≤ b) (hu : u ≤ v) (h : ∀ t ∈ Ico u v, emStep F b t = 0)
    (hx : emErr F x b v ≤ 1) : (2:ℝ)^v*emErr F x b u ≤ epfQ b u := by
  have he : (epfQ b v:ℝ) * ((epfQ b u:ℝ)*x - F b (epfQIdx b u)) =
      (epfQ b u:ℝ)*((epfQ b v:ℝ)*x - F b (epfQIdx b v)) := by
    rw [emStep_transport hu h,epfQ_ratio_real b hu]
    push_cast
    ring
  apply (mul_le_mul_of_nonneg_right (epfQ_ge_real hb v) (abs_nonneg _)).trans
  rw [←Nat.abs_cast (R:=ℝ) (epfQ b v),←abs_mul,he,abs_mul,Nat.abs_cast]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hx

lemma emStep_of_near (hb : 2 ≤ b) (hd : 2 ≤ d) {m : ℤ}
    (hh : b*|(epfQ b t:ℝ)*x - m| < 1/(d:ℝ)) :
    emFloor d (epfQ b (t+1)*x) =
      (b:ℤ)^(epfQIdx b (t+1) - epfQIdx b t)*emFloor d (epfQ b t*x) := by
  have h₁ : |(epfQ b t:ℝ)*x - m| < 1/(d:ℝ) :=
    lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _)
      (by exact_mod_cast (show 1 ≤ b by omega))) hh
  rw [emFloor_close hd h₁,epfQ_ratio_real b (Nat.le_succ t)]
  apply emFloor_close hd
  push_cast
  let k := epfQIdx b (t+1) - epfQIdx b t
  have hk : (b:ℝ)^k ≤ b := by
    have := epfQIdx_succ hb t
    have : k ≤ 1 := by unfold k;omega
    exact (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) this).trans_eq (pow_one _)
  rw [show (epfQ b t:ℝ)*b^k*x-b^k*m = b^k*((epfQ b t:ℝ)*x-m) by ring,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^k)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hh

def emLag (B : Finset ℕ) := emD B * emD B * (emD B + 1)

lemma emLag_pos (B : Finset ℕ) : 1 ≤ emLag B := by
  have := emD_pos B
  unfold emLag
  exact Nat.mul_pos (Nat.mul_pos this this) (Nat.succ_pos _)

lemma emLag_near (hb : 2 ≤ b) (hb' : b ∈ B) (hd : 2 ≤ d) (hd' : d ≤ b+1)
    (h : ∀ i ∈ Ico t (t+emLag B), emStep F b i = 0)
    (hx : emErr F x b (t+emLag B) ≤ 1) :
    emFloor d (epfQ b (t+1)*x) =
      (b:ℤ)^(epfQIdx b (t+1) - epfQIdx b t)*emFloor d (epfQ b t*x) := by
  have hw := emStep_silent hb (Nat.le_add_right _ _) h hx
  have hw' := hw.trans_lt (epfQ_lt_real hb t)
  rw [pow_add,mul_assoc,mul_comm (b:ℝ)] at hw'
  have he := lt_of_mul_lt_mul_left hw' (by positivity)
  have hc : (d:ℝ)*b*b < 2^emLag B := by
    have hh : d*b*b ≤ emLag B := by
      have := emD_le hb'
      unfold emLag
      rw [mul_comm d, mul_right_comm]
      gcongr;omega
    exact_mod_cast hh.trans_lt Nat.lt_two_pow_self
  apply emStep_of_near (m:=F b (epfQIdx b t)) hb hd
  rw [lt_div_iff₀ (by positivity)]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (b:ℝ))
  have hh := mul_le_mul_of_nonneg_right hc.le (abs_nonneg ((epfQ b t:ℝ)*x-F b (epfQIdx b t)))
  unfold emErr at he
  linarith only [he,hh]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emLift_err (hb : 2 ≤ b) (x : ℝ) (t : ℕ) :
    emErr (emLift x) x b t ≤ 1 := by
  rw [emErr,emLift,epfQ_real]
  exact emFloor_one (by omega) _

lemma emSlots_step (hx : t ∈ emSlots B u v x) :
    ∃ b ∈ B, emStep (emLift x) b t ≠ 0 := by
  by_contra! h
  exact (mem_filter.mp hx).2 (funext fun b => h b b.property)

lemma emToNear (hr : ∀ b ∈ B, 2 ≤ b) (hx : t ∈ emSlots B u v x) :
    ∃ s ∈ epfSupport B t (t+emLag B) x, t ≤ s ∧ s < t+emLag B := by
  obtain ⟨b,hb,hb'⟩ := emSlots_step hx
  have hd := hr b hb
  by_contra! h
  have hs (i) (hi : i ∈ Ico t (t+emLag B)) : emStep (emNear x) b i = 0 := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    exact emStep_quiet hd hb fun he => h₂.not_ge (h i (mem_filter.mpr ⟨hi,he⟩) h₁)
  apply hb'
  rw [emStep,sub_eq_zero,emLift,emLift,←epfQ_real,←epfQ_real]
  exact emLag_near hd hb (by omega) le_rfl hs ((emErr_near x b _).trans (by norm_num))

lemma emToBias (hr : ∀ b ∈ B, 2 ≤ b) (hx : epfFires B x t) :
    ∃ s ∈ emSlots B t (t+emLag B) x, t ≤ s ∧ s < t+emLag B := by
  obtain ⟨b,hb,i,hi,hh⟩ := hx
  have hd := hr b hb
  by_contra! h
  have hs (j) (hj : j ∈ Ico t (t+emLag B)) : emStep (emLift x) b j = 0 := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    have he : emBias B j x = 0 := by_contra fun hn =>
      h₂.not_ge (h j (mem_filter.mpr ⟨hj,hn⟩) h₁)
    exact congrFun he ⟨b,hb⟩
  apply hh
  rw [←emStep_near hd hi,emStep,sub_eq_zero,emNear,emNear,←epfQ_real,←epfQ_real]
  exact emLag_near hd hb (d:=2) le_rfl (by omega) hs (emLift_err hd _ _)

lemma emNear_subset (hr : ∀ b ∈ B, 2 ≤ b) (u v : ℕ) (x : ℝ) :
    epfSupport B u v x ⊆ efBefore (emLag B) (insert v (emSlots B u v x)) := by
  intro t ht
  obtain ⟨ht,hf⟩ := mem_filter.mp ht
  obtain ⟨s,hs,h₁,h₂⟩ := emToBias hr hf
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp ht
  rcases lt_or_ge s v with ho|ho
  · exact efBefore.mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨h₃.trans h₁,ho⟩,(mem_filter.mp hs).2⟩)) h₁ h₂
  exact efBefore.mem (mem_insert_self _ _) h₄.le (ho.trans_lt h₂)

lemma emBias_subset (hr : ∀ b ∈ B, 2 ≤ b) (u v : ℕ) (x : ℝ) :
    emSlots B u v x ⊆ efBefore (emLag B) (insert v (epfSupport B u v x)) := by
  intro t ht
  obtain ⟨s,hs,h₁,h₂⟩ := emToNear hr ht
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp (mem_filter.mp ht).1
  rcases lt_or_ge s v with ho|ho
  · exact efBefore.mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨h₃.trans h₁,ho⟩,(mem_filter.mp hs).2⟩)) h₁ h₂
  exact efBefore.mem (mem_insert_self _ _) h₄.le (ho.trans_lt h₂)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emSeam (d : ℕ) (h : emFloor d x ≠ emFloor d y) :
    ∃ m : ℤ, |x-(m-1/(d:ℝ))| ≤ |x-y| := by
  have hx : (emFloor d x:ℝ) ≤ x+1/d := Int.floor_le _
  have hx' : x+(1:ℝ)/d < emFloor d x + 1 := Int.lt_floor_add_one _
  have hy : (emFloor d y:ℝ) ≤ y+1/d := Int.floor_le _
  have hy' : y+(1:ℝ)/d < emFloor d y + 1 := Int.lt_floor_add_one _
  rcases h.lt_or_gt with he|he
  · have hh : (emFloor d x:ℝ)+1 ≤ emFloor d y := by exact_mod_cast he
    refine ⟨emFloor d y,?_⟩
    rw [abs_le]
    constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]
  have hh : (emFloor d y:ℝ)+1 ≤ emFloor d x := by exact_mod_cast he
  refine ⟨emFloor d x,?_⟩
  rw [abs_le]
  constructor <;> linarith [le_abs_self (x-y),neg_le_abs (x-y)]

lemma emSeam_orbit (b n : ℕ) (m : ℤ) :
    ∃ p s : ℤ, |s| = 1 ∧
      (b:ℝ)^n*(m-1/(b+1:ℝ)) = p+s/(b+1:ℝ) := by
  induction n with
  | zero =>
    exact ⟨m,-1,by norm_num,by simp [sub_eq_add_neg,div_eq_mul_inv]⟩
  | succ n ih =>
    obtain ⟨p,s,hs,h⟩ := ih
    refine ⟨b*p+s,-s,by rwa [abs_neg],?_⟩
    rw [pow_succ',mul_assoc,h]
    push_cast
    field_simp
    ring

lemma emSeam_dist (hb : 2 ≤ b) (n : ℕ) (m z : ℤ) :
    1 ≤ (b+1:ℝ)*|(b:ℝ)^n*(m-1/(b+1:ℝ)) - z| := by
  obtain ⟨p,s,hs,h⟩ := emSeam_orbit b n m
  have he : (b+1:ℝ)*(p+s/(b+1:ℝ)-z) = ((b+1:ℤ)*(p-z)+s:ℤ) := by
    push_cast
    field_simp
    ring
  have hn : (b+1:ℤ)*(p-z)+s ≠ 0 := by
    intro hz
    have hh := congrArg (fun x : ℤ => |x|) (eq_neg_of_add_eq_zero_left hz)
    change |(b+1:ℤ)*(p-z)| = |-s| at hh
    rw [abs_mul,abs_neg,hs,abs_of_nonneg (by positivity : 0 ≤ (b+1:ℤ))] at hh
    by_cases h : p-z=0
    · simp [h] at hh
    have := abs_pos.mpr h
    nlinarith
  have hh : (1:ℤ) ≤ |(b+1:ℤ)*(p-z)+s| := abs_pos.mpr hn
  rw [h,←abs_of_nonneg (by positivity : 0 ≤ (b+1:ℝ)),←abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (b+1:ℝ)),he]
  exact_mod_cast hh

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emSeam_state (hb : 2 ≤ b) (ht : t ≤ j)
    (hx : emFloor (b+1) (epfQ b t*x) ≠ emFloor (b+1) (epfQ b t*y)) (z : ℤ) :
    1 ≤ (b+1:ℝ)*((epfQ b j:ℝ)*|x-y| + |epfQ b j*x-z|) := by
  obtain ⟨m,hm⟩ := emSeam _ hx
  rw [←mul_sub,abs_mul,Nat.abs_cast,Nat.cast_add,Nat.cast_one] at hm
  let k := epfQIdx b j - epfQIdx b t
  have he : |epfQ b j*x - (b:ℝ)^k*(m-1/(b+1:ℝ))| ≤ epfQ b j * |x-y| := by
    have hh := mul_le_mul_of_nonneg_left hm (show 0 ≤ (b:ℝ)^k by positivity)
    rw [←abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^k),←abs_mul,mul_sub] at hh
    rw [abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)^k),←mul_assoc,←mul_assoc,
      mul_comm ((b:ℝ)^k) (epfQ b t:ℝ),←epfQ_ratio_real b ht] at hh
    exact hh
  apply (emSeam_dist hb k m z).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := abs_sub_le ((b:ℝ)^k*(m-1/(b+1:ℝ))) (epfQ b j*x) z
  rw [abs_sub_comm _ (epfQ b j*x)] at this
  exact this.trans (add_le_add_left he _)

lemma emLag_bound (hb : 2 ≤ b) (hb' : b ∈ B) :
    (b+1:ℝ)*(2*b) < 2^emLag B := by
  have h : (b+1)*(2*b) ≤ emLag B := by
    have := emD_le hb'
    unfold emLag
    rw [mul_comm (b+1)]
    gcongr;omega
  exact_mod_cast h.trans_lt Nat.lt_two_pow_self

lemma emSeam_active (hr : ∀ b ∈ B, 2 ≤ b) (hb' : b ∈ B) (ht : t ≤ j)
    (hx : emFloor (b+1) (epfQ b t*x) ≠ emFloor (b+1) (epfQ b t*y))
    (hxy : |x-y| * 2^(j+emLag B) ≤ 1) :
    (emSlots B j (j+emLag B) x).Nonempty := by
  have hb := hr _ hb'
  by_contra hn
  have hq (s) (hs : s ∈ Ico j (j+emLag B)) : emStep (emLift x) b s = 0 := by
    have he : emBias B s x = 0 := by_contra fun hh => hn ⟨s,mem_filter.mpr ⟨hs,hh⟩⟩
    exact congrFun he ⟨b,hb'⟩
  let z := emLift x b (epfQIdx b j)
  have hu : (2:ℝ)^(j+emLag B)*|epfQ b j*x-z| ≤ epfQ b j :=
    emStep_silent hb (Nat.le_add_right _ _) hq (emLift_err hb _ _)
  have h₁ := mul_le_mul_of_nonneg_left (emSeam_state hb ht hx z)
    (by positivity : 0 ≤ (2:ℝ)^(j+emLag B))
  have h₂ : (2:ℝ)^(j+emLag B) ≤ (b+1:ℝ)*(2*epfQ b j) := by
    have h₃ := mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg (α:=ℝ) (epfQ b j))
    linarith only [h₁,mul_le_mul_of_nonneg_left (add_le_add h₃ hu)
      (show 0 ≤ (b+1:ℝ) by positivity)]
  rw [pow_add] at h₂
  linarith only [h₂,mul_lt_mul_of_pos_left (epfQ_lt_real hb j)
    (show 0 < (b+1:ℝ) by positivity),mul_lt_mul_of_pos_left (emLag_bound hb hb')
      (show 0 < (2:ℝ)^j by positivity)]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emSlots_mono (hu : u ≤ j) (hv : i ≤ v) (B : Finset ℕ) (x : ℝ) :
    emSlots B j i x ⊆ emSlots B u v x :=
  filter_subset_filter _ (Ico_subset_Ico hu hv)

lemma emSlots_split (hu : u ≤ j) (hv : j ≤ v) (B : Finset ℕ) (x : ℝ) :
    (emSlots B u v x).card = (emSlots B u j x).card + (emSlots B j v x).card := by
  have he : emSlots B u v x = emSlots B u j x ∪ emSlots B j v x := by
    ext i
    simp only [emSlots,mem_union,mem_filter,mem_Ico]
    constructor
    · rintro ⟨h,hf⟩
      rcases lt_or_ge i j with hh|hh
      · exact Or.inl ⟨⟨h.1,hh⟩,hf⟩
      exact Or.inr ⟨⟨hh,h.2⟩,hf⟩
    rintro (⟨h,hf⟩|⟨h,hf⟩) <;> exact ⟨by omega,hf⟩
  rw [he,card_union_of_disjoint]
  apply disjoint_left.mpr
  intro i hi hj
  exact (mem_Ico.mp (mem_filter.mp hi).1).2.not_ge (mem_Ico.mp (mem_filter.mp hj).1).1

lemma emSeam_dense (hr : ∀ b ∈ B, 2 ≤ b) (hb' : b ∈ B)
    (hx : emFloor (b+1) (epfQ b t*x) ≠ emFloor (b+1) (epfQ b t*y))
    (hxy : |x-y| * 2^(t+n*emLag B) ≤ 1) :
    n ≤ (emSlots B t (t+n*emLag B) x).card := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul,←add_assoc] at hxy ⊢
    have hh := emSeam_active hr hb' (Nat.le_add_right _ _) hx hxy
    have hh' := ih ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two
      (Nat.le_add_right _ _)) (abs_nonneg _)).trans hxy)
    rw [emSlots_split (Nat.le_add_right _ (n*emLag B)) (Nat.le_add_right _ _)]
    exact Nat.add_le_add hh' (card_pos.mpr hh)

lemma emLink_split (hu : u ≤ t) (he : emLink B u t x y) (hh : emBias B t x ≠ emBias B t y) :
    ∃ b ∈ B, emFloor (b+1) (epfQ b (t+1)*x) ≠ emFloor (b+1) (epfQ b (t+1)*y) := by
  by_contra! h
  apply hh
  funext b
  have h₁ := congrFun (emLink_state hu he) b
  have h₂ : emState B (t+1) x b = emState B (t+1) y b := h b b.property
  rw [emState_eq,emState_eq] at h₁ h₂
  rw [emBias,emBias,emStep,emStep,h₁,h₂]

def emHorizon (B : Finset ℕ) (K : ℕ) := 1+(K+2)*emLag B

lemma emLink_distinct (hr : ∀ b ∈ B, 2 ≤ b) (hu : u ≤ t) (he : emLink B u t x y)
    (hh : emBias B t x ≠ emBias B t y)
    (hd : (emLag B+1)*(emSlots B t (t+emHorizon B k) x).card ≤ emHorizon B k + k) :
    emDistinct x y t (emHorizon B k) := by
  obtain ⟨b,hb,hb'⟩ := emLink_split hu he hh
  refine ⟨emLink_size ⟨b,hb⟩ hr hu he,?_⟩
  by_contra! h
  rw [emHorizon,←add_assoc] at h hd
  have hn := emSeam_dense hr hb hb' h.le
  have hn' := hn.trans (card_le_card (emSlots_mono (Nat.le_succ t) le_rfl _ _))
  have := Nat.mul_le_mul_left (emLag B+1) hn'
  linarith only [this,hd]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

noncomputable def emGrid (B : Finset ℕ) (u : ℕ) (d : ℕ → ℕ) (x : ℝ) (b : B) :=
  ⌊(d b:ℝ)*(epfQ b u:ℝ)*x⌋

lemma emGrid_mono (hb : 2 ≤ b) (hd : 1 ≤ d) (hj : n ≤ epfQIdx b t)
    (h : ⌊(d:ℝ)*(epfQ b t:ℝ)*x⌋ ≤ ⌊(d:ℝ)*(epfQ b t:ℝ)*y⌋) :
    emFloor d ((b:ℝ)^n*x) ≤ emFloor d ((b:ℝ)^n*y) := by
  let z := emFloor d ((b:ℝ)^n*x)
  have he (r : ℝ) : z ≤ emFloor d ((b:ℝ)^n*r) ↔
      (b:ℤ)^(epfQIdx b t - n)*(d*z-1) ≤ ⌊(d:ℝ)*(epfQ b t:ℝ)*r⌋ := by
    rw [emFloor,Int.le_floor,Int.le_floor,epfQ_real b t]
    rw [show (b:ℝ)^epfQIdx b t = (b:ℝ)^(epfQIdx b t - n)*b^n by rw [←pow_add,Nat.sub_add_cancel hj]]
    push_cast
    rw [show (d:ℝ)*(b^(epfQIdx b t-n)*b^n)*r =
      (b:ℝ)^(epfQIdx b t-n)*(d*((b:ℝ)^n*r)) by ring,mul_le_mul_iff_right₀ (by positivity)]
    rw [←sub_le_iff_le_add,sub_le_iff_le_add]
    field_simp
    constructor <;> intro hh <;> linarith
  exact (he y).mpr (((he x).mp le_rfl).trans h)

lemma emGrid_before {d : ℕ → ℕ} (h : emGrid B t d x = emGrid B t d y)
    (hb : 2 ≤ b) (hB : b ∈ B) (hd : 1 ≤ d b) (hj : n ≤ epfQIdx b t) :
    emFloor (d b) ((b:ℝ)^n*x) = emFloor (d b) ((b:ℝ)^n*y) := by
  have he := congrFun h ⟨b,hB⟩
  exact le_antisymm (emGrid_mono hb hd hj he.le) (emGrid_mono hb hd hj he.ge)

lemma emGrid_bias (hu : u ≤ t) (hr : ∀ b ∈ B, 2 ≤ b)
    (h : emGrid B t (fun b => b+1) x = emGrid B t (fun b => b+1) y) :
    emLink B u t x y := by
  constructor
  · funext b
    rw [emState_eq,emState_eq]
    exact emGrid_before h (hr _ b.property) b.property (Nat.succ_pos _) (epfQIdx_mono _ hu)
  intro j hj
  funext b
  rw [emBias,emBias,emStep,emStep,emLift,emLift,emLift,emLift]
  have hb := hr _ b.property
  have ht := (mem_Ico.mp hj).2
  rw [emGrid_before h hb b.property (Nat.succ_pos _) (epfQIdx_mono _ ht),
    emGrid_before h hb b.property (Nat.succ_pos _) (epfQIdx_mono _ ht.le)]

set_option maxHeartbeats 800000 in
lemma emGrid_near (hu : u ≤ t) (hr : ∀ b ∈ B, 2 ≤ b)
    (h : emGrid B t (fun _ => 2) x = emGrid B t (fun _ => 2) y) :
    ecLink B u t x y := by
  have hrnd : epfRound = emFloor 2 := by funext z; simp [epfRound, emFloor]
  constructor
  · intro b hb
    rw [epfQ_real, hrnd]
    exact emGrid_before (d:=fun _ => 2) (b:=b) h (hr b hb) hb (by decide) (epfQIdx_mono b hu)
  intro b hb i _ hi
  have hi' := (epfTime_lt_QIdx (hr _ hb)).mpr hi
  have he := emGrid_before (d:=fun _ => 2) (b:=b) h (hr b hb) hb (by decide) hi'.le
  have he' := emGrid_before (n:=i+1) (d:=fun _ => 2) (b:=b) h (hr b hb) hb (by decide) hi'
  rw [epfDigit,epfDigit,hrnd,he,he']

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

def emGridSize (B : Finset ℕ) (n : ℕ) :=
  (2*((emD B+1)*emD B*n+1)+1)^B.card

lemma emGridSize_pos (B : Finset ℕ) (n : ℕ) : 1 ≤ emGridSize B n := by
  unfold emGridSize
  exact one_le_pow₀ (Nat.succ_pos _)

lemma emGrid_bound {d : ℕ → ℕ} (hr : ∀ b ∈ B, 2 ≤ b) (hd : ∀ b ∈ B, d b ≤ b+1)
    (hx : |x-y| * 2^u ≤ n) (b : B) :
    |emGrid B u d x b - emGrid B u d y b| ≤ (((emD B+1)*emD B*n+1:ℕ):ℤ) := by
  let c := (d b:ℝ)*(epfQ b u:ℝ)
  have hc : |c*(x-y)| ≤ (emD B+1:ℝ)*emD B*n := by
    rw [abs_mul,abs_of_nonneg (by dsimp [c]; positivity : 0 ≤ c)]
    have hd' : (d b:ℝ) ≤ emD B+1 := by
      exact_mod_cast (hd _ b.property).trans (Nat.add_le_add_right (emD_le b.property) 1)
    have hq : (epfQ b u:ℝ) ≤ emD B*2^u := (epfQ_lt_real (hr _ b.property) _).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (emD_le b.property)) (by positivity))
    apply le_trans (b:=(emD B+1:ℝ)*(emD B*2^u)*|x-y|)
    · unfold c;gcongr
    linarith only [mul_le_mul_of_nonneg_left hx
      (show 0 ≤ (emD B+1:ℝ)*emD B by positivity)]
  have he : |(⌊c*x⌋:ℝ)-(⌊c*y⌋:ℝ)| ≤ (emD B+1:ℝ)*emD B*n+1 := by
    rw [abs_le,mul_sub] at hc
    rw [abs_le]
    constructor <;> linarith only [hc,Int.floor_le (c*x), Int.floor_le (c*y),
      Int.lt_floor_add_one (c*x),Int.lt_floor_add_one (c*y)]
  exact_mod_cast he

lemma emGrid_card {d : ℕ → ℕ} (hr : ∀ b ∈ B, 2 ≤ b) (hd : ∀ b ∈ B, d b ≤ b+1)
    (hx : ∀ x ∈ X, ∀ y ∈ X, |x-y| * 2^u ≤ n) :
    (X.image (emGrid B u d)).card ≤ emGridSize B n := by
  rcases X.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [emGridSize,←Fintype.card_coe B]
  exact emCode_change h fun _ ha _ hb => emGrid_bound hr hd (hx _ ha _ hb)

end

section
open Finset Filter
open scoped Classical
variable {α β : Type}
    {X Y Z : Finset α} {S T U V W I J : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {M : ℕ}
    {f : Finset ℕ → α} {σ : α → ℕ → β} {P : α → ℕ → Prop}

def eySame (S T : Finset ℕ) (i : ℕ) := ∀ j < i, j ∈ S ↔ j ∈ T

structure eyTree (σ : α → ℕ → β) (P : α → ℕ → Prop) (I : Finset ℕ)
    (f : Finset ℕ → α) : Prop where
  good : ∀ S ⊆ I, ∀ i ∈ I, P (f S) i
  past : ∀ S ⊆ I, ∀ T ⊆ I, ∀ i ∈ I, eySame S T i →
    ∀ j < i, σ (f S) j = σ (f T) j
  split : ∀ S ⊆ I, ∀ T ⊆ I, ∀ i ∈ I, eySame S T i →
    (σ (f S) i = σ (f T) i ↔ (i ∈ S ↔ i ∈ T))

def eyFork (X : Finset α) (σ : α → ℕ → β) (P : α → ℕ → Prop) (I : Finset ℕ) :=
  ∃ f : Finset ℕ → α, (∀ S ⊆ I, f S ∈ X) ∧ eyTree σ P I f

lemma eyFork.mono (h : eyFork X σ P I) (hs : X ⊆ Y) : eyFork Y σ P I := by
  obtain ⟨f,hf,hh⟩ := h
  exact ⟨f,fun S h => hs (hf _ h),hh⟩

lemma eyFork.empty (σ : α → ℕ → β) (P : α → ℕ → Prop) (h : X.Nonempty) :
    eyFork X σ P ∅ := by
  obtain ⟨x,hx⟩ := h
  exact ⟨fun _ => x,fun _ _ => hx,⟨by simp,by simp,by simp⟩⟩

lemma eySame.erase (hh : eySame S T i) (j : ℕ) : eySame (S.erase j) (T.erase j) i := by
  intro k hk
  simp only [mem_erase,hh k hk]

lemma eySame.orig (hh : eySame (S.erase i) (T.erase i) j) (he : i ∈ S ↔ i ∈ T) :
    eySame S T j := by
  intro k hk
  by_cases he' : k = i
  · exact he' ▸ he
  simpa only [mem_erase,he',true_and,ne_eq,not_false_eq_true] using hh k hk

lemma eyTree.mono {Q : α → ℕ → Prop} (ht : eyTree σ P I f)
    (he : ∀ S ⊆ I, ∀ i ∈ I, Q (f S) i) : eyTree σ Q I f :=
  ⟨he,ht.past,ht.split⟩

lemma eyErase (h : S ⊆ insert i I) : S.erase i ⊆ I := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hj
  exact (mem_insert.mp (h h₂)).resolve_left h₁

end

section
open Finset Filter
open scoped Classical
variable {α β : Type}
    {X Y Z : Finset α} {S T U V W I J : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {M : ℕ}
    {f : Finset ℕ → α} {σ : α → ℕ → β} {P : α → ℕ → Prop}

noncomputable def eyChild (X : Finset α) (σ : α → ℕ → β) (P : α → ℕ → Prop)
    (i : ℕ) (b : β) :=
  X.filter (fun x => σ x i = b ∧ P x i)

lemma eyChild_sub (X : Finset α) (σ : α → ℕ → β) (P : α → ℕ → Prop) (i : ℕ) (b : β) :
    eyChild X σ P i b ⊆ X := filter_subset _ _

def eyPast (X : Finset α) (σ : α → ℕ → β) (i : ℕ) :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ j < i, σ x j = σ y j

lemma eyJoin (hI : ∀ j ∈ I, i < j) (hp : eyPast X σ i)
    {A : Bool → β} (ha : Function.Injective A)
    (he : ∀ a, eyFork (eyChild X σ P i (A a)) σ P I) :
    eyFork X σ P (insert i I) := by
  choose F hF ht using he
  let c (S : Finset ℕ) := decide (i ∈ S)
  let f (S : Finset ℕ) := F (c S) (S.erase i)
  have hc (S) (hs : S ⊆ insert i I) : f S ∈ X ∧ σ (f S) i = A (c S) ∧ P (f S) i :=
    mem_filter.mp (hF (c S) _ (eyErase hs))
  refine ⟨f,fun S hs => (hc S hs).1,⟨?_,?_,?_⟩⟩
  · intro S hs j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact (hc S hs).2.2
    exact (ht (c S)).good _ (eyErase hs) j hj
  · intro S hs T hT j hj hh
    rcases mem_insert.mp hj with rfl|hj
    · exact hp _ (hc S hs).1 _ (hc T hT).1
    have hh' : c T = c S := by simp [c,hh i (hI j hj)]
    unfold f
    rw [hh']
    exact (ht (c S)).past _ (eyErase hs) _ (eyErase hT) j hj (hh.erase i)
  intro S hs T hT j hj hh
  rcases mem_insert.mp hj with rfl|hj
  · rw [(hc S hs).2.1,(hc T hT).2.1,ha.eq_iff]
    simp [c]
  have hij := hI j hj
  have hh' : c T = c S := by simp [c,hh i hij]
  unfold f
  rw [hh',(ht (c S)).split _ (eyErase hs) _ (eyErase hT) j hj (hh.erase i)]
  simp [hij.ne']

end

section
open Finset Filter
open scoped Classical
variable {α β : Type}
    {X Y Z : Finset α} {S T U V W I J : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {M : ℕ}
    {f : Finset ℕ → α} {σ : α → ℕ → β} {P : α → ℕ → Prop}

noncomputable def eyValue (X : Finset α) (σ : α → ℕ → β) (P : α → ℕ → Prop) (M : ℕ)
    (I : Finset ℕ) := if eyFork X σ P I then (M:ℝ)^I.card else 0

noncomputable def eyTotal (X : Finset α) (σ : α → ℕ → β) (P : α → ℕ → Prop) (M : ℕ)
    (I : Finset ℕ) := ∑ J ∈ I.powerset, eyValue X σ P M J

lemma eyValue_pos (X : Finset α) (σ : α → ℕ → β) (P : α → ℕ → Prop) (M : ℕ)
    (I : Finset ℕ) : 0 ≤ eyValue X σ P M I := by
  unfold eyValue
  split <;> positivity

lemma eyTotal_pos (X : Finset α) (σ : α → ℕ → β) (P : α → ℕ → Prop) (M : ℕ)
    (I : Finset ℕ) : 0 ≤ eyTotal X σ P M I := sum_nonneg fun _ _ => eyValue_pos _ _ _ _ _

lemma eyTotal_sub (h : X ⊆ Y) (h' : I ⊆ J) (σ : α → ℕ → β) (P : α → ℕ → Prop) (M : ℕ) :
    eyTotal X σ P M I ≤ eyTotal Y σ P M J := by
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h')
    (fun _ _ _ => eyValue_pos Y σ P M _))
  apply sum_le_sum
  intro T _
  unfold eyValue
  split
  · rename_i he
    rw [ite_eq_left (he.mono h)]
  exact eyValue_pos _ _ _ _ _

lemma eyValue_good (hI : ∀ j ∈ I, i < j) (hp : eyPast X σ i)
    {A : Finset β} (ha : A.card ≤ M) :
    ∑ a ∈ A, eyValue (eyChild X σ P i a) σ P M I ≤
      eyValue X σ P M I + eyValue X σ P M (insert i I) := by
  let V := A.filter fun a => eyFork (eyChild X σ P i a) σ P I
  have he : ∑ a ∈ A, eyValue (eyChild X σ P i a) σ P M I = V.card*(M:ℝ)^I.card := by
    unfold eyValue
    rw [←sum_filter,sum_const,nsmul_eq_mul]
  rw [he]
  by_cases hv : V.Nonempty
  · obtain ⟨a,ha'⟩ := hv
    have hh := (mem_filter.mp ha').2
    have hx : eyValue X σ P M I = (M:ℝ)^I.card := ite_eq_left
      (hh.mono (eyChild_sub _ _ _ _ _))
    rw [hx]
    by_cases hc : V.card ≤ 1
    · exact le_add_of_le_of_nonneg (mul_le_of_le_one_left (by positivity)
        (by exact_mod_cast hc)) (eyValue_pos _ _ _ _ _)
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (lt_of_not_ge hc)
    let f : Bool → β := fun a => if a then u else v
    have hf : Function.Injective f := by
      intro x y he
      cases x <;> cases y <;> simp [f,hne,hne.symm] at *
    have hi : eyFork X σ P (insert i I) := by
      apply eyJoin hI hp hf
      rintro (_|_)
      · exact (mem_filter.mp hv).2
      exact (mem_filter.mp hu).2
    rw [eyValue,ite_eq_left hi,card_insert_of_notMem (fun hi => lt_irrefl _ (hI _ hi)),pow_succ']
    apply le_add_of_nonneg_of_le (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans ha))
      (by positivity)
  rw [not_nonempty_iff_eq_empty.mp hv,card_empty,Nat.cast_zero,zero_mul]
  exact add_nonneg (eyValue_pos _ _ _ _ _) (eyValue_pos _ _ _ _ _)

end

section
open Finset Filter
open scoped Classical
variable {α β : Type}
    {X Y Z : Finset α} {S T U V W I J : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {M : ℕ}
    {f : Finset ℕ → α} {σ : α → ℕ → β} {P : α → ℕ → Prop}

structure eyFrame (X : Finset α) (σ : α → ℕ → β) (I : Finset ℕ) (M : ℕ) : Prop where
  fixed : ∀ i ∈ I, ∀ j < i, j ∉ I → ∀ x ∈ X, ∀ y ∈ X, σ x j = σ y j
  unique : ∀ x ∈ X, ∀ y ∈ X, (∀ i ∈ I, σ x i = σ y i) → x = y
  width : ∀ i ∈ I, ∀ Y ⊆ X, eyPast Y σ i → (Y.image (fun x => σ x i)).card ≤ M

lemma eyFrame.child (h : eyFrame X σ (insert i I) M)
    (Q : α → ℕ → Prop) (b : β) : eyFrame (eyChild X σ Q i b) σ I M := by
  have hs := eyChild_sub X σ Q i b
  have he (x) (hx : x ∈ eyChild X σ Q i b) (y) (hy : y ∈ eyChild X σ Q i b) :
      σ x i = σ y i := (mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm
  constructor
  · intro j hj l hl hl' x hx y hy
    by_cases hh : l = i
    · exact hh.symm ▸ he _ hx _ hy
    exact h.fixed _ (mem_insert_of_mem hj) _ hl (by simp [hh,hl']) _ (hs hx) _ (hs hy)
  · intro x hx y hy hh
    apply h.unique _ (hs hx) _ (hs hy)
    intro l hl
    rcases mem_insert.mp hl with rfl|hl
    · exact he _ hx _ hy
    exact hh _ hl
  intro j hj Y hy
  exact h.width _ (mem_insert_of_mem hj) _ (hy.trans hs)

lemma eyFrame.min (h : eyFrame X σ (insert i I) M) (hI : ∀ j ∈ I, i < j) : eyPast X σ i :=
  fun x hx y hy j hj => h.fixed i (mem_insert_self _ _) _ hj
    (by intro h;rcases mem_insert.mp h with rfl|h <;> [omega; exact hj.not_ge (hI _ h).le])
    _ hx _ hy

lemma eyFrame.sub (h : eyFrame X σ I M) (hh : Y ⊆ X) : eyFrame Y σ I M :=
  ⟨fun i hi j hj hj' _ hx _ hy => h.fixed i hi j hj hj' _ (hh hx) _ (hh hy),
    fun _ hx _ hy => h.unique _ (hh hx) _ (hh hy),
    fun i hi _ hs => h.width _ hi _ (hs.trans hh)⟩

lemma eyTotal_good (hI : ∀ j ∈ I, i < j) (hp : eyPast X σ i) {A : Finset β} (ha : A.card ≤ M) :
    ∑ a ∈ A, eyTotal (eyChild X σ P i a) σ P M I ≤ eyTotal X σ P M (insert i I) := by
  unfold eyTotal
  rw [sum_comm,sum_powerset_insert (show i ∉ I from fun h => lt_irrefl _ (hI _ h)),←sum_add_distrib]
  exact sum_le_sum fun J hJ => eyValue_good (fun _ h => hI _ (mem_powerset.mp hJ h)) hp ha

lemma eyTotal_bad (Q : α → ℕ → Prop) {A : Finset β} (ha : A.card ≤ M) :
    ∑ a ∈ A, eyTotal (eyChild X σ Q i a) σ P M I ≤ (M:ℝ)*eyTotal X σ P M (insert i I) := by
  have he := sum_le_sum (s:=A) fun a _ => eyTotal_sub (eyChild_sub X σ Q i a)
    (subset_insert i I) σ P M
  rw [sum_const,nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (eyTotal_pos _ _ _ _ _))

end

section
open Finset Filter
open scoped Classical
variable {α β : Type}
    {X Y Z : Finset α} {S T U V W I J : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {M : ℕ}
    {f : Finset ℕ → α} {σ : α → ℕ → β} {P : α → ℕ → Prop}

noncomputable def eyPay (X : Finset α) (P : α → ℕ → Prop) (I : Finset ℕ) (p : ℝ) :=
  ∑ x ∈ X, ∏ i ∈ I, if P x i then (1:ℝ) else p

lemma eyPay_split (X : Finset α) (σ : α → ℕ → β) (P : α → ℕ → Prop)
    (hi : i ∉ I) (p : ℝ) :
    let A := X.image fun x => σ x i
    eyPay X P (insert i I) p =
      (∑ a ∈ A, eyPay (eyChild X σ P i a) P I p) +
      p*∑ a ∈ A, eyPay (eyChild X σ (fun x i => ¬P x i) i a) P I p := by
  intro A
  have he (x) (hx : x ∈ X) : σ x i ∈ A := mem_image_of_mem _ hx
  unfold eyPay eyChild
  rw [←sum_fiberwise_of_maps_to he,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [←filter_filter,←filter_filter]
  rw [←sum_filter_add_sum_filter_not _ (fun x => P x i)]
  congr 1
  · apply sum_congr rfl
    intro x hx
    rw [prod_insert hi,ite_eq_left (mem_filter.mp hx).2,one_mul]
  rw [mul_sum]
  apply sum_congr (by ext; simp)
  intro x hx
  have hh : ¬P x i := by simp at hx; exact hx.2
  rw [prod_insert hi,ite_eq_right hh]

lemma eyPay_induct (hf : eyFrame X σ I M) (P : α → ℕ → Prop) (hp : 0 ≤ p) :
    eyPay X P I p ≤ (1+p*M)^I.card*eyTotal X σ P M I := by
  induction I using Finset.induction_on_min generalizing X with
  | empty =>
    have hh : X.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hf.unique x hx y hy (by simp))
    rcases X.eq_empty_or_nonempty with h|h
    · simp [eyPay,h,eyTotal_pos]
    have he := eyFork.empty σ P h
    simpa [eyPay,eyTotal,eyValue,he] using hh
  | insert i I hi ih =>
    let A := X.image (fun x => σ x i)
    let Q := fun x j => ¬P x j
    let V := (1+p*M)^I.card
    let H := eyTotal X σ P M (insert i I)
    have hV : 0 ≤ V := by unfold V;positivity
    have ha : A.card ≤ M := hf.width _ (mem_insert_self _ _) _ Subset.rfl (hf.min hi)
    have hh (Q : α → ℕ → Prop) :
        ∑ a ∈ A, eyPay (eyChild X σ Q i a) P I p ≤
        V*∑ a ∈ A, eyTotal (eyChild X σ Q i a) σ P M I := by
      rw [mul_sum]
      exact sum_le_sum fun a _ => ih (hf.child Q a)
    have hg : ∑ a ∈ A, eyPay (eyChild X σ P i a) P I p ≤ V*H :=
      (hh P).trans (mul_le_mul_of_nonneg_left (eyTotal_good hi (hf.min hi) ha) hV)
    have hb : ∑ a ∈ A, eyPay (eyChild X σ Q i a) P I p ≤ V*((M:ℝ)*H) :=
      (hh Q).trans (mul_le_mul_of_nonneg_left (eyTotal_bad Q ha) hV)
    have h₀ : i ∉ I := fun h => lt_irrefl _ (hi _ h)
    rw [eyPay_split X σ P h₀,card_insert_of_notMem h₀,pow_succ]
    apply (add_le_add hg (mul_le_mul_of_nonneg_left hb hp)).trans
    unfold H V
    exact le_of_eq (by ring)

end

section
open Finset Filter
open scoped Classical
variable {α β : Type}
    {X Y Z : Finset α} {S T U V W I J : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {M : ℕ}
    {f : Finset ℕ → α} {σ : α → ℕ → β} {P : α → ℕ → Prop}

lemma eyPay_lower (hp : 0 ≤ p)
    (hx : ∀ x ∈ X, ((I.filter (fun i => ¬P x i)).card:ℝ) ≤ q) :
    (X.card:ℝ)*Real.exp (-p*q) ≤ eyPay X P I (Real.exp (-p)) := by
  rw [←nsmul_eq_mul,←sum_const,eyPay]
  apply sum_le_sum
  intro x h
  have he : (∏ i ∈ I, if P x i then (1:ℝ) else Real.exp (-p)) =
      ∏ _ ∈ I.filter (fun i => ¬P x i), Real.exp (-p) := by
    rw [prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases hh : P x i <;> simp [hh]
  rw [he,prod_const,←Real.exp_nat_mul,Real.exp_le_exp,mul_comm _ (-p)]
  exact mul_le_mul_of_nonpos_left (hx x h) (by linarith)

lemma eyTotal_upper (hp : 0 ≤ p)
    (hs : ∀ J ⊆ I, eyFork X σ P J → (J.card:ℝ) ≤ z) (M : ℕ) :
    eyTotal X σ P M I ≤ Real.exp (p*z)*(1+Real.exp (-p)*M)^I.card := by
  have he : (1+Real.exp (-p)*M)^I.card =
      ∑ J ∈ I.powerset, (Real.exp (-p)*M)^J.card := by
    rw [←prod_const,add_comm]
    simp only [prod_add_one,prod_const]
  rw [he,mul_sum,eyTotal]
  apply sum_le_sum
  intro J h
  unfold eyValue
  split
  · rename_i hJ
    rw [mul_pow,←Real.exp_nat_mul,←mul_assoc,←Real.exp_add]
    apply le_mul_of_one_le_left (by positivity)
    rw [Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left (hs J (mem_powerset.mp h) hJ) hp]
  exact mul_nonneg (Real.exp_pos _).le (by positivity)

lemma eyCost_choose (M : ℕ) (hε : 0 < ε) :
    ∃ p : ℝ, 1 ≤ p ∧ 1+Real.exp (-p)*M ≤ Real.exp ε := by
  let p := 1+M/ε
  have hp : (M:ℝ)/ε ≤ p := le_add_of_nonneg_left zero_le_one
  have hp' : (M:ℝ) ≤ ε*Real.exp p :=
    (div_le_iff₀' hε).mp (hp.trans (emExp_self p))
  refine ⟨p,le_add_of_nonneg_right (by positivity),?_⟩
  rw [Real.exp_neg,inv_mul_eq_div]
  linarith only [Real.add_one_le_exp ε,(div_le_iff₀ (Real.exp_pos _)).mpr hp']

end

section
open Finset Filter
open scoped Classical
variable {α β : Type}
    {X Y Z : Finset α} {S T U V W I J : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {M : ℕ}
    {f : Finset ℕ → α} {σ : α → ℕ → β} {P : α → ℕ → Prop}

structure eyCost (M : ℕ) (ε p : ℝ) : Prop where
  large : 1 ≤ p
  bound : 1+Real.exp (-p)*M ≤ Real.exp (ε/2)

lemma eyCost.exists (M : ℕ) (hε : 0 < ε) : ∃ p, eyCost M ε p := by
  obtain ⟨p,hp,he⟩ := eyCost_choose M (show 0 < ε/2 by positivity)
  exact ⟨p,hp,he⟩

lemma eyCost.upper (hp : eyCost M ε p) (h : eyFrame X σ I M)
    (hx : ∀ x ∈ X, ((I.filter (fun i => ¬P x i)).card:ℝ) ≤ q)
    (hs : ∀ J ⊆ I, eyFork X σ P J → (J.card:ℝ) ≤ z) :
    (X.card:ℝ) ≤ Real.exp (ε*I.card+p*(q+z)) := by
  have hh := zero_le_one.trans hp.large
  have h₀ := eyPay_lower hh hx
  have h₁ := h₀.trans (eyPay_induct h P (Real.exp_pos _).le)
  have he := emPower_exp (by positivity) hp.bound I.card
  have h₂ := (eyTotal_upper hh hs M).trans
    (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  have h₃ := h₁.trans (mul_le_mul he h₂ (eyTotal_pos _ _ _ _ _) (Real.exp_pos _).le)
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-p*q))
  apply h₃.trans
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

lemma eyCost.extract (hp : eyCost M ε p) (h : eyFrame X σ I M)
    (hx : ∀ x ∈ X, ((I.filter (fun i => ¬P x i)).card:ℝ) ≤ q)
    (hz : Real.exp (ε*I.card+p*(q+z)) < (X.card:ℝ)) :
    ∃ J ⊆ I, z < J.card ∧ eyFork X σ P J := by
  by_contra! h'
  exact hz.not_ge (hp.upper h hx (fun J hJ hh =>
    le_of_not_gt (fun hz => h' J hJ hz hh)))

lemma eyFrame.bool {X : Finset (Finset ℕ)} (h : X ⊆ I.powerset) :
    eyFrame X (fun S i => decide (i ∈ S)) I 2 := by
  constructor
  · intro j _ i _ hi x hx y hy
    simp [show i ∉ x from fun ha => hi (mem_powerset.mp (h hx) ha),
      show i ∉ y from fun ha => hi (mem_powerset.mp (h hy) ha)]
  · intro x hx y hy hh
    ext i
    by_cases hi : i ∈ I
    · simpa using hh i hi
    simp [show i ∉ x from fun ha => hi (mem_powerset.mp (h hx) ha),
      show i ∉ y from fun ha => hi (mem_powerset.mp (h hy) ha)]
  intro i _ Y _ _
  exact (card_le_univ _).trans (by simp)

lemma eyCost.bool {U : Finset (Finset ℕ)} (hp : eyCost 2 ε p)
    (h : U ⊆ I.powerset) (hz : Real.exp (ε*I.card+p*z) < (U.card:ℝ)) :
    ∃ J ⊆ I, z < J.card ∧ eyFork U (fun S i => decide (i ∈ S)) (fun _ _ => True) J := by
  apply hp.extract (eyFrame.bool h) (q:=0)
  · simp
  simpa using hz

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emOrd_mono (S : Finset ℕ) : Monotone (ecOrd S) := by
  intro i j h
  exact card_le_card fun _ h' => mem_filter.mpr
    ⟨(mem_filter.mp h').1,(mem_filter.mp h').2.trans_le h⟩

lemma emOrd_le (S : Finset ℕ) (u : ℕ) : ecOrd S u ≤ S.card := card_filter_le _ _

lemma emOrd_image (S : Finset ℕ) : S.image (ecOrd S) = range S.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (ecOrd_lt ht)
  rw [card_range,card_image_of_injOn (ecOrd_inj S)]

lemma emPad_mem (v : ℕ) (hi : i < S.card) : efPad v S i ∈ S := by
  have he : i ∈ S.image (ecOrd S) := by rw [emOrd_image];exact mem_range.mpr hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  rwa [efPad.get v ht]

lemma emPad_ord (v : ℕ) (hi : i < S.card) : ecOrd S (efPad v S i) = i := by
  have he : i ∈ S.image (ecOrd S) := by rw [emOrd_image];exact mem_range.mpr hi
  obtain ⟨t,ht,rfl⟩ := mem_image.mp he
  rw [efPad.get v ht]

lemma emPad_lt (v : ℕ) (hi : i < S.card) (t : ℕ) : efPad v S i < t ↔ i < ecOrd S t := by
  constructor
  · intro h
    simpa [emPad_ord v hi] using ecOrd_strict (emPad_mem v hi) h
  intro h
  by_contra! h'
  exact h.not_ge ((emOrd_mono _ h').trans_eq (emPad_ord v hi))

lemma emPad_gap (v : ℕ) (hi : i < j) (hj : j < S.card) : efPad v S i < efPad v S j :=
  (emPad_lt _ (hi.trans hj) _).mpr (hi.trans_eq (emPad_ord v hj).symm)

lemma emSlots_ord (B : Finset ℕ) (x : ℝ) (hu : u ≤ t) (hv : t ≤ v) :
    ecOrd (emSlots B u v x) t = (emSlots B u t x).card := by
  unfold ecOrd
  congr 1
  ext i
  simp only [mem_filter,emSlots,mem_Ico]
  constructor
  · exact fun ⟨⟨⟨h,_⟩,hf⟩,h'⟩ => ⟨⟨h,h'⟩,hf⟩
  exact fun ⟨⟨h,h'⟩,hf⟩ => ⟨⟨⟨h,h'.trans_le hv⟩,hf⟩,h'⟩

lemma emSlots_length (B : Finset ℕ) (x : ℝ) (u v : ℕ) :
    (emSlots B u v x).card ≤ v-u := (card_filter_le _ _).trans_eq (Nat.card_Ico _ _)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

noncomputable def emTick (B : Finset ℕ) (u v : ℕ) (x : ℝ) (i : ℕ) :=
  efPad v (emSlots B u v x) i

noncomputable def emGlyph (B : Finset ℕ) (u v : ℕ) (x : ℝ) (i : ℕ) :=
  (emTick B u v x i, emBias B (emTick B u v x i) x)

lemma emTick_mem (hi : i < (emSlots B u v x).card) : emTick B u v x i ∈ emSlots B u v x :=
  emPad_mem _ hi

lemma emTick_range (hi : i < (emSlots B u v x).card) :
    u ≤ emTick B u v x i ∧ emTick B u v x i < v :=
  mem_Ico.mp (mem_filter.mp (emTick_mem hi)).1

lemma emTick_count (hi : i < (emSlots B u v x).card) :
    (emSlots B u (emTick B u v x i) x).card = i := by
  obtain ⟨hl,hr⟩ := emTick_range hi
  rw [←emSlots_ord _ _ hl hr.le]
  exact emPad_ord v hi

lemma emTick_order (ht : t ∈ emSlots B u v x) (hi : i < (emSlots B u v x).card)
    (hh : t < emTick B u v x i) : ecOrd (emSlots B u v x) t < i :=
  (ecOrd_strict ht hh).trans_eq (emPad_ord v hi)

lemma emTick_tail (hi : i < (emSlots B u v x).card) :
    (emSlots B u v x).card ≤ i+(v-emTick B u v x i) := by
  obtain ⟨hl,hr⟩ := emTick_range hi
  rw [emSlots_split hl hr.le,emTick_count hi]
  exact Nat.add_le_add_left (emSlots_length _ _ _ _) _

lemma emGlyph_inv (ht : t ∈ emSlots B u v x)
    (h : emGlyph B u v x (ecOrd (emSlots B u v x) t) =
       emGlyph B u v y (ecOrd (emSlots B u v x) t)) :
    emTick B u v y (ecOrd (emSlots B u v x) t) = t ∧ emBias B t x = emBias B t y := by
  rw [emGlyph,emGlyph,emTick,efPad.get v ht] at h
  obtain ⟨ht',he⟩ := Prod.mk.inj h
  exact ⟨ht'.symm,by rwa [←ht'] at he⟩

lemma emGlyph_link (hx : i < (emSlots B u v x).card) (hy : i < (emSlots B u v y).card)
    (h₀ : emState B u x = emState B u y)
    (hh : ∀ j < i, emGlyph B u v x j = emGlyph B u v y j)
    (h₁ : t ≤ emTick B u v x i) (h₂ : t ≤ emTick B u v y i) :
    emLink B u t x y := by
  refine ⟨h₀,?_⟩
  intro l hl
  obtain ⟨hl,ht⟩ := mem_Ico.mp hl
  by_cases hn : emBias B l x ≠ 0
  · have hs : l ∈ emSlots B u v x :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,(ht.trans_le h₁).trans (emTick_range hx).2⟩,hn⟩
    exact (emGlyph_inv hs (hh _ (emTick_order hs hx (ht.trans_le h₁)))).2
  by_cases hn' : emBias B l y ≠ 0
  · have hs : l ∈ emSlots B u v y :=
      mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,(ht.trans_le h₂).trans (emTick_range hy).2⟩,hn'⟩
    exact (emGlyph_inv hs (hh _ (emTick_order hs hy (ht.trans_le h₂))).symm).2.symm
  exact (not_ne_iff.mp hn).trans (not_ne_iff.mp hn').symm

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

lemma emGlyph_diff (hx : i < (emSlots B u v x).card) (hy : i < (emSlots B u v y).card)
    (hh : ∀ j < i, emGlyph B u v x j = emGlyph B u v y j)
    (he : emGlyph B u v x i ≠ emGlyph B u v y i)
    (ht : emTick B u v x i ≤ emTick B u v y i) :
    emBias B (emTick B u v x i) x ≠ emBias B (emTick B u v x i) y := by
  intro h
  rcases ht.eq_or_lt with h'|h'
  · apply he
    rw [emGlyph,emGlyph,h,h']
  have hn := (mem_filter.mp (emTick_mem hx)).2
  have hs : emTick B u v x i ∈ emSlots B u v y :=
    mem_filter.mpr ⟨mem_Ico.mpr (emTick_range hx),h ▸ hn⟩
  have hi := emTick_order hs hy h'
  have hg := (emGlyph_inv hs (hh _ hi).symm).1
  have hh' := emPad_gap v hi hx
  exact hh'.ne hg

lemma emGlyph_before (hx : k ≤ (emSlots B u v x).card) (hy : k ≤ (emSlots B u v y).card)
    (hh : emLink B u t x y) (hi : i < k) (ht : emTick B u v x i < t) :
    emGlyph B u v x i = emGlyph B u v y i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hx' := hi.trans_le hx
    have hy' := hi.trans_le hy
    have hp : ∀ j < i, emGlyph B u v x j = emGlyph B u v y j :=
      fun j hj => ih j hj (hj.trans hi) ((emPad_gap v hj hx').trans ht)
    by_contra he
    rcases le_total (emTick B u v x i) (emTick B u v y i) with h|h
    · exact emGlyph_diff hx' hy' hp he h
        (hh.2 _ (mem_Ico.mpr ⟨(emTick_range hx').1,ht⟩))
    exact emGlyph_diff hy' hx' (fun j hj => (hp j hj).symm) (Ne.symm he) h
      (hh.2 _ (mem_Ico.mpr ⟨(emTick_range hy').1,h.trans_lt ht⟩)).symm

lemma emGlyph_count (hh : emLink B u t x y) :
    (emSlots B u t x).card = (emSlots B u t y).card := by
  congr 1
  exact filter_congr fun j hj => by rw [hh.2 _ hj]

lemma emLink_mono (hh : emLink B u t x y) (hv : v ≤ t) : emLink B u v x y :=
  ⟨hh.1,fun j hj => hh.2 j (Ico_subset_Ico_right hv hj)⟩

lemma emLink_symm (hh : emLink B u t x y) : emLink B u t y x :=
  ⟨hh.1.symm,fun j hj => (hh.2 _ hj).symm⟩

end

section
open Finset Filter
open scoped Classical
variable {α β : Type}
    {X Y Z : Finset α} {S T U V W I J : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {M : ℕ}
    {f : Finset ℕ → α} {σ : α → ℕ → β} {P : α → ℕ → Prop}

def eyFlip (S : Finset ℕ) (i : ℕ) := if i ∈ S then S.erase i else insert i S

lemma eyFlip_mem (S : Finset ℕ) (i : ℕ) : i ∈ eyFlip S i ↔ i ∉ S := by
  by_cases h : i ∈ S <;> simp [eyFlip,h]

lemma eyFlip_other (S : Finset ℕ) (h : j ≠ i) : j ∈ eyFlip S i ↔ j ∈ S := by
  by_cases hi : i ∈ S <;> simp [eyFlip,hi,h]

lemma eyFlip_flip (S : Finset ℕ) (i : ℕ) : eyFlip (eyFlip S i) i = S := by
  ext j
  by_cases h : j = i
  · subst j
    simp [eyFlip_mem]
  rw [eyFlip_other _ h,eyFlip_other _ h]

lemma eyFlip_sub (hs : S ⊆ I) (hi : i ∈ I) : eyFlip S i ⊆ I := by
  unfold eyFlip
  split
  · exact (erase_subset _ _).trans hs
  exact insert_subset hi hs

lemma eyFlip_same (S : Finset ℕ) (i : ℕ) : eySame S (eyFlip S i) i :=
  fun _ hj => (eyFlip_other S hj.ne).symm

lemma eySame.symm (h : eySame S T i) : eySame T S i :=
  fun _ hj => (h _ hj).symm

lemma eySame.trans (h : eySame S T i) (h' : eySame T U i) : eySame S U i :=
  fun _ hj => (h _ hj).trans (h' _ hj)

lemma eySame.mono (h : eySame S T i) (hj : j ≤ i) : eySame S T j :=
  fun _ hl => h _ (hl.trans_le hj)

lemma eySame.refl (S : Finset ℕ) (i : ℕ) : eySame S S i := fun _ _ => Iff.rfl

lemma eyTree.sibling (h : eyTree σ P I f) (hs : S ⊆ I) (hi : i ∈ I) :
    σ (f S) i ≠ σ (f (eyFlip S i)) i := by
  rw [ne_eq,h.split _ hs _ (eyFlip_sub hs hi) i hi (eyFlip_same _ _),eyFlip_mem]
  tauto

lemma eyTree.matching (h : eyTree σ P I f) (hs : S ⊆ I) (ht : T ⊆ I)
    (hi : i ∈ I) (hh : eySame S T i) :
    σ (f T) i = σ (f S) i ∨ σ (f T) i = σ (f (eyFlip S i)) i := by
  rw [h.split _ ht _ hs _ hi hh.symm,
    h.split _ ht _ (eyFlip_sub hs hi) _ hi (hh.symm.trans (eyFlip_same S _)),eyFlip_mem]
  tauto

lemma eyTree.restrict {g : Finset ℕ → Finset ℕ} (h : eyTree σ P I f)
    (hJ : J ⊆ I) (hg : eyTree (fun S i => decide (i ∈ S)) (fun _ _ => True) J g)
    (he : ∀ S ⊆ J, g S ⊆ I) : eyTree σ P J (f ∘ g) := by
  have hh (S) (hs : S ⊆ J) (T) (ht : T ⊆ J) (i) (hi : i ∈ J) (h' : eySame S T i) :
      eySame (g S) (g T) i :=
    fun j hj => by simpa using hg.past _ hs _ ht _ hi h' j hj
  refine ⟨fun _ hs _ hi => h.good _ (he _ hs) _ (hJ hi),
    fun _ hs _ ht _ hi h' => h.past _ (he _ hs) _ (he _ ht) _ (hJ hi) (hh _ hs _ ht _ hi h'),?_⟩
  intro S hs T ht i hi h'
  rw [Function.comp_apply,Function.comp_apply,
    h.split _ (he _ hs) _ (he _ ht) i (hJ hi) (hh _ hs _ ht _ hi h')]
  simpa using hg.split _ hs _ ht i hi h'

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

def emReady (B : Finset ℕ) (u v k G K H : ℕ) (x : ℝ) (i : ℕ) :=
  i+H ≤ k ∧ ∀ h ≤ H, G*(emSlots B (emTick B u v x i) (emTick B u v x i+h) x).card ≤ h+K

structure emForest (B : Finset ℕ) (u v k G K H : ℕ) (I : Finset ℕ)
    (f : Finset ℕ → ℝ) : Prop where
  range : I ⊆ Finset.range k
  length : ∀ S ⊆ I, k ≤ (emSlots B u v (f S)).card
  root : ∀ S ⊆ I, ∀ T ⊆ I, emState B u (f S) = emState B u (f T)
  tree : eyTree (emGlyph B u v) (emReady B u v k G K H) I f

noncomputable def emMark (B : Finset ℕ) (u v : ℕ) (f : Finset ℕ → ℝ)
    (S : Finset ℕ) (i : ℕ) :=
  min (emTick B u v (f S) i) (emTick B u v (f (eyFlip S i)) i)

lemma emMark_tick (B : Finset ℕ) (u v : ℕ) (f : Finset ℕ → ℝ) (S : Finset ℕ) (i : ℕ) :
    emMark B u v f S i ≤ emTick B u v (f S) i := min_le_left _ _

lemma emMark_flip (B : Finset ℕ) (u v : ℕ) (f : Finset ℕ → ℝ) (S : Finset ℕ) (i : ℕ) :
    emMark B u v f (eyFlip S i) i = emMark B u v f S i := by
  rw [emMark,emMark,eyFlip_flip,min_comm]

lemma emForest.valid (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I) :
    i < (emSlots B u v (f S)).card := (mem_range.mp (F.range hi)).trans_le (F.length _ hs)

lemma emForest.minimum (F : emForest B u v k G K H I f) (hs : S ⊆ I) (ht : T ⊆ I)
    (hi : i ∈ I) (hh : eySame S T i) :
    emMark B u v f S i ≤ emTick B u v (f T) i := by
  rcases F.tree.matching hs ht hi hh with h|h
  · exact (min_le_left _ _).trans_eq (congrArg Prod.fst h.symm)
  exact (min_le_right _ _).trans_eq (congrArg Prod.fst h.symm)

lemma emForest.prior (F : emForest B u v k G K H I f) (hs : S ⊆ I) (ht : T ⊆ I)
    (hi : i ∈ I) (hh : eySame S T i) :
    emMark B u v f S i ≤ emMark B u v f T i :=
  le_min (F.minimum hs ht hi hh)
    (F.minimum hs (eyFlip_sub ht hi) hi (hh.trans (eyFlip_same _ _)))

lemma emForest.fixed (F : emForest B u v k G K H I f) (hs : S ⊆ I) (ht : T ⊆ I)
    (hi : i ∈ I) (hh : eySame S T i) :
    emMark B u v f S i = emMark B u v f T i :=
  le_antisymm (F.prior hs ht hi hh) (F.prior ht hs hi hh.symm)

lemma emForest.start (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I) :
    u ≤ emMark B u v f S i :=
  le_min (emTick_range (F.valid hs hi)).1
    (emTick_range (F.valid (eyFlip_sub hs hi) hi)).1

lemma emForest.end_time (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I) :
    emMark B u v f S i < v :=
  (emMark_tick _ _ _ _ _ _).trans_lt (emTick_range (F.valid hs hi)).2

lemma emForest.after (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hj : j < i) : emTick B u v (f S) j < emMark B u v f S i := by
  have he : emTick B u v (f S) j = emTick B u v (f (eyFlip S i)) j :=
    congrArg Prod.fst (F.tree.past _ hs _ (eyFlip_sub hs hi) i hi (eyFlip_same S _) j hj)
  apply lt_min (emPad_gap v hj (F.valid hs hi))
  apply he.trans_lt
  exact emPad_gap v hj (F.valid (eyFlip_sub hs hi) hi)

lemma emForest.order (F : emForest B u v k G K H I f) (hs : S ⊆ I) :
    StrictMonoOn (emMark B u v f S) (I : Set ℕ) :=
  fun _ _ _ hi hj => (emMark_tick _ _ _ _ _ _).trans_lt (F.after hs hi hj)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

lemma emForest.slot (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (ht : t ∈ emSlots B u v (f S)) (hm : emMark B u v f S i ≤ t) :
    emTick B u v (f S) i ≤ t := by
  by_contra! h
  have hh := F.after hs hi (emTick_order ht (F.valid hs hi) h)
  rw [emTick,efPad.get v ht] at hh
  exact hh.not_ge hm

lemma emForest.count (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I) :
    (emSlots B u (emMark B u v f S i) (f S)).card = i := by
  have h := F.valid hs hi
  have he : emSlots B u (emMark B u v f S i) (f S) =
      emSlots B u (emTick B u v (f S) i) (f S) := by
    refine Subset.antisymm (emSlots_mono le_rfl (emMark_tick _ _ _ _ _ _) _ _) ?_
    intro t ht
    obtain ⟨hl,hh⟩ := mem_Ico.mp (mem_filter.mp ht).1
    have hh' := emSlots_mono le_rfl (emTick_range h).2.le B (f S) ht
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hl,lt_of_not_ge (fun hp =>
      hh.not_ge (F.slot hs hi hh' hp))⟩,(mem_filter.mp ht).2⟩
  rw [he,emTick_count h]

lemma emForest.room (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I) :
    emMark B u v f S i+H ≤ v := by
  have h := F.valid hs hi
  have := emTick_tail h
  have := (emTick_range h).2
  have := F.length _ hs
  have := (F.tree.good _ hs i hi).1
  have := emMark_tick B u v f S i
  omega

lemma emForest.rate (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hh : h ≤ H) :
    let t := emMark B u v f S i
    G*(emSlots B t (t+h) (f S)).card ≤ h+K := by
  intro t
  let j := emTick B u v (f S) i
  have he : t ≤ j := emMark_tick _ _ _ _ _ _
  have hx : t+H ≤ v := F.room hs hi
  have ht : u ≤ t := F.start hs hi
  have hs' : emSlots B t (t+h) (f S) ⊆ emSlots B j (j+h) (f S) := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hw).1
    have h₃ : t+h ≤ v := by omega
    have h₄ : j ≤ w := F.slot hs hi (emSlots_mono ht h₃ _ _ hw) h₁
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₄,by omega⟩,(mem_filter.mp hw).2⟩
  exact (Nat.mul_le_mul_left _ (card_le_card hs')).trans ((F.tree.good _ hs i hi).2 _ hh)

lemma emForest.history (F : emForest B u v k G K H I f) (hs : S ⊆ I) (ht : T ⊆ I)
    (hi : i ∈ I) (hh : eySame S T i) :
    emLink B u (emMark B u v f S i) (f S) (f T) :=
  emGlyph_link (F.valid hs hi) (F.valid ht hi) (F.root _ hs _ ht)
    (F.tree.past _ hs _ ht i hi hh) (emMark_tick _ _ _ _ _ _) (F.minimum hs ht hi hh)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

def emReadyRate (B : Finset ℕ) (g : ℕ) := (g+1)*(4*emLag B+1)

lemma emReadyRate_big (B : Finset ℕ) (g : ℕ) : emLag B+1 ≤ emReadyRate B g := by
  unfold emReadyRate
  nlinarith

lemma emForest.delta (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I) :
    let t := emMark B u v f S i
    emBias B t (f S) ≠ emBias B t (f (eyFlip S i)) := by
  intro t
  have ha := F.valid hs hi
  have hb := F.valid (eyFlip_sub hs hi) hi
  have hp := F.tree.past _ hs _ (eyFlip_sub hs hi) i hi (eyFlip_same S _)
  have he := F.tree.sibling hs hi
  rcases le_total (emTick B u v (f S) i) (emTick B u v (f (eyFlip S i)) i) with h|h
  · rw [show t = _ from min_eq_left h]
    exact emGlyph_diff ha hb hp he h
  rw [show t = _ from min_eq_right h]
  exact (emGlyph_diff hb ha (fun _ hj => (hp _ hj).symm) (Ne.symm he) h).symm

lemma emForest.genuine (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H) :
    emDistinct (f S) (f (eyFlip S i)) (emMark B u v f S i) (emHorizon B K) :=
  emLink_distinct hr (F.start hs hi)
    (F.history hs (eyFlip_sub hs hi) hi (eyFlip_same S _)) (F.delta hs hi)
    ((Nat.mul_le_mul_right _ hG).trans (F.rate hs hi hH))

lemma emSlots_near (hr : ∀ b ∈ B, 2 ≤ b) (u v : ℕ) (x : ℝ) :
    (epfSupport B u v x).card ≤ emLag B*((emSlots B u v x).card+1) :=
  (card_le_card (emNear_subset hr _ _ _)).trans
    ((efBefore.card _ _).trans (Nat.mul_le_mul_left _ (card_insert_le _ _)))

lemma emForest.both (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emReadyRate B m ≤ G) (hh : h ≤ H) :
    let t := emMark B u v f S i
    m*((epfSupport B t (t+h) (f S)).card +
      (epfSupport B t (t+h) (f (eyFlip S i))).card) ≤
      h+(K+m*(2*emLag B)) := by
  intro t
  have hp : 2*m*emLag B ≤ G := by
    apply le_trans _ hG
    unfold emReadyRate
    nlinarith
  have ha := F.rate hs hi hh
  have hb := F.rate (eyFlip_sub hs hi) hi hh
  simp only [emMark_flip] at hb
  have hg (x) := Nat.mul_le_mul_left m (emSlots_near hr t (t+h) x)
  have hd (x) := Nat.mul_le_mul_right (emSlots B t (t+h) x).card hp
  dsimp [t] at *
  linarith only [ha,hb,hg (f S),hg (f (eyFlip S i)),hd (f S),hd (f (eyFlip S i))]

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

noncomputable def emPositions (B : Finset ℕ) (u v : ℕ) (f : Finset ℕ → ℝ)
    (I J : Finset ℕ) :=
  I.powerset.biUnion fun S => J.image (emMark B u v f S)

lemma emPositions_mem :
    t ∈ emPositions B u v f I J ↔
      ∃ S ⊆ I, ∃ i ∈ J, emMark B u v f S i = t := by
  simp [emPositions]

def emLocal (S : Finset ℕ) (H : ℕ) (A : ℕ → ℕ) :=
  ∀ t h : ℕ, h ≤ H → (S ∩ Ico t (t+h)).card ≤ A h

lemma emPhase1.positions (hP : emPhase1 B m) (hr : ∀ b ∈ B, 2 ≤ b)
    (K : ℕ) : ∃ C : ℕ, ∀ {u v k G H : ℕ} {I : Finset ℕ} {f : Finset ℕ → ℝ},
    emForest B u v k G K H I f → emReadyRate B m ≤ G → emHorizon B K ≤ H →
    emLocal (emPositions B u v f I I) H (fun h => C*emSmall h) := by
  obtain ⟨C,hC⟩ := hP (emHorizon B K) (K+m*(2*emLag B))
  refine ⟨C,?_⟩
  intro u v k G H I f F hg hH t h hh
  apply hC t h _ inter_subset_right
  intro j hj
  obtain ⟨S,hs,i,hi,rfl⟩ := emPositions_mem.mp (mem_inter.mp hj).1
  exact ⟨_,_,F.genuine hs hi hr ((emReadyRate_big _ _).trans hg) hH,
    fun _ h' => F.both hs hi hr hg (h'.trans hh)⟩

lemma emLocal.path {A : ℕ → ℕ}
    (hl : emLocal (emPositions B u v f I J) H A)
    (F : emForest B u v k G K H I f) (hJ : J ⊆ I) (hs : S ⊆ I)
    (t : ℕ) (hh : h ≤ H) :
    (J.filter fun i => emMark B u v f S i ∈ Ico t (t+h)).card ≤ A h := by
  apply le_trans _ (hl t h hh)
  apply card_le_card_of_injOn (emMark B u v f S)
  · intro j hj
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    exact mem_inter.mpr ⟨emPositions_mem.mpr ⟨S,hs,j,hj,rfl⟩,hh⟩
  exact (F.order hs).injOn.mono (by intro j hj;exact hJ (mem_filter.mp hj).1)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

lemma emPartition (I : Finset ℕ) (h : ∀ t ∈ I, i ≤ t) (j : ℕ) :
    I = (I ∩ Ico i j) ∪ I.filter (j ≤ ·) := by
  ext t
  simp only [mem_union,mem_inter,mem_Ico,mem_filter]
  constructor
  · intro ht
    rcases lt_or_ge t j with h'|h'
    · exact Or.inl ⟨ht,h _ ht,h'⟩
    exact Or.inr ⟨ht,h'⟩
  exact fun h => h.elim And.left And.left

lemma emPartition_sep (I : Finset ℕ) (i j : ℕ) :
    Disjoint (I ∩ Ico i j) (I.filter (j ≤ ·)) :=
  disjoint_left.mpr fun _ ht hu =>
    (mem_Ico.mp (mem_inter.mp ht).2).2.not_ge (mem_filter.mp hu).2

lemma emMaximal {F : ℕ → ℕ}
    (h : ∀ i ∈ I, ∃ j > i, d*(I ∩ Ico i j).card ≤ ∑ t ∈ T ∩ Ico i j, F t) :
    d*I.card ≤ ∑ t ∈ T, F t := by
  induction I using Finset.strongInductionOn generalizing T with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with h₀|h₀
    · simp [h₀]
    let i := I.min' h₀
    obtain ⟨j,hj,hc⟩ := h i (I.min'_mem h₀)
    let S := I.filter (j ≤ ·)
    let U := T.filter (j ≤ ·)
    have hs : S ⊂ I :=
      ⟨filter_subset _ _,fun h' => hj.not_ge (mem_filter.mp (h' (I.min'_mem h₀))).2⟩
    have hh : d*S.card ≤ ∑ t ∈ U, F t := by
      apply ih S hs
      intro t ht
      obtain ⟨ht,hl⟩ := mem_filter.mp ht
      obtain ⟨k,hk,h'⟩ := h t ht
      refine ⟨k,hk,?_⟩
      have hh : T ∩ Ico t k ⊆ U ∩ Ico t k := by
        intro a ha
        obtain ⟨ha,hb⟩ := mem_inter.mp ha
        exact mem_inter.mpr ⟨mem_filter.mpr ⟨ha,hl.trans (mem_Ico.mp hb).1⟩,hb⟩
      exact (Nat.mul_le_mul_left d (card_le_card (inter_subset_inter_right hs.1))).trans
        (h'.trans (sum_le_sum_of_subset hh))
    have he : I.card = (I ∩ Ico i j).card + S.card :=
      (congrArg Finset.card (emPartition I (fun _ ht => I.min'_le _ ht) j)).trans
        (card_union_of_disjoint (emPartition_sep _ _ _))
    rw [he,Nat.mul_add]
    apply (Nat.add_le_add hc hh).trans
    rw [←sum_union (emPartition_sep T i j)]
    exact sum_le_sum_of_subset (union_subset inter_subset_left (filter_subset _ _))

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

def emMean (I : Finset ℕ) (k m i : ℕ) :=
  ∀ j ≤ k, j-i ≤ m*(I ∩ Ico i j).card

noncomputable def emRegular (I : Finset ℕ) (k m : ℕ) :=
  I.filter (emMean I k m)

lemma emMean_control (I : Finset ℕ) (k m : ℕ) :
    m*(I \ emRegular I k m).card ≤ k := by
  apply le_trans (b:=∑ _ ∈ range k, (1:ℕ)) _ (by simp)
  apply emMaximal
  intro i hi
  obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
  have hh : ¬emMean I k m i := fun h => hx (mem_filter.mpr ⟨hi,h⟩)
  unfold emMean at hh
  push Not at hh
  obtain ⟨j,hj,h⟩ := hh
  refine ⟨j,by omega,?_⟩
  have he : range k ∩ Ico i j = Ico i j := inter_eq_right.mpr
    (fun t ht => mem_range.mpr ((mem_Ico.mp ht).2.trans_le hj))
  rw [he,sum_const,smul_eq_mul,mul_one,Nat.card_Ico]
  exact (Nat.mul_le_mul_left m (card_le_card (inter_subset_inter_right sdiff_subset))).trans h.le

lemma emForest.limit (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hh : h ≤ H) :
    let t := emMark B u v f S i
    i+(emSlots B t (t+h) (f S)).card ≤ k := by
  have h₀ := (F.tree.good _ hs i hi).1
  intro t
  have := emSlots_length B (f S) t (t+h)
  omega

lemma emForest.finish (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hh : h ≤ H) :
    let t := emMark B u v f S i
    ecOrd (emSlots B u v (f S)) (t+h) = i+(emSlots B t (t+h) (f S)).card := by
  intro t
  have ht : u ≤ t := F.start hs hi
  have hv : t+h ≤ v := (Nat.add_le_add_left hh _).trans (F.room hs hi)
  rw [emSlots_ord _ _ (by omega) hv,emSlots_split ht (Nat.le_add_right _ _),F.count hs hi]

lemma emForest.measured (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hm : emMean I k m i) (hh : h ≤ H) {A : ℕ → ℕ}
    (ht : emLocal (emPositions B u v f I I) H A) :
    let t := emMark B u v f S i
    (emSlots B t (t+h) (f S)).card ≤ m*A h := by
  intro t
  let j := i+(emSlots B t (t+h) (f S)).card
  have hc : (emSlots B t (t+h) (f S)).card ≤ m*(I ∩ Ico i j).card := by
    have := hm j (F.limit hs hi hh)
    simpa [j] using this
  apply hc.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (ht.path F Subset.rfl hs t hh)
  apply card_le_card
  intro s h'
  obtain ⟨hs',hl⟩ := mem_inter.mp h'
  obtain ⟨hl,hu'⟩ := mem_Ico.mp hl
  have hk : t ≤ emMark B u v f S s :=
    F.order hs |>.monotoneOn hi hs' hl
  have hx : emTick B u v (f S) s < t+h := (emPad_lt _ (F.valid hs hs') _).mpr
    (hu'.trans_eq (F.finish hs hi hh).symm)
  exact mem_filter.mpr ⟨hs',mem_Ico.mpr ⟨hk,(emMark_tick _ _ _ _ _ _).trans_lt hx⟩⟩

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

lemma emSmall_pos (h : ℕ) : 1 ≤ emSmall h := Nat.two_pow_pos _
lemma emWeight_pos (h : ℕ) : 1 ≤ emWeight h := Nat.two_pow_pos _
lemma emWeight_mono : Monotone emWeight := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.log_mono_right
      (Nat.add_le_add_right (Nat.log_mono_right h) _)))

lemma emForest.both_regular (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hr : ∀ b ∈ B, 2 ≤ b) (hm : emMean I k m i) (hh : h ≤ H)
    (ht : emLocal (emPositions B u v f I I) H (fun h => C*emSmall h)) :
    let t := emMark B u v f S i
    (epfSupport B t (t+h) (f S)).card + (epfSupport B t (t+h) (f (eyFlip S i))).card ≤
      (2*emLag B*(m*C+1))*emSmall h := by
  intro t
  have ha := F.measured hs hi hm hh ht
  have hb := F.measured (eyFlip_sub hs hi) hi hm hh ht
  simp only [emMark_flip] at hb
  apply (Nat.add_le_add (emSlots_near hr _ _ _) (emSlots_near hr _ _ _)).trans
  unfold t
  linarith only [Nat.mul_le_mul_left (emLag B) ha, Nat.mul_le_mul_left (emLag B) hb,
    Nat.mul_le_mul_left (emLag B) (emSmall_pos h)]

lemma emPhase2.positions (hP : emPhase1 B r) (hQ : emPhase2 B) (hr : ∀ b ∈ B, 2 ≤ b)
    (K m : ℕ) : ∃ C : ℕ, ∀ {u v k G H : ℕ} {I : Finset ℕ} {f : Finset ℕ → ℝ},
    emForest B u v k G K H I f → emReadyRate B r ≤ G → emHorizon B K ≤ H →
    emLocal (emPositions B u v f I (emRegular I k m)) H
      (fun h => 2^(C*emWeight h)) := by
  obtain ⟨D,hD⟩ := hP.positions hr K
  obtain ⟨C,hC⟩ := hQ (emHorizon B K) (2*emLag B*(m*D+1))
  refine ⟨C,?_⟩
  intro u v k G H I f F hg hH t h hh
  apply hC t h _ inter_subset_right
  intro j hj
  obtain ⟨S,hs,i,hi,rfl⟩ := emPositions_mem.mp (mem_inter.mp hj).1
  obtain ⟨hi,hm⟩ := mem_filter.mp hi
  exact ⟨_,_,F.genuine hs hi hr ((emReadyRate_big _ _).trans hg) hH,
    fun _ h' => F.both_regular hs hi hr hm (h'.trans hh) (hD F hg hH)⟩

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {R : ℕ}

lemma emPair_err (hb : 2 ≤ b) (hx : ∀ i, t+w ≤ epfTime b i → epfTime b i < t+R → epfDigit b i x = epfDigit b i y)
    (hl : 1 ≤ (2:ℝ)^(t+C)*|x-y|) (hw : w ≤ R) (hk : k+2+C ≤ R) :
    let q := epfQ b (t+w)
    let z := (ecRound b (t+w) x y).natAbs
    0 < z ∧ (2:ℝ)^(k+2)*|q*|x-y|-(z:ℝ)| ≤ q*|x-y| := by
  intro q z
  have he := epfRem_close hb (Nat.add_le_add_left hw t) hx
  rw [epfRem_sub] at he
  have h1 : |q*|x-y|-(z:ℝ)| ≤ |q*(x-y)-ecRound b (t+w) x y| := by
    simpa only [abs_mul,Nat.abs_cast,Nat.cast_natAbs,Int.cast_abs,z] using
      abs_abs_sub_abs_le_abs_sub (q*(x-y)) (ecRound b (t+w) x y:ℝ)
  have h2 : (2:ℝ)^(k+2)*|q*|x-y|-(z:ℝ)| ≤ q*|x-y| := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(t+C) by positivity)
    rw [←mul_assoc,←pow_add]
    apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (by omega : t+C+(k+2) ≤ t+R)) h1 (abs_nonneg _) (by positivity)).trans
    apply he.trans
    exact (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) q) hl).trans_eq (by ring)
  refine ⟨?_,h2⟩
  have hq : 0 < q := epfQ_pos hb _
  have hz : 0 < |x-y| := pos_of_mul_pos_right (by linarith : 0 < (2:ℝ)^(t+C)*|x-y|)
    (by positivity)
  have h3 := epfNear_half h2
  exact Nat.cast_pos.mp (show (0:ℝ) < z by
    linarith only [h3,show (0:ℝ) < q*|x-y| by positivity,le_abs_self (q*|x-y|-(z:ℝ))])

lemma emPair_near (hb : 2 ≤ b) (hb' : 2*b ≤ 2^D)
    (hx : ∀ i, t+w ≤ epfTime b i → epfTime b i < t+R → epfDigit b i x = epfDigit b i y)
    (hu : (2:ℝ)^t*|x-y| ≤ 1) (hl : 1 ≤ (2:ℝ)^(t+C)*|x-y|) (hw : w ≤ R)
    (hk : k+2+C ≤ R) :
    epfNear (epfQ b (t+w)) |x-y| (w+D) k := by
  obtain ⟨hp,he⟩ := emPair_err hb hx hl hw hk
  refine ⟨_,hp,?_,he⟩
  let z := (ecRound b (t+w) x y).natAbs
  have hh : (z:ℝ) ≤ 2*epfQ b (t+w)*|x-y| := by
    have h1 := epfNear_half he
    linarith only [h1,neg_le_abs (epfQ b (t+w)*|x-y|-(z:ℝ)),
      show (0:ℝ) ≤ epfQ b (t+w)*|x-y| by positivity]
  have h2 := epfQ_lt_real hb (t+w)
  rw [pow_add] at h2
  have h3 : 2*(b:ℝ) ≤ 2^D := by exact_mod_cast hb'
  have h4 : 2*(epfQ b (t+w):ℝ)*|x-y| ≤ 2^(w+D) := by
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right h2.le (abs_nonneg (x-y)),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (b:ℝ)*2^w by positivity),
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2:ℝ)^w by positivity)]
  exact_mod_cast hh.trans h4

def emTrial (B : Finset ℕ) (t w R C : ℕ) :=
  ∃ x y : ℝ, emDistinct x y t (C+w) ∧ epfTrace B (t+w) (t+R) x = epfTrace B (t+w) (t+R) y

lemma emTrial.near (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : 2*a ≤ 2^D) (hb' : 2*b ≤ 2^D)
    (haB : a ∈ B) (hbB : b ∈ B) (hx : emTrial B t w R C) (hw : w ≤ R)
    (hk : k+2+(C+w) ≤ R) : epfPairWitness a b (t+w) (w+D) k := by
  obtain ⟨x,y,⟨hu,hl⟩,he⟩ := hx
  rw [mul_comm] at hu hl
  exact epfNear_pair (emPair_near ha ha' (epfTrace_digit ha haB he) hu hl hw hk)
    (emPair_near hb hb' (epfTrace_digit hb hbB he) hu hl hw hk)

def emTests (B : Finset ℕ) (C K : ℕ) :=
  ∀ t u l n : ℕ, 2^(l+evCost K n) ≤ u-t → u-t ≤ 2^(l+n) →
    ¬emTrial B t (2^l) (2^(l+evCost K n)) C ∨ ¬emTrial B u (2^l) (2^(l+evCost K n)) C

lemma emTests_exists (ha : 2 ≤ a) (hb : 2 ≤ b) (haB : a ∈ B) (hbB : b ∈ B)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) (C : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ emTests B C K := by
  obtain ⟨E,hE,hf⟩ := epfPair_fallback_nat ha hb hi
  let D := 2*a+2*b
  have hD : D ≤ 2^D := (Nat.lt_two_pow_self (n := D)).le
  have ha' : 2*a ≤ 2^D := le_trans (Nat.le_add_right _ _) hD
  have hb' : 2*b ≤ 2^D := le_trans (Nat.le_add_left _ _) hD
  let K := E*(D+1)+(C+2)
  have hK : 1 ≤ K := by unfold K; omega
  refine ⟨K,hK,?_⟩
  intro t u l n h1 h2
  let w := 2^l
  let k := E*(w+D)*(n+2)^3
  let R := 2^(l+evCost K n)
  have hw : 1 ≤ w := Nat.two_pow_pos _
  have hw' : w ≤ R := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hk : k+2+(C+w) ≤ R := by
    have hu := evCost_width (n := n) hK hw
    have hd : w+D ≤ (D+1)*w := by nlinarith
    have h4 := Nat.mul_le_mul_right ((n+2)^3) (Nat.mul_le_mul_left E hd)
    have h5 := Nat.mul_le_mul_left (C+2) (show 0 < w*(n+2)^3 by positivity)
    unfold R k
    rw [pow_add]
    change E*(w+D)*(n+2)^3+2+(C+w) ≤ w*2^(evCost K n)
    unfold K at hu ⊢
    linarith only [hu,h4,h5,Nat.zero_le w]
  have htu : t ≤ u := by have := Nat.two_pow_pos (l+evCost K n); omega
  have h4 : u+w-(t+w) = u-t := by omega
  have h5 : E*(w+D) ≤ u+w-(t+w) := by
    have := Nat.mul_le_mul_left (E*(w+D)) (show 0 < (n+2)^3 by positivity)
    have hh : k ≤ R := by omega
    rw [h4]
    exact (by simpa using this : E*(w+D) ≤ k).trans (hh.trans h1)
  have h6 : u+w-(t+w) ≤ (w+D)*2^(n+2) := by
    rw [h4]
    apply h2.trans
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! h
  exact hf (t+w) (u+w) (w+D) (n+2) k (by omega) (by omega) h5 h6 le_rfl
    (emTrial.near ha hb ha' hb' haB hbB h.1 hw' hk)
    (emTrial.near ha hb ha' hb' haB hbB h.2 hw' hk)

end

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {f : Finset ℕ → ℝ} {I J : Finset ℕ} {A H K L G P W : ℕ}

lemma emWeight_fourth (h : ℕ) : emWeight h ^ 4 ≤ Nat.log 2 h + 1 := by
  rw [emWeight,←pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.div_mul_le_self (Nat.log 2 (Nat.log 2 h+1)) 4)).trans
      (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))

lemma emWeight_bound (h : ℕ) : Nat.log 2 (Nat.log 2 h+3)+1 ≤ 8*emWeight h := by
  let k := Nat.log 2 h+1
  let n := Nat.log 2 k
  have hh : k+2 < 2^(n+3) := by
    have hu : k < 2^(n+1) := Nat.lt_pow_succ_log_self (by decide) k
    rw [show n+3=n+1+2 by omega,pow_add]
    unfold k at *
    omega
  have he := Nat.log_lt_of_lt_pow (by omega : k+2 ≠ 0) hh
  have hd : n/4 < 2^(n/4) := Nat.lt_two_pow_self
  change Nat.log 2 (k+2)+1 ≤ 8*2^(n/4)
  omega

lemma emCost_weight (K h : ℕ) :
    evCost K (Nat.log 2 h+1) ≤ (K+4)*8*emWeight h := by
  rw [evCost,mul_assoc]
  exact Nat.mul_le_mul_left _ (emWeight_bound _)

lemma emWeight_large (M : ℕ) :
    ∃ G : ℕ, 1 ≤ G ∧ ∀ h ≥ G, M ≤ emWeight h := by
  let G := 2^(2^(4*M))
  refine ⟨G,Nat.two_pow_pos _,?_⟩
  intro h hh
  have he := Nat.le_log_of_pow_le (by decide : 1 < 2) hh
  have hi : 4*M ≤ Nat.log 2 (Nat.log 2 h+1) := Nat.le_log_of_pow_le (by decide : 1 < 2) (he.trans (Nat.le_succ _))
  apply le_trans Nat.lt_two_pow_self.le
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma emRadii (K L M : ℕ) :
    ∃ G : ℕ, 1 ≤ G ∧ ∀ h ≥ G,
      4*(L+(M*emWeight h^2)*evCost K (Nat.log 2 h+1))+1 ≤ Nat.log 2 h := by
  obtain ⟨G,hG,hg⟩ := emWeight_large (4*L+2+4*M*((K+4)*8))
  refine ⟨G,hG,?_⟩
  intro h hh
  let b := emWeight h
  have h₀ : 1 ≤ b := emWeight_pos _
  have h₁ := Nat.mul_le_mul_left (M*b^2) (emCost_weight K h)
  have h₂ := Nat.mul_le_mul_right (b^3) (hg h hh)
  have h₃ := Nat.mul_le_mul_left (4*L+2) (one_le_pow₀ h₀ (n:=3))
  have h₄ := emWeight_fourth h
  unfold b at *
  linarith only [h₁,h₂,h₃,h₄]

end
