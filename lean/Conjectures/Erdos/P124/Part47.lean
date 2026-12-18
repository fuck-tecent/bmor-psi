import Conjectures.Erdos.P124.Part46
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {W : Finset α} {E : α → α → Prop} {F : α → α}
    {A C D G H K L M N P R d h i j k l m n p r s t u v w : ℕ}
    {B I J S T U V Z : Finset ℕ} {x y z : ℝ} {a b : α → ℕ}
    {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma ezCover_min {τ : ℕ → ℕ} (ht : StrictMonoOn τ (J : Set ℕ)) (hw : 1 ≤ w)
    (hh : ∀ i ∈ J, ∀ j ∈ J, i < j → τ i+(L+w) ≤ τ j ∨ τ j < τ i+w)
    (hj : j ∈ J) :
    ∃ i ∈ J, τ i ≤ τ j ∧ τ j < τ i+w ∧ ∀ l ∈ J, l < i → τ l+L ≤ τ i := by
  let V := J.filter (fun i => τ j < τ i+w)
  have hn : V.Nonempty := ⟨j,mem_filter.mpr ⟨hj,by omega⟩⟩
  let i := V.min' hn
  have hi : i ∈ V := V.min'_mem hn
  obtain ⟨hi',h₀⟩ := mem_filter.mp hi
  have hij : i ≤ j := V.min'_le _ (mem_filter.mpr ⟨hj,by omega⟩)
  refine ⟨i,hi',ht.monotoneOn hi' hj hij,h₀,?_⟩
  intro l hl hli
  have hv : l ∉ V := fun hl' => hli.not_ge (V.min'_le _ hl')
  have hl' : τ l+w ≤ τ j := le_of_not_gt (fun h => hv (mem_filter.mpr ⟨hl,h⟩))
  have := hh _ hl _ hj (hli.trans_le hij)
  omega

lemma ezSelect.cluster (F : emForest B u v k G K H I f) (hJ : J ⊆ I) (hs : S ⊆ I)
    (hw : 1 ≤ w)
    (hh : ∀ i ∈ J, ∀ j ∈ J, i < j →
      emMark B u v f S i+(L+w) ≤ emMark B u v f S j ∨
      emMark B u v f S j < emMark B u v f S i+w) :
    J.card ≤ (ezSelect B u v L J f S).card*w := by
  let τ := emMark B u v f S
  let A := ezSelect B u v L J f S
  have ht : StrictMonoOn τ (J : Set ℕ) := (F.order hs).mono hJ
  have he : J.image τ ⊆ A.biUnion (fun i => Ico (τ i) (τ i+w)) := by
    intro t ht'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht'
    obtain ⟨i,hi,h₁,h₂,h₃⟩ := ezCover_min ht hw hh hj
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,h₃⟩,mem_Ico.mpr ⟨h₁,h₂⟩⟩
  rw [←card_image_of_injOn ht.injOn]
  apply (card_le_card he).trans
  apply card_biUnion_le.trans
  simp [A]

lemma ezSelect.upper (F : emForest B u v k G K H I f) (hJ : J ⊆ I)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H)
    (hc : emCharges B (emHorizon B K) A L) (hb : ezAdmits B u v k P D I f)
    (hw : 1 ≤ w)
    (hh : ∀ S ⊆ I, ∀ i ∈ J, ∀ j ∈ J, i < j →
      emMark B u v f S i+(L+w) ≤ emMark B u v f S j ∨
      emMark B u v f S j < emMark B u v f S i+w) :
    A*J.card ≤ (6*P+A*(4*D+2))*w := by
  have ht := (ezSelect.fixed F hJ L).total F hr hG hH hc (ezSelect.apart _ _ _ _ _ _ _) hb
  have hl := sum_le_sum (s:=I.powerset) (fun _ hs =>
    ezSelect.cluster F hJ (mem_powerset.mp hs) hw (hh _ (mem_powerset.mp hs)))
  rw [sum_const,smul_eq_mul,←sum_mul] at hl
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr I.powerset_nonempty)
  linarith only [Nat.mul_le_mul_left A hl,Nat.mul_le_mul_right w ht]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {r g d K L W : ℕ} {M : efsMeta} {t' : ℝ → ℕ} {J : Finset ℕ}
    {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}

lemma ejRun.disjoint (h : ejRun X t' u v W r J a' b' f σ)
    (F : ℕ → Finset ℕ) (hs : ∀ i ∈ J, F i ⊆ Ico (a' i) (b' i))
    (ht : ∀ i ∈ J, F i ⊆ S) :
    ∑ i ∈ J, (F i).card ≤ S.card := by
  have he (i) (hi : i ∈ J) (j) (hj : j ∈ J) (hh : i < j) : Disjoint (F i) (F j) := by
    apply disjoint_left.mpr
    intro w hw hw'
    exact (mem_Ico.mp (hs i hi hw)).2.not_ge ((h.order _ hi _ hj hh).trans
      (mem_Ico.mp (hs j hj hw')).1)
  have hd : (J : Set ℕ).PairwiseDisjoint F := by
    intro i hi j hj hh
    rcases hh.lt_or_gt with h'|h'
    · exact he _ hi _ hj h'
    exact (he _ hj _ hi h').symm
  rw [←card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr ht)

noncomputable def ejMask (σ : Fin r → ℤ) (f : Fin r → ℝ) (i : Fin r) :=
  if σ i = 0 then 0 else f i

lemma ejMask.angle (s : Fin r → ℤ) (f : Fin r → ℝ) :
    emAngle s (ejMask s f) = emAngle s f := by
  apply sum_congr rfl
  intro i _
  by_cases h : s i = 0 <;> simp [ejMask,h]

lemma ejMask.fire {s : Fin r → ℤ} {i : Fin r} (h : epfFires B (ejMask s f i) w) :
    s i ≠ 0 ∧ epfFires B (f i) w := by
  by_cases h' : s i = 0
  · obtain ⟨b,hb,n,hn,h₀⟩ := h
    norm_num [ejMask,h',epfDigit,epfRound] at h₀
  exact ⟨h',by simpa [ejMask,h'] using h⟩

lemma ejRun.row_sum (h : ejRun X t' u v W r J a' b' f σ)
    (he : efsStage B u v g d K L X t' M) (i : Fin r) :
    ∑ j ∈ J, (epfSupport B (a' j) (b' j) (ejMask (σ j) f i)).card ≤ M.h+W := by
  let S := epfSupport B u (t' (f i)) (f i) ∪ Ico (t' (f i)) (t' (f i)+W)
  have hc : S.card ≤ M.h+W :=
    (card_union_le _ _).trans (Nat.add_le_add (he.hidden _ (h.rows i)) (by simp))
  apply le_trans _ hc
  apply h.disjoint _ (fun _ _ => filter_subset _ _)
  intro j hj l hl
  obtain ⟨ht,hf⟩ := mem_filter.mp hl
  obtain ⟨hn,hf⟩ := ejMask.fire hf
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  rcases lt_or_ge l (t' (f i)) with h'|h'
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨(h.cuts _ hj).1.trans hl,h'⟩,hf⟩)
  exact mem_union_right _ (mem_Ico.mpr ⟨h',hu.trans_le (h.active _ hj _ hn)⟩)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

variable {r g d K L W : ℕ} {M : efsMeta} {t' : ℝ → ℕ} {J : Finset ℕ}
    {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}

lemma ejRun.count (h : ejRun X t' u v W r J a' b' f σ)
    (he : efsStage B u v g d K L X t' M) (hr : ∀ b ∈ B, 2 ≤ b) :
    ∑ j ∈ J, (epfSupport B (a' j) (b' j) (emAngle (σ j) f)).card ≤
      emCoefficient B*r*M.h + emCoefficient B*r*(r+W) := by
  let F (j : ℕ) (i : Fin r) :=
    (epfSupport B (a' j) (b' j) (ejMask (σ j) f i)).card
  have hh (j) (hj : j ∈ J) :
      (epfSupport B (a' j) (b' j) (emAngle (σ j) f)).card ≤
        emCoefficient B*(r + ∑ i, F j i) := by
    rw [←ejMask.angle (σ j) f]
    simpa only [Fintype.card_fin] using emRoots_interval (f:=ejMask (σ j) f) (h.signs _ hj) hr (h.cuts _ hj).2.1
  apply (sum_le_sum hh).trans
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,sum_comm]
  have hc : ∑ i : Fin r, ∑ j ∈ J, F j i ≤ r*(M.h+W) := by
    simpa using sum_le_sum (s:=univ) (fun i _ => h.row_sum he i)
  apply (Nat.mul_le_mul_left (emCoefficient B)
    (Nat.add_le_add (Nat.mul_le_mul_right r h.steps) hc)).trans
  exact le_of_eq (by ring)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset ℝ} {S V Z U T B : Finset ℕ}
    {a b d D C h k l n r m w u v t i j : ℕ} {x y z p q ε : ℝ} {F : ℕ → ℕ → ℤ}

noncomputable def ejNext (B : Finset ℕ) (j v : ℕ) (p : ℕ × ℝ) :=
  (insert v (epfSupport B j p.1 p.2)).min' (insert_nonempty _ _)

def ejBranch (B : Finset ℕ) (a v M : ℕ) (T : Finset (ℕ × ℝ)) :=
  ∀ j ∈ Icc a v, ∀ U ⊆ T,
    (∀ p ∈ U, ∀ q ∈ U, ecLink B a j p.2 q.2) →
    (U.image (ejNext B j v)).card ≤ M

noncomputable def ejScore (G : ecParams) (B : Finset ℕ) (u v a N H A R : ℕ) (p : ℕ × ℝ) :=
  ejLevels G B a p.1 v N p.2 +
    ejPrivate B a p.1 v H p.2 +
    ejPrivate B a p.1 v (Nat.log 2 (p.1-u+1)+R) p.2 / A +
    (ecDepth v a - ecDepth v p.1)

def ejMenus (B : Finset ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ G : ecParams, ∃ M₀ : ℕ, 1 ≤ M₀ ∧
  ∀ r W : ℕ, 1 ≤ r → ∃ R : ℕ,
  ∀ A : ℕ, 1 ≤ A → ∃ K₀ H : ℕ, ∀ K ≥ K₀,
  ∀ u v g d L : ℕ, ∀ X : Finset ℝ, ∀ t : ℝ → ℕ, ∀ M : efsMeta,
    efsStage B u v g d K L X t M → ∃ N : ℕ,
    ∀ a k p : ℕ, u ≤ a → ∀ T : Finset (ℕ × ℝ),
      (∀ y ∈ T, a ≤ y.1 ∧ (epfSupport B a y.1 y.2).card ≤ k ∧
        ejScore G B u v a N H A R y ≤ p ∧
        ∃ f σ, ejOffer X t u v W r y.1 f σ ∧ y.2 = emAngle σ f) →
      ∃ tag : ℕ × ℝ → ℕ, ((T.image tag).card:ℝ) ≤ Real.exp (ε*(k+p:ℝ)) ∧
        ∀ j : ℕ, ejBranch B a v M₀ (T.filter fun x => tag x = j)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def ejTrim (B : Finset ℕ) (a b : ℕ) := max a (b-emLag B)

noncomputable def ejSize (B : Finset ℕ) (a b : ℕ) (x : ℝ) :=
  (emSlots B a (ejTrim B a b) x).card

def ejTransfer (B : Finset ℕ) : Prop :=
  ∀ M : ℕ, ∃ E : ℕ, 1 ≤ E ∧
  ∀ a v k : ℕ, ∀ T : Finset (ℕ × ℝ),
    (∀ p ∈ T, a ≤ p.1 ∧ p.1 ≤ v ∧ ejSize B a p.1 p.2 = k) →
    (∀ p ∈ T, ∀ q ∈ T, ecRoot B a p.2 = ecRoot B a q.2) →
    ejBranch B a v M T →
    ∃ Y : Finset ℝ, Y ⊆ T.image Prod.snd ∧
      (∀ x ∈ Y, ∀ y ∈ Y, emState B a x = emState B a y) ∧
      eyFrame Y (emGlyph B a v) (range k) E ∧
      (T.image (fun p => epfTrace B a p.1 p.2)).card ≤ E * Y.card

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def ejBad (B : Finset ℕ) (a b v G K H : ℕ) (x : ℝ) :=
  let k := ejSize B a b x
  ((range k).filter (fun i => ¬emReady B a v k G K H x i)).card

def ejThin (B : Finset ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ G r W : ℕ, 1 ≤ r →
  ∃ g : ℕ, 1 ≤ g ∧ ∀ L : ℕ, ∃ K : ℕ, ∀ H : ℕ, ∃ E : ℕ,
  ∀ u v d A : ℕ, ∀ X : Finset ℝ, ∀ t : ℝ → ℕ, ∀ M : efsMeta,
    efsStage B u v g d A L X t M →
    ∀ J : Finset ℕ, ∀ a b : ℕ → ℕ, ∀ f : Fin r → ℝ, ∀ σ : ℕ → Fin r → ℤ,
      ejRun X t u v W r J a b f σ →
      ∑ j ∈ J, (ejBad B (a j) (b j) v G K H (emAngle (σ j) f) : ℝ) ≤
        C*(r:ℝ)*M.e + ε*r*M.h + E

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def ejSparse (B : Finset ℕ) : Prop :=
  ∃ G : ℕ, 1 ≤ G ∧ ∀ E : ℕ, 1 ≤ E → ∀ ε : ℝ, 0 < ε →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℕ, ∀ η : ℝ, 0 < η →
  ∃ H : ℕ, ∃ D : ℝ, 1 ≤ D ∧
  ∀ a v k e P Δ : ℕ, ∀ Y : Finset ℝ,
    (∀ x ∈ Y, ∀ y ∈ Y, emState B a x = emState B a y) →
    eyFrame Y (emGlyph B a v) (range k) E →
    (∀ x ∈ Y, ∃ b : ℕ, ejSize B a b x = k ∧ ejBad B a b v G K H x ≤ e ∧
      ejBill B a v b k P Δ x) →
    (Y.card:ℝ) ≤ Real.exp (ε*k + C*e + η*P + D*(Δ+1:ℝ))

end
end

section EPSPRelative
open Finset Filter
open scoped Classical
variable {B S : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b u v t s i j m n k r h K H R C D E L A M g : ℕ}
    {x y z w : ℝ}

noncomputable def espFinal (b u : ℕ) (x y : ℝ) := (ecRound b u x y).natAbs

lemma esp_initial (hb : 2 ≤ b) (hx : emDistinct x y t L) :
    |ecRound b t x y| ≤ (b:ℤ)+1 := by
  have hh : |(epfQ b t:ℝ)*(x-y)| ≤ b := by
    rw [abs_mul,Nat.abs_cast]
    apply (mul_le_mul_of_nonneg_right (epfQ_lt_real hb t).le (abs_nonneg _)).trans
    rw [mul_assoc,mul_comm (2^t:ℝ)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hx.1
  have he := abs_add_le ((epfQ b t:ℝ)*(x-y)) (ecRound b t x y-(epfQ b t:ℝ)*(x-y))
  rw [add_sub_cancel,abs_sub_comm] at he
  have hz : |(ecRound b t x y:ℝ)| ≤ (b:ℝ)+1 :=
    he.trans (add_le_add hh (ecRound_sub _ _ _ _))
  exact_mod_cast hz

lemma esp_relative (hb : 2 ≤ b) (hx : emDistinct x y t L) (hk : k+2+L ≤ R) :
    0 < espFinal b (t+R) x y ∧
    (2:ℝ)^(k+2) * |epfQ b (t+R)*|x-y| - espFinal b (t+R) x y| ≤ epfQ b (t+R)*|x-y| := by
  have hu : (2:ℝ)^(k+2) ≤ epfQ b (t+R)*|x-y| := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (epfQ_ge_real hb _) (abs_nonneg _))
    apply le_trans (le_mul_of_one_le_right (by positivity) hx.2)
    rw [mul_comm |x-y|,← mul_assoc,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (abs_nonneg _)
  have he : |epfQ b (t+R)*|x-y| - espFinal b (t+R) x y| ≤ 1 := by
    apply le_trans _ (ecRound_sub b (t+R) x y)
    simpa only [abs_mul,Nat.abs_cast,Nat.cast_natAbs,Int.cast_abs,espFinal] using
      abs_abs_sub_abs_le_abs_sub ((epfQ b (t+R):ℝ)*(x-y)) (ecRound b (t+R) x y:ℝ)
  refine ⟨?_,(mul_le_of_le_one_right (by positivity) he).trans hu⟩
  have hh : 1 < (2:ℝ)^(k+2) := one_lt_pow₀ (by norm_num) (by omega)
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,sub_zero] at he
  exact hh.not_ge (hu.trans ((le_abs_self _).trans he))

lemma esp_same (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hx : emDistinct x y t L) (hy : emDistinct z w s L)
    (hs : t ≤ s) (hk : k+2+L ≤ R)
    (h1 : espFinal a (t+R) x y = espFinal a (s+R) z w)
    (h2 : espFinal b (t+R) x y = espFinal b (s+R) z w) :
    let i := epfQIdx a (s+R)-epfQIdx a (t+R)
    let j := epfQIdx b (s+R)-epfQIdx b (t+R)
    2^k * Nat.dist (a^i) (b^j) ≤ a^i+b^j := by
  obtain ⟨hxa,h1'⟩ := esp_relative ha hx hk
  obtain ⟨hxb,h2'⟩ := esp_relative hb hx hk
  have e1 := epfNear_ratio h1' h2'
  have e2 := epfNear_ratio (esp_relative ha hy hk).2 (esp_relative hb hy hk).2
  rw [←h1,←h2,epfQ_ratio a (Nat.add_le_add_right hs R),
    epfQ_ratio b (Nat.add_le_add_right hs R)] at e2
  exact evPair_cross (epfQ_pos ha _) hxa hxb e1 e2

end EPSPRelative

section EPSPLag
open Finset Filter
open scoped Classical
variable {B S : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b u v t s i j m n k r h K H R C D E L A M g : ℕ}
    {x y z w : ℝ}

def espLag (a b D : ℕ) :=
  ∀ n L : ℕ, 1 ≤ n → L ≤ n →
    ∀ t s : ℕ,s-t ≤ 2^n → ∀ x y z w,
      emDistinct x y t L → emDistinct z w s L →
      espFinal a (t+D*n) x y = espFinal a (s+D*n) z w →
      espFinal b (t+D*n) x y = espFinal b (s+D*n) z w → s-t ≤ a

lemma esp_lag (ha : 2 ≤ a) (hb : 2 ≤ b) (hp : epfPairGap a b) :
    ∃ D,1 ≤ D ∧ espLag a b D := by
  obtain ⟨E,hE,hp⟩ := evPair_bound hb hp 0
  let D := 2*E+4
  refine ⟨D,by unfold D;omega,?_⟩
  intro n L hn hL t s hts x y z w hx hy he hf
  by_contra! h
  have ht := Nat.add_le_add_right (show t ≤ s by omega) (D*n)
  have he' : E*(n+1)+1+2+L ≤ D*n := by
    unfold D
    nlinarith
  have hu := esp_same ha hb hx hy (by omega) he' he hf
  have h₁ := epfQIdx_diff_lower ha ht
  have h₂ := epfQIdx_diff_upper ha ht
  have h₃ := epfQIdx_diff_upper hb ht
  have h₀ : 0 < epfQIdx a (s+D*n)-epfQIdx a (t+D*n) := by
    by_contra! hz
    rw [show epfQIdx a (s+D*n)-epfQIdx a (t+D*n) = 0 by omega,zero_add,mul_one] at h₁
    omega
  have hh := hp _ _ n _ (Nat.add_pos_left h₀ _) (by omega) (by omega) hu
  omega

abbrev espPair := Finset (ℕ × ℤ) × Finset (ℕ × ℤ)

def espIndex (b : ℕ) (g : espPair) :=
  ((∑ z∈g.1,evEval b z) - (∑ z∈g.2,evEval b z)).natAbs

def espCodes (b R K : ℕ) := evWords b R (K+1) ×ˢ evWords b R (K+1)

lemma esp_code (hb : 2 ≤ b) (hb' : b ∈ B) (hx : emDistinct x y t L)
    (hs : (epfSupport B t (t+R) x).card+(epfSupport B t (t+R) y).card ≤ K) :
    ∃ g∈espCodes b R K,espIndex b g = espFinal b (t+R) x y := by
  let j := epfQIdx b t
  let n := epfQIdx b (t+R)-j
  let z := ecRound b t x y
  have hn : n ≤ R := by
    simpa [n,j] using epfQIdx_diff_upper hb (Nat.le_add_right t R)
  have he : j+n = epfQIdx b (t+R) :=
    Nat.add_sub_of_le (epfQIdx_mono _ (Nat.le_add_right _ _))
  obtain ⟨S,hS,hc,hr⟩ := evWords_approx hb j n x
  obtain ⟨T,hT,hc',hr'⟩ := evWords_approx hb j n y
  rw [he] at hc hr hc' hr'
  have hz : (n,z) ∈ evGlyphs b (R+1) := by
    refine mem_product.mpr ⟨mem_range.mpr (by simpa using hn),mem_Icc.mpr ?_⟩
    have hu : |z| ≤ (b:ℤ)+1 := esp_initial hb hx
    have hh := abs_le.mp hu
    omega
  have h₁ := hc.trans (evEncode_card hb hb' le_rfl (le_refl (t+R)))
  have h₂ := hc'.trans (evEncode_card hb hb' le_rfl (le_refl (t+R)))
  have hh := evGlyphs_mono b (show n ≤ R+1 by omega)
  refine ⟨(insert (n,z) S,T),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hz (hS.trans hh)),?_⟩,
      mem_filter.mpr ⟨mem_powerset.mpr (hT.trans hh),by change T.card ≤ K+1;omega⟩⟩,?_⟩
  · rw [card_insert_of_notMem (evGlyphs_next hS _)]
    omega
  rw [espIndex,espFinal,ecRound,epfQ_real b (t+R),hr,hr']
  dsimp only
  rw [sum_insert (evGlyphs_next hS _),evEval]
  unfold z ecRound
  rw [epfQ_real b t]
  congr 1
  dsimp [j]
  ring

end EPSPLag

section EPSPRaw
open Finset Filter
open scoped Classical
variable {B S : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b u v t s i j m n k r h K H R C D E L A M g : ℕ}
    {x y z w : ℝ}

def espWitness (B : Finset ℕ) (t L R K : ℕ) :=
  ∃ x y, emDistinct x y t L ∧
    (epfSupport B t (t+R) x).card+(epfSupport B t (t+R) y).card ≤ K

lemma esp_encode (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : a∈B) (hb' : b∈B)
    (h : espWitness B t L R K) :
    ∃ x y,∃ g∈espCodes a R K ×ˢ espCodes b R K,
      emDistinct x y t L ∧ espIndex a g.1 = espFinal a (t+R) x y ∧
        espIndex b g.2 = espFinal b (t+R) x y := by
  obtain ⟨x,y,hx,hs⟩ := h
  obtain ⟨p,hp,hp'⟩ := esp_code ha ha' hx hs
  obtain ⟨q,hq,hq'⟩ := esp_code hb hb' hx hs
  exact ⟨x,y,(p,q),mem_product.mpr ⟨hp,hq⟩,hx,hp',hq'⟩

lemma esp_short (h : ∀ t∈S,∀ s∈S,s-t ≤ a) : S.card ≤ a+1 := by
  rcases S.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  let r := S.min' h₀
  have hr : r∈S := S.min'_mem h₀
  have he : S ⊆ Ico r (r+(a+1)) := by
    intro x hx
    have hu := h _ hr _ hx
    exact mem_Ico.mpr ⟨S.min'_le _ hx,by omega⟩
  simpa using card_le_card he

lemma esp_raw (ha : 2 ≤ a) (hb : 2 ≤ b) (ha' : a∈B) (hb' : b∈B)
    (hd : espLag a b D) (hn : 1 ≤ n) (hL : L ≤ n) (hH : H ≤ 2^n)
    (hs : S ⊆ Ico u (u+H)) (hw : ∀ t∈S,espWitness B t L (D*n) K) :
    S.card ≤ (a+1)*((espCodes a (D*n) K).card*(espCodes b (D*n) K).card) := by
  choose! x y g hg using fun t ht => esp_encode ha hb ha' hb' (hw t ht)
  rw [← card_product]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=g) (fun t ht => (hg t ht).1)
  intro z _
  apply esp_short
  intro t ht s hs'
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  obtain ⟨hs',hs''⟩ := mem_filter.mp hs'
  obtain ⟨_,ht₁,ht₂,ht₃⟩ := hg t ht
  obtain ⟨_,hs₁,hs₂,hs₃⟩ := hg s hs'
  rw [ht'] at ht₂ ht₃
  rw [hs''] at hs₂ hs₃
  have hts : s-t ≤ 2^n := by
    have hh := mem_Ico.mp (hs ht)
    have hh' := mem_Ico.mp (hs hs')
    omega
  exact hd n L hn hL t s hts _ _ _ _ ht₁ hs₁ (ht₂.symm.trans hs₂) (ht₃.symm.trans hs₃)

def espCount (B : Finset ℕ) (a D A : ℕ) :=
  ∀ n L K : ℕ,1 ≤ n → L ≤ n →
  ∀ u H : ℕ,H ≤ 2^n → ∀ S ⊆ Ico u (u+H),
    (∀ t∈S,espWitness B t L (D*n) K) →
    ∀ l m : ℕ,1 ≤ m → A*n ≤ l*m →
      S.card ≤ (a+1)*(2^(8*l)*m^(4*(K+1)))

lemma esp_count (hb : epfModel B p) : ∃ a D A : ℕ,1 ≤ D ∧ 1 ≤ A ∧ espCount B a D A := by
  obtain ⟨a,ha,b,hb',hne⟩ := ebTwo hb.radix hb.gcd
  obtain ⟨D,hD,hd⟩ := esp_lag (hb.radix _ ha) (hb.radix _ hb')
    (epf_pair_gap (hb.radix _ ha) (hb.radix _ hb') (hb.independent _ ha _ hb' hne))
  let A := (D+1)*(2*(a+b)+3)
  refine ⟨a,D,A,hD,by change 0<A;unfold A;positivity,?_⟩
  intro n L K hn hL u H hH S hs hw l m hm hl
  have he (r : ℕ) (hr : r ≤ a+b) :
      (evWords r (D*n) (K+1)).card ≤ 2^(2*l)*m^(K+1) := by
    apply evWords_count hm
    apply le_trans _ hl
    unfold A
    rw [mul_right_comm (D+1)]
    exact Nat.mul_le_mul (by nlinarith) (by omega)
  apply (esp_raw (hb.radix _ ha) (hb.radix _ hb') ha hb' hd hn hL hH hs hw).trans
  apply Nat.mul_le_mul_left
  rw [espCodes,espCodes,card_product,card_product]
  apply (Nat.mul_le_mul (Nat.mul_le_mul (he a (by omega)) (he a (by omega)))
    (Nat.mul_le_mul (he b (by omega)) (he b (by omega)))).trans_eq
  rw [show 8*l=2*l+2*l+(2*l+2*l) by omega,show 4*(K+1)=K+1+(K+1)+(K+1+(K+1)) by omega]
  simp only [pow_add]
  ring

end EPSPRaw

section EPSPScale
open Finset Filter
open scoped Classical
variable {B S : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b u v t s i j m n k r h K H R C D E L A M g : ℕ}
    {x y z w : ℝ}

lemma esp_quad (hn : 4 ≤ n) : n*n ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

lemma esp_log_span (D H : ℕ) (hn : 2*D+4 ≤ Nat.log 2 H) :
    D*(Nat.log 2 H+1) ≤ H := by
  have hh : H ≠ 0 := by
    intro he
    rw [he,Nat.log_zero_right] at hn
    omega
  apply le_trans _ (Nat.pow_log_le_self 2 hh)
  apply le_trans _ (esp_quad (by omega))
  nlinarith

lemma esp_small_set (hs : S ⊆ Ico u (u+H)) (hh : Nat.log 2 H < n) :
    S.card ≤ 2^n := by
  have ht : S.card ≤ H := by simpa using card_le_card hs
  exact ht.trans ((Nat.lt_pow_succ_log_self (by decide : 1<2) H).le.trans
    (Nat.pow_le_pow_right (by decide) hh))

lemma esp_sparse_coeff (_hA : 1 ≤ A) (hn : 2048 ≤ n) :
    A*n ≤ (n/1024)*(2048*A) := by
  rw [show n/1024*(2048*A) = A*(2048*(n/1024)) by ring]
  exact Nat.mul_le_mul_left _ (by omega)

lemma esp_delta (h : 2048*M*(D+1)*K ≤ D*n+n) :
    2048*(M*K) ≤ n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_succ D)
  simpa only [show (D+1)*(2048*(M*K)) = 2048*M*(D+1)*K by ring,
    show (D+1)*n = D*n+n by ring] using h

lemma esp_coarse (hn : 2048*M ≤ n) (hk : 2048*(M*K) ≤ n) :
    2^(8*(n/1024))*M^(4*(K+1)) ≤ 2^((n-1)/32) := by
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [show M*(4*(K+1)) = 4*(M*K)+4*M by ring]
  omega

lemma esp_phase1 (hA : 1 ≤ A) (h : espCount B a D A) :
    emPhase1 B (2048*(2048*A)*(D+1)) := by
  let M := 2048*A
  intro L K
  let T := 2*D+L+K+2048*M+2048
  let C := 2^T+(a+1)
  refine ⟨C,?_⟩
  intro u H S hs hx
  rcases Nat.lt_or_ge (Nat.log 2 H) T with ht|ht
  · exact (esp_small_set hs ht).trans (le_mul_of_one_le_right
      (Nat.zero_le _) (Nat.two_pow_pos _) |>.trans
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  let n := Nat.log 2 H + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hn' : 2048 ≤ n := by unfold T at ht;unfold n;omega
  have hK : K ≤ n := by unfold T at ht;unfold n;omega
  have hL : L ≤ n := by unfold T at ht;unfold n;omega
  have hM : 2048*M ≤ n := by unfold T at ht;unfold n;omega
  have hH : D*n ≤ H := esp_log_span D H (by unfold T at ht;omega)
  let r := n/(2048*M)
  have hm : 1 ≤ M := by change 0<M;unfold M;positivity
  have he : ∀ t∈S,espWitness B t L (D*n) r := by
    intro t ht
    obtain ⟨x,y,hxy,hh⟩ := hx t ht
    refine ⟨x,y,hxy,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_⟩
    rw [mul_comm,mul_assoc]
    exact esp_delta ((hh _ hH).trans (Nat.add_le_add_left hK _))
  have h₀ : H ≤ 2^n := (Nat.lt_pow_succ_log_self (by decide) H).le
  have hr : 2048*(M*r) ≤ n := by rw [← mul_assoc];exact Nat.mul_div_le _ _
  apply (h n L r hn hL u H h₀ S hs he (n/1024) M hm (esp_sparse_coeff hA hn')).trans
  exact Nat.mul_le_mul (Nat.le_add_left _ _) (esp_coarse hM hr)

end EPSPScale

section EPSPTiny
open Finset Filter
open scoped Classical
variable {B S : Finset ℕ} {p : ℕ → ℕ → ℝ} {a b u v t s i j m n k r h K H R C D E L A M g : ℕ}
    {x y z w : ℝ}

lemma esp_log_mul (hd : 1 ≤ D) (hn : 1 ≤ n) :
    Nat.log 2 (D*n) ≤ D+Nat.log 2 n := by
  apply Nat.le_of_lt_succ
  rw [Nat.log_lt_iff_lt_pow (by decide) (by positivity),Nat.succ_eq_add_one,Nat.add_assoc,pow_add]
  exact (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)).trans_lt
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide) _) (by positivity))

lemma esp_small_mul (hd : 1 ≤ D) (hn : 1 ≤ n) :
    emSmall (D*n) ≤ 2^D * 2^(Nat.log 2 n/32) := by
  rw [← pow_add,emSmall]
  apply Nat.pow_le_pow_right (by decide)
  have := esp_log_mul hd hn
  omega

lemma esp_log_scale (n : ℕ) :
    Nat.log 2 n + 1 ≤ 32*2^(Nat.log 2 n/32) := by
  have hh : Nat.log 2 n/32 < 2^(Nat.log 2 n/32) := Nat.lt_two_pow_self
  omega

lemma esp_tiny (a K A : ℕ) (hd : 1 ≤ D) (hn : 1 ≤ n) :
    (a+1)*(2^(8*A)*n^(4*(K*emSmall (D*n)+1))) ≤
      2^(((a+1)+8*A+32*(4*(K*2^D+1)))*2^(Nat.log 2 n/4)) := by
  let δ := 2^(Nat.log 2 n/32)
  have hδ : 1 ≤ δ := Nat.two_pow_pos _
  have h₁ : K*emSmall (D*n)+1 ≤ (K*2^D+1)*δ := by
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _
      (esp_small_mul hd hn)) hδ
  have h₂ : (Nat.log 2 n+1)*(4*(K*emSmall (D*n)+1)) ≤
      32*(4*(K*2^D+1))*2^(Nat.log 2 n/4) := by
    apply (Nat.mul_le_mul (esp_log_scale n) (Nat.mul_le_mul_left 4 h₁)).trans
    change 32*δ*(4*((K*2^D+1)*δ)) ≤ _
    rw [show 32*δ*(4*((K*2^D+1)*δ))=32*(4*(K*2^D+1))*(δ*δ) by ring]
    apply Nat.mul_le_mul_left
    unfold δ
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply le_trans (Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le _)))
  rw [← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [add_mul,Nat.succ_eq_add_one]
  have h₃ := Nat.mul_le_mul_left ((a+1)+8*A) (Nat.two_pow_pos (Nat.log 2 n/4))
  omega

lemma esp_phase2 (hd : 1 ≤ D) (h : espCount B a D A) : emPhase2 B := by
  intro L K
  let T := 2*D+L+4
  let P := (a+1)+8*A+32*(4*(K*2^D+1))
  refine ⟨T+P,?_⟩
  intro u H S hs hx
  have hW : 1 ≤ emWeight H := Nat.two_pow_pos _
  rcases Nat.lt_or_ge (Nat.log 2 H) T with ht|ht
  · apply (esp_small_set hs ht).trans
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_add_right _ _).trans
      (Nat.le_mul_of_pos_right _ hW))
  let n := Nat.log 2 H + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hL : L ≤ n := by unfold T at ht;unfold n;omega
  have hH : D*n ≤ H := esp_log_span D H (by unfold T at ht;omega)
  have he : ∀ t∈S,espWitness B t L (D*n) (K*emSmall (D*n)) := by
    intro t ht
    obtain ⟨x,y,hxy,hh⟩ := hx t ht
    exact ⟨x,y,hxy,hh _ hH⟩
  have h₀ : H ≤ 2^n := (Nat.lt_pow_succ_log_self (by decide) H).le
  apply (h n L _ hn hL u H h₀ S hs he A n hn le_rfl).trans
  exact (esp_tiny a K A hd hn).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right (emWeight H) (Nat.le_add_left _ _)))

lemma esp_phases (hb : epfModel B p) :
    (∃ g : ℕ,1 ≤ g ∧ emPhase1 B g) ∧ emPhase2 B := by
  obtain ⟨a,D,A,hd,hA,hh⟩ := esp_count hb
  exact ⟨⟨_,by change 0<2048*(2048*A)*(D+1);positivity,esp_phase1 hA hh⟩,esp_phase2 hd hh⟩

end EPSPTiny

section EPSBStrip
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}

def esbR (d i : ℕ) := 2^d*2^(i+2)

lemma esbR_base (d i : ℕ) : 4*2^i ≤ esbR d i := by
  rw [esbR,pow_add _ i,mul_comm (2^i)]
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

lemma esbR_sum (d i : ℕ) : 2^(i+(d+3)) = 2*esbR d i := by
  rw [esbR,pow_add,pow_add,pow_add];ring

lemma esbR_four (d i : ℕ) : 2^(d+4)*2^i = 4*esbR d i := by
  rw [esbR,pow_add,pow_add];ring

def esbSep (S : Finset ℕ) (R : ℕ) := ∀ t ∈ S, ∀ s ∈ S, t < s → t+R ≤ s

lemma esb_two (h : esbSep S R) (z : ℕ) :
    (S.filter (fun t => t<z ∧ z≤t+2*R)).card ≤ 2 := by
  simpa only [epfStrip,mem_filter,mem_singleton,true_and] using
    epfStrips_few (W:={z}) h z

lemma esb_four (h : esbSep S R) (z : ℕ) :
    (S.filter (fun t => t<z ∧ z≤t+4*R)).card ≤ 4 := by
  apply le_trans _ (Nat.add_le_add (esb_two h z) (esb_two h (z-2*R)))
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro t ht
  simp only [mem_union,mem_filter] at *
  grind

lemma esb_window (h : esbSep S R) (z : ℕ) :
    (S.filter (fun t => t ≤ z ∧ z < t+4*R)).card ≤ 4 := by
  convert esb_four h (z+1) using 3
  omega

lemma esb_strip (Z : Finset ℕ) (h : esbSep S R) (f : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ t ∈ S, ∑ z ∈ epfStrip Z t (t+4*R), f z ≤ 4*∑ z ∈ Z,f z := by
  simp only [epfStrip,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro z _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast esb_four h z) (hf z)

noncomputable def esbPrice (Z : Finset ℕ) (d i t : ℕ) :=
  ⌊2 * ∑ z ∈ epfStrip Z t (t+4*esbR d i), ecCharge Z i (d+4) z⌋₊

lemma esb_pack (hU : U ⊆ Z) (ht : ∀ z ∈ U, t ≤ z ∧ z ≤ t+4*esbR d i)
    (hs : esbSep U (2^i)) : U.card ≤ 1 + esbPrice Z d i t := by
  have hh := ecCharge_card hU (show t+4*esbR d i ≤ t+2^(d+4)*2^i
    by rw [esbR_four]) ht hs
  have hz : (U.card-1:ℕ) ≤ esbPrice Z d i t := by
    apply Nat.le_floor
    by_cases hn : 1 ≤ U.card
    · rw [Nat.cast_sub hn,Nat.cast_one]
      linarith
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ecCharge_nonneg _ _ _ _)
  omega

end EPSBStrip

section EPSBPrice
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}

lemma esb_price_gap (Z : Finset ℕ) (h : esbSep S (esbR d i)) :
    ∑ t ∈ S, (esbPrice Z d i t:ℝ) ≤
      8*(epfGapTotal Z i-epfGapTotal Z (i+(d+5))) := by
  let f := ecCharge Z i (d+4)
  have he (t : ℕ) (_ : t ∈ S) :
      (esbPrice Z d i t:ℝ) ≤ 2*∑ z ∈ epfStrip Z t (t+4*esbR d i), f z :=
    Nat.floor_le (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ecCharge_nonneg _ _ _ _))
  apply (sum_le_sum he).trans
  rw [←mul_sum]
  have hs := esb_strip Z h f (ecCharge_nonneg _ _ _)
  unfold epfGapTotal
  rw [←sum_sub_distrib]
  unfold f ecCharge at hs
  change 2*(∑ t∈S,∑ z∈epfStrip Z t (t+4*esbR d i), (epfGapMass Z i z - epfGapMass Z (i+(d+4+1)) z)) ≤ 8*∑ z∈Z,(epfGapMass Z i z - epfGapMass Z (i+(d+4+1)) z)
  linarith only [hs]

lemma esb_price_total (Z : Finset ℕ) (T : ℕ → Finset ℕ) (h : ∀ i<n, esbSep (T i) (esbR d i)) :
    ∑ i ∈ range n, ∑ t ∈ T i, esbPrice Z d i t ≤ 8*(d+5)*Z.card := by
  have hh := sum_le_sum (s:=range n) (fun i hi => esb_price_gap Z (h i (mem_range.mp hi)))
  rw [←mul_sum] at hh
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left (epfGapTotal_sum Z n (d+5)) (by norm_num))
  rw [←mul_assoc] at h₁
  exact_mod_cast h₁

noncomputable def esbWindow (R x t w : ℕ) := if t ≤ x ∧ x < t+4*R then w else 0

lemma esb_window_total (h : esbSep S R) (x w : ℕ) :
    ∑ t ∈ S, esbWindow R x t w ≤ 4*w := by
  unfold esbWindow
  rw [←sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (esb_window h _)

noncomputable def esbToll (Z : Finset ℕ) (c : Fin r → ℕ) (F : Fin r → ℕ → ℕ)
    (d i t : ℕ) :=
  esbPrice Z d i t + ∑ j : Fin r, esbWindow (esbR d i) (c j) t (F j i)

lemma esb_toll_total (Z : Finset ℕ) (T : ℕ → Finset ℕ) (c : Fin r → ℕ) (F : Fin r → ℕ → ℕ)
    (h : ∀ i<n, esbSep (T i) (esbR d i)) (hf : ∀ j, ∑ i ∈ range n, F j i ≤ A) :
    ∑ i ∈ range n, ∑ t ∈ T i, esbToll Z c F d i t ≤ 8*(d+5)*Z.card + 4*r*A := by
  unfold esbToll
  simp only [sum_add_distrib]
  apply Nat.add_le_add (esb_price_total Z T h)
  have hh (i : ℕ) (hi : i ∈ range n) : ∑ t ∈ T i, ∑ j : Fin r,
      esbWindow (esbR d i) (c j) t (F j i) ≤ 4*∑ j, F j i := by
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun _ _ => esb_window_total (h i (mem_range.mp hi)) _ _
  apply (sum_le_sum hh).trans
  rw [←mul_sum,sum_comm,mul_assoc]
  apply Nat.mul_le_mul_left
  simpa using sum_le_sum (s:=univ) (fun j _ => hf j)

end EPSBPrice

section EPSBWitness
open Finset Filter
open scoped Classical
variable {B : Finset ℕ} {t s b W r : ℕ} {x : ℝ}

def esbLag (B : Finset ℕ) (r : ℕ) := 2*emD B*emD B*r + 1

lemma esb_silent {F : ℕ → ℕ → ℤ}
    (hb : 2 ≤ b) (h : ∀ s ∈ Ico t (t+W), emStep F b s = 0)
    (hx : emErr F x b (t+W) ≤ r) : (2:ℝ)^W*emErr F x b t ≤ b*r := by
  let v := t+W
  have he : (epfQ b v:ℝ) * ((epfQ b t:ℝ)*x - F b (epfQIdx b t)) =
      (epfQ b t:ℝ)*((epfQ b v:ℝ)*x - F b (epfQIdx b v)) := by
    rw [emStep_transport (Nat.le_add_right t W) h,epfQ_ratio_real b (Nat.le_add_right t W)]
    push_cast
    ring
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^t)
  rw [←mul_assoc,←pow_add]
  apply (mul_le_mul_of_nonneg_right (epfQ_ge_real hb v) (abs_nonneg _)).trans
  rw [←Nat.abs_cast (R:=ℝ) (epfQ b v),←abs_mul,he,abs_mul,Nat.abs_cast]
  exact (mul_le_mul (epfQ_lt_real hb t).le hx (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma esb_witness {ι : Type} [Fintype ι] {σ : ι → ℤ} {f : ι → ℝ}
    (hb : ∀ b∈B, 2≤b) (hs : ∀ i, |σ i| ≤ 1) (hx : epfFires B (emAngle σ f) t) :
    ∃ i, σ i ≠ 0 ∧ ∃ w ∈ Ico t (t+esbLag B (Fintype.card ι)), epfFires B (f i) w := by
  let r := Fintype.card ι
  let W := esbLag B r
  let F := emRoots σ f
  obtain ⟨b,hb',n,ht,hn⟩ := hx
  by_contra! h
  have hm (s) (hh : s∈Ico t (t+W)) : emStep F b s = 0 := by
    rw [emRoots_step]
    apply sum_eq_zero
    intro i _
    by_cases hz : σ i = 0
    · rw [hz,zero_mul]
    rw [emStep_quiet (hb _ hb') hb' (h i hz s hh),mul_zero]
  have h₁ := esb_silent (hb _ hb') hm (emRoots_error hs f b _)
  have h₂ := emStep_fires (hb _ hb') ht hn F
  have h₃ : (2:ℝ)^W ≤ 2*b*b*r := by
    linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (2:ℝ)*b),
      mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (2:ℝ)^W)]
  have he : 2^W ≤ 2*b*b*r := by exact_mod_cast h₃
  have h₄ : 2*b*b*r ≤ 2*emD B*emD B*r := by
    have := emD_le hb'
    gcongr
  exact Nat.lt_two_pow_self.not_ge (he.trans (h₄.trans (Nat.le_succ _)))

end EPSBWitness

section EPSBTicket
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}

def esbTicket (Z : Finset ℕ) (c : Fin r → ℕ) (Y : Fin r → Finset ℕ) (d i t w : ℕ) : Prop :=
  ∃ z : ℕ, t ≤ z ∧ z ≤ w+2^i ∧ w ≤ z+2^i ∧
    (z ∈ Z ∨ ∃ j, t ≤ c j ∧ c j < t+4*esbR d i ∧ z ∈ Y j)

def esbBudget (Y : Fin r → Finset ℕ) (F : Fin r → ℕ → ℕ) (i : ℕ) :=
  ∀ j, ∀ V ⊆ Y j, esbSep V (2^i) → V.card ≤ F j i

lemma esb_ticket_total {c : Fin r → ℕ} {Y : Fin r → Finset ℕ} {F : Fin r → ℕ → ℕ}
    (hu : ∀ w ∈ U, w < t+2*esbR d i)
    (hs : esbSep U (2^(i+2))) (hz : ∀ w ∈ U, esbTicket Z c Y d i t w)
    (hy : esbBudget Y F i) :
    U.card ≤ 1 + esbToll Z c F d i t := by
  unfold esbTicket at hz
  choose! f hf using hz
  let V := U.image f
  have he (w) (hw : w∈U) (w') (hw' : w'∈U) (h : w<w') : f w+2^i ≤ f w' := by
    have := (hf w hw).2.1
    have := (hf w' hw').2.2.1
    have hh := hs w hw w' hw' h
    rw [pow_add] at hh
    omega
  have hc : V.card = U.card := by
    apply card_image_of_injOn
    intro w hw w' hw' h
    have hp := Nat.two_pow_pos i
    have := he w hw w' hw'
    have := he w' hw' w hw
    omega
  have hv : esbSep V (2^i) := by
    intro z hz z' hz' h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨w',hw',rfl⟩ := mem_image.mp hz'
    rcases lt_trichotomy w w' with hh|rfl|hh
    · exact he w hw w' hw' hh
    · exact False.elim (lt_irrefl _ h)
    have := he w' hw' w hw hh
    omega
  let T (j : Fin r) := V.filter (fun z => t≤c j ∧ c j<t+4*esbR d i ∧ z∈Y j)
  have hh : V ⊆ (V∩Z) ∪ univ.biUnion T := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    rcases (hf _ hw).2.2.2 with h|⟨j,h⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨hz,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hz,h⟩⟩)
  have h₁ : (V∩Z).card ≤ 1 + esbPrice Z d i t := by
    apply esb_pack inter_subset_right
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_inter.mp hz).1
      refine ⟨(hf _ hw).1,?_⟩
      have := (hf _ hw).2.1
      have := hu w hw
      have := esbR_base d i
      omega
    exact fun _ h _ h' => hv _ (mem_inter.mp h).1 _ (mem_inter.mp h').1
  have h₂ (j : Fin r) (_ : j∈univ) :
      (T j).card ≤ esbWindow (esbR d i) (c j) t (F j i) := by
    rw [esbWindow]
    split
    · apply hy j _ (fun _ h => (mem_filter.mp h).2.2.2)
      exact fun _ h _ h' => hv _ (mem_filter.mp h).1 _ (mem_filter.mp h').1
    rename_i hn
    rw [show T j = ∅ by
      exact eq_empty_iff_forall_notMem.mpr fun _ h => hn
        ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩,card_empty]
  rw [←hc,esbToll,←add_assoc]
  exact ((card_le_card hh).trans (card_union_le _ _)).trans
    (Nat.add_le_add h₁ (card_biUnion_le.trans (sum_le_sum h₂)))

end EPSBTicket

section EPSBLayer
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

noncomputable def esbCent (τ : ℝ → ℕ) (f : Fin r → ℝ) (W : ℕ) :=
  fun k => τ (f k) + W

noncomputable def esbLocal (B : Finset ℕ) (u : ℕ) (τ : ℝ → ℕ) (f : Fin r → ℝ) :=
  univ.biUnion (fun k : Fin r => insert (τ (f k)) (epfSupport B u (τ (f k)) (f k)))

noncomputable def esbRow (B : Finset ℕ) (u v : ℕ) (f : Fin r → ℝ) (k : Fin r) :=
  insert v (epfSupport B u v (f k))

noncomputable def esbLayer (B : Finset ℕ) (u v : ℕ) (τ : ℝ → ℕ) (f : Fin r → ℝ)
    (D d i : ℕ) (k : Fin r) :=
  (esbRow B u v f k).filter (fun w => u+esbR d i ≤ τ (f k) ∧
    τ (f k)+2^i ≤ w ∧ w < τ (f k)+D*esbR d i)

lemma esb_local_mem (k : Fin r) :
    τ (f k) ∈ esbLocal B u τ f :=
  mem_biUnion.mpr ⟨k,mem_univ _,mem_insert_self _ _⟩

lemma esb_local_hidden {j' : Fin r} (h : w∈esbRow B u v f j') (ht : w ≤ τ (f j'))
    (he : τ (f j') ≤ v) :
    w∈esbLocal B u τ f := by
  rcases ht.eq_or_lt with rfl|hh
  · exact esb_local_mem _
  rcases mem_insert.mp h with he'|h₁
  · omega
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h₁
  exact mem_biUnion.mpr ⟨j',mem_univ _,mem_insert_of_mem
    (mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp h₁).1,hh⟩,h₂⟩)⟩

lemma esb_local_card (h : efsStage B u v g d K L X τ M)
    (hf : ∀ i, f i ∈ X) :
    (esbLocal B u τ f).card ≤ r*(M.h+1) := by
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=univ) (fun i (_ : i∈univ) =>
    (card_insert_le (τ (f i)) (epfSupport B u (τ (f i)) (f i))).trans
      (Nat.add_le_add_right (h.hidden _ (hf i)) 1))

lemma esb_row (h : ejRun X τ u v W r J a' b' f σ)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hw : w∈epfSupport B (a' j) v (emAngle (σ j) f)) :
    ∃ k, b' j ≤ τ (f k)+W ∧ ∃ y∈esbRow B u v f k, w ≤ y ∧ y ≤ w+esbLag B r := by
  obtain ⟨hw,hf⟩ := mem_filter.mp hw
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hw
  obtain ⟨k,hn,y,hy,hy'⟩ := esb_witness hr (h.signs _ hj) hf
  obtain ⟨h₃,h₄⟩ := mem_Ico.mp hy
  rw [Fintype.card_fin] at h₄
  refine ⟨k,h.active _ hj k hn,?_⟩
  rcases lt_or_ge y v with h₅|h₅
  · exact ⟨y,mem_insert_of_mem (mem_filter.mpr
      ⟨mem_Ico.mpr ⟨(h.cuts _ hj).1.trans (h₁.trans h₃),h₅⟩,hy'⟩),h₃,h₄.le⟩
  exact ⟨v,mem_insert_self _ _,h₂.le,h₅.trans h₄.le⟩

end EPSBLayer

section EPSBBudget
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esb_rich_budget (h : efsStage B u v g (d+3) K L X τ M)
    (hf : ∀ i, f i ∈ X) :
    ∃ F : Fin r → ℕ → ℕ, (∀ k n, ∑ i ∈ range n, F k i ≤ (d+4)*M.b) ∧
      ∀ i, esbBudget (esbLayer B u v τ f 2 d i) F i := by
  have hh (k : Fin r) := h.rich _ (hf k)
  unfold efsRich at hh
  choose F ha hb using hh
  refine ⟨F,hb,?_⟩
  intro i k V hV hs
  rcases V.eq_empty_or_nonempty with hv|⟨w,hw⟩
  · rw [hv,card_empty];exact Nat.zero_le _
  have := (mem_filter.mp (hV hw)).2.1
  apply ha k i (by rw [esbR_sum];omega)
  refine ⟨V,fun _ hz => (mem_filter.mp (hV hz)).1,?_,hs,le_rfl⟩
  intro z hz
  rw [esbR_sum]
  exact (mem_filter.mp (hV hz)).2.2

lemma esb_sep_card (hs : esbSep V R)
    (hv : ∀ w∈V, t ≤ w ∧ w < t+n*R) : V.card ≤ n := by
  induction n generalizing V with
  | zero =>
    have hv' : V = ∅ := eq_empty_iff_forall_notMem.mpr fun w hw => by
      have := hv w hw
      omega
    rw [hv',card_empty]
  | succ n ih =>
    let P (w : ℕ) := w<t+n*R
    have hc : (V.filter P).card ≤ n := by
      apply ih (fun _ hw _ hz => hs _ (mem_filter.mp hw).1 _ (mem_filter.mp hz).1)
      exact fun _ hw => ⟨(hv _ (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩
    have hd : (V.filter (fun w => ¬P w)).card ≤ 1 := by
      apply card_le_one.mpr
      intro w hw z hz
      obtain ⟨hw,hw'⟩ := mem_filter.mp hw
      obtain ⟨hz,hz'⟩ := mem_filter.mp hz
      have hw₁ := (hv _ hw).2
      have hz₁ := (hv _ hz).2
      rw [Nat.succ_mul] at hw₁ hz₁
      have := hs _ hw _ hz
      have := hs _ hz _ hw
      unfold P at *
      omega
    have hh := Finset.card_filter_add_card_filter_not (s:=V) P
    omega

noncomputable def esbPermit (B : Finset ℕ) (u v : ℕ) (τ : ℝ → ℕ) (f : Fin r → ℝ)
    (k : Fin r) (m : ℕ) :=
  if u+2^m ≤ τ (f k)+(τ (f k)-u) ∧ ecAnn (esbRow B u v f k) (τ (f k)) m then 1 else 0

noncomputable def esbMinor (B : Finset ℕ) (u v : ℕ) (τ : ℝ → ℕ) (f : Fin r → ℝ)
    (k : Fin r) (i : ℕ) :=
  16 * ∑ l ∈ range 4, esbPermit B u v τ f k (i+l)

lemma esb_minor_total (h : efsStage B u v g d K L X τ M)
    (hf : ∀ i, f i ∈ X) (k : Fin r) (n : ℕ) :
    ∑ i ∈ range n, esbMinor B u v τ f k i ≤ 64*M.p := by
  have hh (l : ℕ) (_ : l∈range 4) :
      ∑ i ∈ range n, esbPermit B u v τ f k (i+l) ≤ M.p := by
    let F := esbPermit B u v τ f k
    have hs : ∑ i ∈ range (l+n), F i ≤ M.p := by
      have hp := h.paid _ (hf k) (l+n)
      rw [Finset.card_filter] at hp
      apply le_trans _ hp
      apply sum_le_sum
      intro i _
      dsimp only [F,esbPermit,esbRow]
      apply le_of_eq; congr 1
    rw [sum_range_add] at hs
    simpa [add_comm l] using (Nat.le_add_left _ _).trans hs
  unfold esbMinor
  rw [←mul_sum,sum_comm]
  apply (Nat.mul_le_mul_left 16 (sum_le_sum hh)).trans
  rw [sum_const,card_range,smul_eq_mul,←mul_assoc]
  exact le_rfl

end EPSBBudget

section EPSBMinor
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esbR_zero (i : ℕ) : esbR 0 i = 4*2^i := by
  rw [esbR,pow_zero,one_mul,pow_add,mul_comm (2^i)]
  rfl

lemma esb_ann {S : Finset ℕ} (ht : t+2^i ≤ w) (hw : w < t+16*2^i) (hs : w∈S) :
    ∃ l∈range 4, ecAnn S t (i+l) := by
  let m := Nat.log 2 (w-t)
  have hi : i ≤ m := Nat.le_log_of_pow_le (by decide) (by omega)
  have he : w-t ≠ 0 := by have := Nat.two_pow_pos i;omega
  have hh : m < i+4 := Nat.log_lt_of_lt_pow he (by
    rw [pow_add,mul_comm]
    omega)
  refine ⟨m-i,mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le hi]
  have h₁ : 2^m ≤ w-t := Nat.pow_log_le_self _ he
  have h₂ : w-t < 2*2^m := by
    rw [←pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  exact ⟨w,hs,by omega,by omega⟩

lemma esb_minor_budget :
    esbBudget (esbLayer B u v τ f 4 0 i) (esbMinor B u v τ f) i := by
  intro k V hV hs
  have hb (w) (hw : w∈V) : τ (f k) ≤ w ∧ w < τ (f k)+16*2^i := by
    have hh := (mem_filter.mp (hV hw)).2.2
    rw [esbR_zero] at hh
    omega
  rcases V.eq_empty_or_nonempty with hv|⟨w,hw⟩
  · rw [hv,card_empty];exact Nat.zero_le _
  obtain ⟨hs',hu,ht,_⟩ := mem_filter.mp (hV hw)
  obtain ⟨l,hl,hh⟩ := esb_ann ht (hb _ hw).2 hs'
  have hz : u+2^(i+l) ≤ τ (f k)+(τ (f k)-u) := by
    have hy := Nat.pow_le_pow_right (by decide : 0<2)
      (show i+l ≤ i+3 from Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hl)) _)
    rw [pow_add _ i 3] at hy
    rw [esbR_zero] at hu
    omega
  have h₁ : esbPermit B u v τ f k (i+l) = 1 := ite_eq_left ⟨hz,hh⟩
  have h₂ : 1 ≤ ∑ j ∈ range 4, esbPermit B u v τ f k (i+j) := by
    rw [← h₁]
    exact single_le_sum (f:=fun j => esbPermit B u v τ f k (i+j)) (fun _ _ => Nat.zero_le _) hl
  exact (esb_sep_card hs hb).trans (Nat.le_mul_of_pos_right _ h₂)

end EPSBMinor

section EPSBFind
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

def esbGood (B : Finset ℕ) (u b W r d i : ℕ) :=
  W+esbLag B r ≤ 2^i ∧ u+esbR d i+W ≤ b

lemma esb_find (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hZ : esbLocal B u τ f ⊆ Z) (ht : t∈Z) (ht' : t<b' j)
    (hw : w∈epfSupport B (a' j) v (emAngle (σ j) f))
    (h₁ : t ≤ w) (h₂ : w<t+l*esbR d i) (hl : l ≤ 3) (hg : esbGood B u (b' j) W r d i) :
    esbTicket Z (esbCent τ f W) (esbLayer B u v τ f (l+1) d i) d i t w := by
  obtain ⟨k,hk,y,hy,hy',hy''⟩ := esb_row h hr hj hw
  obtain ⟨h₃,h₄⟩ := hg
  have htau : τ (f k) ≤ v := by
    have := (he.bounds _ (h.rows k)).2
    omega
  by_cases hs : y ≤ τ (f k)
  · exact ⟨y,by omega,by omega,by omega,Or.inl (hZ (esb_local_hidden hy hs htau))⟩
  by_cases hs' : y < τ (f k)+2^i
  · refine ⟨max t (τ (f k)),by omega,by omega,by omega,Or.inl ?_⟩
    exact max_choice _ _ |>.elim (fun h => h.symm ▸ ht) (fun h => h.symm ▸ hZ (esb_local_mem k))
  have h₅ := esbR_base d i
  have h₆ : l*esbR d i ≤ 3*esbR d i := Nat.mul_le_mul_right _ hl
  refine ⟨y,by omega,by omega,by omega,Or.inr ⟨k,by rw [esbCent];omega,
    by rw [esbCent];omega,?_⟩⟩
  rw [esbLayer,Nat.succ_mul]
  exact mem_filter.mpr ⟨hy,by omega,by omega,by omega⟩

end EPSBFind

section EPSBGood
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esb_good_ordinary (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hZ : esbLocal B u τ f ⊆ Z) (ht : t∈Z) (ht' : t<b' j)
    (hc : ecAnn (epfSupport B (a' j) v (emAngle (σ j) f)) t (i+2))
    (hg : esbGood B u (b' j) W r 0 i) :
    1 ≤ esbToll Z (esbCent τ f W) (esbMinor B u v τ f) 0 i t := by
  obtain ⟨w,hw,h₁,h₂⟩ := hc
  rw [show 2^(i+2) = esbR 0 i by simp [esbR]] at h₁ h₂
  have hp := esbR_base 0 i
  have hp' := Nat.two_pow_pos i
  let U : Finset ℕ := {t,w}
  have hw' : t<w := by omega
  have hu : ∀ z ∈ U, z < t+2*esbR 0 i := by
    simp only [U,mem_insert,mem_singleton]
    try intros
    omega
  have hs : esbSep U (2^(i+2)) := by
    unfold esbSep
    simp only [U,mem_insert,mem_singleton]
    try intros
    simp [esbR] at h₁
    omega
  have hz : ∀ z∈U,
      esbTicket Z (esbCent τ f W) (esbLayer B u v τ f 4 0 i) 0 i t z := by
    intro z hz
    rcases (show z=t ∨ z=w by simpa [U] using hz) with rfl|rfl
    · exact ⟨z,le_rfl,by omega,by omega,Or.inl ht⟩
    exact esb_find (l:=3) h he hr hj hZ ht ht' hw hw'.le (by omega) (by omega) hg
  have hv := esb_ticket_total hu hs hz esb_minor_budget
  rw [show U.card = 2 by simp [U,hw'.ne]] at hv
  omega

lemma esb_good_rich (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hZ : esbLocal B u τ f ⊆ Z) (ht : t∈Z) (ht' : t<b' j)
    (hc : ecRich (epfSupport B (a' j) v (emAngle (σ j) f))
      t (t+esbR d i) (2^(i+2)) (m+1))
    (hg : esbGood B u (b' j) W r d i) (hf : esbBudget (esbLayer B u v τ f 2 d i) F i) :
    m ≤ esbToll Z (esbCent τ f W) F d i t := by
  obtain ⟨U,hU,hu,hs,hc⟩ := hc
  have hv := esb_ticket_total (t:=t) (d:=d)
    (fun z hz => (hu z hz).2.trans_le (by omega)) (show esbSep U (2^(i+2)) from hs)
    (fun z hz => esb_find (l:=1) h he hr hj hZ ht ht' (hU hz)
      (hu z hz).1 (by simpa using (hu z hz).2) (by decide) hg) hf
  omega

end EPSBGood

section EPSBSingles
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

def esbCut (B : Finset ℕ) (W r : ℕ) := W + esbLag B r + 2

lemma esb_cut (hi : esbCut B W r ≤ i+2) :
    W+esbLag B r ≤ 2^i := by
  unfold esbCut at hi
  exact le_trans (by omega) Nat.lt_two_pow_self.le

lemma esb_single_bad (B : Finset ℕ) (r W u b n : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hp : ∀ i<n, P i → i<Nat.log 2 (b-u+1)+W+1) :
    ((range n).filter P).card ≤ esbCut B W r + W + 2 +
      ((range n).filter (fun i => P (i+2) ∧ esbGood B u b W r 0 i)).card := by
  let T := (range n).filter (fun i => P (i+2) ∧ esbGood B u b W r 0 i)
  let m := Nat.log 2 (b-u+1)
  have he : (range n).filter P ⊆
      (range (esbCut B W r) ∪ Ico (m-1) (m+W+1)) ∪ T.image (·+2) := by
    intro i hi
    obtain ⟨hn,h⟩ := mem_filter.mp hi
    have hn' := mem_range.mp hn
    have hi' : i < m+W+1 := hp i hn' h
    rcases lt_or_ge i (esbCut B W r) with hi|hi
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr hi))
    rcases le_or_gt (m-1) i with hh|hh
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨hh,hi'⟩))
    have h₂ : 2 ≤ i := by unfold esbCut at hi;omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' h₂
    have hz : 2^(i+2+1) ≤ b-u+1 :=
      (Nat.pow_le_pow_right (by decide : 0<2) (show i+2+1 ≤ m by omega)).trans
        (Nat.pow_log_le_self _ (by omega))
    rw [pow_succ',pow_add _ i] at hz
    have h₃ := esb_cut hi
    have := Nat.two_pow_pos i
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr (by omega),h,h₃,by rw [esbR_zero];omega⟩,rfl⟩)
  apply (card_le_card he).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add _ card_image_le
  apply (card_union_le _ _).trans
  rw [card_range,Nat.card_Ico]
  omega

lemma esb_singles (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hS : S ⊆ Ico (a' j) (b' j))
    (P : ℕ → ℕ → Prop) [∀ t, DecidablePred (P t)]
    (hp : ∀ t∈S, ∀ i<n, P t i → i<Nat.log 2 (b' j-u+1)+W+1)
    (hsep : ∀ i, esbSep (S.filter (fun t => P t i)) (2^i))
    (hc : ∀ t∈S, ∀ i, P t i → ecAnn (epfSupport B (a' j) v (emAngle (σ j) f)) t i) :
    ∑ t∈S, ((range n).filter (P t)).card ≤
      S.card*(esbCut B W r+W+2) + (40*(r*(M.h+1)+S.card) + 4*r*(64*M.p)) := by
  let Z := esbLocal B u τ f ∪ S
  let T (i : ℕ) := S.filter (fun t => P t (i+2) ∧ esbGood B u (b' j) W r 0 i)
  have hs (i) (_ : i<n) : esbSep (T i) (esbR 0 i) := by
    have ht : T i ⊆ S.filter (fun t => P t (i+2)) :=
      fun _ hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,(mem_filter.mp hh).2.1⟩
    rw [esbR,pow_zero,one_mul]
    exact fun _ hh _ hh' => hsep _ _ (ht hh) _ (ht hh')
  have hz : Z.card ≤ r*(M.h+1)+S.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (esb_local_card he h.rows) _)
  have hf := esb_toll_total Z T (esbCent τ f W) (esbMinor B u v τ f)
    hs (fun k => esb_minor_total he h.rows k n)
  apply (sum_le_sum (s:=S) (fun t ht =>
    esb_single_bad B r W u (b' j) n (P t) (hp _ ht))).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul]
  apply Nat.add_le_add_left
  simp only [card_filter]
  rw [sum_comm]
  simp only [←card_filter]
  apply le_trans _ (hf.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _))
  apply sum_le_sum
  intro i _
  change (T i).card ≤ _
  rw [show (T i).card = ∑ _ ∈ T i, (1:ℕ) by simp]
  apply sum_le_sum
  intro t ht
  obtain ⟨ht,hp,hg⟩ := mem_filter.mp ht
  exact esb_good_ordinary h he hr hj subset_union_left (mem_union_right _ ht)
    (mem_Ico.mp (hS ht)).2 (hc t ht _ hp) hg

end EPSBSingles

section EPSBPrivate
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

def esbSpeed (B : Finset ℕ) (W r : ℕ) := esbCut B W r + W + 42 + 300*r

lemma esb_speed (B : Finset ℕ) (r W s : ℕ) (M : efsMeta) :
    s*(esbCut B W r+W+2)+(40*(r*(M.h+1)+s)+4*r*(64*M.p)) ≤
      esbSpeed B W r*(M.h+M.p+1+s) := by
  let a := esbCut B W r + W + 42
  have h₁ := Nat.mul_le_mul_left a (Nat.le_add_left s (M.h+M.p+1))
  have h₂ := Nat.mul_le_mul_left (300*r) (Nat.le_add_right (M.h+M.p+1) s)
  unfold esbSpeed
  dsimp only [a] at h₁
  linarith only [h₁,h₂,Nat.zero_le (r*M.h),Nat.zero_le (r*M.p),Nat.zero_le r]

lemma esb_cross (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J) (ha : esbSpeed B W r ≤ A) :
    ejCross B (a' j) (b' j) v A (M.h+M.p+1) (emAngle (σ j) f) := by
  intro S hS
  let P (t i : ℕ) := a' j+2^i ≤ t ∧ ecRoom S t (2^i) ∧
    ecAnn (epfSupport B (a' j) v (emAngle (σ j) f)) t i
  have hp (t) (ht : t∈S) (i : ℕ) (_ : i<v) (h₁ : P t i) :
      i < Nat.log 2 (b' j-u+1)+W+1 := by
    have := (mem_Ico.mp (hS ht)).2
    have := (h.cuts _ hj).1
    have := h₁.1
    have := Nat.le_log_of_pow_le (by decide : 1<2) (show 2^i ≤ b' j-u+1 by omega)
    omega
  have hs (i : ℕ) : esbSep (S.filter fun t => P t i) (2^i) :=
    fun t ht w hw => (mem_filter.mp hw).2.2.1 t (mem_filter.mp ht).1
  have hh := esb_singles h he hr hj hS P hp hs (fun _ _ _ hp => hp.2.2)
  exact hh.trans ((esb_speed _ _ _ _ _).trans (Nat.mul_le_mul_right _ ha))

lemma esb_private (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J) :
    ejPrivate B (a' j) (b' j) v (Nat.log 2 (b' j-u+1)+W) (emAngle (σ j) f) ≤
      esbSpeed B W r * (M.h+M.p+1+
        (epfSupport B (a' j) (b' j) (emAngle (σ j) f)).card) := by
  let P := ecPrivate B (a' j) v (emAngle (σ j) f)
  let S := epfSupport B (a' j) (b' j) (emAngle (σ j) f)
  have hs (i : ℕ) : esbSep (S.filter fun t => P t i) (2^i) :=
    fun _ ht _ hw => ecPrivate.sep (mem_filter.mp ht).2 (mem_filter.mp hw).2
  apply le_trans _ (esb_speed _ _ _ _ _)
  apply esb_singles h he hr hj (show S ⊆ Ico (a' j) (b' j) from filter_subset _ _) P _ hs
  · intro t _ i hp
    obtain ⟨_,w,hw,h₁,h₂,_⟩ := hp
    exact ⟨w,hw,h₁,h₂⟩
  exact fun _ _ _ hi _ => hi.trans (Nat.lt_succ_self _)

end EPSBPrivate

section EPSBCut
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esb_truncated (B : Finset ℕ) (a b v H : ℕ) (x : ℝ) :
    ejPrivate B a b v H x ≤
      32*(epfSupport B a b x).card + H*2^H := by
  let S := epfSupport B a b x
  let T (i : ℕ) := S.filter (fun t => ecPrivate B a v x t i)
  let Y (i : ℕ) := (T i).filter (fun t => ecAnn S t i)
  have he (i) (hi : i∈range H) : (T i).card ≤ (Y i).card + 2^H := by
    have hh : T i ⊆ Y i ∪ Ico (b-2^H) b := by
      intro t ht
      obtain ⟨ht',hp⟩ := mem_filter.mp ht
      obtain ⟨_,w,hw,h₁,h₂,_⟩ := hp
      rcases lt_or_ge w b with hh|hh
      · have hw' : w∈S := mem_filter.mpr
          ⟨mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hw).1).1,hh⟩,(mem_filter.mp hw).2⟩
        exact mem_union_left _ (mem_filter.mpr ⟨ht,w,hw',h₁,h₂⟩)
      have := Nat.pow_le_pow_right (by decide : 0<2)
        (show i+1 ≤ H from mem_range.mp hi)
      rw [pow_succ'] at this
      exact mem_union_right _ (mem_Ico.mpr ⟨by omega,(mem_Ico.mp (mem_filter.mp ht').1).2⟩)
    apply ((card_le_card hh).trans (card_union_le _ _)).trans
    rw [Nat.card_Ico]
    apply Nat.add_le_add_left
    generalize 2^H=d
    omega
  have hh : ∑ i ∈ range H, (Y i).card ≤ 32*S.card := by
    apply epf_paid_scales
    · intro i _ t ht
      exact ⟨(mem_filter.mp (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩
    exact fun _ _ _ ht _ hs =>
      ecPrivate.sep (mem_filter.mp (mem_filter.mp ht).1).2 (mem_filter.mp (mem_filter.mp hs).1).2
  have hz := sum_le_sum he
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at hz
  apply le_trans _ (hz.trans (Nat.add_le_add_right hh _))
  simp only [ejPrivate,ecSecret,T,S,card_filter]
  exact (sum_comm).le

end EPSBCut

section EPSBPrivateAll
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

def esbAll (B : Finset ℕ) (W r : ℕ) :=
  esbSpeed B W r * (1+r+emCoefficient B*r+emCoefficient B*r*(r+W))

lemma esb_all_speed (B : Finset ℕ) (W r : ℕ) :
    esbSpeed B W r ≤ esbAll B W r := by
  apply Nat.le_mul_of_pos_right
  omega

lemma esb_all_pos (B : Finset ℕ) (W r : ℕ) : 1 ≤ esbAll B W r :=
  le_trans (by unfold esbSpeed;omega) (esb_all_speed _ _ _)

lemma esb_private_all (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) :
    ∑ j∈J, ejPrivate B (a' j) (b' j) v (Nat.log 2 (b' j-u+1)+W) (emAngle (σ j) f) ≤
      esbAll B W r*(M.h+M.p+1) := by
  apply (sum_le_sum (s:=J) (fun j hj => esb_private h he hr hj)).trans
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,esbAll,mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ h.steps) (h.count he hr)).trans
  let c := emCoefficient B*r
  let x := M.h+M.p+1
  have he' : M.h ≤ x := by unfold x;omega
  have hp : 1 ≤ x := by unfold x;omega
  change r*x+(c*M.h+c*(r+W)) ≤ (1+r+c+c*(r+W))*x
  linarith only [Nat.mul_le_mul_left c he',Nat.mul_le_mul_left (c*(r+W)) hp,hp]

lemma esb_cut_all (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (H : ℕ) :
    ∑ j∈J, ejPrivate B (a' j) (b' j) v H (emAngle (σ j) f) ≤
      32*(emCoefficient B*r*M.h + emCoefficient B*r*(r+W)) + r*(H*2^H) := by
  apply (sum_le_sum (s:=J) (fun j _ =>
    esb_truncated B (a' j) (b' j) v H (emAngle (σ j) f))).trans
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h.count he hr))
    (Nat.mul_le_mul_right _ h.steps)

end EPSBPrivateAll

section EPSBProbe
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

def esbProbeAt (Z : Finset ℕ) (c : Fin r → ℕ) (F : Fin r → ℕ → ℕ)
    (S : Finset ℕ) (a d m i t : ℕ) :=
  a+esbR d i ≤ t ∧ ecRoom S t (esbR d i) ∧ m ≤ esbToll Z c F d i t

noncomputable def esbProbe (Z : Finset ℕ) (c : Fin r → ℕ) (F : Fin r → ℕ → ℕ)
    (S : Finset ℕ) (a d m n t : ℕ) :=
  ((range n).filter (fun i => esbProbeAt Z c F S a d m i t)).card

lemma esb_probe (h : ejRun X τ u v W r J a' b' f σ)
    (Z : Finset ℕ) (c : Fin r → ℕ) (F : Fin r → ℕ → ℕ)
    (V : ℕ → Finset ℕ) (hv : ∀ j∈J, V j ⊆ Ico (a' j) (b' j)) (d m n : ℕ)
    (hf : ∀ j, ∑ i ∈ range n, F j i ≤ A) :
    m * (∑ j∈J, ∑ t∈V j, esbProbe Z c F (V j) (a' j) d m n t) ≤
      8*(d+5)*Z.card + 4*r*A := by
  let L (i j : ℕ) := (V j).filter (esbProbeAt Z c F (V j) (a' j) d m i)
  let T (i : ℕ) := J.biUnion (L i)
  have he (i j : ℕ) (hj : j∈J) : L i j ⊆ Ico (a' j) (b' j) :=
    (filter_subset _ _).trans (hv _ hj)
  have hs (i : ℕ) (_ : i<n) : esbSep (T i) (esbR d i) := by
    intro t ht s hs hts
    obtain ⟨j,hj,ht⟩ := mem_biUnion.mp ht
    obtain ⟨k,hk,hs⟩ := mem_biUnion.mp hs
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (he _ _ hj ht)
    obtain ⟨h₃,h₄⟩ := mem_Ico.mp (he _ _ hk hs)
    obtain ⟨_,h₅,h₆,_⟩ := mem_filter.mp hs
    rcases lt_trichotomy j k with hh|rfl|hh
    · have := h.order _ hj _ hk hh
      omega
    · exact h₆ _ (mem_filter.mp ht).1 hts
    have := h.order _ hk _ hj hh
    omega
  have hc (j) (_ : j∈J) :
      ∑ t∈V j, esbProbe Z c F (V j) (a' j) d m n t =
        ∑ i∈range n,(L i j).card := by
    simp only [esbProbe,L,card_filter]
    rw [sum_comm]
  rw [sum_congr rfl hc,sum_comm,mul_sum]
  apply le_trans _ (esb_toll_total Z T c F hs hf)
  apply sum_le_sum
  intro i _
  have hh : ∑ j∈J,(L i j).card ≤ (T i).card :=
    h.disjoint (L i) (he i) (fun j hj _ ht => mem_biUnion.mpr ⟨j,hj,ht⟩)
  apply (Nat.mul_le_mul_left m hh).trans
  rw [mul_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro t ht
  obtain ⟨j,_,ht⟩ := mem_biUnion.mp ht
  exact (mem_filter.mp ht).2.2.2

lemma esb_rich_div (h : G.M*n ≤ 8*(G.d+5)*m + 4*r*((G.d+4)*s)) :
    G.Z*n ≤ 10*m + 4*r*s := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<4*(G.d+1) by positivity)
  rw [←mul_assoc]
  apply ((Nat.mul_le_mul_right _ G.sum).trans h).trans
  linarith only [Nat.zero_le (G.d*m),Nat.zero_le (r*G.d*s)]

end EPSBProbe

section EPSBTail
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

def esbRadius (d l : ℕ) := 2^d*2^l

def esbDepth (B : Finset ℕ) (W r d : ℕ) :=
  W+2*esbRadius d (esbCut B W r)

noncomputable def esbHoles (B : Finset ℕ) (u b W r d n t : ℕ) :=
  (range n).filter (fun l => b ≤ t+esbDepth B W r d ∧
    (l < esbCut B W r ∨
      u+esbRadius d l ≤ t ∧ b < u+esbRadius d l+W))

lemma esb_radius_mono (d : ℕ) : Monotone (esbRadius d) :=
  fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)

lemma esb_top_disjoint (hl : esbCut B W r ≤ l) (hk : l < k)
    (ht : t < b) (h₁ : b < u+esbRadius d l+W)
    (h₂ : u+esbRadius d k ≤ t) : False := by
  have hw : W ≤ esbRadius d l :=
    le_trans (by unfold esbCut at hl; omega : W≤l)
      (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))
  have he : 2*esbRadius d l ≤ esbRadius d k := by
    apply le_trans _ (esb_radius_mono d (show l+1≤k from hk))
    dsimp only [esbRadius]
    rw [pow_succ']
    exact le_of_eq (by ring)
  omega

lemma esb_holes_bound (ht : t < b) :
    (esbHoles B u b W r d n t).card ≤
      if b ≤ t+esbDepth B W r d then esbCut B W r+1 else 0 := by
  split
  · let U := (range n).filter (fun l => esbCut B W r ≤ l ∧
        u+esbRadius d l ≤ t ∧ b < u+esbRadius d l+W)
    have h₀ : U.card ≤ 1 := by
      apply card_le_one.mpr
      intro l hl k hk
      obtain ⟨_,hl,h₁,h₂⟩ := mem_filter.mp hl
      obtain ⟨_,hk,h₃,h₄⟩ := mem_filter.mp hk
      rcases lt_trichotomy l k with hh|hh|hh
      · exact False.elim (esb_top_disjoint hl hh ht h₂ h₃)
      · exact hh
      exact False.elim (esb_top_disjoint hk hh ht h₄ h₁)
    have he : esbHoles B u b W r d n t ⊆ range (esbCut B W r) ∪ U := by
      intro l hl
      obtain ⟨hl,_,h₁⟩ := mem_filter.mp hl
      rcases lt_or_ge l (esbCut B W r) with hh|hh
      · exact mem_union_left _ (mem_range.mpr hh)
      exact mem_union_right _ (mem_filter.mpr ⟨hl,hh,h₁.resolve_left hh.not_gt⟩)
    exact ((card_le_card he).trans (card_union_le _ _)).trans
      (Nat.add_le_add (card_range _).le h₀)
  rename_i h
  simp [esbHoles,h]

lemma esb_holes_total (hs : S ⊆ Ico a b) :
    ∑ t∈S, (esbHoles B u b W r d n t).card ≤
      esbDepth B W r d * (esbCut B W r+1) := by
  apply (sum_le_sum (s:=S) (fun t ht =>
    esb_holes_bound (B:=B) (u:=u) (W:=W) (r:=r) (d:=d) (n:=n)
      (mem_Ico.mp (hs ht)).2)).trans
  rw [←sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  have hh : S.filter (fun t => b ≤ t+esbDepth B W r d) ⊆ Ico (b-esbDepth B W r d) b :=
    fun t ht => mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr
      (mem_filter.mp ht).2,(mem_Ico.mp (hs (mem_filter.mp ht).1)).2⟩
  apply (card_le_card hh).trans
  rw [Nat.card_Ico]
  generalize esbDepth B W r d = z
  omega

end EPSBTail

section EPSBRadius
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esb_radius (B : Finset ℕ) (W r : ℕ)
    (hl : l<n) (ht : u+esbRadius d l ≤ t) (hb : b ≤ t+2*esbRadius d l) :
    l∈esbHoles B u b W r d n t ∨ ∃ i, l=i+2 ∧ esbGood B u b W r d i := by
  rcases lt_or_ge l (esbCut B W r) with hh|hh
  · have := esb_radius_mono d hh.le
    exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hl,by unfold esbDepth;omega,Or.inl hh⟩)
  rcases lt_or_ge b (u+esbRadius d l+W) with h|h
  · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hl,by unfold esbDepth;omega,Or.inr ⟨ht,h⟩⟩)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 2≤l by unfold esbCut at hh;omega)
  exact Or.inr ⟨i,rfl,esb_cut hh,h⟩

lemma esb_card_split {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ l<n, P l → Q l ∨ l∈V ∨ ∃ i, l=i+2 ∧ esbProbeAt Z c F S a d m i t) :
    ((range n).filter P).card ≤ ((range n).filter Q).card + V.card +
      esbProbe Z c F S a d m n t := by
  let T := (range n).filter (fun i => esbProbeAt Z c F S a d m i t)
  have he : (range n).filter P ⊆ ((range n).filter Q ∪ V) ∪ T.image (·+2) := by
    intro l hl
    obtain ⟨hl,hh⟩ := mem_filter.mp hl
    have hh' := mem_range.mp hl
    rcases h l hh' hh with hh|hh|⟨i,rfl,hi⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl,hh⟩))
    · exact mem_union_left _ (mem_union_right _ hh)
    exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩,rfl⟩)
  exact ((card_le_card he).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le)

lemma esb_support_sub (h : b ≤ v) (B : Finset ℕ) (a : ℕ) (x : ℝ) :
    epfSupport B a b x ⊆ epfSupport B a v x :=
  filter_subset_filter _ (Ico_subset_Ico_right h)

lemma esb_support_cut (h : w∈epfSupport B a v x) (hb : w<b) :
    w∈epfSupport B a b x :=
  mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp h).1).1,hb⟩,(mem_filter.mp h).2⟩

lemma esb_room_local (hat : a<t) (hb : b≤v)
    (h : ecRoom (ejLater a t (epfSupport B a v x)) t R) :
    a+R ≤ t ∧ ecRoom (insert a (epfSupport B a b x)) t R := by
  rw [ejLater,ite_eq_left hat] at h
  exact ⟨h _ (mem_insert_self _ _) hat,fun _ hz =>
    h _ (insert_subset_insert a (esb_support_sub hb B a x) hz)⟩

lemma esb_later (h : w∈ejLater a t S) (ht : t≤w) : a<t ∧ w∈S := by
  rw [ejLater] at h
  split at h
  · rename_i h₀
    exact ⟨h₀,(mem_insert.mp h).resolve_left (by omega)⟩
  exact False.elim (notMem_empty _ h)

end EPSBRadius

section EPSBOrdinary
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esb_paid (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hZ : esbLocal B u τ f ⊆ Z) (ht : t∈Z) (ht' : t<b' j)
    (n : ℕ) :
    let V := epfSupport B (a' j) v (emAngle (σ j) f)
    let S := epfSupport B (a' j) (b' j) (emAngle (σ j) f)
    ((range n).filter (ecPaid (ejLater (a' j) t V) t)).card ≤
      ((range n).filter (ecPaid (insert (a' j) S) t)).card +
      (esbHoles B u (b' j) W r 0 n t).card +
      esbProbe Z (esbCent τ f W) (esbMinor B u v τ f) S (a' j) 0 1 n t := by
  intro V S
  apply esb_card_split
  intro l hl hh
  obtain ⟨h₁,w,hw,h₂,h₃⟩ := hh
  obtain ⟨hat,hw⟩ := esb_later hw (le_trans (Nat.le_add_right _ _) h₂)
  obtain ⟨hu,_,hb⟩ := h.cuts _ hj
  obtain ⟨h₄,h₅⟩ := esb_room_local hat hb h₁
  rcases lt_or_ge w (b' j) with hh|hh
  · exact Or.inl ⟨h₅,w,mem_insert_of_mem (esb_support_cut hw hh),h₂,h₃⟩
  right
  rcases esb_radius (d:=0) B W r hl
      (show u+esbRadius 0 l ≤ t by simp [esbRadius];omega)
      (show b' j ≤ t+2*esbRadius 0 l by simp [esbRadius];omega) with hh|⟨i,rfl,hg⟩
  · exact Or.inl hh
  refine Or.inr ⟨i,rfl,?_,?_,?_⟩
  · simpa only [esbR,pow_zero,one_mul] using h₄
  · rw [esbR,pow_zero,one_mul]
    exact fun _ hh => h₅ _ (mem_insert_of_mem hh)
  exact esb_good_ordinary h he hr hj hZ ht ht' ⟨w,hw,h₂,h₃⟩ hg

end EPSBOrdinary

section EPSBRich
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esb_big (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hZ : esbLocal B u τ f ⊆ Z) (ht : t∈Z) (ht' : t<b' j)
    (hf : ∀ i, esbBudget (esbLayer B u v τ f 2 G.d i) F i)
    (n : ℕ) :
    let V := epfSupport B (a' j) v (emAngle (σ j) f)
    let S := epfSupport B (a' j) (b' j) (emAngle (σ j) f)
    ((range n).filter (ecBig G (ejLater (a' j) t V) t)).card ≤
      ((range n).filter (ecBig G (insert (a' j) S) t)).card +
      (esbHoles B u (b' j) W r G.d n t).card +
      esbProbe Z (esbCent τ f W) F S (a' j) G.d G.M n t := by
  intro V S
  apply esb_card_split
  intro l hl hh
  obtain ⟨h₁,U,hU,h₂,h₃,h₄⟩ := hh
  have hc (w) (hw : w∈U) := esb_later (hU hw) (h₂ _ hw).1
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<U.card by omega)
  obtain ⟨hu,_,hb⟩ := h.cuts _ hj
  obtain ⟨h₅,h₆⟩ := esb_room_local (hc _ hw).1 hb h₁
  rcases le_or_gt (t+2^G.d*2^l) (b' j) with hh|hh
  · left
    refine ⟨h₆,U,?_,h₂,h₃,h₄⟩
    exact fun z hz => mem_insert_of_mem
      (esb_support_cut (hc z hz).2 ((h₂ z hz).2.trans_le hh))
  have hs : esbRadius G.d l ≤ 2^(l+G.E) := by
    rw [esbRadius,mul_comm,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left G.de _)
  have he' : b' j < t+esbRadius G.d l := hh
  right
  rcases esb_radius B W r hl (show u+esbRadius G.d l ≤ t by omega)
      (show b' j ≤ t+2*esbRadius G.d l by omega) with hh|⟨i,rfl,hg⟩
  · exact Or.inl hh
  refine Or.inr ⟨i,rfl,?_,?_,?_⟩
  · exact (Nat.add_le_add_left hs _).trans h₅
  · exact fun _ hh => ecRoom_mono h₆ hs _ (mem_insert_of_mem hh)
  exact esb_good_rich h he hr hj hZ ht ht'
    ⟨U,fun z hz => (hc z hz).2,h₂,h₃,h₄⟩ hg (hf i)

end EPSBRich

section EPSBLevel
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

def esbBorder (B : Finset ℕ) (W r : ℕ) (G : ecParams) :=
  esbDepth B W r 0 * (esbCut B W r+1) +
    G.Z * (esbDepth B W r G.d * (esbCut B W r+1))

noncomputable def esbCounters (Z : Finset ℕ) (c : Fin r → ℕ) (F : Fin r → ℕ → ℕ)
    (S : Finset ℕ) (a d m n : ℕ) :=
  ∑ t∈S, esbProbe Z c F S a d m n t

lemma esb_local_level (S : Finset ℕ) (a n : ℕ) (G : ecParams) :
    ∑ t∈S, ecLevel G (insert a S) t n ≤ 33*(S.card+1) := by
  apply le_trans _ ((ecLevel_total G (insert a S) n).trans
    (Nat.mul_le_mul_left _ (card_insert_le a S)))
  exact sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun _ _ _ => Nat.zero_le _)

lemma esb_level (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g D K L X τ M)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hZ : esbLocal B u τ f ⊆ Z)
    (hS : epfSupport B (a' j) (b' j) (emAngle (σ j) f) ⊆ Z)
    (hf : ∀ i, esbBudget (esbLayer B u v τ f 2 G.d i) F i)
    (n : ℕ) :
    let S := epfSupport B (a' j) (b' j) (emAngle (σ j) f)
    ejLevels G B (a' j) (b' j) v n (emAngle (σ j) f) ≤
      33*(S.card+1) + esbBorder B W r G +
      esbCounters Z (esbCent τ f W) (esbMinor B u v τ f) S (a' j) 0 1 n +
      G.Z * esbCounters Z (esbCent τ f W) F S (a' j) G.d G.M (n-G.E) := by
  intro S
  let V := epfSupport B (a' j) v (emAngle (σ j) f)
  have hs : S ⊆ Ico (a' j) (b' j) := filter_subset _ _
  have hh (t) (ht : t∈S) :
      ecLevel G (ejLater (a' j) t V) t n ≤
        ecLevel G (insert (a' j) S) t n +
        ((esbHoles B u (b' j) W r 0 n t).card +
          G.Z*(esbHoles B u (b' j) W r G.d (n-G.E) t).card) +
        esbProbe Z (esbCent τ f W) (esbMinor B u v τ f) S (a' j) 0 1 n t +
        G.Z * esbProbe Z (esbCent τ f W) F S (a' j) G.d G.M (n-G.E) t := by
    have hc := esb_paid h he hr hj hZ (hS ht) (mem_Ico.mp (hs ht)).2 n
    have hd := esb_big (G:=G) h he hr hj hZ (hS ht) (mem_Ico.mp (hs ht)).2 hf (n-G.E)
    rw [ecLevel,ecLevel]
    apply (Nat.add_le_add hc (Nat.mul_le_mul_left G.Z hd)).trans
    dsimp only [V,S]
    exact le_of_eq (by ring)
  apply (sum_le_sum hh).trans
  simp only [sum_add_distrib,←mul_sum]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (esb_local_level _ _ _ _)
    (Nat.add_le_add (esb_holes_total hs) (Nat.mul_le_mul_left _ (esb_holes_total hs)))) le_rfl) le_rfl

end EPSBLevel

section EPSBRun
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esb_level_run (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v g (G.d+3) K L X τ M)
    (hr : ∀ b∈B, 2≤b) (n : ℕ) :
    let k := emCoefficient B*r*M.h + emCoefficient B*r*(r+W)
    ∑ j∈J, ejLevels G B (a' j) (b' j) v n (emAngle (σ j) f) ≤
      33*(k+r) + r*esbBorder B W r G +
      (40*(r*(M.h+1)+k)+4*r*(64*M.p)) + (10*(r*(M.h+1)+k)+4*r*M.b) := by
  intro k
  let S (j : ℕ) := epfSupport B (a' j) (b' j) (emAngle (σ j) f)
  let Z := esbLocal B u τ f ∪ J.biUnion S
  let c := esbCent τ f W
  let O := esbMinor B u v τ f
  obtain ⟨F,hF,hF'⟩ := esb_rich_budget he h.rows
  have hs (j) (_ : j∈J) : S j ⊆ Ico (a' j) (b' j) := filter_subset _ _
  have hh (j) (hj : j∈J) : S j ⊆ Z :=
    fun _ ht => mem_union_right _ (mem_biUnion.mpr ⟨j,hj,ht⟩)
  have hc : ∑ j∈J, (S j).card ≤ k := h.count he hr
  have hz : Z.card ≤ r*(M.h+1)+k :=
    (card_union_le _ _).trans (Nat.add_le_add (esb_local_card he h.rows) (card_biUnion_le.trans hc))
  have h₁ : ∑ j∈J, esbCounters Z c O (S j) (a' j) 0 1 n ≤
      40*(r*(M.h+1)+k)+4*r*(64*M.p) := by
    have hh := esb_probe h Z c O S hs 0 1 n (fun i => esb_minor_total he h.rows i n)
    rw [one_mul] at hh
    exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _)
  have h₂ : G.Z * (∑ j∈J, esbCounters Z c F (S j) (a' j) G.d G.M (n-G.E)) ≤
      10*(r*(M.h+1)+k)+4*r*M.b := by
    apply esb_rich_div
    exact (esb_probe h Z c F S hs G.d G.M (n-G.E) (fun i => hF i (n-G.E))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) _)
  have h₀ : ∑ j∈J, ((S j).card+1) ≤ k+r := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    exact Nat.add_le_add hc h.steps
  have hb (j) (hj : j∈J) := esb_level (G:=G) h he hr hj subset_union_left (hh _ hj) hF' n
  apply (sum_le_sum hb).trans
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,mul_one]
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at h₀
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₀)
    (Nat.mul_le_mul_right _ h.steps)) h₁) h₂

end EPSBRun

section EPSBFinal
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g : ℕ}
    {x y z : ℝ} {M : efsMeta} {G : ecParams}
variable {τ : ℝ → ℕ} {a' b' : ℕ → ℕ} {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {c : Fin r → ℕ} {F : Fin r → ℕ → ℕ} {Y' : Fin r → Finset ℕ}

lemma esb_level_coeff (c r W x y : ℕ) (M : efsMeta) :
    let k := c*r*M.h + c*r*(r+W)
    33*(k+r) + r*x + (40*(r*(M.h+1)+k)+4*r*(64*M.p)) +
      (10*(r*(M.h+1)+k)+4*r*M.b) ≤
      (83*c+310)*r*(M.h+M.p+M.b) + (83*(c*r*(r+W)+r)+r*x+r*y) := by
  intro k
  unfold k
  linarith only [Nat.zero_le (r*M.h),Nat.zero_le (r*M.p),Nat.zero_le (r*M.b),
    Nat.zero_le (c*r*M.p),Nat.zero_le (c*r*M.b),Nat.zero_le (r*y)]

lemma esb_cut_coeff (c r W x y : ℕ) (M : efsMeta) :
    32*(c*r*M.h + c*r*(r+W)) + r*y ≤
      (83*c+310)*r*M.h + (83*(c*r*(r+W)+r)+r*x+r*y) := by
  linarith only [Nat.zero_le (r*M.h),Nat.zero_le (c*r*M.h),Nat.zero_le r,
    Nat.zero_le (c*r*(r+W)),Nat.zero_le (r*x)]

lemma esb_books (hb : epfModel B p) : ejBooks B := by
  refine ⟨83*emCoefficient B+310,by omega,?_⟩
  intro G
  refine ⟨G.d+3,by omega,?_⟩
  intro r W _
  refine ⟨esbAll B W r,esb_all_pos _ _ _,?_⟩
  intro H
  refine ⟨83*(emCoefficient B*r*(r+W)+r)+r*esbBorder B W r G+r*(H*2^H),?_⟩
  intro u v g K L X τ M he J a b f σ h
  exact ⟨fun _ hj => esb_cross h he hb.radix hj (esb_all_speed _ _ _),
    fun n => (esb_level_run (G:=G) h he hb.radix n).trans (esb_level_coeff _ _ _ _ _ _),
    (esb_private_all h he hb.radix).trans (Nat.le_add_right _ _),
    (esb_cut_all h he hb.radix H).trans (esb_cut_coeff _ _ _ _ _ _)⟩

end EPSBFinal

section EPSTMass
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G : ℕ}
    {x y z ε : ℝ} {M : efsMeta} {τ : ℝ → ℕ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ} {T : Fin r → Finset ℕ}

def esuC (B : Finset ℕ) := emLag B * (emCoefficient B + 1)

lemma esu_mask (h : ejRun X τ u v W r J a' b' f σ)
    (hj : j∈J) (hat : a' j ≤ t) (hsb : s ≤ b' j) (i : Fin r)
    (ht : g*(((epfSupport B u (τ (f i)) (f i) \ T i) ∩ Ico t s).card) ≤
      s-t+g*L) :
    g*(epfSupport B t s (ejMask (σ j) f i)).card ≤
      s-t+g*(L+W) + g*(T i ∩ Ico t s).card := by
  let S := epfSupport B u (τ (f i)) (f i)
  have he : epfSupport B t s (ejMask (σ j) f i) ⊆
      ((S \ T i) ∩ Ico t s ∪ (T i ∩ Ico t s)) ∪ Ico (τ (f i)) (τ (f i)+W) := by
    intro w hw
    obtain ⟨hw,hf⟩ := mem_filter.mp hw
    obtain ⟨hn,hf⟩ := ejMask.fire hf
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hw
    rcases lt_or_ge w (τ (f i)) with hh|hh
    · have h₃ : w∈S := mem_filter.mpr
        ⟨mem_Ico.mpr ⟨((h.cuts _ hj).1.trans hat).trans h₁,hh⟩,hf⟩
      apply mem_union_left
      by_cases hz : w∈T i
      · exact mem_union_right _ (mem_inter.mpr ⟨hz,hw⟩)
      exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨h₃,hz⟩,hw⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨hh,h₂.trans_le (hsb.trans (h.active _ hj _ hn))⟩)
  have hc := ((card_le_card he).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) (show (Ico (τ (f i)) (τ (f i)+W)).card ≤ W by simp))
  apply (Nat.mul_le_mul_left g hc).trans
  rw [mul_add,mul_add,mul_add g L]
  unfold S
  omega

lemma esu_count (hs : ∀ i, |σ j i| ≤ 1) (hr : ∀ b∈B, 2≤b) (ht : t ≤ s) :
    (emSlots B t s (emAngle (σ j) f)).card ≤
      esuC B * (r+1 + ∑ i, (epfSupport B t s (ejMask (σ j) f i)).card) := by
  let c := emCoefficient B
  let m := ∑ i, (epfSupport B t s (ejMask (σ j) f i)).card
  apply (card_le_card (emBias_subset hr _ _ _)).trans
  apply (efBefore.card _ _).trans
  rw [esuC,mul_assoc]
  apply Nat.mul_le_mul_left
  apply (card_insert_le _ _).trans
  have hh : (epfSupport B t s (emAngle (σ j) f)).card ≤ c*(r+m) := by
    rw [←ejMask.angle (σ j) f]
    simpa only [Fintype.card_fin] using
      emRoots_interval (f:=ejMask (σ j) f) hs hr ht
  change _ ≤ (c+1)*(r+1+m)
  linarith only [hh,Nat.zero_le c,Nat.zero_le m,Nat.zero_le r]

end EPSTMass

section EPSTFail
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G : ℕ}
    {x y z ε : ℝ} {M : efsMeta} {τ : ℝ → ℕ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ} {T : Fin r → Finset ℕ}

def esuRate (B : Finset ℕ) (r G : ℕ) := 2*G*esuC B*r + 1
def esuBase (B : Finset ℕ) (r W G L : ℕ) := 2*G*esuC B*(r+1+r*(L+W))

lemma esu_fail (h₁ : n ≤ C*(r+1+k))
    (h₂ : g*k ≤ r*(h+g*(L+W)) + g*s)
    (hg : g=2*G*C*r+1) (hf : h+2*G*C*(r+1+r*(L+W)) < G*n) :
    n ≤ 2*C*s := by
  have hp : 0 < G := by
    by_contra! h
    rw [show G=0 by omega,zero_mul] at hf
    omega
  have hp' : 0 < g := hg ▸ Nat.succ_pos _
  have h₃ : g*n ≤ C*(g*(r+1)+r*(h+g*(L+W))+g*s) := by
    apply (Nat.mul_le_mul_left g h₁).trans
    rw [mul_left_comm g,mul_add g]
    apply Nat.mul_le_mul_left
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hp')
  have h₄ : 2*G*C*r*h ≤ g*h := Nat.mul_le_mul_right _ (by omega)
  linarith only [Nat.mul_le_mul_left (2*G) h₃,h₄,Nat.mul_le_mul_left g hf.le]

lemma esu_window (h : ejRun X τ u v W r J a' b' f σ)
    (hr : ∀ b∈B, 2≤b) (hj : j∈J)
    (hat : a' j ≤ t) (hts : t ≤ s) (hsb : s ≤ b' j)
    (ht : ∀ i, esuRate B r G * (((epfSupport B u (τ (f i)) (f i) \ T i) ∩ Ico t s).card)
      ≤ s-t+esuRate B r G*L)
    (hf : s-t+esuBase B r W G L < G*(emSlots B t s (emAngle (σ j) f)).card) :
    (emSlots B t s (emAngle (σ j) f)).card ≤ 2*esuC B*∑ i, (T i ∩ Ico t s).card := by
  have h₂ := sum_le_sum (s:=univ) (fun i _ => esu_mask h hj hat hsb i (ht i))
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,←mul_sum] at h₂
  exact esu_fail (esu_count (h.signs _ hj) hr hts) h₂ rfl hf

end EPSTFail

section EPSTGreedy
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G : ℕ}
    {x y z ε : ℝ} {M : efsMeta} {τ : ℝ → ℕ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ} {T : Fin r → Finset ℕ}

noncomputable def esuMass (T : Fin r → Finset ℕ) (C t : ℕ) :=
  C*∑ i, if t∈T i then 1 else 0

lemma esu_mass (T : Fin r → Finset ℕ) (C : ℕ) (S : Finset ℕ) :
    ∑ t∈S, esuMass T C t = C*∑ i, (T i ∩ S).card := by
  unfold esuMass
  rw [←mul_sum,sum_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  congr 1
  ext t
  simp only [mem_filter,mem_inter,and_comm]

lemma esu_greedy (hs : S ⊆ emSlots B a b x)
    (h : ∀ t∈S, ∃ s, t<s ∧ s≤b ∧
      (emSlots B t s x).card ≤ C*∑ i, (T i ∩ Ico t s).card) :
    S.card ≤ C*∑ i, (T i ∩ Ico a b).card := by
  rw [←esu_mass,←one_mul S.card]
  apply emMaximal
  intro t ht
  obtain ⟨s,h₁,h₂,h₃⟩ := h t ht
  refine ⟨s,h₁,?_⟩
  have ha := (mem_Ico.mp (mem_filter.mp (hs ht)).1).1
  rw [one_mul,inter_eq_right.mpr (Ico_subset_Ico ha h₂),esu_mass]
  apply le_trans _ h₃
  apply card_le_card
  intro i hi
  obtain ⟨hi,hj⟩ := mem_inter.mp hi
  exact mem_filter.mpr ⟨hj,(mem_filter.mp (hs hi)).2⟩

lemma esu_bad_anchors (hab : a ≤ b) (hbv : b ≤ v)
    (hk : k ≤ (emSlots B a b x).card)
    (h : ∀ t s, a ≤ t → t ≤ s → s ≤ b → s-t+K < G*(emSlots B t s x).card →
      (emSlots B t s x).card ≤ C*∑ i, (T i ∩ Ico t s).card)
    (H : ℕ) :
    ((range k).filter (fun i => ¬emReady B a v k G K H x i)).card ≤
      H + C*∑ i, (T i ∩ Ico a b).card := by
  let I := (range k).filter (fun i => i+H ≤ k ∧ ¬emReady B a v k G K H x i)
  let Y := I.image (emTick B a v x)
  have he : (range k).filter (fun i => ¬emReady B a v k G K H x i) ⊆ Ico (k-H) k ∪ I := by
    intro i hi
    obtain ⟨hi,h₁⟩ := mem_filter.mp hi
    by_cases h₂ : i+H ≤ k
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h₂,h₁⟩)
    exact mem_union_left _ (mem_Ico.mpr ⟨by omega,mem_range.mp hi⟩)
  have hd : (Ico (k-H) k).card ≤ H := by rw [Nat.card_Ico];omega
  apply ((card_le_card he).trans (card_union_le _ _)).trans
  apply Nat.add_le_add hd
  have hi (i) (hi : i∈I) : i<(emSlots B a v x).card :=
    (mem_range.mp (mem_filter.mp hi).1).trans_le
      (hk.trans (card_le_card (emSlots_mono le_rfl hbv _ _)))
  have hy : Y.card = I.card := by
    apply card_image_of_injOn
    intro i hi' j hj' he
    rw [←emTick_count (hi i hi'),←emTick_count (hi j hj'),he]
  have hw (i) (hi' : i∈I) : emTick B a v x i < b :=
    (emPad_lt _ (hi _ hi') _).mpr (by
      rw [emSlots_ord _ _ hab hbv]
      exact (mem_range.mp (mem_filter.mp hi').1).trans_le hk)
  rw [←hy]
  apply esu_greedy (B:=B) (x:=x)
  · intro t ht
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(emTick_range (hi i hi')).1,hw _ hi'⟩,
      (mem_filter.mp (emTick_mem (hi _ hi'))).2⟩
  intro t ht
  obtain ⟨i,hi',rfl⟩ := mem_image.mp ht
  let t := emTick B a v x i
  have h₀ : a ≤ t := (emTick_range (hi i hi')).1
  have hw' : t<b := hw i hi'
  have hb : (emSlots B a b x).card ≤ i+(b-t) := by
    rw [emSlots_split h₀ hw'.le,emTick_count (hi i hi')]
    exact Nat.add_le_add_left (emSlots_length _ _ _ _) _
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi').2
  unfold emReady at h₂
  have he := not_forall.mp (fun h => h₂ ⟨h₁,h⟩)
  obtain ⟨l,hl⟩ := he
  obtain ⟨hl,hh⟩ := not_imp.mp hl
  have hm : l+K < G*(emSlots B t (t+l) x).card := lt_of_not_ge hh
  have hm' := emSlots_length B x t (t+l)
  have hp : 0<l := by
    by_contra! h
    rw [show (emSlots B t (t+l) x).card=0 by omega,mul_zero] at hm
    omega
  have hz : t+l ≤ b := by omega
  exact ⟨t+l,by change t<t+l;omega,hz,
    h t (t+l) h₀ (Nat.le_add_right _ _) hz (by simpa using hm)⟩

end EPSTGreedy

section EPSTRun
open Finset Filter
open scoped Classical
variable {B J S U V X₀ Y Z : Finset ℕ} {X : Finset ℝ} {p : ℕ → ℕ → ℝ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G : ℕ}
    {x y z ε : ℝ} {M : efsMeta} {τ : ℝ → ℕ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ} {T : Fin r → Finset ℕ}

lemma esu_run (h : ejRun X τ u v W r J a' b' f σ)
    (he : efsStage B u v (esuRate B r G) d A L X τ M)
    (hr : ∀ b∈B, 2≤b) (H : ℕ) :
    ∑ j∈J, ejBad B (a' j) (b' j) v G (esuBase B r W G L) H (emAngle (σ j) f) ≤
      r*H+2*esuC B*(r*M.e) := by
  have hh (i : Fin r) := he.thin _ (h.rows i)
  unfold efsThin at hh
  choose T hT hcard hthin using hh
  have hc (j) (hj : j∈J) :
      ejBad B (a' j) (b' j) v G (esuBase B r W G L) H (emAngle (σ j) f) ≤
        H + 2*esuC B*∑ i, (T i ∩ Ico (a' j) (b' j)).card := by
    obtain ⟨_,hab,hbv⟩ := h.cuts _ hj
    apply esu_bad_anchors hab hbv
    · exact card_le_card (emSlots_mono le_rfl (max_le hab (Nat.sub_le _ _)) _ _)
    intro t s hat hts hsb hf
    exact esu_window h hr hj hat hts hsb (fun i => hthin i _ _) hf
  apply (sum_le_sum hc).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum,sum_comm]
  apply Nat.add_le_add (Nat.mul_le_mul_right _ h.steps)
  apply Nat.mul_le_mul_left
  have hs (i : Fin r) (_ : i∈univ) :
      ∑ j∈J, (T i ∩ Ico (a' j) (b' j)).card ≤ M.e :=
    (h.disjoint (fun j => T i ∩ Ico (a' j) (b' j)) (fun _ _ => inter_subset_right)
      (fun _ _ => inter_subset_left)).trans (hcard i)
  simpa using sum_le_sum hs

lemma esu_thin (hb : epfModel B p) : ejThin B := by
  refine ⟨2*esuC B+1,Nat.succ_pos _,?_⟩
  intro ε hε G r W _
  refine ⟨esuRate B r G,Nat.succ_pos _,?_⟩
  intro L
  refine ⟨esuBase B r W G L,?_⟩
  intro H
  refine ⟨r*H,?_⟩
  intro u v d A X τ M he J a b f σ h
  have hc := (Nat.cast_le (α:=ℝ)).mpr (esu_run h he hb.radix H)
  rw [Nat.cast_sum] at hc
  apply hc.trans
  push_cast
  linarith only [show 0 ≤ ε*(r:ℝ)*M.h by positivity,
    show 0 ≤ (r:ℝ)*M.e by positivity]

end EPSTRun
