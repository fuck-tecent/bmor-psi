import Conjectures.Erdos.P124.Part48
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoBernoulli (A i : ℕ) : (A+i)*A^i ≤ A*(A+1)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,pow_succ]
    linarith only [Nat.mul_le_mul_right (A+1) ih,Nat.zero_le (i*A^i)]

lemma eoDouble (ha : 1 ≤ A) : 2*A^A ≤ (A+1)^A := by
  apply Nat.le_of_mul_le_mul_left _ ha
  linarith only [eoBernoulli A A]

lemma eoGain (ha : 1 ≤ A) (hn : (A+1)^n ≤ A^n * 2^D) : n < A*(D+1) := by
  induction D generalizing n with
  | zero =>
    simp at hn
    by_cases h : n = 0
    · simpa [h] using (show 0 < A from ha)
    exact False.elim ((Nat.pow_lt_pow_left (Nat.lt_succ_self A) h).not_ge hn)
  | succ D ih =>
    by_cases h : n < A
    · exact h.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    let i := n-A
    have he : n = i + A := (Nat.sub_add_cancel (by omega : A ≤ n)).symm
    rw [he,pow_add,pow_add A,pow_succ] at hn
    have h₁ := (Nat.mul_le_mul_left ((A+1)^i) (eoDouble ha)).trans hn
    have h₂ : (A+1)^i ≤ A^i * 2^D := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (by decide : 0 < 2) (pow_pos ha A))
      linarith only [h₁]
    have h₃ := ih h₂
    rw [Nat.mul_succ]
    omega

noncomputable def eoSteps (A : ℕ) (g : ℕ → ℕ) (N : ℕ) :=
  ((range N).filter (fun i => eoGrows A (g i) (g (i+1)))).card

lemma eoSteps.gain (A : ℕ) (g : ℕ → ℕ) (hg : Monotone g) (N : ℕ) :
    (A+1)^(eoSteps A g N) * g 0 ≤ A^(eoSteps A g N) * g N := by
  induction N with
  | zero => simp [eoSteps]
  | succ N ih =>
    have hm : g N ≤ g (N+1) := hg (Nat.le_succ N)
    by_cases h : eoGrows A (g N) (g (N+1))
    · have he : eoSteps A g (N+1) = eoSteps A g N + 1 := by
        simp [eoSteps,range_add_one,filter_insert,h]
      have h₁ : (A+1)*g N ≤ A*g (N+1) := by
        unfold eoGrows at h
        rw [Nat.mul_sub] at h
        rw [add_mul,one_mul]
        have := Nat.mul_le_mul_left A hm
        omega
      rw [he,pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_right (A+1) ih,
        Nat.mul_le_mul_left (A^(eoSteps A g N)) h₁]
    have he : eoSteps A g (N+1) = eoSteps A g N := by simp [eoSteps,range_add_one,filter_insert,h]
    rw [he]
    exact ih.trans (Nat.mul_le_mul_left _ hm)

lemma eoSteps.limit (ha : 1 ≤ A) (g : ℕ → ℕ) (hg : Monotone g)
    (h₀ : 1 ≤ g 0) (hN : g N ≤ 2^D) : eoSteps A g N < A*(D+1) :=
  eoGain ha ((Nat.le_mul_of_pos_right _ h₀).trans
    ((eoSteps.gain A g hg N).trans (Nat.mul_le_mul_left _ hN)))

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoTally {α : Type} {X : Finset α} (hx : X.Nonempty) (hs : S ⊆ range N)
    (P : ℕ → α → Prop) (h : ∀ i ∈ S, X.card ≤ 2*(X.filter (P i)).card)
    (h' : ∀ x ∈ X, ((range N).filter (fun i => P i x)).card ≤ R) :
    S.card ≤ 2*R := by
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hx)
  rw [←smul_eq_mul,←sum_const]
  apply (sum_le_sum h).trans
  rw [←mul_sum,mul_comm (2*R),←mul_assoc]
  have hc : ∑ i ∈ S, (X.filter (P i)).card ≤ X.card * R := by
    calc
      _ = ∑ i ∈ S, ∑ x ∈ X, if P i x then 1 else 0 := by
        simp only [←sum_filter,sum_const,smul_eq_mul,mul_one]
      _ ≤ _ := by
        rw [sum_comm,←smul_eq_mul,←sum_const]
        apply sum_le_sum
        intro x hx'
        simp only [←sum_filter,sum_const,smul_eq_mul,mul_one]
        exact (card_le_card (filter_subset_filter _ hs)).trans (h' _ hx')
  linarith only [hc]

lemma eoPanel.limit (F : eoPanel B t H C L M m Q X) (hQ : 2 ≤ Q) (hm : 1 ≤ m)
    (s : ℕ) (hs : s ≤ H) (r : ℕ → ℕ) (hr : Monotone r)
    (h₀ : L ≤ r 0) (hN : r N ≤ s) (x) (hx : x ∈ X) :
    eoSteps (Q*(C+9)*emWeight s) (fun i => eoCount B t (r i) x) N ≤
      Q*(C+9)*(C+3)*emWeight s^2 := by
  have ha : 1 ≤ Q*(C+9)*emWeight s :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (emWeight_pos _)
  have he : eoCount B t (r N) x ≤ 2^((C+2)*emWeight s) :=
    (eoCount_mono _ _ _ hN).trans (F.count hQ hx hs)
  have h₁ := hm.trans ((F.seed _ hx).trans (eoCount_mono _ _ _ h₀))
  apply (eoSteps.limit ha (fun i => eoCount B t (r i) x)
    (fun _ _ hij => eoCount_mono B t x (hr hij)) h₁ he).le.trans
  rw [show Q*(C+9)*(C+3)*emWeight s^2 = Q*(C+9)*emWeight s*((C+3)*emWeight s) by ring]
  apply Nat.mul_le_mul_left
  linarith only [emWeight_pos s]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def eoOpen (B : Finset ℕ) (t N : ℕ) (r d : ℕ → ℕ) :=
  (range N).filter (fun i => ¬emTrial B t (r i) (d i) 0)

def eoSeed (B : Finset ℕ) (D M m : ℕ) : Prop :=
  1 ≤ m ∧ 4*(2*M)*(emGridSize B 1 * 2^(D+1)) ≤ 2^(m/(2*M))

lemma eoSeed.exists (B : Finset ℕ) (D : ℕ) (hm : 1 ≤ M) :
    ∃ m : ℕ, eoSeed B D M m := by
  let d := 4*(2*M)*(emGridSize B 1 * 2^(D+1))+1
  have hh : 1 ≤ 2*M := by omega
  refine ⟨d*(2*M),Nat.mul_pos (Nat.succ_pos _) hh,?_⟩
  rw [Nat.mul_div_cancel _ hh]
  exact (Nat.le_succ _).trans Nat.lt_two_pow_self.le

lemma eoPanel.quota (F : eoPanel B t H C L M m Q X) (hr : ∀ b ∈ B, 2 ≤ b)
    (hm : 1 ≤ M) (hq : 8*D*M ≤ Q) (hQ : 2 ≤ Q) (hg : eoGuard B D)
    (hd : eoSeed B D M m) (s : ℕ) (hs : s ≤ H) (r d : ℕ → ℕ) (hr' : Monotone r)
    (h₀ : L ≤ r 0) (hN : r N ≤ s)
    (h₁ : ∀ i < N, r i ≤ d i ∧ d i + emLag B ≤ r (i+1)) :
    (eoOpen B t N r d).card ≤ 2*(Q*(C+9)*(C+3)*emWeight s^2) := by
  apply eoTally F.live (filter_subset _ _) (fun i x =>
    eoGrows (Q*(C+9)*emWeight s) (eoCount B t (r i) x) (eoCount B t (r (i+1)) x))
  · intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    have hh := mem_range.mp hi
    obtain ⟨h₂,h₃⟩ := h₁ i hh
    exact F.active hr hm hq hQ hg hd.2 (h₀.trans (hr' (Nat.zero_le i))) h₂ h₃
      ((hr' (Nat.succ_le_of_lt hh)).trans hN) hs ht
  exact F.limit hQ hd.1 s hs r hr' h₀ hN

lemma eoPanel.compare (F : eoPanel B t H C L M m Q X) (F' : eoPanel B u H C L M m Q Y)
    (hr : ∀ b ∈ B, 2 ≤ b)
    (hm : 1 ≤ M) (hq : 8*D*M ≤ Q) (hQ : 2 ≤ Q) (hg : eoGuard B D)
    (hd : eoSeed B D M m) (s : ℕ) (hs : s ≤ H) (r d : ℕ → ℕ) (hr' : Monotone r)
    (h₀ : L ≤ r 0) (hN : r N ≤ s)
    (h₁ : ∀ i < N, r i ≤ d i ∧ d i + emLag B ≤ r (i+1))
    (h₂ : ∀ i < N, ¬emTrial B t (r i) (d i) 0 ∨ ¬emTrial B u (r i) (d i) 0) :
    N ≤ 4*(Q*(C+9)*(C+3)*emWeight s^2) := by
  have hc : range N ⊆ eoOpen B t N r d ∪ eoOpen B u N r d := by
    intro i hi
    rcases h₂ _ (mem_range.mp hi) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have he := (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add (F.quota hr hm hq hQ hg hd s hs r d hr' h₀ hN h₁)
      (F'.quota hr hm hq hQ hg hd s hs r d hr' h₀ hN h₁)))
  rw [card_range] at he
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoAnnuli_aux (h : 4*(A+N*C)+1 ≤ Nat.log 2 s) (hc : 1 ≤ C) :
    2^(A+N*(C+1)) ≤ s := by
  have hs : s ≠ 0 := by
    intro he
    rw [he,Nat.log_zero_right] at h
    omega
  apply le_trans _ (Nat.pow_log_le_self 2 hs)
  apply Nat.pow_le_pow_right (by decide)
  linarith only [h,Nat.le_mul_of_pos_right N hc,Nat.zero_le A]

lemma eoAnnuli (ht : emTests B 0 K) (hr : 4*(L+emLag B+N*evCost K (Nat.log 2 (u-t)+1))+1
    ≤ Nat.log 2 (u-t)) :
    ∃ r d : ℕ → ℕ, Monotone r ∧ L ≤ r 0 ∧ r N ≤ u-t ∧
      (∀ i < N, r i ≤ d i ∧ d i + emLag B ≤ r (i+1)) ∧
      (∀ i < N, ¬emTrial B t (r i) (d i) 0 ∨ ¬emTrial B u (r i) (d i) 0) := by
  let n := Nat.log 2 (u-t)+1
  let c := evCost K n
  let e (i : ℕ) := L+emLag B+i*(c+1)
  let r (i : ℕ) := 2^(e i)
  let d (i : ℕ) := 2^(e i+c)
  have he : Monotone e := fun _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
  have hm : Monotone r := fun _ _ h => Nat.pow_le_pow_right (by decide) (he h)
  have hn : r N ≤ u-t := eoAnnuli_aux hr (evCost_pos _ _)
  have hi (i : ℕ) : r i ≤ d i ∧ d i + emLag B ≤ r (i+1) := by
    refine ⟨Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _),?_⟩
    have hh : emLag B ≤ d i := (show emLag B ≤ e i+c by unfold e;omega).trans
      Nat.lt_two_pow_self.le
    have hh' : r (i+1) = d i*2 := by
      unfold r d
      rw [show e (i+1) = e i+c+1 by unfold e;ring,pow_succ]
    omega
  refine ⟨r,d,hm,?_,hn,fun i _ => hi i,?_⟩
  · exact (show L ≤ e 0 by unfold e;omega).trans Nat.lt_two_pow_self.le
  intro i hi'
  have hu : d i ≤ u-t := (Nat.le_add_right _ _).trans ((hi i).2.trans
    ((hm (Nat.succ_le_of_lt hi')).trans hn))
  apply ht t u (e i) n hu
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u-t)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def eoInterval (B : Finset ℕ) (C L M m Q w : ℕ) :=
  ∀ t u H : ℕ, ∀ X Y : Finset ℝ, t+w ≤ u → u ≤ t+H →
    eoPanel B t H C L M m Q X → eoPanel B u H C L M m Q Y → False

def eoSieve (B : Finset ℕ) :=
  ∀ M : ℕ, 1 ≤ M → ∃ Q m : ℕ, 2 ≤ Q ∧ 1 ≤ m ∧
    ∀ C L : ℕ, ∃ w : ℕ, 1 ≤ w ∧ eoInterval B C L M m Q w

lemma eoSieve.exists (hl : ecLaw B a b d) : eoSieve B := by
  obtain ⟨D,hD,hg⟩ := eoGuard_exists hl
  obtain ⟨K,_,hk⟩ := emTests_law hl 0
  intro M hm
  obtain ⟨m,hd⟩ := eoSeed.exists B D hm
  let Q := 8*D*M
  have hQ : 2 ≤ Q := by
    exact (show 2 ≤ 8*1*1 by decide).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hD) hm)
  refine ⟨Q,m,hQ,hd.1,?_⟩
  intro C L
  let T := 4*(Q*(C+9)*(C+3))+1
  obtain ⟨w,hw,h⟩ := emRadii K (L+emLag B) T
  refine ⟨w,hw,?_⟩
  intro t u H X Y ht hu F F'
  obtain ⟨r,d,hr,h₀,hN,h₁,h₂⟩ := eoAnnuli hk (h (u-t) (by omega))
  have he := F.compare F' hl.radix hm (le_refl Q) hQ hg hd (u-t) (by omega) r d hr h₀ hN h₁ h₂
  unfold T at he
  have hp := pow_pos (show 0 < emWeight (u-t) from emWeight_pos _) 2
  linarith only [he,hp]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

structure eoCrown (B : Finset ℕ) (u v t H M k i : ℕ) (I : Finset ℕ)
    (f : Finset ℕ → ℝ) (X : Finset ℝ) : Prop where
  live : X.Nonempty
  diameter : ∀ x ∈ X, ∀ y ∈ X, |x-y| * 2^t ≤ 1
  desc : ∀ x ∈ X, ∃ T ⊆ I, f T = x ∧ emMark B u v f T i = t
  mass : ∀ h ≤ H, ∀ n : ℕ, ∀ Y ⊆ X,
    (∀ x ∈ Y, n ≤ eoCount B t h x) →
    (∀ x ∈ Y, ∀ y ∈ Y, emLink B t (t+h) x y) →
    Y.card * 2^(n/M) ≤ X.card

def eoCrowns (B : Finset ℕ) :=
  ∀ {u v k G K H M i : ℕ} {I S : Finset ℕ} {f : Finset ℕ → ℝ},
    emForest B u v k G K H I f → S ⊆ I → i ∈ I → 1 ≤ M → emMean I k M i →
    ∃ X : Finset ℝ, eoCrown B u v (emMark B u v f S i) H M k i I f X

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def eoRare (B : Finset ℕ) :=
  ∃ G : ℕ, 1 ≤ G ∧ ∀ K N : ℕ, 1 ≤ N → ∃ H E : ℕ,
    ∀ {u v k P D : ℕ} {I : Finset ℕ} {f : Finset ℕ → ℝ},
      emForest B u v k G K H I f → ezAdmits B u v k P D I f →
        N * I.card ≤ k + P + E*(D+1)

end
end

section EPFCrownWord
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j M L N H r q h G K : ℕ}
    {B S T U I J : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {f : Finset ℕ → ℝ}

lemma efc_read (F : emForest B u v k G K H I f) (hs : S ⊆ I) (ht : T ⊆ I)
    (hh : ∀ l < j, emGlyph B u v (f S) l = emGlyph B u v (f T) l) : eySame S T j := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    by_cases h : l ∈ I
    · exact (F.tree.split _ hs _ ht _ h (fun i hi => ih i hi (hi.trans hl))).mp (hh _ hl)
    exact ⟨fun h₁ => False.elim (h (hs h₁)),fun h₁ => False.elim (h (ht h₁))⟩

lemma efc_unique (F : emForest B u v k G K H I f) (hs : S ⊆ I) (ht : T ⊆ I)
    (hh : f S = f T) : S = T := by
  have he := efc_read (j:=k) F hs ht (fun _ _ => by rw [hh])
  ext l
  by_cases hl : l ∈ I
  · exact he _ (mem_range.mp (F.range hl))
  exact ⟨fun h => False.elim (hl (hs h)),fun h => False.elim (hl (ht h))⟩

lemma efc_continue (F : emForest B u v k G K H I f) (hs : S ⊆ I) (ht : T ⊆ I)
    (hi : i ∈ I) (he : eySame S T i) (hh : h ≤ H)
    (hv : t = emMark B u v f S i)
    (hn : n ≤ eoCount B t h (f S)) (hx : emLink B t (t+h) (f S) (f T)) :
    i+n ≤ k ∧ eySame S T (i+n) := by
  have ha : emLink B u t (f S) (f T) := hv.symm ▸ F.history hs ht hi he
  have hc : emLink B u (t+h) (f S) (f T) := by
    refine ⟨ha.1,?_⟩
    intro l hl
    by_cases ht : l < t
    · exact ha.2 _ (mem_Ico.mpr ⟨(mem_Ico.mp hl).1,ht⟩)
    exact hx.2 _ (mem_Ico.mpr ⟨le_of_not_gt ht,(mem_Ico.mp hl).2⟩)
  have he' : i+n ≤ k := by
    rw [hv] at hn
    exact (Nat.add_le_add_left hn _).trans (F.limit hs hi hh)
  have hc' : i+n ≤ ecOrd (emSlots B u v (f S)) (t+h) := by
    rw [hv,F.finish hs hi hh]
    rw [hv] at hn
    exact Nat.add_le_add_left hn _
  refine ⟨he',efc_read F hs ht ?_⟩
  intro l hl
  have hm := hl.trans_le he'
  exact emGlyph_before (F.length _ hs) (F.length _ ht) hc hm
    ((emPad_lt _ (hm.trans_le (F.length _ hs)) _).mpr (hl.trans_le hc'))

end EPFCrownWord

section EPFCrownCount
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j M L N H r q h G K : ℕ}
    {B S T U I J : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {f : Finset ℕ → ℝ}

def efcTail (I : Finset ℕ) (i : ℕ) := I.filter (fun j => i ≤ j)

noncomputable def efcCone (I S : Finset ℕ) (i : ℕ) :=
  I.powerset.filter (fun T => eySame S T i)

lemma efc_member : T ∈ efcCone I S i ↔ T ⊆ I ∧ eySame S T i := by
  rw [efcCone,mem_filter,mem_powerset]

lemma efc_count (hs : S ⊆ I) (i : ℕ) : (efcCone I S i).card = 2^(efcTail I i).card := by
  let f (U : Finset ℕ) := (S.filter (· < i)) ∪ U
  have he : efcCone I S i = (efcTail I i).powerset.image f := by
    ext T
    rw [efc_member,mem_image]
    constructor
    · rintro ⟨ht,hh⟩
      refine ⟨efcTail T i,mem_powerset.mpr (filter_subset_filter _ ht),?_⟩
      ext j
      simp only [f,efcTail,mem_union,mem_filter]
      by_cases hj : j < i
      · simp [hj,hh j hj]
      simp [hj,le_of_not_gt hj]
    rintro ⟨U,hu,rfl⟩
    have hu' := mem_powerset.mp hu
    refine ⟨union_subset ((filter_subset _ _).trans hs)
      (hu'.trans (filter_subset _ _)),?_⟩
    intro j hj
    have hx : j ∉ U := fun h => hj.not_ge (mem_filter.mp (hu' h)).2
    simp [f,hj,hx]
  have hi : Set.InjOn f ((efcTail I i).powerset : Set (Finset ℕ)) := by
    intro V hV W hW h
    ext j
    by_cases hj : j < i
    · have h₁ : j ∉ V := fun hv => hj.not_ge (mem_filter.mp (mem_powerset.mp hV hv)).2
      have h₂ : j ∉ W := fun hw => hj.not_ge (mem_filter.mp (mem_powerset.mp hW hw)).2
      simp [h₁,h₂]
    simpa [f,hj] using (show j ∈ f V ↔ j ∈ f W by rw [h])
  rw [he,card_image_of_injOn hi,card_powerset]

lemma efc_drop (hm : 1 ≤ M) (he : emMean I k M i) (hn : i+n ≤ k) :
    (efcTail I (i+n)).card+n/M ≤ (efcTail I i).card := by
  have h₁ : n ≤ M*(I ∩ Ico i (i+n)).card := by simpa using he (i+n) hn
  have h₂ : n/M ≤ (I ∩ Ico i (i+n)).card := by
    exact (Nat.div_le_div_right h₁).trans_eq (Nat.mul_div_cancel_left _ hm)
  have heq : efcTail I i = efcTail I (i+n) ∪ (I ∩ Ico i (i+n)) := by
    ext j
    simp only [efcTail,mem_union,mem_filter,mem_inter,mem_Ico]
    by_cases hj : j ∈ I <;> simp [hj] <;> omega
  have hd : Disjoint (efcTail I (i+n)) (I ∩ Ico i (i+n)) := by
    exact disjoint_left.mpr fun _ h h' =>
      (mem_Ico.mp (mem_inter.mp h').2).2.not_ge (mem_filter.mp h).2
  rw [heq,card_union_of_disjoint hd]
  exact Nat.add_le_add_left h₂ _

end EPFCrownCount

section EPFCrownFinish
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j M L N H r q h G K : ℕ}
    {B S T U I J : Finset ℕ} {X Y : Finset ℝ} {x y : ℝ} {f : Finset ℕ → ℝ}

lemma efc_card (F : emForest B u v k G K H I f) (hs : S ⊆ I) (i : ℕ) :
    ((efcCone I S i).image f).card = 2^(efcTail I i).card := by
  refine (card_image_of_injOn ?_).trans (efc_count hs i)
  exact fun _ hx _ hy => efc_unique F (efc_member.mp hx).1 (efc_member.mp hy).1

lemma efc_mass (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hm : 1 ≤ M) (he : emMean I k M i) (hh : h ≤ H)
    (ht : t = emMark B u v f S i)
    (hY : Y ⊆ (efcCone I S i).image f)
    (hn : ∀ x ∈ Y, n ≤ eoCount B t h x) (hx : ∀ x ∈ Y, ∀ y ∈ Y, emLink B t (t+h) x y) :
    Y.card * 2^(n/M) ≤ ((efcCone I S i).image f).card := by
  rcases Y.eq_empty_or_nonempty with hy|⟨x,hy⟩
  · simp [hy]
  obtain ⟨T,hT,rfl⟩ := mem_image.mp (hY hy)
  obtain ⟨hs',hh'⟩ := efc_member.mp hT
  have ha := ht.trans (F.fixed hs hs' hi hh')
  have hf (U : Finset ℕ) (hU : U ∈ efcCone I S i) (hu : f U ∈ Y) :
      i+n ≤ k ∧ eySame T U (i+n) :=
    efc_continue F hs' (efc_member.mp hU).1 hi
      (hh'.symm.trans (efc_member.mp hU).2) hh ha (hn _ hy) (hx _ hy _ hu)
  have he' : Y ⊆ (efcCone I T (i+n)).image f := by
    intro y hy'
    obtain ⟨U,hU,rfl⟩ := mem_image.mp (hY hy')
    exact mem_image.mpr ⟨U,efc_member.mpr ⟨(efc_member.mp hU).1,(hf U hU hy').2⟩,rfl⟩
  apply (Nat.mul_le_mul_right _ (card_le_card he')).trans
  rw [efc_card F hs',efc_card F hs,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (efc_drop hm he (hf _ hT hy).1)

lemma efc_crowns {p : ℕ → ℕ → ℝ} (hb : epfModel B p) : eoCrowns B := by
  obtain ⟨b,_,_,hl⟩ := ecLaw.of_model hb
  intro u v k G K H M i I S f F hs hi hm he
  let t := emMark B u v f S i
  refine ⟨(efcCone I S i).image f,⟨_,mem_image.mpr ⟨S,
    efc_member.mpr ⟨hs,eySame.refl _ _⟩,rfl⟩⟩,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hy
    obtain ⟨ht,hh⟩ := efc_member.mp hT
    obtain ⟨hu,hh'⟩ := efc_member.mp hU
    rw [F.fixed hs ht hi hh]
    exact emLink_size ⟨b,hl.left⟩ hb.radix (F.start ht hi)
      (F.history ht hu hi (hh.symm.trans hh'))
  · intro x hx
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    obtain ⟨ht,hh⟩ := efc_member.mp hT
    exact ⟨T,ht,rfl,(F.fixed hs ht hi hh).symm⟩
  exact fun _ hh _ _ hY => efc_mass F hs hi hm he hh rfl hY

end EPFCrownFinish
section EPFRareCount
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j M L N H r q h G K E e P Δ : ℕ}
    {B S T U I J : Finset ℕ} {X Y : Finset ℝ} {x y ε η δ p : ℝ} {f : Finset ℕ → ℝ}

lemma efy_rare_bound
    (hr : ∀ {u v k P D : ℕ} {I : Finset ℕ} {f : Finset ℕ → ℝ},
      emForest B u v k G K H I f → ezAdmits B u v k P D I f →
        N * I.card ≤ k + P + E*(D+1))
    (hs : ∀ x ∈ Y, ∀ y ∈ Y, emState B a x = emState B a y)
    (hy : ∀ x ∈ Y, ∃ b : ℕ, ejSize B a b x = k ∧ ejBad B a b v G K H x ≤ e ∧
      ejBill B a v b k P Δ x)
    (hi : I ⊆ range k) (hh : eyFork Y (emGlyph B a v) (emReady B a v k G K H) I) :
    N * I.card ≤ k + P + E*(Δ+1) := by
  obtain ⟨f,hf,ht⟩ := hh
  have hb : ezAdmits B a v k P Δ I f := by
    intro S hS
    obtain ⟨b,_,_,he⟩ := hy _ (hf _ hS)
    exact ⟨b,he⟩
  refine hr ⟨hi,?_,fun _ h _ h' => hs _ (hf _ h) _ (hf _ h'),ht⟩ hb
  intro S hS
  obtain ⟨w,hw⟩ := hb S hS
  exact hw.slots.trans (card_le_card (emSlots_mono le_rfl hw.stop _ _))

lemma efy_upper (hp : eyCost M (ε/2) p) (hd : 0 < δ)
    (hN : p ≤ δ*N)
    (hr : ∀ {u v k P D : ℕ} {I : Finset ℕ} {f : Finset ℕ → ℝ},
      emForest B u v k G K H I f → ezAdmits B u v k P D I f →
        N * I.card ≤ k + P + E*(D+1))
    (hs : ∀ x ∈ Y, ∀ y ∈ Y, emState B a x = emState B a y)
    (hf : eyFrame Y (emGlyph B a v) (range k) M)
    (hy : ∀ x ∈ Y, ∃ b : ℕ, ejSize B a b x = k ∧ ejBad B a b v G K H x ≤ e ∧
      ejBill B a v b k P Δ x) :
    (Y.card:ℝ) ≤ Real.exp (ε/2*k + p*e + δ*(k+P+E*(Δ+1:ℝ))) := by
  have hp' := zero_lt_one.trans_le hp.large
  have he (x) (hx : x ∈ Y) :
      (((range k).filter (fun i => ¬emReady B a v k G K H x i)).card:ℝ) ≤ e := by
    obtain ⟨b,hb,hb',_⟩ := hy _ hx
    unfold ejBad at hb'
    rw [hb] at hb'
    exact Nat.cast_le.mpr hb'
  have hu (I) (hi : I ⊆ range k)
      (hh : eyFork Y (emGlyph B a v) (emReady B a v k G K H) I) :
      (I.card:ℝ) ≤ δ*(k+P+E*(Δ+1:ℝ))/p := by
    have hc : (N:ℝ)*I.card ≤ k+P+E*(Δ+1:ℝ) := by
      exact_mod_cast efy_rare_bound hr hs hy hi hh
    rw [le_div_iff₀ hp']
    linarith only [mul_le_mul_of_nonneg_left hc hd.le,
      mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α:=ℝ) I.card)]
  apply (hp.upper hf he hu).trans
  rw [card_range]
  apply le_of_eq
  congr 1
  field_simp
  ring

end EPFRareCount

section EPFRareFinish
open Finset Filter
open scoped Classical

variable {a b C D n m k u v t s i j M L N H r q h G K E e P Δ : ℕ}
    {B S T U I J : Finset ℕ} {X Y : Finset ℝ} {x y ε η δ p : ℝ} {f : Finset ℕ → ℝ}

lemma efy_sparse (hr : eoRare B) : ejSparse B := by
  obtain ⟨G,hG,hg⟩ := hr
  refine ⟨G,hG,?_⟩
  intro M _ ε hε
  obtain ⟨p,hp⟩ := eyCost.exists M (show 0 < ε/2 by positivity)
  refine ⟨p,hp.large,?_⟩
  intro K η hη
  let δ := min (ε/2) η
  have hd : 0 < δ := lt_min (by positivity) hη
  obtain ⟨N,hN⟩ := exists_nat_gt (p/δ)
  obtain ⟨H,E,he⟩ := hg K (N+1) (Nat.succ_pos _)
  have hn : p ≤ δ*((N+1:ℕ):ℝ) := by
    have hh := (div_lt_iff₀ hd).mp hN
    push_cast
    linarith
  refine ⟨H,1+δ*E,le_add_of_nonneg_right (by positivity),?_⟩
  intro a v k e P Δ Y hs hf hy
  apply (efy_upper hp hd hn he hs hf hy).trans
  apply Real.exp_le_exp.mpr
  have h₁ : δ ≤ ε/2 := min_le_left _ _
  have h₂ : δ ≤ η := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) P),Nat.cast_nonneg (α:=ℝ) Δ]

end EPFRareFinish

section EPSRTerm
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

lemma eup_log_step (n : ℕ) : Nat.log 2 (n+1) ≤ Nat.log 2 n + 1 := by
  apply Nat.le_of_lt_succ
  apply Nat.log_lt_of_lt_pow (by omega)
  rw [Nat.succ_eq_add_one,pow_succ']
  have := Nat.lt_pow_succ_log_self (by decide : 1<2) n
  omega

lemma eup_log_bound (n W : ℕ) : Nat.log 2 (n+W) ≤ Nat.log 2 n + W := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [←Nat.add_assoc]
    exact (eup_log_step _).trans (Nat.add_le_add_right ih _)

lemma eup_depth_step (h : b ≤ a+W) (v : ℕ) :
    ecDepth v a ≤ ecDepth v b+W := by
  have hh : Nat.log 2 (v-a) ≤ Nat.log 2 (v-b)+W :=
    (Nat.log_mono_right (show v-a ≤ v-b+W by omega)).trans (eup_log_bound _ _)
  apply le_trans _ (eup_log_bound (Nat.log 2 (v-b)+1) W)
  exact Nat.log_mono_right (by omega)

lemma eup_depth (h : efsStage B u v g d K L X τ M)
    (hu : u ≤ a) (hx : x∈X) (hb : b ≤ τ x+W) :
    ecDepth v a - ecDepth v b ≤ M.z+W := by
  have := h.depth _ hx
  have := ecDepth_anti v hu
  have := eup_depth_step hb v
  omega

def eupLegit (X : Finset ℝ) (τ : ℝ → ℕ) (u v W r a b : ℕ) (x : ℝ) :=
  a ≤ b ∧ ∃ f σ, ejOffer X τ u v W r b f σ ∧ x = emAngle σ f

lemma eup_legit_run (h : eupLegit X τ u v W r a b x) (hu : u ≤ a) :
    ∃ f σ, ejRun X τ u v W r {0} (fun _ => a) (fun _ => b) f σ ∧
      x = emAngle (σ 0) f := by
  obtain ⟨hab,f,ρ,he,rfl⟩ := h
  obtain ⟨i,hi,_⟩ := he.least
  refine ⟨f,fun _ => ρ,
    ⟨he.rows,?_,fun _ _ => ⟨hu,hab,he.end_cut.2⟩,?_,fun _ _ => he.signs,
      fun _ _ => he.active,fun _ _ => ⟨i,hi⟩⟩,rfl⟩
  · rw [card_singleton];exact (Nat.zero_le _).trans_lt i.isLt
  intro i hi j hj hij
  rw [mem_singleton] at hi hj
  omega

lemma eup_bound_legit (h : eupLegit X τ u v W r a b x) : b ≤ v := by
  obtain ⟨_,_,_,he,_⟩ := h
  exact he.end_cut.2

lemma eup_depth_legit (h : efsStage B u v g d K L X τ M)
    (hu : u ≤ a) (hx : eupLegit X τ u v W r a b x) :
    ecDepth v a - ecDepth v b ≤ M.z+W := by
  obtain ⟨_,f,σ,he,_⟩ := hx
  obtain ⟨i,hi,_⟩ := he.least
  exact eup_depth h hu (he.rows i) (he.active i hi)

lemma eup_run_widen (h : ejRun X τ u v W r J a' b' f σ) (R : ℕ) :
    ejRun X τ u v (W+R) r J a' b' f σ :=
  ⟨h.rows,h.steps,h.cuts,h.order,h.signs,fun _ hj _ hi =>
    (h.active _ hj _ hi).trans (Nat.add_le_add_left (Nat.le_add_right W R) _),h.live⟩

end EPSRTerm

section EPSRMenu
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

def eupMenu (B : Finset ℕ) (X : Finset ℝ) (τ : ℝ → ℕ) (u v W r m : ℕ)
    (score : ℕ → ℕ → ℝ → ℕ) (δ : ℝ) :=
  ∀ a n : ℕ, u ≤ a → ∀ T : Finset (ℕ × ℝ),
    (∀ y ∈ T, eupLegit X τ u v W r a y.1 y.2 ∧
      (epfSupport B a y.1 y.2).card ≤ n ∧ score a y.1 y.2 ≤ n) →
    ∃ tag : ℕ × ℝ → ℕ, ((T.image tag).card:ℝ) ≤ Real.exp (δ*(n+n:ℝ)) ∧
      ∀ j : ℕ, ejBranch B a v m (T.filter fun x => tag x = j)

def eupTransfer (B : Finset ℕ) (m E : ℕ) :=
  ∀ a v k : ℕ, ∀ T : Finset (ℕ × ℝ),
    (∀ p ∈ T, a ≤ p.1 ∧ p.1 ≤ v ∧ ejSize B a p.1 p.2 = k) →
    (∀ p ∈ T, ∀ q ∈ T, ecRoot B a p.2 = ecRoot B a q.2) →
    ejBranch B a v m T →
    ∃ Y : Finset ℝ, Y ⊆ T.image Prod.snd ∧
      (∀ x ∈ Y, ∀ y ∈ Y, emState B a x = emState B a y) ∧
      eyFrame Y (emGlyph B a v) (range k) E ∧
      (T.image (fun p => epfTrace B a p.1 p.2)).card ≤ E * Y.card

def eupSparse (B : Finset ℕ) (G₀ K₀ H₀ E : ℕ) (δ β η γ : ℝ) :=
  ∀ a v k e P Δ : ℕ, ∀ Y : Finset ℝ,
    (∀ x ∈ Y, ∀ y ∈ Y, emState B a x = emState B a y) →
    eyFrame Y (emGlyph B a v) (range k) E →
    (∀ x ∈ Y, ∃ b : ℕ, ejSize B a b x = k ∧ ejBad B a b v G₀ K₀ H₀ x ≤ e ∧
      ejBill B a v b k P Δ x) →
    (Y.card:ℝ) ≤ Real.exp (δ*k + β*e + η*P + γ*(Δ+1:ℝ))

def eupCross (B : Finset ℕ) (X : Finset ℝ) (τ : ℝ → ℕ)
    (u v W r A : ℕ) (M : efsMeta) :=
  ∀ a b x, u ≤ a → eupLegit X τ u v W r a b x →
    ejCross B a b v A (M.h+M.p+1) x

lemma eup_size_slots (hab : a ≤ b) (B : Finset ℕ) (x : ℝ) :
    ejSize B a b x ≤ (emSlots B a b x).card :=
  card_le_card (emSlots_mono le_rfl (max_le hab (Nat.sub_le _ _)) _ _)

lemma eup_size (hr : ∀ b∈B, 2≤b) (hab : a ≤ b)
    (hn : (epfSupport B a b x).card ≤ n) : ejSize B a b x ≤ emLag B*(n+1) := by
  apply (eup_size_slots hab B x).trans
  apply (card_le_card (emBias_subset hr _ _ _)).trans
  apply (efBefore.card _ _).trans
  exact Nat.mul_le_mul_left _ ((card_insert_le _ _).trans (Nat.add_le_add_right hn _))

lemma eup_bill (h : efsStage B u v g d K L X τ M)
    (hu : u ≤ a) (hc : eupCross B X τ u v W r A M)
    (hx : eupLegit X τ u v W r a b x)
    (hn : (epfSupport B a b x).card ≤ n) (hk : ejSize B a b x = k) :
    ejBill B a v b k (A*(M.h+M.p+1+k)+n) (M.z+W) x := by
  refine ⟨hx.1,eup_bound_legit hx,hk.ge.trans (eup_size_slots hx.1 _ _),
    hn.trans (Nat.le_add_left _ _),eup_depth_legit h hu hx,?_⟩
  intro S hs hk'
  exact (hc a b x hu hx S hs).trans
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_left hk' _)).trans (Nat.le_add_right _ _))

end EPSRMenu

section EPSRGroup
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

lemma eup_group {ι κ θ : Type} [DecidableEq κ] [DecidableEq θ] (T : Finset ι) (f : ι → κ) (g : ι → θ)
    (h : ∀ i∈T.image g, (((T.filter (fun t => g t=i)).image f).card:ℝ) ≤ x) :
    ((T.image f).card:ℝ) ≤ (T.image g).card*x := by
  let V (i : θ) := (T.filter (fun t => g t=i)).image f
  have he : T.image f ⊆ (T.image g).biUnion V := by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hw
    exact mem_biUnion.mpr ⟨g t,mem_image_of_mem _ ht,mem_image_of_mem _
      (mem_filter.mpr ⟨ht,rfl⟩)⟩
  apply (Nat.cast_le.mpr ((card_le_card he).trans card_biUnion_le)).trans
  rw [Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

def eupTest (B : Finset ℕ) (X : Finset ℝ) (τ : ℝ → ℕ)
    (u v W r a n l G₀ K₀ H₀ : ℕ) (y : ℕ × ℝ) :=
  eupLegit X τ u v W r a y.1 y.2 ∧ (epfSupport B a y.1 y.2).card ≤ n ∧
  ejBad B a y.1 v G₀ K₀ H₀ y.2 ≤ l

lemma eup_fixed (h : efsStage B u v g d K L X τ M)
    (hu : u ≤ a) (hc : eupCross B X τ u v W r A M)
    (ht : eupTransfer B m E) (hs : eupSparse B G₀ K₀ H₀ E δ β η γ)
    (hq : ∀ p∈T, eupTest B X τ u v W r a n l G₀ K₀ H₀ p)
    (hk : ∀ p∈T, ejSize B a p.1 p.2 = k)
    (hr : ∀ p∈T,∀ q∈T, ecRoot B a p.2 = ecRoot B a q.2)
    (hb : ejBranch B a v m T) :
    ((T.image (fun p => epfTrace B a p.1 p.2)).card:ℝ) ≤
      Real.exp (E+ (δ*k+β*l+η*(A*(M.h+M.p+1+k:ℝ)+n)+γ*(M.z+W+1:ℝ))) := by
  have he (p) (hp : p∈T) := (hq _ hp).1
  obtain ⟨Y,hY,h₁,h₂,h₃⟩ := ht a v k T
    (fun p hp => ⟨(he _ hp).1,eup_bound_legit (he _ hp),hk _ hp⟩) hr hb
  have hh : (Y.card:ℝ) ≤ Real.exp
      (δ*k+β*l+η*(A*(M.h+M.p+1+k:ℝ)+n)+γ*(M.z+W+1:ℝ)) := by
    have hh := hs a v k l (A*(M.h+M.p+1+k)+n) (M.z+W) Y h₁ h₂
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] at hh
    apply hh
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (hY hy)
    exact ⟨p.1,hk _ hp,(hq _ hp).2.2,eup_bill h hu hc (he _ hp) (hq _ hp).2.1 (hk _ hp)⟩
  apply (Nat.cast_le.mpr h₃).trans
  rw [Nat.cast_mul,Real.exp_add]
  exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    hh (Nat.cast_nonneg _) (Real.exp_pos _).le

end EPSRGroup

section EPSRLength
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

lemma eup_min_exp {x : ℝ} (hδ : 0<δ) (_hx : 0 ≤ x) :
    x ≤ Real.exp (δ*x + 1/δ) := by
  rw [Real.exp_add]
  have h (z : ℝ) : z ≤ Real.exp z :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  apply le_trans _ (mul_le_mul (h (δ*x)) (h (1/δ)) (by positivity) (Real.exp_pos _).le)
  exact le_of_eq (by field_simp)

lemma eup_branch_size (h : efsStage B u v g d K L X τ M)
    (hu : u ≤ a) (hc : eupCross B X τ u v W r A M)
    (ht : eupTransfer B m E) (hs : eupSparse B G₀ K₀ H₀ E δ β η γ)
    (hq : ∀ p∈T, eupTest B X τ u v W r a n l G₀ K₀ H₀ p)
    (hr : ∀ p∈T,∀ q∈T, ecRoot B a p.2 = ecRoot B a q.2)
    (hb : ejBranch B a v m T) (hB : ∀ b∈B, 2≤b)
    (hδ : 0<δ) (hη : 0 < η) :
    let q := emLag B * (n+1)
    ((T.image (fun p => epfTrace B a p.1 p.2)).card:ℝ) ≤
      Real.exp (δ*(q+1:ℝ)+1/δ +
        (E+ (δ*q+β*l+η*(A*(M.h+M.p+1+q:ℝ)+n)+γ*(M.z+W+1:ℝ)))) := by
  intro q
  let k (p : ℕ×ℝ) := ejSize B a p.1 p.2
  have hh (i) (hi : i∈T.image k) : i ≤ q := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact eup_size hB (hq _ hp).1.1 (hq _ hp).2.1
  have hq' : ((T.image k).card:ℝ) ≤ Real.exp (δ*(q+1:ℝ)+1/δ) := by
    have hc : T.image k ⊆ range (q+1) :=
      fun i hi => mem_range.mpr (Nat.lt_succ_iff.mpr (hh _ hi))
    apply le_trans _ (eup_min_exp hδ (by positivity))
    exact_mod_cast (card_le_card hc).trans_eq (card_range _)
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right hq' (Real.exp_pos _).le)
  refine eup_group T _ k ?_
  intro i hi
  let U := T.filter (fun t => k t=i)
  have he : U ⊆ T := filter_subset _ _
  have hb' : ejBranch B a v m U :=
    fun j hj V hv => hb j hj V (hv.trans he)
  apply (eup_fixed (n:=n) (l:=l) (k:=i) h hu hc ht hs (T:=U)
    (fun p hp => hq _ (he hp)) (fun p hp => (mem_filter.mp hp).2)
    (fun p hp q hq => hr _ (he hp) _ (he hq)) hb').trans
  have hi' : (i:ℝ) ≤ q := Nat.cast_le.mpr (hh _ hi)
  apply Real.exp_le_exp.mpr
  exact add_le_add_right (add_le_add_left (add_le_add (add_le_add_left
    (mul_le_mul_of_nonneg_left hi' hδ.le) _)
    (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_right hi' _) (Nat.cast_nonneg _)) _) hη.le)) _) _

end EPSRLength

section EPSRFamily
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

def eupFactor (B : Finset ℕ) := 3*emLag B + 4

noncomputable def eupBase (W E : ℕ) (M : efsMeta) (δ γ : ℝ) :=
  δ*(M.h+M.p+1:ℝ) + γ*(M.z+W+1:ℝ) + E + 1/δ

lemma eup_base_pos (W E : ℕ) (M : efsMeta) (hδ : 0<δ) (hγ : 1 ≤ γ) :
    0 ≤ eupBase W E M δ γ := by unfold eupBase;positivity

lemma eup_size_coeff (hδ : 0<δ) (hη : η ≤ δ) (ha : η*A ≤ δ)
    (n l W E : ℕ) (M : efsMeta) (β γ : ℝ) (B : Finset ℕ) :
    let q := emLag B * (n+1)
    δ*(n+n:ℝ) + (δ*(q+1:ℝ)+1/δ +
      (E+ (δ*q+β*l+η*(A*(M.h+M.p+1+q:ℝ)+n)+γ*(M.z+W+1:ℝ)))) ≤
        δ*eupFactor B*(n+1:ℝ) + β*l + eupBase W E M δ γ := by
  intro q
  have ha' := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (M.h+M.p+1+q:ℝ))
  have hη' := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α:=ℝ) n)
  unfold q at *
  unfold eupFactor eupBase
  push_cast at *
  linarith only [ha',hη',hδ,show 0≤δ*n by positivity]

lemma eup_family (h : efsStage B u v g d K L X τ M)
    (hu : u ≤ a) (hc : eupCross B X τ u v W r A M)
    (ht : eupTransfer B m E) (hs : eupSparse B G₀ K₀ H₀ E δ β η γ)
    (hq : ∀ p∈T, eupTest B X τ u v W r a n l G₀ K₀ H₀ p)
    (hr : ∀ p∈T,∀ q∈T, ecRoot B a p.2 = ecRoot B a q.2)
    (hm : eupMenu B X τ u v W r m score δ)
    (hf : ∀ p∈T, score a p.1 p.2 ≤ n) (hB : ∀ b∈B, 2≤b)
    (hδ : 0<δ) (hη : 0<η) (hη' : η ≤ δ) (ha : η*A ≤ δ) :
    ((T.image (fun p => epfTrace B a p.1 p.2)).card:ℝ) ≤
      Real.exp (δ*eupFactor B*(n+1:ℝ) + β*l + eupBase W E M δ γ) := by
  obtain ⟨tag,h₁,h₂⟩ := hm a n hu T (fun p hp =>
    ⟨(hq _ hp).1,(hq _ hp).2.1,hf _ hp⟩)
  apply le_trans _ (Real.exp_le_exp.mpr (eup_size_coeff hδ hη' ha n l W E M β γ B))
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  refine eup_group T _ tag ?_
  intro j _
  exact eup_branch_size h hu hc ht hs
    (fun p hp => hq _ (mem_filter.mp hp).1)
    (fun p hp q hq => hr _ (mem_filter.mp hp).1 _ (mem_filter.mp hq).1)
    (h₂ j) hB hδ hη

end EPSRFamily

section EPSRCap
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

noncomputable def eupCharge (α β γ : ℝ) (s e : ℕ) :=
  ⌈4*(α*(s+1:ℝ)+β*e+γ)⌉₊

lemma eup_charge_bound (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (s e : ℕ) :
    (eupCharge α β γ s e:ℝ) ≤ 4*(α*(s+1:ℝ)+β*e+γ)+1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

lemma eup_cap {ι : Type} {T : Finset ι}
    (hT : T.Nonempty) (s e : ι → ℕ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hh : ∀ t∈T, eupCharge α β γ (s t) (e t) ≤ A) :
    ∃ n l : ℕ, (∀ t∈T, s t ≤ n ∧ e t ≤ l) ∧ α*(n+1:ℝ)+β*l+γ ≤ A/2 := by
  obtain ⟨x,hx,hx'⟩ := T.exists_max_image s hT
  obtain ⟨y,hy,hy'⟩ := T.exists_max_image e hT
  refine ⟨s x,e y,fun t ht => ⟨hx' _ ht,hy' _ ht⟩,?_⟩
  have hc (z) (hz : z∈T) : 4*(α*(s z+1:ℝ)+β*e z+γ) ≤ A :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (hh _ hz))
  linarith only [hc _ hx,hc _ hy,hγ,show 0 ≤ α*(s y+1:ℝ) by positivity,
    show 0 ≤ β*e x by positivity]

noncomputable def eupPrice (B : Finset ℕ) (v G₀ K₀ H₀ : ℕ)
    (score : ℕ → ℕ → ℝ → ℕ) (α β γ : ℝ) (a b : ℕ) (x : ℝ) :=
  eupCharge α β γ ((epfSupport B a b x).card + score a b x) (ejBad B a b v G₀ K₀ H₀ x)

end EPSRCap

section EPSRQuote
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

lemma eup_quote (h : efsStage B u v g d K L X τ M)
    (hc : eupCross B X τ u v W r A M)
    (ht : eupTransfer B m E) (hs : eupSparse B G₀ K₀ H₀ E δ β η γ)
    (hm : eupMenu B X τ u v W r m score δ)
    (hB : ∀ b∈B, 2≤b) (hδ : 0<δ) (hβ : 1 ≤ β) (hγ : 1 ≤ γ)
    (hη : 0<η) (hη' : η ≤ δ) (ha : η*A ≤ δ) :
    ejQuoted B X τ u v W r
      (eupPrice B v G₀ K₀ H₀ score (δ*eupFactor B) β (eupBase W E M δ γ)) := by
  intro a hu J T hT hr
  rcases T.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀]
  let S (p : ℕ×ℝ) := (epfSupport B a p.1 p.2).card+score a p.1 p.2
  let e (p : ℕ×ℝ) := ejBad B a p.1 v G₀ K₀ H₀ p.2
  obtain ⟨n,l,h₁,h₂⟩ := eup_cap (A:=J) h₀ S e (by positivity : 0 ≤ δ*eupFactor B)
    (zero_le_one.trans hβ) (eup_base_pos W E M hδ hγ) (fun p hp => (hT _ hp).2.1)
  have he (p) (hp : p∈T) : eupTest B X τ u v W r a n l G₀ K₀ H₀ p := by
    obtain ⟨hh,_,hh'⟩ := hT _ hp
    obtain ⟨hn,hl⟩ := h₁ _ hp
    exact ⟨⟨hh,hh'⟩,(Nat.le_add_right _ _).trans hn,hl⟩
  have hf (p) (hp : p∈T) : score a p.1 p.2 ≤ n :=
    (Nat.le_add_left _ _).trans (h₁ _ hp).1
  have hz := eup_family h hu hc ht hs he hr hm hf hB hδ hη hη' ha
  exact_mod_cast hz.trans ((Real.exp_le_exp.mpr h₂).trans (eoLower J))

end EPSRQuote

section EPSRLedger
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

def eupLedger (B : Finset ℕ) (X : Finset ℝ) (τ : ℝ → ℕ) (u v W r R A H C E : ℕ)
    (M : efsMeta) (G : ecParams) :=
  ∀ J : Finset ℕ, ∀ a b : ℕ → ℕ, ∀ f : Fin r → ℝ, ∀ σ : ℕ → Fin r → ℤ,
  ejRun X τ u v (W+R) r J a b f σ →
    (∀ j ∈ J, ejCross B (a j) (b j) v A (M.h+M.p+1) (emAngle (σ j) f)) ∧
    (∀ N : ℕ, ∑ j ∈ J, ejLevels G B (a j) (b j) v N (emAngle (σ j) f) ≤
      C*r*(M.h+M.p+M.b)+E) ∧
    (∑ j ∈ J, ejPrivate B (a j) (b j) v (Nat.log 2 (b j-u+1)+(W+R)) (emAngle (σ j) f) ≤
      A*(M.h+M.p+1)+E) ∧
    (∑ j ∈ J, ejPrivate B (a j) (b j) v H (emAngle (σ j) f) ≤ C*r*M.h+E)

lemma eup_cross (h : eupLedger B X τ u v W r R A H C E M G) :
    eupCross B X τ u v W r A M := by
  intro a b x hu hx
  obtain ⟨f,σ,hf,rfl⟩ := eup_legit_run hx hu
  exact (h _ _ _ _ _ (eup_run_widen hf R)).1 _ (mem_singleton_self _)

lemma eup_private_le (B : Finset ℕ) (a b v : ℕ) (x : ℝ) (h : m≤n) :
    ejPrivate B a b v m x ≤ ejPrivate B a b v n x :=
  sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (range_mono h))

lemma eup_div_sum (f : ℕ → ℕ) (ha : 1 ≤ A)
    (h : ∑ i∈J, f i ≤ A*n+E) :
    ∑ i∈J, f i/A ≤ n+E := by
  apply Nat.le_of_mul_le_mul_left _ ha
  rw [mul_sum,mul_add]
  exact ((sum_le_sum (s:=J) (fun i _ => Nat.mul_div_le (f i) A)).trans h).trans
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left E ha) _)

def eupScoreCoeff (B : Finset ℕ) (C : ℕ) := emCoefficient B + 2*C+1

def eupScoreFee (B : Finset ℕ) (W r E : ℕ) :=
  emCoefficient B*r*(r+W)+3*E+r*(W+1)+1

lemma eup_score_coeff (c C r W E : ℕ) (M : efsMeta) (hr : 1≤r) :
    (c*r*M.h + c*r*(r+W)) +
      ((C*r*(M.h+M.p+M.b)+E + (C*r*M.h+E) + (M.h+M.p+1+E) + r*(M.z+W))) + r ≤
      (c+2*C+1)*r*(M.h+M.p+M.b) + (c*r*(r+W)+3*E+r*(W+1)+1)*(M.z+1) := by
  let y := c*r*(r+W)+3*E+r*(W+1)+1
  have ha : y+r*M.z ≤ y*(M.z+1) := by
    rw [mul_add,mul_one,add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right M.z
      (by dsimp only [y];nlinarith only [Nat.zero_le (r*W),Nat.zero_le (c*r*(r+W)),
        Nat.zero_le E])) _
  have hb : M.h+M.p ≤ r*(M.h+M.p+M.b) :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hr)
  unfold y at ha
  linarith only [ha,hb,Nat.zero_le (c*r*M.p),Nat.zero_le (c*r*M.b),
    Nat.zero_le (C*r*M.p),Nat.zero_le (C*r*M.b)]

end EPSRLedger

section EPSRScores
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

noncomputable def eupScore (G : ecParams) (B : Finset ℕ) (u v N H A R a b : ℕ) (x : ℝ) :=
  ejScore G B u v a N H A R (b,x)

lemma eup_sum_depth (h : efsStage B u v g d K L X τ M)
    (hy : ejRun X τ u v W r J a' b' f σ) :
    ∑ j∈J, (ecDepth v (a' j) - ecDepth v (b' j)) ≤ r*(M.z+W) := by
  have hc (j) (hj : j∈J) : ecDepth v (a' j)-ecDepth v (b' j) ≤ M.z+W := by
    obtain ⟨i,hi⟩ := hy.live _ hj
    exact eup_depth h (hy.cuts _ hj).1 (hy.rows i) (hy.active _ hj _ hi)
  apply (sum_le_sum hc).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hy.steps

lemma eup_sum_scores (h : efsStage B u v g d K L X τ M)
    (hB : ∀ b∈B, 2≤b) (hr : 1≤r) (ha : 1≤A)
    (hc : eupLedger B X τ u v W r R A H C E M G)
    (hy : ejRun X τ u v W r J a' b' f σ) (N : ℕ) :
    let F (j : ℕ) := emAngle (σ j) f
    ∑ j∈J, ((epfSupport B (a' j) (b' j) (F j)).card +
      eupScore G B u v N H A R (a' j) (b' j) (F j) + 1) ≤
      eupScoreCoeff B C*r*(M.h+M.p+M.b)+eupScoreFee B W r E*(M.z+1) := by
  intro F
  obtain ⟨_,h₁,h₂,h₃⟩ := hc _ _ _ _ _ (eup_run_widen hy R)
  have he : ∑ j∈J, ejPrivate B (a' j) (b' j) v
      (Nat.log 2 (b' j-u+1)+R) (F j) ≤ A*(M.h+M.p+1)+E := by
    apply le_trans _ h₂
    exact sum_le_sum fun _ _ => eup_private_le _ _ _ _ _ (by omega)
  simp only [eupScore,ejScore,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  apply le_trans _ (eup_score_coeff _ _ _ _ _ _ hr)
  exact Nat.add_le_add (Nat.add_le_add (hy.count h hB)
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h₁ N) h₃)
      (eup_div_sum _ ha he)) (eup_sum_depth h hy))) hy.steps

end EPSRScores

section EPSRAdd
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

lemma eup_sum_charges {s e : ℕ → ℕ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hr : J.card ≤ r)
    (hs : ∑ j∈J, (s j+1) ≤ n)
    (he : ∑ j∈J, (e j:ℝ) ≤ x) :
    ∑ j∈J, (eupCharge α β γ (s j) (e j):ℝ) ≤ 4*(α*n+β*x+r*γ)+r := by
  apply (sum_le_sum (s:=J) (fun j _ => eup_charge_bound hα hβ hγ (s j) (e j))).trans
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  have hs' : ∑ j∈J, (s j+1:ℝ) ≤ n := by exact_mod_cast hs
  have hr' : (J.card:ℝ) ≤ r := Nat.cast_le.mpr hr
  gcongr

noncomputable def eupExpense (δ β γ : ℝ) (N Q D E W r : ℝ) :=
  4*(δ*N*Q + β*D + r*(δ+γ*(W+1)+E+1/δ)) + r

lemma eup_expense (hδ : 0 < δ) (hβ : 1 ≤ β) (hγ : 1 ≤ γ)
    {F T Q D E W r h z : ℝ} (_hf : 0 ≤ F) (hr : 0 ≤ r) (hd : 0 ≤ D)
    (he : 0 ≤ E) (hw : 0 ≤ W) (hz : 1 ≤ z) (U θ e : ℝ) :
    4*(δ*F*(T*r*h+Q*z)+β*(U*r*e+θ*r*h+D)+r*(δ*(h+1)+γ*(z+W)+E+1/δ))+r ≤
      (4*δ*(F*T+1)+4*β*θ)*r*h + 4*β*U*r*e + eupExpense δ β γ F Q D E W r*z := by
  have hy : 0 ≤ 4*(β*D + r*(δ+γ*W+E+1/δ))+r := by positivity
  unfold eupExpense
  linarith only [le_mul_of_one_le_right hy hz]

lemma eup_finance (hδ : 0<δ) (hβ : 1 ≤ β) (hγ : 1 ≤ γ) (hθ : 0 < α)
    (hx : 4*δ*((eupFactor B:ℝ)*eupScoreCoeff B C+1)+4*β*α ≤ ε)
    (hk : eupExpense δ β γ (eupFactor B) (eupScoreFee B W r E) D E₀ W r ≤ (K:ℝ)/8)
    (U : ℕ) (M : efsMeta) :
    4*(δ*eupFactor B*((eupScoreCoeff B C*r*(M.h+M.p+M.b)+eupScoreFee B W r E*(M.z+1):ℕ):ℝ) +
      β*(U*(r:ℝ)*M.e+α*r*M.h+D)+r*eupBase W E₀ M δ γ)+r ≤
      ε*r*(M.h+M.p+M.b:ℝ)+4*β*U*r*M.e+(K:ℝ)/8*(M.z+1:ℝ) := by
  let h := (M.h+M.p+M.b:ℝ)
  let z := (M.z+1:ℝ)
  have hz : 1 ≤ z := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₀ : (M.h:ℝ) ≤ h := by unfold h;linarith [Nat.cast_nonneg (α:=ℝ) M.p,Nat.cast_nonneg (α:=ℝ) M.b]
  have h₁ : (M.h+M.p+1:ℝ) ≤ h+1 := by unfold h;linarith [Nat.cast_nonneg (α:=ℝ) M.b]
  have h₂ : (M.z+W+1:ℝ) = z+W := by unfold z;ring
  unfold eupBase
  push_cast
  rw [h₂]
  apply le_trans _ ((eup_expense (T:=eupScoreCoeff B C) (h:=h) (Q:=eupScoreFee B W r E)
    hδ hβ hγ (Nat.cast_nonneg (eupFactor B)) (Nat.cast_nonneg r) (Nat.cast_nonneg D)
    (Nat.cast_nonneg E₀) (Nat.cast_nonneg W) hz U α M.e).trans
    (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)) (by unfold h;positivity)) _)
      (mul_le_mul_of_nonneg_right hk (zero_le_one.trans hz))))
  have hβ' := zero_le_one.trans hβ
  gcongr

end EPSRAdd

section EPSRCost
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

def eupBadCap (B : Finset ℕ) (X : Finset ℝ) (τ : ℝ → ℕ)
    (u v W r G₀ K₀ H₀ U D : ℕ) (α : ℝ) (M : efsMeta) :=
  ∀ J : Finset ℕ, ∀ a b : ℕ → ℕ, ∀ f : Fin r → ℝ, ∀ σ : ℕ → Fin r → ℤ,
  ejRun X τ u v W r J a b f σ →
    ∑ j ∈ J, (ejBad B (a j) (b j) v G₀ K₀ H₀ (emAngle (σ j) f) : ℝ) ≤
      U*(r:ℝ)*M.e + α*r*M.h + D

lemma eup_run_cost {U : ℕ} (h : efsStage B u v g d K L X τ M)
    (hB : ∀ b∈B, 2≤b) (hr : 1≤r) (ha : 1≤A)
    (hc : eupLedger B X τ u v W r R A H C E M G)
    (hb : eupBadCap B X τ u v W r G₀ K₀ H₀ U D α M)
    (hδ : 0<δ) (hβ : 1≤β) (hγ : 1≤γ) (hα : 0<α)
    (hx : 4*δ*((eupFactor B:ℝ)*eupScoreCoeff B C+1)+4*β*α ≤ ε)
    (hk : eupExpense δ β γ (eupFactor B) (eupScoreFee B W r E) D E₀ W r ≤ (K:ℝ)/8)
    (hy : ejRun X τ u v W r J a' b' f σ) (N : ℕ) :
    let price := eupPrice B v G₀ K₀ H₀ (eupScore G B u v N H A R) (δ*eupFactor B) β
      (eupBase W E₀ M δ γ)
    ∑ j∈J, (price (a' j) (b' j) (emAngle (σ j) f):ℝ) ≤
      ε*r*(M.h+M.p+M.b:ℝ)+4*β*U*r*M.e+(K:ℝ)/8*(M.z+1:ℝ) := by
  intro price
  let s (j : ℕ) := (epfSupport B (a' j) (b' j) (emAngle (σ j) f)).card +
    eupScore G B u v N H A R (a' j) (b' j) (emAngle (σ j) f)
  let e (j : ℕ) := ejBad B (a' j) (b' j) v G₀ K₀ H₀ (emAngle (σ j) f)
  exact (eup_sum_charges (s:=s) (e:=e) (show 0 ≤ δ*eupFactor B by positivity)
    (zero_le_one.trans hβ) (eup_base_pos W E₀ M hδ hγ) hy.steps
    (eup_sum_scores h hB hr ha hc hy N) (hb _ _ _ _ _ hy)).trans
      (eup_finance hδ hβ hγ hα hx hk U M)

end EPSRCost

section EPSRMake
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

def eupReady (B : Finset ℕ) (u v W r : ℕ) (X : Finset ℝ) (τ : ℝ → ℕ)
    (M : efsMeta) (K : ℕ) (ε ρ : ℝ) :=
  ∃ price : ℕ → ℕ → ℝ → ℕ, ejQuoted B X τ u v W r price ∧
    ∀ J : Finset ℕ, ∀ a b : ℕ → ℕ, ∀ f : Fin r → ℝ, ∀ σ : ℕ → Fin r → ℤ,
      ejRun X τ u v W r J a b f σ →
      ∑ j ∈ J, (price (a j) (b j) (emAngle (σ j) f) : ℝ) ≤
        ε*r*(M.h+M.p+M.b:ℝ) + ρ*r*M.e + (K:ℝ)/8*(M.z+1:ℝ)

lemma eup_make {U : ℕ} (h : efsStage B u v g d K L X τ M)
    (hB : ∀ b∈B, 2≤b) (hr : 1≤r) (ha : 1≤A)
    (hc : eupLedger B X τ u v W r R A H C E M G)
    (hb : eupBadCap B X τ u v W r G₀ K₀ H₀ U D α M)
    (ht : eupTransfer B m E₀) (hs : eupSparse B G₀ K₀ H₀ E₀ δ β η γ)
    (hm : eupMenu B X τ u v W r m (eupScore G B u v N H A R) δ)
    (hδ : 0<δ) (hβ : 1≤β) (hγ : 1≤γ) (hα : 0<α)
    (hη : 0<η) (hη' : η ≤ δ) (hA : η*A ≤ δ)
    (hx : 4*δ*((eupFactor B:ℝ)*eupScoreCoeff B C+1)+4*β*α ≤ ε)
    (hk : eupExpense δ β γ (eupFactor B) (eupScoreFee B W r E) D E₀ W r ≤ (K:ℝ)/8) :
    eupReady B u v W r X τ M K ε (4*β*U) := by
  exact ⟨_,eup_quote h (eup_cross hc) ht hs hm hB hδ hβ hγ hη hη' hA,
    fun _ _ _ _ _ hy => eup_run_cost h hB hr ha hc hb hδ hβ hγ hα hx hk hy N⟩

lemma eup_rates (B : Finset ℕ) (C : ℕ) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ β : ℝ, 1 ≤ β → ∃ α : ℝ, 0<α ∧
      4*δ*((eupFactor B:ℝ)*eupScoreCoeff B C+1)+4*β*α ≤ ε := by
  let T := (eupFactor B:ℝ)*eupScoreCoeff B C+1
  have ht : 0<T := by unfold T;positivity
  refine ⟨ε/(8*T),by positivity,?_⟩
  intro β hβ
  have hβ' := zero_lt_one.trans_le hβ
  refine ⟨ε/(8*β),by positivity,?_⟩
  change 4*(ε/(8*T))*T+4*β*(ε/(8*β)) ≤ ε
  exact le_of_eq (by field_simp;ring)

lemma eup_split (hδ : 0<δ) (A : ℕ) :
    ∃ η : ℝ, 0<η ∧ η ≤ δ ∧ η*A ≤ δ := by
  refine ⟨δ/(A+1:ℝ),by positivity,div_le_self hδ.le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)),?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

end EPSRMake

section EPSRFinal
open Finset Filter
open scoped Classical
variable {B J S U V : Finset ℕ} {X Y : Finset ℝ} {T : Finset (ℕ × ℝ)}
    {p : ℕ → ℕ → ℝ} {G : ecParams} {M : efsMeta} {τ : ℝ → ℕ}
    {a b d D C h k l n r m w u v t i j s W N H A E R K L g G₀ K₀ H₀ E₀ : ℕ}
    {x y z ε α β γ δ η ρ : ℝ} {a' b' : ℕ → ℕ}
    {f : Fin r → ℝ} {σ : ℕ → Fin r → ℤ}
    {score : ℕ → ℕ → ℝ → ℕ}

lemma eup_prices (hb : epfModel B p)
    (books : ejBooks B) (thin : ejThin B) (menu : ejMenus B)
    (transfer : ejTransfer B) (sparse : ejSparse B) : ejPrices B := by
  intro ε hε
  obtain ⟨C,_,hC⟩ := books
  obtain ⟨U,hU,hT⟩ := thin
  obtain ⟨δ,hδ,hrate⟩ := eup_rates B C hε
  obtain ⟨G,m,_,hM⟩ := menu δ hδ
  obtain ⟨d,hd,hB⟩ := hC G
  obtain ⟨E₀,hE₀,ht⟩ := transfer m
  obtain ⟨G₀,_,hS⟩ := sparse
  obtain ⟨β,hβ,hs⟩ := hS E₀ hE₀ δ hδ
  obtain ⟨α,hα,hx⟩ := hrate β hβ
  have hc : 1 ≤ 4*β*U := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hβ) (by exact_mod_cast hU)
  refine ⟨d,hd,4*β*U,hc,?_⟩
  intro r W hr
  obtain ⟨R,hR⟩ := hM r W hr
  obtain ⟨A,ha,hA⟩ := hB r (W+R) hr
  obtain ⟨K₁,H,hN⟩ := hR A ha
  obtain ⟨E,hBooks⟩ := hA H
  obtain ⟨η,hη,hη',hηA⟩ := eup_split hδ A
  obtain ⟨g,hg,hg'⟩ := hT α hα G₀ r W hr
  refine ⟨g,hg,?_⟩
  intro L K'
  obtain ⟨K₀,hK₀⟩ := hg' L
  obtain ⟨H₀,γ,hγ,hs'⟩ := hs K₀ η hη
  obtain ⟨D,hThin⟩ := hK₀ H₀
  let cost := eupExpense δ β γ (eupFactor B) (eupScoreFee B W r E) D E₀ W r
  let K := K'+K₁+⌈8*cost⌉₊
  have hk : cost ≤ (K:ℝ)/8 := by
    have hh := Nat.le_ceil (8*cost)
    have h₀ : (⌈8*cost⌉₊:ℝ) ≤ K := Nat.cast_le.mpr (Nat.le_add_left _ _)
    linarith only [hh,h₀]
  refine ⟨K,by unfold K;omega,?_⟩
  intro u v X τ M h
  obtain ⟨N,hn⟩ := hN K (by unfold K;omega) u v g d L X τ M h
  have hmenu : eupMenu B X τ u v W r m (eupScore G B u v N H A R) δ := by
    intro a n hu T he
    apply hn a n n hu T
    intro y hy
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := he _ hy
    exact ⟨h₁,h₃,h₄,h₂⟩
  exact eup_make h hb.radix hr ha
    (show eupLedger B X τ u v W r R A H C E M G from hBooks u v g K L X τ M h)
    (show eupBadCap B X τ u v W r G₀ K₀ H₀ U D α M from hThin u v d K X τ M h)
    ht hs' hmenu hδ hβ hγ hα hη hη' hηA hx hk

end EPSRFinal
section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoShort_masks {Y : Finset (Finset ℕ)} (hs : Y ⊆ I.powerset) (hp : eyCost 2 ε x)
    (hy : ∀ S ∈ Y, (S.card:ℝ) ≤ y) :
    (Y.card:ℝ) ≤ Real.exp (ε*I.card+x*y) := by
  let P (S : Finset ℕ) (i : ℕ) := i ∉ S
  rw [←add_zero y]
  apply hp.upper (eyFrame.bool hs) (P:=P)
  · intro S h
    apply le_trans _ (hy _ h)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    simp only [mem_filter,P,not_not] at hi
    exact hi.2
  intro J hJ h
  obtain ⟨g,_,hg⟩ := h
  have he : J = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    have hh := hg.sibling (empty_subset J) hi
    have h₁ : i ∉ g ∅ := hg.good _ (empty_subset J) _ hi
    have h₂ : i ∉ g (eyFlip ∅ i) := hg.good _ (eyFlip_sub (empty_subset J) hi) _ hi
    simp [h₁,h₂] at hh
  simp [he]

lemma eoCost_masks {Y : Finset (Finset ℕ)} (hs : Y ⊆ I.powerset) (hp : eyCost 2 (1/16) x)
    (hd : 16*x ≤ (d:ℝ)) (hy : ∀ S ∈ Y, d*S.card ≤ I.card) :
    (Y.card:ℝ) ≤ Real.exp ((I.card:ℝ)/8) := by
  have hx : 0 < x := by linarith only [hp.large]
  have h : ∀ S ∈ Y, (S.card:ℝ) ≤ (I.card:ℝ)/(16*x) := by
    intro S h
    apply (le_div_iff₀' (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans (by exact_mod_cast hy _ h)
  apply (eoShort_masks hs hp h).trans
  apply Real.exp_le_exp.mpr
  field_simp
  linarith

lemma eoRich_masks (h : 8 ≤ I.card) {Y Z : Finset (Finset ℕ)}
    (hy : I.powerset.card ≤ 2*Y.card) (hz : (Y.card:ℝ) ≤ Z.card*Real.exp ((I.card:ℝ)/8)) :
    Real.exp ((I.card:ℝ)/8) < (Z.card:ℝ) := by
  have hc : (2:ℝ)^I.card ≤ 2*Y.card := by
    rw [card_powerset] at hy
    exact_mod_cast hy
  have hl := (eoLower I.card).trans (hc.trans (mul_le_mul_of_nonneg_left hz zero_le_two))
  by_contra! h'
  have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (Real.exp_pos ((I.card:ℝ)/8)).le) zero_le_two
  have hd : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hf := (hl.trans hu).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp] at hf
  have he : (8:ℝ) ≤ I.card := by exact_mod_cast h
  linarith only [hf,he]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

structure eoSplice (I J : Finset ℕ) (g : Finset ℕ → Finset ℕ) : Prop where
  sub : J ⊆ I
  path : ∀ S ⊆ J, g S ⊆ I
  tree : eyTree (fun S i => decide (i ∈ S)) (fun _ _ => True) J g

lemma eoMajority (hI : 1 ≤ I.card) (p : Finset ℕ → Finset ℕ)
    (h : 2*R*(∑ S ∈ I.powerset, (p S).card) ≤ I.powerset.card*I.card) :
    I.powerset.card ≤ 2*(I.powerset.filter (fun S => R*(p S).card ≤ I.card)).card := by
  let P := fun S => R*(p S).card ≤ I.card
  let T := I.powerset.filter fun S => ¬P S
  have hc : T.card*I.card ≤ R*∑ S ∈ I.powerset, (p S).card := by
    rw [←smul_eq_mul,←sum_const,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (filter_subset (fun S => ¬P S) I.powerset))
    apply sum_le_sum
    intro S h
    exact (lt_of_not_ge (mem_filter.mp h).2).le
  have hd : 2*T.card ≤ I.powerset.card := by
    apply Nat.le_of_mul_le_mul_right _ hI
    linarith only [h,hc]
  have he : (I.powerset.filter P).card + T.card = I.powerset.card :=
    card_filter_add_card_filter_not _
  change I.powerset.card ≤ 2*(I.powerset.filter P).card
  omega

lemma eoSplice.big (hx : eyCost 2 (1/16) x) (hd : 16*x ≤ (d:ℝ))
    {Z : Finset (Finset ℕ)} (hs : Z ⊆ I.powerset)
    (hz : Real.exp ((I.card:ℝ)/8) < (Z.card:ℝ)) :
    ∃ J : Finset ℕ, ∃ g : Finset ℕ → Finset ℕ,
      eoSplice I J g ∧ I.card ≤ d*J.card ∧ ∀ S ⊆ J, g S ∈ Z := by
  have hx' : 0 < x := by linarith only [hx.large]
  have h : Real.exp (1/16*I.card + x*((I.card:ℝ)/(16*x))) < (Z.card:ℝ) := by
    apply lt_of_le_of_lt _ hz
    apply Real.exp_le_exp.mpr
    field_simp
    linarith
  obtain ⟨J,hJ,hj,g,hg,ht⟩ := hx.bool hs h
  refine ⟨J,g,⟨hJ,fun _ h => mem_powerset.mp (hs (hg _ h)),ht⟩,?_,hg⟩
  have h' := (div_lt_iff₀' (by positivity)).mp hj
  exact_mod_cast h'.le.trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))

def eoPrune (d : ℕ) :=
  ∀ R ≥ d, ∀ I : Finset ℕ, 8 ≤ I.card → ∀ p : Finset ℕ → Finset ℕ, (∀ S ⊆ I, p S ⊆ I) →
    2*R*(∑ S ∈ I.powerset, (p S).card) ≤ I.powerset.card*I.card →
    ∃ J Z : Finset ℕ, ∃ g : Finset ℕ → Finset ℕ,
      eoSplice I J g ∧ I.card ≤ d*J.card ∧ Z ⊆ I ∧ R*Z.card ≤ I.card ∧
        ∀ S ⊆ J, p (g S) = Z

lemma eoPrune.exists : ∃ d : ℕ, 1 ≤ d ∧ eoPrune d := by
  obtain ⟨x,hx⟩ := eyCost.exists 2 (show (0:ℝ) < 1/16 by norm_num)
  obtain ⟨d,hd⟩ := exists_nat_gt (16*x)
  have he : 1 ≤ d := by
    have hh : (1:ℝ) ≤ d := by linarith only [hd,hx.large]
    exact_mod_cast hh
  refine ⟨d,he,?_⟩
  intro R hr I hI p hp h
  let Y := I.powerset.filter (fun S => R*(p S).card ≤ I.card)
  have hy : I.powerset.card ≤ 2*Y.card := eoMajority (by omega) p h
  have hn : Y.Nonempty := by
    have := card_pos.mpr I.powerset_nonempty
    exact card_pos.mp (by omega)
  have hb : Y.image p ⊆ I.powerset := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    exact mem_powerset.mpr (hp _ (mem_powerset.mp (mem_filter.mp hT).1))
  have hm : ∀ S ∈ Y.image p, R*S.card ≤ I.card := by
    intro S hS
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hS
    exact (mem_filter.mp hT).2
  obtain ⟨U,hu,⟨S,hS⟩,hz,hp'⟩ := emMax hn p (eoCost_masks hb hx
    (hd.le.trans (Nat.cast_le.mpr hr)) hm)
  obtain ⟨J,g,hg,hj,hs⟩ := eoSplice.big hx hd.le (hu.trans (filter_subset _ _))
    (eoRich_masks hI hy hz)
  exact ⟨J,p S,g,hg,hj,mem_powerset.mp (hb (mem_image_of_mem _ (hu hS))),
    hm _ (mem_image_of_mem _ (hu hS)),fun _ h => hp' _ (hs _ h) _ hS⟩

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoSplice.forest (h : eoSplice I J g) (F : emForest B u v k G K H I f) :
    emForest B u v k G K H J (f ∘ g) :=
  ⟨h.sub.trans F.range,fun _ hs => F.length _ (h.path _ hs),
    fun _ hs _ ht => F.root _ (h.path _ hs) _ (h.path _ ht),
    F.tree.restrict h.sub h.tree h.path⟩

lemma eoSplice.admits (h : eoSplice I J g) (hb : ezAdmits B u v k P D I f) :
    ezAdmits B u v k P D J (f ∘ g) :=
  fun _ hs => hb _ (h.path _ hs)

lemma eoSplice.mark (h : eoSplice I J g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ J) (hi : i ∈ J) :
    emMark B u v (f ∘ g) S i = emMark B u v f (g S) i := by
  let T := eyFlip S i
  have ht := eyFlip_sub hs hi
  have hh : eySame (g S) (g T) i := by
    intro j hj
    simpa [T] using h.tree.past _ hs _ ht _ hi (eyFlip_same _ _) j hj
  have he := F.tree.matching (h.path _ hs) (h.path _ ht) (h.sub hi) hh
  have hn := (h.forest F).tree.sibling hs hi
  have he' : emTick B u v (f (g T)) i = emTick B u v (f (eyFlip (g S) i)) i :=
    congrArg Prod.fst (he.resolve_left hn.symm)
  simp only [emMark,Function.comp_apply,←he',T]

lemma eoSplice.long (h : eoSplice I J g) (F : emForest B u v k G K H I f)
    (hs : S ⊆ J) (hi : i ∈ J) (hL : emMark B u v (f ∘ g) S i = t) :
    emMark B u v f (g S) i = t := (h.mark F hs hi).symm.trans hL

lemma eoLong_total (F : emForest B u v k G K H I f)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H)
    (hc : emCharges B (emHorizon B K) A L) (hb : ezAdmits B u v k P D I f) :
    A*(∑ S ∈ I.powerset, (ezLong B u v L I f S).card) ≤
      I.powerset.card*(6*P+A*(4*D+2)) := by
  have ht := (ezSelect.fixed F Subset.rfl L).total F hr hG hH hc
    (ezSelect.apart _ _ _ _ _ _ _) hb
  apply le_trans _ ht
  apply Nat.mul_le_mul_left
  exact sum_le_sum fun _ hs => ezSelect.compare F Subset.rfl (mem_powerset.mp hs) L

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def eoLast (I : Finset ℕ) (j a : ℕ) :=
  a ∈ I ∧ a ≤ j ∧ ∀ b ∈ I, b ≤ j → b ≤ a

lemma eoLast.exists (hi : i ∈ I) (hj : i ≤ j) :
    ∃ a : ℕ, eoLast I j a ∧ i ≤ a := by
  let S := I.filter (· ≤ j)
  have hh : i ∈ S := mem_filter.mpr ⟨hi,hj⟩
  have hn : S.Nonempty := ⟨i,hh⟩
  obtain ⟨ha,hj⟩ := mem_filter.mp (S.max'_mem hn)
  exact ⟨_,⟨ha,hj,fun b hb h => S.le_max' _ (mem_filter.mpr ⟨hb,h⟩)⟩,S.le_max' _ hh⟩

noncomputable def eoWindow (I : Finset ℕ) (k l h : ℕ) :=
  (range k).filter (fun j => ∃ a : ℕ, eoLast I j a ∧ l ≤ j-a ∧ j-a < h)

lemma eoWindow_union (I : Finset ℕ) (k l h : ℕ) :
    (eoWindow I k 0 l).card + (eoWindow I k l h).card ≤ (eoWindow I k 0 (max l h)).card := by
  have hs : Disjoint (eoWindow I k 0 l) (eoWindow I k l h) := by
    apply disjoint_left.mpr
    intro j h₁ h₂
    obtain ⟨a,⟨ha,haj,ha'⟩,_,hh⟩ := (mem_filter.mp h₁).2
    obtain ⟨b,⟨hb,hbj,hb'⟩,hl,_⟩ := (mem_filter.mp h₂).2
    have := ha' _ hb hbj
    have := hb' _ ha haj
    omega
  rw [←card_union_of_disjoint hs]
  apply card_le_card
  intro j hj
  rcases mem_union.mp hj with h|h
  · obtain ⟨hj,a,ha,_,hh⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hj,a,ha,Nat.zero_le _,hh.trans_le (le_max_left _ _)⟩
  obtain ⟨hj,a,ha,_,hh⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hj,a,ha,Nat.zero_le _,hh.trans_le (le_max_right _ _)⟩

lemma eoWindow_induct (T : ℕ → ℕ) (R n : ℕ) :
    ∃ H : ℕ, ∀ I : Finset ℕ, ∀ k : ℕ,
      (∀ j ≤ H, T j ≤ H → k < R*(eoWindow I k j (T j)).card) →
      n*k ≤ R*(eoWindow I k 0 H).card := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨h,hh⟩ := ih
    refine ⟨max h (T h),?_⟩
    intro I k he
    have h₀ : h ≤ max h (T h) := le_max_left _ _
    have h₁ := hh I k (fun j hj h => he _ (hj.trans h₀) (h.trans h₀))
    have h₂ := he _ h₀ (le_max_right _ _)
    rw [Nat.succ_mul]
    apply (Nat.add_le_add h₁ h₂.le).trans
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (eoWindow_union _ _ _ _)

lemma eoWindow.exists (T : ℕ → ℕ) (R : ℕ) :
    ∃ H : ℕ, ∀ I : Finset ℕ, ∀ k : ℕ, ∃ j ≤ H, T j ≤ H ∧ R*(eoWindow I k j (T j)).card ≤ k := by
  obtain ⟨h,hh⟩ := eoWindow_induct T R (R+1)
  refine ⟨max h (T 0),?_⟩
  intro I k
  by_contra! h'
  have h₁ := hh I k (fun i hi ht => h' i (hi.trans (le_max_left _ _)) (ht.trans (le_max_left _ _)))
  have hb (j l : ℕ) : (eoWindow I k j l).card ≤ k :=
    (card_le_card (filter_subset _ _)).trans (card_range _).le
  have h₂ := h' 0 (Nat.zero_le _) (le_max_right _ _)
  have h₃ := (h₁.trans (Nat.mul_le_mul_left _ (hb _ _)))
  have h₄ := h₂.trans_le (Nat.mul_le_mul_left _ (hb _ _))
  rw [Nat.succ_mul] at h₃
  have he : k = 0 := by omega
  simp [he] at h₄

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def eoAfter (S : Finset ℕ) (l : ℕ) :=
  S.biUnion fun i => Ico i (i+l)

lemma eoAfter.card (S : Finset ℕ) (l : ℕ) : (eoAfter S l).card ≤ l*S.card := by
  apply card_biUnion_le.trans
  simp [mul_comm]

lemma eoAfter.mem (hi : i ∈ S) (hl : i ≤ j) (hu : j < i+l) : j ∈ eoAfter S l :=
  mem_biUnion.mpr ⟨i,hi,mem_Ico.mpr ⟨hl,hu⟩⟩

noncomputable def eoLoss (I Z : Finset ℕ) (k l h r : ℕ) :=
  eoWindow I k l h ∪ eoAfter (Z ∪ (I \ emRegular I k r)) l

lemma eoLoss.card (I Z : Finset ℕ) (k l h r : ℕ) :
    (eoLoss I Z k l h r).card ≤
      (eoWindow I k l h).card + l*(Z.card + (I \ emRegular I k r).card) :=
  (card_union_le _ _).trans (Nat.add_le_add_left
    ((eoAfter.card _ l).trans (Nat.mul_le_mul_left _ (card_union_le _ _))) _)

lemma eoLoss.out (hl : eoLast I j a) (hk : j < k) (hh : j < a+h)
    (hj : j ∉ eoLoss I U k l h r) : a ∈ emRegular I k r ∧ a ∉ U := by
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr hj)
  have he : j-a < l :=
    lt_of_not_ge (fun h => h₁ (mem_filter.mpr ⟨mem_range.mpr hk,a,hl,h,by have := hl.2.1;omega⟩))
  have hs : a ∉ U ∪ (I \ emRegular I k r) := fun hu =>
    h₂ (eoAfter.mem hu hl.2.1 (by have := hl.2.1;omega))
  exact ⟨Classical.byContradiction (fun he => hs (mem_union_right _ (mem_sdiff.mpr ⟨hl.1,he⟩))),
    fun hu => hs (mem_union_left _ hu)⟩

def eoEnough (V : Finset ℕ) (Q i : ℕ) := ∀ n : ℕ, Q*(V ∩ Ico i (i+n)).card ≤ n

lemma eoEnough.card (V J : Finset ℕ) (Q : ℕ) :
    (J.filter (fun i => ¬eoEnough V Q i)).card ≤ Q*V.card := by
  rw [←one_mul (J.filter _).card,mul_comm Q,←smul_eq_mul V.card Q,←sum_const]
  apply emMaximal
  intro i hi
  have hh := (mem_filter.mp hi).2
  unfold eoEnough at hh
  push Not at hh
  obtain ⟨n,hn⟩ := hh
  have hn' : 0 < n := Nat.pos_of_ne_zero fun he => by simp [he] at hn
  refine ⟨i+n,by omega,?_⟩
  rw [one_mul,sum_const,smul_eq_mul,mul_comm _ Q]
  apply (card_le_card inter_subset_right).trans
  rw [Nat.card_Ico,Nat.add_sub_cancel_left]
  exact hn.le

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def eoFresh (J U V : Finset ℕ) (k M m Q : ℕ) :=
  emRegular J k M \ (efBefore m U ∪ (J.filter (fun i => ¬eoEnough V Q i)))

lemma eoFresh.sub (J U V : Finset ℕ) (k M m Q : ℕ) : eoFresh J U V k M m Q ⊆ J :=
  sdiff_subset.trans (filter_subset _ _)

lemma eoFresh.mem (h : i ∈ eoFresh J U V k M m Q) :
    i ∈ J ∧ emMean J k M i ∧ i ∉ efBefore m U ∧ eoEnough V Q i := by
  obtain ⟨hl,hr⟩ := mem_sdiff.mp h
  obtain ⟨hj,hm⟩ := mem_filter.mp hl
  obtain ⟨h₁,h₂⟩ := not_or.mp (mt mem_union.mpr hr)
  exact ⟨hj,hm,h₁,Classical.byContradiction fun he => h₂ (mem_filter.mpr ⟨hj,he⟩)⟩

lemma eoFresh.card (J U V : Finset ℕ) (k M m Q : ℕ) :
    J.card ≤ (eoFresh J U V k M m Q).card + (J \ emRegular J k M).card +
      (m*U.card + Q*V.card) := by
  let S := efBefore m U ∪ (J.filter (fun i => ¬eoEnough V Q i))
  have hs : S.card ≤ m*U.card + Q*V.card :=
    (card_union_le _ _).trans (Nat.add_le_add (efBefore.card _ _) (eoEnough.card _ _ _))
  apply le_trans _ (Nat.add_le_add_left hs _)
  apply le_trans _ ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) S.card))
  apply card_le_card
  intro i hi
  by_cases hh : i ∈ S
  · exact mem_union_right _ hh
  by_cases hr : i ∈ emRegular J k M
  · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hr,hh⟩))
  exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hi,hr⟩))

lemma eoLast.close (F : emForest B u v k G K H I f) (hs : S ⊆ I) (h : eoLast I j a)
    (hl : a ∉ ezLong B u v L I f S) :
    emTick B u v (f S) j < emMark B u v f S a + L := by
  have hh : ¬∀ i ∈ I, a < i → emMark B u v f S a + L ≤ emMark B u v f S i :=
    fun he => hl (mem_filter.mpr ⟨h.1,he⟩)
  push Not at hh
  obtain ⟨i,hi,h₁,h₂⟩ := hh
  have hj : j < i := lt_of_not_ge (fun he => h₁.not_ge (h.2.2 i hi he))
  exact (F.after hs hi hj).trans h₂

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoReach (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hh : i ∉ efBefore m (ezLong B u v L I f S)) (hn : n ≤ m) :
    ∃ j ∈ I, i+n ≤ j ∧ emMark B u v f S j ≤ emMark B u v f S i + n*L := by
  induction n with
  | zero => exact ⟨i,hi,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨j,hj,h₁,h₂⟩ := ih (by omega)
    rw [Nat.succ_mul,←add_assoc _ (n*L) L]
    by_cases h : i+n+1 ≤ j
    · exact ⟨j,hj,by omega,h₂.trans (Nat.le_add_right _ _)⟩
    have hl : j ∉ ezLong B u v L I f S := fun he =>
      hh (efBefore.mem he (by omega) (by omega))
    have hc : ¬∀ a ∈ I, j < a → emMark B u v f S j + L ≤ emMark B u v f S a :=
      fun he => hl (mem_filter.mpr ⟨hj,he⟩)
    push Not at hc
    obtain ⟨a,ha,ha',ht⟩ := hc
    exact ⟨a,ha,by omega,ht.le.trans (Nat.add_le_add_right h₂ _)⟩

lemma eoSeedSlot (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hh : i ∉ efBefore m (ezLong B u v L I f S)) :
    m ≤ eoCount B (emMark B u v f S i) (m*L) (f S) := by
  obtain ⟨j,hj,h₁,h₂⟩ := eoReach F hs hi hh le_rfl
  have ht := (F.order hs).monotoneOn hi hj (by omega : i ≤ j)
  have he := emSlots_split (F.start hs hi) ht B (f S)
  rw [F.count hs hi,F.count hs hj] at he
  apply le_trans _ (card_le_card (emSlots_mono le_rfl h₂ B (f S)))
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

noncomputable def eoTable (B : Finset ℕ) (u v k r L t h : ℕ) (I : Finset ℕ)
    (f : Finset ℕ → ℝ) :=
  eoAfter (emPositions B u v f I (emRegular I k r) ∩ Ico t (t+h)) L

lemma eoTable.size (he : emLocal (emPositions B u v f I (emRegular I k r))
    H (fun h => 2^(C*emWeight h))) (hh : h ≤ H) (L t : ℕ) :
    (eoTable B u v k r L t h I f).card ≤ 2^((C+L)*emWeight h) := by
  apply (eoAfter.card _ _).trans
  rw [add_mul,pow_add,mul_comm (2^(C*_))]
  apply Nat.mul_le_mul _ (he _ _ hh)
  exact Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (emWeight_pos h)))

lemma eoRank (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hh : h ≤ H) (ht : emMark B u v f S i = t)
    (hp : p ∈ emSlots B t (t+h) (f S)) :
    ecOrd (emSlots B u v (f S)) p ∈ Ico i (i+eoCount B t h (f S)) := by
  have h₁ := F.start hs hi
  have h₂ := F.room hs hi
  have he := F.finish hs hi hh
  have hc := F.count hs hi
  rw [ht] at h₁ h₂ he hc
  obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hp).1
  apply mem_Ico.mpr
  rw [eoCount,←he,←hc,←emSlots_ord (v:=v) _ _ h₁ (by omega)]
  exact ⟨emOrd_mono _ hl,ecOrd_strict (emSlots_mono h₁ (by omega) _ _ hp) hu⟩

lemma eoLast.order (F : emForest B u v k G K H I f) (hs : S ⊆ I)
    (hp : p ∈ emSlots B u v (f S))
    (ha : eoLast I (ecOrd (emSlots B u v (f S)) p) a) :
    emMark B u v f S a ≤ p := by
  apply (emMark_tick _ _ _ _ _ _).trans
  by_contra! h
  exact (emTick_order hp (F.valid hs ha.1) h).not_ge ha.2.1

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoTrack (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hh : h ≤ N) (hn : N ≤ H) (ht : emMark B u v f S i = t)
    (hu : ezLong B u v L I f S = U)
    (hp : p ∈ emSlots B t (t+h) (f S))
    (hl : ecOrd (emSlots B u v (f S)) p ∉ eoLoss I U k l N r) :
    p ∈ eoTable B u v k r L t h I f := by
  let j := ecOrd (emSlots B u v (f S)) p
  have hh' := hh.trans hn
  have h₁ := F.start hs hi
  have h₂ := F.room hs hi
  have hk := F.limit hs hi hh'
  rw [ht] at h₁ h₂ hk
  have hp' : p ∈ emSlots B u v (f S) := emSlots_mono h₁ (by omega) _ _ hp
  have hj : i ≤ j ∧ j < i+(emSlots B t (t+h) (f S)).card :=
    mem_Ico.mp (eoRank F hs hi hh' ht hp)
  obtain ⟨a,ha,hia⟩ := eoLast.exists hi hj.1
  have hc := emSlots_length B (f S) t (t+h)
  have he : j < a+N := by omega
  obtain ⟨ha',hU⟩ := eoLoss.out ha (hj.2.trans_le hk) he hl
  have hm := ha.order F hs hp'
  have hu' := ha.close F hs (by rwa [hu])
  unfold j at hu'
  rw [emTick,efPad.get v hp'] at hu'
  apply eoAfter.mem _ hm hu'
  have ht' := (F.order hs).monotoneOn hi ha.1 hia
  rw [ht] at ht'
  exact mem_inter.mpr ⟨emPositions_mem.mpr ⟨S,hs,a,ha',rfl⟩,mem_Ico.mpr
    ⟨ht',hm.trans_lt (mem_Ico.mp (mem_filter.mp hp).1).2⟩⟩

lemma eoOff (F : emForest B u v k G K H I f) (hs : S ⊆ I) (hi : i ∈ I)
    (hh : h ≤ N) (hn : N ≤ H) (ht : emMark B u v f S i = t)
    (hu : ezLong B u v L I f S = U)
    (he : eoEnough (eoLoss I U k l N r) Q i) :
    Q*(emSlots B t (t+h) (f S) \ eoTable B u v k r L t h I f).card ≤
      eoCount B t h (f S) + 1 := by
  apply le_trans _ (Nat.le_succ _)
  apply le_trans _ (he (eoCount B t h (f S)))
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (ecOrd (emSlots B u v (f S)))
  · intro p hp
    obtain ⟨hp,hm⟩ := mem_sdiff.mp hp
    exact mem_inter.mpr ⟨Classical.byContradiction fun hl =>
      hm (eoTrack F hs hi hh hn ht hu hp hl),eoRank F hs hi (hh.trans hn) ht hp⟩
  apply (ecOrd_inj (emSlots B u v (f S))).mono
  have h₁ := F.start hs hi
  have h₂ := F.room hs hi
  rw [ht] at h₁ h₂
  exact show emSlots B t (t+h) (f S) \ _ ⊆ emSlots B u v (f S) from
    sdiff_subset.trans (emSlots_mono h₁ (by omega) _ _)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoDesc (F : emForest B u v k G K H I f) (h : eoSplice I J g)
    (hu : ∀ S ⊆ J, ezLong B u v L I f (g S) = U)
    (hi : i ∈ J) (hc : eoCrown B u v t H M k i J (f ∘ g) X)
    (hx : x ∈ X) :
    ∃ T ⊆ I, f T = x ∧ emMark B u v f T i = t ∧ ezLong B u v L I f T = U := by
  obtain ⟨S,hs,hh,ht⟩ := hc.desc x hx
  exact ⟨g S,h.path _ hs,hh,h.long F hs hi ht,hu _ hs⟩

lemma eoPanel.make (F : emForest B u v k G K H I f)
    (he : emLocal (emPositions B u v f I (emRegular I k r)) H (fun h => 2^(C*emWeight h)))
    (hn : N ≤ H) (hi : i ∈ I) (h₁ : i ∉ efBefore m U)
    (h₂ : eoEnough (eoLoss I U k l N r) Q i)
    {f' : Finset ℕ → ℝ} (hc : eoCrown B u v t H M k i J f' X)
    (hd : ∀ x ∈ X, ∃ T ⊆ I, f T = x ∧ emMark B u v f T i = t ∧ ezLong B u v L I f T = U) :
    eoPanel B t N (C+L) (m*L) M m Q X := by
  refine ⟨hc.live,hc.diameter,?_,?_,fun a ha => hc.mass a (ha.trans hn)⟩
  · intro x ha
    obtain ⟨T,ht,rfl,ht',hu⟩ := hd x ha
    rw [←ht']
    exact eoSeedSlot (L:=L) F ht hi (by rwa [hu])
  intro a ha
  refine ⟨_,eoTable.size he (ha.trans hn) L t,?_⟩
  intro x hb
  obtain ⟨T,ht,rfl,ht',hu⟩ := hd x hb
  exact eoOff F ht hi ha hn ht' hu h₂

lemma eoInsert (F : emForest B u v k G K H I f) (h : eoSplice I J g)
    (hu : ∀ S ⊆ J, ezLong B u v L I f (g S) = U)
    (he : emLocal (emPositions B u v f I (emRegular I k r)) H (fun h => 2^(C*emWeight h)))
    (hn : N ≤ H) (hw : eoCrowns B) (hm : 1 ≤ M)
    (hi : i ∈ eoFresh J U (eoLoss I U k l N r) k M m Q) (hs : S ⊆ J) :
    ∃ X : Finset ℝ, eoPanel B (emMark B u v (f ∘ g) S i) N (C+L) (m*L) M m Q X := by
  obtain ⟨hj,hM,h₁,h₂⟩ := eoFresh.mem hi
  obtain ⟨X,hx⟩ := hw (h.forest F) hs hj hm hM
  exact ⟨X,eoPanel.make F he hn (h.sub hj) h₁ h₂ hx (fun _ ha => eoDesc F h hu hj hx ha)⟩

lemma eoCluster_bound (F : emForest B u v k G K H I f) (h : eoSplice I J g)
    (hu : ∀ S ⊆ J, ezLong B u v L I f (g S) = U)
    (he : emLocal (emPositions B u v f I (emRegular I k r)) H (fun h => 2^(C*emWeight h)))
    (hn : N ≤ H) (hw : eoCrowns B) (hm : 1 ≤ M)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H)
    (hc : emCharges B (emHorizon B K) A R) (hb : ezAdmits B u v k P D I f)
    (hj : 1 ≤ w) (hI : eoInterval B (C+L) (m*L) M m Q w) (hR : R+w ≤ N) (l : ℕ) :
    A*(eoFresh J U (eoLoss I U k l N r) k M m Q).card ≤ (6*P+A*(4*D+2))*w := by
  apply ezSelect.upper (h.forest F) (eoFresh.sub _ _ _ _ _ _ _) hr hG hH hc
    (h.admits hb) hj
  intro S hs i hi j hj hij
  obtain ⟨X,hx⟩ := eoInsert F h hu he hn hw hm hi hs
  obtain ⟨Y,hy⟩ := eoInsert F h hu he hn hw hm hj hs
  by_contra! h'
  exact hI _ _ _ _ _ h'.2 (h'.1.le.trans (Nat.add_le_add_left hR _)) hx hy

end

end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def eoRate (d n m Q l : ℕ) := d+4*n*(m+Q*l)
def eoRareSlope (n Q l : ℕ) := 4*n*Q*l
noncomputable def eoCut (I J U : Finset ℕ) (k l h n m Q : ℕ) :=
  eoFresh J U (eoLoss I U k l h (eoRareSlope n Q l)) k (4*n) m Q

lemma eoRareScale (hi : I ⊆ range k) (hu : eoRate d n m Q l*U.card ≤ I.card)
    (hw : 4*n*Q*(eoWindow I k l h).card ≤ k) (J : Finset ℕ) :
    n*J.card ≤ n*(eoCut I J U k l h n m Q).card + k := by
  let r := eoRareSlope n Q l
  let V := eoLoss I U k l h r
  have ha := emMean_control I k r
  have hb := emMean_control J k (4*n)
  have hc := eoFresh.card J U V k (4*n) m Q
  have hd : V.card ≤ (eoWindow I k l h).card + l*(U.card + (I \ emRegular I k r).card) :=
    eoLoss.card _ _ _ _ _ _
  have he : 4*n*(m+Q*l)*U.card ≤ k :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ d)).trans
      (hu.trans ((card_le_card hi).trans (card_range _).le))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  change 4*(n*J.card) ≤ 4*(n*(eoFresh J U V k (4*n) m Q).card + k)
  change 4*n*Q*l*(I \ emRegular I k r).card ≤ k at ha
  linarith only [ha,hb,Nat.mul_le_mul_left (4*n) hc,Nat.mul_le_mul_left (4*n*Q) hd,he,hw]

lemma eoCut.bound (hi : I ⊆ range k) (hu : eoRate d (N*d) m Q l*U.card ≤ I.card)
    (hw : 4*(N*d)*Q*(eoWindow I k l h).card ≤ k)
    (hj : I.card ≤ d*J.card) (hw' : 1 ≤ w)
    (hp : (6*(N*d)*w)*(eoCut I J U k l h (N*d) m Q).card ≤
      (6*P+(6*(N*d)*w)*(4*D+2))*w) :
    N*I.card ≤ k+P+(N*d)*w*(4*D+2) := by
  have hc : N*I.card ≤ N*d*J.card := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hj
  have he := hc.trans (eoRareScale hi hu hw J)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 6) hw')
  linarith only [Nat.mul_le_mul_left (6*w) he,hp]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoBudget.debit (hi : 1 ≤ i) (h : i*j ≤ 2*R*m)
    (ht : 12*R*N*m ≤ i*(6*P+12*R*N*(4*D+2))) :
    N*j ≤ P+2*R*N*(4*D+2) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 6) hi)
  linarith only [Nat.mul_le_mul_left (6*N) h,ht]

lemma eoBudget.upper (ha : A ≤ 2*n*H) (D : ℕ) :
    A*(4*D+2) ≤ 8*n*(H+1)*(D+1) := by
  apply (Nat.mul_le_mul_right _ ha).trans
  linarith only [Nat.zero_le (n*H),Nat.zero_le (n*D),Nat.zero_le n]

lemma eoBudget.small (hd : 1 ≤ d) (hi : i < 8) (H D N : ℕ) :
    N*i ≤ 8*(N*d)*(H+1)*(D+1) := by
  have hh : N*i ≤ 8*(N*d) := by
    rw [mul_comm]
    exact Nat.mul_le_mul hi.le (Nat.le_mul_of_pos_right _ hd)
  exact hh.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos H)).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos D)))

lemma eoBudget.split (F : emForest B u v k G K H I f)
    (hr : ∀ b ∈ B, 2 ≤ b) (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H)
    (hc : emCharges B (emHorizon B K) (12*R*N) L) (hb : ezAdmits B u v k P D I f)
    (hd : 1 ≤ d) (hp : eoPrune d) (hR : d ≤ R) (hR' : R ≤ H) :
    N*I.card ≤ k+P+8*(N*d)*(H+1)*(D+1) ∨
    ∃ J U : Finset ℕ, ∃ g : Finset ℕ → Finset ℕ, eoSplice I J g ∧
      I.card ≤ d*J.card ∧ R*U.card ≤ I.card ∧
      ∀ S ⊆ J, ezLong B u v L I f (g S) = U := by
  by_cases hi : I.card < 8
  · exact Or.inl ((eoBudget.small hd hi H D N).trans (Nat.le_add_left _ _))
  let p := ezLong B u v L I f
  by_cases hh : 2*R*(∑ S ∈ I.powerset, (p S).card) ≤ I.powerset.card*I.card
  · obtain ⟨J,U,g,hg,hj,_,hu,hp'⟩ :=
      hp R hR I (by omega) p (fun _ _ => filter_subset _ _) hh
    exact Or.inr ⟨J,U,g,hg,hj,hu,hp'⟩
  have he := eoBudget.debit (card_pos.mpr I.powerset_nonempty)
    (le_of_not_ge hh) (eoLong_total F hr hG hH hc hb)
  have ha : 2*R*N ≤ 2*(N*d)*H := by
    rw [mul_comm _ N,mul_left_comm,mul_comm 2 (N*d),mul_assoc]
    linarith only [Nat.mul_le_mul hR' (Nat.le_mul_of_pos_right N hd)]
  exact Or.inl (he.trans (Nat.add_le_add (Nat.le_add_left _ _) (eoBudget.upper ha _)))

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

def eoTables (B : Finset ℕ) (G K r C : ℕ) :=
  ∀ {u v k H : ℕ} {I : Finset ℕ} {f : Finset ℕ → ℝ},
    emForest B u v k G K H I f → emHorizon B K ≤ H →
      emLocal (emPositions B u v f I (emRegular I k r)) H (fun h => 2^(C*emWeight h))

def eoLevel (B : Finset ℕ) (G K d N m Q l h : ℕ) :=
  ∃ C L w R : ℕ, 1 ≤ w ∧ eoRate d (N*d) m Q l ≤ h ∧ R+w ≤ h ∧
    eoTables B G K (eoRareSlope (N*d) Q l) C ∧
    emCharges B (emHorizon B K) (12*eoRate d (N*d) m Q l*N) L ∧
    eoInterval B (C+L) (m*L) (4*(N*d)) m Q w ∧
    emCharges B (emHorizon B K) (6*(N*d)*w) R

lemma eoLevel.exists (hl : ecLaw B a b D) (hP : emPhase1 B p) (hQ : emPhase2 B)
    (hG : emReadyRate B p ≤ G) (K d N m Q : ℕ)
    (ht : ∀ C L : ℕ, ∃ w : ℕ, 1 ≤ w ∧ eoInterval B C L (4*(N*d)) m Q w) (l : ℕ) :
    ∃ h : ℕ, eoLevel B G K d N m Q l h := by
  obtain ⟨j,_,hj⟩ := emTests_law hl (emHorizon B K)
  obtain ⟨C,hC⟩ := emPhase2.positions hP hQ hl.radix K (eoRareSlope (N*d) Q l)
  obtain ⟨L,_,hL⟩ := emCharges_exists hj hl.radix (12*eoRate d (N*d) m Q l*N)
  obtain ⟨w,hw,hI⟩ := ht (C+L) (m*L)
  obtain ⟨R,_,hR⟩ := emCharges_exists hj hl.radix (6*(N*d)*w)
  exact ⟨max (eoRate d (N*d) m Q l) (R+w),C,L,w,R,hw,le_max_left _ _,le_max_right _ _,
    fun F h => hC F hG h,hL,hI,hR⟩

lemma eoLevel.bound (hc : eoLevel B G K d N m Q l h) (hr : ∀ b ∈ B, 2 ≤ b)
    (hG : emLag B+1 ≤ G) (hH : emHorizon B K ≤ H) (hw : eoCrowns B)
    (hd : 1 ≤ d) (hp : eoPrune d) (hN : 1 ≤ N) (hh : h ≤ H)
    (F : emForest B u v k G K H I f) (hb : ezAdmits B u v k P D I f)
    (he : 4*(N*d)*Q*(eoWindow I k l h).card ≤ k) :
    N*I.card ≤ k+P+8*(N*d)*(H+1)*(D+1) := by
  obtain ⟨C,L,w,R,hj,h₁,h₂,hT,hc,hI,hR⟩ := hc
  have ha : d ≤ eoRate d (N*d) m Q l := Nat.le_add_right _ _
  rcases eoBudget.split F hr hG hH hc hb hd hp ha (h₁.trans hh) with
    hu|⟨J,U,g,hg,hj',hu,hz⟩
  · exact hu
  have hm : 1 ≤ 4*(N*d) := Nat.mul_pos (by decide) (Nat.mul_pos hN hd)
  have hy := eoCluster_bound F hg hz (hT F hH) hh hw hm hr hG hH hR hb hj hI h₂ l
  have hi := eoCut.bound F.range hu he hj' hj hy
  have he' : (N*d)*w ≤ 2*(N*d)*H :=
    Nat.mul_le_mul (by omega) (by omega)
  exact hi.trans (Nat.add_le_add_left (eoBudget.upper he' D) _)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β : Type} {S T U V W I J B : Finset ℕ} {X Y Z : Finset ℝ}
    {a b d h i j k l m n p q r s t u v w A C D E G H K L M N P Q R : ℕ}
    {x y z ε : ℝ} {f : Finset ℕ → ℝ} {g : Finset ℕ → Finset ℕ}

lemma eoRare.proof (hl : ecLaw B a b D) (hP : emPhase1 B p) (hQ : emPhase2 B)
    (hw : eoCrowns B) : eoRare B := by
  let G := emReadyRate B p
  have hG : emLag B+1 ≤ G := emReadyRate_big B p
  refine ⟨G,by omega,?_⟩
  intro K N hN
  obtain ⟨d,hd,hp⟩ := eoPrune.exists
  have hm : 1 ≤ 4*(N*d) := Nat.mul_pos (by decide) (Nat.mul_pos hN hd)
  obtain ⟨Q,m,_,_,ht⟩ := eoSieve.exists hl _ hm
  choose T hT using eoLevel.exists hl hP hQ (show emReadyRate B p ≤ G from le_rfl)
    K d N m Q ht
  obtain ⟨h,hh⟩ := eoWindow.exists T (4*(N*d)*Q)
  let H := max h (emHorizon B K)
  refine ⟨H,8*(N*d)*(H+1),?_⟩
  intro u v k P Δ I f F hb
  obtain ⟨l,_,hl',he⟩ := hh I k
  exact (hT l).bound hl.radix hG (le_max_right _ _) hw hd hp hN
    (hl'.trans (le_max_left _ _)) F hb he

lemma eo_prices {B : Finset ℕ} {p : ℕ → ℕ → ℝ} (hb : epfModel B p) : ejPrices B := by
  obtain ⟨a,b,C,hl⟩ := ecLaw.of_model hb
  obtain ⟨⟨g,_,hg⟩,hp⟩ := esp_phases hb
  have hr := eoRare.proof hl hg hp (efc_crowns hb)
  exact eup_prices hb (esb_books hb) (esu_thin hb) (efm_menus hb)
    (efn_transfer hb) (efy_sparse hr)

end
end

section EPAstraConclusion
open Finset Filter
open scoped Pointwise

theorem ep_all_powers (k : ℕ) (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d)
    (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hg : D.gcd id = 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k :=
  ep_suffices_prices eo_prices k D hd hs hg

end EPAstraConclusion
