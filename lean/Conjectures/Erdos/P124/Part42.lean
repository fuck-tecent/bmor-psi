import Conjectures.Erdos.P124.Part41
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

structure ecPool (B : Finset ℕ) (u v A : ℕ) (S : Finset ℕ) (σ : ℕ → ℝ) : Prop where
  start : u ≤ A
  left : ∀ t ∈ S, A ≤ t
  event : ∀ t ∈ S, t ∈ epfSupport B u v (σ t)
  quiet : ∀ t ∈ S, ecQuiet (epfSupport B u v (σ t)) A t
  same : ∀ t ∈ S, ∀ s ∈ S, ecLink B u A (σ t) (σ s)

lemma ecPool.right (hp : ecPool B u v A S σ) (ht : t ∈ S) : t < v :=
  (mem_Ico.mp (mem_filter.mp (hp.event _ ht)).1).2

lemma ecPool.link (hp : ecPool B u v A S σ) (ht : t ∈ S) (hs : s ∈ S)
    (h : t ≤ s) : ecLink B u t (σ t) (σ s) :=
  ecQuiet.link (hp.same _ ht _ hs) hp.start (hp.right ht).le
    (hp.quiet _ ht) ((hp.quiet _ hs).mono le_rfl h)

lemma ecPool.room (hp : ecPool B u v A S σ) (ht : t ∈ S) (h : A+w ≤ t) :
    ecRoom (epfSupport B u v (σ t)) t w := by
  intro i hi hi'
  have := mt (hp.quiet _ ht _ hi) hi'.not_ge
  omega

lemma ecPool.band (hl : ecLaw B a b C) (hp : ecPool B u v A S σ) (hr : r ∈ S)
    (hy : Y ⊆ S) (hm : ∀ t ∈ Y, A+2^q ≤ t) (hn : ∀ t ∈ Y, t+2^q ≤ r)
    (hk : ∀ t ∈ Y, t+C ≤ r) (hd : ∀ t ∈ Y, ∀ s ∈ Y, s-t < 2^q) :
    ecBand a b C Y (fun t => epfSupport B u v (σ t)) r q := by
  refine ⟨fun _ ht => hp.room (hy ht) (hm _ ht),hn,hd,?_⟩
  intro t ht
  have hc := hk t ht
  have hv := hp.right hr
  have hh := hp.left _ (hy ht)
  refine hl.burst (hp.link (hy ht) hr (by omega)) (hp.event _ (hy ht))
    ((hp.quiet _ hr).mono hh hc) (by omega) hv.le ?_
  intro i hi hi' h
  rcases mem_union.mp hi with h1|h1
  · exact h1
  exact False.elim (h.not_ge (hp.quiet _ hr _ h1 (hh.trans hi')))

lemma ecPaid_between (hr : ecRoom S t (2^n))
    (h : ¬∃ j, l ≤ j ∧ j < n ∧ ecPaid S t j) :
    ecQuiet S (t+2^l) (t+2^n) := by
  apply ecAnn_between
  rintro ⟨j,hj,hj',hh⟩
  exact h ⟨j,hj,hj',ecRoom_mono hr (Nat.pow_le_pow_right (by decide) hj'.le),hh⟩

lemma ecQuiet.ann (h : ecQuiet S (t+2^l) (t+2^n))
    (hl : l ≤ j) (hn : j < n) : ¬ecAnn S t j := by
  rintro ⟨w,hw,h1,h2⟩
  have h3 := h _ hw ((Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hl) _).trans h1)
  have h4 : 2*2^j ≤ 2^n := by
    rw [←pow_succ']
    exact Nat.pow_le_pow_right (by decide) hn
  omega

lemma ecQuiet.shift (h : ecQuiet S (r+2^l) (r+2^n))
    (hf : ecQuiet S A r) (ha : A ≤ s) (hs : s ≤ r)
    (hh : ¬∃ j, l ≤ j ∧ j < n ∧ ecAnn {r} s j) :
    ecQuiet S (s+2^(l+1)) (s+2^n) := by
  intro i hi hi'
  have h1 := hf i hi (ha.trans ((Nat.le_add_right _ _).trans hi'))
  rw [pow_succ'] at hi'
  by_cases h2 : r < s+2^l
  · have := h i hi (by omega)
    omega
  have := ecAnn_between hh r (mem_singleton_self _) (by omega)
  omega

lemma ecQuiet.union (h1 : ecQuiet S t w) (h2 : ecQuiet U t w) :
    ecQuiet (S ∪ U) t w := by
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact h1 _ h
  exact h2 _ h

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

def ecDirect (B : Finset ℕ) (u v t s r : ℕ) (σ : ℕ → ℝ) (i : ℕ) :=
  ecPrivate B u v (σ t) t i ∨ ecPaid (epfSupport B u v (σ s)) s i ∨
    ecPaid (epfSupport B u v (σ r)) r i ∨ ecAnn {r} s i

lemma ecTriple (hl : ecLaw B a b C) (hf : ecFallback a b C K)
    (hp : ecPool B u v A S σ) (ht : t ∈ S) (hs : s ∈ S) (hr : r ∈ S)
    (hts : t < s) (hsr : s+C ≤ r)
    (he : n = l+1+evCost K H) (h1 : n ≤ 2*(l+1)+2)
    (h2 : 2^(2*n+2) ≤ s-t) (h3 : s-t ≤ 2^(l+1+H)) (h4 : s+2^n ≤ v) :
    ∃ j, l ≤ j ∧ j < n ∧ ecDirect B u v t s r σ j := by
  by_contra h
  have h5 : 2^n ≤ s-t :=
    le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h2
  have h6 := hp.left _ ht
  have h7 := hp.right hr
  have h8 := hl.pos
  have hd (j) (hj : l ≤ j) (hj' : j < n) :
      ¬ecDirect B u v t s r σ j := fun hh => h ⟨j,hj,hj',hh⟩
  have h9 : ecQuiet (epfSupport B u v (σ s)) (s+2^l) (s+2^n) := by
    apply ecPaid_between (hp.room hs (by omega))
    rintro ⟨j,hj,hj',hh⟩
    exact hd j hj hj' (Or.inr (Or.inl hh))
  have h10 : ecQuiet (epfSupport B u v (σ r)) (r+2^l) (r+2^n) := by
    apply ecPaid_between (hp.room hr (by omega))
    rintro ⟨j,hj,hj',hh⟩
    exact hd j hj hj' (Or.inr (Or.inr (Or.inl hh)))
  have h11 := h10.shift (hp.quiet _ hr) (hp.left _ hs) (by omega : s ≤ r)
    (by rintro ⟨j,hj,hj',hh⟩; exact hd j hj hj' (Or.inr (Or.inr (Or.inr hh))))
  have h12 := (h9.mono (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide)
    (Nat.le_succ l)) _) le_rfl).union h11
  have h13 := hl.burst (hp.link hs hr (by omega)) (hp.event _ hs)
    ((hp.quiet _ hr).mono (hp.left _ hs) hsr) (by omega) le_rfl
    (fun i hi _ _ => hi)
  have h14 : ∀ z, ecLink B u (t+1) (σ t) z →
      ¬ecQuiet (epfSupport B u v z) (t+2^(l+1)) (t+2^n) := by
    intro z hz hq
    have hz' := (hz.symm.mono (Nat.le_succ t)).trans (hp.link ht hr (by omega))
    have hz'' := hz.event (Nat.lt_succ_self t) (hp.event _ ht)
    have h15 := hl.burst hz' hz'' ((hp.quiet _ hr).mono h6 (by omega))
      (by omega) le_rfl (fun i hi _ _ => hi)
    have h16 := hq.union ((hp.quiet _ hr).mono (h6.trans (Nat.le_add_right _ _)) (by omega))
    rw [he] at h5 h4
    obtain ⟨j,hj,hj',hh⟩ := hf t s v _ _ _ _ h5 h3 h4 h15 h13
    exact hh.elim (h16.ann hj (by omega)) (h12.ann hj (by omega))
  obtain ⟨j,hj,hj',hh⟩ := ecPrivate.of_must (hp.link ht hs hts.le)
    ((hp.quiet _ hs).mono h6 (show t+2^(2*n+2) ≤ s by omega)) (by omega) h1 h14
  exact hd j (by omega) hj' (Or.inl hh)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

lemma ecAnn_unique (h : ecAnn {r} s i) : i = Nat.log 2 (r-s) := by
  obtain ⟨w,hw,h1,h2⟩ := h
  rw [mem_singleton] at hw
  have hh : 0 < r-s := lt_of_lt_of_le (Nat.two_pow_pos i) (by omega)
  apply le_antisymm (Nat.le_log_of_pow_le (by decide) (by omega))
  apply Nat.le_of_lt_succ
  exact Nat.log_lt_of_lt_pow hh.ne' (by rw [pow_succ']; omega)

lemma ecDirect_count (G : ecParams) (B : Finset ℕ) (u v t s r N n : ℕ)
    (σ : ℕ → ℝ) (hn : n ≤ N) :
    ((range n).filter (ecDirect B u v t s r σ)).card ≤
      ecSecret B u v (σ t) t n +
      (ecLevel G (epfSupport B u v (σ s)) s N +
      (ecLevel G (epfSupport B u v (σ r)) r N + 1)) := by
  have hm (t : ℕ) : ((range n).filter (ecPaid (epfSupport B u v (σ t)) t)).card ≤
      ecLevel G (epfSupport B u v (σ t)) t N :=
    (card_le_card (filter_subset_filter _ (range_mono hn))).trans (Nat.le_add_right _ _)
  have hc : ((range n).filter (ecAnn {r} s)).card ≤ 1 :=
    card_le_one.mpr (fun _ hi _ hj =>
      (ecAnn_unique (mem_filter.mp hi).2).trans (ecAnn_unique (mem_filter.mp hj).2).symm)
  apply le_trans _ (Nat.add_le_add (le_refl _) (Nat.add_le_add (hm s)
    (Nat.add_le_add (hm r) hc)))
  simp only [ecSecret,card_filter,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold ecDirect
  split_ifs <;> first | omega | tauto

lemma ecCount_rate {P : ℕ → Prop} [DecidablePred P]
    (hl : 1 ≤ L) (he : ∀ i, i+L ≤ n → ∃ j, m+i ≤ j ∧ j < m+(i+L) ∧ P j) :
    n ≤ L*(((range (m+n)).filter P).card+1) := by
  let g (i : ℕ) := ((range (m+i)).filter P).card
  have hm : Monotone g := fun _ _ h => card_le_card
    (filter_subset_filter _ (range_mono (Nat.add_le_add_left h _)))
  have hh (i : ℕ) (hi : i+L ≤ n) : g i < g (i+L) := by
    obtain ⟨j,hj,hj',hp⟩ := he i hi
    exact ecCount_lt hp hj hj'
  exact (evRate g hm hl hh).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.sub_le _ _) _))

lemma ecDirect_rate (hl : ecLaw B a b C) (hf : ecFallback a b C K)
    (hp : ecPool B u v A S σ) (ht : t ∈ S) (hs : s ∈ S) (hr : r ∈ S)
    (hts : t < s) (hsr : s+C ≤ r) (hn : 1 ≤ n)
    (h1 : 2^(128*n) ≤ s-t) (h2 : s-t ≤ 2^(128*n+128)) (h3 : s+2^(3*n) ≤ v) :
    n ≤ (1+evCost K (128*n+128))*
      (((range (2*n+n)).filter (ecDirect B u v t s r σ)).card+1) := by
  apply ecCount_rate (by omega)
  intro i hi
  refine ecTriple (H:=128*n+128) hl hf hp ht hs hr hts hsr (by omega) (by omega)
    (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1)
    (h2.trans (Nat.pow_le_pow_right (by decide) (by omega))) ?_
  exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) _).trans h3

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

def ecDepth (v t : ℕ) := Nat.log 2 (Nat.log 2 (v-t)+1)

lemma ecDepth_anti (v : ℕ) : Antitone (ecDepth v) :=
  fun _ _ h => Nat.log_mono_right (Nat.add_le_add_right
    (Nat.log_mono_right (Nat.sub_le_sub_left h _)) _)

lemma ecDepth_room (hs : s < v) (hd : ecDepth v t = ecDepth v s) (h : 2^(128*n) ≤ s-t) :
    s+2^(3*n) ≤ v := by
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.log 2 (v-t)+1)
  have h2 := Nat.pow_log_le_self 2 (show Nat.log 2 (v-s)+1 ≠ 0 by omega)
  unfold ecDepth at hd
  rw [hd,pow_succ'] at h1
  have h3 := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^(128*n) ≤ v-t from h.trans (Nat.sub_le_sub_right hs.le _))
  have h4 : 3*n ≤ Nat.log 2 (v-s) := by omega
  have h5 := (Nat.pow_le_pow_right (by decide : 0 < 2) h4).trans
    (Nat.pow_log_le_self _ (by omega))
  omega

def ecQuota (K p : ℕ) := 1200000*(K+5)^2*(p+1)^2+128

lemma ecQuota_bound (hn : 1 ≤ n)
    (h : n ≤ (1+evCost K (128*n+128))*(3*p+2)) :
    128*n+128 ≤ ecQuota K p := by
  let L := Nat.log 2 (128*n+128+2)+1
  have h1 : 1+evCost K (128*n+128) ≤ (K+5)*L := by
    unfold evCost L
    nlinarith
  have h2 : L^2 ≤ 1032*n :=
    (evLog_square (n:=128*n+128+2) (by omega)).trans (by omega)
  have h3 := h.trans (Nat.mul_le_mul h1 (show 3*p+2 ≤ 3*(p+1) by omega))
  have h4 : n*n ≤ (9288*(K+5)^2*(p+1)^2)*n := by
    apply (Nat.mul_le_mul h3 h3).trans
    linarith only [Nat.mul_le_mul_left ((K+5)^2*(3*(p+1))^2) h2]
  have h5 := Nat.le_of_mul_le_mul_right h4 hn
  unfold ecQuota
  linarith only [h5,Nat.zero_le n]

lemma ecSpan_test (hl : ecLaw B a b C) (hf : ecFallback a b C K)
    (hp : ecPool B u v A S σ) (ht : t ∈ S) (hs : s ∈ S) (hr : r ∈ S)
    (hts : t < s) (hsr : s+C ≤ r) (hd : ecDepth v t = ecDepth v s)
    (hn : 3*(Nat.log 2 (s-t)/128) ≤ m) (hN : v ≤ N)
    (h1 : ecSecret B u v (σ t) t m ≤ p)
    (h2 : ecLevel G (epfSupport B u v (σ s)) s N ≤ p)
    (h3 : ecLevel G (epfSupport B u v (σ r)) r N ≤ p) :
    s-t < 2^(ecQuota K p) := by
  let n := Nat.log 2 (s-t)/128
  have hh : Nat.log 2 (s-t) < 128*n+128 := by dsimp [n]; omega
  have h4 : 2^(128*n) ≤ s-t := (Nat.pow_le_pow_right (by decide)
    (show 128*n ≤ Nat.log 2 (s-t) by dsimp [n]; omega)).trans (Nat.pow_log_le_self _ (by omega))
  have h5 : s-t < 2^(128*n+128) := (Nat.lt_pow_succ_log_self (by decide) _).trans_le
    (Nat.pow_le_pow_right (by decide) hh)
  apply h5.trans_le
  apply Nat.pow_le_pow_right (by decide)
  by_cases hn' : 1 ≤ n
  · have h6 := ecDepth_room (hp.right hs) hd h4
    have h7 := ecDirect_rate hl hf hp ht hs hr hts hsr hn' h4 h5.le h6
    have h8 : 2*n+n ≤ N := by
      have := Nat.lt_two_pow_self (n:=3*n)
      omega
    have h9 := ecDirect_count G B u v t s r N (2*n+n) σ h8
    have h10 : ecSecret B u v (σ t) t (2*n+n) ≤ p :=
      le_trans (card_le_card (filter_subset_filter _ (range_mono (by omega)))) h1
    exact ecQuota_bound hn' (h7.trans (Nat.mul_le_mul_left _ (by omega)))
  unfold ecQuota
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

def ecSide (A r L t : ℕ) : ℕ × Bool :=
  (min L (Nat.log 2 (min (t-A) (r-t))),decide (t-A ≤ r-t))

lemma ecSide_lower (ht : A < t) (hr : t < r) :
    A+2^(ecSide A r L t).1 ≤ t ∧ t+2^(ecSide A r L t).1 ≤ r := by
  let z := min (t-A) (r-t)
  have he : 2^(ecSide A r L t).1 ≤ z :=
    (Nat.pow_le_pow_right (by decide)
      (min_le_right L (Nat.log 2 z))).trans (Nat.pow_log_le_self _ (by unfold z; omega))
  unfold z at he
  omega

lemma ecSide_upper (ht : A < t) (hr : t < r) (hs : A < s) (hr' : s < r)
    (he : ecSide A r L t = ecSide A r L s) (hd : s-t < 2^L) :
    s-t < 2^(ecSide A r L t).1 := by
  let i := (ecSide A r L t).1
  have ht' := ecSide_lower (L:=L) ht hr
  have hs' := ecSide_lower (L:=L) hs hr'
  rw [←he] at hs'
  have h1 (z : ℕ) (hz : ecSide A r L z = ecSide A r L t) (hi : i ≠ L) :
      min (z-A) (r-z) < 2*2^i := by
    have h2 : min L (Nat.log 2 (min (z-A) (r-z))) = i := congrArg Prod.fst hz
    have h3 : i = Nat.log 2 (min (z-A) (r-z)) := by omega
    rw [h3,←pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) _
  change s-t < 2^i
  by_cases hi : i = L
  · rwa [hi]
  have h2 := h1 _ rfl hi
  have h3 := h1 _ he.symm hi
  have h4 : t-A ≤ r-t ↔ s-A ≤ r-s := by
    simpa [ecSide] using congrArg Prod.snd he
  change A+2^i ≤ t ∧ t+2^i ≤ r at ht'
  change A+2^i ≤ s ∧ s+2^i ≤ r at hs'
  have := Nat.two_pow_pos i
  omega

lemma ecCard_groups {ι : Type} [DecidableEq ι] {g : ℕ → ι} {T : Finset ι}
    {M A : ℝ} (hf : ∀ t ∈ S, g t ∈ T)
    (hh : ∀ i ∈ T, ((S.filter (fun t => g t = i)).card:ℝ)*M ≤ A) :
    (S.card:ℝ)*M ≤ T.card*A := by
  rw [←nsmul_eq_mul,←sum_const,←sum_fiberwise_of_maps_to hf,←nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i hi
  simpa only [sum_const,nsmul_eq_mul] using hh i hi

lemma ecCard_sum {P : ℕ → Prop} [DecidablePred P]
    {M A D : ℝ} (h1 : ((S.filter P).card:ℝ)*M ≤ A)
    (h2 : ((S.filter (fun t => ¬P t)).card:ℝ)*M ≤ D) :
    (S.card:ℝ)*M ≤ A+D := by
  have hh := add_le_add h1 h2
  rw [←add_mul,←Nat.cast_add,card_filter_add_card_filter_not] at hh
  exact hh

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

lemma ecSide_band (hl : ecLaw B a b C) (hp : ecPool B u v A S σ)
    (hr : r ∈ S) (hy : Y ⊆ S) (hn : ∀ t ∈ Y, A < t ∧ t+C ≤ r)
    (hd : ∀ t ∈ Y, ∀ s ∈ Y, s-t < 2^L)
    (i : ℕ × Bool) :
    ecBand a b C (Y.filter (fun t => ecSide A r L t = i))
      (fun t => epfSupport B u v (σ t)) r i.1 := by
  have hc := hl.pos
  have hh (t) (ht : t ∈ Y) : t < r := by have := hn _ ht; omega
  apply hp.band hl hr ((filter_subset _ _).trans hy)
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    rw [←he]
    exact (ecSide_lower (hn _ ht).1 (hh _ ht)).1
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    rw [←he]
    exact (ecSide_lower (hn _ ht).1 (hh _ ht)).2
  · exact fun _ ht => (hn _ (mem_filter.mp ht).1).2
  intro t ht s hs
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  obtain ⟨hs,hf⟩ := mem_filter.mp hs
  rw [←he]
  exact ecSide_upper (hn _ ht).1 (hh _ ht) (hn _ hs).1 (hh _ hs)
    (he.trans hf.symm) (hd _ ht _ hs)

lemma ecSide_sum (hl : ecLaw B a b C) (hb : ecBandBound a b C G δ M₀ Λ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hp : ecPool B u v A S σ)
    (hr : r ∈ S) (hy : Y ⊆ S) (hn : ∀ t ∈ Y, A < t ∧ t+C ≤ r)
    (hd : ∀ t ∈ Y, ∀ s ∈ Y, s-t < 2^L)
    (hz : ∀ t ∈ Y, ecLevel G (epfSupport B u v (σ t)) t (Λ v) ≤ p) :
    (Y.card:ℝ)*δ^(3*p) ≤ ((L:ℝ)+1)*2*M₀ := by
  let V := range (L+1) ×ˢ (univ : Finset Bool)
  have he : (V.card:ℝ) = ((L:ℝ)+1)*2 := by simp [V]
  rw [←he]
  apply ecCard_groups (g:=ecSide A r L)
  · intro t _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)),mem_univ _⟩
  intro i _
  apply le_trans _ (hb v r i.1 (hp.right hr).le _ _ (ecSide_band hl hp hr hy hn hd i))
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum (fun t ht => pow_le_pow_of_le_one hδ.le hδ'
    (Nat.mul_le_mul_left _ (hz _ (mem_filter.mp ht).1)))

lemma ecSlice_count (hl : ecLaw B a b C) (hb : ecBandBound a b C G δ M₀ Λ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hp : ecPool B u v A S σ)
    (hr : r ∈ S) (hr' : ∀ t ∈ S, t ≤ r)
    (hd : ∀ t ∈ S, ∀ s ∈ S, t < s → s+C ≤ r → s-t < 2^L)
    (hz : ∀ t ∈ S, ecLevel G (epfSupport B u v (σ t)) t (Λ v) ≤ p) :
    (S.card:ℝ)*δ^(3*p) ≤ ((L:ℝ)+1)*2*M₀ + (C+2) := by
  let P (t : ℕ) := A < t ∧ t+C ≤ r
  apply ecCard_sum (P:=P)
  · apply ecSide_sum hl hb hδ hδ' hp hr (filter_subset _ _) (fun t ht => (mem_filter.mp ht).2)
      _ (fun t ht => hz _ (mem_filter.mp ht).1)
    intro t ht s hs
    rcases lt_or_ge t s with h|h
    · exact hd _ (mem_filter.mp ht).1 _ (mem_filter.mp hs).1 h (mem_filter.mp hs).2.2
    rw [Nat.sub_eq_zero_of_le h]
    exact Nat.two_pow_pos _
  apply le_trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ.le hδ'))
  have h : S.filter (fun t => ¬P t) ⊆ insert A (Icc (r-C) r) := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_filter.mp ht
    have := hp.left _ ht
    have := hr' _ ht
    simp only [mem_insert,mem_Icc]
    unfold P at hn
    omega
  have hh := (card_le_card h).trans (card_insert_le _ _)
  rw [Nat.card_Icc] at hh
  exact_mod_cast (show (S.filter (fun t => ¬P t)).card ≤ C+2 by omega)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

lemma ecPool.subset (hp : ecPool B u v A S σ) (hy : Y ⊆ S) : ecPool B u v A Y σ :=
  ⟨hp.start,fun _ ht => hp.left _ (hy ht), fun _ ht => hp.event _ (hy ht),
    fun _ ht => hp.quiet _ (hy ht),fun _ ht _ hs => hp.same _ (hy ht) _ (hy hs)⟩

noncomputable def ecNodeCost (G : ecParams) (B : Finset ℕ) (u v A N t m : ℕ) (x : ℝ) :=
  ecSecret B u v x t m + ecLevel G (epfSupport B u v x) t N +
    (ecDepth v A - ecDepth v t)

def ecReach (C K v p : ℕ) (S : Finset ℕ) (μ : ℕ → ℕ) : Prop :=
  ∀ t ∈ S, ∀ s ∈ S, ∀ r ∈ S, t < s → s+C ≤ r → ecDepth v t = ecDepth v s →
    2^(ecQuota K p) ≤ s-t → 3*(Nat.log 2 (s-t)/128) ≤ μ t

lemma ecPool_count (hl : ecLaw B a b C) (hf : ecFallback a b C K)
    (hb : ecBandBound a b C G δ M₀ Λ) (hΛ : ∀ t, t ≤ Λ t)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hm : 1 ≤ M₀)
    (hp : ecPool B u v A S σ) (hh : ecReach C K v p S μ)
    (hz : ∀ t ∈ S, ecNodeCost G B u v A (Λ v) t (μ t) (σ t) ≤ p) :
    (S.card:ℝ)*δ^(3*p) ≤ ((p:ℝ)+1)*(((ecQuota K p:ℝ)+1)*2*M₀ + (C+2)) := by
  let f (t : ℕ) := ecDepth v A - ecDepth v t
  have he (t) (ht : t ∈ S) : f t ∈ range (p+1) := by
    apply mem_range.mpr
    have := hz _ ht
    unfold ecNodeCost at this
    unfold f
    omega
  rw [←Nat.cast_one,←Nat.cast_add,←card_range (p+1)]
  apply ecCard_groups he
  intro i hi
  let Y := S.filter (fun t => f t = i)
  have hy : Y ⊆ S := filter_subset _ _
  rcases Y.eq_empty_or_nonempty with h|h
  · rw [show S.filter _ = (∅ : Finset ℕ) from h,card_empty,Nat.cast_zero,zero_mul]
    have := zero_le_one.trans hm
    positivity
  let r := Y.max' h
  have hr : r ∈ Y := Y.max'_mem h
  have hL (t : ℕ) (ht : t ∈ Y) :
      ecLevel G (epfSupport B u v (σ t)) t (Λ v) ≤ p := by
    have := hz _ (hy ht)
    unfold ecNodeCost at this
    omega
  rw [Nat.cast_one]
  apply ecSlice_count hl hb hδ hδ' (hp.subset hy) hr (fun t ht => Y.le_max' _ ht) _ hL
  intro t ht s hs hts hsr
  have hd : ecDepth v t = ecDepth v s := by
    have h1 : f t = i := (mem_filter.mp ht).2
    have h2 : f s = i := (mem_filter.mp hs).2
    have := ecDepth_anti v (hp.left _ (hy ht))
    have := ecDepth_anti v (hp.left _ (hy hs))
    unfold f at h1 h2
    omega
  by_contra! h
  have hn := hh t (hy ht) s (hy hs) r (hy hr) hts hsr hd h
  have hx := hz _ (hy ht)
  unfold ecNodeCost at hx
  exact h.not_gt (ecSpan_test hl hf hp (hy ht) (hy hs) (hy hr) hts hsr hd hn
    (hΛ _) (by omega) (hL _ hs) (hL _ hr))

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

lemma ecQuota_real (K C : ℕ) {M : ℝ} (hm : 1 ≤ M) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ p : ℕ,
      ((p:ℝ)+1)*(((ecQuota K p:ℝ)+1)*2*M + (C+2)) ≤ U*((p:ℝ)+1)^3 := by
  let V := (1200000:ℝ)*(K+5)^2
  have hv : 0 ≤ V := by unfold V; positivity
  have hm' := zero_le_one.trans hm
  refine ⟨(V+129)*2*M+(C+2),by positivity,?_⟩
  intro p
  have he : (ecQuota K p:ℝ) = V*((p:ℝ)+1)^2+128 := by
    unfold ecQuota V
    push_cast
    ring
  rw [he,pow_succ _ 2,mul_comm ((p:ℝ)+1),←mul_assoc _ (((p:ℝ)+1)^2) _]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h1 : (1:ℝ) ≤ ((p:ℝ)+1)^2 := one_le_pow₀ (by simp)
  linarith only [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 258*M+C+2 by positivity)]

lemma ecQuota_power (K C : ℕ) {M : ℝ} (hm : 1 ≤ M)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ p : ℕ,
      (((p:ℝ)+1)*(((ecQuota K p:ℝ)+1)*2*M + (C+2)))*δ^p ≤ U := by
  obtain ⟨V,hv,h⟩ := ecQuota_real K C hm
  obtain ⟨L,hl⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 3 hδ.le hδ').isBoundedUnder_le.bddAbove_range
  have hL : 0 ≤ L := by simpa using hl (Set.mem_range_self 0)
  refine ⟨V*(L/δ),by positivity,?_⟩
  intro p
  apply (mul_le_mul_of_nonneg_right (h p) (pow_nonneg hδ.le _)).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hv
  apply (le_div_iff₀ hδ).mpr
  rw [mul_assoc,←pow_succ,←Nat.cast_add_one]
  exact hl (Set.mem_range_self (p+1))

structure ecGuide (B : Finset ℕ) (C D : ℕ) where
  G : ecParams
  Λ : ℕ → ℕ
  K : ℕ
  L : ℕ
  pos : 1 ≤ L
  bound : ∀ u v A p : ℕ, ∀ S : Finset ℕ, ∀ σ : ℕ → ℝ, ∀ μ : ℕ → ℕ,
    ecPool B u v A S σ → ecReach C K v (D*(p+1)) S μ →
    (∀ t ∈ S, ecNodeCost G B u v A (Λ v) t (μ t) (σ t) ≤ D*(p+1)) →
    S.card ≤ L*2^p

lemma ecGuide.exists (hl : ecLaw B a b C) (hD : 1 ≤ D) :
    Nonempty (ecGuide B C D) := by
  let δ := Real.exp (-(Real.log 2)/(4*D))
  have hδ : 0 < δ := Real.exp_pos _
  have hδ' : δ < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos (by norm_num))) (by positivity))
  have ha := hl.radix _ hl.left
  have hb := hl.radix _ hl.right
  obtain ⟨G,M,Λ,hm,hΛ,hb'⟩ := ecBandBound_exists ha hb hl.independent C hδ hδ'
  obtain ⟨K,_,hf⟩ := ecFallback_exists ha hb hl.independent C
  obtain ⟨U,hu,h⟩ := ecQuota_power K C hm hδ hδ'
  let L := ⌈2*U⌉₊+1
  refine ⟨⟨G,Λ,K,L,Nat.succ_pos _,?_⟩⟩
  intro u v A p S σ μ hp hh hz
  let n := D*(p+1)
  have he : δ^(4*D) = (2:ℝ)⁻¹ := by
    unfold δ
    rw [←Real.exp_nat_mul,show ((4*D:ℕ):ℝ) * (-(Real.log 2)/(4*D)) = -Real.log 2 by
      push_cast; field_simp,Real.exp_neg,Real.exp_log (by norm_num)]
  have hc := ecPool_count hl hf hb' hΛ hδ hδ'.le hm hp hh hz
  have hc' := (mul_le_mul_of_nonneg_right hc (pow_nonneg hδ.le _)).trans (h n)
  change (S.card:ℝ)*δ^(3*n)*δ^n ≤ U at hc'
  rw [mul_assoc,←pow_add,show 3*n+n=4*D*(p+1) by dsimp [n]; ring,
    pow_mul,he,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),pow_succ] at hc'
  have hu' : 2*U ≤ (L:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hu'' := mul_le_mul_of_nonneg_right hu' (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) p)
  exact_mod_cast (show (S.card:ℝ) ≤ L*(2:ℝ)^p by linarith only [hc',hu''])

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

abbrev ecSlip := ℕ × ℕ
abbrev ecScript (k : ℕ) := Fin k → ecSlip

def ecLoad (w : ecScript k) := ∑ i, (w i).1

lemma ecSlip_card {S : Finset ecSlip} (hs : ∀ t ∈ S, t.2 < 2^t.1) (i : ℕ) :
    (S.filter (fun t => t.1 = i)).card ≤ 2^i := by
  rw [←card_range (2^i)]
  apply card_le_card_of_injOn Prod.snd
  · intro t ht
    obtain ⟨ht,he⟩ := mem_filter.mp ht
    exact mem_range.mpr (he ▸ hs _ ht)
  intro t ht u hu h
  exact Prod.ext ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm) h

lemma ecSlip_mass {S : Finset ecSlip} (hs : ∀ t ∈ S, t.2 < 2^t.1)
    (hx : 0 < x) (hy : 0 < y) (he : 2*x + y = 1) :
    ∑ t ∈ S, x^t.1 ≤ y⁻¹ := by
  let L := S.sup Prod.fst + 1
  have hf (t) (ht : t ∈ S) : t.1 ∈ range L :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) ht))
  rw [←sum_fiberwise_of_maps_to hf]
  apply le_trans (b := ∑ i ∈ range L, (2*x)^i)
  · apply sum_le_sum
    intro i _
    rw [mul_pow]
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (ecSlip_card hs i)
    push_cast at hh
    apply le_trans _ (mul_le_mul_of_nonneg_right hh (pow_nonneg hx.le _))
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro t ht
    exact le_of_eq (congrArg (fun n : ℕ => x^n) (mem_filter.mp ht).2)
  rw [←one_div,le_div_iff₀ hy]
  have h := geom_sum_mul (2*x) L
  rw [show y = -(2*x-1) by linarith,mul_neg,h]
  linarith only [pow_nonneg (show 0 ≤ 2*x by positivity) L]

lemma ecScript_mass {V : Finset (ecScript k)} (hv : ∀ w ∈ V, ∀ i, (w i).2 < 2^(w i).1)
    (hx : 0 < x) (hy : 0 < y) (he : 2*x + y = 1) :
    ∑ w ∈ V, x^(ecLoad w) ≤ (y⁻¹)^k := by
  let T (i : Fin k) := V.image (fun w => w i)
  have ht (i : Fin k) (t : ecSlip) (h : t ∈ T i) : t.2 < 2^t.1 := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact hv w hw i
  have hh : V ⊆ Fintype.piFinset T := by
    intro w hw
    exact Fintype.mem_piFinset.mpr (fun i => mem_image_of_mem _ hw)
  have hp := Finset.prod_le_prod₀ (s:=univ) (f:=fun i => ∑ t ∈ T i, x^t.1)
    (g:=fun _ => y⁻¹) (fun _ _ => sum_nonneg fun _ _ => by positivity)
    (fun i _ => ecSlip_mass (ht i) hx hy he)
  rw [prod_univ_sum T (fun _ t => x^t.1),prod_const,card_univ,Fintype.card_fin] at hp
  simp only [prod_pow_eq_pow_sum] at hp
  exact le_trans (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => by positivity)) hp

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

def ecRate (D : ℕ) (ε : ℝ) : Prop :=
  ∀ k n : ℕ, ∀ V : Finset (ecScript k),
    (∀ w ∈ V, ∀ i, (w i).2 < 2^(w i).1) → (∀ w ∈ V, D*ecLoad w ≤ n) →
    (V.card:ℝ) ≤ Real.exp (ε*(k+n))

lemma ecRate_exists {ε : ℝ} (hε : 0 < ε) : ∃ D : ℕ, 1 ≤ D ∧ ecRate D ε := by
  let y := Real.exp (-ε)
  let x := (1-y)/2
  have hy : 0 < y := Real.exp_pos _
  have hx : 0 < x := by
    have hh : y < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    unfold x
    linarith
  obtain ⟨D,hD⟩ := exists_nat_gt (-Real.log x / ε)
  have he : -(Real.log x) ≤ ε*(D+1) := by
    rw [div_lt_iff₀ hε] at hD
    linarith
  refine ⟨D+1,Nat.succ_pos _,?_⟩
  intro k n V hv hz
  have hh := ecScript_mass hv hx hy (by dsimp only [x]; ring)
  have hh' (w) (hw : w ∈ V) : Real.exp (-(ε*n)) ≤ x^ecLoad w := by
    rw [←Real.exp_log (pow_pos hx _),Real.log_pow,Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (ecLoad w))
    have h2 := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (hz _ hw)) hε.le
    push_cast at h2
    linarith only [h1,h2]
  have h := (sum_le_sum hh').trans hh
  rw [sum_const,nsmul_eq_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at h
  dsimp only [y] at h
  rw [Real.exp_neg,inv_inv,←Real.exp_nat_mul,←Real.exp_add] at h
  exact h.trans_eq (by congr 1; ring)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

noncomputable def ecBase (u : ℕ) (S : Finset ℕ) (t : ℕ) :=
  max u ((S.filter (fun j => j < t)).sup Nat.succ)

def ecOrd (S : Finset ℕ) (t : ℕ) := (S.filter (fun j => j < t)).card

lemma ecOrd_lt (ht : t ∈ S) : ecOrd S t < S.card := by
  apply card_lt_card
  refine ⟨filter_subset _ _,?_⟩
  intro h
  exact lt_irrefl _ (mem_filter.mp (h ht)).2

lemma ecOrd_strict (ht : t ∈ S) (h : t < s) : ecOrd S t < ecOrd S s := by
  apply card_lt_card
  refine ⟨?_,?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans h⟩
  intro hs
  exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨ht,h⟩))).2

lemma ecOrd_inj (S : Finset ℕ) : Set.InjOn (ecOrd S) (S : Set ℕ) := by
  intro t ht s hs he
  rcases lt_trichotomy t s with h|h|h
  · exact False.elim ((ecOrd_strict ht h).ne he)
  · exact h
  exact False.elim ((ecOrd_strict hs h).ne he.symm)

lemma ecBase_le (ht : u ≤ t) (S : Finset ℕ) : ecBase u S t ≤ t := by
  apply max_le ht
  exact Finset.sup_le_iff.mpr (fun _ hj => (mem_filter.mp hj).2)

lemma ecBase_ge (u : ℕ) (S : Finset ℕ) (t : ℕ) : u ≤ ecBase u S t := le_max_left _ _

lemma ecBase_quiet (u : ℕ) (S : Finset ℕ) (t : ℕ) : ecQuiet S (ecBase u S t) t := by
  intro j hj hj'
  by_contra! h
  have hh : j+1 ≤ ecBase u S t :=
    le_trans (le_sup (f:=Nat.succ) (mem_filter.mpr ⟨hj,h⟩)) (le_max_right _ _)
  omega

lemma ecBase_congr (h : ∀ i < t, i ∈ S ↔ i ∈ U) :
    ecBase u S t = ecBase u U t ∧ ecOrd S t = ecOrd U t := by
  have hh : S.filter (fun j => j < t) = U.filter (fun j => j < t) := by
    ext j
    rw [mem_filter,mem_filter]
    by_cases hj : j < t
    · simp [hj,h _ hj]
    simp [hj]
  simp only [ecBase,ecOrd,hh,and_self]

lemma ecBase_tail (h : t ≤ s) (hq : ecQuiet S t s) :
    ecBase u S s = ecBase u S t ∧ ecOrd S s = ecOrd S t := by
  have hh : S.filter (fun j => j < s) = S.filter (fun j => j < t) := by
    ext j
    rw [mem_filter,mem_filter]
    exact ⟨fun h1 => ⟨h1.1,lt_of_not_ge (fun h2 => h1.2.not_ge (hq _ h1.1 h2))⟩,
      fun h1 => ⟨h1.1,h1.2.trans_le h⟩⟩
  simp only [ecBase,ecOrd,hh,and_self]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

lemma ecDepth_sum (v : ℕ) (h : ∀ t ∈ S, u ≤ t ∧ t ≤ w) :
    ∑ t ∈ S, (ecDepth v (ecBase u S t) - ecDepth v t) ≤ ecDepth v u - ecDepth v w := by
  induction S using Finset.induction_on_max generalizing w with
  | empty => simp
  | insert t S ht ih =>
    obtain ⟨hu,hw⟩ := h t (mem_insert_self _ _)
    have h₀ : t ∉ S := fun hn => lt_irrefl _ (ht _ hn)
    have h₁ (s) (hs : s ∈ S) : u ≤ s ∧ s ≤ ecBase u S t :=
      ⟨(h s (mem_insert_of_mem hs)).1,(Nat.le_succ s).trans
        ((le_sup (f:=Nat.succ) (mem_filter.mpr ⟨hs,ht _ hs⟩)).trans (le_max_right _ _))⟩
    have h₂ (s) (hs : s ≤ t) : ecBase u (insert t S) s = ecBase u S s := by
      apply (ecBase_congr ?_).1
      intro i hi
      simp only [mem_insert,show i ≠ t by omega,false_or]
    rw [sum_insert h₀,h₂ t le_rfl]
    have h₃ : ∑ s ∈ S, (ecDepth v (ecBase u (insert t S) s) - ecDepth v s) ≤
        ecDepth v u - ecDepth v (ecBase u S t) := by
      apply le_trans _ (ih h₁)
      exact sum_le_sum fun s hs => le_of_eq (by rw [h₂ s (ht s hs).le])
    have := ecDepth_anti v (ecBase_ge u S t)
    have := ecDepth_anti v (ecBase_le hu S)
    have := ecDepth_anti v hw
    omega

lemma ecNode_total (G : ecParams) (B : Finset ℕ) (u v N : ℕ) (x : ℝ) :
    let S := epfSupport B u v x
    ∑ t ∈ S, ecNodeCost G B u v (ecBase u S t) N t v x ≤ 65*S.card+ecDepth v u := by
  intro S
  have hh (t) (ht : t ∈ S) : u ≤ t ∧ t ≤ v := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp (mem_filter.mp ht).1
    exact ⟨h1,h2.le⟩
  simp only [ecNodeCost,sum_add_distrib]
  have h1 := ecSecret_total B u v v x
  have h2 := ecLevel_total G S N
  have h3 := ecDepth_sum v hh
  unfold S at *
  omega

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : ecGuide B C D}

def ecEligible (g : ecGuide B C D) (u v : ℕ) (Q : ℝ → ℕ → ℕ → Prop) : Prop :=
  ∀ A p : ℕ, ∀ S : Finset ℕ, ∀ σ : ℕ → ℝ, ∀ μ : ℕ → ℕ, ecPool B u v A S σ →
    (∀ t ∈ S, Q (σ t) t (μ t) ∧ ecNodeCost g.G B u v A (g.Λ v) t (μ t) (σ t) ≤ D*(p+1)) →
    ecReach C g.K v (D*(p+1)) S μ

lemma ecEligible.all (g : ecGuide B C D) (u v : ℕ) :
    ecEligible g u v (fun _ _ m => m = v) := by
  intro A p S σ μ hp h t ht s hs r _ _ _ _ _
  have h1 := (h t ht).1
  have h2 := hp.right hs
  have h3 := Nat.log_le_self 2 (s-t)
  omega

noncomputable def ecOffers (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop)
    (u v A p : ℕ) (x : ℝ) :=
  (range v).filter (fun t => ∃ y m, A ≤ t ∧ t ∈ epfSupport B u v y ∧
    ecQuiet (epfSupport B u v y) A t ∧ ecLink B u A x y ∧
    Q y t m ∧ ecNodeCost g.G B u v A (g.Λ v) t m y ≤ D*(p+1))

lemma ecOffers.eq (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop) (v p : ℕ)
    (h : ecLink B u A x y) :
    ecOffers g Q u v A p x = ecOffers g Q u v A p y := by
  ext t
  rw [ecOffers,ecOffers,mem_filter,mem_filter]
  constructor
  · rintro ⟨ht,z,m,h1,h2,h3,h4,h5⟩
    exact ⟨ht,z,m,h1,h2,h3,h.symm.trans h4,h5⟩
  rintro ⟨ht,z,m,h1,h2,h3,h4,h5⟩
  exact ⟨ht,z,m,h1,h2,h3,h.trans h4,h5⟩

lemma ecOffers.bound (h : ecEligible g u v Q) (hu : u ≤ A) (p : ℕ) (x : ℝ) :
    (ecOffers g Q u v A p x).card ≤ g.L*2^p := by
  let S := ecOffers g Q u v A p x
  choose! σ μ hσ using (fun t (ht : t ∈ S) => (mem_filter.mp ht).2)
  have hp : ecPool B u v A S σ := by
    refine ⟨hu,fun _ ht => (hσ _ ht).1,fun _ ht => (hσ _ ht).2.1,
      fun _ ht => (hσ _ ht).2.2.1,?_⟩
    intro t ht s hs
    exact (hσ _ ht).2.2.2.1.symm.trans (hσ _ hs).2.2.2.1
  have hh := h A p S σ μ hp (fun t ht => (hσ t ht).2.2.2.2)
  exact g.bound u v A p S σ μ hp hh (fun t ht => (hσ t ht).2.2.2.2.2)

noncomputable def ecLetter (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop)
    (u v t m : ℕ) (x : ℝ) : ecSlip :=
  let A := ecBase u (epfSupport B u v x) t
  let p := ecNodeCost g.G B u v A (g.Λ v) t m x / D
  (p,ecOrd (ecOffers g Q u v A p x) t / g.L)

lemma ecLetter.mem (g : ecGuide B C D) (hD : 1 ≤ D)
    (ht : t ∈ epfSupport B u v x) (hq : Q x t m) :
    t ∈ ecOffers g Q u v (ecBase u (epfSupport B u v x) t) (ecLetter g Q u v t m x).1 x := by
  obtain ⟨hu,hv⟩ := mem_Ico.mp (mem_filter.mp ht).1
  refine mem_filter.mpr ⟨mem_range.mpr hv,x,m,ecBase_le hu _,ht,
    ecBase_quiet _ _ _,ecLink.refl _ _ _ _,hq,?_⟩
  rw [mul_comm D]
  exact ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)).le

lemma ecLetter.valid (h : ecEligible g u v Q) (hD : 1 ≤ D)
    (ht : t ∈ epfSupport B u v x) (hq : Q x t m) :
    (ecLetter g Q u v t m x).2 < 2^(ecLetter g Q u v t m x).1 := by
  apply (Nat.div_lt_iff_lt_mul g.pos).mpr
  rw [mul_comm _ g.L]
  exact (ecOrd_lt (ecLetter.mem g hD ht hq)).trans_le
    (ecOffers.bound h (ecBase_ge _ _ _) _ _)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : ecGuide B C D}

noncomputable def ecRead (V : Finset ℕ) (f : ℕ → ecSlip) (i : ℕ) : ecSlip :=
  if h : i ∈ V.image (ecOrd V) then f (Classical.choose (mem_image.mp h)) else (0,0)

lemma ecRead.event {f : ℕ → ecSlip} (ht : t ∈ V) :
    ecRead V f (ecOrd V t) = f t := by
  have hh : ecOrd V t ∈ V.image (ecOrd V) := mem_image_of_mem _ ht
  rw [ecRead,dite_eq_left hh]
  have hs := Classical.choose_spec (mem_image.mp hh)
  exact congrArg f (ecOrd_inj V hs.1 ht hs.2)

lemma ecRead.valid {f : ℕ → ecSlip} (h : ∀ t ∈ V, (f t).2 < 2^(f t).1) (i : ℕ) :
    (ecRead V f i).2 < 2^(ecRead V f i).1 := by
  unfold ecRead
  split
  next hh => exact h _ (Classical.choose_spec (mem_image.mp hh)).1
  decide

lemma ecRead.sum (hk : V.card ≤ k) (f : ℕ → ecSlip) :
    ecLoad (k:=k) (fun i => ecRead V f i) = ∑ t ∈ V, (f t).1 := by
  have hs : V.image (ecOrd V) ⊆ range k := by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((ecOrd_lt ht).trans_le hk)
  rw [ecLoad,Fin.sum_univ_eq_sum_range (fun i => (ecRead V f i).1)]
  rw [←sum_subset hs,sum_image (ecOrd_inj V)]
  · exact sum_congr rfl fun t ht => congrArg Prod.fst (ecRead.event ht)
  intro i _ hi
  simp [ecRead,hi]

noncomputable def ecTape (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop)
    (u v k : ℕ) (V : Finset ℕ) (μ : ℕ → ℕ) (x : ℝ) : ecScript k :=
  fun i => ecRead V (fun t => ecLetter g Q u v t (μ t) x) i

lemma ecTape.valid (h : ecEligible g u v Q) (hD : 1 ≤ D)
    (hv : V ⊆ epfSupport B u v x) (hq : ∀ t ∈ V, Q x t (μ t)) (i : Fin k) :
    (ecTape g Q u v k V μ x i).2 < 2^(ecTape g Q u v k V μ x i).1 :=
  ecRead.valid (fun _ ht => ecLetter.valid h hD (hv ht) (hq _ ht)) _

lemma ecTape.cost (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v : ℕ)
    (hk : V.card ≤ k) (μ : ℕ → ℕ) (x : ℝ) :
    D*ecLoad (ecTape g Q u v k V μ x) ≤
      ∑ t ∈ V, ecNodeCost g.G B u v (ecBase u (epfSupport B u v x) t) (g.Λ v) t (μ t) x := by
  unfold ecTape
  rw [ecRead.sum hk,mul_sum]
  exact sum_le_sum (fun _ _ => Nat.mul_div_le _ _)

lemma ecTape.event (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v : ℕ)
    (hk : V.card ≤ k) (μ : ℕ → ℕ) (x : ℝ) (ht : t ∈ V) :
    ecTape g Q u v k V μ x ⟨ecOrd V t,(ecOrd_lt ht).trans_le hk⟩ =
      ecLetter g Q u v t (μ t) x := ecRead.event ht

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : ecGuide B C D}

def ecGet (w : ecScript k) (i : ℕ) : ecSlip :=
  if h : i < k then w ⟨i,h⟩ else (0,0)

noncomputable def ecList (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v A : ℕ)
    (x : ℝ) (w : ecSlip) : Finset ℕ :=
  let V := ecOffers g Q u v A w.1 x
  V.filter (fun t => ecOrd V t / g.L = w.2)

lemma ecList.card (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v A : ℕ)
    (x : ℝ) (w : ecSlip) : (ecList g Q u v A x w).card ≤ g.L := by
  let V := ecOffers g Q u v A w.1 x
  rw [←card_range g.L]
  apply card_le_card_of_injOn (fun t => ecOrd V t % g.L)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ g.pos)
  intro t ht s hs he
  obtain ⟨ht,ht'⟩ := mem_filter.mp ht
  obtain ⟨hs,hs'⟩ := mem_filter.mp hs
  have hh : ecOrd V t / g.L = ecOrd V s / g.L := ht'.trans hs'.symm
  dsimp only at he
  apply ecOrd_inj V ht hs
  rw [←Nat.mod_add_div (ecOrd V t) g.L,hh,he,Nat.mod_add_div]

lemma ecLink.ord (h : ecLink B u j x y) (hj : j ≤ t)
    (hq : ecQuiet (epfSupport B u v y) j t) :
    ecBase u (epfSupport B u v y) t = ecBase u (epfSupport B u v x) j ∧
    ecOrd (epfSupport B u v y) t = ecOrd (epfSupport B u v x) j := by
  have hh := ecBase_congr (u := u) (S:=epfSupport B u v y) (U:=epfSupport B u v x)
    (t:=j) (fun _ hi => ⟨h.symm.event hi,h.event hi⟩)
  have he := ecBase_tail (u:=u) hj hq
  exact ⟨he.1.trans hh.1,he.2.trans hh.2⟩

lemma ecList.mem {w : ecSlip} (hD : 1 ≤ D) (h : ecLink B u j x y)
    (hu : u ≤ j) (hj : j ≤ t) (ht : t ∈ epfSupport B u v y)
    (hq : ecQuiet (epfSupport B u v y) j t) (hp : Q y t m)
    (he : ecLetter g Q u v t m y = w) :
    t ∈ ecList g Q u v (ecBase u (epfSupport B u v x) j) x w := by
  subst w
  have hh := h.mono (ecBase_le hu (epfSupport B u v x))
  unfold ecList
  rw [ecOffers.eq _ _ _ _ hh,←(h.ord hj hq).1]
  exact mem_filter.mpr ⟨ecLetter.mem g hD ht hp,rfl⟩

lemma ecTape.read (g : ecGuide B C D) (Q : ℝ → ℕ → ℕ → Prop) (u v : ℕ)
    (hk : V.card ≤ k) (μ : ℕ → ℕ) (x : ℝ) (ht : t ∈ V) :
    ecGet (ecTape g Q u v k V μ x) (ecOrd V t) = ecLetter g Q u v t (μ t) x := by
  rw [ecGet,dite_eq_left ((ecOrd_lt ht).trans_le hk)]
  exact ecTape.event _ _ _ _ hk _ _ ht

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : ecGuide B C D}

noncomputable def ecFull (g : ecGuide B C D) (u v k : ℕ) (x : ℝ) :=
  ecTape g (fun _ _ m => m = v) u v k (epfSupport B u v x) (fun _ => v) x

lemma ecFull.valid (g : ecGuide B C D) (hD : 1 ≤ D)
    (u v : ℕ) (x : ℝ) (i : Fin k) :
    (ecFull g u v k x i).2 < 2^(ecFull g u v k x i).1 :=
  ecTape.valid (ecEligible.all _ _ _) hD Subset.rfl (fun _ _ => rfl) _

lemma ecFull.budget (g : ecGuide B C D) (hk : (epfSupport B u v x).card ≤ k) :
    D*ecLoad (ecFull g u v k x) ≤ 65*k + ecDepth v u :=
  (ecTape.cost g _ u v hk _ x).trans ((ecNode_total g.G B u v (g.Λ v) x).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _))

lemma ecFull.count {T : Finset ℝ} {ε : ℝ} (g : ecGuide B C D) (hD : 1 ≤ D)
    (hε : ecRate D ε) (hk : ∀ x ∈ T, (epfSupport B u v x).card ≤ k) :
    ((T.image (ecFull g u v k)).card:ℝ) ≤
      Real.exp (ε*((k:ℝ)+(65*k+ecDepth v u))) := by
  have hh (w) (hw : w ∈ T.image (ecFull g u v k)) : D*ecLoad w ≤ 65*k+ecDepth v u := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact ecFull.budget g (hk _ hx)
  have he := hε _ _ _ (by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact ecFull.valid g hD _ _ _) hh
  push_cast at he
  exact he

lemma ecFull.next (hu : u ≤ j) (x : ℝ) :
    epfNext B j v x = v ∨ (j ≤ epfNext B j v x ∧
      epfNext B j v x ∈ epfSupport B u v x ∧
      ecQuiet (epfSupport B u v x) j (epfNext B j v x)) := by
  unfold epfNext
  let V := insert v (epfSupport B j v x)
  have hn : V.Nonempty := insert_nonempty _ _
  rcases mem_insert.mp (V.min'_mem hn) with h|h
  · exact Or.inl h
  obtain ⟨ht,hf⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_Ico.mp ht
  refine Or.inr ⟨h1,mem_filter.mpr ⟨mem_Ico.mpr ⟨hu.trans h1,h2⟩,hf⟩,?_⟩
  intro i hi hi'
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  exact V.min'_le _ (mem_insert_of_mem (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨hi',(mem_Ico.mp hi).2⟩,hf⟩))

lemma ecFull.branch {T : Finset ℝ} (g : ecGuide B C D) (hD : 1 ≤ D)
    (hu : u ≤ j) (hk : ∀ x ∈ T, (epfSupport B u v x).card ≤ k)
    (hh : ∀ x ∈ T, ∀ y ∈ T, ecLink B u j x y ∧ ecFull g u v k x = ecFull g u v k y) :
    (T.image (epfNext B j v)).card ≤ g.L+1 := by
  rcases T.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  let V := epfSupport B u v x
  let A := ecBase u V j
  let w := ecGet (ecFull g u v k x) (ecOrd V j)
  let Q := fun (_:ℝ) (_ m:ℕ) => m = v
  let U := ecList g Q u v A x w
  have he : T.image (epfNext B j v) ⊆ insert v U := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    rcases ecFull.next (B:=B) (v:=v) hu y with h|⟨h,hs,hq⟩
    · exact mem_insert.mpr (Or.inl h)
    obtain ⟨hl,hh'⟩ := hh _ hx _ hy
    apply mem_insert_of_mem
    refine ecList.mem hD hl hu h hs hq (m:=v) rfl ?_
    unfold w V
    rw [hh',←(hl.ord h hq).2]
    exact (ecTape.read g Q u v (hk _ hy) (fun _ => v) y hs).symm
  exact (card_le_card he).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (ecList.card _ _ _ _ _ _ _) _))

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : ecGuide B C D}

lemma ecReal_log {n : ℕ} (h : 2^(Nat.log 2 n) ≤ x) :
    (Nat.log 2 n:ℝ) ≤ 2*Real.log x := by
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
    (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)),Nat.cast_nonneg (α:=ℝ) (Nat.log 2 n)]

lemma ecReal_one (n : ℕ) : 1 ≤ Real.log ((n:ℝ)+4) :=
  (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9,Nat.cast_nonneg (α:=ℝ) n])

lemma ecLL_one (n : ℕ) : 1 ≤ epfLL n :=
  le_add_of_nonneg_right (Real.log_nonneg (ecReal_one n))

lemma ecDepth_real (u v : ℕ) : (ecDepth v u:ℝ) ≤ 4*epfLL (v-u) := by
  let n := v-u
  have h0 := ecReal_one n
  have h1 : (Nat.log 2 n:ℝ) ≤ 2*Real.log ((n:ℝ)+4) := by
    apply ecReal_log
    rcases Nat.eq_zero_or_pos n with h|h
    · simp [h]
    exact (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self _ h.ne').trans
      (le_add_of_nonneg_right (by norm_num))
  have h2 : (2:ℝ)^(Nat.log 2 (Nat.log 2 n+1)) ≤ 3*Real.log ((n:ℝ)+4) := by
    have hh := Nat.pow_log_le_self 2 (show Nat.log 2 n+1 ≠ 0 by omega)
    have h3 := Nat.cast_le (α:=ℝ) |>.mpr hh
    push_cast at h3
    linarith
  have h4 := ecReal_log h2
  rw [Real.log_mul (by norm_num) (by linarith)] at h4
  change (Nat.log 2 (Nat.log 2 n+1):ℝ) ≤ 4*(1+Real.log (Real.log ((n:ℝ)+4)))
  linarith only [h4,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),Real.log_nonneg h0]

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : ecGuide B C D}

noncomputable def ecRoot (B : Finset ℕ) (u : ℕ) (x : ℝ) : B → ℤ :=
  fun b => epfRound (epfQ b u*x)

lemma ecRoot.init (h : ecRoot B u x = ecRoot B u y) : ecInit B u x y :=
  fun b hb => congrFun h ⟨b,hb⟩

noncomputable def ecRoots (B : Finset ℕ) (A : ℝ) : Finset (B → ℤ) :=
  Fintype.piFinset (fun b : B => Icc (-⌈((b.val:ℝ)*A+1)⌉) ⌈((b.val:ℝ)*A+1)⌉)

lemma ecRoot.mem {A : ℝ} (hr : ∀ b ∈ B, 2 ≤ b) (hx : |x| * 2^u ≤ A) :
    ecRoot B u x ∈ ecRoots B A := by
  apply Fintype.mem_piFinset.mpr
  intro b
  let d := b.val
  have hh : |(epfQ d u:ℝ)*x| ≤ d*A := by
    rw [abs_mul,Nat.abs_cast]
    linarith only [mul_le_mul_of_nonneg_right (epfQ_lt_real (hr _ b.property) u).le
      (abs_nonneg x),mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) d)]
  have he := Int.le_ceil ((d:ℝ)*A+1)
  have hc : |(ecRoot B u x b:ℝ)| ≤ ⌈((d:ℝ)*A+1)⌉ := by
    change |(epfRound (epfQ d u*x):ℝ)| ≤ _
    have h1 := epfRound_err (epfQ d u*x)
    rw [abs_le] at hh h1 ⊢
    constructor <;> linarith
  apply mem_Icc.mpr
  rw [←abs_le]
  exact_mod_cast hc

lemma ecPair_card {S : Finset ℝ} {β γ : Type} [DecidableEq β] [DecidableEq γ]
    {T : Finset β} (f : ℝ → β) (g : ℝ → γ) (h : ∀ x ∈ S, f x ∈ T) (φ : β × γ → ℕ) :
    (S.image (fun x => φ (f x,g x))).card ≤ T.card*(S.image g).card := by
  rw [←card_product]
  apply le_trans _ (card_image_le (f:=φ) (s:=T ×ˢ S.image g))
  apply card_le_card
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact mem_image_of_mem _ (mem_product.mpr ⟨h _ hx,mem_image_of_mem _ hx⟩)

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b h T D E J K L P R n m t u v w i j k r H W M C s p q : ℕ} {S B : Finset ℕ}
    {x y z : ℝ} {ν : Type} [Fintype ν] {φ : Option ν → AbsoluteValue ℤ ℝ}

variable {U V Y Z : Finset ℕ} {l d : ℕ}

variable {G : ecParams}

variable {f : ℕ → Finset ℕ} {δ : ℝ}

variable {A F N : ℕ} {σ : ℕ → ℝ}

variable {M₀ : ℝ} {Λ : ℕ → ℕ} {μ : ℕ → ℕ}

variable {Q : ℝ → ℕ → ℕ → Prop} {g : ecGuide B C D}

lemma epf_menu_of_law (hl : ecLaw B a b C) : epfMenu B := by
  intro ε A hε _
  obtain ⟨D,hD,hr⟩ := ecRate_exists (show 0 < ε/66 by positivity)
  obtain ⟨g⟩ := ecGuide.exists hl hD
  let R := ecRoots B A
  let M := (g.L:ℝ)+1+R.card+4*ε
  have hm : (g.L:ℝ)+1 ≤ M := by unfold M; linarith [Nat.cast_nonneg (α:=ℝ) R.card]
  have hm' : (R.card:ℝ)+4*ε ≤ M := by
    unfold M
    linarith [Nat.cast_nonneg (α:=ℝ) g.L]
  refine ⟨M,le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hm,?_⟩
  intro u v k _ T ht
  obtain ⟨φ,hφ⟩ := Countable.exists_injective_nat ((B → ℤ) × ecScript k)
  let tag (x) := φ (ecRoot B u x,ecFull g u v k x)
  have hc : (T.image tag).card ≤ R.card*(T.image (ecFull g u v k)).card :=
    ecPair_card _ _ (fun _ hx => ecRoot.mem hl.radix (ht _ hx).1) φ
  refine ⟨tag,?_,?_⟩
  · have hh := ecFull.count g hD hr (fun _ hx => (ht _ hx).2)
    have h1 := Nat.cast_le (α:=ℝ) |>.mpr hc
    rw [Nat.cast_mul] at h1
    have h2 : (R.card:ℝ) ≤ Real.exp (R.card:ℝ) := by
      linarith only [Real.add_one_le_exp (R.card:ℝ)]
    apply h1.trans
    apply (mul_le_mul h2 hh (by positivity) (Real.exp_pos _).le).trans
    rw [←Real.exp_add,Real.exp_le_exp]
    have h3 := ecLL_one (v-u)
    have h4 := mul_le_mul_of_nonneg_left (ecDepth_real u v) hε.le
    have h5 := mul_le_mul_of_nonneg_right hm' (zero_le_one.trans h3)
    have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) R.card)
    have h7 : 0 ≤ ε*ecDepth v u := by positivity
    linarith only [h4,h5,h6,h7]
  intro j hj S hs h
  have hb (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ecLink B u j x y ∧ ecFull g u v k x = ecFull g u v k y := by
    obtain ⟨he,hf⟩ := h x hx y hy
    obtain ⟨h1,h2⟩ := Prod.mk.inj (hφ he)
    exact ⟨ecLink.of_trace hl.radix (ecRoot.init h1) hf,h2⟩
  apply le_trans _ hm
  exact_mod_cast ecFull.branch g hD (mem_Icc.mp hj).1 (fun _ hx => (ht _ (hs hx)).2) hb

lemma epf_menu {p : ℕ → ℕ → ℝ} (hb : epfModel B p) : epfMenu B := by
  obtain ⟨a,b,C,hl⟩ := ecLaw.of_model hb
  exact epf_menu_of_law hl

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

noncomputable def efBias (X : Finset α) (P : α → Prop) : ℝ :=
  ((X.filter P).card:ℝ)/X.card

lemma efBias.nonneg (X : Finset α) (P : α → Prop) : 0 ≤ efBias X P := by
  unfold efBias
  positivity

lemma efBias.one (X : Finset α) (P : α → Prop) : efBias X P ≤ 1 := by
  unfold efBias
  rcases X.eq_empty_or_nonempty with h|h
  · simp [h]
  have hx : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr h
  rw [div_le_iff₀ hx,one_mul]
  exact_mod_cast card_filter_le X P

lemma efBias.empty (X : Finset α) (P : α → Prop) (h : ∀ x ∈ X, ¬P x) : efBias X P = 0 := by
  have hh : X.filter P = ∅ := by
    ext x
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun hx => h _ hx.1 hx.2
  simp [efBias,hh]

lemma efBias.sum (X : Finset α) (P : α → Prop) :
    efBias X P = (∑ x ∈ X, if P x then (1:ℝ) else 0)/X.card := by
  unfold efBias
  simp only [card_filter]
  push_cast
  rfl

lemma efBias.compl (hx : X.Nonempty) (P : α → Prop) :
    efBias X (fun x => ¬P x) = 1 - efBias X P := by
  rw [eq_sub_iff_add_eq,efBias.sum,efBias.sum,←add_div,←sum_add_distrib]
  rw [div_eq_iff (by exact_mod_cast (card_pos.mpr hx).ne' : (X.card:ℝ) ≠ 0),one_mul]
  conv_rhs => rw [←mul_one (X.card:ℝ),←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

lemma efBias.union (X : Finset α) (P : α → Prop) (Q : ι → α → Prop)
    (h : ∀ x ∈ X, P x → ∃ i, Q i x) : efBias X P ≤ ∑ i, efBias X (Q i) := by
  simp only [efBias.sum,←sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  have hz (i) (_ : i ∈ (univ:Finset ι)) : 0 ≤ if Q i x then (1:ℝ) else 0 :=
    by split <;> norm_num
  by_cases hp : P x
  · obtain ⟨i,hi⟩ := h _ hx hp
    apply le_trans _ (single_le_sum hz (mem_univ i))
    simp [hp,hi]
  rw [ite_eq_right hp]
  exact sum_nonneg hz

end

end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

noncomputable def efBox (T : ι → Finset α) := Fintype.piFinset T

noncomputable def efPart (R : Finset (ι → α)) (T : ι → Finset α) :=
  R ∩ efBox T

noncomputable def efCut (T : ι → Finset α) (i : ι) (P : α → Prop) :
    ι → Finset α := fun j => if j = i then (T j).filter P else T j

lemma efBox.mem {x : ι → α} : x ∈ efBox T ↔ ∀ i, x i ∈ T i :=
  Fintype.mem_piFinset

lemma efBox.card (T : ι → Finset α) :
    ((efBox T).card:ℝ) = ∏ i, ((T i).card:ℝ) := by
  rw [efBox,Fintype.card_piFinset,Nat.cast_prod]

lemma efBox.const (X : Finset α) :
    ((efBox (fun _ : ι => X)).card:ℝ) = (X.card:ℝ)^Fintype.card ι := by
  rw [efBox.card,prod_const,card_univ]

lemma efCut.subset (T : ι → Finset α) (i : ι) (P : α → Prop) :
    ∀ j, efCut T i P j ⊆ T j := by
  intro j
  unfold efCut
  split
  · exact filter_subset _ _
  exact Subset.rfl

lemma efCut.mem {x : ι → α} :
    x ∈ efBox (efCut T i P) ↔ x ∈ efBox T ∧ P (x i) := by
  simp only [efBox.mem]
  constructor
  · intro h
    refine ⟨fun j => efCut.subset _ _ _ _ (h j),?_⟩
    exact (mem_filter.mp (show x i ∈ (T i).filter P by simpa [efCut] using h i)).2
  rintro ⟨h,h'⟩ j
  by_cases hh : j = i
  · subst j
    simp [efCut,h,h']
  simpa [efCut,hh] using h j

lemma efCut.part (R : Finset (ι → α)) (T : ι → Finset α) (i : ι) (P : α → Prop) :
    efPart R (efCut T i P) = (efPart R T).filter (fun x => P (x i)) := by
  ext x
  simp only [efPart,mem_inter,efCut.mem,mem_filter,and_assoc]

lemma efCut.pair (R : Finset (ι → α)) (T : ι → Finset α) (i j : ι)
    (P Q : α → Prop) :
    efPart R (efCut (efCut T i P) j Q) =
      (efPart R T).filter (fun x => P (x i) ∧ Q (x j)) := by
  ext x
  simp only [efPart,mem_inter,efCut.mem,mem_filter,and_assoc]

lemma efCut.card (hi : (T i).Nonempty) (P : α → Prop) :
    ((efBox (efCut T i P)).card:ℝ) = (efBox T).card * efBias (T i) P := by
  rw [efBox.card,efBox.card,←prod_erase_mul _ _ (mem_univ i),
    ←prod_erase_mul _ (fun j => ((T j).card:ℝ)) (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, ((efCut T i P j).card:ℝ) =
      ∏ j ∈ univ.erase i, ((T j).card:ℝ) := by
    apply prod_congr rfl
    intro j hj
    rw [efCut,ite_eq_right (mem_erase.mp hj).1]
  rw [he,mul_assoc,efBias,mul_div_cancel₀ _ (by exact_mod_cast (card_pos.mpr hi).ne')]
  simp [efCut]

lemma efCut.double (hi : (T i).Nonempty) (hj : (T j).Nonempty)
    (hij : i ≠ j) (P Q : α → Prop) :
    ((efBox (efCut (efCut T i P) j Q)).card:ℝ) =
      (efBox T).card * (efBias (T i) P * efBias (T j) Q) := by
  have hh : efCut T i P j = T j := by simp [efCut,hij.symm]
  rw [efCut.card (show (efCut T i P j).Nonempty from hh.symm ▸ hj),
    efCut.card hi,hh,mul_assoc]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

structure efPeak (X : Finset α) (R : Finset (ι → α)) (T : ι → Finset α) : Prop where
  rows : ∀ i, T i ⊆ X
  used : (efPart R T).Nonempty
  best : ∀ U : ι → Finset α, (∀ i, U i ⊆ X) →
    ((efPart R U).card:ℝ)^4 * ((efBox T).card:ℝ)^3 ≤
    ((efPart R T).card:ℝ)^4 * ((efBox U).card:ℝ)^3

lemma efPeak.full (h : efPeak X R T) : (efBox T).Nonempty :=
  h.used.mono (inter_subset_right)

lemma efPeak.row (h : efPeak X R T) (i : ι) : (T i).Nonempty := by
  obtain ⟨x,hx⟩ := h.full
  exact ⟨x i,efBox.mem.mp hx i⟩

lemma efPeak.exists (hr : R ⊆ efBox (fun _ => X)) (hn : R.Nonempty) :
    ∃ T : ι → Finset α, efPeak X R T := by
  let V := (efBox (fun _ : ι => X.powerset)).filter (fun U => (efPart R U).Nonempty)
  have he : efPart R (fun _ => X) = R := inter_eq_left.mpr hr
  have hv : (fun _ : ι => X) ∈ V := mem_filter.mpr
    ⟨efBox.mem.mpr (fun _ => mem_powerset.mpr Subset.rfl),he.symm ▸ hn⟩
  let f (U : ι → Finset α) := ((efPart R U).card:ℝ)^4/((efBox U).card:ℝ)^3
  obtain ⟨T,ht,hmax⟩ := exists_max_image V f ⟨_,hv⟩
  obtain ⟨h1,h2⟩ := mem_filter.mp ht
  refine ⟨T,fun i => mem_powerset.mp (efBox.mem.mp h1 i),h2,?_⟩
  intro U hu
  rcases (efPart R U).eq_empty_or_nonempty with h|h
  · rw [h,card_empty,Nat.cast_zero,zero_pow (by decide : 4 ≠ 0),zero_mul]
    positivity
  have h3 := hmax U (mem_filter.mpr ⟨efBox.mem.mpr (fun i => mem_powerset.mpr (hu i)),h⟩)
  have h4 : (0:ℝ) < (efBox U).card := by exact_mod_cast card_pos.mpr (h.mono inter_subset_right)
  have h5 : (0:ℝ) < (efBox T).card := by exact_mod_cast card_pos.mpr (h2.mono inter_subset_right)
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp h3

lemma efPeak.condition (h : efPeak X R T) (hu : ∀ i, U i ⊆ X) (P : (ι → α) → Prop)
    (hp : ((efPart R T).filter P).card = (efPart R U).card)
    (hq : ((efBox U).card:ℝ) = (efBox T).card * p) :
    efBias (efPart R T) P ^ 4 ≤ p^3 := by
  have h1 : (0:ℝ) < (efBox T).card := by exact_mod_cast card_pos.mpr h.full
  have h2 : (0:ℝ) < (efPart R T).card := by exact_mod_cast card_pos.mpr h.used
  have h3 := h.best _ hu
  rw [hq] at h3
  rw [efBias,hp,div_pow,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((efBox T).card:ℝ)^3 by positivity)
  linarith only [h3]

lemma efPeak.row_bound (h : efPeak X R T) (i : ι) (P : α → Prop) :
    efBias (efPart R T) (fun x => P (x i))^4 ≤ efBias (T i) P ^ 3 := by
  apply h.condition (U := efCut T i P)
    (fun j => (efCut.subset _ _ _ _).trans (h.rows _)) _ _ (efCut.card (h.row _) _)
  rw [efCut.part]

lemma efPeak.pair_bound (h : efPeak X R T) (hij : i ≠ j) (P Q : α → Prop) :
    efBias (efPart R T) (fun x => P (x i) ∧ Q (x j)) ^ 4 ≤
      (efBias (T i) P * efBias (T j) Q)^3 := by
  apply h.condition (U := efCut (efCut T i P) j Q)
    (fun k => (efCut.subset _ _ _ _).trans
      ((efCut.subset _ _ _ _).trans (h.rows _))) _ _ (efCut.double (h.row _) (h.row _) hij _ _)
  rw [efCut.pair]
  apply congrArg Finset.card
  ext x
  simp

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

lemma efPeak.large [Nonempty ι] (h : efPeak X R T) (hr : R ⊆ efBox (fun _ => X)) :
    ∃ i : ι, (R.card:ℝ)^4 ≤ ((X.card:ℝ)^3 * (T i).card)^(Fintype.card ι) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun j => (T j).card) univ_nonempty
  have hh : ((efBox T).card:ℝ) ≤ ((T i).card:ℝ)^Fintype.card ι := by
    rw [efBox.card,←card_univ,←prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
      (fun j hj => Nat.cast_le.mpr (hi j hj))
  have hs : ((efPart R T).card:ℝ) ≤ (efBox T).card :=
    Nat.cast_le.mpr (card_le_card inter_subset_right)
  have he : efPart R (fun _ => X) = R := inter_eq_left.mpr hr
  have hb := h.best (fun _ => X) (fun _ => Subset.rfl)
  rw [he,efBox.const] at hb
  have hp : (0:ℝ) < (efBox T).card := by exact_mod_cast card_pos.mpr h.full
  refine ⟨i,?_⟩
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ((efBox T).card:ℝ)^3 by positivity)
  apply hb.trans
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hs 4) (by positivity))
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm (Fintype.card ι)]
  linarith only [mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ (X.card:ℝ)^(3*Fintype.card ι)*((efBox T).card:ℝ)^3 by positivity)]

lemma efComplement (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : (1-q)^4 ≤ (1-p)^3) : p ≤ 4*q := by
  have h1 : (1-p)^3 ≤ 1-p :=
    pow_le_of_le_one (by linarith) (by linarith) (by decide)
  have h2 : (1-q)^2 ≥ 1-2*q := by nlinarith
  have h3 : (1-q)^4 ≥ 1-4*q := by nlinarith [sq_nonneg ((1-q)^2-1)]
  linarith

lemma efPeak.lower (h : efPeak X R T) (i : ι) (P : α → Prop) :
    efBias (T i) P ≤ 4*efBias (efPart R T) (fun x => P (x i)) := by
  have hh := h.row_bound i (fun x => ¬P x)
  rw [efBias.compl (h.row _),efBias.compl h.used (fun x => P (x i))] at hh
  exact efComplement (efBias.nonneg _ _) (efBias.one _ _)
    (efBias.nonneg _ _) (efBias.one _ _) hh

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

noncomputable def efRoot (x : ℝ) := Real.sqrt (Real.sqrt x)

lemma efRoot.nonneg (x : ℝ) : 0 ≤ efRoot x := Real.sqrt_nonneg _

lemma efRoot.square (x : ℝ) : efRoot x^2 = Real.sqrt x :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

lemma efRoot.four (hx : 0 ≤ x) : efRoot x^4 = x := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,efRoot.square,Real.sq_sqrt hx]

lemma efRoot.one (hx : x ≤ 1) : efRoot x ≤ 1 :=
  Real.sqrt_le_one.mpr (Real.sqrt_le_one.mpr hx)

lemma efRoot.charge (hx : 0 ≤ x) (hx' : x ≤ 1) : (efRoot x^3)^2 ≤ x := by
  rw [←pow_mul,show (3:ℕ)*2=4+2 by decide,pow_add,efRoot.four hx]
  exact mul_le_of_le_one_right hx
    (pow_le_one₀ (efRoot.nonneg _) (efRoot.one hx'))

lemma efRoot.cross (hp : 0 ≤ p) (hq : 0 ≤ q) (h : x^4 ≤ (p*q)^3) :
    x ≤ efRoot p^3*efRoot q^3 := by
  have hp' := efRoot.nonneg p
  have hq' := efRoot.nonneg q
  by_contra! h'
  have h1 := pow_lt_pow_left₀ h' (by positivity) (by decide : (4:ℕ) ≠ 0)
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm (3:ℕ),pow_mul,pow_mul,
    efRoot.four hp,efRoot.four hq,←mul_pow] at h1
  exact h1.not_ge h

lemma efPeak.cross (h : efPeak X R T) (i j : ι) (P Q : α → Prop) :
    efBias (efPart R T) (fun x => i ≠ j ∧ P (x i) ∧ Q (x j)) ≤
      efRoot (efBias (T i) P)^3 * efRoot (efBias (T j) Q)^3 := by
  by_cases hij : i = j
  · rw [efBias.empty _ _ (by simp [hij])]
    have := efRoot.nonneg (efBias (T i) P)
    have := efRoot.nonneg (efBias (T j) Q)
    positivity
  simp only [hij,ne_eq,not_false_eq_true,true_and]
  exact efRoot.cross (efBias.nonneg _ _) (efBias.nonneg _ _) (h.pair_bound hij P Q)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

lemma efRoot.sum {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1) :
    (∑ i, efRoot (f i)^3)^2 ≤ (Fintype.card ι:ℝ) * ∑ i, f i := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
    (fun i => efRoot (f i)^3)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sum_le_sum fun i _ => efRoot.charge (hf i) (hf' i)

lemma efRoot.cancel (hp : 0 ≤ p) (h : p ≤ 4*(efRoot p^3*x)) :
    Real.sqrt p ≤ 16*x^2 := by
  by_cases hh : efRoot p = 0
  · rw [←efRoot.square,hh]
    simpa using (show 0 ≤ 16*x^2 by positivity)
  have he : efRoot p ≤ 4*x := by
    have hh' : 0 < efRoot p := lt_of_le_of_ne (efRoot.nonneg _) (Ne.symm hh)
    apply le_of_mul_le_mul_left _ (pow_pos hh' 3)
    linarith only [efRoot.four hp,h]
  rw [←efRoot.square]
  exact (pow_le_pow_left₀ (efRoot.nonneg _) he 2).trans_eq (by ring)

lemma efPeak.sqrt (h : efPeak X R T) (i : ι) (P Q : α → Prop)
    (he : ∀ x ∈ R, P (x i) → ∃ j, i ≠ j ∧ Q (x j)) :
    Real.sqrt (efBias (T i) P) ≤ 16*((Fintype.card ι:ℝ) * ∑ j, efBias (T j) Q) := by
  let Z (j : ι) (x : ι → α) := i ≠ j ∧ P (x i) ∧ Q (x j)
  have hh := efBias.union (efPart R T) (fun x => P (x i)) Z (by
    intro x hx hp
    obtain ⟨j,hj,hq⟩ := he x (mem_inter.mp hx).1 hp
    exact ⟨j,hj,hp,hq⟩)
  have hu := hh.trans (sum_le_sum (fun j _ => h.cross i j P Q))
  rw [←mul_sum] at hu
  have hs := (h.lower i P).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  exact (efRoot.cancel (efBias.nonneg _ _) hs).trans (mul_le_mul_of_nonneg_left
    (efRoot.sum (fun _ => efBias.nonneg _ _) (fun _ => efBias.one _ _)) (by norm_num))

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

noncomputable def efOcc (X : Finset α) (D : α → Finset ℕ) (j : ℕ) :=
  efBias X (fun x => j ∈ D x)

lemma efOcc.nonneg (X : Finset α) (D : α → Finset ℕ) (j : ℕ) :
    0 ≤ efOcc X D j := efBias.nonneg _ _

lemma efBias.pos {x' : α} (hx : x' ∈ X) (ht : P x') : 0 < efBias X P := by
  unfold efBias
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr ⟨x',mem_filter.mpr ⟨hx,ht⟩⟩))
    (Nat.cast_pos.mpr (card_pos.mpr ⟨x',hx⟩))

lemma efOcc.pos {x' : α} (hx : x' ∈ X) (ht : t ∈ D x') :
    0 < efOcc X D t := by
  exact efBias.pos hx ht

lemma efOcc.sum (X : Finset α) (D : α → Finset ℕ) (S : Finset ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ S, f t * efOcc X D t =
      (∑ x ∈ X, ∑ t ∈ S ∩ D x, f t)/X.card := by
  simp only [efOcc,efBias.sum,←mul_div_assoc,mul_sum,←sum_div]
  rw [sum_comm]
  apply congrArg (fun z : ℝ => z / X.card)
  apply sum_congr rfl
  intro x _
  rw [←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro t _
  by_cases ht : t ∈ D x <;> simp [ht]

lemma efOcc.total (S : Finset ℕ) (hd : ∀ x ∈ X, (D x).card ≤ k) :
    ∑ t ∈ S, efOcc X D t ≤ k := by
  have hh := efOcc.sum X D S (fun _ => 1)
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at hh
  rw [hh]
  rcases X.eq_empty_or_nonempty with h|h
  · simp [h]
  rw [div_le_iff₀ (by exact_mod_cast card_pos.mpr h : (0:ℝ) < X.card),mul_comm]
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun x hx => Nat.cast_le.mpr
    ((card_le_card inter_subset_right).trans (hd _ hx))

lemma efPeak.total (h : efPeak X R T) (i : ι)
    (hw : ∀ x ∈ X, (W x).card ≤ w*k)
    (he : ∀ x ∈ R, ∀ t ∈ S, t ∈ D (x i) → ∃ j, i ≠ j ∧ t ∈ W (x j)) :
    ∑ t ∈ S, Real.sqrt (efOcc (T i) D t) ≤ 16*(Fintype.card ι:ℝ)^2*w*k := by
  have hh (t) (ht : t ∈ S) :=
    h.sqrt i (fun x => t ∈ D x) (fun x => t ∈ W x) (fun x hx => he _ hx t ht)
  apply (sum_le_sum hh).trans
  rw [←mul_sum,←mul_sum,sum_comm]
  have h1 := sum_le_sum (s:=univ) (fun j _ =>
    efOcc.total (X:=T j) (D:=W) S (fun x hx => hw _ (h.rows _ hx)))
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1
    (Nat.cast_nonneg _)) (by norm_num))
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  exact le_of_eq (by ring)

end

end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

lemma efExp_lower (X : Finset α) (f : α → ℝ)
    (h : a*X.card ≤ ∑ x ∈ X, f x) :
    X.card*Real.exp a ≤ ∑ x ∈ X, Real.exp (f x) := by
  have hh (x : α) (_ : x ∈ X) :
      Real.exp a*(f x-a+1) ≤ Real.exp (f x) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f x-a)) (Real.exp_pos a).le).trans
    rw [←Real.exp_add]
    simp
  apply le_trans _ (sum_le_sum hh)
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_comm (X.card:ℝ) (Real.exp a)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos a).le
  linarith

lemma efExp_upper (V : Finset ℕ) (f : ℕ → ℝ) :
    ∑ W ∈ V.powerset, Real.exp (∑ t ∈ W, f t) ≤ Real.exp (∑ t ∈ V, Real.exp (f t)) := by
  simp only [Real.exp_sum]
  rw [←prod_one_add]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro t _
  rw [add_comm]
  exact Real.add_one_le_exp _

lemma efMask_upper (X : Finset α) (D : α → Finset ℕ) (V : Finset ℕ) (f : ℕ → ℝ)
    (hk : ∀ W ∈ V.powerset, ((X.filter (fun x => V ∩ D x = W)).card:ℝ) ≤ a)
    (ha : 0 ≤ a) :
    ∑ x ∈ X, Real.exp (∑ t ∈ V ∩ D x, f t) ≤ a*Real.exp (∑ t ∈ V, Real.exp (f t)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (efExp_upper V f) ha)
  have he (x : α) (_ : x ∈ X) : V ∩ D x ∈ V.powerset :=
    mem_powerset.mpr inter_subset_left
  rw [←sum_fiberwise_of_maps_to he,mul_sum]
  apply sum_le_sum
  intro W hw
  apply le_trans _ (mul_le_mul_of_nonneg_right (hk W hw) (Real.exp_pos _).le)
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x hx
  rw [(mem_filter.mp hx).2]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

lemma efWeight (hp : 0 < p) :
    Real.exp (3*Real.log (efRoot p)) - 3*Real.log (efRoot p)*p ≤ 4*efRoot p^3 := by
  let z := efRoot p
  have hz : 0 < z := by unfold z efRoot; positivity
  have h1 : Real.exp (3*Real.log z) = z^3 := by
    simpa [Real.exp_log hz] using Real.exp_nat_mul (Real.log z) 3
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 hz.le
  rw [sub_mul,inv_mul_cancel₀ hz.ne'] at h3
  have h4 : p = z^4 := (efRoot.four hp.le).symm
  change Real.exp (3*Real.log z) - 3*Real.log z*p ≤ 4*z^3
  rw [h1,h4]
  linarith only [mul_le_mul_of_nonneg_right h3 (pow_nonneg hz.le 3),pow_nonneg hz.le 4]

lemma efCommon_mask (hx : X.Nonempty) (D : α → Finset ℕ) (V : Finset ℕ)
    (f : ℕ → ℝ) :
    ∃ Y : Finset α, Y ⊆ X ∧ Y.Nonempty ∧
      (∀ x ∈ Y, ∀ y ∈ Y, V ∩ D x = V ∩ D y) ∧
      X.card ≤ (Y.card:ℝ)*Real.exp (∑ t ∈ V, (Real.exp (f t) - f t*efOcc X D t)) := by
  let g (U : Finset ℕ) := X.filter (fun x => V ∩ D x = U)
  obtain ⟨U,hu,hmax⟩ := exists_max_image V.powerset (fun U => (g U).card)
    (powerset_nonempty _)
  have he : (g U).Nonempty := by
    obtain ⟨x,hx⟩ := hx
    apply card_pos.mp
    apply lt_of_lt_of_le _ (hmax _ (mem_powerset.mpr (inter_subset_left (s₂:=D x))))
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine ⟨g U,filter_subset _ _,he,?_,?_⟩
  · intro x hx y hy
    exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  let a := ∑ t ∈ V, f t*efOcc X D t
  have ha : a*X.card = ∑ x ∈ X, ∑ t ∈ V ∩ D x, f t := by
    unfold a
    rw [efOcc.sum,div_mul_cancel₀ _ (by exact_mod_cast (card_pos.mpr hx).ne')]
  have h1 := efExp_lower X (fun x => ∑ t ∈ V ∩ D x, f t) ha.le
  have h2 := efMask_upper X D V f (fun W hw => Nat.cast_le.mpr (hmax W hw))
    (Nat.cast_nonneg (α:=ℝ) (g U).card)
  rw [sum_sub_distrib,Real.exp_sub,←mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  exact h1.trans h2

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

lemma efHeavy (S : Finset ℕ) (hd : ∀ x ∈ X, (D x).card ≤ k) (hm : 0 < x) :
    ((S.filter (fun t => x^4 < efOcc X D t)).card:ℝ) ≤ (x⁻¹)^4*k := by
  rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  let U := S.filter (fun t => x^4 < efOcc X D t)
  rw [←nsmul_eq_mul,←sum_const]
  exact le_trans (sum_le_sum (s:=U) (fun t ht => (mem_filter.mp ht).2.le))
    (efOcc.total _ hd)

lemma efSmall (hx : X.Nonempty) (hm : 0 < x)
    (hs : ∀ t ∈ V, 0 < efOcc X D t ∧ efOcc X D t ≤ x^4) :
    ∃ Y : Finset α, Y ⊆ X ∧ Y.Nonempty ∧
      (∀ a ∈ Y, ∀ b ∈ Y, V ∩ D a = V ∩ D b) ∧
      X.card ≤ (Y.card:ℝ)*Real.exp (4*x* ∑ t ∈ V, Real.sqrt (efOcc X D t)) := by
  obtain ⟨Y,hy,hy',hh,h1⟩ :=
    efCommon_mask hx D V (fun t => 3*Real.log (efRoot (efOcc X D t)))
  refine ⟨Y,hy,hy',hh,h1.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  obtain ⟨hp,hp'⟩ := hs t ht
  apply (efWeight hp).trans
  have he : efRoot (efOcc X D t) ≤ x := by
    by_contra! h
    exact (pow_lt_pow_left₀ h hm.le (by decide : (4:ℕ) ≠ 0)).not_ge
      ((efRoot.four hp.le).le.trans hp')
  rw [←efRoot.square,pow_succ' _ 2,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num))
    (sq_nonneg _)

lemma efSupport (hx : X.Nonempty) (S : Finset ℕ)
    (hd : ∀ a ∈ X, (D a).card ≤ k) (hm : 0 < x) :
    ∃ U : Finset ℕ, U ⊆ S ∧
      (U.card:ℝ) ≤ (1+(x⁻¹)^4)*k ∧
      ∃ Y : Finset α, Y ⊆ X ∧ Y.Nonempty ∧ (∀ a ∈ Y, S ∩ D a ⊆ U) ∧
      X.card ≤ (Y.card:ℝ)*Real.exp (4*x* ∑ t ∈ S, Real.sqrt (efOcc X D t)) := by
  let V := S.filter (fun t => 0 < efOcc X D t ∧ efOcc X D t ≤ x^4)
  let Z := S.filter (fun t => x^4 < efOcc X D t)
  obtain ⟨Y,hy,hy',hh,h1⟩ := efSmall (V:=V) (D:=D) hx hm
    (fun _ ht => (mem_filter.mp ht).2)
  obtain ⟨a,ha⟩ := hy'
  refine ⟨(V ∩ D a) ∪ Z,union_subset
    ((inter_subset_left).trans (filter_subset _ _)) (filter_subset _ _),?_,Y,hy,⟨a,ha⟩,?_,?_⟩
  · have h2 := (card_le_card (s:=V ∩ D a) inter_subset_right).trans (hd a (hy ha))
    have h3 := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (V ∩ D a) Z)
    rw [Nat.cast_add] at h3
    rw [add_mul,one_mul]
    exact h3.trans (add_le_add (Nat.cast_le.mpr h2) (efHeavy S hd hm))
  · intro b hb t ht
    obtain ⟨ht,ht'⟩ := mem_inter.mp ht
    rcases lt_or_ge (x^4) (efOcc X D t) with h2|h2
    · exact mem_union_right _ (mem_filter.mpr ⟨ht,h2⟩)
    apply mem_union_left
    rw [←hh _ hb _ ha]
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨ht,efOcc.pos (hy hb) ht',h2⟩,ht'⟩
  apply h1.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Real.sqrt_nonneg _)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

noncomputable def efCap (r w : ℕ) (ε : ℝ) : ℝ := 1 + (64*(r:ℝ)^2*w / ε)^4

lemma ef_concentrate [Nonempty ι]
    (hd : ∀ x ∈ X, (D x).card ≤ k) (hw : ∀ x ∈ X, (W x).card ≤ w*k)
    (hr : R ⊆ efBox (fun _ => X)) (hn : R.Nonempty)
    (he : ∀ x ∈ R, ∀ i, ∀ t ∈ S, t ∈ D (x i) → ∃ j, i ≠ j ∧ t ∈ W (x j))
    (hw' : 1 ≤ w) (hε : 0 < ε) :
    ∃ U : Finset ℕ, U ⊆ S ∧ (U.card:ℝ) ≤ efCap (Fintype.card ι) w ε*k ∧
      ∃ Y : Finset α, Y ⊆ X ∧ Y.Nonempty ∧ (∀ a ∈ Y, S ∩ D a ⊆ U) ∧
      (R.card:ℝ)^4 ≤ ((X.card:ℝ)^3 * (Y.card*Real.exp (ε*k)))^(Fintype.card ι) := by
  obtain ⟨T,ht⟩ := efPeak.exists hr hn
  obtain ⟨i,hi⟩ := ht.large hr
  let r := Fintype.card ι
  have hr' : 0 < r := Fintype.card_pos
  let m := ε/(64*(r:ℝ)^2*w)
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨U,hu,hc,Y,hy,hy',hc',hh⟩ :=
    efSupport (D:=D) (ht.row i) S (fun x hx => hd x (ht.rows i hx)) hm
  refine ⟨U,hu,?_,Y,hy.trans (ht.rows _),hy',hc',hi.trans ?_⟩
  · unfold m r at hc
    rwa [inv_div] at hc
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (ht.total i hw (fun x hx => he x hx i))
    (by positivity : 0 ≤ 4*m)).trans
  change 4*m*(16*(r:ℝ)^2*w*k) ≤ ε*k
  unfold m
  exact le_of_eq (by field_simp; ring)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

variable {B : Finset ℕ} {h C l : ℕ} {r' : ι → ℝ} {σ : ι → ℤ}

lemma efNearest (x : ℝ) (z : ℤ) : |x - epfRound x| ≤ |x-z| := by
  by_cases hh : epfRound x = z
  · rw [hh]
  have h1 : (1:ℝ) ≤ |(epfRound x:ℝ) - z| := by
    have hc : (0:ℤ) < |epfRound x-z| := abs_pos.mpr (sub_ne_zero.mpr hh)
    exact_mod_cast (show (1:ℤ) ≤ |epfRound x-z| by omega)
  have he : |(epfRound x:ℝ) - z| ≤ |x-z|+|x-epfRound x| := by
    convert abs_sub (x-z) (x-epfRound x) using 1
    congr 1
    ring
  linarith only [h1,he,epfRound_err x]

lemma efSign_near (x : ℝ) (s z : ℤ) (hs : |s| = 1) :
    |x - epfRound x| ≤ |(s:ℝ)*x-z| := by
  rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp hs with rfl|rfl
  · simpa using efNearest x z
  have he : |((-1:ℤ):ℝ)*x-z| = |x-((-z:ℤ):ℝ)| := by
    rw [←abs_neg (((-1:ℤ):ℝ)*x-z)]
    push_cast
    congr 1
    ring
  rw [he]
  exact efNearest x _

lemma efSum_near (f : ι → ℝ) (g : ι → ℤ) (i : ι)
    (hq : 0 ≤ q) (hx : x*|∑ j, f j| ≤ q) (hx' : 0 ≤ x)
    (hh : ∀ j, i ≠ j → x*|f j-g j| ≤ q) :
    ∃ z : ℤ, x*|f i-z| ≤ (Fintype.card ι+1)*q := by
  let V := univ.erase i
  have h1 := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs
    (fun j => f j - g j) V) hx'
  rw [mul_sum] at h1
  have h2 := h1.trans (sum_le_sum (g:=fun _ => q)
    (fun j hj => hh j (mem_erase.mp hj).1.symm))
  rw [sum_const,nsmul_eq_mul] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_univ V)) hq)
  refine ⟨-(∑ j ∈ V, g j),?_⟩
  have he : f i - ((-(∑ j ∈ V, g j):ℤ):ℝ) = (∑ j, f j) - ∑ j ∈ V, (f j - g j) := by
    push_cast
    rw [sum_sub_distrib,←sum_erase_add _ _ (mem_univ i)]
    unfold V
    ring
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_sub _ _) hx').trans
  linarith only [hx,h3]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

variable {B : Finset ℕ} {h C l : ℕ} {r' : ι → ℝ} {σ : ι → ℤ}

def efClose (σ : ι → ℤ) (v : ℕ) (f : ι → ℝ) : Prop :=
  (2:ℝ)^v*|∑ i, σ i*f i| ≤ 1

lemma efRemainder (σ : ι → ℤ) (f : ι → ℝ) (i : ι) (d t h : ℕ)
    (hs : ∀ j, |σ j| = 1) (hv : t+h ≤ v) (hf : efClose σ v f)
    (hh : ∀ j, i ≠ j → (2:ℝ)^(t+h)*|epfRem d t (f j)| ≤ epfQ d t) :
    (2:ℝ)^(t+h)*|epfRem d t (f i)| ≤ (Fintype.card ι+1)*epfQ d t := by
  let Q : ℝ := epfQ d t
  let r (j : ι) := (σ j:ℝ)*(Q*f j)
  let g (j : ι) := σ j*epfRound (Q*f j)
  have he : ∑ j, r j = Q*∑ j, σ j*f j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold r; ring
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have h1 : (2:ℝ)^(t+h)*|∑ j, r j| ≤ Q := by
    rw [he,abs_mul,abs_of_nonneg hQ,mul_left_comm]
    apply mul_le_of_le_one_right hQ
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hv)
      (abs_nonneg _)).trans hf
  have h2 (j) (hj : i ≠ j) : (2:ℝ)^(t+h)*|r j - g j| ≤ Q := by
    unfold r g
    rw [Int.cast_mul,←mul_sub,abs_mul,←Int.cast_abs,hs,Int.cast_one,one_mul]
    exact hh _ hj
  obtain ⟨z,hz⟩ := efSum_near r g i hQ h1 (by positivity) h2
  exact (mul_le_mul_of_nonneg_left (efSign_near (Q*f i) (σ i) z (hs i))
    (by positivity : 0 ≤ (2:ℝ)^(t+h))).trans hz

def efWidth (B : Finset ℕ) (r w : ℕ) : Prop :=
  ∀ d ∈ B, 2*d*d*(r+1) ≤ 2^w

lemma efCompanion (hr : ∀ d ∈ B, 2 ≤ d) (hw : efWidth B (Fintype.card ι) w)
    (σ : ι → ℤ) (f : ι → ℝ) (i : ι) (hs : ∀ j, |σ j| = 1)
    (hv : t+w ≤ v) (hf : efClose σ v f)
    (ht : t ∈ epfSupport B u v (f i)) :
    ∃ j, i ≠ j ∧ ∃ y ∈ epfSupport B u v (f j), t ≤ y ∧ y < t+w := by
  by_contra! h
  obtain ⟨hu,d,hd,n,rfl,hn⟩ := mem_filter.mp ht
  let t := epfTime d n
  have hd' := hr d hd
  have h1 (j) (hj : i ≠ j) : ecQuiet (epfSupport B u v (f j)) t (t+w) :=
    fun y hy hy' => h j hj y hy hy'
  have h2 := efRemainder σ f i d t w hs hv hf
    (fun j hj => ecQuiet.rem hd' hd (h1 _ hj) (mem_Ico.mp hu).1 hv (Nat.le_add_right _ _))
  have h3 : 1 ≤ 2*(d:ℝ)*|epfRem d t (f i)| := by
    rw [epfRem,show epfQ d t = d^n from epfQ_time hd' n,Nat.cast_pow]
    exact ecFires_rem d n hn
  have h4 : 2*(d:ℝ)*d*(Fintype.card ι+1) ≤ 2^w := by exact_mod_cast hw d hd
  have h5 : 2*(d:ℝ)*(Fintype.card ι+1)*epfQ d t < 2^(t+w) := by
    rw [pow_add]
    linarith only [mul_lt_mul_of_pos_left (epfQ_lt_real hd' t)
      (show 0 < 2*(d:ℝ)*(Fintype.card ι+1) by positivity),
      mul_le_mul_of_nonneg_left h4 (show 0 ≤ (2:ℝ)^t by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*(d:ℝ) by positivity),
    mul_le_mul_of_nonneg_left h3 (show 0 ≤ (2:ℝ)^(t+w) by positivity),h5]

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

variable {B : Finset ℕ} {h C l : ℕ} {r' : ι → ℝ} {σ : ι → ℤ}

def efBefore (w : ℕ) (Z : Finset ℕ) :=
  Z.biUnion (fun y => Icc (y+1-w) y)

lemma efBefore.mem (hy : n ∈ Z) (hl : t ≤ n) (hu : n < t+w) :
    t ∈ efBefore w Z :=
  mem_biUnion.mpr ⟨n,hy,mem_Icc.mpr ⟨by omega,hl⟩⟩

lemma efBefore.card (w : ℕ) (Z : Finset ℕ) : (efBefore w Z).card ≤ w*Z.card := by
  apply card_biUnion_le.trans
  rw [mul_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i _
  rw [Nat.card_Icc]
  omega

lemma efWidth.exists (B : Finset ℕ) :
    ∃ C : ℕ, ∀ r : ℕ, efWidth B r (C+Nat.log 2 (r+1)+1) := by
  let C := B.sup (fun d => 2*d*d)
  refine ⟨C,?_⟩
  intro r d hd
  rw [add_assoc,pow_add]
  exact Nat.mul_le_mul ((le_sup (f:=fun d => 2*d*d) hd).trans Nat.lt_two_pow_self.le)
    (Nat.lt_pow_succ_log_self (by decide) _).le

lemma efExtend {x' : α}
    (hf : Ico u (v+1-w) ∩ D x' ⊆ S) (hx : D x' ⊆ Ico u v) :
    D x' ⊆ S ∪ Ico (max u (v+1-w)) v := by
  intro t ht
  obtain ⟨h1,h2⟩ := mem_Ico.mp (hx ht)
  rcases lt_or_ge t (v+1-w) with h|h
  · exact mem_union_left _ (hf (mem_inter.mpr ⟨mem_Ico.mpr ⟨h1,h⟩,ht⟩))
  exact mem_union_right _ (mem_Ico.mpr ⟨max_le h1 h,h2⟩)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

variable {B : Finset ℕ} {h C l : ℕ} {r' : ι → ℝ} {σ : ι → ℤ}

lemma efAngular [Nonempty ι] {X : Finset ℝ} {R : Finset (ι → ℝ)}
    (hr : ∀ d ∈ B, 2 ≤ d) (hw : efWidth B (Fintype.card ι) w) (hw' : 1 ≤ w)
    (hx : ∀ x ∈ X, (epfSupport B u v x).card ≤ k)
    (hs : ∀ i, |σ i| = 1) (hR : R ⊆ efBox (fun _ => X)) (hn : R.Nonempty)
    (hf : ∀ f ∈ R, efClose σ v f) (hε : 0 < ε) :
    ∃ U : Finset ℕ, U ⊆ Ico u v ∧ (U.card:ℝ) ≤ efCap (Fintype.card ι) w ε*k+w ∧
      ∃ Y : Finset ℝ, Y ⊆ X ∧ Y.Nonempty ∧ (∀ x ∈ Y, epfSupport B u v x ⊆ U) ∧
      (R.card:ℝ)^4 ≤ ((X.card:ℝ)^3 * (Y.card*Real.exp (ε*k)))^(Fintype.card ι) := by
  let W (x : ℝ) := efBefore w (epfSupport B u v x)
  have he (f) (hf' : f ∈ R) (i) (t) (ht : t ∈ Ico u (v+1-w))
      (hs' : t ∈ epfSupport B u v (f i)) :
      ∃ j, i ≠ j ∧ t ∈ W (f j) := by
    have hh := (mem_Ico.mp ht).2
    obtain ⟨j,hj,y,hy,hy',hy''⟩ := efCompanion hr hw σ f i hs (by omega) (hf _ hf') hs'
    exact ⟨j,hj,efBefore.mem hy hy' hy''⟩
  have hw'' (x) (hx' : x ∈ X) : (W x).card ≤ w*k :=
    (efBefore.card _ _).trans (Nat.mul_le_mul_left _ (hx _ hx'))
  obtain ⟨U,hu,hc,Y,hy,hy',ha,hb⟩ :=
    ef_concentrate hx hw'' hR hn he hw' hε
  let Z := Ico (max u (v+1-w)) v
  refine ⟨U ∪ Z,?_,?_,Y,hy,hy',?_,hb⟩
  · intro j hj
    rcases mem_union.mp hj with h|h
    · obtain ⟨h1,h2⟩ := mem_Ico.mp (hu h)
      exact mem_Ico.mpr ⟨h1,by omega⟩
    obtain ⟨h1,h2⟩ := mem_Ico.mp h
    exact mem_Ico.mpr ⟨(le_max_left _ _).trans h1,h2⟩
  · have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le U Z)
    rw [Nat.cast_add] at hh
    exact hh.trans (add_le_add hc (Nat.cast_le.mpr (by unfold Z; rw [Nat.card_Ico]; omega)))
  exact fun x hx' => efExtend (ha _ hx') (filter_subset _ _)

end
end

section

section
open Finset Filter
open scoped Classical
variable {α β ι : Type} [Fintype ι] {X Y : Finset α} {T U : ι → Finset α}
    {R : Finset (ι → α)} {P Q : α → Prop} {i j : ι} {S V Z : Finset ℕ}
    {D W : α → Finset ℕ} {a b c d p q x y z τ ε : ℝ} {k n r m w u v t : ℕ}

lemma efPeel {C : ℝ} (f : α → Finset ℕ) (X : Finset α) (S : Finset ℕ)
    (hy : ∀ Y : Finset α, Y ⊆ X → Y.Nonempty →
      ∃ U : Finset ℕ, U ⊆ S ∧ (U.card:ℝ) ≤ C ∧
        ∃ Z : Finset α, Z ⊆ Y ∧ (∀ x ∈ Z, f x ⊆ U) ∧ y*Y.card ≤ Z.card)
    (m : ℕ) :
    ∃ V : Finset (Finset ℕ), V.card ≤ m ∧
      (∀ U ∈ V, U ⊆ S ∧ (U.card:ℝ) ≤ C) ∧
      ∃ Y : Finset α, Y ⊆ X ∧ (Y.card:ℝ) ≤ Real.exp (-(y*m))*X.card ∧
        ∀ x ∈ X, x ∉ Y → ∃ U ∈ V, f x ⊆ U := by
  induction m with
  | zero =>
    exact ⟨∅,by simp,by simp,X,Subset.rfl,by simp,by simp +contextual⟩
  | succ m ih =>
    obtain ⟨V,hv,hv',Y,hh,hc,h⟩ := ih
    rcases Y.eq_empty_or_nonempty with h0|h0
    · exact ⟨V,hv.trans (Nat.le_succ _),hv',Y,hh,by rw [h0,card_empty,Nat.cast_zero]; positivity,h⟩
    obtain ⟨U,hu,hu',Z,hz,he,hb⟩ := hy Y hh h0
    refine ⟨insert U V,(card_insert_le _ _).trans (Nat.add_le_add_right hv _),?_,Y \ Z,sdiff_subset.trans hh,?_,?_⟩
    · intro W hw
      rcases mem_insert.mp hw with rfl|hw
      · exact ⟨hu,hu'⟩
      exact hv' _ hw
    · have h1 : ((Y \ Z).card:ℝ) ≤ Real.exp (-y)*Y.card := by
        rw [card_sdiff_of_subset hz,Nat.cast_sub (card_le_card hz)]
        linarith only [hb,mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y))
          (Nat.cast_nonneg (α:=ℝ) Y.card)]
      apply h1.trans
      apply le_trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le)
      rw [←mul_assoc,←Real.exp_add,Nat.cast_add_one]
      exact le_of_eq (by congr 2; ring)
    intro x hx hn
    by_cases hz : x ∈ Z
    · exact ⟨U,mem_insert_self _ _,he _ hz⟩
    obtain ⟨W,hw,hw'⟩ := h _ hx (fun hx' => hn (mem_sdiff.mpr ⟨hx',hz⟩))
    exact ⟨W,mem_insert_of_mem hw,hw'⟩

end
end
