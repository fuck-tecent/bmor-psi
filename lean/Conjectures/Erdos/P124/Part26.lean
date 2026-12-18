import Conjectures.Erdos.P124.Part25
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPFMiddle
open Finset Filter
open scoped Classical

variable {a b k E t s u v N m h J : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y z w R L γ ε : ℝ}

lemma epf_count_mono_right (S : Finset ℕ) (u : ℕ) (h : t ≤ v) :
    epfCount S u t ≤ epfCount S u v := by
  unfold epfCount
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hl,hu,hh⟩ := epf_slice_mem.mp hi
  exact epf_slice_mem.mpr ⟨hl,hu.trans_le h,hh⟩

lemma epf_sharpen_to (he : 0 < ε) (h : t ∈ epfSharpen u v U ε T)
    (hm : t+m ≤ v) (hn : m ≤ N) :
    epfCount U t (t+m) ≤ (11/ε)*epfCount T t (t+N) := by
  rcases Nat.eq_zero_or_pos m with rfl|hp
  · rw [Nat.add_zero,epf_count_sum,Ico_self,sum_empty]
    exact mul_nonneg (by positivity) (epf_count_nonneg _ _ _)
  have hh := (epf_sharpen_mem h).2.2 _ (by omega : t < t+m) hm
  rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm _ ε]
  exact hh.le.trans (mul_le_mul_of_nonneg_left (epf_count_mono_right _ _
    (Nat.add_le_add_left hn _)) (by norm_num))

def epfBitLen (m : ℕ) := Nat.log 2 m + 2

lemma epf_bitlen_lo (m : ℕ) : 2*m ≤ 2^epfBitLen m := by
  have hh := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le
  rw [epfBitLen,pow_succ']
  exact Nat.mul_le_mul_left _ hh

lemma epf_bitlen_hi (hm : 0 < m) : 2^epfBitLen m ≤ 4*m := by
  rw [epfBitLen,pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hm.ne')

lemma epf_bitlen_tend : Tendsto epfBitLen atTop atTop := by
  exact tendsto_atTop_mono (fun x => Nat.le_add_right _ _) epf_nat_log_tend

lemma epf_bitlen_dom (k : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * (epfBitLen n:ℝ)^k ≤ n := by
  filter_upwards [epf_dom_log k (|A| * 2^k)] with n he
  rw [mul_assoc,← mul_pow] at he
  refine le_trans (mul_le_mul (le_abs_self A) (pow_le_pow_left₀ (by positivity) ?_ _)
    (by positivity) (abs_nonneg _)) he
  unfold epfBitLen
  push_cast
  linarith

lemma epf_bitlen_exp {m h : ℕ} (hm : m ≤ 2^h) :
    (m:ℝ) ≤ Real.exp h := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hh := pow_le_pow_left₀ (by norm_num) he h
  rw [← Real.exp_nat_mul,mul_one] at hh
  exact (by exact_mod_cast hm : (m:ℝ) ≤ 2^h).trans hh

lemma epf_middle (a b k E J : ℕ) (C : Finset α) (H : epfAxes a b) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, epfRecord a b m → ∀ {U T : Finset ℕ} {u v N : ℕ} {S : Finset ℝ},
    epfRoute a b k E U u N S C → v ≤ N → epfWits u v S T →
      epfThin U T v J (epfGamma C k) →
      ∀ s, epfCount (epfSharpen u v U ε T) s (s+2^m) ≤ 2*m + epfTickCap a *
        Real.exp (2*(C.card+k*(11/ε)*(4*m)/(epfBitLen m:ℝ)^3)) := by
  filter_upwards [epf_bitlen_tend.eventually (epf_initial a b k E J C H),
    eventually_ge_atTop (E+8)] with m h₁ hm
  intro hr U T u v N S F hv hw hu s
  let d := m+(E+8)
  let h := epfBitLen m
  have hp : (0:ℝ) < h := by dsimp [h,epfBitLen]; positivity
  have hd : d ≤ 2*m := by dsimp [d]; omega
  have hd' := hd.trans (epf_bitlen_lo m)
  have h₂ (t) (ht : t ∈ epfSharpen u v U ε T) (ht' : t+d ≤ v) :
      epfCount U t (t+d) ≤ (11/ε)*(4*m)/(h:ℝ)^4 := by
    refine (epf_sharpen_to he ht ht' hd').trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [le_div_iff₀ (by positivity)]
    exact (h₁ F hv hw hu t).trans (by exact_mod_cast epf_bitlen_hi (show 0 < m by omega))
  have h₃ := F.record_bound H hr hv (hw.subset (epf_sharpen_subset he.le)) h₂ hp.le s
  refine h₃.trans (add_le_add (by exact_mod_cast hd) (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg _)))
  rw [Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add
  · rw [mul_assoc]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one]
    exact epf_bitlen_exp hd'
  · change (h:ℝ)*(k*(11/ε*(4*m)/(h:ℝ)^4)) ≤ k*(11/ε)*(4*m)/(h:ℝ)^3
    apply le_of_eq
    field_simp

end EPFMiddle

section EPFThinning
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m h J : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y z w R L γ ε D A B P : ℝ}

lemma epf_log_thin (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hy : 0 ≤ y) (hz : 1 ≤ z) (hw : 0 ≤ w) (h' : w ≤ Real.exp z)
    (h : x ≤ A*(2*w+P*Real.exp (B+y))) :
    Real.log (1+x) ≤ (1+A*(2+P)+B)*z+y := by
  have he : 1 ≤ Real.exp (B+y) := Real.one_le_exp_iff.mpr (by positivity)
  have he' : 1 ≤ Real.exp z := Real.one_le_exp_iff.mpr (by linarith)
  have hp := one_pos.trans_le he
  have hu := one_pos.trans_le he'
  have h₁ : 1+x ≤ (1+A*(2+P))*Real.exp z*Real.exp (B+y) := by
    have hh := mul_le_mul he' he zero_le_one hu.le
    have h₃ := mul_le_mul_of_nonneg_right he' hp.le
    have h₂ : 2*w+P*Real.exp (B+y) ≤ (2+P)*(Real.exp z*Real.exp (B+y)) := by
      linarith [mul_le_mul_of_nonneg_left h₃ hP,mul_le_mul_of_nonneg_left he hu.le]
    linarith [mul_le_mul_of_nonneg_left h₂ hA]
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine h₁.trans ?_
  have h₂ : 1+A*(2+P) ≤ Real.exp (A*(2+P)) := by linarith [Real.add_one_le_exp (A*(2+P))]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hu.le) hp.le).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ A*(2+P))]

lemma epf_log_small (D A B : ℝ) (hd : 0 < D) :
    ∀ᶠ m : ℕ in atTop,
    D*epfBitLen m*(A*epfBitLen m+B*m/(epfBitLen m:ℝ)^3) ≤ m := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp epf_bitlen_tend
  filter_upwards [epf_bitlen_dom 2 (2*D*A),ht.eventually (eventually_ge_atTop (2*D*B))]
    with m h₁ h₂
  let z := (epfBitLen m:ℝ)
  have hz : 1 ≤ z := by dsimp [z,epfBitLen]; push_cast; linarith
  have hp := one_pos.trans_le hz
  change 2*D*B ≤ z at h₂
  have h₃ : D*z*(B*m/z^3) ≤ m/2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
    have hh := h₂.trans (show z ≤ z^2 by nlinarith)
    nlinarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ (m:ℝ)*z by positivity)]
  change 2*D*A*z^2 ≤ (m:ℝ) at h₁
  change D*z*(A*z+B*m/z^3) ≤ (m:ℝ)
  linarith

noncomputable def epfTwice (u v : ℕ) (U T : Finset ℕ) (ε : ℝ) :=
  epfSharpen u v U ε (epfSharpen u v U ε T)

lemma epf_twice_sub (he : 0 < ε) : epfTwice u v U T ε ⊆ T :=
  Subset.trans (epf_sharpen_subset he.le) (epf_sharpen_subset he.le)

lemma epf_thinning (a b k E J : ℕ) (C : Finset α) (H : epfAxes a b) (he : 0 < ε)
    (hd : 0 < D) :
    ∀ᶠ m : ℕ in atTop, epfRecord a b m → ∀ {U T : Finset ℕ} {u v N : ℕ} {S : Finset ℝ},
    epfRoute a b k E U u N S C → v ≤ N → epfWits u v S T →
      epfThin U T v J (epfGamma C k) →
      ∀ t ∈ epfTwice u v U T ε, ∀ n : ℕ, n ≤ 2^m → t+n ≤ v →
        D*epfBitLen m*Real.log (1+epfCount U t (t+n)) ≤ m := by
  let A := 11/ε
  let P := (epfTickCap a:ℝ)
  let B := 2*(C.card:ℝ)
  let Y := 8*k*A
  have ha : 0 < A := by dsimp [A]; positivity
  filter_upwards [epf_middle a b k E J C H he,epf_log_small D (1+A*(2+P)+B) Y hd]
    with m h₁ h₂
  intro hr U T u v N S F hv hw hu t ht n hn hn'
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h₂
  have hz : (1:ℝ) ≤ epfBitLen m := by unfold epfBitLen; push_cast; linarith
  apply epf_log_thin (epf_count_nonneg _ _ _) ha.le (by dsimp [B]; positivity)
    (by dsimp [P]; positivity) (by dsimp [Y]; positivity) hz (by positivity)
    (epf_bitlen_exp ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (epf_bitlen_lo _)))
  refine (epf_sharpen_to he ht hn' hn).trans (mul_le_mul_of_nonneg_left ?_ ha.le)
  refine (h₁ hr F hv hw hu t).trans_eq ?_
  unfold Y B P A
  congr 3
  ring

end EPFThinning

section EPFGuard
open Finset
open scoped Classical

variable {a b d k E t s u v N n m l R h J : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}

lemma epf_guard_upper (hd : 2 ≤ d) (hl : d+2 ≤ l)
    (hx : |x| * 2^t ≤ 2) : 2*epfQ d (t+l) * |x| ≤ (2:ℝ)^(2*l) := by
  have hh : (4:ℝ)*d ≤ 2^l := by
    have hu := (Nat.mul_le_mul_left 4 d.lt_two_pow_self.le).trans
      (show 4*2^d ≤ 2^l by rw [mul_comm]; exact (show 2^d*4 = 2^(d+2) by
        rw [pow_add]; norm_num).le.trans (Nat.pow_le_pow_right (by decide) hl))
    exact_mod_cast hu
  have h₁ := mul_le_mul_of_nonneg_right (epfQ_lt_real hd (t+l)).le (abs_nonneg x)
  rw [pow_add] at h₁
  rw [two_mul l,pow_add]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℝ)^l by positivity),
    mul_le_mul_of_nonneg_right hx (show 0 ≤ (d:ℝ)*2^l by positivity)]

lemma epf_guard_near (hd : 2 ≤ d) (hl : d+E+8 ≤ l)
    (hr : 8*l ≤ R) (hx : |x-y| * 2^t ≤ 2) (hy : 1 < |x-y| * 2^(t+l))
    (h : epfAdjacent d (t+l) (t+l) (R-l) E x y) :
    epfNear (epfQ d (t+l)) |x-y| (2*l) (R/2) := by
  obtain ⟨z,hz⟩ := h
  have hh : 1 < (epfQ d (t+l):ℝ)*|x-y| := by
    rw [mul_comm]
    exact hy.trans_le (mul_le_mul_of_nonneg_left (epfQ_ge_real hd _) (abs_nonneg _))
  have hn : x-y ≠ 0 := by intro he; norm_num [he] at hy
  rw [← mul_sub] at hz
  have he : (2:ℝ)^(R/2+2) * E ≤ 2^(R-l) := by
    refine le_trans (mul_le_mul_of_nonneg_left (show (E:ℝ) ≤ 2^E by
      exact_mod_cast E.lt_two_pow_self.le) (by positivity)) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  apply epfNear_of (z:=z) (epfQ_pos hd _) hn
  · simpa using epf_guard_upper hd (by omega : d+2 ≤ l) hx
  refine le_trans ?_ hh.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(R-l))
  have hh' := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ (2:ℝ)^(R/2+2))
  linarith

def epfClear (a b t l R : ℕ) :=
  ¬epfPairWitness a b (t+l) (2*l) (R/2)

lemma epfRoute.clear (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hl : a+E+8 ≤ l) (hr : 8*l ≤ R) (h : epfClear a b t l R)
    (hx : x ∈ S) (hy : y ∈ S) (h₁ : |x-y| * 2^t ≤ 2)
    (h₂ : 1 < |x-y| * 2^(t+l)) :
    F.tag (t+l) (R-l) x ≠ F.tag (t+l) (R-l) y := by
  intro he
  exact h (epfNear_pair (epf_guard_near H.left hl hr h₁ h₂
    (F.near _ _ _ _ hx _ hy he _ (by simp))) (epf_guard_near H.right
    (by have := H.order; omega) hr h₁ h₂ (F.near _ _ _ _ hx _ hy he _ (by simp))))

lemma epfAxes.splitguard (H : epfAxes a b) :
    ∃ D : ℕ, 8 ≤ D ∧ ∀ t s l R h : ℕ, 1 ≤ h → 1 ≤ l →
      D*l*h^3 ≤ R → t+R ≤ s → s ≤ t+2^h →
      epfClear a b t l R ∨ epfClear a b s l R := by
  obtain ⟨D,hD,hh⟩ := epfPair_fallback_nat H.left H.right H.ind
  refine ⟨8*D,by omega,fun t s l R h hh₀ hl h₁ h₂ h₃ => ?_⟩
  have h₄ : D*(2*l)*h^3 ≤ R/2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    nlinarith
  have h₅ : D*(2*l) ≤ D*(2*l)*h^3 := Nat.le_mul_of_pos_right _ (by positivity)
  by_cases hc : epfClear a b t l R
  · exact Or.inl hc
  rw [epfClear,not_not] at hc
  exact Or.inr (fun hs => hh (t+l) (s+l) (2*l) h (R/2) (by omega) hh₀ (by omega)
    ((by omega : s+l-(t+l) ≤ 2^h).trans (Nat.le_mul_of_pos_left _ (by omega))) h₄ hc hs)

end EPFGuard

section EPFGuardCount
open Finset
open scoped Classical

variable {a b d k E t s u v N n m l R h J : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}

def epfSlopeAt (U : Finset ℕ) (G : ℕ → ℝ) (t v : ℕ) (ε : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → t+n ≤ v → ε*epfCount U t (t+n) < G (t+n)-G t

lemma epfRoute.paid (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hl : a+E+8 ≤ l) (hr : 8*l ≤ R) (h : epfClear a b t l R)
    (ht : u ≤ t) (hn : t+R ≤ N) (hx : x ∈ S) (hy : y ∈ S) (hj : epfJump t x y) :
    ∃ i ∈ U, t+l ≤ i ∧ i < t+R := by
  have he : t+l+(R-l) = t+R := by omega
  have h₀ : 1 < |x-y| * 2^(t+l) := hj.1.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _))
  have hh := F.clear H hl hr h hx hy (hj.2.trans (by norm_num)) h₀
  obtain ⟨W,hw,hh'⟩ := F.live (t+l) (R-l) (by omega) (by omega)
  have hw' : 0 < W.card := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hh
    by_cases h₁ : F.tag (t+l) (R-l) x i = 0
    · exact card_pos.mpr ⟨i,hh' _ hy i (by rw [h₁] at hi; exact hi.symm)⟩
    exact card_pos.mpr ⟨i,hh' _ hx i h₁⟩
  rw [he] at hw
  have hpos : 0 < epfCount U (t+l) (t+R) :=
    pos_of_mul_pos_right ((Nat.cast_pos.mpr hw').trans_le hw) (Nat.cast_nonneg _)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨h₁,h₂,h₃⟩ := epf_slice_mem.mp hi
  exact ⟨i,h₃,h₁,h₂⟩

lemma epfRoute.growth (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hl : a+E+8 ≤ l) (hr : 8*l ≤ R) (h : epfClear a b t l R)
    (ht : u ≤ t) (hv : t+l ≤ v) (hn : t+R ≤ N) (hg : epfGauge u v S G)
    (hs : epfSlopeAt U G t v ε) :
    ε*epfCount U t (t+l) < C.card*k*epfCount U (t+l) (t+R) := by
  have hh := F.fixed (by omega : u ≤ t+l) (by omega : t+l+(R-l) ≤ N)
  have he : t+l+(R-l) = t+R := by omega
  rw [he] at hh
  refine (hs l (by omega) hv).trans_le ?_
  rw [← Real.exp_le_exp]
  apply hg.bound t (t+l) ht (by omega) hv
  intro V hV hsep hspan
  have hi : Set.InjOn (F.tag (t+l) (R-l)) V := by
    intro x hx y hy he
    by_contra hne
    exact F.clear H hl hr h (hV hx) (hV hy) (hspan _ hx _ hy) (hsep _ hx _ hy hne) he
  refine le_trans ?_ hh
  apply Nat.cast_le.mpr
  rw [← card_image_of_injOn hi]
  exact card_le_card (image_mono _ hV)

noncomputable def epfGaugeLog (U : Finset ℕ) (t l : ℕ) :=
  Real.log (1+epfCount U t (t+l))

lemma epf_gaugelog_mono (U : Finset ℕ) (t : ℕ) : Monotone (epfGaugeLog U t) := by
  intro l R h
  exact Real.log_le_log (by linarith [epf_count_nonneg U t (t+l)])
    (by linarith [epf_count_mono_right U t (Nat.add_le_add_left h t)])

lemma epf_gaugelog_nonneg (U : Finset ℕ) (t l : ℕ) : 0 ≤ epfGaugeLog U t l :=
  Real.log_nonneg (le_add_of_nonneg_right (epf_count_nonneg _ _ _))

noncomputable def epfIncrement (C : Finset α) (k : ℕ) (ε : ℝ) :=
  Real.log (1+ε/(C.card*k+ε))

lemma epf_inc_pos (C : Finset α) (k : ℕ) (he : 0 < ε) : 0 < epfIncrement C k ε :=
  Real.log_pos (lt_add_of_pos_right _ (by positivity))

lemma epfRoute.increment (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hl : a+E+8 ≤ l) (hr : 8*l ≤ R) (h : epfClear a b t l R)
    (ht : u ≤ t) (hv : t+l ≤ v) (hn : t+R ≤ N) (hg : epfGauge u v S G)
    (hs : epfSlopeAt U G t v ε) (he : 0 < ε) :
    epfGaugeLog U t l + epfIncrement C k ε ≤ epfGaugeLog U t R := by
  have hh := F.growth H hl hr h ht hv hn hg hs
  have hp := (mul_nonneg he.le (epf_count_nonneg _ _ _)).trans_lt hh
  have h₁ := pos_of_mul_pos_right hp (by positivity)
  have h₂ : 1 ≤ epfCount U (t+l) (t+R) := Nat.one_le_cast.mpr (Nat.cast_pos.mp h₁)
  have h₃ := epf_count_nonneg U t (t+l)
  have h₄ := epf_count_nonneg U t (t+R)
  have h₅ := epf_count_add U (by omega : t ≤ t+l) (by omega : t+l ≤ t+R)
  rw [epfGaugeLog,epfIncrement,epfGaugeLog,← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [mul_add,mul_one,← h₅,← add_assoc]
  apply add_le_add le_rfl
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

end EPFGuardCount

section EPFWalk
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}

lemma epf_walk (P : ℕ → ℝ) (hp : ∀ i, 0 ≤ P i) (hx : 0 < x)
    (hw : 0 < W) (hs : ∀ i, A ≤ i → i+W ≤ m → P i+x ≤ P (i+W)) :
    ((m:ℝ)-A-W)*x ≤ W*P m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : m ≤ A+W
    · have h₁ : (m:ℝ) ≤ A+W := by exact_mod_cast h
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le)
        (mul_nonneg (Nat.cast_nonneg _) (hp _))
    let i := m-W
    have hh : i+W = m := by dsimp [i]; omega
    have h₁ : (i:ℝ)+W = m := by exact_mod_cast hh
    have h₂ := hs i (by omega) hh.le
    rw [hh] at h₂
    have h₃ := ih i (by omega) fun j ha hb => hs j ha (by omega)
    linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) W),
      congrArg (fun z : ℝ => z*x) h₁]

lemma epf_walk_lower (P : ℕ → ℝ) (hp : ∀ i, 0 ≤ P i) (hx : 0 < x)
    (hw : 0 < W) (hm : 2*(A+W) ≤ m)
    (hs : ∀ i, A ≤ i → i+W ≤ m → P i+x ≤ P (i+W)) : (m:ℝ)*x ≤ 2*W*P m := by
  have hh := epf_walk P hp hx hw hs
  have hm' : (2:ℝ)*(A+W) ≤ m := by exact_mod_cast hm
  linarith [mul_le_mul_of_nonneg_right hm' hx.le]

lemma epf_walk_width (D A : ℕ) :
    ∃ B : ℕ, 0 < B ∧ ∀ m h : ℕ, h ≤ A*(m+1)^3 → D*h^3 ≤ 2^(B*epfBitLen m) := by
  let B := D*A^3
  refine ⟨B+9,by omega,fun m h hh => ?_⟩
  have h₁ := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hh 3)
  rw [mul_pow,← mul_assoc,← pow_mul] at h₁
  refine h₁.trans ?_
  rw [add_mul,pow_add,mul_comm 9,pow_mul 2 (epfBitLen m)]
  exact Nat.mul_le_mul (B.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (by unfold epfBitLen; omega))))
    (Nat.pow_le_pow_left ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold epfBitLen; omega))) 9)

lemma epf_walk_wide (A B : ℕ) : ∀ᶠ m : ℕ in atTop, 2*(A+B*epfBitLen m) ≤ m := by
  filter_upwards [epf_dom_log_nat 1 (2*(A+2*B))] with m he
  rw [pow_one] at he
  unfold epfBitLen
  nlinarith

def epfSplit (a b D : ℕ) : Prop :=
  ∀ t s l R h : ℕ, 1 ≤ h → 1 ≤ l → D*l*h^3 ≤ R → t+R ≤ s → s ≤ t+2^h →
      epfClear a b t l R ∨ epfClear a b s l R

lemma epfSplit.step (hd : epfSplit a b D) (hD : 8 ≤ D)
    (hh : 1 ≤ h) (hw : D*h^3 ≤ 2^W)
    (h₁ : t+2^m ≤ s) (h₂ : s ≤ t+2^h) {i : ℕ} (hi : i+W ≤ m) :
    8*2^i ≤ 2^(i+W) ∧
      (epfClear a b t (2^i) (2^(i+W)) ∨ epfClear a b s (2^i) (2^(i+W))) := by
  have hp : D*2^i*h^3 ≤ 2^(i+W) := by
    rw [mul_right_comm,pow_add,mul_comm (2^i)]
    exact Nat.mul_le_mul_right _ hw
  refine ⟨le_trans (Nat.mul_le_mul_right _ hD)
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans hp),?_⟩
  exact hd t s _ _ _ hh (Nat.two_pow_pos i) hp
    ((Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hi) _).trans h₁) h₂

lemma epfRoute.walk (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hd : epfSplit a b D) (hD : 8 ≤ D) (hh : 1 ≤ h) (hw : D*h^3 ≤ 2^W)
    (hw' : 0 < W) (hm : 2*(a+E+8+W) ≤ m)
    (h₁ : t+2^m ≤ s) (h₂ : s ≤ t+2^h) (ht : u ≤ t) (hn : s+2^m ≤ v)
    (hv : v ≤ N) (hg : epfGauge u v S G)
    (ht' : epfSlopeAt U G t v ε) (hs' : epfSlopeAt U G s v ε) (he : 0 < ε) :
    (m:ℝ)*epfIncrement C k ε ≤ 2*W*(epfGaugeLog U t (2^m)+epfGaugeLog U s (2^m)) := by
  let P := fun i => epfGaugeLog U t (2^i)+epfGaugeLog U s (2^i)
  apply epf_walk_lower P (fun _ => add_nonneg (epf_gaugelog_nonneg _ _ _)
    (epf_gaugelog_nonneg _ _ _)) (epf_inc_pos _ _ he) hw' hm
  intro i hi hi'
  have hl := hi.trans i.lt_two_pow_self.le
  obtain ⟨hr,hh'⟩ := hd.step hD hh hw h₁ h₂ hi'
  have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) hi'
  have h₄ := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right i W)
  dsimp [P]
  rcases hh' with h|h
  · have hh := F.increment H hl hr h ht (by omega) (by omega) hg ht' he
    linarith [epf_gaugelog_mono U s h₄]
  · have hh := F.increment H hl hr h (by omega) (by omega) (by omega) hg hs' he
    linarith [epf_gaugelog_mono U t h₄]

end EPFWalk

section EPFApart
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}

structure epfActive (G : ℕ → ℝ) (u v : ℕ) (S : Finset ℝ) (U T : Finset ℕ)
    (J : ℕ) (γ ε : ℝ) : Prop where
  gauge : epfGauge u v S G
  wits : epfWits u v S T
  thin : epfThin U T v J γ
  slope : ∀ t ∈ T, epfSlopeAt U G t v ε

lemma epf_exclude {p X Y : ℝ} {B : ℕ} (hm : 0 < m)
    (hb : 0 < B) (hp : 0 < p) (h₁ : (m:ℝ)*p ≤ 2*((B*n:ℕ):ℝ)*(X+Y))
    (h₂ : (8*B/p)*n*X ≤ m) (h₃ : (8*B/p)*n*Y ≤ m) : False := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp] at h₂ h₃
  rw [Nat.cast_mul] at h₁
  linarith [show 0 < (m:ℝ)*p by positivity]

lemma epf_apart_record (a b k E J A : ℕ) (C : Finset α) (H : epfAxes a b) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, epfRecord a b m → ∀ {U T : Finset ℕ} {u v N : ℕ}
      {S : Finset ℝ} {G : ℕ → ℝ},
    epfRoute a b k E U u N S C → v ≤ N → epfActive G u v S U T J (epfGamma C k) ε →
      ∀ t ∈ epfTwice u v U T ε, ∀ s ∈ epfTwice u v U T ε, ∀ h : ℕ,
      1 ≤ h → h ≤ A*(m+1)^3 → t+2^m ≤ s → s ≤ t+2^h → s+2^m ≤ v → False := by
  obtain ⟨D,hD,hd⟩ := H.splitguard
  obtain ⟨B,hB,hb⟩ := epf_walk_width D A
  have hp := epf_inc_pos C k he
  have h₀ : 0 < 8*B/epfIncrement C k ε := by positivity
  filter_upwards [epf_thinning a b k E J C H he h₀,epf_walk_wide (a+E+8) B,
    eventually_gt_atTop 0] with m h₁ hm hm'
  intro hr U T u v N S G F hv act t ht s hs h hh hh' ha ha' hn
  have ht' : t ∈ T := epf_twice_sub he ht
  have hs' : s ∈ T := epf_twice_sub he hs
  have hw : 0 < B*epfBitLen m := by unfold epfBitLen; positivity
  have h₂ := F.walk H hd hD hh (hb m h hh') hw hm ha ha' (act.wits t ht').1 hn hv
    act.gauge (act.slope t ht') (act.slope s hs') he
  have h₃ := h₁ hr F hv act.wits act.thin
  have hr₀ := Nat.two_pow_pos m
  exact epf_exclude hm' hB hp h₂ (h₃ t ht _ le_rfl (by omega)) (h₃ s hs _ le_rfl hn)

lemma epf_apart (a b k E J : ℕ) (C : Finset α) (H : epfAxes a b) (he : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ {U T : Finset ℕ} {u v N : ℕ} {S : Finset ℝ} {G : ℕ → ℝ},
    epfRoute a b k E U u N S C → v ≤ N → epfActive G u v S U T J (epfGamma C k) ε →
      ∀ t ∈ epfTwice u v U T ε, ∀ s ∈ epfTwice u v U T ε, ∀ y : ℕ, Y ≤ y →
      t+2^y ≤ s → s ≤ t+2^(2*(y+1)) → s+2^y ≤ v → False := by
  obtain ⟨A,hA,hrec⟩ := H.records
  obtain ⟨M,hM⟩ := eventually_atTop.1 (epf_apart_record a b k E J (2*(A+1)) C H he)
  refine ⟨A*(M+1)^3+A+1,by omega,?_⟩
  intro U T u v N S G F hv act t ht s hs y hy h₁ h₂ h₃
  obtain ⟨m,hm,hm',hr⟩ := hrec y (by omega)
  have hm₀ : M ≤ m := by
    by_contra! hmt
    have hh' := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega : m+1 ≤ M+1) 3)
    omega
  have hh : 2*(y+1) ≤ 2*(A+1)*(m+1)^3 := by
    have hp : 0 < (m+1)^3 := by positivity
    nlinarith
  have h₀ := Nat.pow_le_pow_right (by decide : 0 < 2) hm.le
  exact hM m hm₀ hr F hv act t ht s hs _ (by omega) hh (by omega) h₂ (by omega)

end EPFApart

section EPFTerminal
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}

def epfTier (n : ℕ) := Nat.log 2 (Nat.log 2 n + 1)

lemma epf_tier_mono : Monotone epfTier := fun _ _ h =>
  Nat.log_mono_right (Nat.add_le_add_right (Nat.log_mono_right h) _)

lemma epf_log_dyadic (n : ℕ) : (Nat.log 2 n:ℝ) ≤ 2*Real.log ((n:ℝ)+1) := by
  have hh : 2^Nat.log 2 n ≤ n+1 := by
    rcases Nat.eq_zero_or_pos n with rfl|hp
    · simp
    exact (Nat.pow_log_le_self _ hp.ne').trans (Nat.le_succ n)
  have he : (2:ℝ)^Nat.log 2 n ≤ n+1 := by exact_mod_cast hh
  have h₁ := Real.log_le_log (by positivity) he
  rw [Real.log_pow] at h₁
  nlinarith [Real.log_two_gt_d9]

lemma epf_tier_bound (n : ℕ) : (epfTier n:ℝ)+1 ≤ 8*epfLL n := by
  have h₀ : 1 ≤ Real.log ((n:ℝ)+4) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
  have h₁ : ((Nat.log 2 n+1:ℕ):ℝ)+1 ≤ 4 * Real.log ((n:ℝ)+4) := by
    have hh := epf_log_dyadic n
    push_cast
    linarith [Real.log_le_log (by positivity) (show (n:ℝ)+1 ≤ n+4 by linarith)]
  have h₂ := Real.log_le_log (by positivity) h₁
  rw [Real.log_mul (by norm_num) (by linarith)] at h₂
  have h₃ := epf_log_dyadic (Nat.log 2 n+1)
  have h₄ := epf_ll_one n
  unfold epfTier epfLL at *
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

lemma epf_tier_drop (h₀ : 0 < Y) (h₁ : 2^(2*Y) ≤ s-t) (h₂ : s ≤ v)
    (h : ∀ y : ℕ, Y ≤ y → t+2^y ≤ s → s ≤ t+2^(2*(y+1)) → s+2^y ≤ v → False) :
    epfTier (v-s) < epfTier (v-t) := by
  let y := Nat.log 2 (s-t)/2
  have hp := (Nat.two_pow_pos _).trans_le h₁
  have hY : Y ≤ y := by
    have hh := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp.ne').mpr h₁
    dsimp [y]
    omega
  have h₃ : 2^y ≤ s-t := by
    exact (Nat.pow_le_pow_right (by decide) (by dsimp [y]; omega :
      y ≤ Nat.log 2 (s-t))).trans (Nat.pow_log_le_self _ hp.ne')
  have h₄ : s-t ≤ 2^(2*(y+1)) := by
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [y]; omega))
  have h₅ : ¬s+2^y ≤ v := h y hY (by omega) (by omega)
  have hv : Nat.log 2 (v-s) < y := by
    rcases Nat.eq_zero_or_pos (v-s) with hz|hh
    · rw [hz,Nat.log_zero_right]
      omega
    exact (Nat.log_lt_iff_lt_pow (by decide) hh.ne').mpr (by omega)
  have h₆ := Nat.log_mono_right (b:=2) (by omega : s-t ≤ v-t)
  have he : 2*(Nat.log 2 (v-s)+1) ≤ Nat.log 2 (v-t)+1 := by dsimp [y] at *; omega
  unfold epfTier
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : Nat.log 2 (v-t)+1 ≠ 0)).mpr
  rw [pow_succ']
  exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))).trans he

lemma epf_tiers_card (h₀ : 0 < Y) (ht : T ⊆ Ico u v)
    (h : ∀ t ∈ T, ∀ s ∈ T, ∀ y : ℕ, Y ≤ y → t+2^y ≤ s →
      s ≤ t+2^(2*(y+1)) → s+2^y ≤ v → False) :
    (T.card:ℝ) ≤ (2:ℝ)^(2*Y)*8*epfLL (v-u) := by
  let D := 2^(2*Y)
  let f := fun t => (t % D,epfTier (v-t))
  have hm (t) (ht' : t ∈ T) : f t ∈ range D ×ˢ range (epfTier (v-u)+1) := by
    obtain ⟨hl,hh⟩ := mem_Ico.mp (ht ht')
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by dsimp [D]; positivity)),
      mem_range.mpr (Nat.lt_succ_of_le (epf_tier_mono (by omega : v-t ≤ v-u)))⟩
  have hn (t) (ht' : t ∈ T) (s) (hs : s ∈ T) (hh : t < s) : f t ≠ f s := by
    intro he
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hh) ((Nat.modEq_iff_dvd' hh.le).mp he₁)
    exact (epf_tier_drop h₀ hd (mem_Ico.mp (ht hs)).2.le (h t ht' s hs)).ne he₂.symm
  have hi : Set.InjOn f T := by
    intro t ht' s hs he
    exact le_antisymm (not_lt.mp (fun h => hn _ hs _ ht' h he.symm))
      (not_lt.mp (fun h => hn _ ht' _ hs h he))
  have hh := card_le_card_of_injOn f hm hi
  rw [card_product,card_range,card_range] at hh
  refine (Nat.cast_le.mpr hh).trans ?_
  unfold D
  push_cast
  rw [mul_assoc ((2:ℝ)^(2*Y)) 8]
  exact mul_le_mul_of_nonneg_left (epf_tier_bound _) (by positivity)

end EPFTerminal

section EPFFlat
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε γ L : ℝ} {G f : ℕ → ℝ}

lemma epf_good_active (hg : epfGauge u v S G) (hf : ∀ t, ε*epfAt U t ≤ f t)
    (he : 0 < ε) (hh : epfThin U (epfGood u v G f) v J γ) :
    epfActive G u v S U (epfGood u v G f) J γ ε := by
  refine ⟨hg,?_,hh,?_⟩
  · intro t ht
    obtain ⟨hl,hu,_⟩ := epf_good_mem.mp ht
    have hh := epf_good_step ht
    have h₀ := (mul_nonneg he.le (epf_at_nonneg U t)).trans (hf t)
    exact ⟨hl,hu,hg.jump _ hl hu (by linarith)⟩
  intro t ht n hn hv
  have hh := (epf_good_mem.mp ht).2.2 _ (by omega : t < t+n) hv
  rw [epf_count_sum,mul_sum]
  exact (sum_le_sum (fun i _ => hf i)).trans_lt hh

lemma epf_good_master (hg : epfGauge u v S G) (hf : ∀ t, 0 ≤ f t) (he : 0 < ε) (hu : u ≤ v) :
    G v - G u ≤ (∑ i ∈ Ico u v, f i) + 2*ε*epfCount U u v +
      11 * epfCount (epfTwice u v U (epfGood u v G f) ε) u v := by
  have h₁ := epf_good_bound (fun t h₁ h₂ => hg.step h₁ h₂) hf le_rfl hu
  have h₂ := epf_sharpen_bound he.le hu U (epfGood u v G f)
  have h₃ := epf_sharpen_bound he.le hu U (epfSharpen u v U ε (epfGood u v G f))
  unfold epfTwice
  linarith

def epfFlat (G : ℕ → ℝ) (u v : ℕ) (C δ : ℝ) : Prop :=
  ∀ t s, u ≤ t → t ≤ s → s ≤ v → G s-G t ≤ C+δ*((s-t:ℕ):ℝ)

lemma epf_flat_thin (U : Finset ℕ) (he : 0 < ε) (hγ : 0 < γ)
    (hg : epfFlat G u v L (ε*γ/2)) (hJ : L ≤ ε*γ/2*J) :
    epfThin U (epfGood u v G (fun t => ε*epfAt U t)) v J γ := by
  intro t ht n hn hv
  obtain ⟨hl,hu,hh⟩ := epf_good_mem.mp ht
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · simp [epf_count_sum]
  specialize hh _ (by omega : t < t+n) hv
  rw [← mul_sum,← epf_count_sum] at hh
  have h := hg t _ hl (Nat.le_add_right t n) hv
  rw [Nat.add_sub_cancel_left] at h
  have h₁ := hJ.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))
  apply le_of_mul_le_mul_left _ he
  linarith

lemma epf_flat_cap (a b k E : ℕ) (C : Finset α) (H : epfAxes a b) (he : 0 < ε) (L : ℝ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {U : Finset ℕ} {u v : ℕ} {S : Finset ℝ} {G : ℕ → ℝ},
      epfRoute a b k E U u v S C → u ≤ v → epfGauge u v S G →
      epfFlat G u v L (ε*(epfGamma C k)/2) →
      G v-G u ≤ 3*ε*U.card + D*epfLL (v-u) := by
  have hγ := epf_gamma_pos C k
  obtain ⟨J,hJ⟩ := exists_nat_ge (L/(ε*epfGamma C k/2))
  rw [div_le_iff₀ (by positivity),mul_comm (J:ℝ)] at hJ
  obtain ⟨Y,hY,hd⟩ := epf_apart a b k E J C H he
  let D := 11*(2:ℝ)^(2*Y)*8
  have hD : 1 ≤ D := by
    have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=2*Y)
    unfold D
    linarith
  refine ⟨D,hD,?_⟩
  intro U u v S G F hu hg hp
  let f := fun t => ε*epfAt U t
  let T := epfGood u v G f
  let W := epfTwice u v U T ε
  have ha := epf_good_active hg (f:=f) (fun _ => le_rfl) he (epf_flat_thin U he hγ hp hJ)
  have hw : W ⊆ Ico u v := fun _ h => (mem_filter.mp (epf_twice_sub he h)).1
  have hh : (W.card:ℝ) ≤ (2:ℝ)^(2*Y)*8*epfLL (v-u) :=
    epf_tiers_card hY hw (hd F le_rfl ha)
  have h₁ := epf_good_master (U:=U) hg (f:=f) (fun i =>
    mul_nonneg he.le (epf_at_nonneg U i)) he hu
  have h₂ : (∑ i ∈ Ico u v, f i) = ε * epfCount U u v := by rw [epf_count_sum,mul_sum]
  have h₃ := mul_le_mul_of_nonneg_left (epf_count_card U u v) he.le
  have h₄ := (epf_count_card W u v).trans hh
  change G v - G u ≤ _ + 11 * epfCount W u v at h₁
  unfold D
  linarith

end EPFFlat

section EPFStrictClock
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y : ℕ} {S : Finset ℝ} {U T : Finset ℕ}
    {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {f : ℤ → ℝ} {i : ℕ}
    {ε γ L τ δ : ℝ} {G : ℕ → ℝ}

lemma epfModel.axes (hb : epfModel B p) : ∃ a ∈ B, ∃ b ∈ B, epfAxes a b := by
  have hc : 1 < B.card := by
    by_contra! h
    rcases Nat.eq_zero_or_pos B.card with h0|h1
    · have hh := hb.gcd
      simp [card_eq_zero.mp h0] at hh
    obtain ⟨b,hb'⟩ := card_eq_one.mp (show B.card = 1 by omega)
    have hh := hb.gcd
    have hu := hb.radix b (by simp [hb'])
    simp [hb'] at hh
    omega
  obtain ⟨a,ha,b,hb',hne⟩ := one_lt_card.mp hc
  rcases le_total b a with h|h
  · exact ⟨a,ha,b,hb',hb.radix _ hb',h,hb.independent _ ha _ hb' hne⟩
  exact ⟨b,hb',a,ha,hb.radix _ ha,h,hb.independent _ hb' _ ha hne.symm⟩

lemma epf_simple_route (H : epfAxes a b) (ha : a ∈ B) (hb : b ∈ B)
    (hu : ∀ x ∈ S, epfSupport B u v x ⊆ U) :
    Nonempty (epfRoute a b 2 a U u v S (epfMixer a 1)) := by
  have hh : ∀ x ∈ S, epfOrigin B (fun _ : Fin 1 => 1) U u v x :=
    fun x hx => ⟨fun _ => x,by simp [epfMix],fun _ => hu _ hx⟩
  simpa using epf_mix_route H ha hb hh

lemma epf_gauge_unit {w : ℕ → ℝ → ℝ} (h : epfSpan u S) (hs : S.Nonempty)
    (hw : ∀ x ∈ S, 0 < w u x) (hu : ∀ x ∈ S, w u x ≤ 1) :
    epfGaugeOf S w u ≤ 11 := by
  obtain ⟨V,hV,hv,hv'⟩ := epf_best_max S (w u) u
  have hc := epf_pack_step (hv.mono (Nat.le_succ u)) (h.subset hV)
  have he : epfBest S (w u) u ≤ 11 := by
    rw [← hv']
    refine (sum_le_sum (fun x hx => hu x (hV hx))).trans ?_
    simpa using (by exact_mod_cast hc : (V.card:ℝ) ≤ 11)
  unfold epfGaugeOf
  linarith [Real.log_le_sub_one_of_pos (epf_best_pos hs hw u)]

noncomputable def epfRateBill (B : Finset ℕ) (p : ℕ → ℕ → ℝ) (τ δ : ℝ) (u v : ℕ) (x : ℝ) :=
  Real.exp (-(1-δ)*epfPrice B p τ u v x)

lemma epf_bill_gauge (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (hd : δ ≤ 1)
    (h : epfSpan u S) (hs : S.Nonempty) (v : ℕ) :
    epfGauge u v S (epfGaugeOf S (epfRateBill B p τ δ u)) := by
  apply epf_gauge_of h hs (fun _ _ _ => Real.exp_pos _)
  intro t s h₁ h₂ _ x _
  simp only [epfRateBill,Real.exp_le_exp,epf_price_add hb h₁ h₂]
  exact mul_le_mul_of_nonpos_left
    (le_add_of_nonneg_right (epf_price_nn hb ht ht' t s x)) (by linarith)

lemma epf_bill_flat (hb : epfModel B p) (hd : epfDense B p τ δ) (he : 0 < ε) :
    ∃ L : ℝ, ∀ {u v : ℕ} {S : Finset ℝ}, S.Nonempty →
    epfFlat (epfGaugeOf S (epfRateBill B p τ δ u)) u v L ε := by
  obtain ⟨L,_,hh⟩ := hd _ he
  refine ⟨L,?_⟩
  intro u v S hs t s h₁ h₂ h₃
  have hp (s : ℕ) : 0 < epfBest S (epfRateBill B p τ δ u s) s :=
    epf_best_pos hs (fun _ _ => Real.exp_pos _) _
  rw [epfGaugeOf,epfGaugeOf,← Real.exp_le_exp,Real.exp_sub,Real.exp_log (hp s),
    Real.exp_log (hp t),div_le_iff₀ (hp t),mul_comm]
  have hid : epfRateBill B p τ δ u s =
      fun x => epfRateBill B p τ δ u t x * epfRateBill B p τ δ t s x := by
    funext x
    simp only [epfRateBill,epf_price_add hb h₁ h₂,mul_add,Real.exp_add]
  rw [hid]
  exact epf_best_product (fun _ _ => (Real.exp_pos _).le) (fun _ _ => (Real.exp_pos _).le)
    (fun V _ hv hp => hh _ _ h₂ V hv hp)

lemma epf_clock_of_dense (hb : epfModel B p) (ht : 0 < τ) (ht' : τ ≤ 1) (hd : δ ≤ 1)
    (hh : epfDense B p τ δ) : epfClockRate B p τ δ := by
  intro ε he
  obtain ⟨a,ha,b,hb',H⟩ := hb.axes
  let C := epfMixer a 1
  have hp := epf_gamma_pos C 2
  obtain ⟨L,hL⟩ := epf_bill_flat hb hh (show 0 < ε/3*epfGamma C 2/2 by positivity)
  obtain ⟨D,hD,hh⟩ := epf_flat_cap a b 2 a C H (by positivity : 0 < ε/3) L
  refine ⟨D+11,by linarith,fun u v hv U _ S hs hx hu => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]
    exact (Real.exp_pos _).le
  obtain ⟨F⟩ := epf_simple_route H ha hb' hu
  let w := epfRateBill B p τ δ u
  have hw (t : ℕ) (x : ℝ) (_ : x ∈ S) : 0 < w t x := Real.exp_pos _
  have h₀ := epf_gauge_unit hx hne (w:=w) (hw u) (fun x _ =>
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (epf_price_nn hb ht ht' u u x)))
  have h₁ := hh F hv (epf_bill_gauge hb ht ht' hd hx hne v) (hL hne)
  have h₂ : epfGaugeOf S w v ≤ ε*U.card+(D+11)*epfLL (v-u) := by
    unfold w at *
    linarith [epf_ll_one (v-u)]
  refine (epf_best_le (Subset.refl S) hs (w v)).trans ?_
  exact (Real.log_le_iff_le_exp (epf_best_pos hne (hw v) v)).mp h₂

lemma epf_free_chain (hb : epfModel B p) (hf : epfProfile B p i f)
    (hs : epfStrict B p) (hc : epfClockCover B) :
    ∃ A, epfMeans A ∧ epfFreeChain B i A := by
  obtain ⟨A,ha,hA⟩ := epf_trials_of_profile hb hf
  obtain ⟨τ,δ,ht,ht',hd,hd',hh⟩ := epf_dense_of_strict hb hs
  exact ⟨A,ha,epf_free_of_scalar hb ht ht'.le ha hA
    (epf_scalar_of_clock hb ht ht' hd hc (epf_clock_of_dense hb ht ht'.le hd'.le hh))⟩

end EPFStrictClock

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

noncomputable def egBill (φ : Option ν → AbsoluteValue ℤ ℝ) (x : ℤ) := ∏ v, φ v x

lemma egBill_nonneg (φ : Option ν → AbsoluteValue ℤ ℝ) (x : ℤ) : 0 ≤ egBill φ x :=
  Finset.prod_nonneg fun _ _ => AbsoluteValue.nonneg _ _

lemma egBill_mul (φ : Option ν → AbsoluteValue ℤ ℝ) (x y : ℤ) :
    egBill φ (x*y) = egBill φ x * egBill φ y := by
  simp [egBill,AbsoluteValue.map_mul,Finset.prod_mul_distrib]

lemma egBill_pow (φ : Option ν → AbsoluteValue ℤ ℝ) (x : ℤ) (m : ℕ) :
    egBill φ (x^m) = egBill φ x ^m := by
  simp [egBill,AbsoluteValue.map_pow,Finset.prod_pow]

lemma egBill_le (hp : esPlaces φ) (x : ℤ) : egBill φ x ≤ esArch x := by
  rw [egBill,Fintype.prod_option,hp.arch]
  apply mul_le_of_le_one_right (esArch.nonneg x)
  simpa using Finset.prod_le_prod₀ (s:=Finset.univ)
    (fun p _ => (φ (some p)).nonneg x) (fun p _ => hp.finite p x)

lemma egBill_product (φ : Option ν → AbsoluteValue ℤ ℝ) (x : σ → ℤ) :
    egBill φ (∏ i,x i) = ∏ i,egBill φ (x i) := by
  unfold egBill
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun v _ => (φ v).map_prod _ _

lemma egStandard (K : ℕ) (hp : esPlaces φ) (A : Option ν → Matrix σ σ ℤ)
    (hA : ∀ v, (A v).det ≠ 0) :
    ∃ F : Finset (σ → ℤ), ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ,
      (∀ i, esArch (x i) ≤ (2:ℝ)^(K*w)) →
      (2:ℝ)^w * esProd φ A x ≤ 1 → ∃ y ∈ F, y ≠ 0 ∧ y ⬝ᵥ x = 0 := by
  let ε : ℝ := Real.log 2/(K+1)
  have he : 0 < ε := div_pos (Real.log_pos (by norm_num)) (by positivity)
  obtain ⟨N,F,h⟩ := esSystem hp hA he
  refine ⟨F,?_⟩
  filter_upwards [eventually_ge_atTop N] with w hw x hx hh
  have hw' : N ≤ (K+1)*w := by rw [Nat.succ_mul]; omega
  apply h _ hw'
  · intro i
    exact (hx i).trans ((elBase_two _).trans (Real.exp_le_exp.mpr
      (by exact_mod_cast Nat.mul_le_mul_right w (Nat.le_succ K))))
  have he' : ε * (((K+1)*w:ℕ):ℝ) = (w:ℝ)*Real.log 2 := by
    unfold ε
    push_cast
    field_simp
  rw [he',Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),
    inv_eq_one_div,le_div_iff₀ (by positivity),mul_comm]
  exact hh

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

noncomputable def egChange (v : Option ν) (i : σ) (c : σ → ℤ)
    (u : Option ν) : Matrix σ σ ℤ :=
  if u = v then (1:Matrix σ σ ℤ).updateRow i c else 1

omit [Fintype ν] in
lemma egChange_det {i : σ} (hc : c i ≠ 0) (v u : Option ν) : (egChange v i c u).det ≠ 0 := by
  by_cases hu : u = v
  · have he : (∑ j, c j • (1:Matrix σ σ ℤ) j) = c := by
      ext k
      simp [Finset.sum_apply,Matrix.one_apply]
    have hd := Matrix.det_updateRow_sum (1:Matrix σ σ ℤ) i c
    rw [he] at hd
    simpa [egChange,hu,hd] using hc
  simp [egChange,hu]

omit [Fintype ν] in
lemma egChange_entry (v : Option ν) (i : σ) (c x : σ → ℤ) (u : Option ν) (j : σ) :
    (egChange v i c u *ᵥ x) j =
      if (u,j) = (v,i) then c ⬝ᵥ x else x j := by
  by_cases hu : u = v
  · simp [egChange,hu,Matrix.updateRow_mulVec,Function.update_apply]
  simp [egChange,hu]

lemma egReplace {ι : Type} [Fintype ι] (f : ι → ℝ) (i : ι) (a : ℝ) :
    (∏ j, if j=i then a else f j)*f i = (∏ j,f j)*a := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ f (Finset.mem_univ i),ite_eq_left rfl]
  have he : (∏ j ∈ Finset.univ.erase i, if j=i then a else f j) =
      ∏ j ∈ Finset.univ.erase i, f j := Finset.prod_congr rfl fun j hj => by
        simp [(Finset.mem_erase.mp hj).1]
  rw [he]
  ring

lemma egChange_prod (v : Option ν) (i : σ) (c x : σ → ℤ) :
    esProd φ (egChange v i c) x * φ v (x i) =
      (∏ j,egBill φ (x j)) * φ v (c ⬝ᵥ x) := by
  have he (u : Option ν) (j : σ) :
      φ u ((egChange v i c u *ᵥ x) j) =
        if (u,j)=(v,i) then φ v (c ⬝ᵥ x) else φ u (x j) := by
    rw [egChange_entry]
    split_ifs with h
    · rw [(Prod.mk.inj h).1]
    rfl
  simp only [esProd,egBill,he]
  rw [Finset.prod_comm (f:=fun i v => φ v (x i))]
  simpa only [Fintype.prod_prod_type] using
    egReplace (fun p : Option ν × σ => φ p.1 (x p.2)) (v,i) (φ v (c ⬝ᵥ x))

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

def egSmall (φ : Option ν → AbsoluteValue ℤ ℝ) (K d w : ℕ) (x : σ → ℤ) : Prop :=
  (∀ i, esArch (x i) ≤ (2:ℝ)^(K*w)) ∧ ∀ i, egBill φ (x i) ≤ (2:ℝ)^(d*w)

omit [Fintype σ] in
lemma egSmall.comp {ι : Type} (hx : egSmall φ K d w x) (g : ι → σ) :
    egSmall φ K d w (x ∘ g) := ⟨fun _ => hx.1 _,fun _ => hx.2 _⟩

lemma egSmall.prod (hx : egSmall φ K d w x) :
    (∏ i,egBill φ (x i)) ≤ (2:ℝ)^(Fintype.card σ*d*w) := by
  apply (Finset.prod_le_prod₀ (s:=univ) (fun _ _ => egBill_nonneg _ _) (fun i _ => hx.2 i)).trans
  rw [Finset.prod_const,card_univ,← pow_mul]
  exact le_of_eq (congrArg (fun n => (2:ℝ)^n) (by ring))

lemma egSmall.change {i : σ} {v : Option ν} (hx : egSmall φ K d w x) (hi : x i ≠ 0)
    (he : (2:ℝ)^((Fintype.card σ*d+1)*w) * φ v (c ⬝ᵥ x) ≤ φ v (x i)) :
    (2:ℝ)^w * esProd φ (egChange v i c) x ≤ 1 := by
  apply le_of_mul_le_mul_right _ ((φ v).pos hi)
  rw [mul_assoc,egChange_prod,one_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.prod (by positivity))
    ((φ v).nonneg _)).trans
  rw [← pow_add,show w+Fintype.card σ*d*w = (Fintype.card σ*d+1)*w by ring]
  exact he

theorem egApprox (hp : esPlaces φ) {i : σ} (hc : c i ≠ 0) (v : Option ν) (K d : ℕ) :
    ∃ F : Finset (σ → ℤ), ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall φ K d w x → x i ≠ 0 →
      (2:ℝ)^((Fintype.card σ*d+1)*w) * φ v (c ⬝ᵥ x) ≤ φ v (x i) →
      ∃ y ∈ F, y ≠ 0 ∧ y ⬝ᵥ x = 0 := by
  obtain ⟨F,hF⟩ := egStandard K hp _ (egChange_det hc v)
  refine ⟨F,?_⟩
  filter_upwards [hF] with w hw x hx hi he
  exact hw _ hx.1 (hx.change hi he)

lemma egCost_bound (φ : Option ν → AbsoluteValue ℤ ℝ) (v : Option ν) (c : ℤ) :
    ∀ᶠ w : ℕ in atTop, φ v c ≤ (2:ℝ)^w :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop _)

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

def egFar (φ : Option ν → AbsoluteValue ℤ ℝ) (N d w : ℕ) (x : σ → ℤ) : Prop :=
  (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → ∃ v,
    (2:ℝ)^((N*d+2)*w) * φ v (x j) ≤ φ v (x i) ∨
    (2:ℝ)^((N*d+2)*w) * φ v (x i) ≤ φ v (x j)

omit [Fintype σ] [Fintype ν] in
lemma egFar.comp {ι : Type} (hx : egFar φ n d w x) {g : ι → σ} (hg : Function.Injective g) :
    egFar φ n d w (x ∘ g) := ⟨fun _ => hx.1 _,fun _ _ h => hx.2 _ _ (hg.ne h)⟩

def egFree (φ : Option ν → AbsoluteValue ℤ ℝ) (N K d r : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = r → ∀ c : ι → ℤ, c ≠ 0 →
    ∀ᶠ w : ℕ in atTop, ∀ x : ι → ℤ, egSmall φ K d w x → egFar φ N d w x → c ⬝ᵥ x ≠ 0

lemma egFree_step {N : ℕ} (hp : esPlaces φ) (hN : Fintype.card σ ≤ N)
    (ih : ∀ r < Fintype.card σ, egFree φ N K d r) {i j : σ} (hne : i ≠ j)
    (hc : c i ≠ 0) (v : Option ν) :
    ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall φ K d w x → egFar φ N d w x →
      (2:ℝ)^((N*d+2)*w)*φ v (x j) ≤ φ v (x i) → c ⬝ᵥ x ≠ 0 := by
  let T : Finset σ := Finset.univ.erase j
  let p : T := ⟨i,Finset.mem_erase.mpr ⟨hne,mem_univ i⟩⟩
  let c' : T → ℤ := c ∘ Subtype.val
  have hc' : c' p ≠ 0 := hc
  have ht : Fintype.card T < Fintype.card σ := by
    rw [Fintype.card_coe,← card_univ]
    exact Finset.card_erase_lt_of_mem (mem_univ j)
  obtain ⟨F,hF⟩ := egApprox hp hc' v K d
  have hfree := ih _ ht T rfl
  have hh (e : F) : ∀ᶠ w : ℕ in atTop, ∀ x : T → ℤ, egSmall φ K d w x →
      egFar φ N d w x → e.val ≠ 0 → e.val ⬝ᵥ x ≠ 0 := by
    by_cases he : e.val ≠ 0
    · filter_upwards [hfree e he] with w hw x hx hf _
      exact hw x hx hf
    exact Eventually.of_forall fun _ _ _ _ h => False.elim (he h)
  filter_upwards [hF,egCost_bound φ v (c j),eventually_all.mpr hh] with w hw hb hw' x hx hf hsmall he
  let x' : T → ℤ := x ∘ Subtype.val
  have hx' : egSmall φ K d w x' := hx.comp _
  have hf' : egFar φ N d w x' := hf.comp Subtype.val_injective
  have he' : c' ⬝ᵥ x' = -(c j * x j) := by
    change (∑ k : T,c k.val*x k.val) = _
    rw [Finset.sum_coe_sort T (fun k => c k*x k)]
    apply eq_neg_of_add_eq_zero_left
    rw [show T = Finset.univ.erase j from rfl,Finset.sum_erase_add _ _ (mem_univ j)]
    exact he
  have h1 : (2:ℝ)^((Fintype.card T*d+1)*w)*φ v (c' ⬝ᵥ x') ≤ φ v (x' p) := by
    rw [he',AbsoluteValue.map_neg,AbsoluteValue.map_mul,← mul_assoc]
    apply le_trans _ hsmall
    apply mul_le_mul_of_nonneg_right _ ((φ v).nonneg _)
    apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have hcard := Nat.mul_le_mul_right d (ht.le.trans hN)
    rw [show (Fintype.card T*d+1)*w+w = (Fintype.card T*d+2)*w by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨e,heF,he0,hez⟩ := hw _ hx' (hf'.1 p) h1
  exact hw' ⟨e,heF⟩ x' hx' hf' he0 hez

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

lemma egFree_all {N : ℕ} (hp : esPlaces φ) (K d n : ℕ) (hn : n ≤ N) : egFree φ N K d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ hi c hc
    subst n
    have ih' : ∀ r < Fintype.card ι, egFree φ N K d r :=
      fun r hr => ih r hr (hr.le.trans hn)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    change c i ≠ 0 at hi
    by_cases h : ∃ j, i ≠ j ∧ c j ≠ 0
    · obtain ⟨j,hij,hj⟩ := h
      filter_upwards [eventually_all.mpr (egFree_step hp hn ih' hij hi),
        eventually_all.mpr (egFree_step hp hn ih' hij.symm hj)] with w hw hw' x hx hf
      obtain ⟨v,hv|hv⟩ := hf.2 i j hij
      · exact hw v x hx hf hv
      exact hw' v x hx hf hv
    push Not at h
    filter_upwards with w x _ hf
    rw [dotProduct,Finset.sum_eq_single i]
    · exact mul_ne_zero hi (hf.1 i)
    · intro j _ hj
      rw [h j hj.symm,zero_mul]
    exact fun hi => False.elim (hi (mem_univ i))

lemma egFree_finite (hp : esPlaces φ) (K d : ℕ) (F : Finset (σ → ℤ)) :
    ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall φ K d w x →
      egFar φ (Fintype.card σ) d w x → ∀ c ∈ F, c ≠ 0 → c ⬝ᵥ x ≠ 0 := by
  have hh (c : F) : ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall φ K d w x →
      egFar φ (Fintype.card σ) d w x → c.val ≠ 0 → c.val ⬝ᵥ x ≠ 0 := by
    by_cases hc : c.val ≠ 0
    · have h := egFree_all hp K d _ le_rfl σ rfl c.val hc
      filter_upwards [h] with w hw x hx hf _
      exact hw x hx hf
    exact Eventually.of_forall fun _ _ _ _ h => False.elim (hc h)
  filter_upwards [eventually_all.mpr hh] with w hw x hx hf c hc
  exact hw ⟨c,hc⟩ _ hx hf

lemma egFree_product (hp : esPlaces φ) (K d : ℕ) (A : Option ν → Matrix σ σ ℤ)
    (hA : ∀ v, (A v).det ≠ 0) :
    ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall φ K d w x →
      egFar φ (Fintype.card σ) d w x → 1 < (2:ℝ)^w * esProd φ A x := by
  obtain ⟨F,hF⟩ := egStandard K hp A hA
  filter_upwards [hF,egFree_finite hp K d F] with w hw hf x hx hfar
  by_contra! h
  obtain ⟨c,hc,hc',he⟩ := hw _ hx.1 h
  exact hf _ hx hfar c hc hc' he

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

def egLeft (l : σ → Bool) (x : σ → ℤ) := fun i => if l i then x i else 0

def egSplit (l : σ → Bool) (w : ℕ) (x : σ → ℤ) : Prop :=
  ∀ c : σ → ℤ, (∀ i, esArch (c i) ≤ (2:ℝ)^w) → c ⬝ᵥ x = 0 →
    c ⬝ᵥ egLeft l x = 0

lemma egDot_extend (T : Finset σ) (c : T → ℤ) (x : σ → ℤ) :
    (fun i => if h : i ∈ T then c ⟨i,h⟩ else 0) ⬝ᵥ x = c ⬝ᵥ (x ∘ Subtype.val) := by
  let f (i : σ) := if h : i ∈ T then c ⟨i,h⟩ * x i else 0
  have he : c ⬝ᵥ (x ∘ Subtype.val) = ∑ i ∈ T,f i := by
    rw [← Finset.sum_coe_sort T f]
    simp [f,dotProduct]
  rw [he,dotProduct]
  apply Eq.trans _ (Finset.sum_subset (Finset.subset_univ T) (f:=f)
    (fun i _ hi => by simp [f,hi])).symm
  exact Finset.sum_congr rfl fun i _ => by by_cases h : i ∈ T <;> simp [h,f]

lemma egSplit.subset {l : σ → Bool} (hx : egSplit l w x) (T : Finset σ) :
    egSplit (fun i : T => l i) w (fun i : T => x i) := by
  intro c hc he
  let c' (i : σ) := if h : i ∈ T then c ⟨i,h⟩ else 0
  have hc' (i) : esArch (c' i) ≤ (2:ℝ)^w := by
    by_cases h : i ∈ T
    · simpa only [c',dite_eq_left h] using hc ⟨i,h⟩
    simp [c',h]
  have hh := hx c' hc' ((egDot_extend T c x).trans he)
  exact (egDot_extend T c (egLeft l x)).symm.trans hh

def egDrop (c y : σ → ℤ) (i : σ) : ↥(Finset.univ.erase i) → ℤ :=
  fun j => y i*c j-c i*y j

lemma egDrop_eq {y : σ → ℤ} (i : σ) (he : y ⬝ᵥ x = 0) :
    egDrop c y i ⬝ᵥ (x ∘ Subtype.val) = y i * (c ⬝ᵥ x) := by
  let T : Finset σ := Finset.univ.erase i
  have h : (∑ j : T,(y i*c j-c i*y j)*x j) =
      ∑ j : σ,(y i*c j-c i*y j)*x j := by
    rw [Finset.sum_coe_sort T (fun j => (y i*c j-c i*y j)*x j)]
    apply Finset.sum_subset (Finset.subset_univ T)
    intro j _ hj
    have hji : j = i := by simpa [T] using hj
    simp [hji,mul_comm]
  rw [dotProduct] at he
  apply h.trans
  rw [dotProduct]
  simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,he,mul_zero,sub_zero]

lemma egDrop_abs {y : σ → ℤ} (i : σ) (hy : y i ≠ 0) (l : σ → Bool)
    (he : y ⬝ᵥ x = 0) (he' : y ⬝ᵥ egLeft l x = 0)
    (hp : c ⬝ᵥ egLeft l x ≠ 0)
    (hs : (2:ℝ)^k * esArch (c ⬝ᵥ x) ≤ esArch (c ⬝ᵥ egLeft l x)) :
    let T : Finset σ := Finset.univ.erase i
    let x' := fun j : T => x j
    let l' := fun j : T => l j
    egDrop c y i ⬝ᵥ egLeft l' x' ≠ 0 ∧
    (2:ℝ)^k * esArch (egDrop c y i ⬝ᵥ x') ≤ esArch (egDrop c y i ⬝ᵥ egLeft l' x') := by
  intro T x' l'
  have h1 : egDrop c y i ⬝ᵥ x' = y i*(c ⬝ᵥ x) := egDrop_eq i he
  have h2 : egDrop c y i ⬝ᵥ egLeft l' x' = y i * (c ⬝ᵥ egLeft l x) := egDrop_eq i he'
  rw [h1,h2,AbsoluteValue.map_mul,AbsoluteValue.map_mul,mul_left_comm]
  exact ⟨mul_ne_zero hy hp,mul_le_mul_of_nonneg_left hs (esArch.nonneg _)⟩

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

lemma egDot_pick (c : σ → ℤ) :
    ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, ∀ l : σ → Bool, c ⬝ᵥ egLeft l x ≠ 0 →
      ∃ i, c i ≠ 0 ∧ x i ≠ 0 ∧ esArch (c ⬝ᵥ egLeft l x) ≤ (2:ℝ)^w * esArch (x i) := by
  let T := Finset.univ.filter fun i => c i ≠ 0
  have hh : ∀ᶠ w : ℕ in atTop, (∑ i,esArch (c i)) ≤ (2:ℝ)^w :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_ge_atTop _)
  filter_upwards [hh] with w hw x l hc
  have hT : T.Nonempty := by
    by_contra ht
    apply hc
    exact Finset.sum_eq_zero fun j _ => by
      have hj : c j = 0 := by
        by_contra hn
        exact ht ⟨j,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
      rw [hj,zero_mul]
  obtain ⟨i,hi,him⟩ := Finset.exists_max_image T (fun j => esArch (x j)) hT
  have he : esArch (c ⬝ᵥ egLeft l x) ≤ (2:ℝ)^w * esArch (x i) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hw (esArch.nonneg _))
    rw [Finset.sum_mul]
    apply (esArch.sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [AbsoluteValue.map_mul]
    by_cases hj : c j ≠ 0
    · apply mul_le_mul_of_nonneg_left _ (esArch.nonneg _)
      have h := him j (mem_filter.mpr ⟨mem_univ _,hj⟩)
      simp only [egLeft]
      split
      · exact h
      rw [AbsoluteValue.map_zero]
      exact esArch.nonneg _
    simp [not_ne_iff.mp hj]
  refine ⟨i,(mem_filter.mp hi).2,?_,he⟩
  intro hi0
  rw [hi0,AbsoluteValue.map_zero,mul_zero] at he
  exact (esArch.pos hc).not_ge he

lemma egDot_scaled {x y z : ℝ} (h : x ≤ (2:ℝ)^w*y)
    (h' : (2:ℝ)^((n+2)*w)*z ≤ x) : (2:ℝ)^((n+1)*w)*z ≤ y := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^w by positivity)
  rw [← mul_assoc,← pow_add,show w+(n+1)*w = (n+2)*w by ring]
  exact h'.trans h

def egSparse (φ : Option ν → AbsoluteValue ℤ ℝ) (N K d r : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι = r → ∀ c : ι → ℤ,
    ∀ᶠ w : ℕ in atTop, ∀ x : ι → ℤ, egSmall φ K d w x → ∀ l : ι → Bool, egSplit l w x →
      c ⬝ᵥ egLeft l x ≠ 0 →
      (2:ℝ)^((N*d+2)*w) * esArch (c ⬝ᵥ x) ≤ esArch (c ⬝ᵥ egLeft l x) → False

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

lemma egSparse_drop {N : ℕ} (ih : ∀ r < Fintype.card σ, egSparse φ N K d r)
    (c y : σ → ℤ) :
    ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall φ K d w x → ∀ l : σ → Bool, egSplit l w x →
      c ⬝ᵥ egLeft l x ≠ 0 →
      (2:ℝ)^((N*d+2)*w) * esArch (c ⬝ᵥ x) ≤ esArch (c ⬝ᵥ egLeft l x) →
      y ≠ 0 → y ⬝ᵥ x ≠ 0 := by
  by_cases hy : y ≠ 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    let T := Finset.univ.erase i
    have ht : Fintype.card T < Fintype.card σ := by
      rw [Fintype.card_coe,← card_univ]
      exact Finset.card_erase_lt_of_mem (mem_univ i)
    have h := ih _ ht T rfl (egDrop c y i)
    have hh (j) : ∀ᶠ w : ℕ in atTop, esArch (y j) ≤ (2:ℝ)^w :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
        (eventually_ge_atTop _)
    filter_upwards [h,eventually_all.mpr hh] with w hw hb x hx l hl hc hs _ he
    obtain ⟨h1,h2⟩ := egDrop_abs i hi l he (hl _ hb he) hc hs
    exact hw _ (hx.comp _) _ (hl.subset T) h1 h2
  exact Eventually.of_forall fun _ _ _ _ _ _ _ h => False.elim (hy h)

lemma egSparse_step {N : ℕ} (hp : esPlaces φ) (hN : Fintype.card σ ≤ N)
    (ih : ∀ r < Fintype.card σ, egSparse φ N K d r) (c : σ → ℤ) (i : σ) :
    ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall φ K d w x → ∀ l : σ → Bool, egSplit l w x →
      c ⬝ᵥ egLeft l x ≠ 0 →
      (2:ℝ)^((N*d+2)*w) * esArch (c ⬝ᵥ x) ≤ esArch (c ⬝ᵥ egLeft l x) →
      c i ≠ 0 → x i ≠ 0 → esArch (c ⬝ᵥ egLeft l x) ≤ (2:ℝ)^w * esArch (x i) → False := by
  by_cases hi : c i ≠ 0
  · obtain ⟨F,hF⟩ := egApprox hp hi none K d
    filter_upwards [hF,eventually_all.mpr (fun y : F => egSparse_drop ih c y.val)] with
      w hw hh x hx l hl hc hs _ hxi he
    have h1 : (2:ℝ)^((Fintype.card σ*d+1)*w)*φ none (c ⬝ᵥ x) ≤ φ none (x i) := by
      rw [hp.arch]
      apply le_trans _ (egDot_scaled he hs)
      apply mul_le_mul_of_nonneg_right _ (esArch.nonneg _)
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hN) _))
    obtain ⟨y,hy,hy',hez⟩ := hw _ hx hxi h1
    exact hh ⟨y,hy⟩ _ hx l hl hc hs hy' hez
  exact Eventually.of_forall fun _ _ _ _ _ _ _ h => False.elim (hi h)

lemma egSparse_all {N : ℕ} (hp : esPlaces φ) (K d n : ℕ) (hn : n ≤ N) :
    egSparse φ N K d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ hi c
    subst n
    have ih' : ∀ r < Fintype.card ι, egSparse φ N K d r :=
      fun r hr => ih r hr (hr.le.trans hn)
    filter_upwards [egDot_pick c,eventually_all.mpr (egSparse_step hp hn ih' c)] with
      w hw hh x hx l hl hc hs
    obtain ⟨i,h1,h2,h3⟩ := hw x l hc
    exact hh i x hx l hl hc hs h1 h2 h3

theorem egSparse_sum (hp : esPlaces φ) (K d : ℕ) (l : σ → Bool) :
    ∀ᶠ w : ℕ in atTop, ∀ x : σ → ℤ, egSmall φ K d w x → egSplit l w x →
      (∑ i,egLeft l x i) ≠ 0 →
      (2:ℝ)^((Fintype.card σ*d+2)*w) * esArch (∑ i,x i) ≤ esArch (∑ i,egLeft l x i) → False := by
  filter_upwards [egSparse_all hp K d _ le_rfl σ rfl (fun _ => 1)] with w hw x hx hl
  simpa only [dotProduct,one_mul] using hw _ hx l hl

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

def egJoin (A D : ℕ) (x y : σ → ℤ) : σ ⊕ σ → ℤ :=
  Sum.elim (fun i => (A:ℤ)*x i) (fun i => -((D:ℤ)*y i))

def egSide (σ : Type) : σ ⊕ σ → Bool := Sum.elim (fun _ => true) (fun _ => false)

lemma egJoin_dot (A D : ℕ) (x y : σ → ℤ) (c : σ ⊕ σ → ℤ) :
    c ⬝ᵥ egJoin A D x y =
      (A:ℤ)*((c ∘ Sum.inl) ⬝ᵥ x) - (D:ℤ)*((c ∘ Sum.inr) ⬝ᵥ y) := by
  simp only [dotProduct,Fintype.sum_sum_type,egJoin,Function.comp_apply,Sum.elim_inl,
    Sum.elim_inr,Finset.mul_sum,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 2
  · exact funext fun _ => by ring
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma egJoin_left (A D : ℕ) (x y : σ → ℤ) (c : σ ⊕ σ → ℤ) :
    c ⬝ᵥ egLeft (egSide σ) (egJoin A D x y) = (A:ℤ)*((c ∘ Sum.inl) ⬝ᵥ x) := by
  simp [dotProduct,Fintype.sum_sum_type,egJoin,egLeft,egSide,Finset.mul_sum,mul_left_comm]

lemma egJoin_sum (A D : ℕ) (x y : σ → ℤ) :
    (∑ i,egJoin A D x y i) = (A:ℤ)*(∑ i,x i) - (D:ℤ)*(∑ i,y i) := by
  simpa only [dotProduct,Function.comp_apply,one_mul] using egJoin_dot A D x y (fun _ => 1)

lemma egJoin_sum_left (A D : ℕ) (x y : σ → ℤ) :
    (∑ i,egLeft (egSide σ) (egJoin A D x y) i) = (A:ℤ)*(∑ i,x i) := by
  simpa only [dotProduct,Function.comp_apply,one_mul] using egJoin_left A D x y (fun _ => 1)

lemma egJoin_size (hw : Fintype.card σ ≤ w)
    (hx : ∀ i, esArch (x i) ≤ (2:ℝ)^(K*w))
    (hc : ∀ i, esArch (c i) ≤ (2:ℝ)^w) : (c ⬝ᵥ x).natAbs ≤ 2^((K+2)*w) := by
  have hh : esArch (c ⬝ᵥ x) ≤ (2:ℝ)^((K+2)*w) := by
    apply (esArch.sum_le _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
      show esArch (c i*x i) ≤ (2:ℝ)^w * 2^(K*w) by
        rw [AbsoluteValue.map_mul]
        exact mul_le_mul (hc _) (hx _) (esArch.nonneg _) (by positivity))).trans
    rw [card_univ,nsmul_eq_mul]
    have hcard : (Fintype.card σ:ℝ) ≤ 2^w := by exact_mod_cast hw.trans Nat.lt_two_pow_self.le
    apply (mul_le_mul_of_nonneg_right hcard (by positivity)).trans
    rw [←pow_add,←pow_add]
    exact le_of_eq (congrArg (fun n => (2:ℝ)^n) (by ring))
  rw [esArch_natAbs] at hh
  exact_mod_cast hh

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

lemma egJoin_split {A D : ℕ} {y : σ → ℤ}
    (hw : Fintype.card σ ≤ w)
    (hx : ∀ i, esArch (x i) ≤ (2:ℝ)^(K*w))
    (hy : ∀ i, esArch (y i) ≤ (2:ℝ)^(K*w))
    (he : ∀ p q : ℕ, 0 < p → 0 < q → p ≤ 2^((K+2)*w) → q ≤ 2^((K+2)*w) →
      p*A ≠ q*D) : egSplit (egSide σ) w (egJoin A D x y) := by
  intro c hc h
  rw [egJoin_dot,sub_eq_zero] at h
  rw [egJoin_left]
  by_contra hn
  have hn' := h ▸ hn
  have hl := egJoin_size hw hx (c:=c ∘ Sum.inl) (fun _ => hc _)
  have hr := egJoin_size hw hy (c:=c ∘ Sum.inr) (fun _ => hc _)
  have h1 := Int.natAbs_pos.mpr (right_ne_zero_of_mul hn)
  have h2 := Int.natAbs_pos.mpr (right_ne_zero_of_mul hn')
  apply he _ _ h1 h2 hl hr
  simpa only [Int.natAbs_mul,Int.natAbs_natCast,mul_comm A,mul_comm D] using congrArg Int.natAbs h

lemma egJoin_small {A D L : ℕ} {y : σ → ℤ}
    (hA : egBill φ A = 1) (hD : egBill φ D = 1)
    (ha : A ≤ 2^(L*w)) (hd : D ≤ 2^(L*w))
    (hx : egSmall φ K d w x) (hy : egSmall φ K d w y) :
    egSmall φ (L+K) d w (egJoin A D x y) := by
  constructor
  · intro j
    rw [add_mul,pow_add]
    rcases j with i|i
    · change esArch ((A:ℤ)*x i) ≤ _
      rw [AbsoluteValue.map_mul,esArch_natAbs,Int.natAbs_natCast]
      exact mul_le_mul (by exact_mod_cast ha) (hx.1 i) (esArch.nonneg _) (by positivity)
    change esArch (-((D:ℤ)*y i)) ≤ _
    rw [AbsoluteValue.map_neg,AbsoluteValue.map_mul,esArch_natAbs,Int.natAbs_natCast]
    exact mul_le_mul (by exact_mod_cast hd) (hy.1 i) (esArch.nonneg _) (by positivity)
  intro j
  rcases j with i|i
  · change egBill φ ((A:ℤ)*x i) ≤ _
    rw [egBill_mul,hA,one_mul]
    exact hx.2 _
  change egBill φ (-((D:ℤ)*y i)) ≤ _
  rw [show egBill φ (-((D:ℤ)*y i)) = egBill φ ((D:ℤ)*y i) by simp [egBill],
    egBill_mul,hD,one_mul]
  exact hy.2 _

theorem egJoin_impossible (hp : esPlaces φ) (K d L : ℕ) (σ : Type) [Fintype σ] :
    ∀ᶠ w : ℕ in atTop, ∀ A D : ℕ, egBill φ A = 1 → egBill φ D = 1 →
    A ≤ 2^(L*w) → D ≤ 2^(L*w) →
    (∀ p q : ℕ, 0 < p → 0 < q → p ≤ 2^((K+2)*w) → q ≤ 2^((K+2)*w) → p*A ≠ q*D) →
    ∀ x y : σ → ℤ, egSmall φ K d w x → egSmall φ K d w y →
      (A:ℤ)*(∑ i,x i) ≠ 0 →
      (2:ℝ)^((2*Fintype.card σ*d+2)*w) * esArch ((A:ℤ)*(∑ i,x i) - (D:ℤ)*(∑ i,y i)) ≤
        esArch ((A:ℤ)*(∑ i,x i)) → False := by
  filter_upwards [egSparse_sum hp (L+K) d (egSide σ),eventually_ge_atTop (Fintype.card σ)] with
    w hw hc A D hA hD ha hd he x y hx hy
  have hh := hw _ (egJoin_small hA hD ha hd hx hy) (egJoin_split hc hx.1 hy.1 he)
  rw [egJoin_sum,egJoin_sum_left,Fintype.card_sum,← two_mul] at hh
  exact hh

end
end

section

section
open Finset Matrix Filter
open scoped Classical
variable {σ ν : Type} [Fintype σ] [Fintype ν]
  {φ : Option ν → AbsoluteValue ℤ ℝ}
  {w n h k d m C K : ℕ} {x c : σ → ℤ}

lemma egBill_prime {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {a : ℕ}
    (ha : 0 < a) (he : a.primeFactors ⊆ S) :
    egBill (esQPlace S hS) a = 1 := by
  rw [egBill,Fintype.prod_option,esPart_product hS (by positivity),Int.natAbs_natCast,
    esPart_full ha.ne' he]
  change esArch (a:ℤ)*((a:ℝ))⁻¹ = 1
  rw [esArch_natAbs,Int.natAbs_natCast,mul_inv_cancel₀ (by positivity)]

lemma egPlaces_exists {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p),
      egBill (esQPlace S hS) a = 1 ∧ egBill (esQPlace S hS) b = 1 := by
  let S := a.primeFactors ∪ b.primeFactors
  have hS (p : ℕ) (hp : p ∈ S) : Nat.Prime p := by
    rcases Finset.mem_union.mp hp with h|h
    · exact Nat.prime_of_mem_primeFactors h
    exact Nat.prime_of_mem_primeFactors h
  exact ⟨S,hS,egBill_prime hS (by omega) Finset.subset_union_left,
    egBill_prime hS (by omega) Finset.subset_union_right⟩

lemma egBill_power {a : ℕ} (ha : egBill φ a = 1) (n : ℕ) :
    egBill φ ((a^n:ℕ):ℤ) = 1 := by
  rw [Nat.cast_pow,egBill_pow,ha,one_pow]

lemma egBill_factored {a : ℕ} (hp : esPlaces φ) (ha : egBill φ a = 1)
    {z : ℤ} {n : ℕ} (h : (a:ℤ)^n ∣ z) {B : ℝ} (hb : esArch z ≤ B*(a:ℝ)^n) :
    egBill φ z ≤ B := by
  obtain ⟨u,rfl⟩ := h
  have hne : a ≠ 0 := by
    intro he
    rw [he,Nat.cast_zero] at ha
    simp [egBill,Fintype.prod_option] at ha
  rw [egBill_mul,egBill_pow,ha,one_pow,one_mul]
  apply (egBill_le hp u).trans
  rw [AbsoluteValue.map_mul,AbsoluteValue.map_pow,esArch_natAbs,Int.natAbs_natCast,
    mul_comm B] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

lemma egSmall_mul {y : σ → ℤ}
    (hx : egSmall φ K d w x) (hy : egSmall φ K d w y) :
    egSmall φ (K+K) (d+d) w (fun p : σ × σ => x p.1*y p.2) := by
  constructor
  · intro j
    rw [AbsoluteValue.map_mul,add_mul,pow_add]
    exact mul_le_mul (hx.1 _) (hy.1 _) (esArch.nonneg _) (by positivity)
  intro j
  rw [egBill_mul,add_mul,pow_add]
  exact mul_le_mul (hx.2 _) (hy.2 _) (egBill_nonneg _ _) (by positivity)

end
end

section

section EPVAPI
open Finset Filter
open scoped Classical

def epvSeparated (W : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → W ≤ 2*(b-a)

def epvWindow (H : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, b-a ≤ H

def epvIter : ℕ → ℕ
  | n => if h : 1 < n then epvIter (Nat.log 2 n) + 1 else 1
termination_by n => n
decreasing_by exact Nat.log_lt_self 2 (by omega)

def epvDepth (a b C t h : ℕ) : Prop :=
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧
    2^t ≤ C*a^i ∧ a^i ≤ C*2^t ∧ 2^t ≤ C*b^j ∧ b^j ≤ C*2^t ∧
    2^h * Nat.dist (a^i) (b^j) ≤ b^j

def epvSpacings (a b : ℕ) : Prop :=
  ∀ C : ℕ, ∃ E : ℕ, 1 ≤ E ∧
    (∀ t h : ℕ, epvDepth a b C t h → h ≤ E*(Nat.log 2 (t+2)+1)) ∧
    ∀ t u h : ℕ, epvDepth a b C t h → epvDepth a b C u h → E < u-t →
      h ≤ E*(Nat.log 2 (u-t+2)+1)

def epvMiss (B : Finset ℕ) (a W K : ℕ) : Prop :=
  ¬epfIgnition B a (a+2*W) (a+6*W) K

structure epvTiming (B : Finset ℕ) (C : ℕ) : Prop where
  pos : 1 ≤ C
  dense : ∀ᶠ n : ℕ in atTop, ∀ W K : ℕ, C*n ≤ W → W ≤ 2^n → C*K ≤ n →
    ∀ S : Finset ℕ, epvSeparated W S → epvWindow (2^n) S →
      (∀ a ∈ S, epvMiss B a W K) → S.card ≤ 2^(n/10)
  sparse : ∀ᶠ n : ℕ in atTop, ∀ W K : ℕ, C*n ≤ W → W ≤ 2^n →
    ∀ S : Finset ℕ, epvSeparated W S → epvWindow (2^n) S →
      (∀ a ∈ S, epvMiss B a W K) → S.card ≤ (n+1)^(C*(K+1))
  absolute : ∀ᶠ n : ℕ in atTop, ∀ a W K : ℕ, a ≤ 2^n → W ≤ 2^n → 2^n ≤ W^10 →
    C*K*(Nat.log 2 (n+2)+1) ≤ n → epfIgnition B a (a+2*W) (a+6*W) K

structure epvSchedule (B : Finset ℕ) (R R' θ C : ℝ) (W₀ : ℕ)
    (T : ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℕ) : Prop where
  rpos : 0 < R
  slack : R < R'
  lt_one : R' < 1
  decay : 0 < θ ∧ θ < 1/2
  cost : 1 ≤ C
  pos : 1 ≤ W₀
  mono : ∀ W a, Monotone (G W a)
  small : ∀ W a h, h ≤ 8*W → G W a h = 0
  chain : ∀ W a h : ℕ, W₀ ≤ W → 8*W ≤ h →
    let m := G W a h
    ∃ v : ℕ → ℕ, a+8*W ≤ v 0 ∧ v m = a+h ∧
      (∀ n < m, v n < v (n+1)) ∧
      (∀ n < m, epfRelation B T a (v n) (v (n+1))) ∧
      ∀ n < m, ∀ y : ℕ, a+y < v (n+1) → G W a y ≤ n+1
  fixed : ∀ W h : ℕ, W₀ ≤ W → ∀ S : Finset ℕ, epvSeparated W S → epvWindow h S →
    ∑ a ∈ S, R' ^ (G W a h) ≤ C
  varying : ∀ W h x : ℕ, W₀ ≤ W → ∀ S : Finset ℕ, epvSeparated W S →
    (∀ a ∈ S, a ≤ x ∧ x-a ≤ h) →
    ∑ a ∈ S, R' ^ (G W a (x-a)) ≤ C * epvIter h
  remote : ∀ W a N j : ℕ, W₀ ≤ W → W ≤ N → a ≤ N →
    R ^ (G W a (2^j*N)) ≤ C * θ^j * R' ^ (G W a N)
  pair : ∀ W a b n j : ℕ, W₀ ≤ W → 8*W*2^j ≤ b-a → b-a ≤ 2^n →
    (j:ℝ) ≤ C * (G W a (8*W*2^j) + (G W b (8*W*2^j):ℝ) + 1) * (Nat.log 2 (n+2)+1)
  absolute : ∀ W a n j : ℕ, W₀ ≤ W → a ≤ 2^n → 8*W*2^j ≤ 2^n →
    (j:ℝ) ≤ C * (G W a (8*W*2^j) + (1:ℝ)) * (Nat.log 2 (n+2)+1)

def epvSchedules (B : Finset ℕ) (R : ℝ) : Prop :=
  ∃ (R' θ C : ℝ) (W₀ : ℕ) (T : ℕ → ℝ) (G : ℕ → ℕ → ℕ → ℕ),
    epvSchedule B R R' θ C W₀ T G

end EPVAPI
end

section

section
open AddChar ZMod ComplexConjugate Finset
open scoped Classical
variable {ι σ : Type} [Fintype ι] [Fintype σ] {M : ℕ} [NeZero M]

lemma evChar_sum (f : ι → ZMod M) :
    stdAddChar (∑ i,f i) = ∏ i,stdAddChar (f i) := by
  generalize (Finset.univ : Finset ι) = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi,prod_insert hi,map_add_eq_mul,ih]

lemma evOrthogonal (x y : ι → ZMod M) :
    ∑ k : ι → ZMod M,stdAddChar (k ⬝ᵥ (x-y)) =
      if x=y then (M:ℂ)^Fintype.card ι else 0 := by
  simp only [dotProduct,Pi.sub_apply,evChar_sum]
  rw [← Fintype.prod_sum (κ:=fun _ : ι => ZMod M) (fun i j => stdAddChar (j*(x i-y i)))]
  simp_rw [epf_char_orthog]
  by_cases he : x = y
  · simp [he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [ite_eq_right he]
  exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma evParseval {P : σ → ι → ZMod M} (hp : Function.Injective P) :
    ∑ k : ι → ZMod M, ‖∑ x : σ,stdAddChar (k ⬝ᵥ P x)‖^2 =
      (M:ℝ)^Fintype.card ι * Fintype.card σ := by
  apply Complex.ofReal_injective
  have he (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z*conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hc (k : ι → ZMod M) (x y : σ) :
      stdAddChar (k ⬝ᵥ P x)*stdAddChar (-(k ⬝ᵥ P y)) =
        stdAddChar (k ⬝ᵥ (P x-P y)) := by
    rw [dotProduct_sub,sub_eq_add_neg,map_add_eq_mul]
  rw [Complex.ofReal_sum]
  simp only [he,map_sum,epf_char_conj,sum_mul,mul_sum,hc]
  rw [sum_comm]
  apply Eq.trans (b:=∑ _ : σ,(M:ℂ)^Fintype.card ι)
  · apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    simp only [evOrthogonal,hp.eq_iff,sum_ite_eq',mem_univ,ite_true]
  simp [mul_comm]

end
end

section

section
open AddChar ZMod ComplexConjugate Finset
open scoped Classical
variable {ι σ : Type} [Fintype ι] [Fintype σ] {M : ℕ} [NeZero M]

lemma evFourier_lower {f : σ → ℂ} (h : ∀ i, ‖f i - 1‖ ≤ 1/2) :
    (Fintype.card σ:ℝ)/2 ≤ ‖∑ i,f i‖ := by
  have hh := (norm_sum_le (univ:Finset σ) (fun i => f i-1)).trans
    (Finset.sum_le_card_nsmul _ _ _ (fun i _ => h i))
  rw [Finset.sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one] at hh
  have he := norm_sub_norm_le ((Fintype.card σ:ℕ):ℂ) (∑ i,f i)
  rw [norm_sub_rev,Complex.norm_natCast] at he
  linarith only [he,hh]

lemma evUncertainty [Nonempty σ] {P : σ → ι → ZMod M} (hp : Function.Injective P)
    (S : Finset (ι → ZMod M))
    (h : ∀ z ∈ S, ∀ x : σ, ‖stdAddChar (z ⬝ᵥ P x)-1‖ ≤ 1/2) :
    S.card * Fintype.card σ ≤ 4*M^Fintype.card ι := by
  have h1 := (Finset.sum_le_sum (s:=S) (fun z hz =>
    pow_le_pow_left₀ (by positivity) (evFourier_lower (h z hz)) 2)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => sq_nonneg _))
  rw [Finset.sum_const,nsmul_eq_mul,evParseval hp] at h1
  have hs : (0:ℝ) < Fintype.card σ := by positivity
  have hh : (S.card:ℝ)*Fintype.card σ ≤ 4*(M:ℝ)^Fintype.card ι := by
    apply le_of_mul_le_mul_right _ hs
    linarith only [h1]
  exact_mod_cast hh

lemma evChar_bound {z : ℤ} (h : 16*z.natAbs ≤ M) :
    ‖stdAddChar (z:ZMod M)-1‖ ≤ 1/2 := by
  apply (epf_char_chord _).2.trans
  rw [div_le_iff₀ (show (0:ℝ) < M by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M))]
  have hh := epf_len_zcast (M:=M) z
  have he : (16:ℝ)*z.natAbs ≤ M := by exact_mod_cast h
  rw [Nat.cast_natAbs,Int.cast_abs] at he
  linarith only [hh,he]

end
end

section

section
open AddChar ZMod ComplexConjugate Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {M : ℕ} [NeZero M]
  {q : ι → ℕ} {S : Finset (ι → ℤ)}
  {A X Y L T D B c d t l u : ℕ}

abbrev evLabel (ι : Type) (T L : ℕ) := Fin T × (ι → Fin L)

def evTube (q : ι → ℕ) (T L M : ℕ) (v : evLabel ι T L) (i : ι) : ZMod M :=
  (v.1.val:ZMod M)*q i + (v.2 i).val

def evReduce (M : ℕ) (z : ι → ℤ) (i : ι) : ZMod M := z i

def evBox (q : ι → ℕ) (X Y c : ℕ) (z : ι → ℤ) : Prop :=
  (∀ i, (z i).natAbs ≤ c*Y) ∧ (∑ i,(q i:ℤ)*z i).natAbs ≤ c*X

omit [NeZero M] [Fintype ι] in
lemma evReduce_inj {K : ℕ} (hK : 2*K < M)
    (h : ∀ z ∈ S, ∀ i,(z i).natAbs ≤ K) :
    Set.InjOn (evReduce (ι:=ι) M) (↑S) := by
  intro z hz z' hz' he
  ext i
  have hh : (z i:ZMod M) = (z' i:ZMod M) := congrFun he i
  rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at hh
  have ht := Int.natAbs_sub_le (z' i) (z i)
  have := h z hz i
  have := h z' hz' i
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by omega))).symm

omit [NeZero M] in
lemma evTube_cast (q : ι → ℕ) (z : ι → ℤ) (v : evLabel ι T L) :
    evReduce M z ⬝ᵥ evTube q T L M v =
      (((v.1.val:ℤ)*(∑ i,(q i:ℤ)*z i) + ∑ i,((v.2 i).val:ℤ)*z i:ℤ):ZMod M) := by
  unfold evReduce evTube
  rw [dotProduct]
  push_cast
  simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

lemma evTube_bound {z : ι → ℤ} (hz : evBox q X Y c z) (v : evLabel ι T L) :
    ((v.1.val:ℤ)*(∑ i,(q i:ℤ)*z i) + ∑ i,((v.2 i).val:ℤ)*z i).natAbs ≤
      T*(c*X) + Fintype.card ι*(L*(c*Y)) := by
  apply (Int.natAbs_add_le _ _).trans
  apply Nat.add_le_add
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul v.1.isLt.le hz.2
  have he : |∑ i,((v.2 i).val:ℤ)*z i| ≤ (Fintype.card ι:ℤ)*(L*(c*Y:ℤ)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_card_nsmul _ _ _ (fun i _ =>
      show |((v.2 i).val:ℤ)*z i| ≤ L*(c*Y:ℤ) by
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ (v.2 i).val)]
        exact mul_le_mul (by exact_mod_cast (v.2 i).isLt.le)
          (by rw [Int.abs_eq_natAbs]; exact_mod_cast hz.1 i)
          (abs_nonneg _) (by positivity))).trans
    rw [card_univ,nsmul_eq_mul]
  rw [Int.abs_eq_natAbs] at he
  exact_mod_cast he

end
end

section

section
open AddChar ZMod ComplexConjugate Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {M : ℕ} [NeZero M]
  {q : ι → ℕ} {S : Finset (ι → ℤ)}
  {A X Y L T D B c d t l u : ℕ}

lemma evTube_count (hi : Function.Injective (evTube q T L M)) (hT : 0 < T) (hL : 0 < L)
    (h1 : 2*(c*Y) < M) (h2 : 16*(T*(c*X)+Fintype.card ι*(L*(c*Y))) ≤ M)
    (h : ∀ z ∈ S, evBox q X Y c z) :
    S.card * (T*L^Fintype.card ι) ≤ 4*M^Fintype.card ι := by
  let : NeZero L := ⟨hL.ne'⟩
  let : NeZero T := ⟨hT.ne'⟩
  let U := S.image (evReduce M)
  have he (z) (hz : z ∈ U) (v : evLabel ι T L) :
      ‖stdAddChar (z ⬝ᵥ evTube q T L M v)-1‖ ≤ 1/2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rw [evTube_cast]
    exact evChar_bound ((Nat.mul_le_mul_left _ (evTube_bound (h x hx) v)).trans h2)
  have hh := evUncertainty hi U he
  have hc : U.card = S.card :=
    Finset.card_image_of_injOn (evReduce_inj h1 (fun z hz => (h z hz).1))
  simp only [hc,evLabel,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] at hh
  exact hh

lemma evTube_triple (hi : Function.Injective (evTube q (A*Y) L (D*L*Y))) (hL : 0 < L)
    (hY : 0 < Y) (hA : 0 < A) (hx : L = A*X) (hD : 64*c < D)
    (h3 : Fintype.card ι = 3) (h : ∀ z ∈ S, evBox q X Y c z) :
    S.card*A ≤ (4*D^3)*Y^2 := by
  have hd : 0 < D := by omega
  have : NeZero (D*L*Y) := ⟨by positivity⟩
  have h1 : 2*(c*Y) < D*L*Y := by
    rw [← mul_assoc]
    have hh : D ≤ D*L := by simpa using Nat.mul_le_mul_left D hL
    exact Nat.mul_lt_mul_of_pos_right (by omega) hY
  have h2 : 16*(A*Y*(c*X)+Fintype.card ι*(L*(c*Y))) ≤ D*L*Y := by
    rw [h3,show A*Y*(c*X) = L*(c*Y) by rw [hx]; ring]
    linarith only [Nat.mul_le_mul_right (L*Y) hD.le]
  have hh := evTube_count hi (Nat.mul_pos hA hY) hL h1 h2 h
  rw [h3] at hh
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Y*L^3 by positivity)
  linarith only [hh]

end
end

section

section
open AddChar ZMod ComplexConjugate Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {M : ℕ} [NeZero M]
  {q : ι → ℕ} {S : Finset (ι → ℤ)}
  {A X Y L T D B c d t l u : ℕ}

def evBad (q : ι → ℕ) (A Y d : ℕ) : Prop :=
  ∃ (x : ℝ) (r : ι → ℤ), r ≠ 0 ∧
    ∀ i, 2*q i*|x| ≤ A ∧ (d:ℝ)*Y*|q i*x-r i| ≤ 1

omit [NeZero M] [Fintype ι] in
lemma evTube_coincidence {v w : evLabel ι T L}
    (h : evTube q T L M v = evTube q T L M w) :
    ∃ r : ι → ℤ, ∀ i,
      (w.1.val-v.1.val:ℤ)*q i + ((w.2 i).val-(v.2 i).val:ℤ) = M*r i := by
  have hh (i) : (M:ℤ) ∣ (w.1.val-v.1.val:ℤ)*q i + ((w.2 i).val-(v.2 i).val:ℤ) := by
    have he : (((v.1.val*q i+(v.2 i).val:ℤ):ZMod M)) =
        ((w.1.val*q i+(w.2 i).val:ℤ):ZMod M) := by push_cast; exact congrFun h i
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd] at he
    convert he using 1
    ring
  exact Classical.axiomOfChoice hh

lemma evFin_dist {t : ℕ} (x y : Fin t) : (x.val-y.val:ℤ).natAbs < t := by omega

omit [Fintype ι] in
lemma evTube_nonzero [Nonempty ι] {v w : evLabel ι T L} {r : ι → ℤ}
    (hne : v ≠ w) (hq : ∀ i, L ≤ q i)
    (h : ∀ i, (w.1.val-v.1.val:ℤ)*q i + ((w.2 i).val-(v.2 i).val:ℤ) = M*r i) :
    r ≠ 0 := by
  intro hr
  subst r
  have he (i) : (w.1.val-v.1.val:ℤ)*q i = -((w.2 i).val-(v.2 i).val:ℤ) :=
    eq_neg_of_add_eq_zero_left (by simpa using h i)
  have ht : w.1.val = v.1.val := by
    by_contra ht
    let i := Classical.arbitrary ι
    have hh := congrArg Int.natAbs (he i)
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at hh
    have hp : 1 ≤ (w.1.val-v.1.val:ℤ).natAbs := by omega
    have h1 := Nat.mul_le_mul_right (q i) hp
    rw [one_mul,hh] at h1
    exact (evFin_dist (w.2 i) (v.2 i)).not_ge ((hq i).trans h1)
  apply hne
  refine Prod.ext (Fin.ext ht.symm) (funext fun i => Fin.ext ?_)
  have := he i
  rw [ht,sub_self,zero_mul] at this
  omega

end
end

section

section
open AddChar ZMod ComplexConjugate Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {M : ℕ} [NeZero M]
  {q : ι → ℕ} {S : Finset (ι → ℤ)}
  {A X Y L T D B c d t l u : ℕ}

lemma evFin_dist_real {t : ℕ} (x y : Fin t) : |(x.val:ℝ)-y.val| ≤ t := by
  have hh : (((x.val-y.val:ℤ).natAbs:ℕ):ℝ) ≤ t := by exact_mod_cast (evFin_dist x y).le
  simpa only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast] using hh

lemma evDual_bound {X : ℕ} {u z r : ℤ}
    (hD : 0 < D) (hL : 0 < L) (hY : 0 < Y) (hd : d ≤ D) (hq : 2*X ≤ D*L)
    (hu : |(u:ℝ)| ≤ A*Y) (hz : |(z:ℝ)| ≤ L)
    (he : u*X+z = (D*L*Y:ℤ)*r) :
    2*X*|(u:ℝ)/(D*L*Y)| ≤ A ∧ (d:ℝ)*Y*|X*((u:ℝ)/(D*L*Y))-r| ≤ 1 := by
  have hm : 0 < (D:ℝ)*L*Y := by positivity
  have hq' : 2*(X:ℝ) ≤ D*L := by exact_mod_cast hq
  have he' : (u:ℝ)*X+z = (D:ℝ)*L*Y*r := by exact_mod_cast he
  constructor
  · rw [abs_div,abs_of_pos hm,← mul_div_assoc,div_le_iff₀ hm]
    linarith only [mul_le_mul hq' hu (abs_nonneg _) (by positivity)]
  have he'' : X*((u:ℝ)/(D*L*Y))-r = -(z:ℝ)/(D*L*Y) := by
    rw [← mul_div_assoc,div_sub' hm.ne']
    congr 1
    linarith only [he']
  rw [he'',abs_div,abs_neg,abs_of_pos hm,← mul_div_assoc,div_le_iff₀ hm,one_mul]
  have hd' : (d:ℝ) ≤ D := by exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul hd' hz (abs_nonneg _) (by positivity)) (Nat.cast_nonneg (α:=ℝ) Y)]

omit [Fintype ι] in
lemma evTube_inj [Nonempty ι]
    (hD : 0 < D) (hL : 0 < L) (hY : 0 < Y) (hd : d ≤ D)
    (hl : ∀ i, L ≤ q i) (hq : ∀ i, 2*q i ≤ D*L) (hb : ¬evBad q A Y d) :
    Function.Injective (evTube q (A*Y) L (D*L*Y)) := by
  have : NeZero (D*L*Y) := ⟨by positivity⟩
  intro v w h
  by_contra hne
  obtain ⟨r,hr⟩ := evTube_coincidence h
  apply hb
  refine ⟨(((w.1.val-v.1.val:ℤ):ℝ)/(D*L*Y)),r,evTube_nonzero hne hl hr,?_⟩
  intro i
  have he := hr i
  rw [Nat.cast_mul,Nat.cast_mul] at he
  exact evDual_bound hD hL hY hd (hq i)
    (by simpa using evFin_dist_real w.1 v.1)
    (by simpa using evFin_dist_real (w.2 i) (v.2 i)) he

lemma evDual_count (h3 : Fintype.card ι = 3) (hL : 0 < L)
    (hY : 0 < Y) (hA : 0 < A) (hx : L = A*X) (hD : 64*c < D) (hd : d ≤ D)
    (hl : ∀ i, L ≤ q i) (hq : ∀ i, 2*q i ≤ D*L) (hb : ¬evBad q A Y d)
    (h : ∀ z ∈ S, evBox q X Y c z) : S.card*A ≤ (4*D^3)*Y^2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact evTube_triple (evTube_inj (by omega) hL hY hd hl hq hb) hL hY hA hx hD h3 h

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def evRadices (B : Finset ℕ) (l : ℕ) : B → ℕ := fun b => epfQ b l

def evBlocked (B : Finset ℕ) (d t l u : ℕ) : Prop :=
  evBad (evRadices B l) (2^(l-t)) (2^(u-l)) d

noncomputable def evAllowance (B : Finset ℕ) (d c : ℕ) : ℝ :=
  4*(64*(c:ℝ)+d+2*B.sup id+1)^3

theorem evRelation {d l : ℕ} (h3 : B.card = 3) (hr : ∀ b ∈ B, 2 ≤ b) (ht : t ≤ l)
    (hu : ¬evBlocked B d t l u) :
    epfRelation B (evAllowance B d) t l u := by
  intro c _ S h
  let D := 64*c+d+2*B.sup id+1
  let q := evRadices B l
  have hl (b : B) : 2^l ≤ q b := epfQ_ge (hr _ b.property) _
  have hq (b : B) : 2*q b ≤ D*2^l := by
    have hh : b.val ≤ B.sup id := Finset.le_sup (f:=id) b.property
    have hh' : 2*b.val ≤ D := by unfold D; omega
    have h1 : q b ≤ b.val*2^l := (epfQ_lt (hr _ b.property) _).le
    exact (Nat.mul_le_mul_left 2 h1).trans
      (by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ hh')
  have hx : 2^l = 2^(l-t)*2^t := by rw [←pow_add,Nat.sub_add_cancel ht]
  have hs : ∀ z ∈ S, evBox q (2^t) (2^(u-l)) c z := h
  have hh := evDual_count (ι:=B) (by rwa [Fintype.card_coe])
    (by positivity) (by positivity) (by positivity) hx
    (by unfold D; omega : 64*c < D) (by unfold D; omega : d ≤ D) hl hq hu hs
  rw [show 2*(u-l) = (u-l)*2 by ring,pow_mul,evAllowance]
  unfold D at hh
  exact_mod_cast hh

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def evStrength (B : Finset ℕ) := 8*(B.sup id + 1)

lemma evStrength_ge (B : Finset ℕ) : 8 ≤ evStrength B := by unfold evStrength; omega

lemma evStrength_ge_base (hb : b ∈ B) : 8*b ≤ evStrength B := by
  have hh : b ≤ B.sup id := Finset.le_sup (f:=id) hb
  unfold evStrength
  omega

lemma evBlocked_lower {l : ℕ} (hr : ∀ b ∈ B, 2 ≤ b) {r : B → ℤ}
    (hne : r ≠ 0)
    (he : ∀ i, (evStrength B:ℝ)*(2^(u-l):ℕ)*|evRadices B l i*x-r i| ≤ 1) :
    4 ≤ (evStrength B:ℝ)*2^l*|x| := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  change r i ≠ 0 at hi
  have hp : (1:ℝ) ≤ |(r i:ℝ)| := by
    have hh : (1:ℤ) ≤ |r i| := by have := abs_pos.mpr hi; omega
    exact_mod_cast hh
  have hd : (8:ℝ) ≤ evStrength B := by exact_mod_cast evStrength_ge B
  have hh1 : (8:ℝ) ≤ (evStrength B:ℝ)*(2^(u-l):ℕ) := by
    exact hd.trans (le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast Nat.two_pow_pos (u-l)))
  have hh2 := (mul_le_mul_of_nonneg_right hh1 (abs_nonneg _)).trans (he i)
  have hh3 := abs_sub_le (r i:ℝ) (evRadices B l i*x) 0
  rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,Nat.abs_cast] at hh3
  have hi' : (evRadices B l i:ℝ) ≤ i.val*2^l := (epfQ_lt_real (hr _ i.property) _).le
  have hs : (8:ℝ)*i.val ≤ evStrength B := by exact_mod_cast evStrength_ge_base i.property
  linarith only [hp,hh2,hh3,mul_le_mul_of_nonneg_right hi' (abs_nonneg x),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (2:ℝ)^l*|x| by positivity)]

lemma evBlocked_near {l : ℕ} (hr : ∀ b ∈ B, 2 ≤ b)
    (h : evBlocked B (evStrength B) t l u) :
    ∃ x : ℝ, ∀ b ∈ B, epfNear (epfQ b l) x (l-t) (u-l) := by
  obtain ⟨x,r,hne,he⟩ := h
  have h1 := evBlocked_lower (l:=l) (u:=u) (x:=x) hr hne (fun i => (he i).2)
  have hx : x ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  refine ⟨|x|,?_⟩
  intro b hb
  let i : B := ⟨b,hb⟩
  have hp := hr b hb
  refine epfNear_of (epfQ_pos hp _) hx (by exact_mod_cast (he i).1) (z:=r i) ?_
  have h2 := le_trans h1 (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (epfQ_ge_real hp l) (Nat.cast_nonneg (α:=ℝ) (evStrength B)))
    (abs_nonneg x))
  have h3 := (he i).2
  push_cast at h3
  change (evStrength B:ℝ)*2^(u-l)*|epfQ b l*x-r i| ≤ 1 at h3
  have hd : 0 < (evStrength B:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 8) (evStrength_ge B)
  apply le_of_mul_le_mul_left _ hd
  rw [pow_add]
  linarith only [h2,h3]

lemma evBlocked_pair {l : ℕ} (hr : ∀ b ∈ B, 2 ≤ b) (ha : a ∈ B) (hb : b ∈ B)
    (h : evBlocked B (evStrength B) t l u) :
    epfPairWitness a b l (l-t) (u-l) := by
  obtain ⟨_,he⟩ := evBlocked_near hr h
  exact epfNear_pair (he _ ha) (he _ hb)

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma evGapNe (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ E : ℕ, 1 ≤ E ∧
      ∀ i j H h p q : ℕ, 1 ≤ H → 1 ≤ h → i ≤ 2^h → j ≤ 2^h →
      0 < p → p ≤ 2^H → 0 < q → q ≤ 2^H → p*a^i ≠ q*b^j →
      q*b^j ≤ 2^(E*H*h^3) * Nat.dist (p*a^i) (q*b^j) := by
  obtain ⟨C,hC,h⟩ := elRelative ha hb hi
  refine ⟨2*C+1,by omega,?_⟩
  intro i j H h' p q hH hh hi' hj' hp hp' hq hq' he
  have hc : 2^h' ≤ H*2^h' := by simpa using Nat.mul_le_mul_right (2^h') hH
  have ht := h i j H h' q p hH hh hq hp (elHeight_cast hq') (elHeight_cast hp')
    (elExponent_cast (hi'.trans hc)) (elExponent_cast (hj'.trans hc)) (elRatio_ne ha hb hp hq he)
  have h1 := elDist_lower (k:=C*H*h'^3) (elRatio_eq ha hb hp hq i j) (by push_cast; exact ht)
  apply h1.trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide)
  linarith only [show 0 < H*h'^3 by positivity]

lemma evWitness_nontrivial {H p q : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (ht : 1 ≤ t) (hH : H ≤ t)
    (hp : 0 < p) (hp' : p ≤ 2^H) (hq : 0 < q) (hq' : q ≤ 2^H) :
    q*epfQ a t ≠ p*epfQ b t := by
  have hc : Nat.Coprime (epfQ a t) (epfQ b t) := hcop.pow _ _
  intro he
  have hd : epfQ a t ∣ p := hc.dvd_of_dvd_mul_right
    (by rw [← he]; exact Nat.dvd_mul_left _ _)
  have he' : epfQ b t ∣ q := hc.symm.dvd_of_dvd_mul_right
    (by rw [he]; exact Nat.dvd_mul_left _ _)
  have h1 := (Nat.le_of_dvd hp hd).trans (hp'.trans (Nat.pow_le_pow_right (by decide) hH))
  have h2 := (Nat.le_of_dvd hq he').trans (hq'.trans (Nat.pow_le_pow_right (by decide) hH))
  have h3 := h1.antisymm (epfQ_ge ha _)
  have h4 := h2.antisymm (epfQ_ge hb _)
  have hh : 1 < 2^t := one_lt_pow₀ (by decide) (by omega)
  rw [h3,h4,Nat.coprime_self] at hc
  omega

end
end

section

section
open Finset
open scoped Classical
variable {a b n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

lemma epfWitness_mono {H : ℕ} (h : i ≤ j) (hw : epfPairWitness a b t H j) :
    epfPairWitness a b t H i := by
  obtain ⟨x,y,hx,hy,hx',hy',he⟩ := hw
  exact ⟨x,y,hx,hy,hx',hy',(Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) h)).trans he⟩

lemma epfWitness_absolute (ha : 2 ≤ a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ t H h k : ℕ, 1 ≤ H → H ≤ t → 1 ≤ h → t ≤ 2^h →
      C*H*h^3 ≤ k → ¬epfPairWitness a b t H k := by
  obtain ⟨E,hE,h⟩ := evGapNe ha hb hi
  refine ⟨E+2,by omega,?_⟩
  intro t H h' k hH hHt hh ht hk hw
  obtain ⟨x,y,hx,hy,hx',hy',he⟩ := hw
  have hn := evWitness_nontrivial ha hb hcop (hH.trans hHt) hHt hx hx' hy hy'
  have h1 : x*epfQ b t ≤ 2^(E*H*h'^3)*Nat.dist (y*epfQ a t) (x*epfQ b t) :=
    h _ _ H h' y x hH hh ((epfQIdx_le ha t).trans ht) ((epfQIdx_le hb t).trans ht)
      hy hy' hx hx' hn
  rw [mul_comm (epfQ a t),mul_comm (epfQ b t)] at he
  have hb' := epfQ_pos hb t
  exact epfPair_end (by positivity) (he.trans (Nat.le_add_right _ _)) h1
    (by linarith only [hk,show 0 < H*h'^3 by positivity])

theorem evBlocked_input (hr : ∀ b ∈ B, 2 ≤ b) (ha : a ∈ B) (hb : b ∈ B)
    (hcop : Nat.Coprime a b) (hi : ∀ i j : ℕ, 0 < i → 0 < j → a^i ≠ b^j) :
    ∃ C : ℕ, 1 ≤ C ∧
    (∀ t H h k : ℕ, 1 ≤ H → 1 ≤ h → t+H ≤ 2^h → C*H*h^3 ≤ k →
      ¬evBlocked B (evStrength B) t (t+H) (t+H+k)) ∧
    ∀ t u H h k : ℕ, 1 ≤ H → 1 ≤ h → C*H ≤ u-t → u-t ≤ H*2^h → C*H*h^3 ≤ k →
      evBlocked B (evStrength B) t (t+H) (t+H+k) →
      evBlocked B (evStrength B) u (u+H) (u+H+k) → False := by
  obtain ⟨A,hA,hA'⟩ := epfWitness_absolute (hr _ ha) (hr _ hb) hcop hi
  obtain ⟨D,hD,hD'⟩ := epfPair_fallback_nat (hr _ ha) (hr _ hb) hi
  have hl (t H k : ℕ) (h : evBlocked B (evStrength B) t (t+H) (t+H+k)) :
      epfPairWitness a b (t+H) H k := by
    simpa using evBlocked_pair hr ha hb h
  refine ⟨max A D,by omega,?_,?_⟩
  · intro t H h k hH hh ht hk he
    exact hA' (t+H) H h k hH (by omega) hh ht ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (le_max_left A D))).trans hk) (hl _ _ _ he)
  intro t u H h k hH hh hu hu' hk he he'
  have h1 : D*H ≤ u+H-(t+H) := by
    rw [Nat.add_sub_add_right]
    exact (Nat.mul_le_mul_right _ (le_max_right A D)).trans hu
  exact hD' _ _ _ _ _ hH hh h1 (by rwa [Nat.add_sub_add_right])
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right A D))).trans hk)
    (hl _ _ _ he) (hl _ _ _ he')

end
end

section

section
open Finset Filter
open scoped Classical
variable {a b W H R C D E K L h r p q n m t u v w i j k : ℕ} {B : Finset ℕ} {x y : ℝ}

def evShell (t : ℕ) (x : ℝ) : Prop :=
  |x| ≤ 1/2 ∧ |x| *2^t ≤ 1 ∧ 1 < |x| *2^(t+1)

lemma evShell_of (hx : |x| ≤ 1/2) (ha : |x| * 2^a ≤ 1) (hs : 1 < |x| * 2^u) :
    ∃ t, a ≤ t ∧ t < u ∧ evShell t x := by
  let h : ∃ t : ℕ, 1 < |x| *2^t := ⟨u,hs⟩
  have hh : a < Nat.find h := by
    by_contra! hle
    exact (Nat.find_spec h).not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hle) (abs_nonneg x)).trans ha)
  have hu := Nat.find_min' h hs
  refine ⟨Nat.find h - 1,by omega,by omega,hx,
    le_of_not_gt (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)),?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  exact Nat.find_spec h

lemma evShell.pos (h : evShell t x) : 0 < |x| := by
  apply abs_pos.mpr
  intro hx
  have := h.2.2
  rw [hx,abs_zero,zero_mul] at this
  linarith

lemma evShell.half (h : evShell t x) : 1/2 ≤ 2^t*|x| := by
  have hh := h.2.2
  rw [pow_succ] at hh
  linarith only [hh]

lemma evShell.upper (h : evShell t x) : 2^t*|x| ≤ 1 := by rw [mul_comm]; exact h.2.1

lemma evQ_gcd (h : B.gcd id = 1) (t : ℕ) : B.gcd (fun b => epfQ b t) = 1 := by
  by_contra he
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd he
  have hd : p ∣ B.gcd id := Finset.dvd_gcd_iff.mpr fun b hb =>
    hp.dvd_of_dvd_pow (Finset.dvd_gcd_iff.mp hp' b hb)
  rw [h] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

lemma evCross_exists (hg : B.gcd id = 1)
    {X : ℕ → ℕ} (ht : ∀ b ∈ B, 0 < X b ∧ X b < epfQ b t) :
    ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ X b*epfQ a t ≠ X a*epfQ b t := by
  have hB : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.gcd_empty] at hg
    omega
  obtain ⟨a,ha⟩ := hB
  by_contra! h
  have he (b) (hb : b ∈ B) : X b*epfQ a t = X a*epfQ b t := by
    by_cases hne : a = b
    · rw [hne]
    exact h a ha b hb hne
  have hd : epfQ a t ∣ B.gcd (fun b => X a*epfQ b t) := Finset.dvd_gcd_iff.mpr
    fun b hb => by rw [← he b hb]; exact Nat.dvd_mul_left _ _
  rw [Finset.gcd_mul_left,evQ_gcd hg,mul_one,normalize_eq] at hd
  exact (ht a ha).2.not_ge (Nat.le_of_dvd (ht a ha).1 hd)

lemma evDigit_zero (b i : ℕ) : epfDigit b i 0 = 0 := by
  have h : epfRound 0 = 0 := Int.floor_eq_iff.mpr (by norm_num)
  simp [epfDigit,h]

end
end
