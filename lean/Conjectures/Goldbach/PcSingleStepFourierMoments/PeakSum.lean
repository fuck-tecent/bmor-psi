import Conjectures.Goldbach.PcSingleStepFourierMoments.Pole

noncomputable section
namespace PCMom
open Finset Real

structure Radix (b m M a A J : ℕ) : Prop where
  bp : 0 < b
  mp : 0 < m
  mb : m ≤ b
  close : 24*b ≤ 25*m
  width : 2*J+1 ≤ b
  window : M = 0 ∨ 14*J+7 ≤ b
  lo : a*b ≤ m*D
  hi : m*D ≤ A*b

variable {b m M a A J q d : ℕ} {f : ℝ → ℝ} {U H : ℝ}

theorem Radix.ratio (h : Radix b m M a A J) :
    val a ≤ (m:ℝ)/b ∧ (m:ℝ)/b ≤ val A := by
  have hbp := h.bp
  have := dpos
  unfold val
  exact ⟨(div_le_div_iff₀ dpos (by positivity)).mpr (by exact_mod_cast h.lo),
    (div_le_div_iff₀ (by positivity) dpos).mpr (by exact_mod_cast h.hi)⟩

theorem Radix.small (h : Radix b m M a A J) {y : ℝ} (hy : |y| ≤ (J:ℝ)+1/2) :
    M = 0 ∨ |y/b| ≤ 1/14 := by
  refine h.window.imp_right ?_
  intro hh
  have hbp := h.bp
  have he : 14*(J:ℝ)+7 ≤ b := by exact_mod_cast hh
  rw [abs_div,show |(b:ℝ)| = b from abs_of_nonneg (Nat.cast_nonneg b)]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)


theorem Radix.window_at (h : Radix b m M a A J) {y : ℝ} {l u : ℕ}
    (hl : val l ≤ |y|) (hu : |y| ≤ val u) :
    val (md a l) ≤ m*|y/b| ∧ m*|y/b| ≤ val (mu A u) := by
  rw [abs_div,show |(b:ℝ)| = b from abs_of_nonneg (Nat.cast_nonneg b), ← mul_div_assoc,mul_div_right_comm]
  exact ⟨mulLo h.ratio.1 hl,mulHi h.ratio.2 hu (abs_nonneg _)⟩

theorem Peak.atY (hp : Peak m M q d U H f) (h : Radix b m M a A J)
    (k F : ℕ) {l u : ℕ} {y : ℝ}
    (hl : val l ≤ |y|) (hu : |y| ≤ val u) (hy : |y| ≤ (J:ℝ)+1/2)
    (hf : val F ≤ G m (y/b)) :
    f (y/b) ≤ val (bill M q k F (otherG a A M l u)) - val (benefit q k F)*U := by
  apply hp.single _ _ _ (h.small hy) hf
  by_cases hm : M = 0
  · exact Or.inl hm
  have hw := h.window_at hl hu
  have hh := hp.hM.resolve_left hm
  exact Or.inr (otherBound hh.1 (Nat.pos_of_ne_zero hm) hh.2 hw.1 hw.2
    ((h.small hy).resolve_left hm))


theorem Peak.atSide (hp : Peak m M q d U H f) (h : Radix b m M a A J)
    (k : ℕ) {l u : ℕ} {y : ℝ}
    (hl : val l ≤ |y|) (hu : |y| ≤ val u) (hy : |y| ≤ (J:ℝ)+1/2) (hy' : 0 < |y|) :
    f (y/b) ≤ val (bill M q k (sideF a A l u) (otherG a A M l u)) -
      val (benefit q k (sideF a A l u))*U := by
  have hh := h.window_at hl hu
  have hbp := h.bp
  apply hp.atY h _ _ hl hu hy
  exact sideFlow h.mp hh.1 hh.2 (by rw [abs_div]; exact div_pos hy' (by positivity))


theorem Peak.atCenter (hp : Peak m M q d U H f) (h : Radix b m M a A J)
    (k : ℕ) {l u : ℕ} {t : ℝ}
    (hl : val l ≤ t) (hu : t ≤ val u) (ht : t ≤ 1/2) :
    f (t/b) ≤ val (bill M q k (centerF a A l u) (otherG a A M l u)) -
      val (benefit q k (centerF a A l u))*U := by
  have hn := (nn _).trans hl
  have hl' : val l ≤ |t| := hl.trans (le_abs_self _)
  have hu' : |t| ≤ val u := by rwa [abs_of_nonneg hn]
  have hh := h.window_at hl' hu'
  have hbp := h.bp
  apply hp.atY h _ _ hl' hu' (by rw [abs_of_nonneg hn]; linarith [Nat.cast_nonneg (α := ℝ) J])
  apply centerFlow h.mp hh.1 hh.2
  rw [abs_of_nonneg (by positivity : 0 ≤ t/(b:ℝ))]
  have hmb : (m:ℝ) ≤ b := by exact_mod_cast h.mb
  exact (mul_le_mul_of_nonneg_right hmb (by positivity : 0 ≤ t/(b:ℝ))).trans
    (by rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)];exact ht)


theorem Peak.wings (hp : Peak m M q d U H f) (h : Radix b m M a A J)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2)
    {r : ℕ} (hr : r = 0 ∨ J ≤ r^2+1 ∧ d ≠ 0) :
    samples b t f ≤ f (t/b) +
      ((∑ i ∈ range J, f (((i:ℝ)+1+t)/b)) +
       (∑ i ∈ range J, f ((t-((i:ℝ)+1))/b))) + remainderN b q J r d := by
  rw [sample_split (J := (b-1)/2) (L := b/2) h.bp (by have := h.bp; omega) hp.per,add_assoc,add_assoc]
  apply add_le_add le_rfl
  apply remains h.width hp.pos (hr.imp_right And.left) (fun _ => hp.high _) (fun _ => hp.high _)
  · intro hnz i hi
    have hc : 2*((i:ℝ)+1)+1 ≤ b := by exact_mod_cast (show 2*(i+1)+1 ≤ b by omega)
    have hn := Nat.cast_nonneg (α := ℝ) i
    refine ⟨|(i:ℝ)+1+t|, (show (i:ℝ)+1/2 ≤ i+1+t by linarith).trans (le_abs_self _),
      hp.far (hr.resolve_left hnz).2 b h.bp h.close _ (abs_pos.mpr (by linarith)) ?_⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ (i:ℝ)+1+t)]
    linarith
  · intro hnz i hi
    have hc : 2*((i:ℝ)+1) ≤ b := by exact_mod_cast (show 2*(i+1) ≤ b by omega)
    have hn := Nat.cast_nonneg (α := ℝ) i
    have he := abs_of_nonpos (show t-((i:ℝ)+1) ≤ 0 by linarith)
    exact ⟨|t-((i:ℝ)+1)|, by linarith, hp.far (hr.resolve_left hnz).2 b h.bp h.close _ (by linarith) (by linarith)⟩

theorem Peak.patches (hp : Peak m M q d U H f) (h : Radix b m M a A J)
    (k : ℕ) {l u : ℕ} {t : ℝ}
    (hl : val l ≤ t) (hu : t ≤ val u) (ht : t ≤ 1/2) :
    (∑ i ∈ range J, f (((i:ℝ)+1+t)/b)) +
    (∑ i ∈ range J, f ((t-((i:ℝ)+1))/b)) ≤
    val (both J l u (fun i j => bill M q k (sideF a A i j) (otherG a A M i j))) -
    val (both J l u (fun i j => benefit q k (sideF a A i j)))*U := by
  have h0 := (nn _).trans hl
  simp only [both,va,val_total]
  rw [add_mul _ _ U,sum_mul,sum_mul]
  rw [add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib]
  apply add_le_add (sum_le_sum _) (sum_le_sum _)
  · intro i hi
    have he := posPair hl hu i
    have hp' : 0 < (i:ℝ)+1+t := by positivity
    have hj : (i:ℝ)+1 ≤ J := by exact_mod_cast mem_range.mp hi
    apply hp.atSide h
    all_goals rw [abs_of_pos hp']; linarith [he.1,he.2]
  · intro i hi
    have he := negPair hl hu ht i
    have hp' : |t-((i:ℝ)+1)| = (i:ℝ)+1-t := by
      rw [abs_sub_comm,abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i] : 0 ≤ (i:ℝ)+1-t)]
    have hj : (i:ℝ)+1 ≤ J := by exact_mod_cast mem_range.mp hi
    apply hp.atSide h
    all_goals rw [hp']; linarith [he.1,he.2,Nat.cast_nonneg (α := ℝ) i]

theorem Peak.centered (hp : Peak m M q d U H f) (h : Radix b m M a A J)
    (k : ℕ) {l u r : ℕ} {t : ℝ} (hr : r = 0 ∨ J ≤ r^2+1 ∧ d ≠ 0)
    (hl : val l ≤ t) (hu : t ≤ val u) (ht : t ≤ 1/2) :
    samples b t f ≤ remainderN b q J r d +
      val (billN a A M q k J l u) - val (gainN a A q k J l u)*U := by
  refine (hp.wings h ((nn _).trans hl) ht hr).trans
    ((add_le_add (add_le_add (hp.atCenter h k hl hu ht) (hp.patches h k hl hu ht)) le_rfl).trans_eq ?_)
  rw [billN,gainN,va,va]
  ring

theorem Peak.bound (hp : Peak m M q d U H f) (h : Radix b m M a A J)
    (k : ℕ) {l u r : ℕ} {t : ℝ} (hr : r = 0 ∨ J ≤ r^2+1 ∧ d ≠ 0)
    (hl : val l ≤ |t|) (hu : |t| ≤ val u) (ht : |t| ≤ 1/2) :
    samples b t f ≤ remainderN b q J r d +
      val (billN a A M q k J l u) - val (gainN a A q k J l u)*U := by
  rcases le_total 0 t with ht0|ht0
  · rw [abs_of_nonneg ht0] at hl hu ht
    exact hp.centered h k hr hl hu ht
  · rw [abs_of_nonpos ht0] at hl hu ht
    rw [← flipSum h.bp hp.per]
    exact hp.flip.centered h k hr hl hu ht

end PCMom
