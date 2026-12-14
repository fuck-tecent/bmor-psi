import Mathlib

open Finset

namespace BilateralAnchor.Linear

/-- A witnessed error modulo one. -/
def Near (x e : ℝ) : Prop := ∃ z : ℤ, |x - z| ≤ e

namespace Near

variable {x y e f : ℝ}

theorem of_abs (h : |x| ≤ e) : Near x e :=
  ⟨0, by simpa using h⟩

theorem mono (h : Near x e) (h' : e ≤ f) : Near x f := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz.trans h'⟩

theorem sub (hx : Near x e) (hy : Near y f) : Near (x-y) (e+f) := by
  obtain ⟨z,hz⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨z-w, ?_⟩
  rw [Int.cast_sub, show x-y-(z-w:ℝ) = (x-z)-(y-w) by ring]
  exact (abs_sub _ _).trans (add_le_add hz hw)

theorem neg (hx : Near x e) : Near (-x) e := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨-z, ?_⟩
  rwa [Int.cast_neg, neg_sub_neg, abs_sub_comm]

theorem add (hx : Near x e) (hy : Near y f) : Near (x+y) (e+f) := by
  simpa only [sub_neg_eq_add] using hx.sub hy.neg

theorem scale (h : Near x e) (n : ℕ) : Near (n*x) (n*e) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨n*z, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

theorem remove_int (h : Near x e) (z : ℤ) : Near (x-z) e := by
  obtain ⟨w,hw⟩ := h
  refine ⟨w-z, ?_⟩
  rwa [Int.cast_sub, sub_sub_sub_cancel_right]

theorem add_int (h : Near x e) (z : ℤ) : Near (x+z) e := by
  simpa using h.remove_int (-z)

theorem unwrap (h : Near x e) (hx : |x| ≤ 1/2) : |x| ≤ e := by
  obtain ⟨z,hz⟩ := h
  rcases lt_trichotomy z 0 with hn | rfl | hp
  · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp hx).1, (abs_le.mp hz).2],
      by linarith [(abs_le.mp hz).2]⟩)
  · simpa using hz
  · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    exact (abs_le.mpr ⟨by linarith [(abs_le.mp hz).1],
      by linarith [(abs_le.mp hx).2, (abs_le.mp hz).1]⟩)

end Near

theorem card_width_nat (S : Finset ℕ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ x ∈ S, ∀ y ∈ S, (x:ℝ) - y ≤ D) : (S.card:ℝ) ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  have hc : S ⊆ Icc (S.min' hs) (S.max' hs) :=
    fun x hx => mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
  have he := card_le_card hc
  rw [Nat.card_Icc] at he
  have hn : S.card + S.min' hs ≤ S.max' hs + 1 := by
    have := S.min'_le _ (S.max'_mem hs)
    omega
  have hnr : (S.card:ℝ) + S.min' hs ≤ S.max' hs + (1:ℝ) := by exact_mod_cast hn
  linarith only [hnr, h _ (S.max'_mem hs) _ (S.min'_mem hs)]

theorem card_width_int (S : Finset ℤ) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ x ∈ S, ∀ y ∈ S, (x:ℝ) - y ≤ D) : (S.card:ℝ) ≤ D + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp; linarith
  have hc : S ⊆ Icc (S.min' hs) (S.max' hs) :=
    fun x hx => mem_Icc.mpr ⟨S.min'_le x hx,S.le_max' x hx⟩
  have hle : S.min' hs ≤ S.max' hs + 1 :=
    (S.min'_le _ (S.max'_mem hs)).trans (by omega)
  have he : (S.card : ℤ) ≤ S.max' hs + 1 - S.min' hs := by
    rw [← Int.card_Icc_of_le _ _ hle]
    exact_mod_cast card_le_card hc
  have hnr : (S.card:ℝ) ≤ (S.max' hs:ℝ) + 1 - S.min' hs := by exact_mod_cast he
  linarith only [hnr, h _ (S.max'_mem hs) _ (S.min'_mem hs)]

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

private theorem near_pair (S : Finset ℕ) (A : ℕ) (L : ℝ) (ha : 1 ≤ A)
    (hc : 3 ≤ S.card) (hden : L ≤ (A:ℝ) * S.card)
    (hw : ∀ x ∈ S, ∀ y ∈ S, (x:ℝ) - y ≤ L) :
    ∃ x ∈ S, ∃ y ∈ S, y < x ∧ x - y ≤ 2*A := by
  by_contra! hn
  let T := S ×ˢ range (2*A)
  let f (u : ℕ × ℕ) := u.1+u.2
  have hinj : Set.InjOn f T := by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,hj⟩ := mem_product.mp hy
    have hi' : i < 2*A := mem_range.mp hi
    have hj' : j < 2*A := mem_range.mp hj
    change x+i = y+j at he
    have h₁ := hn x hx y hy
    have h₂ := hn y hy x hx
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hl : 0 ≤ L := by
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    simpa only [sub_self] using hw x hx x hx
  have hA : (1:ℝ) ≤ A := by exact_mod_cast ha
  have hT : ((T.image f).card:ℝ) ≤ (L + 2*A - 1) + 1 := by
    refine card_width_nat _ _ (by linarith) ?_
    intro u hu v hv
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨⟨y,j⟩,hy,rfl⟩ := mem_image.mp hv
    obtain ⟨hx,hi⟩ := mem_product.mp hx
    obtain ⟨hy,_⟩ := mem_product.mp hy
    have hi' : (i:ℝ) + 1 ≤ 2*A := by exact_mod_cast mem_range.mp hi
    simp only [f, Nat.cast_add]
    linarith only [hi', hw x hx y hy, Nat.cast_nonneg (α := ℝ) j]
  rw [card_image_of_injOn hinj, card_product, card_range] at hT
  push_cast at hT
  have hs : (3:ℝ) ≤ S.card := by exact_mod_cast hc
  linarith only [hT, hden, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) A), hA]

private theorem real_fibres (S : Finset ℕ) (f : ℕ → ℤ) (g b L E : ℝ)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hw : ∀ x ∈ S, ∀ y ∈ S, (x:ℝ) - y ≤ L)
    (hf : ∀ u ∈ S, |(u:ℝ)*g-b-f u| ≤ E) :
    (S.card:ℝ) * |g| ≤ (L*|g| + 2*E + 1)*(2*E+|g|) := by
  have hi : ((S.image f).card:ℝ) ≤ (L*|g|+2*E)+1 := by
    refine card_width_int _ _ (by positivity) ?_
    intro z hz w hw'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw'
    have hd : |(x:ℝ)-y| ≤ L := abs_sub_le_iff.mpr ⟨hw _ hx _ hy,hw _ hy _ hx⟩
    have hp : ((x:ℝ)-y)*g ≤ L*|g| := (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _))
    linarith only [hp, (abs_le.mp (hf x hx)).1, (abs_le.mp (hf y hy)).2]
  have hcell (z : ℤ) : ((S.filter fun u => f u = z).card:ℝ) * |g| ≤ 2*E+|g| := by
    rcases eq_or_lt_of_le (abs_nonneg g) with h | h
    · rw [← h, mul_zero]; positivity
    rw [← le_div_iff₀ h, add_div, div_self h.ne']
    refine card_width_nat _ _ (by positivity) ?_
    intro x hx y hy
    obtain ⟨hx,hxz⟩ := mem_filter.mp hx
    obtain ⟨hy,hyz⟩ := mem_filter.mp hy
    rw [le_div_iff₀ h]
    have h₁ := hf x hx
    have h₂ := hf y hy
    rw [hxz] at h₁
    rw [hyz] at h₂
    rcases le_total 0 g with hg | hg
    · rw [abs_of_nonneg hg]
      linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1]
    · rw [abs_of_nonpos hg]
      linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity))
  rw [card_eq_sum_card_image f S, Nat.cast_sum, sum_mul]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum (s := S.image f) (fun z _ => hcell z)

/-- A quantitative one-dimensional Vinogradov lemma, allowing an arbitrary
translate of both the integer interval and the target arc. -/
theorem vinogradov (S : Finset ℕ) (A : ℕ) (L θ v E : ℝ) (ha : 1 ≤ A)
    (hc : 3 ≤ S.card) (hL : 0 ≤ L) (hden : L ≤ (A:ℝ) * S.card)
    (hw : ∀ x ∈ S, ∀ y ∈ S, (x:ℝ) - y ≤ L) (hE : 0 ≤ E)
    (he : 100 * (A:ℝ)^2 * E ≤ 1) (hf : ∀ m ∈ S, Near (m*θ-v) E) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2*A ∧ ∃ z : ℤ, L * |q*θ-z| ≤ 24*(A:ℝ)^2*E := by
  obtain ⟨x,hx,y,hy,hlt,hq⟩ := near_pair S A L ha hc hden hw
  let q := x-y
  have hd : Near (q * θ) (2*E) := by
    rw [show (q:ℝ) = (x:ℝ)-y from Nat.cast_sub hlt.le,
      show ((x:ℝ)-y)*θ = (x*θ-v)-(y*θ-v) by ring, two_mul]
    exact (hf x hx).sub (hf y hy)
  obtain ⟨z,hz⟩ := hd
  refine ⟨q, Nat.sub_pos_of_lt hlt, hq, z, ?_⟩
  let g := (q:ℝ)*θ-z
  have hg : |g| ≤ 2*E := hz
  have hm (u : ℕ) (hu : u ∈ S) : Near (u*g-q*v) (q*E) := by
    rw [show u*g-q*v = q*(u*θ-v)-((u:ℤ)*z:ℤ) by unfold g; push_cast; ring]
    exact ((hf u hu).scale q).remove_int _
  let f (u : ℕ) := round (u*g-q*v)
  have h₀ (u : ℕ) (hu : u ∈ S) : |u*g-q*v-f u| ≤ q*E := by
    obtain ⟨w,hw'⟩ := hm u hu
    exact (round_le _ w).trans hw'
  have hs := real_fibres S f g (q*v) L (q*E) hL (by positivity) hw h₀
  have hA : (1:ℝ) ≤ A := by exact_mod_cast ha
  have hq' : (q:ℝ) ≤ 2*A := by exact_mod_cast hq
  have h₁ : 2*(q*E)+|g| ≤ 6*A*E := by
    linarith only [hg, mul_le_mul_of_nonneg_right hq' hE, mul_le_mul_of_nonneg_right hA hE]
  have hAE := le_mul_of_one_le_left hE hA
  have h₂ : 2*(q*E) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hq' hE,
      mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by decide : 2 ≠ 0)) hE, he, hE]
  have h₃ : L * |g| ≤ (L * |g| + 2) * (6*(A:ℝ)^2*E) := by
    calc
      _ ≤ (A:ℝ) * (S.card * |g|) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hden (abs_nonneg _)
      _ ≤ (A:ℝ) * ((L*|g|+2)*(6*A*E)) :=
        mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul (by linarith only [h₂])
          h₁ (by positivity) (by positivity))) (Nat.cast_nonneg _)
      _ = _ := by ring
  change L * |g| ≤ _
  have h₄ : 6*(A:ℝ)^2*E ≤ 1/2 := by linarith only [he]
  linarith only [h₃, mul_le_mul_of_nonneg_left h₄ (mul_nonneg hL (abs_nonneg g))]

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

theorem average_mul {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℕ) (A B : ℕ)
    (h : s.card * A ≤ B * ∑ i ∈ s, f i) : ∃ i ∈ s, A ≤ B * f i := by
  by_contra! hn
  have hl := sum_lt_sum_of_nonempty hs hn
  rw [← mul_sum, sum_const, smul_eq_mul] at hl
  exact hl.not_ge h

theorem intersections {X Y : Type*} [DecidableEq Y] (s : Finset X) (t : Finset Y)
    (A : X → Finset Y) (ha : ∀ i ∈ s, A i ⊆ t) :
    (∑ i ∈ s, (A i).card)^2 ≤ t.card * ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card := by
  let f (i : X) (y : Y) := if y ∈ A i then 1 else 0
  have he (i : X) (hi : i ∈ s) : (A i).card = ∑ y ∈ t, f i y := by
    have h : t.filter (fun y => y ∈ A i) = A i := by
      ext y
      exact mem_filter.trans (and_iff_right_of_imp (fun h => ha i hi h))
    unfold f
    rw [← sum_filter, h, sum_const, smul_eq_mul, mul_one]
  have hi (i j : X) (h : i ∈ s) :
      (A i ∩ A j).card = ∑ y ∈ t, f i y * f j y := by
    have ht : t.filter (fun y => y ∈ A i ∧ y ∈ A j) = A i ∩ A j := by
      ext y
      rw [mem_filter,mem_inter]
      exact and_iff_right_of_imp (fun h' => ha i h h'.1)
    rw [← ht, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h' : y ∈ A i <;> simp [f,h']
  have hsq : (∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card) =
      ∑ y ∈ t, (∑ i ∈ s, f i y)^2 := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm (s := t) (t := s)]
    refine sum_congr rfl fun i h => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by simpa only [mul_comm] using hi i j h
  rw [hsq, sum_congr rfl he, sum_comm]
  simpa only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one] using
    sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℕ)) (fun y => ∑ i ∈ s, f i y)

def band (M : ℕ) := Ico M (2*M)

theorem card_band (M : ℕ) : (band M).card = M := by
  rw [band, Nat.card_Ico]
  omega

private theorem window_pair {X : Type*} [DecidableEq X] (S : Finset X) (D L : ℕ)
    (hS : S.Nonempty) (hD : 1 ≤ D) (hL : 128*D^2 ≤ L) (A : ℕ → Finset X)
    (ha : ∀ i ∈ range L, A i ⊆ S)
    (hs : S.card * L ≤ 3*D * ∑ i ∈ range L, (A i).card) :
    ∃ i ∈ range L, ∃ j ∈ range L, i < j ∧ L ≤ 128*D^2*(j-i) ∧
      S.card ≤ 128*D^2*(A i ∩ A j).card := by
  let K := 128*D^2
  have hK : 0 < K := by unfold K; positivity
  have hl : 0 < L := hK.trans_le hL
  let r (i : ℕ) := ∑ j ∈ range L, (A i ∩ A j).card
  have hc : (range L).card * (L*S.card) ≤ 9*D^2 * ∑ i ∈ range L, r i := by
    rw [card_range]
    apply le_of_mul_le_mul_left _ (card_pos.mpr hS)
    calc
      _ = (S.card * L)^2 := by ring
      _ ≤ (3*D * ∑ i ∈ range L, (A i).card)^2 := Nat.pow_le_pow_left hs 2
      _ = (3*D)^2 * (∑ i ∈ range L, (A i).card)^2 := mul_pow .. 
      _ ≤ (3*D)^2 * (S.card * ∑ i ∈ range L, r i) :=
        Nat.mul_le_mul_left _ (intersections (range L) S A ha)
      _ = _ := by ring
  obtain ⟨i,hi,hh⟩ := average_mul _ (nonempty_range_iff.mpr hl.ne') _ _ _ hc
  by_contra! hn
  let B := Icc (i-L/K) (i+L/K)
  have hb : K*B.card ≤ 3*L := by
    have h₀ : B.card ≤ 2*(L/K)+1 := by unfold B; rw [Nat.card_Icc]; omega
    refine (Nat.mul_le_mul_left K h₀).trans ?_
    have h₁ : K*(L/K) ≤ L := Nat.mul_div_le L K
    change K ≤ L at hL
    nlinarith only [h₁,hL]
  have hu (j : ℕ) (hj : j ∈ range L) : K*(A i ∩ A j).card ≤
      S.card + (if j ∈ B then K*S.card else 0) := by
    by_cases h : j ∈ B
    · rw [ite_eq_left h]
      exact (Nat.mul_le_mul_left K (card_le_card (inter_subset_left.trans (ha i hi)))).trans
        (Nat.le_add_left ..)
    rw [ite_eq_right h, add_zero]
    change j ∉ Icc (i-L/K) (i+L/K) at h
    rw [mem_Icc, not_and_or] at h
    have hn0 := Nat.zero_le (L/K)
    rcases h with h | h
    · have h₀ : L/K < i-j := by omega
      have h₁ := Nat.div_lt_iff_lt_mul hK |>.mp h₀
      rw [inter_comm]
      exact (hn j hj i hi (by omega) (by change L ≤ K * (i-j); rw [mul_comm]; omega)).le
    · have h₀ : L/K < j-i := by omega
      have h₁ := Nat.div_lt_iff_lt_mul hK |>.mp h₀
      exact (hn i hi j hj (by omega) (by change L ≤ K * (j-i); rw [mul_comm]; omega)).le
  have ht := sum_le_sum hu
  rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range,
    smul_eq_mul, smul_eq_mul] at ht
  have hm : K*((range L).filter (fun j => j ∈ B)).card ≤ 3*L :=
    (Nat.mul_le_mul_left K (card_le_card (fun _ h => (mem_filter.mp h).2))).trans hb
  change K*r i ≤ _ at ht
  unfold K at ht hm
  have hp := mul_pos hl (card_pos.mpr hS)
  nlinarith only [ht, Nat.mul_le_mul_right S.card hm, hh, hp]

/-- Two columns with controlled gap and a common positive proportion of
rows. A sliding interval first captures enough incidences. -/
theorem common_pair (S : Finset ℕ) (B : ℕ → Finset ℕ) (M D L : ℕ)
    (hS : S.Nonempty) (hD : 1 ≤ D) (hL : 128*D^2 ≤ L) (hM : L ≤ M)
    (hB : ∀ m ∈ S, B m ⊆ band M) (hd : ∀ m ∈ S, M ≤ D * (B m).card) :
    ∃ n n' : ℕ, n < n' ∧ n'-n ≤ L ∧ L ≤ 128*D^2*(n'-n) ∧
      ∃ T : Finset ℕ, T ⊆ S ∧ S.card ≤ 128*D^2*T.card ∧
        ∀ m ∈ T, n ∈ B m ∧ n' ∈ B m := by
  have hp : 0 < M := (show 0 < 128*D^2 by positivity).trans_le (hL.trans hM)
  let A (t i : ℕ) := S.filter fun m => t-i ∈ B m
  have ht (i : ℕ) (hi : i ∈ range L) (m : ℕ) (hm : m ∈ S) :
      (B m).card ≤ ∑ t ∈ range (3*M), if t-i ∈ B m then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    refine card_le_card_of_injOn (fun x => x+i) ?_ ?_
    · intro x hx
      have hx' := (mem_Ico.mp (hB m hm hx)).2
      have hi' := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (show x+i < 3*M by omega),by simpa using hx⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have ht' (i : ℕ) (hi : i ∈ range L) :
      S.card * M ≤ D * ∑ t ∈ range (3*M), (A t i).card := by
    have hsum := sum_le_sum (s := S) (fun m hm => (hd m hm).trans
      (Nat.mul_le_mul_left D (ht i hi m hm)))
    rw [sum_const, smul_eq_mul, ← mul_sum, sum_comm] at hsum
    simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one, A] using hsum
  have ht'' : (range (3*M)).card * (S.card * L) ≤
      3*D * ∑ t ∈ range (3*M), ∑ i ∈ range L, (A t i).card := by
    rw [card_range]
    have hsum := sum_le_sum ht'
    rw [sum_const, smul_eq_mul, card_range, ← mul_sum, sum_comm] at hsum
    nlinarith only [hsum]
  obtain ⟨t,_,htt⟩ := average_mul _ (nonempty_range_iff.mpr (by omega)) _ _ _ ht''
  obtain ⟨i, hi, j, hj, hij, hgap, hsize⟩ := window_pair S D L hS hD hL (A t)
    (fun _ _ => filter_subset ..) htt
  have hne : (A t i ∩ A t j).Nonempty := by
    by_contra hs
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty, mul_zero] at hsize
    exact (card_pos.mpr hS).not_ge hsize
  obtain ⟨m,hm⟩ := hne
  have hm' := mem_filter.mp (mem_inter.mp hm).2
  have htm := (mem_Ico.mp (hB m hm'.1 hm'.2)).1
  refine ⟨t-j, t-i, by omega, by have := mem_range.mp hj; omega, ?_, A t i ∩ A t j,
    inter_subset_left.trans (filter_subset ..), hsize, ?_⟩
  · rwa [show t-i-(t-j) = j-i by omega]
  · intro u hu
    exact ⟨(mem_filter.mp (mem_inter.mp hu).2).2, (mem_filter.mp (mem_inter.mp hu).1).2⟩

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

/-- Once the phase errors are small, a second common difference can be
read in the reals. The auxiliary rational denominator cancels. -/
theorem refine_slope (M A d : ℕ) (T : Finset ℕ) (θ E F : ℝ) (b : ℕ → ℝ)
    (hA : 1 ≤ A) (hd : 1 ≤ d) (hT : T ⊆ band M) (hc : 3 ≤ T.card)
    (hden : M ≤ A*T.card) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hsmall : 1000 * (A:ℝ)^2 * (d*E+F) ≤ 1)
    (hb : ∀ m ∈ T, |b m| ≤ E)
    (he : ∀ m ∈ T, Near (m*θ-d*b m) F) :
    ∃ c : ℝ, ∀ m ∈ T, (d:ℝ)*|b m-m*c| ≤ F := by
  have hθ (m : ℕ) (hm : m ∈ T) : Near (m*θ-0) (d*E+F) := by
    simpa only [sub_zero, add_sub_cancel] using
      ((Near.of_abs (hb m hm)).scale d).add (he m hm)
  have hw (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) : (x:ℝ)-y ≤ M := by
    have hx' := (mem_Ico.mp (hT hx)).2
    have hy' := (mem_Ico.mp (hT hy)).1
    rw [sub_le_iff_le_add]
    exact_mod_cast (show x ≤ M+y by omega)
  obtain ⟨q,hq,hq',z,hz⟩ := vinogradov T A M θ 0 (d*E+F) hA hc
    (Nat.cast_nonneg _) (by exact_mod_cast hden) hw (by positivity)
    (by linarith only [hsmall]) hθ
  let g := (q:ℝ)*θ-z
  have hg : (M:ℝ)*|g| ≤ 1/20 := hz.trans (by linarith only [hsmall])
  have hA' : (1:ℝ) ≤ A := by exact_mod_cast hA
  have hqA : (q:ℝ) ≤ 2*(A:ℝ)^2 :=
    (show (q:ℝ) ≤ 2*A by exact_mod_cast hq').trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hA' (by decide : 2 ≠ 0)) (by norm_num))
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨g/(q*d), ?_⟩
  intro m hm
  have hm' : (m:ℝ) ≤ 2*M := by exact_mod_cast (mem_Ico.mp (hT hm)).2.le
  have hu : |(m:ℝ)*g| ≤ 1/10 := by
    rw [abs_mul, Nat.abs_cast]
    linarith only [hg,mul_le_mul_of_nonneg_right hm' (abs_nonneg g)]
  have hv : |(q:ℝ)*d*b m| ≤ 1/10 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)*d)]
    calc
      _ ≤ (q:ℝ)*d*E := mul_le_mul_of_nonneg_left (hb m hm) (by positivity)
      _ ≤ (q:ℝ)*(d*E+F) := by rw [mul_assoc]; gcongr; linarith
      _ ≤ 2*(A:ℝ)^2*(d*E+F) := mul_le_mul_of_nonneg_right hqA (by positivity)
      _ ≤ _ := by linarith only [hsmall]
  have h₀ : Near ((m:ℝ)*g-q*d*b m) (q*F) := by
    rw [show (m:ℝ)*g-q*d*b m = q*(m*θ-d*b m)-((m:ℤ)*z:ℤ) by unfold g; push_cast; ring]
    exact ((he m hm).scale q).remove_int _
  have h₁ := h₀.unwrap ((abs_sub _ _).trans (by linarith only [hu,hv]))
  apply le_of_mul_le_mul_left _ hq0
  rw [← mul_assoc, ← abs_of_nonneg (show 0 ≤ (q:ℝ)*d by positivity), ← abs_mul,
    abs_of_nonneg (show 0 ≤ (q:ℝ)*d by positivity),
    show (q:ℝ)*d*(b m-m*(g/(q*d))) = -((m:ℝ)*g-q*d*b m) by field_simp; ring,
    abs_neg]
  exact h₁

end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

def gap (D : ℕ) := 128 * D^2

def cost (A D : ℕ) := 40000 * A^2 * (gap D)^2

theorem gap_pos {D : ℕ} (hD : 1 ≤ D) : 0 < gap D := by
  unfold gap
  positivity

theorem cost_lower {A D : ℕ} (ha : 1 ≤ A) (hd : 1 ≤ D) :
    20000 * A^2 * gap D ≤ cost A D ∧ 2*(gap D)^2 ≤ cost A D := by
  have hg : 1 ≤ gap D := gap_pos hd
  unfold cost
  constructor
  · gcongr
    · norm_num
    · exact le_self_pow₀ hg (by decide : 2 ≠ 0)
  · exact Nat.mul_le_mul_right _ (by nlinarith [Nat.pow_le_pow_left ha 2])

structure Rows (M D : ℕ) (ε : ℝ) (α β : ℕ → ℝ) (B : ℕ → Finset ℕ)
    (S : Finset ℕ) : Prop where
  sub : S ⊆ band M
  col : ∀ m ∈ S, B m ⊆ band M
  deg : ∀ m ∈ S, M ≤ D*(B m).card
  near : ∀ m ∈ S, ∀ n ∈ B m, Near (m*α n-n*β m) ε

private theorem select_length (M K A : ℕ) (E : ℝ) (hk : 1 ≤ K) (hM : K ≤ M)
    (he : 0 ≤ E) (h : 10000 * (A:ℝ)^2 * K * E ≤ 1) :
    ∃ L : ℕ, K ≤ L ∧ L ≤ M ∧ 10000 * (A:ℝ)^2 * L * E ≤ 1 ∧
      (L = M ∨ 1 ≤ 20000 * (A:ℝ)^2 * L * E) := by
  let s := (Icc K M).filter fun i : ℕ => 10000 * (A:ℝ)^2 * i * E ≤ 1
  have hs : s.Nonempty := ⟨K,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hM⟩,h⟩⟩
  let L := s.max' hs
  obtain ⟨hL,hsmall⟩ := mem_filter.mp (s.max'_mem hs)
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hL
  change K ≤ L at h₁
  change L ≤ M at h₂
  refine ⟨L,h₁,h₂,hsmall,?_⟩
  rcases h₂.eq_or_lt with h'|h'
  · exact Or.inl h'
  right
  by_contra! hf
  have hL' : ((L+1:ℕ):ℝ) ≤ 2*L := by exact_mod_cast (show L+1 ≤ 2*L by omega)
  have hm : L+1 ∈ s := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h'⟩,?_⟩
    calc
      _ ≤ 10000 * (A:ℝ)^2 * (2*L) * E := by gcongr
      _ ≤ 1 := by linarith only [hf]
  exact Nat.lt_irrefl L (s.le_max' _ hm)

private theorem new_error (M K A L d h : ℕ) (E ε X : ℝ)
    (hM : 1 ≤ M) (hx : 0 ≤ X) (he : 0 ≤ E) (hε : 0 ≤ ε)
    (hh : h ≤ K) (hl : L ≤ K*d) (hd : (d:ℝ)*X ≤ 2*h*ε)
    (hL : L = M ∨ 1 ≤ 20000 * (A:ℝ)^2 * L * E) :
    X ≤ 2*(K:ℝ)^2*ε/M ∨ X ≤ 40000*(A:ℝ)^2*K^2*ε*E := by
  have hz : (L:ℝ)*X ≤ 2*(K:ℝ)^2*ε := by
    calc
      _ ≤ (K:ℝ)*d*X := mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hx
      _ = (K:ℝ)*(d*X) := by ring
      _ ≤ (K:ℝ)*(2*h*ε) := by gcongr
      _ ≤ (K:ℝ)*(2*K*ε) := by gcongr
      _ = _ := by ring
  rcases hL with rfl | hL
  · exact Or.inl ((le_div_iff₀ (by positivity)).mpr ((mul_comm ..).le.trans hz))
  · right
    calc
      _ ≤ 20000 * (A:ℝ)^2 * L * E * X := le_mul_of_one_le_left hx hL
      _ = 20000 * (A:ℝ)^2 * E * (L * X) := by ring
      _ ≤ 20000 * (A:ℝ)^2 * E * (2*(K:ℝ)^2 * ε) := by gcongr
      _ = _ := by ring

namespace Rows

variable {M D A : ℕ} {ε : ℝ} {α β : ℕ → ℝ} {B : ℕ → Finset ℕ}
    {S T : Finset ℕ}

theorem mono (h : Rows M D ε α β B S) (ht : T ⊆ S) : Rows M D ε α β B T :=
  ⟨ht.trans h.sub,fun m hm => h.col m (ht hm),fun m hm => h.deg m (ht hm),
    fun m hm => h.near m (ht hm)⟩

theorem diff (h : Rows M D ε α β B S) {m n n' : ℕ} (hm : m ∈ S)
    (hn : n ∈ B m) (hn' : n' ∈ B m) (hl : n ≤ n') :
    Near (((n'-n:ℕ):ℝ)*β m-m*(α n'-α n)) (2*ε) := by
  rw [Nat.cast_sub hl, two_mul]
  convert (h.near m hm n hn).sub (h.near m hm n' hn') using 1
  ring

/-- One step with fixed short denominator. The new accuracy is either
already enough or a fixed small multiple of the old accuracy. -/
theorem improve (g : Rows M D ε α β B S) (h : ℕ) (c E : ℝ)
    (hD : 1 ≤ D) (ha : 1 ≤ A) (hM : 3*A ≤ M) (hk : gap D ≤ M)
    (hd : M * gap D ≤ A*S.card) (hh : h ≤ gap D) (hε : 0 ≤ ε) (he : 0 ≤ E)
    (h₁ : 10000 * (A:ℝ)^2 * gap D * E ≤ 1)
    (h₂ : 10000 * (A:ℝ)^2 * gap D * ε ≤ 1)
    (hfit : ∀ m ∈ S, Near (h*β m-m*c) E) :
    ∃ T : Finset ℕ, T ⊆ S ∧ S.card ≤ gap D*T.card ∧ ∃ c' : ℝ,
      ∀ m ∈ T, Near (h*β m-m*c') (max (cost A D * ε / M) (cost A D * ε * E)) := by
  have hp := gap_pos hD
  have hm : 1 ≤ M := hp.trans_le hk
  have hs : S.Nonempty := by
    by_contra hs
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty, mul_zero] at hd
    exact (show 0 < M * gap D by positivity).not_ge hd
  obtain ⟨L,hL,hL',hl,hmax⟩ := select_length M (gap D) A E hp hk he h₁
  obtain ⟨n,n',hn,hg,hg',T,ht,hc,hb⟩ :=
    common_pair S B M D L hs hD hL hL' g.col g.deg
  have hden : M ≤ A*T.card := by
    apply le_of_mul_le_mul_right _ hp
    refine hd.trans ((Nat.mul_le_mul_left A hc).trans ?_)
    unfold gap
    exact le_of_eq (by ring)
  have ht3 : 3 ≤ T.card := by
    apply le_of_mul_le_mul_left _ (show 0 < A from ha)
    rw [mul_comm]
    exact hM.trans hden
  let d := n'-n
  have hd' : 1 ≤ d := Nat.sub_pos_of_lt hn
  have hsmall : 1000 * (A:ℝ)^2 * (d*E + 2*h*ε) ≤ 1 := by
    have hx : 10000 * (A:ℝ)^2 * d * E ≤ 1 := by
      refine le_trans ?_ hl
      gcongr
    have hy : 10000 * (A:ℝ)^2 * h * ε ≤ 1 := by
      refine le_trans ?_ h₂
      gcongr
    linarith only [hx,hy]
  unfold Near at hfit
  choose! z hz using hfit
  let b (m : ℕ) := h*β m-m*c-z m
  let θ := h*(α n'-α n)-d*c
  have hnear (m : ℕ) (hmt : m ∈ T) : Near (m*θ-d*b m) (2*h*ε) := by
    obtain ⟨hnb,hnb'⟩ := hb m hmt
    have hw := ((g.diff (ht hmt) hnb hnb' hn.le).neg.scale h).add_int ((d:ℤ)*z m)
    convert hw using 1
    · unfold b θ d
      push_cast
      ring
    · ring
  obtain ⟨u,hu⟩ := refine_slope M A d T θ E (2*h*ε) b ha hd' (ht.trans g.sub) ht3
    hden he (by positivity) hsmall (fun m hmt => hz m (ht hmt)) hnear
  refine ⟨T,ht,hc,c+u,?_⟩
  intro m hmt
  refine ⟨z m,?_⟩
  rw [show h*β m-m*(c+u)-z m = b m-m*u by unfold b; ring]
  rcases new_error M (gap D) A L d h E ε _ hm (abs_nonneg _) he hε hh hg' (hu m hmt)
      hmax with h' | h'
  · apply le_max_of_le_left
    refine h'.trans ?_
    have hkc : 2*(gap D:ℝ)^2 ≤ cost A D := by exact_mod_cast (cost_lower ha hD).2
    gcongr
  · apply le_max_of_le_right
    simpa only [cost,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h'

end Rows
end BilateralAnchor.Linear

open Finset

namespace BilateralAnchor.Linear

variable {M D A J : ℕ} {ε : ℝ} {α β : ℕ → ℝ} {B : ℕ → Finset ℕ} {S : Finset ℕ}

/-- Quantitative one-sided linear contagion. The same small integer works
throughout all rounds of refinement. -/
theorem Rows.contagion (g : Rows M D ε α β B S)
    (hD : 1 ≤ D) (hd : M ≤ D*S.card)
    (ha : D*(gap D)^(J+1) ≤ A) (hM : 3*A ≤ M) (hc : cost A D ≤ M)
    (he : 0 ≤ ε) (hs : cost A D * ε ≤ 1)
    (hj : (M:ℝ) * (cost A D * ε)^J ≤ 1) :
    ∃ h : ℕ, 0 < h ∧ h ≤ gap D ∧ ∃ c : ℝ, ∃ T : Finset ℕ, T ⊆ S ∧
      M ≤ A*T.card ∧ ∀ m ∈ T, Near (h*β m-m*c) (cost A D * ε / M) := by
  have hg : 1 ≤ gap D := gap_pos hD
  have hga : gap D ≤ A := by
    refine le_trans ?_ ha
    exact (le_self_pow₀ hg (Nat.succ_ne_zero J)).trans (Nat.le_mul_of_pos_left _ hD)
  have ha' : 1 ≤ A := hg.trans hga
  have hm : gap D ≤ M := hga.trans (by omega)
  have hmp : 0 < (M:ℝ) := Nat.cast_pos.mpr (hg.trans hm)
  have hS : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, mul_zero] at hd
    exact (Nat.cast_pos.mp hmp).not_ge hd
  let R : ℝ := cost A D * ε
  let E (j : ℕ) := max (R/M) (R^j*(2*ε))
  have hr : 0 ≤ R := by unfold R; positivity
  have hcr : 20000 * (A:ℝ)^2 * gap D ≤ cost A D := by
    exact_mod_cast (cost_lower ha' hD).1
  have hε : 10000 * (A:ℝ)^2 * gap D * (2*ε) ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right hcr he, hs]
  have hE (j : ℕ) : E j ≤ 2*ε := by
    refine max_le ?_ (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr hs))
    apply (div_le_iff₀ hmp).mpr
    have hcm : (cost A D:ℝ) ≤ M := by exact_mod_cast hc
    unfold R
    linarith only [mul_le_mul_of_nonneg_right hcm he,
      mul_nonneg hmp.le he]
  obtain ⟨n,n',hn,hh,_,T,ht,ht',hw⟩ :=
    common_pair S B M D (gap D) hS hD le_rfl hm g.col g.deg
  let h := n'-n
  have it (j : ℕ) (h0 : j ≤ J) :
      ∃ c : ℝ, ∃ U : Finset ℕ, U ⊆ S ∧ M ≤ D*(gap D)^(j+1)*U.card ∧
        ∀ m ∈ U, Near (h*β m-m*c) (E j) := by
    induction j with
    | zero =>
      refine ⟨α n'-α n,T,ht,hd.trans ?_,?_⟩
      · rw [pow_one, mul_assoc]
        exact Nat.mul_le_mul_left D ht'
      · intro m hu
        exact (g.diff (ht hu) (hw m hu).1 (hw m hu).2 hn.le).mono
          (le_max_of_le_right (by rw [pow_zero, one_mul]))
    | succ j ih =>
      obtain ⟨c,U,hu,hu',hfit⟩ := ih (by omega)
      have hhden : M * gap D ≤ A*U.card := by
        refine (Nat.mul_le_mul_right _ hu').trans ?_
        rw [mul_right_comm, mul_assoc D, ← pow_succ]
        exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left D
          (Nat.pow_le_pow_right hg (Nat.succ_le_succ h0))).trans ha)
      obtain ⟨V,hv,hv',c',hfit'⟩ := (g.mono hu).improve h c (E j) hD ha' hM hm hhden hh he
        (le_max_of_le_right (by positivity))
        ((mul_le_mul_of_nonneg_left (hE j) (by positivity)).trans hε)
        (by linarith only [hε]) hfit
      refine ⟨c',V,hv.trans hu,hu'.trans ?_,?_⟩
      · rw [pow_succ _ (j+1), ← mul_assoc D, mul_assoc _ (gap D)]
        exact Nat.mul_le_mul_left _ hv'
      · intro m hmv
        refine (hfit' m hmv).mono (max_le (le_max_left ..) ?_)
        change R * max (R/M) (R^j*(2*ε)) ≤ E (j+1)
        rw [mul_max_of_nonneg _ _ hr]
        refine max_le (le_max_of_le_left (mul_le_of_le_one_left (by positivity) hs))
          (le_max_of_le_right ?_)
        exact le_of_eq (by ring)
  obtain ⟨c,U,hu,hu',hfit⟩ := it J le_rfl
  refine ⟨h,Nat.sub_pos_of_lt hn,hh,c,U,hu,
    hu'.trans (Nat.mul_le_mul_right _ ha),?_⟩
  intro m hmu
  refine (hfit m hmu).mono (max_le le_rfl ((le_div_iff₀ hmp).mpr ?_))
  have h2 : 2 ≤ (cost A D:ℝ) := by
    have h₂ : 2 ≤ cost A D := (Nat.le_mul_of_pos_right _ (pow_pos (gap_pos hD) 2)).trans
      (cost_lower ha' hD).2
    exact_mod_cast h₂
  change (M:ℝ)*R^J ≤ 1 at hj
  linarith only [mul_le_mul_of_nonneg_right hj he, mul_le_mul_of_nonneg_right h2 he]

end BilateralAnchor.Linear
