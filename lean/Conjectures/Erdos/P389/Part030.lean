import Conjectures.Erdos.P389.Part029


               
section
open Finset Real

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wchar_sub (x y : ℝ) :
    lowDigitChar (x-y) = lowDigitChar x * (starRingEnd ℂ) (lowDigitChar y) := by
  rw [lowDigitChar_conj,← lowDigitChar_add,sub_eq_add_neg]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wchar_sin (x : ℝ) :
    ‖lowDigitChar x - 1‖ = 2 * |Real.sin (π * x)| := by
  have he : lowDigitChar x - 1 =
      lowDigitChar (x/2) * (lowDigitChar (x/2) - lowDigitChar (-(x/2))) := by
    rw [mul_sub,← lowDigitChar_add,← lowDigitChar_add, add_neg_cancel, add_halves]
    simp [lowDigitChar]
  rw [he,norm_mul,lowDigitChar_norm,one_mul]
  have hs : lowDigitChar (x/2) - lowDigitChar (-(x/2)) =
      (2:ℂ) * (Real.sin (π*x) : ℂ) * Complex.I := by
    unfold lowDigitChar
    rw [show 2*π*(x/2) = π*x by ring, show 2*π* -(x/2) = -(π*x) by ring,
      Complex.ofReal_neg, Complex.exp_mul_I, Complex.exp_mul_I, Complex.sin_neg,
      Complex.cos_neg,Complex.ofReal_sin]
    ring
  rw [hs,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
  norm_num

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wchar_bound (x : ℝ) :
    4 * e396_wdist x ≤ ‖lowDigitChar x - 1‖ ∧
    ‖lowDigitChar x - 1‖ ≤ 2 * π * e396_wdist x := by
  let y := x - (round x : ℝ)
  have he : lowDigitChar y = lowDigitChar x := by
    rw [show y = x - (round x : ℝ) from rfl, e396_wchar_sub, lowDigitChar_int, map_one,mul_one]
  rw [← he,e396_wchar_sin,e396_wdist_eq]
  change 4 * |y| ≤ _ ∧ _ ≤ 2 * π * |y|
  have h : |y| ≤ 1 / 2 := abs_sub_round _
  have hs := Real.mul_le_sin (mul_nonneg pi_pos.le (abs_nonneg y))
    (show π * |y| ≤ π/2 by nlinarith only [h,pi_pos])
  rw [show 2 / π * (π * |y|) = 2 * |y| by field_simp] at hs
  have hi : Real.sin (π * |y|) ≤ |Real.sin (π * y)| := by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]; exact le_abs_self _
    rw [abs_of_nonpos hy, mul_neg,Real.sin_neg]
    exact neg_le_abs _
  have hu := Real.abs_sin_le_abs (x:=π*y)
  rw [abs_mul, abs_of_pos pi_pos] at hu
  constructor <;> linarith only [hs,hi,hu]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wchar_diff (x y : ℝ) :
    ‖lowDigitChar x - lowDigitChar y‖ ≤ 2 * π * e396_wdist (x-y) := by
  rw [show lowDigitChar x - lowDigitChar y =
    (lowDigitChar (x-y)-1)*lowDigitChar y by
      rw [sub_mul,← lowDigitChar_add,sub_add_cancel,one_mul],
    norm_mul,lowDigitChar_norm,mul_one]
  exact (e396_wchar_bound _).2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wsum_le {α : Type*} (S : Finset α) (f : α → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∑ x ∈ S, f x‖ ≤ S.card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (norm_sum_le_of_le S (f:=f) (n:=fun _ => 1) (fun x _ => hf x))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wbox_pos {N : ι → ℕ} (hN : ∀ i, 0 < N i) :
    0 < ((e396_wbox N).card : ℝ) := by
  rw [e396_wbox_card]
  exact_mod_cast prod_pos (fun i _ => hN i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wbox_update (N : ι → ℕ) (i : ι) (h : ℕ) :
    (e396_wbox (Function.update N i h)).card * N i = (e396_wbox N).card * h := by
  rw [e396_wbox_card,e396_wbox_card,← prod_erase_mul _ _ (mem_univ i),
    ← prod_erase_mul _ N (mem_univ i), Function.update_self]
  rw [prod_congr (s₂:=univ.erase i) (g:=N) rfl
    (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 h N)]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wbox_count_shift (N : ι → ℕ) (i : ι) (h : ℕ) :
    let A := e396_wbox N
    let B := A.image (fun x => x+Pi.single i h)
    (A \ B).card * N i ≤ A.card * h := by
  intro A B
  have hAB : A \ B ⊆ e396_wbox (Function.update N i h) := by
    intro x hx
    obtain ⟨hx,hxb⟩ := mem_sdiff.mp hx
    have hu := e396_wbox_mem.mp (show x ∈ e396_wbox N from hx)
    apply e396_wbox_mem.mpr
    intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      by_contra! hh
      apply hxb
      refine mem_image.mpr ⟨x - Pi.single i h,e396_wbox_mem.mpr ?_,?_⟩
      · intro u
        exact lt_of_le_of_lt (Nat.sub_le _ _) (hu u)
      funext u
      by_cases hv : u = i
      · subst u; simp [Nat.sub_add_cancel hh]
      simp [Pi.single_eq_of_ne hv]
    rw [Function.update_of_ne hj]
    exact hu j
  exact (Nat.mul_le_mul_right _ (card_le_card hAB)).trans (e396_wbox_update N i h).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wsum_shift {α : Type*} [DecidableEq α] (A : Finset α)
    (F : α → α) (hF : Function.Injective F) (f : α → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(∑ x ∈ A, f (F x)) - ∑ x ∈ A, f x‖ ≤ 2 * (Finset.card (A \ A.image F) : ℝ) := by
  let B := A.image F
  have hc : B.card = A.card := card_image_of_injective _ hF
  have hsum : ∑ x ∈ B, f x = ∑ x ∈ A, f (F x) := sum_image hF.injOn
  rw [← hsum,← sum_inter_add_sum_sdiff B A f,← sum_inter_add_sum_sdiff A B f,
    inter_comm B A,add_sub_add_left_eq_sub]
  refine (norm_sub_le _ _).trans ((add_le_add (e396_wsum_le (B \ A) f hf)
    (e396_wsum_le (A \ B) f hf)).trans ?_)
  rw [card_sdiff_comm hc,two_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wbox_shift (N : ι → ℕ) (f : (ι → ℕ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (i : ι) (h : ℕ) :
    ‖(∑ x ∈ e396_wbox N, f (x+Pi.single i h)) - ∑ x ∈ e396_wbox N, f x‖ * N i ≤
      2 * h * (e396_wbox N).card := by
  let A := e396_wbox N
  let F (x : ι → ℕ) := x+Pi.single i h
  have hi : Function.Injective F := add_left_injective (Pi.single i h : ι → ℕ)
  have hc : (Finset.card (A \ A.image F) : ℝ) * N i ≤ (A.card : ℝ) * h := by
    exact_mod_cast e396_wbox_count_shift N i h
  refine (mul_le_mul_of_nonneg_right (e396_wsum_shift A F hi f hf) (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  change 2 * ((A.card:ℝ) * h) ≤ 2 * h * A.card
  exact le_of_eq (by ring)
end

            
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wenergy {α : Type*} (A : Finset α) (T : Finset ℕ) (g : ℕ → α → ℂ) :
    ‖∑ x ∈ A, ∑ h ∈ T, g h x‖ ^ 2 ≤
    A.card * ∑ t ∈ T, ∑ h ∈ T, ‖∑ x ∈ A, g h x * (starRingEnd ℂ) (g t x)‖ := by
  let G (x : α) := ∑ h ∈ T, g h x
  have hc : ‖∑ x ∈ A, G x‖ ^ 2 ≤ A.card * ∑ x ∈ A, ‖G x‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [nsmul_eq_mul] using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ))
      (fun x => ‖G x‖)
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have he : ((∑ x ∈ A, ‖G x‖^2 : ℝ) : ℂ) =
      ∑ t ∈ T, ∑ h ∈ T, ∑ x ∈ A, g h x * (starRingEnd ℂ) (g t x) := by
    rw [Complex.ofReal_sum]
    conv_rhs =>
      enter [2,t]
      rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    simp only [G,map_sum,sum_mul_sum]
    exact sum_congr rfl fun t _ => sum_congr rfl fun h _ => mul_comm _ _
  have hr : 0 ≤ ∑ x ∈ A, ‖G x‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← abs_of_nonneg hr,← Real.norm_eq_abs,← Complex.norm_real,he]
  exact norm_sum_le_of_le _ (fun t _ => norm_sum_le _ _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wmany {α : Type*} (A : Finset α) (T : Finset ℕ)
    (g : ℕ → α → ℂ) (hg : ∀ t x, ‖g t x‖ ≤ 1) (ha : 0 < (A.card : ℝ)) (ht : T.Nonempty)
    {δ : ℝ} (hd : 0 < δ)
    (hp : δ / 2 * T.card * A.card ≤ ‖∑ x ∈ A, ∑ h ∈ T, g h x‖) :
    ∃ t ∈ T, ∃ H ⊆ T, δ^2 / 8 * T.card ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, δ^2 / 8 * A.card ≤ ‖∑ x ∈ A, g h x * (starRingEnd ℂ) (g t x)‖ := by
  let C (t h : ℕ) := ‖∑ x ∈ A, g h x * (starRingEnd ℂ) (g t x)‖
  have hs : ∑ _t ∈ T, δ^2 / 4 * T.card * A.card ≤ ∑ t ∈ T, ∑ h ∈ T, C t h := by
    apply le_of_mul_le_mul_left _ ha
    refine le_trans ?_ ((pow_le_pow_left₀ (by positivity) hp 2).trans (e396_wenergy A T g))
    simp only [sum_const,nsmul_eq_mul]; exact le_of_eq (by ring)
  obtain ⟨t,ht',hts⟩ := exists_le_of_sum_le ht hs
  let H := T.filter (fun h => δ^2 / 8 * A.card ≤ C t h)
  refine ⟨t,ht',H,filter_subset _ _,?_,fun h hh => (mem_filter.mp hh).2⟩
  have hu : ∑ h ∈ T, C t h ≤
      ∑ h ∈ T, (δ^2 / 8 * A.card + if δ^2 / 8 * A.card ≤ C t h then (A.card : ℝ) else 0) := by
    refine sum_le_sum fun h _ => ?_
    split_ifs with hs'
    · apply le_add_of_nonneg_of_le (by positivity)
      apply e396_wsum_le
      intro x
      rw [norm_mul,Complex.norm_conj]
      exact (mul_le_mul (hg h x) (hg t x) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    exact (le_of_not_ge hs').trans (le_add_of_nonneg_right le_rfl)
  rw [sum_add_distrib,← sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_right _ ha
  dsimp only [H]
  linarith only [hu,hts]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wvd_short {N : ι → ℕ} (hN : ∀ i, 0 < N i)
    (f : (ι → ℕ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (i : ι)
    {δ : ℝ} (_hd : 0 < δ) (hp : δ * (e396_wbox N).card ≤ ‖∑ x ∈ e396_wbox N, f x‖)
    {T : ℕ} (hT : 4 * (T:ℝ) ≤ δ * N i) :
    δ / 2 * T * (e396_wbox N).card ≤
    ‖∑ x ∈ e396_wbox N, ∑ h ∈ range T, f (x+Pi.single i h)‖ := by
  let A := e396_wbox N
  let S (h : ℕ) := ∑ x ∈ A, f (x+Pi.single i h)
  let B := ∑ x ∈ A, f x
  have hh (h : ℕ) (hht : h ∈ range T) : ‖B-S h‖ ≤ δ / 2 * A.card := by
    have hn' : 0 < (N i : ℝ) := by exact_mod_cast hN i
    rw [norm_sub_rev]
    apply le_of_mul_le_mul_right _ hn'
    refine (e396_wbox_shift N f hf i h).trans ?_
    have htt : (h:ℝ) ≤ T := by exact_mod_cast (mem_range.mp hht).le
    have hle : 2 * (h:ℝ) ≤ δ / 2 * N i := by linarith only [hT,htt]
    exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg A.card)).trans (le_of_eq (by ring))
  have hs : ‖(T:ℂ)*B - ∑ h ∈ range T, S h‖ ≤ T * (δ/2*A.card) := by
    have := norm_sum_le_of_le (range T) (f:=fun h => B - S h)
      (n:=fun _ => δ/2*A.card) hh
    simpa only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] using this
  have hb : (T:ℝ) * (δ*A.card) ≤ ‖(T:ℂ)*B‖ := by
    rw [norm_mul,norm_natCast]
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  rw [sum_comm]
  change δ / 2 * T * A.card ≤ ‖∑ h ∈ range T, S h‖
  linarith only [hb,(norm_sub_norm_le _ _).trans hs]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wvd_params {δ : ℝ} (hd : 0 < δ) :
    ∃ B L : ℕ, 0 < B ∧ 0 < L ∧ 4 ≤ δ * B ∧ 4 * (B:ℝ) < δ^2 / 8 * L := by
  obtain ⟨B,hB⟩ := exists_nat_gt (4/δ)
  obtain ⟨L,hL⟩ := exists_nat_gt ((4*B)/(δ^2/8))
  have hp : (0:ℝ) < B := lt_trans (by positivity) hB
  have hq : (0:ℝ) < L := lt_trans (by positivity) hL
  refine ⟨B,L,by exact_mod_cast hp,by exact_mod_cast hq,?_,?_⟩
  · rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hB).le
  rw [mul_comm (δ^2/8)]
  exact (div_lt_iff₀ (by positivity)).mp hL

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wvd {N : ι → ℕ} (hN : ∀ i, 0 < N i)
    (f : (ι → ℕ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (i : ι)
    {δ : ℝ} (hd : 0 < δ) (hp : δ * (e396_wbox N).card ≤ ‖∑ x ∈ e396_wbox N, f x‖)
    {B L : ℕ} (hB : 0 < B) (_hL : 0 < L) (hb : 4 ≤ δ * B)
    (hl : 4 * (B:ℝ) < δ^2 / 8 * L) (hn : B ≤ N i) :
    ∃ t ∈ range (N i), ∃ H ⊆ range (N i), 2*N i < H.card*L ∧ ∀ h ∈ H,
      δ^2 / 8 * (e396_wbox N).card ≤
      ‖∑ x ∈ e396_wbox N, f (x+Pi.single i h) * (starRingEnd ℂ) (f (x+Pi.single i t))‖ := by
  let T := N i / B
  have ht : 0 < T := Nat.div_pos hn hB
  have hbt : B*T ≤ N i := Nat.mul_div_le _ _
  have hbt' : (B:ℝ)*T ≤ N i := by exact_mod_cast hbt
  have hu : 4 * (T:ℝ) ≤ δ * N i := by
    calc
      _ ≤ δ * B * T := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbt' hd.le
  let g (h : ℕ) (x : ι → ℕ) := f (x+Pi.single i h)
  have he : δ / 2 * (range T).card * (e396_wbox N).card ≤
      ‖∑ x ∈ e396_wbox N, ∑ h ∈ range T, g h x‖ := by
    rw [card_range]
    exact e396_wvd_short hN f hf i hd hp hu
  obtain ⟨t,htt,H,hH,hh,hc⟩ := e396_wmany (e396_wbox N) (range T) g
    (fun h x => hf _) (e396_wbox_pos hN) (nonempty_range_iff.mpr ht.ne') hd he
  have htN : range T ⊆ range (N i) := range_mono (Nat.div_le_self _ _)
  refine ⟨t,htN htt,H,hH.trans htN,?_,hc⟩
  rw [card_range] at hh
  have htn : N i ≤ 2*B*T := by
    have hn' : N i < B*(T+1) := Nat.lt_mul_div_succ _ hB
    rw [show 2*B*T = B*(2*T) by ring]
    exact hn'.le.trans (Nat.mul_le_mul_left B (by omega))
  have htn' : (N i:ℝ) ≤ 2*B*T := by exact_mod_cast htn
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hmain : 2*(N i:ℝ) < (H.card:ℝ)*L := by
    calc
      _ ≤ 4 * (B:ℝ) * T := by linarith only [htn']
      _ < δ^2 / 8 * L * T := mul_lt_mul_of_pos_right hl ht'
      _ = δ^2 / 8 * T * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
  exact_mod_cast hmain
end

                 
section
open Finset

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_zero : e396_wdist 0 = 0 := by simp [e396_wdist_eq]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_scaled {x W C : ℝ} (m : ℕ) (hW : 0 ≤ W)
    (h : e396_wdist x * W ≤ C) :
    e396_wdist ((m:ℝ)*x) * W ≤ m*C := by
  refine (mul_le_mul_of_nonneg_right (e396_wdist_mul m x) hW).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_scaled_sum {α : Type*} (S : Finset α) (f : α → ℝ)
    {W C : ℝ} (hW : 0 ≤ W) (h : ∀ i ∈ S, e396_wdist (f i) * W ≤ C) :
    e396_wdist (∑ i ∈ S, f i) * W ≤ S.card*C := by
  refine (mul_le_mul_of_nonneg_right (e396_wdist_sum S f) hW).trans ?_
  rw [sum_mul]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdist_scaled_sub {x y W C D : ℝ} (hW : 0 ≤ W)
    (hx : e396_wdist x * W ≤ C) (hy : e396_wdist y * W ≤ D) :
    e396_wdist (x-y) * W ≤ C+D := by
  refine (mul_le_mul_of_nonneg_right (e396_wdist_sub x y) hW).trans ?_
  rw [add_mul]
  exact add_le_add hx hy

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wcontrol (k q : ℕ) (C : ℝ) (N : ι → ℕ) (a : (ι → ℕ) → ℝ) :=
  ∀ j, k ≤ e396_wdeg j → e396_wdist ((q:ℝ)*a j) * e396_wweight N j ≤ C

omit [DecidableEq ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcontrol.mul {k q : ℕ} {C : ℝ} {N : ι → ℕ} {a : (ι → ℕ) → ℝ}
    (h : e396_wcontrol k q C N a) (m : ℕ) :
    e396_wcontrol k (m*q) (m*C) N a := by
  intro j hj
  rw [Nat.cast_mul,mul_assoc]
  exact e396_wdist_scaled m (e396_wweight_nonneg _ _) (h j hj)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcontrol.term {d k q : ℕ} {C : ℝ} {N : ι → ℕ} {a : (ι → ℕ) → ℝ}
    (h : e396_wcontrol k q C N a) (ha : e396_wcoeffs (d+1) a) (hc : 0 ≤ C)
    (i : ι) (j : ι → ℕ) (r t : ℕ) (hj : k ≤ e396_wdeg j + r)
    {Y : ℝ} (hy : 0 ≤ Y) (ht : t * Y ≤ (N i : ℝ) ^ r) :
    e396_wdist ((t:ℝ) * ((j i + r).choose r : ℝ) * (q * a (j + Pi.single i r))) *
      (e396_wweight N j * Y) ≤ 2^(d+1) * C := by
  by_cases hd : d+1 < e396_wdeg j + r
  · have hzero := ha (j + Pi.single i r) (by rwa [e396_wdeg_inc])
    rw [hzero,mul_zero,mul_zero,e396_wdist_zero,zero_mul]
    positivity
  have hw := e396_wweight_nonneg N j
  have hjr : k ≤ e396_wdeg (j+Pi.single i r) := by rwa [e396_wdeg_inc]
  have hs := h _ hjr
  rw [e396_wweight_inc] at hs
  have hchoose : ((j i + r).choose r : ℝ) ≤ 2^(d+1) := by
    exact_mod_cast (Nat.choose_le_two_pow (j i + r) r).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2)
        ((Nat.add_le_add_right (e396_wdeg_ge j i) r).trans (le_of_not_gt hd)))
  rw [← Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (e396_wdist_mul _ _) (mul_nonneg hw hy)).trans ?_
  rw [Nat.cast_mul]
  let Z := e396_wdist ((q:ℝ) * a (j+Pi.single i r))
  have hz : 0 ≤ Z := e396_wdist_nonneg _
  calc
    _ = ((j i + r).choose r : ℝ) * (Z * (e396_wweight N j * (t * Y))) := by
      unfold Z; ring
    _ ≤ ((j i + r).choose r : ℝ) * (Z * (e396_wweight N j * ((N i:ℝ)^r))) := by
      gcongr
    _ ≤ _ := mul_le_mul hchoose hs (by positivity) (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wtail (d : ℕ) (a : (ι → ℕ) → ℝ) (i : ι) (s : ℕ) (j : ι → ℕ) :=
  ∑ r ∈ range d, (s:ℝ)^(r+2) * ((j i + (r+2)).choose (r+2) : ℝ) * a (j + Pi.single i (r+2))

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wdiff_split (d : ℕ) (a : (ι → ℕ) → ℝ) (i : ι) (s : ℕ) (j : ι → ℕ) :
    e396_wdiff d a i s j = e396_wtail d a i s j +
      s * ((j i + 1 : ℕ) : ℝ) * a (j+Pi.single i 1) := by
  rw [e396_wdiff,sum_range_succ']
  simp only [Nat.zero_add,pow_one,Nat.choose_one_right]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcontrol.tail {d k q : ℕ} {C : ℝ} {N : ι → ℕ} {a : (ι → ℕ) → ℝ}
    (h : e396_wcontrol (k+2) q C N a) (ha : e396_wcoeffs (d+1) a) (hc : 0 ≤ C)
    (i : ι) (j : ι → ℕ) (hj : k ≤ e396_wdeg j) (s : ℕ) (hs : s ≤ N i) :
    e396_wdist ((q:ℝ)*e396_wtail d a i s j) * e396_wweight N j ≤
      d * (2^(d+1) * C) := by
  unfold e396_wtail
  rw [mul_sum]
  have hh (r : ℕ) (_hr : r ∈ range d) :
      e396_wdist ((q:ℝ) * ((s:ℝ)^(r+2) * ((j i + (r+2)).choose (r+2) : ℝ) *
        a (j + Pi.single i (r+2)))) * e396_wweight N j ≤ 2^(d+1) * C := by
    have ht : ((s^(r+2):ℕ):ℝ) * 1 ≤ (N i:ℝ) ^ (r+2) := by
      rw [mul_one]; exact_mod_cast Nat.pow_le_pow_left hs _
    have ht' := h.term ha hc i j (r+2) (s^(r+2)) (by omega) zero_le_one ht
    rw [mul_one,Nat.cast_pow] at ht'
    exact le_trans (le_of_eq (by congr 2; ring)) ht'
  simpa only [card_range] using e396_wdist_scaled_sum _ _ (e396_wweight_nonneg _ _) hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcontrol.diff {d q : ℕ} {C : ℝ} {N : ι → ℕ} {a : (ι → ℕ) → ℝ}
    (h : e396_wcontrol 2 q C N a) (ha : e396_wcoeffs (d+1) a) (hc : 0 ≤ C)
    (i : ι) (j : ι → ℕ) (hj : 1 ≤ e396_wdeg j) (hq : q ≤ N i) :
    e396_wdist (e396_wdiff d a i q j) * (e396_wweight N j * N i) ≤
      (d+1:ℕ) * (2^(d+1) * C) := by
  have hh (r : ℕ) (_hr : r ∈ range (d+1)) :
      e396_wdist ((q:ℝ)^(r+1) * ((j i + (r+1)).choose (r+1) : ℝ) *
        a (j + Pi.single i (r+1))) * (e396_wweight N j * N i) ≤ 2^(d+1) * C := by
    have ht : ((q^r:ℕ):ℝ) * N i ≤ (N i:ℝ) ^ (r+1) := by
      rw [pow_succ]; exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq r)
    have ht' := h.term ha hc i j (r+1) (q^r) (by omega) (Nat.cast_nonneg _) ht
    rw [Nat.cast_pow] at ht'
    exact le_trans (le_of_eq (by congr 2; rw [pow_succ]; ring)) ht'
  simpa only [card_range,e396_wdiff] using e396_wdist_scaled_sum _ _
    (mul_nonneg (e396_wweight_nonneg _ _) (Nat.cast_nonneg _)) hh

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcontrol.const {d q : ℕ} {C : ℝ} {N : ι → ℕ} {a : (ι → ℕ) → ℝ}
    (h : e396_wcontrol 2 q C N a) (ha : e396_wcoeffs (d+1) a) (hc : 0 ≤ C)
    (i : ι) (hq : q ≤ N i) :
    e396_wdist (e396_wdiff d a i q 0 - q * a (Pi.single i 1)) * N i ≤
      d * (2^(d+1) * C) := by
  rw [e396_wdiff_split]
  simp only [Pi.zero_apply,Nat.cast_one,mul_one,zero_add,add_sub_cancel_right]
  have hh (r : ℕ) (_hr : r ∈ range d) :
      e396_wdist ((q:ℝ)^(r+2) * ((0 + (r+2)).choose (r+2) : ℝ) *
        a (0 + Pi.single i (r+2))) * N i ≤ 2^(d+1) * C := by
    have ht : ((q^(r+1):ℕ):ℝ) * N i ≤ (N i:ℝ) ^ (r+2) := by
      rw [pow_succ]; exact_mod_cast Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq (r+1))
    have ht' := h.term ha hc i 0 (r+2) (q^(r+1)) (by omega) (Nat.cast_nonneg _) ht
    have hz : e396_wweight N 0 = 1 := by simp [e396_wweight,e396_wprod]
    rw [Nat.cast_pow,hz,one_mul] at ht'
    simp only [Pi.zero_apply] at ht'
    exact le_trans (le_of_eq (by congr 2; rw [pow_succ]; ring)) ht'
  simpa only [card_range,e396_wtail,Pi.zero_apply] using e396_wdist_scaled_sum _ _ (Nat.cast_nonneg _) hh
end

                
section
open Finset Real
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wcast (x : ι → ℕ) : ι → ℝ := fun i => x i

omit [Fintype ι] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcast_shift (x : ι → ℕ) (i : ι) (h : ℕ) :
    e396_wcast (x + Pi.single i h) = e396_wcast x + Pi.single i (h:ℝ) := by
  funext u
  by_cases hu : u = i
  · subst u; simp [e396_wcast]
  simp [e396_wcast, Pi.single_eq_of_ne hu]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wphase (d : ℕ) (a : (ι → ℕ) → ℝ) (x : ι → ℕ) :=
  lowDigitChar (e396_wpoly d a (e396_wcast x))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wphase_norm (d : ℕ) (a : (ι → ℕ) → ℝ) (x : ι → ℕ) :
    ‖e396_wphase d a x‖ ≤ 1 := (lowDigitChar_norm _).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wphase_shift {d : ℕ} {a : (ι → ℕ) → ℝ}
    (ha : e396_wcoeffs (d+1) a) (x : ι → ℕ) (i : ι) (h : ℕ) :
    e396_wphase (d+1) a (x+Pi.single i h) =
      lowDigitChar (e396_wpoly d (e396_wdiff d a i h) (e396_wcast x)) *
        e396_wphase (d+1) a x := by
  rw [e396_wphase,e396_wphase,e396_wcast_shift,← lowDigitChar_add,e396_wpoly_diff ha,
    sub_add_cancel]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wprod_dist {x N : ι → ℕ} (hx : x ∈ e396_wbox N) (j : ι → ℕ) (b : ℝ) :
    e396_wdist (b * e396_wprod j (e396_wcast x)) ≤ e396_wdist b * e396_wweight N j := by
  have he : e396_wprod j (e396_wcast x) = ((∏ i, x i ^ j i : ℕ) : ℝ) := by
    simp [e396_wprod, e396_wcast]
  have hw : ((∏ i, x i ^ j i : ℕ) : ℝ) ≤ e396_wweight N j := by
    have hu : ∏ i, x i ^ j i ≤ ∏ i, N i ^ j i :=
      prod_le_prod fun i _ => Nat.pow_le_pow_left (e396_wbox_mem.mp hx i).le _
    unfold e396_wweight e396_wprod
    have hu' : ((∏ i, x i ^ j i : ℕ):ℝ) ≤ ((∏ i, N i ^ j i : ℕ):ℝ) := by exact_mod_cast hu
    simpa only [Nat.cast_prod,Nat.cast_pow] using hu'
  rw [he,mul_comm b]
  exact (e396_wdist_mul _ _).trans ((mul_le_mul_of_nonneg_right hw (e396_wdist_nonneg _)).trans
    (mul_comm _ _).le)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wpoly_dist {d : ℕ} {x N : ι → ℕ} (hx : x ∈ e396_wbox N)
    (a : (ι → ℕ) → ℝ) (b C : ℝ) (i : ι)
    (h0 : e396_wdist (a 0 - b) * N i ≤ C)
    (h : ∀ j, 1 ≤ e396_wdeg j → e396_wdist (a j) * (e396_wweight N j * N i) ≤ C) :
    e396_wdist (e396_wpoly d a (e396_wcast x) - b) * N i ≤
      (e396_windices ι d).card * C := by
  have hz : (0 : ι → ℕ) ∈ e396_windices ι d := by
    rw [e396_windices_mem, e396_wdeg_eq_zero.mpr rfl]; omega
  have hb : ∑ j ∈ e396_windices ι d, (if j = 0 then b else 0) = b := by simp [hz]
  unfold e396_wpoly
  rw [← hb,← sum_sub_distrib]
  apply e396_wdist_scaled_sum _ _ (Nat.cast_nonneg _)
  intro j _
  by_cases hj : j = 0
  · subst j; simpa [e396_wprod] using h0
  rw [ite_eq_right hj,sub_zero]
  refine (mul_le_mul_of_nonneg_right (e396_wprod_dist hx j (a j))
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  exact h j (Nat.pos_of_ne_zero (mt e396_wdeg_eq_zero.mp hj))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wlinear_err (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (C : ℝ) :=
  2 * π * ((e396_windices ι d).card * (((d+1:ℕ):ℝ) * (2^(d+1) * C)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wlinear_err_nonneg (d : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    0 ≤ e396_wlinear_err ι d C := by unfold e396_wlinear_err; positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcontrol.phase {d q : ℕ} {C : ℝ} {N : ι → ℕ} {a : (ι → ℕ) → ℝ}
    (h : e396_wcontrol 2 q C N a) (ha : e396_wcoeffs (d+1) a) (hc : 0 ≤ C)
    (i : ι) (hq : q ≤ N i) {x : ι → ℕ} (hx : x ∈ e396_wbox N) :
    ‖e396_wphase (d+1) a (x+Pi.single i q) -
      lowDigitChar (q * a (Pi.single i 1)) * e396_wphase (d+1) a x‖ * N i ≤
        e396_wlinear_err ι d C := by
  have h0 := h.const ha hc i hq
  have hn : (d:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ d
  have h0' := h0.trans (mul_le_mul_of_nonneg_right hn (by positivity))
  have hd := e396_wpoly_dist (d:=d) hx _ _ _ i h0' (fun j hj => h.diff ha hc i j hj hq)
  rw [e396_wphase_shift ha,← sub_mul,norm_mul]
  have hp : ‖e396_wphase (d+1) a x‖ = 1 := lowDigitChar_norm _
  rw [hp,mul_one]
  refine (mul_le_mul_of_nonneg_right (e396_wchar_diff _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wlinear_bound {N : ι → ℕ} (hN : ∀ i, 0 < N i)
    (f : (ι → ℕ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (i : ι)
    {δ : ℝ} (hd : 0 < δ) (hp : δ * (e396_wbox N).card ≤ ‖∑ x ∈ e396_wbox N, f x‖)
    {q : ℕ} {b E : ℝ}
    (h : ∀ x ∈ e396_wbox N, ‖f (x+Pi.single i q) - lowDigitChar b * f x‖ * N i ≤ E) :
    e396_wdist b * N i ≤ (E + 2*q)/(4*δ) := by
  let A := e396_wbox N
  let S := ∑ x ∈ A, f x
  let T := ∑ x ∈ A, f (x+Pi.single i q)
  have he : ‖T-lowDigitChar b * S‖ * N i ≤ A.card * E := by
    unfold T S
    rw [mul_sum,← sum_sub_distrib]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [sum_mul]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
  have ht : ‖T-S‖ * N i ≤ 2*q*A.card := e396_wbox_shift N f hf i q
  have hu : ‖lowDigitChar b - 1‖ * ‖S‖ * N i ≤ A.card * E + 2*q*A.card := by
    rw [← norm_mul,sub_mul,one_mul]
    have hh := norm_sub_le (T-S) (T-lowDigitChar b * S)
    rw [sub_sub_sub_cancel_left,add_comm] at hh
    exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans
      (by rw [add_mul]; exact add_le_add he ht)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (e396_wbox_pos hN)
  calc
    _ = 4 * e396_wdist b * (δ * A.card) * N i := by unfold A; ring
    _ ≤ ‖lowDigitChar b - 1‖ * ‖S‖ * N i :=
      mul_le_mul_of_nonneg_right (mul_le_mul (e396_wchar_bound b).1 hp
        (by positivity) (norm_nonneg _)) (Nat.cast_nonneg _)
    _ ≤ _ := hu.trans (le_of_eq (by unfold A; ring))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcontrol.linear {d q : ℕ} {C : ℝ} {N : ι → ℕ} {a : (ι → ℕ) → ℝ}
    (h : e396_wcontrol 2 q C N a) (ha : e396_wcoeffs (d+1) a) (hc : 0 ≤ C)
    (hq : 0 < q) (hN : ∀ i, q ≤ N i) {δ : ℝ} (hd : 0 < δ)
    (hp : δ * (e396_wbox N).card ≤ ‖∑ x ∈ e396_wbox N, e396_wphase (d+1) a x‖) :
    e396_wcontrol 1 q (max C ((e396_wlinear_err ι d C + 2*q)/(4*δ))) N a := by
  intro j hj
  by_cases hj' : 2 ≤ e396_wdeg j
  · exact (h j hj').trans (le_max_left _ _)
  have hjz : j ≠ 0 := mt e396_wdeg_eq_zero.mpr (by omega)
  obtain ⟨i,k,rfl⟩ := e396_wsplit hjz
  rw [e396_wdeg_inc] at hj'
  have hk : k = 0 := e396_wdeg_eq_zero.mp (by omega)
  subst k
  rw [zero_add,show e396_wweight N (Pi.single i 1) = N i by
    rw [e396_wweight,e396_wprod_single,pow_one]]
  refine le_trans ?_ (le_max_right _ _)
  exact e396_wlinear_bound (fun u => hq.trans_le (hN u)) _ (e396_wphase_norm _ _) i hd hp
    (fun x hx => h.phase ha hc i (hN i) hx)
end

                 
section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_wmanyDiff (d L q₀ : ℕ) (C₀ : ℝ) (N : ι → ℕ) (a : (ι → ℕ) → ℝ) : Prop :=
  ∀ i, ∃ t ∈ range (N i), ∃ H ⊆ range (N i), 2*N i < H.card*L ∧ ∀ h ∈ H,
    e396_wcontrol 1 q₀ C₀ N (e396_wdiff d a i h - e396_wdiff d a i t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_wderr (d q q₀ : ℕ) (C C₀ : ℝ) :=
  q * C₀ + q₀ * (d * (2^(d+1) * C) + d * (2^(d+1) * C))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wderr_nonneg (d q q₀ : ℕ) {C C₀ : ℝ} (hc : 0 ≤ C) (hc₀ : 0 ≤ C₀) :
    0 ≤ e396_wderr d q q₀ C C₀ := by unfold e396_wderr; positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wcontrol.residual {d k q q₀ : ℕ} {C C₀ : ℝ} {N : ι → ℕ}
    {a : (ι → ℕ) → ℝ} (h : e396_wcontrol (k+2) q C N a)
    (ha : e396_wcoeffs (d+1) a) (hc : 0 ≤ C)
    (i : ι) (j : ι → ℕ) (hj : e396_wdeg j = k) (hk : 0 < k)
    {r t : ℕ} (hr : r ≤ N i) (ht : t ≤ N i)
    (hD : e396_wcontrol 1 q₀ C₀ N (e396_wdiff d a i r - e396_wdiff d a i t)) :
    let b := q * (q₀:ℝ) * ((j i + 1 : ℕ) : ℝ) * a (j+Pi.single i 1)
    e396_wdist (r*b - t*b) * e396_wweight N j ≤ e396_wderr d q q₀ C C₀ := by
  intro b
  have hw := e396_wweight_nonneg N j
  have hD' := e396_wdist_scaled q hw (hD j (by omega))
  have hr' := h.tail ha hc i j hj.ge r hr
  have ht' := h.tail ha hc i j hj.ge t ht
  have hs := e396_wdist_scaled_sub hw hD'
    (e396_wdist_scaled q₀ hw (e396_wdist_scaled_sub hw hr' ht'))
  refine le_trans (le_of_eq ?_) hs
  rw [Pi.sub_apply,e396_wdiff_split,e396_wdiff_split]
  unfold b
  congr 2
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wmanyDiff.step {d k L q q₀ : ℕ} {C C₀ : ℝ} {N : ι → ℕ}
    {a : (ι → ℕ) → ℝ} (hm : e396_wmanyDiff d L q₀ C₀ N a)
    (h : e396_wcontrol (k+2) q C N a) (ha : e396_wcoeffs (d+1) a)
    (hc : 0 ≤ C) (hc₀ : 0 ≤ C₀) (hL : 0 < L) (hk : 0 < k)
    (hN : ∀ i, 2 * L ≤ N i) (hE : ∀ i, 8 * L.factorial * e396_wderr d q q₀ C C₀ ≤ N i)
    (i : ι) (j : ι → ℕ) (hj : e396_wdeg j = k) :
    e396_wdist ((L.factorial:ℝ) * (q * (q₀:ℝ) * ((j i + 1 : ℕ) : ℝ) *
      a (j+Pi.single i 1))) * e396_wweight N (j+Pi.single i 1) ≤
      4 * L * L.factorial * e396_wderr d q q₀ C C₀ := by
  obtain ⟨t,ht,H,hH,hh,hc'⟩ := hm i
  have hjz : j ≠ 0 := mt e396_wdeg_eq_zero.mpr (by omega)
  obtain ⟨u,v,hv⟩ := e396_wsplit hjz
  have hn : ∀ i, 0 < N i := fun i => lt_of_lt_of_le (by omega) (hN i)
  have hw : (1:ℝ) ≤ e396_wweight N j := by
    simpa using e396_wweight_large N 1 Nat.one_pos hn hjz
  have he : 8 * L.factorial * e396_wderr d q q₀ C C₀ ≤ e396_wweight N j := by
    rw [← hv, e396_wweight_inc,pow_one]
    refine (hE u).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    apply one_le_prod₀
    intro w _
    exact one_le_pow₀ (show (1:ℝ) ≤ N w by exact_mod_cast show 1 ≤ N w from hn w)
  rw [e396_wweight_inc,pow_one,mul_comm (e396_wweight N j)]
  let b := q * (q₀:ℝ) * ((j i + 1 : ℕ) : ℝ) * a (j+Pi.single i 1)
  apply e396_wdist_many H hH hh hL (hN i) b (t*b) _ _
    (zero_lt_one.trans_le hw) (e396_wderr_nonneg d q q₀ hc hc₀) he
  intro r hr
  exact h.residual ha hc i j hj hk (mem_range.mp (hH hr)).le
    (mem_range.mp ht).le (hc' r hr)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wmanyDiff.lower {d k L q q₀ : ℕ} {C C₀ : ℝ} {N : ι → ℕ}
    {a : (ι → ℕ) → ℝ} (hm : e396_wmanyDiff d L q₀ C₀ N a)
    (h : e396_wcontrol (k+2) q C N a) (ha : e396_wcoeffs (d+1) a)
    (hc : 0 ≤ C) (hc₀ : 0 ≤ C₀) (hL : 0 < L) (hk : 0 < k) (hkd : k ≤ d)
    (hN : ∀ i, 2 * L ≤ N i) (hE : ∀ i, 8 * L.factorial * e396_wderr d q q₀ C C₀ ≤ N i) :
    e396_wcontrol (k+1) ((L.factorial * q₀ * (d+1).factorial) * q)
      (max ((L.factorial * q₀ * (d+1).factorial : ℕ) * C)
       ((d+1).factorial * (4 * L * L.factorial * e396_wderr d q q₀ C C₀))) N a := by
  intro j hj
  by_cases hj' : k+2 ≤ e396_wdeg j
  · exact (h.mul (L.factorial * q₀ * (d+1).factorial) _ hj').trans (le_max_left _ _)
  have hne : j ≠ 0 := mt e396_wdeg_eq_zero.mpr (by omega)
  obtain ⟨i,u,rfl⟩ := e396_wsplit hne
  rw [e396_wdeg_inc] at hj hj'
  have hu : e396_wdeg u = k := by omega
  have hd : u i + 1 ≤ d+1 := by have := e396_wdeg_ge u i; omega
  obtain ⟨z,hz⟩ := Nat.dvd_factorial (Nat.succ_pos (u i)) hd
  have hle : (z:ℝ) ≤ (d+1).factorial := by
    rw [hz]; exact_mod_cast Nat.le_mul_of_pos_left z (Nat.succ_pos (u i))
  have hstep := hm.step h ha hc hc₀ hL hk hN hE i u hu
  have hs := e396_wdist_scaled z (e396_wweight_nonneg _ _) hstep
  have he := e396_wderr_nonneg d q q₀ hc hc₀
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans (le_of_eq ?_) (hs.trans (mul_le_mul_of_nonneg_right hle (by positivity)))
  rw [hz]
  push_cast
  congr 2
  ring
end

                
section
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wmanyDiff.uniform (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    {L q₀ : ℕ} {C₀ : ℝ} (hL : 0 < L) (hq₀ : 0 < q₀) (hc₀ : 0 ≤ C₀)
    (m : ℕ) (hm : m ≤ d) :
    ∃ (q : ℕ) (C : ℝ) (M : ℕ), 0 < q ∧ 0 ≤ C ∧ ∀ (N : ι → ℕ),
      (∀ i, M ≤ N i) → ∀ a, e396_wcoeffs (d+1) a → e396_wmanyDiff d L q₀ C₀ N a →
      e396_wcontrol ((d-m)+2) q C N a := by
  induction m with
  | zero =>
    refine ⟨1,0,1,Nat.one_pos,le_rfl,?_⟩
    intro N _ a ha _ j hj
    rw [ha j (by omega),mul_zero,e396_wdist_zero,zero_mul]
  | succ m ih =>
    obtain ⟨q,C,M,hq,hc,h⟩ := ih (by omega)
    obtain ⟨T,hT⟩ := exists_nat_gt (8 * L.factorial * e396_wderr d q q₀ C C₀)
    let q' := L.factorial * q₀ * (d+1).factorial
    let C' := max ((q':ℝ) * C)
       ((d+1).factorial * (4 * L * L.factorial * e396_wderr d q q₀ C C₀))
    refine ⟨q'*q,C',M+2*L+T,?_,?_,?_⟩
    · have h₁ := Nat.factorial_pos L
      have h₂ := Nat.factorial_pos (d+1)
      unfold q'; positivity
    · exact (mul_nonneg (Nat.cast_nonneg _) hc).trans (le_max_left _ _)
    intro N hn a ha hd
    have hh := h N (fun i => by have := hn i; omega) a ha hd
    rw [show d - (m+1) + 2 = (d-m) + 1 by omega]
    refine hd.lower hh ha hc hc₀ hL (by omega) (by omega) ?_ ?_
    · intro i; have := hn i; omega
    intro i
    exact hT.le.trans (by exact_mod_cast show T ≤ N i from by have := hn i; omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_wphase_mul {d : ℕ} {a : (ι → ℕ) → ℝ} (ha : e396_wcoeffs (d+1) a)
    (x : ι → ℕ) (i : ι) (h t : ℕ) :
    e396_wphase d (e396_wdiff d a i h - e396_wdiff d a i t) x =
      e396_wphase (d+1) a (x+Pi.single i h) *
        (starRingEnd ℂ) (e396_wphase (d+1) a (x+Pi.single i t)) := by
  unfold e396_wphase
  rw [e396_wpoly_sub,e396_wpoly_diff ha,e396_wpoly_diff ha,sub_sub_sub_cancel_right,
    e396_wchar_sub,e396_wcast_shift,e396_wcast_shift]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl_control (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (q : ℕ) (C : ℝ) (M : ℕ), 0 < q ∧ 0 ≤ C ∧ ∀ (N : ι → ℕ),
      (∀ i, M ≤ N i) → ∀ a, e396_wcoeffs d a →
      δ * (e396_wbox N).card ≤ ‖∑ x ∈ e396_wbox N, e396_wphase d a x‖ →
      e396_wcontrol 1 q C N a := by
  induction d generalizing δ with
  | zero =>
    refine ⟨1,0,1,Nat.one_pos,le_rfl,?_⟩
    intro N _ a ha _ j hj
    rw [ha j hj,mul_zero,e396_wdist_zero,zero_mul]
  | succ d ih =>
    obtain ⟨B,L,hB,hL,hb,hl⟩ := e396_wvd_params hd
    obtain ⟨q₀,C₀,M₀,hq₀,hc₀,hi⟩ := ih (δ:=δ^2/8) (by positivity)
    obtain ⟨q,C,M,hq,hc,hu⟩ := e396_wmanyDiff.uniform ι d hL hq₀ hc₀ d le_rfl
    refine ⟨q,max C ((e396_wlinear_err ι d C + 2*q)/(4*δ)),M+M₀+B+q,hq,
      hc.trans (le_max_left _ _),?_⟩
    intro N hN a ha hp
    have hm : e396_wmanyDiff d L q₀ C₀ N a := by
      intro i
      obtain ⟨t,ht,H,hH,hh,hc'⟩ := e396_wvd
        (fun j => by have := hN j; omega) _ (e396_wphase_norm _ _) i hd hp hB hL hb hl
        (by have := hN i; omega)
      refine ⟨t,ht,H,hH,hh,?_⟩
      intro r hr
      refine hi N (fun j => by have := hN j; omega) _
        ((ha.diff i r).sub (ha.diff i t)) ?_
      simpa only [e396_wphase_mul ha] using hc' r hr
    have hs := hu N (fun j => by have := hN j; omega) a ha hm
    rw [Nat.sub_self,Nat.zero_add] at hs
    exact hs.linear ha hc hq (fun j => by have := hN j; omega) hd hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl_finite (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (q : ℕ) (C : ℝ) (M : ℕ), 0 < q ∧ 0 ≤ C ∧ ∀ (N : ι → ℕ),
      (∀ i, M ≤ N i) → ∀ a, e396_wcoeffs d a →
      δ * (e396_wbox N).card ≤ ‖∑ x ∈ e396_wbox N, e396_wphase d a x‖ →
      ∀ j, j ≠ 0 → ∃ z : ℤ, |(q:ℝ) * a j - z| * (∏ i, (N i : ℝ) ^ j i) ≤ C := by
  obtain ⟨q,C,M,hq,hc,h⟩ := e396_weyl_control ι d hd
  refine ⟨q,C,M,hq,hc,?_⟩
  intro N hn a ha hp j hj
  refine ⟨round ((q:ℝ)*a j),?_⟩
  rw [← e396_wdist_eq]
  exact h N hn a ha hp j (Nat.pos_of_ne_zero (mt e396_wdeg_eq_zero.mp hj))
end

          
section
open Finset Filter Topology
open scoped BigOperators

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl_bias {α : Type*} (w : Ultrafilter α) {f : α → ℂ}
    (h : ¬ Tendsto f (w : Filter α) (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X in (w : Filter α), δ ≤ ‖f X‖ := by
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨δ,hd,hδ⟩ := h
  exact ⟨δ,hd,
    (by simpa only [dist_zero_right] using hδ)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl_box {α : Type*} (w : Ultrafilter α)
    {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ)
    {N : α → ι → ℕ} (hN : ∀ i, Tendsto (fun X => N X i) (w : Filter α) atTop)
    {a : α → (ι → ℕ) → ℝ} (ha : ∀ᶠ X in (w : Filter α), e396_wcoeffs d (a X))
    (h : ¬ Tendsto (fun X => 𝔼 x ∈ e396_wbox (N X), e396_wphase d (a X) x)
        (w : Filter α) (𝓝 0)) :
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 ≤ C ∧ ∀ᶠ X in (w : Filter α),
      ∀ j, j ≠ 0 → ∃ z : ℤ, |(q:ℝ) * a X j - z| * (∏ i, (N X i : ℝ) ^ j i) ≤ C := by
  obtain ⟨δ,hd,hδ⟩ := e396_weyl_bias w h
  obtain ⟨q,C,M,hq,hc,hw⟩ := e396_weyl_finite ι d hd
  refine ⟨q,C,hq,hc,?_⟩
  have hm : ∀ᶠ X in (w : Filter α), ∀ i, M+1 ≤ N X i :=
    eventually_all.mpr fun i => (hN i).eventually_ge_atTop (M+1)
  filter_upwards [hδ,hm,ha] with X hp hn ha'
  refine hw _ (fun i => (Nat.le_succ _).trans (hn i)) _ ha' ?_
  have hpos := e396_wbox_pos (N:=N X) (fun i => Nat.succ_pos M |>.trans_le (hn i))
  rwa [expect_eq_sum_div_card,norm_div,norm_natCast,le_div_iff₀ hpos] at hp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl_single_sum (d : ℕ) (a : ℕ → ℝ) (x : Unit → ℝ) :
    e396_wpoly d (fun j => a (j ())) x = ∑ j ∈ range (d+1), a j * x () ^ j := by
  unfold e396_wpoly
  refine sum_bij' (fun j _ => j ()) (fun j _ => fun _ : Unit => j) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((e396_wdeg_ge j ()).trans
      (e396_windices_mem.mp hj)))
  · intro j hj
    rw [e396_windices_mem,e396_wdeg,Fintype.sum_unique]
    exact Nat.le_of_lt_succ (mem_range.mp hj)
  · intro j _; funext i; cases i; rfl
  · intro j _; rfl
  intro j _
  rw [e396_wprod,Fintype.prod_unique]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl_single_average (d N : ℕ) (a : ℕ → ℝ) :
    (𝔼 x ∈ e396_wbox (fun _ : Unit => N), e396_wphase d (fun j => a (j ())) x) =
    (𝔼 n ∈ range N, lowDigitChar (∑ j ∈ range (d+1), a j * (n:ℝ)^j)) := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_range,e396_wbox_card,
    Fintype.prod_unique]
  congr 1
  refine sum_bij' (fun j _ => j ()) (fun j _ => fun _ : Unit => j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; exact mem_range.mpr (e396_wbox_mem.mp hj ())
  · intro j hj; exact e396_wbox_mem.mpr fun _ => mem_range.mp hj
  · intro j _; funext i; cases i; rfl
  · intro j _; rfl
  intro j _
  rw [e396_wphase,e396_weyl_single_sum]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl {α : Type*} (w : Ultrafilter α) (d : ℕ)
    {N : α → ℕ} (hN : Tendsto N (w : Filter α) atTop)
    {a : α → ℕ → ℝ}
    (h : ¬ Tendsto (fun X => 𝔼 n ∈ range (N X),
        lowDigitChar (∑ j ∈ range (d+1), a X j * (n:ℝ)^j)) (w : Filter α) (𝓝 0)) :
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 ≤ C ∧ ∀ᶠ X in (w : Filter α),
      ∀ j, 1 ≤ j → j ≤ d → ∃ z : ℤ, |(q:ℝ) * a X j - z| * (N X : ℝ) ^ j ≤ C := by
  let b (X : α) (j : ℕ) := if j ≤ d then a X j else 0
  have hb (X : α) : e396_wcoeffs d (fun j : Unit → ℕ => b X (j ())) := by
    intro j hj
    rw [e396_wdeg,Fintype.sum_unique] at hj
    exact ite_eq_right (not_le_of_gt hj)
  have he (X : α) : (𝔼 x ∈ e396_wbox (fun _ : Unit => N X),
      e396_wphase d (fun j => b X (j ())) x) =
      (𝔼 n ∈ range (N X), lowDigitChar (∑ j ∈ range (d+1), a X j * (n:ℝ)^j)) := by
    rw [e396_weyl_single_average]
    refine expect_congr rfl fun n _ => congrArg lowDigitChar (sum_congr rfl ?_)
    intro j hj
    simp [b,Nat.le_of_lt_succ (mem_range.mp hj)]
  obtain ⟨q,C,hq,hc,hw⟩ := e396_weyl_box w d
    (N:=fun X (_ : Unit) => N X) (fun _ => hN)
    (a:=fun X j => b X (j ())) (Eventually.of_forall hb) (fun h' => h (h'.congr' (Eventually.of_forall he)))
  refine ⟨q,C,hq,hc,?_⟩
  filter_upwards [hw] with X hx
  intro j hj hj'
  have hn : (fun _ : Unit => j) ≠ 0 := by
    intro heq
    have := congrFun heq ()
    change j = 0 at this
    omega
  simpa only [b,ite_eq_left hj',Fintype.prod_unique] using hx _ hn

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_weyl_polynomial {α : Type*} (w : Ultrafilter α) (d : ℕ)
    {N : α → ℕ} (hN : Tendsto N (w : Filter α) atTop)
    {P : α → Polynomial ℝ} (hP : ∀ᶠ X in (w : Filter α), (P X).natDegree ≤ d)
    (h : ¬ Tendsto (fun X => 𝔼 n ∈ range (N X),
        lowDigitChar ((P X).eval (n:ℝ))) (w : Filter α) (𝓝 0)) :
    ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 ≤ C ∧ ∀ᶠ X in (w : Filter α),
      ∀ j, 1 ≤ j → ∃ z : ℤ, |(q:ℝ) * (P X).coeff j - z| * (N X : ℝ)^j ≤ C := by
  have hp : ¬ Tendsto (fun X => 𝔼 n ∈ range (N X),
      lowDigitChar (∑ j ∈ range (d+1), (P X).coeff j * (n:ℝ)^j)) (w : Filter α) (𝓝 0) := by
    intro hs; apply h
    apply hs.congr'
    filter_upwards [hP] with X hX
    exact expect_congr rfl fun n _ => congrArg lowDigitChar
      (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hX) _).symm
  obtain ⟨q,C,hq,hc,hw⟩ := e396_weyl w d hN (a:=fun X => (P X).coeff) hp
  refine ⟨q,C,hq,hc,?_⟩
  filter_upwards [hw,hP] with X hx hX
  intro j hj
  by_cases hj' : j ≤ d
  · exact hx j hj hj'
  have he := Polynomial.coeff_eq_zero_of_natDegree_lt (hX.trans_lt (lt_of_not_ge hj'))
  exact ⟨0,by simpa [he] using hc⟩
end

              
section
open Finset Filter Topology
open scoped BigOperators
variable {α : Type*}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Flat (U : Ultrafilter α) (N : α → ℕ) (P : α → Polynomial ℝ) : Prop :=
  ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 ≤ C ∧ ∀ᶠ X in (U : Filter α),
    ∀ j, 1 ≤ j → ∃ z : ℤ, |(q:ℝ) * (P X).coeff j - z| * (N X : ℝ)^j ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396LinFlat (U : Ultrafilter α) (N : α → ℕ) (θ : α → ℝ) : Prop :=
  ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 ≤ C ∧ ∀ᶠ X in (U : Filter α),
    ∃ z : ℤ, |(q:ℝ) * θ X - z| * N X ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396ExtraFlat (U : Ultrafilter α) (N : α → ℕ) (P : α → Polynomial ℝ) : Prop :=
  ∃ (q : ℕ) (C : ℝ), 0 < q ∧ 0 ≤ C ∧ ∀ᶠ X in (U : Filter α),
    ∀ j, 1 ≤ j → ∃ z : ℤ, |(q:ℝ) * (P X).coeff j - z| * (N X : ℝ)^(j+1) ≤ C

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.weyl {U : Ultrafilter α} {N : α → ℕ} {P : α → Polynomial ℝ}
    (h : ¬ E396Flat U N P) (hN : Tendsto N (U : Filter α) atTop)
    {d : ℕ} (hP : ∀ᶠ X in (U : Filter α), (P X).natDegree ≤ d) :
    Tendsto (fun X => 𝔼 n ∈ range (N X), lowDigitChar ((P X).eval (n:ℝ)))
      (U : Filter α) (𝓝 0) := by
  by_contra ht
  exact h (e396_weyl_polynomial U d hN hP ht)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.linear {U : Ultrafilter α} {N : α → ℕ} {P : α → Polynomial ℝ}
    (h : E396Flat U N P) :
    E396LinFlat U N (fun X => (P X).coeff 1) := by
  obtain ⟨q,C,hq,hc,hw⟩ := h
  exact ⟨q,C,hq,hc,hw.mono fun X hx => by simpa using hx 1 le_rfl⟩
end

             
section
variable {α : Type*} {ι : Type}

                                                                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Nil.NoFlat (G : E396Nil ι) (U : Ultrafilter α) (N : α → ℕ)
    (g : α → ℝ → ι → ℝ) : Prop :=
  ∀ χ, G.Horiz χ → χ ≠ 0 → ∀ P : α → Polynomial ℝ,
    (∀ X t, (P X).eval t = χ (g X t)) → ¬ E396Flat U N P
end

                   
section
open Filter Finset Polynomial
noncomputable section

variable {α : Type*} {U : Ultrafilter α} {N M : α → ℕ} {a : α → ℤ}
    {d b q : ℕ} {P Q : α → ℝ[X]} {A B : ℝ}

                                                                             
                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_inv_coeff {P Q : ℝ[X]} {a b : ℝ} (hb : b ≠ 0)
    (hd : Q.natDegree ≤ d) (he : ∀ t, Q.eval t = P.eval (b*t+a)) (j : ℕ) :
    b^d * P.coeff j = ∑ n ∈ range (d+1),
      b^(d-n) * Q.coeff n * (-a)^(n-j) * (n.choose j : ℝ) := by
  have hp : P = ∑ n ∈ range (d+1), C (Q.coeff n * b⁻¹^n) * (X + C (-a))^n := by
    apply Polynomial.funext
    intro x
    have hh := he (b⁻¹ * (x + -a))
    rw [mul_inv_cancel_left₀ hb,neg_add_cancel_right] at hh
    rw [← hh,eval_eq_sum_range' (Nat.lt_succ_of_le hd),eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    simp only [eval_mul,eval_C,eval_pow,eval_add,eval_X,mul_pow]
    ring
  rw [hp,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [coeff_C_mul,coeff_X_add_C_pow]
  calc
    _ = (b^d * b⁻¹^n) * Q.coeff n * (-a)^(n-j) * (n.choose j : ℝ) := by ring
    _ = _ := by rw [inv_pow,← pow_sub₀ _ hb hn']

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_affine_inv_term {P : ℝ[X]} {a : ℤ} {b q N M n j : ℕ}
    (hb : 0 < b) (ha : |(a:ℝ)| ≤ A*M) (hN : (N:ℝ) ≤ A*M)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hn : n ≤ d) (hj : 1 ≤ j)
    (hw : ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, |(q:ℝ) * P.coeff n - z| * (M:ℝ)^n ≤ B) :
    ∃ z : ℤ, |(q:ℝ) * ((b:ℝ)^(d-n) * P.coeff n * (-(a:ℝ))^(n-j) *
      (n.choose j : ℝ)) - z| * (N:ℝ)^j ≤ (b:ℝ)^d * 2^d * A^d * B := by
  have hA' : 0 ≤ A := by linarith
  by_cases hjn : j ≤ n
  · obtain ⟨z,hz⟩ := hw n (hj.trans hjn)
    refine ⟨(b:ℤ)^(d-n) * z * (-a)^(n-j) * (n.choose j : ℤ),?_⟩
    push_cast
    have hc : (n.choose j : ℝ) ≤ 2^d := by
      exact_mod_cast (Nat.choose_le_two_pow n j).trans (Nat.pow_le_pow_right (by decide) hn)
    have hb' : (b:ℝ)^(d-n) ≤ (b:ℝ)^d :=
      pow_le_pow_right₀ (by exact_mod_cast hb) (Nat.sub_le _ _)
    have hk : A^n ≤ A^d := pow_le_pow_right₀ hA hn
    have h₁ : |(a:ℝ)|^(n-j) * (N:ℝ)^j ≤ A^d * M^n := by
      calc
        _ ≤ (A*M)^(n-j) * (A*M)^j := by gcongr
        _ = A^n * M^n := by rw [← pow_add,Nat.sub_add_cancel hjn,mul_pow]
        _ ≤ _ := by gcongr

    have h₂ : (q:ℝ) * ((b:ℝ)^(d-n) * P.coeff n * (-(a:ℝ))^(n-j) *
        (n.choose j : ℝ)) - (b:ℝ)^(d-n) * z * (-(a:ℝ))^(n-j) * (n.choose j : ℝ) =
        (b:ℝ)^(d-n) * (n.choose j : ℝ) * (-(a:ℝ))^(n-j) * ((q:ℝ) * P.coeff n - z) := by
      ring
    rw [h₂,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_neg,
      abs_of_nonneg (show 0 ≤ (b:ℝ) by positivity),
      abs_of_nonneg (show 0 ≤ (n.choose j:ℝ) by positivity)]
    calc
      _ = (b:ℝ)^(d-n) * (n.choose j:ℝ) * (|(a:ℝ)|^(n-j) * (N:ℝ)^j) *
          |(q:ℝ) * P.coeff n - z| := by ring
      _ ≤ (b:ℝ)^d * 2^d * (A^d * M^n) * |(q:ℝ) * P.coeff n - z| := by gcongr
      _ = (b:ℝ)^d * 2^d * A^d * (|(q:ℝ) * P.coeff n - z| * (M:ℝ)^n) := by ring
      _ ≤ _ := by gcongr

  · refine ⟨0,?_⟩
    simp only [Nat.choose_eq_zero_of_lt (lt_of_not_ge hjn),Nat.cast_zero,Int.cast_zero,mul_zero,
      sub_zero,abs_zero,zero_mul]
    positivity



set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Flat.of_reparam (hf : E396Flat U M Q) (hb : 0 < b) (hA : 1 ≤ A)
    (hd : ∀ X, (Q X).natDegree ≤ d)
    (he : ∀ X t, (Q X).eval t = (P X).eval ((b:ℝ)*t + a X))
    (ha : ∀ᶠ X in (U : Filter α), |(a X : ℝ)| ≤ A * M X)
    (hN : ∀ᶠ X in (U : Filter α), (N X : ℝ) ≤ A * M X) : E396Flat U N P := by
  obtain ⟨q,B,hq,hB,hw⟩ := hf
  have ha0 : 0 ≤ A := by linarith
  refine ⟨q*b^d,(d+1:ℝ)*((b:ℝ)^d * 2^d * A^d * B),by positivity,by positivity,?_⟩
  filter_upwards [hw,ha,hN] with X hw ha hN
  intro j hj
  let f := fun n => (b:ℝ)^(d-n) * (Q X).coeff n * (-(a X:ℝ))^(n-j) * (n.choose j : ℝ)
  have hc : (b:ℝ)^d * (P X).coeff j = ∑ n ∈ range (d+1), f n :=
    e396_affine_inv_coeff (by positivity) (hd X) (he X) j
  have hh (n) (hn : n ∈ range (d+1)) :
      ∃ z : ℤ, |(q:ℝ) * f n - z| * (N X:ℝ)^j ≤ (b:ℝ)^d * 2^d * A^d * B :=
    e396_affine_inv_term hb ha hN hA hB (Nat.le_of_lt_succ (mem_range.mp hn)) hj hw
  choose! z hz using hh
  refine ⟨∑ n ∈ range (d+1), z n,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,hc,Finset.mul_sum,Int.cast_sum,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ (∑ n ∈ range (d+1), |(q:ℝ)*f n - z n|) * (N X:ℝ)^j :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        using Finset.sum_le_sum hz



variable {ι : Type} {G : E396Nil ι} {g : α → ℝ → ι → ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.Horiz.seq_poly {χ : (ι → ℝ) → ℝ} (hχ : G.Horiz χ)
    (hg : ∀ X, G.Seq (g X)) :
    ∃ (d : ℕ) (Q : α → ℝ[X]), (∀ X, (Q X).natDegree ≤ d) ∧
      ∀ X t, (Q X).eval t = χ (g X t) := by
  obtain ⟨d,h⟩ := hχ.poly
  choose Q hQ he using fun X =>
    (h.real.comp ((hg X).poly (E396WPoly.var (w:=fun _ : Unit => 1) ()))).diag_polynomial
  exact ⟨d,Q,hQ,he⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Nil.NoFlat.reparam (hf : G.NoFlat U N g) (hg : ∀ X, G.Seq (g X))
    (hb : 0 < b) (hA : 1 ≤ A)
    (ha : ∀ᶠ X in (U : Filter α), |(a X : ℝ)| ≤ A * M X)
    (hN : ∀ᶠ X in (U : Filter α), (N X : ℝ) ≤ A * M X) :
    G.NoFlat U M (fun X t => g X ((b:ℝ)*t + a X)) := by
  intro χ hχ hne Q he hQ
  obtain ⟨d,P,hp,hval⟩ := hχ.seq_poly hg
  have hh (X t) : (Q X).eval t = (P X).eval ((b:ℝ)*t+a X) := (he X t).trans (hval X _).symm
  have hd (x) : (Q x).natDegree ≤ d := by
    have heq : Q x = (P x).comp (C (b:ℝ) * Polynomial.X + C (a x:ℝ)) := by
      apply Polynomial.funext
      intro t
      rw [eval_comp,eval_add,eval_mul,eval_C,eval_X,eval_C,hh]
    rw [heq,natDegree_comp,natDegree_add_C]
    exact (Nat.mul_le_mul (hp x) ((natDegree_C_mul_le _ _).trans_eq natDegree_X)).trans
      (by simp)
  exact hf χ hχ hne P hval (hQ.of_reparam hb hA hd hh ha hN)
end
end

                 
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {A : Type} [AddCommGroup A] {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.mask (h : Fin k → A) (S : Finset (Fin k)) (i : Fin k) :=
  if i ∈ S then h i else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.branch (h t : Fin k → A) (S : Finset (Fin k)) :=
  t - mask h S

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.twig (h t : Fin k → A) (T S : Finset (Fin k)) (i : Fin k) :=
  if i ∈ T then branch h t S i else h i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.twigIns (h t : Fin k → A) {T S : Finset (Fin k)} {i : Fin k}
    (hi : i ∉ S) :
    twig h t (insert i T) S = update (twig h t T S) i (t i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [twig, branch, mask, hi]
  · simp [twig, hj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.twigIns' (h t : Fin k → A) (T S : Finset (Fin k)) (i : Fin k) :
    twig h t (insert i T) (insert i S) = update (twig h t T S) i (t i - h i) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [twig, branch, mask]
  · simp [twig, branch, mask, hj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.ternaryPartial {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (h t : Fin k → A) (T : Finset (Fin k)) :
    cube k f z h =
      ∏ S ∈ T.powerset, E396Rank.sign S.card (cube k f (corner z h S) (twig h t T S)) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : twig h t ∅ ∅ = h := by funext i; simp [twig]
    simp [corner,E396Rank.sign,he]
  | @insert i T hi ih =>
    rw [ih, prod_powerset_insert hi, ← prod_mul_distrib]
    refine prod_congr rfl fun S hS => ?_
    have hn := notMem_of_mem_powerset_of_notMem hS hi
    have hc : corner z h (insert i S) = corner z h S + h i := by
      unfold corner; rw [sum_insert hn]; abel
    have hu : twig h t T S i = h i := by simp [twig,hi]
    rw [hc, twigIns h t hn, twigIns', card_insert_of_notMem hn, addSign]
    conv_lhs => rw [E396Anchor.split hf _ _ i (t i)]
    rw [hu, mulSign, conjSign]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.ternary (D : A → (Fin k → A) → ℂ) (z : A) (h t : Fin k → A) :=
  ∏ S : Finset (Fin k), E396Rank.sign S.card (D (corner z h S) (branch h t S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.ternaryCube {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (h t : Fin k → A) :
    ternary (cube k f) z h t = cube k f z h := by
  have he (S : Finset (Fin k)) : twig h t univ S = branch h t S := by
    funext j; simp [twig]
  simpa only [ternary, he, powerset_univ] using (ternaryPartial hf z h t univ).symm

variable [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.branchLaw (h : Fin k → A) (S : Finset (Fin k))
    (f : (Fin k → A) → ℝ) :
    (𝔼 t, f (branch h t S)) = 𝔼 t, f t := by
  refine Fintype.expect_equiv (Equiv.addRight (-mask h S)) _ _ ?_
  intro t
  simp [branch,sub_eq_add_neg]
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {A : Type} [AddCommGroup A] {k : ℕ}

                                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.liftVec (f : A → ℂ) (z : A) (t : Fin k → A) :=
  f z * conj (cube k f z t)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.absVec {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (t : Fin k → A) : ‖liftVec f z t‖ = 1 := by
  rw [liftVec, norm_mul, Complex.norm_conj, hf, absCube hf, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.vecOuter {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (t r : Fin k → A) :
    outer (cube k f) z t r = conj (liftVec f z t) * liftVec f z r := by
  rw [outerCube hf, liftVec, liftVec, map_mul, starRingEnd_self_apply]
  calc
    _ = (conj (f z) * f z) * (cube k f z t * conj (cube k f z r)) := by
       rw [unitCancel (hf z),one_mul]
    _ = _ := by ring

                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.bundle (U : A → (Fin k → A) → (Fin k → A) → ℂ)
    (z : A) (h t : Fin k → A) (g : Finset (Fin k) → Fin k → A) :=
  ∏ S : Finset (Fin k), E396Rank.sign S.card
    (U (corner z h S) (branch h t S) (g S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.vertexProduct (V : A → (Fin k → A) → ℂ)
    (z : A) (h : Fin k → A) (g : Finset (Fin k) → Fin k → A) :=
  ∏ S : Finset (Fin k), E396Rank.sign S.card (V (corner z h S) (g S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.glued {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (z : A) (h t : Fin k → A) (g : Finset (Fin k) → Fin k → A) :
    bundle (outer (cube k f)) z h t g = vertexProduct (liftVec f) z h g := by
  have he : (∏ S : Finset (Fin k), E396Rank.sign S.card
      (cube k f (corner z h S) (branch h t S))) =
      ∏ S : Finset (Fin k), E396Rank.sign S.card (f (corner z h S)) :=
    ternaryCube hf z h t
  unfold bundle vertexProduct
  simp only [outerCube hf, liftVec, mulSign, prod_mul_distrib]
  rw [he]

omit [AddCommGroup A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.inputLaw {ι B : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [AddCommGroup B]
    (i : ι) (f : B → ℝ) :
    (𝔼 b : ι → B, f (b i)) = 𝔼 x, f x := by
  have he (x : B) : (𝔼 b : ι → B, f (b i)) =
      𝔼 b : ι → B, f (x + b i) := by
    symm
    exact Fintype.expect_equiv (Equiv.addLeft (fun _ : ι => x)) _ _ (fun b => rfl)
  calc
    _ = 𝔼 x : B, 𝔼 b : ι → B, f (x+b i) := by
      simp only [← he, Fintype.expect_const]
    _ = _ := by
      rw [expect_comm]
      have h (b : ι → B) : (𝔼 x : B, f (x+b i)) = 𝔼 x, f x :=
        Fintype.expect_equiv (Equiv.addRight (b i)) _ _ (fun _ => rfl)
      simp only [h, Fintype.expect_const]

variable [Fintype A]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.legLaw (h : Fin k → A) (S : Finset (Fin k))
    (W : (Fin k → A) → (Fin k → A) → ℝ) :
    (𝔼 t, 𝔼 g : Finset (Fin k) → Fin k → A, W (branch h t S) (g S)) =
    𝔼 t, 𝔼 r, W t r := by
  simp only [inputLaw S (W _)]
  exact branchLaw h S (fun t => 𝔼 r, W t r)


omit [Fintype A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.outerLe {D : A → (Fin k → A) → ℂ}
    (hD : ∀ x t, ‖D x t‖ ≤ 1) (z : A) (h g : Fin k → A) : ‖outer D z h g‖ ≤ 1 :=
  prodBound _ _ (fun _ => hD _ _)

omit [Fintype A] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.signDist (n : ℕ) (u v : ℂ) :
    ‖E396Rank.sign n u - E396Rank.sign n v‖ = ‖u-v‖ := by
  unfold E396Rank.sign
  split
  · rfl
  · rw [← map_sub, Complex.norm_conj]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.bundleErrorSq {U V : A → (Fin k → A) → (Fin k → A) → ℂ}
    (hU : ∀ x t r, ‖U x t r‖ ≤ 1) (hV : ∀ x t r, ‖V x t r‖ ≤ 1)
    {δ : ℝ} (he : ∀ x, (𝔼 t, 𝔼 r, ‖U x t r - V x t r‖^2) ≤ δ)
    (z : A) (h : Fin k → A) :
    (𝔼 t, 𝔼 g, ‖bundle U z h t g - bundle V z h t g‖^2) ≤ ((2:ℝ)^k)^2 * δ := by
  unfold bundle
  refine (Finset.expect_le_expect fun t _ => Finset.expect_le_expect fun g _ =>
    prodErrorSq _ _ _ (fun S => by rw [absSign]; exact hU _ _ _)
      (fun S => by rw [absSign]; exact hV _ _ _)).trans ?_
  simp only [← mul_expect, expect_sum_comm, signDist]
  calc
    _ ≤ ((univ : Finset (Finset (Fin k))).card : ℝ) *
        ∑ _S : Finset (Fin k), δ := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => ?_) (by positivity)
      exact (legLaw h S (fun t r => ‖U (corner z h S) t r - V (corner z h S) t r‖^2)).le.trans
        (he _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_finset,
                 Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]; ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.uniformLift {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    {D : A → (Fin k → A) → ℂ} (hD : ∀ x t, ‖D x t‖ ≤ 1) (z : A) (h : Fin k → A) :
    (𝔼 t, 𝔼 g, ‖bundle (outer D) z h t g - vertexProduct (liftVec f) z h g‖^2) ≤
      ((2:ℝ)^k)^2 * ((k:ℝ)^2 * 𝔼 x, 𝔼 r, ‖D x r - cube k f x r‖ ^ 2) := by
  have he (x : A) := outerErrorSq hf hD x
  simp only [← outerCube hf] at he
  have h0 := bundleErrorSq (outerLe hD) (outerLe (fun x t => (absCube hf x t).le)) he z h
  simpa only [glued hf] using h0
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {B : Type} [Fintype B] [Nonempty B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.mulDist {a b c d : ℂ} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖a * b - c * d‖ ≤ ‖a-c‖ + ‖b-d‖ := by
  rw [show a * b - c * d = (a-c)*d + a*(b-d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hd)
    (mul_le_of_le_one_left (norm_nonneg _) ha)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rankOne (v : B → ℂ) (h g : B) : ℂ := conj (v h) * v g

omit [Fintype B] [Nonempty B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.absOne {v : B → ℂ} (hv : ∀ h, ‖v h‖ = 1) (h g : B) :
    ‖rankOne v h g‖ = 1 := by rw [rankOne, norm_mul, Complex.norm_conj, hv, hv, one_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.tri (Q : B → B → ℂ) (h g h' g' : B) :=
  conj (Q h g') * conj (Q h' g) * Q h' g'

omit [Fintype B] [Nonempty B] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.triOne {v : B → ℂ} (hv : ∀ h, ‖v h‖ = 1) (h g h' g' : B) :
    tri (rankOne v) h g h' g' = conj (rankOne v h g) := by
  unfold tri rankOne
  simp only [map_mul, starRingEnd_self_apply]
  calc
    _ = v h * conj (v g) * (conj (v g') * v g') * (conj (v h') * v h') := by ring
    _ = _ := by rw [unitCancel (hv _), unitCancel (hv _), mul_one, mul_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.rect (R Q : B → B → ℂ) : ℂ :=
  𝔼 h, 𝔼 g, 𝔼 h', 𝔼 g', R h g * tri Q h g h' g'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.distMean (Q V : B → B → ℂ) : ℝ :=
  𝔼 h, 𝔼 g, ‖Q h g - V h g‖

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.corr (R V : B → B → ℂ) : ℂ :=
  𝔼 h, 𝔼 g, R h g * conj (V h g)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.rectError {Q R : B → B → ℂ} {v : B → ℂ}
    (hQ : ∀ h g, ‖Q h g‖ ≤ 1) (hR : ∀ h g, ‖R h g‖ ≤ 1)
    (hv : ∀ h, ‖v h‖ = 1) :
    ‖rect R Q - corr R (rankOne v)‖ ≤ 3 * distMean Q (rankOne v) := by
  let V := rankOne v
  have hV : ∀ h g, ‖V h g‖ = 1 := absOne hv
  have he : corr R V = rect R V := by simp only [V,corr,rect,triOne hv,Fintype.expect_const]
  change ‖rect R Q - corr R V‖ ≤ 3 * distMean Q V
  rw [he]
  unfold rect
  simp only [← expect_sub_distrib]
  calc
    _ ≤ 𝔼 h, 𝔼 g, 𝔼 h', 𝔼 g', ((‖Q h g'-V h g'‖ + ‖Q h' g - V h' g‖) +
           ‖Q h' g' - V h' g'‖) := by
      refine (cs_norm_expect _).trans (expect_le_expect fun h _ =>
        (cs_norm_expect _).trans (expect_le_expect fun g _ =>
        (cs_norm_expect _).trans (expect_le_expect fun h' _ =>
        (cs_norm_expect _).trans (expect_le_expect fun g' _ => ?_))))
      rw [← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hR _ _)).trans ?_
      unfold tri
      have hqq : ‖conj (Q h g') * conj (Q h' g)‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj, Complex.norm_conj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hQ _ _)).trans (hQ _ _)
      refine (mulDist hqq (hV _ _).le).trans (add_le_add ?_ le_rfl)
      have hq : ‖conj (Q h g')‖ ≤ 1 := by rw [Complex.norm_conj]; exact hQ _ _
      have hv' : ‖conj (V h' g)‖ ≤ 1 := by rw [Complex.norm_conj, hV]
      simpa only [← map_sub, Complex.norm_conj] using
        (mulDist (b:=conj (Q h' g)) (c:=conj (V h g')) hq hv')
    _ = 3 * distMean Q V := by
       simp only [expect_add_distrib, Fintype.expect_const, distMean]
       rw [expect_comm (f:=fun g h' => ‖Q h' g - V h' g‖)]
       ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.corrError {Q V : B → B → ℂ} (hV : ∀ h g, ‖V h g‖ = 1) :
    ‖1 - corr Q V‖ ≤ distMean Q V := by
  have he : (1:ℂ) = corr V V := by
    unfold corr
    have H (h g : B) : V h g * conj (V h g) = 1 := by rw [mul_comm,unitCancel (hV _ _)]
    simp only [H, Fintype.expect_const]
  rw [he]
  unfold corr
  simp only [← expect_sub_distrib]
  refine (cs_norm_expect _).trans (expect_le_expect fun h _ =>
    (cs_norm_expect _).trans (expect_le_expect fun g _ => ?_))
  rw [← sub_mul,norm_mul,Complex.norm_conj,hV,mul_one,norm_sub_rev]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.corrSq {Q V : B → B → ℂ} (hQ : ∀ h g, ‖Q h g‖ ≤ 1)
    (hV : ∀ h g, ‖V h g‖ = 1) :
    (𝔼 h, 𝔼 g, ‖Q h g - V h g‖^2) ≤ 2 * ‖1 - corr Q V‖ := by
  calc
    _ ≤ 𝔼 h, 𝔼 g, 2 * (1 - (Q h g * conj (V h g)).re) := by
      refine expect_le_expect fun h _ => expect_le_expect fun g _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, hV]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hQ h g) 2]
    _ = 2 * (1 - corr Q V).re := by
      simp only [← mul_expect, expect_sub_distrib, Fintype.expect_const, corr,
        Complex.sub_re,Complex.one_re,Complex.re_expect]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.decouple {Q R : B → B → ℂ} {v : B → ℂ}
    (hQ : ∀ h g, ‖Q h g‖ ≤ 1) (hR : ∀ h g, ‖R h g‖ ≤ 1)
    (hv : ∀ h, ‖v h‖ = 1) :
    (𝔼 h, 𝔼 g, ‖R h g - rankOne v h g‖^2) ≤
      2 * (‖rect Q Q - rect R Q‖ + 7 * distMean Q (rankOne v)) := by
  refine (corrSq hR (absOne hv)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  let V := rankOne v
  have nd (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  calc
    _ ≤ ‖1 - corr Q V‖ + ‖corr Q V - rect Q Q‖ +
        ‖rect Q Q - rect R Q‖ + ‖rect R Q - corr R V‖ := by
      refine (nd _ (rect R Q) _).trans (add_le_add ?_ le_rfl)
      refine (nd _ (rect Q Q) _).trans (add_le_add ?_ le_rfl)
      exact nd _ _ _
    _ ≤ _ := by
      rw [norm_sub_rev (corr Q V)]
      dsimp [V]
      linarith [corrError (Q:=Q) (absOne hv), rectError hQ hQ hv, rectError hQ hR hv]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.uniformDecouple {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ}
    {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    {D : A → (Fin k → A) → ℂ} (hD : ∀ x t, ‖D x t‖ ≤ 1)
    {R : (Fin k → A) → (Fin k → A) → ℂ} (hR : ∀ h g, ‖R h g‖ ≤ 1) (z : A) :
    (𝔼 h, 𝔼 g, ‖R h g - conj (liftVec f z h) * liftVec f z g‖^2) ≤
      2 * (‖rect (outer D z) (outer D z) - rect R (outer D z)‖ +
          7 * (k * 𝔼 x, 𝔼 t, ‖D x t - cube k f x t‖)) := by
  refine (decouple (outerLe hD z) hR (absVec hf z)).trans ?_
  gcongr
  simp only [distMean,rankOne,← vecOuter hf,outerCube hf]
  exact outerError hf hD z
end
end

                  
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure E396Anchor.Packet (ι B : Type) [Fintype ι] [Fintype B] where
  ψ : ι → B → ℝ
  pos : ∀ i h, 0 ≤ ψ i h
  total : ∀ h, ∑ i, ψ i h = 1
  mass : ι → ℝ
  massPos : ∀ i, 0 < mass i
  dom : ∀ i, (𝔼 h, ψ i h) ≤ mass i

variable {ι B : Type} [Fintype ι] [Fintype B]
variable (P : Packet ι B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Packet.mean (v : B → ℂ) (i : ι) :=
  𝔼 h, (P.ψ i h : ℂ) * v h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Packet.proj (v : B → ℂ) (i : ι) :=
  P.mean v i / (Real.sqrt (P.mass i) : ℂ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.sq (v : B → ℂ) (i : ι) :
    ‖P.proj v i‖ ^ 2 = ‖P.mean v i‖ ^ 2 / P.mass i := by
  rw [proj,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,Real.sq_sqrt (P.massPos i).le]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.coord_bound (v : B → ℂ) (i : ι) :
    ‖P.proj v i‖ ^ 2 ≤ 𝔼 h, P.ψ i h * ‖v h‖^2 := by
  rw [P.sq, div_le_iff₀ (P.massPos i),mul_comm]
  unfold mean
  refine (pow_le_pow_left₀ (norm_nonneg _) (cs_norm_expect _) 2).trans ?_
  have h := Finset.expect_mul_sq_le_sq_mul_sq univ (fun h => Real.sqrt (P.ψ i h))
    (fun h => Real.sqrt (P.ψ i h) * ‖v h‖)
  simp only [← mul_assoc,Real.mul_self_sqrt (P.pos i _),mul_pow,Real.sq_sqrt (P.pos i _)] at h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (P.pos i _)]
  exact h.trans (mul_le_mul_of_nonneg_right (P.dom i)
    (expect_nonneg fun h _ => mul_nonneg (P.pos i h) (sq_nonneg _)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.proj_bound (v : B → ℂ) :
    (∑ i, ‖P.proj v i‖ ^ 2) ≤ 𝔼 h, ‖v h‖^2 := by
  refine (sum_le_sum fun i _ => P.coord_bound v i).trans ?_
  simp only [← expect_sum_comm, ← sum_mul, P.total, one_mul, le_refl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.proj_dist (v u : B → ℂ) :
    (∑ i, ‖P.proj v i - P.proj u i‖ ^ 2) ≤ 𝔼 h, ‖v h - u h‖^2 := by
  simpa only [proj,mean,mul_sub,expect_sub_distrib,sub_div] using
    P.proj_bound (fun h => v h - u h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.lower (v : B → ℂ) :
    (∑ i, ‖P.mean v i‖) ^ 2 ≤ (∑ i, P.mass i) * ∑ i, ‖P.proj v i‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (P.mass i))
    (fun i => ‖P.proj v i‖)
  have he (i : ι) : Real.sqrt (P.mass i) * ‖P.proj v i‖ = ‖P.mean v i‖ := by
    rw [proj,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (P.massPos i)).ne']
  simpa only [he, Real.sq_sqrt (P.massPos _).le] using h


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.mean_le (v : B → ℂ) (i : ι) :
    ‖P.mean v i‖ ≤ 𝔼 h, P.ψ i h * ‖v h‖ := by
  refine (cs_norm_expect _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.pos i _),le_refl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.mean_diff (v u : B → ℂ) (i : ι) :
    ‖P.mean v i - P.mean u i‖ ≤ 𝔼 h, P.ψ i h * ‖v h - u h‖ := by
  simpa only [mean,mul_sub,expect_sub_distrib] using P.mean_le (fun h => v h - u h) i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.mean_lower (v : B → ℂ) (a : ι → ℂ) (i : ι) :
    (𝔼 h, P.ψ i h * ‖v h‖) ≤ ‖P.mean v i‖ + 2 * (𝔼 h, P.ψ i h * ‖v h - a i‖) := by
  have ht (h : B) : ‖v h‖ ≤ ‖v h - a i‖ + ‖a i‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v h - a i) (a i)
  have he : ‖P.mean (fun _ => a i) i‖ = (𝔼 h, P.ψ i h) * ‖a i‖ := by
    rw [mean,← expect_mul,← Complex.ofReal_expect,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (expect_nonneg fun h _ => P.pos i h)]
  have he' : ‖P.mean (fun _ => a i) i‖ ≤ ‖P.mean v i‖ + ‖P.mean v i - P.mean (fun _ => a i) i‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le (P.mean v i) (P.mean v i - P.mean (fun _ => a i) i)
  refine (expect_le_expect fun h _ => mul_le_mul_of_nonneg_left (ht h) (P.pos i h)).trans ?_
  simp only [mul_add,expect_add_distrib,← expect_mul]
  rw [← he]
  linarith [P.mean_diff v (fun _ => a i) i]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.first [Nonempty B] {v : B → ℂ} (hv : ∀ h, ‖v h‖ = 1) (a : ι → ℂ) :
    1 ≤ ∑ i, ‖P.mean v i‖ + 2 * (𝔼 h, ∑ i, P.ψ i h * ‖v h - a i‖) := by
  have he := sum_le_sum (s:=univ) (fun i _ => P.mean_lower v a i)
  simpa only [sum_add_distrib, ← mul_sum, ← expect_sum_comm, hv,mul_one,P.total,Fintype.expect_const]
    using he
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {ι B : Type} [Fintype ι] [Fintype B] (P : Packet ι B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Packet.pair : Packet (ι × ι) (B × B) where
  ψ i h := P.ψ i.1 h.1 * P.ψ i.2 h.2
  pos i h := mul_nonneg (P.pos _ _) (P.pos _ _)
  total h := by simp only [Fintype.sum_prod_type, ← mul_sum, P.total, mul_one]
  mass i := P.mass i.1 * P.mass i.2
  massPos i := mul_pos (P.massPos _) (P.massPos _)
  dom i := by
    rw [← univ_product_univ, expect_product]
    simp only [← mul_expect, ← expect_mul]
    exact mul_le_mul (P.dom _) (P.dom _) (expect_nonneg fun _ _ => P.pos _ _) (P.massPos _).le

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.pairMean (v : B → ℂ) (i j : ι) :
    P.pair.mean (uncurry (rankOne v)) (i,j) =
      conj (P.mean v i) * P.mean v j := by
  simp only [mean,pair,uncurry,rankOne,← univ_product_univ,expect_product,
    cs_conj_expect, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
    expect_mul, mul_expect]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun h _ => expect_congr rfl fun g _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.pairProj (v : B → ℂ) (i j : ι) :
    P.pair.proj (uncurry (rankOne v)) (i,j) =
      conj (P.proj v i) * P.proj v j := by
  rw [proj,P.pairMean,proj,proj,map_div₀,Complex.conj_ofReal, div_mul_div_comm]
  simp only [pair,Real.sqrt_mul (P.massPos i).le,Complex.ofReal_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Packet.matrix (R : B → B → ℂ) : Matrix ι ι ℂ :=
  fun i j => P.pair.proj (uncurry R) (j,i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.matrixDist (R : B → B → ℂ) (v : B → ℂ) :
    ∑ i, ∑ j, ‖P.matrix R i j - P.proj v i * conj (P.proj v j)‖^2 ≤
      𝔼 h, 𝔼 g, ‖R h g - rankOne v h g‖ ^2 := by
  have he := P.pair.proj_dist (uncurry R) (uncurry (rankOne v))
  rw [Fintype.sum_prod_type,← univ_product_univ,expect_product] at he
  rw [sum_comm]
  simpa only [matrix,P.pairProj,uncurry_apply_pair,mul_comm (conj _) _] using he


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Packet.Resolves (R : B → B → ℂ) (δ : ℝ) :=
  ∃ c : ι → ι → ℂ, ∀ h g i j, P.ψ i h ≠ 0 → P.ψ j g ≠ 0 → ‖R h g - c i j‖ ≤ δ

variable [Nonempty B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.lowerSq {R : B → B → ℂ} {δ : ℝ} (hR : P.Resolves R δ)
    {v : B → ℂ} (hv : ∀ h, ‖v h‖ = 1) :
    1 ≤ (∑ i, P.mass i) * (∑ i, ‖P.proj v i‖ ^2) + 2 * (distMean R (rankOne v) + δ) := by
  obtain ⟨c,hc⟩ := hR
  let V := uncurry (rankOne v)
  have he := P.pair.first (v:=V) (fun h => absOne hv _ _) (uncurry c)
  refine he.trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · unfold V
    rw [Fintype.sum_prod_type]
    simp only [P.pairMean,norm_mul,Complex.norm_conj,← mul_sum,← sum_mul]
    rw [← Erdos389Aux.rootSquare]
    exact P.lower v
  · have hb (h : B × B) : ∑ i, P.pair.ψ i h * ‖V h - uncurry c i‖ ≤
        ‖R h.1 h.2 - V h‖ + δ := by
      calc
        _ ≤ ∑ i, P.pair.ψ i h * (‖R h.1 h.2 - V h‖ + δ) := by
          refine sum_le_sum fun i _ => ?_
          by_cases hi : P.pair.ψ i h = 0
          · rw [hi, zero_mul, zero_mul]
          have hn := mul_ne_zero_iff.mp (show P.ψ i.1 h.1 * P.ψ i.2 h.2 ≠ 0 from hi)
          refine mul_le_mul_of_nonneg_left ?_ (P.pair.pos _ _)
          have hh := dist_triangle (V h) (R h.1 h.2) (uncurry c i)
          rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev (V h) (R _ _)] at hh
          exact hh.trans (add_le_add le_rfl (hc _ _ _ _ hn.1 hn.2))
        _ = _ := by rw [← sum_mul,P.pair.total,one_mul]
    refine (expect_le_expect fun h _ => hb h).trans ?_
    rw [expect_add_distrib, Fintype.expect_const,← univ_product_univ,expect_product]
    exact le_rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.projLower {R : B → B → ℂ} {δ τ : ℝ} (hR : P.Resolves R δ)
    (hm : ∑ i, P.mass i ≤ 1 + τ) (ht : 0 ≤ τ) {v : B → ℂ} (hv : ∀ h, ‖v h‖ = 1) :
    1 - τ - 2 * (distMean R (rankOne v) + δ) ≤ ∑ i, ‖P.proj v i‖^2 := by
  have he := P.lowerSq hR hv
  have h1 : (∑ i, ‖P.proj v i‖^2) ≤ 1 := by
    simpa only [hv,one_pow,Fintype.expect_const] using P.proj_bound v
  have h2 := mul_le_mul_of_nonneg_right hm
    (show 0 ≤ ∑ i, ‖P.proj v i‖^2 from sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith [mul_le_of_le_one_right ht h1]
end
end

                  
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {ι J B : Type} [Fintype ι] [Fintype J] [DecidableEq J] [Fintype B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.prodExpectation {K : Type} [RCLike K] (f : J → B → K) :
    (𝔼 b : J → B, ∏ j, f j (b j)) = ∏ j, 𝔼 x, f j x := by
  simp only [Fintype.expect_eq_sum_div_card,prod_div_distrib,Fintype.prod_sum,prod_const,
    card_univ,Fintype.card_fun,Nat.cast_pow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Packet.tensor (P : J → Packet ι B) : Packet (J → ι) (J → B) where
  ψ i h := ∏ j, (P j).ψ (i j) (h j)
  pos i h := prod_nonneg fun j _ => (P j).pos _ _
  total h := by
    rw [← Fintype.prod_sum (fun j i => (P j).ψ i (h j))]
    simp only [Packet.total,prod_const_one]
  mass i := ∏ j, (P j).mass (i j)
  massPos i := prod_pos fun j _ => (P j).massPos _
  dom i := by
    rw [prodExpectation (fun j b => (P j).ψ (i j) b)]
    exact Finset.prod_le_prod₀ (fun j _ => expect_nonneg fun _ _ => (P j).pos _ _)
      (fun j _ => (P j).dom _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.tensorProj (P : J → Packet ι B) (v : J → B → ℂ) (i : J → ι) :
    (tensor P).proj (fun h => ∏ j, v j (h j)) i =
      ∏ j, (P j).proj (v j) (i j) := by
  simp only [proj, mean, tensor, Complex.ofReal_prod, ← prod_mul_distrib]
  rw [prodExpectation (fun j b => ((P j).ψ (i j) b : ℂ) * v j b), prod_div_distrib,
    Real.sqrt_prod _ (fun j _ => ((P j).massPos _).le), Complex.ofReal_prod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.signProj (P : Packet ι B) (v : B → ℂ) (n : ℕ) (i : ι) :
    P.proj (fun h => E396Rank.sign n (v h)) i = E396Rank.sign n (P.proj v i) := by
  by_cases hn : Even n
  · simp [hn,E396Rank.sign]
  · simp only [hn,E396Rank.sign,ite_false,proj,mean,map_div₀,cs_conj_expect,
      map_mul,Complex.conj_ofReal]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.sqMean [Nonempty B] (f : B → ℂ) :
    ‖𝔼 b, f b‖ ^ 2 ≤ 𝔼 b, ‖f b‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (cs_norm_expect _) 2).trans ?_
  simpa only [one_mul,one_pow,Fintype.expect_const]
    using expect_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun b => ‖f b‖)

variable {A : Type} [AddCommGroup A] [Fintype A] {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.collapsed (U : A → (Fin k → A) → (Fin k → A) → ℂ)
    (z : A) (h : Fin k → A) (g : Finset (Fin k) → Fin k → A) :=
  𝔼 t, bundle U z h t g

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.collapsedError {U : A → (Fin k → A) → (Fin k → A) → ℂ}
    {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1) (hU : ∀ x t r, ‖U x t r‖ ≤ 1) {δ : ℝ}
    (he : ∀ x, (𝔼 t, 𝔼 r, ‖U x t r - rankOne (liftVec f x) t r‖^2) ≤ δ)
    (z : A) (h : Fin k → A) :
    (𝔼 g, ‖collapsed U z h g - vertexProduct (liftVec f) z h g‖ ^ 2) ≤ ((2:ℝ)^k)^2 * δ := by
  simp only [rankOne,← vecOuter hf] at he
  have hh := bundleErrorSq hU (outerLe (fun x t => (absCube hf x t).le)) he z h
  simp only [glued hf] at hh
  rw [expect_comm] at hh
  refine le_trans (expect_le_expect fun g _ => ?_) hh
  simpa only [collapsed,expect_sub_distrib,Fintype.expect_const] using
    sqMean (fun t => bundle U z h t g - vertexProduct (liftVec f) z h g)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.altTensor (v : Finset (Fin k) → ι → ℂ) (i : Finset (Fin k) → ι) :=
  ∏ S, E396Rank.sign S.card (v S (i S))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.cubeTensor (P : A → Packet ι (Fin k → A))
    (U : A → (Fin k → A) → (Fin k → A) → ℂ) (z : A) (h : Fin k → A) :=
  (Packet.tensor (fun S => P (corner z h S))).proj (collapsed U z h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.vertexTensor (P : A → Packet ι (Fin k → A))
    (V : A → (Fin k → A) → ℂ) (z : A) (h : Fin k → A) (i : Finset (Fin k) → ι) :
    (Packet.tensor (fun S => P (corner z h S))).proj (vertexProduct V z h) i =
      altTensor (fun S => (P (corner z h S)).proj (V (corner z h S))) i := by
  let v (S : Finset (Fin k)) (r : Fin k → A) := E396Rank.sign S.card (V (corner z h S) r)
  have he := Packet.tensorProj (fun S => P (corner z h S)) v i
  simp only [v,Packet.signProj] at he
  exact he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.tensorError (P : A → Packet ι (Fin k → A))
    {U : A → (Fin k → A) → (Fin k → A) → ℂ} {f : A → ℂ} (hf : ∀ a, ‖f a‖ = 1)
    (hU : ∀ x t r, ‖U x t r‖ ≤ 1) {δ : ℝ}
    (he : ∀ x, (𝔼 t, 𝔼 r, ‖U x t r - rankOne (liftVec f x) t r‖^2) ≤ δ)
    (z : A) (h : Fin k → A) :
    ∑ i, ‖cubeTensor P U z h i -
      altTensor (fun S => (P (corner z h S)).proj (liftVec f (corner z h S))) i‖ ^2 ≤
        ((2:ℝ)^k)^2 * δ := by
  simp only [cubeTensor,← vertexTensor]
  exact ((Packet.tensor (fun S => P (corner z h S))).proj_dist _ _).trans
    (collapsedError hf hU he z h)
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {ι : Type} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.lengthSq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.amp (v x : ι → ℂ) : ℂ := ∑ i, conj (v i) * x i

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.form (M : Matrix ι ι ℂ) (x : ι → ℂ) : ℝ :=
  (∑ i, ∑ j, M i j * (conj (x i) * x j)).re

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.line (v : ι → ℂ) : Matrix ι ι ℂ := fun i j => v i * conj (v j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Close (M : Matrix ι ι ℂ) (v : ι → ℂ) (ε : ℝ) : Prop :=
  ∑ i, ∑ j, ‖M i j - v i * conj (v j)‖^2 ≤ ε^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.lengthSq_nonneg (v : ι → ℂ) : 0 ≤ lengthSq v :=
  sum_nonneg fun _ _ => sq_nonneg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.lengthSq_zero {v : ι → ℂ} (hv : lengthSq v = 0) : v = 0 := by
  funext i
  have he : ‖v i‖ ^ 2 ≤ 0 := by
    exact (single_le_sum (f:=fun i => ‖v i‖ ^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hv.le
  exact norm_eq_zero.mp (by nlinarith)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.lengthSq_smul (c : ℂ) (v : ι → ℂ) :
    lengthSq (c • v) = ‖c‖ ^ 2 * lengthSq v := by
  simp only [lengthSq,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,← mul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.amp_self (v : ι → ℂ) : amp v v = (lengthSq v : ℂ) := by
  simp only [amp, lengthSq, Complex.conj_mul', Complex.ofReal_sum,Complex.ofReal_pow]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.amp_smul (v x : ι → ℂ) (c : ℂ) :
    amp v (c • x) = c * amp v x := by
  simp only [amp, Pi.smul_apply,smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.amp_sub (v x y : ι → ℂ) :
    amp v (x-y) = amp v x - amp v y := by
  simp only [amp, Pi.sub_apply, mul_sub,sum_sub_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.lengthSq_sub (v x : ι → ℂ) :
    lengthSq (v-x) = lengthSq v + lengthSq x - 2 * (amp x v).re := by
  simp only [lengthSq,Pi.sub_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,amp,
    Complex.re_sum, sum_sub_distrib,sum_add_distrib,← mul_sum]
  simp only [mul_comm (v _) (conj _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.lengthSq_sum (v x : ι → ℂ) :
    lengthSq (v+x) + lengthSq (v-x) = 2 * lengthSq v + 2 * lengthSq x := by
  simp only [lengthSq,Pi.add_apply,Pi.sub_apply,← Complex.normSq_eq_norm_sq,
    Complex.normSq_add,Complex.normSq_sub,sum_add_distrib,sum_sub_distrib]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.form_smul (M : Matrix ι ι ℂ) (x : ι → ℂ) (c : ℂ) :
    form M (c • x) = ‖c‖^2 * form M x := by
  have he (i j : ι) : M i j * (conj ((c • x) i) * (c • x) j) =
      ((‖c‖^2 : ℝ) : ℂ) * (M i j * (conj (x i) * x j)) := by
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,Complex.ofReal_pow,← Complex.conj_mul']
    ring
  simp only [form,he,← mul_sum,Complex.re_ofReal_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.form_sum (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    form M (x+y) + form M (x-y) = 2 * form M x + 2 * form M y := by
  simp only [form,Complex.re_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [two_mul, ← Complex.add_re, Pi.add_apply,Pi.sub_apply,map_add,map_sub]
  congr 1
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.form_line (v x : ι → ℂ) :
    form (line v) x = ‖amp v x‖ ^ 2 := by
  have he : ∑ i, ∑ j, line v i j * (conj (x i) * x j) = conj (amp v x) * amp v x := by
    simp only [line, amp,map_sum,map_mul,starRingEnd_self_apply,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [form,he,Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.form_bound {M : Matrix ι ι ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hM : ∑ i, ∑ j, ‖M i j‖^2 ≤ ε^2) (x : ι → ℂ) :
    |form M x| ≤ ε * lengthSq x := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
    ((sum_le_sum fun i _ => norm_sum_le _ _).trans ?_))
  simp only [norm_mul,Complex.norm_conj]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun ij : ι × ι => ‖M ij.1 ij.2‖)
    (fun ij => ‖x ij.1‖ * ‖x ij.2‖)
  simp only [Fintype.sum_prod_type,mul_pow,← mul_sum,← sum_mul] at he
  have hn := lengthSq_nonneg x
  have h := he.trans (mul_le_mul_of_nonneg_right hM (mul_nonneg hn hn))
  apply le_of_sq_le_sq _ (mul_nonneg hε hn)
  rw [mul_pow,sq (lengthSq x)]
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.form_dist {M : Matrix ι ι ℂ} {v : ι → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hM : Close M v ε) (x : ι → ℂ) :
    |form M x - ‖amp v x‖^2| ≤ ε * lengthSq x := by
  rw [← form_line]
  have he : form M x - form (line v) x = form (M - line v) x := by
    simp only [form, Matrix.sub_apply, sub_mul, sum_sub_distrib,Complex.sub_re]
  rw [he]
  exact form_bound hε hM x
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {ι : Type} [Fintype ι]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Peak (M : Matrix ι ι ℂ) (x : ι → ℂ) :=
  lengthSq x = 1 ∧ ∀ z, form M z ≤ form M x * lengthSq z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.lenCont : Continuous (lengthSq (ι:=ι)) := by
  unfold lengthSq
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.formCont : Continuous
    (fun p : Matrix ι ι ℂ × (ι → ℂ) => form p.1 p.2) := by
  unfold form
  fun_prop

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.unitCompact : IsCompact {x : ι → ℂ | lengthSq x = 1} := by
  refine (isCompact_closedBall (0 : ι → ℂ) 1).of_isClosed_subset
    (isClosed_eq lenCont continuous_const) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have h : ‖x i‖ ^2 ≤ 1 :=
    (single_le_sum (f:=fun i => ‖x i‖ ^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      (show lengthSq x = 1 from hx).le
  nlinarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.existsPeak [Nonempty ι] (M : Matrix ι ι ℂ) : ∃ x, Peak M x := by
  classical
  have hn : {x : ι → ℂ | lengthSq x = 1}.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    change lengthSq _ = 1
    simp [lengthSq,apply_ite]
  have hc : Continuous (fun x : ι → ℂ => form M x) :=
    (formCont (ι:=ι)).comp
      (g:=fun p : Matrix ι ι ℂ × (ι → ℂ) => form p.1 p.2)
      (f:=fun x : ι → ℂ => (M,x))
      (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx,h⟩ := unitCompact.exists_isMaxOn hn hc.continuousOn
  refine ⟨x,hx,fun z => ?_⟩
  rcases (lengthSq_nonneg z).eq_or_lt with hz | hz
  · rw [← hz,lengthSq_zero hz.symm]
    simp [form]
  let a := (Real.sqrt (lengthSq z) : ℂ)⁻¹
  have ha : ‖a‖ ^2 = (lengthSq z)⁻¹ := by
    rw [show a = _ from rfl, norm_inv, Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,Real.sq_sqrt hz.le]
  have hh : form M (a • z) ≤ form M x := h (show lengthSq (a • z) = 1 by
    rw [lengthSq_smul,ha,inv_mul_cancel₀ hz.ne'])
  rw [form_smul,ha,inv_mul_le_iff₀ hz,mul_comm (lengthSq z)] at hh
  exact hh


variable {M : Matrix ι ι ℂ} {v x y : ι → ℂ} {ε : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.smul (hx : Peak M x) {c : ℂ} (hc : ‖c‖ = 1) : Peak M (c • x) := by
  simp only [Peak, lengthSq_smul,form_smul,hc,one_pow,one_mul]
  exact hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.value (hx : Peak M x) (hy : Peak M y) :
    form M x = form M y := by
  simpa only [hx.1,hy.1,mul_one] using le_antisymm
    (show form M x ≤ form M y from by simpa only [hx.1,mul_one] using hy.2 x)
    (show form M y ≤ form M x from by simpa only [hy.1,mul_one] using hx.2 y)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.diff (hx : Peak M x) (hy : Peak M y) (c : ℂ) :
    form M (x - c • y) = form M x * lengthSq (x - c • y) := by
  refine le_antisymm (hx.2 _) ?_
  have h := hx.2 (x + c • y)
  have he := form_sum M x (c • y)
  have hn := lengthSq_sum x (c • y)
  rw [form_smul, ← hx.value hy] at he
  rw [lengthSq_smul,hx.1,hy.1] at hn
  linarith [congrArg (fun r => form M x * r) hn]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.large (hx : Peak M x) (hε : 0 ≤ ε)
    (he : ε < 1 / 3) (hv : 1 - ε ≤ lengthSq v) (hM : Close M v ε) :
    1 - 2*ε ≤ form M x := by
  have hp : 0 < lengthSq v := by linarith
  have h := (abs_le.mp (form_dist hε hM v)).1
  rw [amp_self, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at h
  refine (mul_le_mul_iff_left₀ hp).mp ?_
  nlinarith [hx.2 v, mul_le_mul_of_nonneg_right hv hp.le]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.amp_large (hx : Peak M x) (hε : 0 ≤ ε)
    (he : ε < 1 / 3) (hv : 1 - ε ≤ lengthSq v) (hM : Close M v ε) :
    1 - 3*ε ≤ ‖amp v x‖^2 := by
  have h := (abs_le.mp (form_dist hε hM x)).2
  rw [hx.1] at h
  linarith [hx.large hε he hv hM]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.amp_ne (hx : Peak M x) (hε : 0 ≤ ε)
    (he : ε < 1 / 3) (hv : 1 - ε ≤ lengthSq v) (hM : Close M v ε) :
    amp v x ≠ 0 := by
  intro hn
  have h := hx.amp_large hε he hv hM
  rw [hn,norm_zero] at h
  linarith


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.unique (hx : Peak M x) (hy : Peak M y) (hε : 0 ≤ ε)
    (he : ε < 1 / 3) (hv : 1 - ε ≤ lengthSq v) (hM : Close M v ε) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c • x = y := by
  let c := amp v y / amp v x
  have hc : amp v (y - c • x) = 0 := by
    rw [amp_sub,amp_smul,div_mul_cancel₀ _ (hx.amp_ne hε he hv hM),sub_self]
  have h := (abs_le.mp (form_dist hε hM (y - c • x))).2
  rw [hc,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,hy.diff hx] at h
  have h1 : ε < form M y := by linarith [hy.large hε he hv hM]
  have hn : lengthSq (y - c • x) = 0 := by
    exact (lengthSq_nonneg _).eq_or_lt.resolve_right
      (fun hh => (not_lt_of_ge h) (mul_lt_mul_of_pos_right h1 hh)) |>.symm
  have hc' := (sub_eq_zero.mp (lengthSq_zero hn)).symm
  refine ⟨c, ?_, hc'⟩
  have hd := hy.1
  rw [← hc',lengthSq_smul,hx.1] at hd
  nlinarith [norm_nonneg c]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.phase (hx : Peak M x) (hε : 0 ≤ ε)
    (he : ε < 1 / 3) (hv : 1 - ε ≤ lengthSq v) (hM : Close M v ε) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ amp v (c • x) = (‖amp v x‖ : ℂ) := by
  have h0 := hx.amp_ne hε he hv hM
  refine ⟨(‖amp v x‖ : ℂ) / amp v x,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]
  · rw [amp_smul, div_mul_cancel₀ _ h0]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Peak.approx (hx : Peak M x) (hε : 0 ≤ ε)
    (he : ε < 1 / 3) (hv : 1 - ε ≤ lengthSq v) (hv' : lengthSq v ≤ 1) (hM : Close M v ε) :
    ∃ z, Peak M z ∧ lengthSq (z - v) ≤ 6 * ε := by
  obtain ⟨c,hc,h⟩ := hx.phase hε he hv hM
  have hz := hx.smul hc
  refine ⟨c • x, hz, ?_⟩
  rw [lengthSq_sub,hz.1,h,Complex.ofReal_re]
  have hu : 1 - 3*ε ≤ ‖amp v x‖ := by
    by_cases h1 : 1 ≤ ‖amp v x‖
    · linarith
    · nlinarith [norm_nonneg (amp v x),hx.amp_large hε he hv hM]
  linarith
end
end

                 
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {ι B : Type} [Fintype ι] [TopologicalSpace B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.PeakSet (M : C(B, Matrix ι ι ℂ)) : Set (B × (ι → ℂ)) :=
  {p | Peak (M p.1) p.2}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev E396Anchor.PeakSpace (M : C(B, Matrix ι ι ℂ)) := ↥(PeakSet M)

variable (M : C(B, Matrix ι ι ℂ))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.closedPeaks : IsClosed (PeakSet M) := by
  have hM : Continuous (fun p : B × (ι → ℂ) => M p.1) :=
    M.continuous.comp (continuous_fst : Continuous (Prod.fst : B × (ι → ℂ) → B))
  have hform : Continuous
      (fun p : Matrix ι ι ℂ × (ι → ℂ) => form p.1 p.2) := formCont
  have he : PeakSet M = {p : B × (ι → ℂ) | lengthSq p.2 = 1} ∩
      ⋂ z, {p : B × (ι → ℂ) | form (M p.1) z ≤ form (M p.1) p.2 * lengthSq z} := by
    ext p
    simp only [PeakSet,Peak,Set.mem_ofPred,Set.mem_inter_iff,Set.mem_iInter]
  rw [he]
  refine (isClosed_eq (lenCont.comp continuous_snd) continuous_const).inter
    (isClosed_iInter fun z => isClosed_le ?_ ?_)
  · have hp : Continuous (fun p : B × (ι → ℂ) => (M p.1, z)) :=
      hM.prodMk continuous_const
    exact Continuous.comp
      (f := fun p : B × (ι → ℂ) => (M p.1, z))
      (g := fun p : Matrix ι ι ℂ × (ι → ℂ) => form p.1 p.2) hform hp
  · have hp : Continuous (fun p : B × (ι → ℂ) => (M p.1, p.2)) :=
      hM.prodMk continuous_snd
    have hf : Continuous (fun p : B × (ι → ℂ) => form (M p.1) p.2) :=
      Continuous.comp
        (f := fun p : B × (ι → ℂ) => (M p.1, p.2))
        (g := fun p : Matrix ι ι ℂ × (ι → ℂ) => form p.1 p.2) hform hp
    exact hf.mul continuous_const

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.instCompactPeak [CompactSpace B] : CompactSpace (PeakSpace M) := by
  refine isCompact_iff_compactSpace.mp
    ((isCompact_univ.prod unitCompact).of_isClosed_subset (closedPeaks M) ?_)
  exact fun p hp => ⟨Set.mem_univ _,hp.1⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.peakBase (x : PeakSpace M) : B := x.val.1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.peakVec (x : PeakSpace M) : ι → ℂ := x.val.2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.peakAct (t : AddCircle (1:ℝ)) (x : PeakSpace M) : PeakSpace M :=
  ⟨(x.val.1,(t.toCircle : ℂ) • x.val.2), Peak.smul x.property (Circle.norm_coe _)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.peakCont : Continuous (peakBase M) := continuous_subtype_val.fst

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.vecCont : Continuous (peakVec M) := continuous_subtype_val.snd

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.actCont : Continuous (uncurry (peakAct M)) := by
  have ht : Continuous (fun t : AddCircle (1:ℝ) => (t.toCircle : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact ((peakCont M |>.comp continuous_snd).prodMk
    ((ht.comp continuous_fst).smul ((vecCont M).comp continuous_snd))).subtype_mk _


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.peakFree (x : PeakSpace M) :
    Injective (fun t => peakAct M t x) := by
  intro t u he
  have h := congrArg (fun y => amp (peakVec M x) (peakVec M y)) he
  have hx : lengthSq (peakVec M x) = 1 := x.property.1
  unfold peakVec at hx
  simp only [peakAct,peakVec,amp_smul,amp_self,hx,Complex.ofReal_one,mul_one] at h
  exact AddCircle.injective_toCircle one_ne_zero (Circle.ext h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.peakFibre {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1 / 3)
    (hM : ∀ b, ∃ v, 1 - ε ≤ lengthSq v ∧ Close (M b) v ε)
    (x y : PeakSpace M) :
    peakBase M x = peakBase M y ↔ ∃ t, peakAct M t x = y := by
  constructor
  · intro hb
    have hx : Peak (M (peakBase M x)) (peakVec M x) := x.property
    rw [hb] at hx
    obtain ⟨v,hv,hv'⟩ := hM (peakBase M y)
    obtain ⟨c,hc,h⟩ := hx.unique y.property hε he hv hv'
    let z : Circle := ⟨c, by change c ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using hc⟩
    obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (T:=1) one_ne_zero).surjective z
    rw [AddCircle.homeomorphCircle_apply] at ht
    refine ⟨t, Subtype.ext (Prod.ext hb ?_)⟩
    change (t.toCircle : ℂ) • peakVec M x = peakVec M y
    rw [ht]
    exact h
  · rintro ⟨t,rfl⟩
    rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.peakBundle [Nonempty ι] {ε : ℝ} (hε : 0 ≤ ε) (he : ε < 1 / 3)
    (hM : ∀ b, ∃ v, 1 - ε ≤ lengthSq v ∧ Close (M b) v ε) :
    E396CircleBundle (peakBase M) (peakAct M) where
  cont := peakCont M
  surj b := by
    obtain ⟨x,hx⟩ := existsPeak (M b)
    exact ⟨⟨(b,x),hx⟩,rfl⟩
  action := actCont M
  zero x := by
    apply Subtype.ext
    simp [peakAct]
  add s t x := by
    apply Subtype.ext
    simp [peakAct,AddCircle.toCircle_add,mul_smul]
  free := peakFree M
  fibre := peakFibre M hε he hM
end
end

                  
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {ι B : Type} [Fintype ι] [Fintype B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.amp_bound (u x : ι → ℂ) :
    ‖amp u x‖ ^2 ≤ lengthSq u * lengthSq x := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.amp_first (u v x : ι → ℂ) :
    amp (u-v) x = amp u x - amp v x := by
  simp only [amp,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.amp_first_smul (c : ℂ) (u x : ι → ℂ) :
    amp (c • u) x = conj c * amp u x := by
  simp only [amp,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,mul_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.lengthSq_rev (u v : ι → ℂ) :
    lengthSq (u-v) = lengthSq (v-u) := by
  unfold lengthSq
  exact sum_congr rfl fun i _ => by rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.lengthSq_tri (x y z : ι → ℂ) :
    lengthSq (x-z) ≤ 2 * (lengthSq (x-y) + lengthSq (y-z)) := by
  unfold lengthSq
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  have h := dist_triangle (x i) (y i) (z i)
  simp only [dist_eq_norm] at h
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg (‖x i - y i‖ - ‖y i - z i‖)]

variable (P : Packet ι B)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.proj_smul (v : B → ℂ) (c : ℂ) :
    P.proj (c • v) = c • P.proj v := by
  funext i
  simp only [proj,mean,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,mul_expect]
  congr 1
  exact expect_congr rfl fun _ _ => by ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.proj_one (v : B → ℂ) (h : B) :
    P.proj (rankOne v h) = conj (v h) • P.proj v :=
  P.proj_smul _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.Packet.scalar (R : B → B → ℂ) (x : ι → ℂ) (h : B) :=
  amp (P.proj (R h)) x

variable [Nonempty B]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.scalarBound {R : B → B → ℂ} (hR : ∀ h g, ‖R h g‖ ≤ 1)
    {x : ι → ℂ} (hx : lengthSq x = 1) (h : B) :
    ‖P.scalar R x h‖ ≤ 1 := by
  have he := amp_bound (P.proj (R h)) x
  rw [hx,mul_one] at he
  have hh : lengthSq (P.proj (R h)) ≤ 1 :=
    (P.proj_bound _).trans (expect_le univ_nonempty fun g _ => by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hR h g) 2)
  unfold scalar
  nlinarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.Packet.scalarError {v : B → ℂ} (hv : ∀ h, ‖v h‖ = 1)
    (R : B → B → ℂ) {x : ι → ℂ} (hx : lengthSq x = 1) :
    (𝔼 h, ‖P.scalar R x h - v h‖^2) ≤
      2 * ((𝔼 h, 𝔼 g, ‖R h g - rankOne v h g‖^2) + lengthSq (x - P.proj v)) := by
  calc
    _ ≤ 𝔼 h, 2 * ((𝔼 g, ‖R h g - rankOne v h g‖^2) + lengthSq (x - P.proj v)) := by
      refine expect_le_expect fun h _ => ?_
      have he : P.scalar R x h - v h = amp (P.proj (R h) - conj (v h) • x) x := by
        rw [amp_first,amp_first_smul,starRingEnd_self_apply,amp_self,hx,Complex.ofReal_one,mul_one]
        rfl
      rw [he]
      refine (amp_bound _ _).trans ?_
      rw [hx,mul_one]
      refine (lengthSq_tri _ (P.proj (rankOne v h)) _).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add (P.proj_dist _ _) ?_) (by norm_num)
      rw [P.proj_one,← smul_sub,lengthSq_smul,Complex.norm_conj,hv,one_pow,one_mul,lengthSq_rev]
    _ = _ := by simp only [← mul_expect,expect_add_distrib,Fintype.expect_const]
end
end

                
section
open Filter Finset Topology Function E396Rank E396Anchor
open scoped ComplexConjugate BigOperators
noncomputable section

variable {k : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def E396Anchor.alt (x : Finset (Fin k) → ℂ) :=
  ∏ S, E396Rank.sign S.card (x S)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_mul (x y : Finset (Fin k) → ℂ) :
    alt (fun S => x S * y S) = alt x * alt y := by
  simp only [alt,mulSign,prod_mul_distrib]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_conj (x : Finset (Fin k) → ℂ) :
    alt (fun S => conj (x S)) = conj (alt x) := by
  simp only [alt,conjSign,map_prod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_bound {x : Finset (Fin k) → ℂ} (hx : ∀ S, ‖x S‖ ≤ 1) :
    ‖alt x‖ ≤ 1 :=
  prodBound _ _ (fun S => by rw [absSign]; exact hx _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_dist {x y : Finset (Fin k) → ℂ} (hx : ∀ S, ‖x S‖ ≤ 1)
    (hy : ∀ S, ‖y S‖ ≤ 1) : ‖alt x - alt y‖ ≤ ∑ S, ‖x S - y S‖ := by
  unfold alt
  refine (prodError _ _ _ (fun S => by rw [absSign]; exact hx _)
    (fun S => by rw [absSign]; exact hy _)).trans ?_
  simp only [signDist,le_refl]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_face (x : Finset (Fin k) → ℂ) (i : Fin k) :
    alt x = ∏ S : Finset (Fin k) with i ∉ S,
      E396Rank.sign S.card (x S) * conj (E396Rank.sign S.card (x (insert i S))) := by
  unfold alt
  rw [← prod_filter_mul_prod_filter_not univ (fun S : Finset (Fin k) => i ∉ S)]
  simp only [not_not,prod_mul_distrib]
  congr 1
  symm
  refine prod_bij' (fun S _ => insert i S) (fun S _ => S.erase i)
    (fun S _ => by simp) (fun S _ => by simp) ?_ ?_ ?_
  · intro S hS
    exact erase_insert (mem_filter.mp hS).2
  · intro S hS
    exact insert_erase (mem_filter.mp hS).2
  · intro S hS
    rw [card_insert_of_notMem (mem_filter.mp hS).2, addSign]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_axis (x : Finset (Fin k) → ℂ) (i : Fin k)
    (hx : ∀ S, i ∉ S → x S = x (insert i S)) : alt x = (‖alt x‖ : ℂ) := by
  rw [alt_face x i, norm_prod, Complex.ofReal_prod]
  refine prod_congr rfl fun S hS => ?_
  rw [← hx _ (mem_filter.mp hS).2, Complex.mul_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Complex.normSq_nonneg _)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_product (D : Fin k → Finset (Fin k) → ℂ) :
    alt (fun S => ∏ i, D i S) = ∏ i, alt (D i) := by
  unfold alt
  rw [Finset.prod_comm]
  exact prod_congr rfl fun S _ => by
    unfold E396Rank.sign
    by_cases h : Even S.card <;> simp [h,map_prod]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.gridCancellation (D : Fin k → Finset (Fin k) → ℂ)
    (hD : ∀ i S, i ∉ S → D i S = D i (insert i S)) :
    alt (fun S => ∏ i, D i S) = (‖alt (fun S => ∏ i, D i S)‖ : ℂ) := by
  rw [alt_product,norm_prod,Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => alt_axis _ i (hD i)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_loss {x : Finset (Fin k) → ℂ} (hx : ∀ S, ‖x S‖ ≤ 1) :
    1 - ‖alt x‖ ≤ ∑ S, (1 - ‖x S‖) := by
  let z := fun S => (‖x S‖ : ℂ)
  have he (S) : ‖z S‖ = ‖x S‖ := by
    rw [show z S = _ from rfl, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hs (S) : ‖(1:ℂ)-z S‖ = 1 - ‖x S‖ := by
    unfold z
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hx _))]
  have hh := prodError univ (fun _ => (1:ℂ)) z (fun _ => norm_one.le)
    (fun S => by rw [he]; exact hx _)
  have ht := (norm_sub_norm_le (∏ _S : Finset (Fin k), (1:ℂ)) (∏ S, z S)).trans hh
  simpa only [alt,norm_prod,absSign,he,hs,norm_one,prod_const_one] using ht

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.alt_real_loss {x : Finset (Fin k) → ℂ} (hx : ∀ S, ‖x S‖ ≤ 1)
    (hr : alt x = (‖alt x‖ : ℂ)) :
    ‖alt x - 1‖ ≤ ∑ S, (1 - ‖x S‖) := by
  rw [hr,norm_sub_rev,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (alt_bound hx))]
  exact alt_loss hx

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem E396Anchor.gridPoint {x y : Finset (Fin k) → ℂ} (hx : ∀ S, ‖x S‖ ≤ 1)
    (hy : ∀ S, ‖y S‖ ≤ 1) {Q : Finset (Fin k) → ℂ} (hQ : ∀ S, ‖Q S‖ ≤ 1)
    (hr : alt Q = (‖alt Q‖ : ℂ)) :
    ‖conj (alt x) * alt y - 1‖ ≤
      ∑ S, (‖conj (x S) * y S - Q S‖ + (1 - ‖Q S‖)) := by
  rw [← alt_conj,← alt_mul,sum_add_distrib]
  have hb (S) : ‖conj (x S) * y S‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hx _)).trans (hy _)
  have he := dist_triangle (alt (fun S => conj (x S) * y S)) (alt Q) 1
  simp only [dist_eq_norm] at he
  exact he.trans (add_le_add (alt_dist hb hQ) (alt_real_loss hQ hr))
end
end
