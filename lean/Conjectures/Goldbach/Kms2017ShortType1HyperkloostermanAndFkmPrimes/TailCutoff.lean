import Conjectures.Goldbach.Kms2017ShortType1HyperkloostermanAndFkmPrimes.TailFourier

/- Group columns by the mass strictly before each column. The first missed
column in a cut row accounts for at most one bin of mass, including the
weight of that column. Fourier completion on p + 1 labels costs O(log p)
even for arbitrarily long rows. Sum the resulting dyadic blocks. -/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace KmsFkm.Elementary

open KcSqrtLogCutoff

lemma bin_cutoff (I J : Finset ℕ) {q : ℕ} [NeZero q] (bin : ℕ → ℕ)
    (hb : ∀ n, bin n < q) (t : ℕ → ℕ) (Z : ℕ → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hrect : ∀ a b : ℕ → ℂ, (∀ m ∈ I, ‖a m‖ ≤ 1) → (∀ n ∈ J, ‖b n‖ ≤ 1) →
      ‖∑ m ∈ I, a m * ∑ n ∈ J, b n * Z m n‖ ≤ B) :
    ‖∑ m ∈ I, ∑ n ∈ J, (if bin n < bin (t m) then Z m n else 0)‖ ≤
      (3+2*Real.log q)*B := by
  let U := fun m j => ∑ n ∈ J.filter (fun n => bin n = j), Z m n
  have hg (w : ℕ → ℂ) (m : ℕ) :
      (∑ j ∈ range q, w j * U m j) = ∑ n ∈ J, w (bin n) * Z m n := by
    rw [← sum_fiberwise_of_maps_to (s:=J) (t:=range q) (g:=bin)
      (fun i _ => mem_range.mpr (hb i)) (fun n => w (bin n) * Z m n)]
    refine sum_congr rfl fun j _ => ?_
    unfold U
    rw [mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [(mem_filter.mp hn).2]
  have hc := cutoff_le_rectangles I (range q) (q:=q) (fun j hj => mem_range.mp hj)
    (fun m => bin (t m)) (fun m _ => (hb _).le) U B hB (by
      intro a b ha hbb
      simp_rw [hg]
      exact hrect a (fun n => b (bin n)) ha (fun n _ => hbb _ (mem_range.mpr (hb _))))
  apply le_trans _ hc
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun m _ => ?_
  simpa only [ite_mul,one_mul,zero_mul] using
    (hg (fun j => if j < bin (t m) then 1 else 0) m).symm

noncomputable def preMass (J : Finset ℕ) (g : ℕ → ℝ) (s : ℕ) :=
  ∑ n ∈ J with n < s, |g n|

noncomputable def label (p : ℕ) (B : ℝ) (J : Finset ℕ) (g : ℕ → ℝ) (s : ℕ) :=
  ⌊p * preMass J g s / B⌋₊

lemma label_le {p : ℕ} {B : ℝ} (hB : 0 < B) {J : Finset ℕ} {g : ℕ → ℝ}
    (hJ : ∑ n ∈ J, |g n| ≤ B) (s : ℕ) : label p B J g s < p+1 := by
  apply Nat.lt_succ_of_le
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ hB]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => abs_nonneg _)).trans hJ) (by positivity)

lemma label_mono (p : ℕ) {B : ℝ} (hB : 0 < B) (J : Finset ℕ) (g : ℕ → ℝ) :
    Monotone (label p B J g) := by
  intro a b hab
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ hB.le
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.trans_le hab⟩

lemma mass_lost (p : ℕ) (hp : 0 < p) {B : ℝ} (hB : 0 < B)
    (J : Finset ℕ) (g : ℕ → ℝ) (t : ℕ) :
    (∑ n ∈ (J.filter (fun n => n < t)) \
      (J.filter (fun n => label p B J g n < label p B J g t)), |g n|) ≤ B / p := by
  let S := (J.filter (fun n => n < t)) \
      (J.filter (fun n => label p B J g n < label p B J g t))
  change (∑ n ∈ S, |g n|) ≤ B / p
  rcases S.eq_empty_or_nonempty with hS|hS
  · rw [hS,sum_empty]
    positivity
  let j := S.min' hS
  have hj : j ∈ S := S.min'_mem hS
  obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
  obtain ⟨hjJ,hjt⟩ := mem_filter.mp hj₁
  have he : label p B J g j = label p B J g t := by
    exact (label_mono p hB J g hjt.le).eq_or_lt.resolve_right
      (fun h => hj₂ (mem_filter.mpr ⟨hjJ,h⟩))
  have hh : ∑ n ∈ S, |g n| ≤ preMass J g t - preMass J g j := by
    unfold preMass
    rw [← sum_sdiff_eq_sub (show (J.filter fun n => n < j) ⊆ (J.filter fun n => n < t)
      from fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.trans hjt⟩)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => abs_nonneg _)
    intro n hn
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hn).1, fun hc =>
      (not_lt_of_ge (S.min'_le n hn)) (mem_filter.mp hc).2⟩
  have hn : 0 ≤ preMass J g j := sum_nonneg fun _ _ => abs_nonneg _
  have hf : (↑(label p B J g j):ℝ) ≤ p * preMass J g j / B := Nat.floor_le (by positivity)
  have ht : p * preMass J g t / B < (↑(label p B J g t):ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← he] at ht
  have hk : p * preMass J g t / B < p * preMass J g j / B + 1 := by linarith
  rw [div_add_one hB.ne', div_lt_div_iff_of_pos_right hB] at hk
  apply hh.trans
  rw [le_div_iff₀ (by positivity : (0:ℝ)<p)]
  linarith

section

variable {p M N : ℕ} [Fact p.Prime] {r H : ℝ}
    {I J : Finset ℕ} {f g : ℕ → ℝ}

lemma lost_per_row (c : ZMod p) (J : Finset ℕ) {B : ℝ} (hB : 0 < B)
    (f g : ℕ → ℝ) (t m : ℕ) :
    ‖(∑ n ∈ J, if n < t then term c f g m n else 0) -
      ∑ n ∈ J, if label p B J g n < label p B J g t then term c f g m n else 0‖ ≤
    4 * |f m| * (B / p) := by
  have hs : (J.filter (fun n => label p B J g n < label p B J g t)) ⊆ J.filter (fun n => n < t) := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
      (label_mono p hB J g).reflect_lt (mem_filter.mp hn).2⟩
  rw [← sum_filter,← sum_filter,← sum_sdiff_eq_sub hs]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mass_lost p (Fact.out : p.Prime).pos hB J g t)
    (by positivity : 0 ≤ 4 * |f m|))
  rw [mul_sum]
  exact sum_le_sum fun n _ => norm_term c m n

lemma label_error (c : ZMod p) (h : Box p M N r) (hH : 0 < H)
    (hf : Regular p H f) (g : ℕ → ℝ) (hI : I ⊆ Icc 1 M) (J : Finset ℕ) (t : ℕ → ℕ) :
    ‖(∑ m ∈ I, ∑ n ∈ J, if n < t m then term c f g m n else 0) -
      ∑ m ∈ I, ∑ n ∈ J, if label p (H*N) J g n < label p (H*N) J g (t m)
        then term c f g m n else 0‖ * r ≤ 4 * H^2 * M * N := by
  have hr := h.pos
  have hp := (Fact.out : p.Prime).pos
  have hN : 0 < (N:ℝ) := (sq_pos_of_pos hr).trans_le h.snd
  have hrp : r ≤ (p:ℝ) := by
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    nlinarith [h.modSq]
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr.le).trans
  apply (mul_le_mul_of_nonneg_right (sum_le_sum (fun m _ =>
    lost_per_row c J (by positivity : 0 < H*N) f g (t m) m)) hr.le).trans
  rw [← sum_mul, ← mul_sum]
  have hf' : (∑ m ∈ I, |f m|) ≤ H*M := (sum_le_sum_of_subset_of_nonneg hI
    (fun _ _ _ => abs_nonneg _)).trans (hf.total M)
  calc
    _ ≤ (4 * (H*M)) * (H*N/p) * (p:ℝ) := by gcongr
    _ = _ := by field_simp

lemma log_succ (p : ℕ) (hp : 1 ≤ p) : 3 + 2 * Real.log ((p+1:ℕ):ℝ) ≤ 5 * L p := by
  have hh := Real.log_le_log (by positivity : (0:ℝ) < ((p+1:ℕ):ℝ))
    (show ((p+1:ℕ):ℝ) ≤ 2 * (p:ℝ) by push_cast; linarith [show 1 ≤ (p:ℝ) by exact_mod_cast hp])
  rw [Real.log_mul (by norm_num) (by positivity)] at hh
  unfold L
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),log_pos_nat p]

lemma cutoff_rect {c : ZMod p} (hc : c ≠ 0) (h : Box p M N r) (hH : 0 < H)
    (hf : Regular p H f) (hg : Regular p H g) (hI : I ⊆ Icc 1 M) (hJ : J ⊆ Icc 1 N) (t : ℕ → ℕ) :
    ‖∑ m ∈ I, ∑ n ∈ J, if n < t m then term c f g m n else 0‖ * r ≤
      19 * L p * H^2 * M * N := by
  have hr := h.pos
  have hN : 0 < (N:ℝ) := (sq_pos_of_pos hr).trans_le h.snd
  have hg' : (∑ n ∈ J, |g n|) ≤ H*N := (sum_le_sum_of_subset_of_nonneg hJ
    (fun _ _ _ => abs_nonneg _)).trans (hg.total N)
  have ht := bin_cutoff I J (q:=p+1) (label p (H*N) J g) (label_le (by positivity) hg')
    t (term c f g) (3 * H^2 * M * N / r) (by positivity) (weighted_rect hc h hH.le hf hg hI hJ)
  let F := label p (H*N) J g
  let U := ∑ m ∈ I, ∑ n ∈ J, if F n < F (t m) then term c f g m n else 0
  apply (mul_le_mul_of_nonneg_right (norm_le_norm_sub_add _ U) hr.le).trans
  rw [add_mul]
  apply (add_le_add (label_error c h hH hf g hI J t) (mul_le_mul_of_nonneg_right ht hr.le)).trans
  rw [mul_assoc (3 + _),div_mul_cancel₀ _ hr.ne']
  have h1 := mul_le_mul_of_nonneg_right (log_succ p (Fact.out : p.Prime).one_le)
    (by positivity : 0 ≤ 3 * H^2 * M * N)
  have h2 := mul_le_mul_of_nonneg_right (L_ge_one p) (by positivity : 0 ≤ 4 * H^2 * M * N)
  linarith

end

lemma block_count {Y : ℕ} (hY : 1 ≤ Y) :
    (↑(Nat.log 2 Y + 1):ℝ) ≤ 2 * L Y := by
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ) ^ Nat.log 2 Y)
    (show (2:ℝ)^Nat.log 2 Y ≤ Y by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hY))
  rw [Real.log_pow] at hl
  unfold L
  push_cast
  nlinarith [Real.log_two_gt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (Nat.log 2 Y))]

lemma dyadic_split (Y : ℕ) (F : ℕ → ℂ) :
    (∑ m ∈ Icc 1 Y, F m) = ∑ j ∈ range (Nat.log 2 Y + 1),
      ∑ m ∈ (Icc 1 Y).filter (fun m => Nat.log 2 m = j), F m := by
  symm
  exact sum_fiberwise_of_maps_to (fun m hm => mem_range.mpr
    (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hm).2))) _

lemma strip (Y m N : ℕ) (F : ℕ → ℂ) (hn : Y/m ≤ N) :
    (∑ n ∈ Icc 1 (Y/m), F n) =
    ∑ n ∈ Icc 1 N, if n < Y/m+1 then F n else 0 := by
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  omega

section
variable {p M N Y u : ℕ} [Fact p.Prime] {r H : ℝ}
    {I : Finset ℕ} {f g : ℕ → ℝ}

lemma block_estimate {c : ZMod p} (hc : c ≠ 0) (hH : 0 < H)
    (hf : Regular p H f) (hg : Regular p H g)
    (hf0 : ∀ m, m ≤ u → f m = 0) (hg0 : ∀ n, n ≤ u → g n = 0)
    (hr : 0 < r) (hrp : r^2 ≤ p) (hru : r^2 ≤ (u:ℝ)+1) (hy : p*r^2 ≤ Y)
    (hI : I ⊆ Icc 1 M) (hN : ∀ m ∈ I, Y/m ≤ N)
    (hsize : (Y:ℝ) ≤ (M:ℝ)*N) (hsize' : (M:ℝ)*N ≤ 2*Y) :
    ‖∑ m ∈ I, ∑ n ∈ Icc 1 (Y/m), term c f g m n‖ * r ≤ 38 * L p * H^2 * Y := by
  have hL := L_pos p
  by_cases hm : M ≤ u
  · have hh (m : ℕ) (hm' : m ∈ I) : (∑ n ∈ Icc 1 (Y/m), term c f g m n) = 0 := by
      simp [term,hf0 m ((mem_Icc.mp (hI hm')).2.trans hm)]
    rw [sum_eq_zero hh,norm_zero,zero_mul]
    positivity
  by_cases hn : N ≤ u
  · have hh (m : ℕ) (hm' : m ∈ I) : (∑ n ∈ Icc 1 (Y/m), term c f g m n) = 0 := by
      apply sum_eq_zero
      intro n hn'
      simp [term,hg0 n ((mem_Icc.mp hn').2.trans ((hN m hm').trans hn))]
    rw [sum_eq_zero hh,norm_zero,zero_mul]
    positivity
  have h : Box p M N r := ⟨hr,hrp,hru.trans (by exact_mod_cast (show u+1 ≤ M by omega)),
    hru.trans (by exact_mod_cast (show u+1 ≤ N by omega)),hy.trans hsize⟩
  have he := cutoff_rect hc h hH hf hg hI (Subset.refl (Icc 1 N)) (fun m => Y/m+1)
  have hh : (∑ m ∈ I, ∑ n ∈ Icc 1 (Y/m), term c f g m n) =
      ∑ m ∈ I, ∑ n ∈ Icc 1 N, if n < Y/m+1 then term c f g m n else 0 := by
    exact sum_congr rfl fun m hm => strip Y m N _ (hN m hm)
  rw [hh]
  apply he.trans
  linarith [mul_le_mul_of_nonneg_left hsize' (by positivity : 0 ≤ 19 * L p * H^2)]

end

section
variable {p Y u : ℕ} [Fact p.Prime] {r H : ℝ}
    {f g : ArithmeticFunction ℝ}

lemma type_II {c : ZMod p} (hc : c ≠ 0) (hH : 0 < H)
    (hf : Regular p H f) (hg : Regular p H g)
    (hf0 : ∀ m, m ≤ u → f m = 0) (hg0 : ∀ n, n ≤ u → g n = 0)
    (hr : 0 < r) (hrp : r^2 ≤ p) (hru : r^2 ≤ (u:ℝ)+1) (hy : p*r^2 ≤ Y)
    (hY : 1 ≤ Y) :
    ‖S Y (f*g) (fun n => G c n)‖ * r ≤ 76 * L p * H^2 * Y * L Y := by
  have hL := L_pos p
  have he : S Y (f*g) (fun n => G c n) =
      ∑ m ∈ Icc 1 Y, ∑ n ∈ Icc 1 (Y/m), term c f g m n := by
    simp only [S_mul,mul_sum,term,Nat.cast_mul]
  rw [he,dyadic_split]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hr.le).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _j ∈ range (Nat.log 2 Y+1), 38 * L p * H^2 * Y := by
      refine sum_le_sum fun j hj => ?_
      let A := 2^j
      have hA : 0 < A := pow_pos (by norm_num) _
      have hA' : A ≤ Y := le_trans (Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (Nat.le_of_lt_succ (mem_range.mp hj))) (Nat.pow_log_le_self _ (by omega))
      let N := Y / A
      have hN : 1 ≤ N := Nat.div_pos hA' hA
      apply block_estimate (M:=2*A) (N:=N) hc hH hf hg hf0 hg0 hr hrp hru hy
      · intro m hm
        obtain ⟨hm,hm'⟩ := mem_filter.mp hm
        have hm1 := (mem_Icc.mp hm).1
        have hb := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
        rw [hm',pow_succ,mul_comm] at hb
        exact mem_Icc.mpr ⟨hm1,hb.le⟩
      · intro m hm
        obtain ⟨hm,hm'⟩ := mem_filter.mp hm
        apply Nat.div_le_div_left _ hA
        unfold A
        rw [← hm']
        exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (mem_Icc.mp hm).1)
      · have hy' : Y < A*(N+1) := Nat.lt_mul_div_succ Y hA
        have hh : Y ≤ 2*A*N := hy'.le.trans (by
          rw [mul_assoc, mul_left_comm]
          exact Nat.mul_le_mul_left A (by omega))
        exact_mod_cast hh
      · have hh : 2*A*N ≤ 2*Y := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
        exact_mod_cast hh
    _ ≤ _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (block_count hY)
        (by positivity : 0 ≤ 38 * L p * H^2 * Y)).trans_eq (by ring)

end

end KmsFkm.Elementary
