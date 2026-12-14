import Conjectures.TwinPrimes.SharpPartnerCountsForConditionalSquareMeansOnProducts.Decomposition

namespace PartnerCounts
open Finset
noncomputable section

variable {m K : ℕ}

def pa_w (i : Fin m) (D : Finset (Fin m)) (l : ℕ) (T : Finset (Fin m)) : ℝ :=
  ∑ U ∈ D.powersetCard l, if T = insert i U then 1/(D.card.choose l : ℝ) else 0

theorem pa_nonneg (i : Fin m) (D : Finset (Fin m)) (l : ℕ) (T : Finset (Fin m)) :
    0 ≤ pa_w i D l T := by
  apply sum_nonneg
  intro U _
  split
  · positivity
  · exact le_rfl

theorem pa_eval (i : Fin m) (D : Finset (Fin m)) (l : ℕ) (S : Finset (Fin m)) :
    val (pa_w i D l) S =
      (((D.powersetCard l).filter (S.erase i ⊆ ·)).card : ℝ) / D.card.choose l := by
  unfold val
  rw [← sum_filter]
  unfold pa_w
  rw [sum_comm]
  simp only [sum_ite_eq', mem_filter, mem_powerset, subset_univ, true_and, subset_insert_iff]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]

theorem pa_ratio {D U : Finset (Fin m)} {l : ℕ} (hl : l ≤ D.card) (hU : U ⊆ D) :
    (((D.powersetCard l).filter (U ⊆ ·)).card : ℝ) / D.card.choose l =
      (l.choose U.card : ℝ) / D.card.choose U.card := by
  by_cases hc : U.card ≤ l
  · rw [card_filter_powersetCard_subset U D l hU hc]
    have hp : (0:ℝ) < D.card.choose l := by exact_mod_cast Nat.choose_pos hl
    have hq : (0:ℝ) < D.card.choose U.card := by exact_mod_cast Nat.choose_pos (card_le_card hU)
    apply (div_eq_div_iff hp.ne' hq.ne').mpr
    rw [mul_comm, mul_comm (l.choose U.card : ℝ)]
    exact_mod_cast (Nat.choose_mul (n := D.card) hc).symm
  · have hz : (D.powersetCard l).filter (U ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro T hT hUT
      exact hc ((card_le_card hUT).trans_eq (mem_powersetCard.mp hT).2)
    simp [hz, Nat.choose_eq_zero_of_lt (lt_of_not_ge hc)]

theorem pa_upper {D : Finset (Fin m)} {l r : ℕ} (hl : l ≤ D.card)
    (i : Fin m) (S : Finset (Fin m)) (hr : r ≤ (S.erase i).card) :
    val (pa_w i D l) S ≤ (l.choose r : ℝ) / D.card.choose r := by
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hr
  rw [pa_eval]
  by_cases hUD : U ⊆ D
  · rw [← hc, ← pa_ratio hl hUD]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro T hT
    obtain ⟨hT,hST⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨hT, hU.trans hST⟩
  · have hz : (D.powersetCard l).filter (S.erase i ⊆ ·) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro T hT hST
      exact hUD (hU.trans (hST.trans (mem_powersetCard.mp hT).1))
    rw [hz, card_empty, Nat.cast_zero, zero_div]
    positivity

theorem pa_pair {D : Finset (Fin m)} {l : ℕ} (hl : l ≤ D.card)
    {i j : Fin m} (hi : i ∉ D) (hj : j ∈ D) :
    val (pa_w i D l) {i,j} = (l:ℝ) / D.card := by
  have hi' : i ∉ ({j} : Finset (Fin m)) := fun hh => hi ((singleton_subset_iff.mpr hj) hh)
  rw [pa_eval, erase_insert hi', pa_ratio hl (singleton_subset_iff.mpr hj)]
  simp

theorem pa_mix (a b : Finset (Fin m) → ℝ) (x : ℝ) (S : Finset (Fin m)) :
    val (fun T => (1-x)*a T + x*b T) S = (1-x)*val a S + x*val b S := by
  unfold val
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  split <;> simp

theorem attain {ε : ℝ} {i : Fin m} {D : Finset (Fin m)} {t : ℕ}
    (hK : 3 ≤ K) (_he : ε ∈ Set.Icc (0:ℝ) 1) (hi : i ∉ D) (hr : K-1 ≤ D.card)
    (ht : K-1-1 ≤ t) (hd : t < D.card)
    (hlo : (Nat.choose t (K-1):ℝ) ≤ ε*Nat.choose D.card (K-1))
    (hhi : ε*Nat.choose D.card (K-1) < Nat.choose (t+1) (K-1)) :
    ∃ a, feasible K ε a ∧ ∀ j ∈ D, price D.card (K-1) t ε ≤ val a {i,j} := by
  have hp : (0:ℝ) < Nat.choose t (K-1-1) := by exact_mod_cast Nat.choose_pos ht
  have hq : (0:ℝ) < Nat.choose D.card (K-1) := by exact_mod_cast Nat.choose_pos hr
  have hpasc : (Nat.choose (t+1) (K-1):ℝ) =
      (Nat.choose t (K-1-1):ℝ) + Nat.choose t (K-1) := by
    have h := Nat.choose_succ_succ' t (K-1-1)
    rw [show K-1-1+1 = K-1 by omega] at h
    exact_mod_cast h
  let x := (ε*Nat.choose D.card (K-1)-(Nat.choose t (K-1):ℝ))/Nat.choose t (K-1-1)
  have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr hlo) hp.le
  have hx1 : x < 1 := (div_lt_iff₀ hp).mpr (by linarith only [hhi, hpasc])
  have hxm : x*Nat.choose t (K-1-1) =
      ε*Nat.choose D.card (K-1)-(Nat.choose t (K-1):ℝ) := div_mul_cancel₀ _ hp.ne'
  have hx : 0 ≤ 1-x := sub_nonneg.mpr hx1.le
  refine ⟨fun T => (1-x)*pa_w i D t T + x*pa_w i D (t+1) T, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro T
    exact add_nonneg (mul_nonneg hx (pa_nonneg _ _ _ _)) (mul_nonneg hx0 (pa_nonneg _ _ _ _))
  · intro j
    rw [pa_mix]
    have h0 (l : ℕ) (hl : l ≤ D.card) : val (pa_w i D l) {j} ≤ 1 := by
      simpa using pa_upper hl i {j} (Nat.zero_le _)
    exact (add_le_add (mul_le_mul_of_nonneg_left (h0 t hd.le) hx)
      (mul_le_mul_of_nonneg_left (h0 (t+1) hd) hx0)).trans_eq (by ring)
  · intro S hS
    rw [pa_mix]
    have hrS : K-1 ≤ (S.erase i).card := by rw [← hS]; exact pred_card_le_card_erase
    apply (add_le_add (mul_le_mul_of_nonneg_left (pa_upper hd.le i S hrS) hx)
      (mul_le_mul_of_nonneg_left (pa_upper hd i S hrS) hx0)).trans
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, hpasc]
    apply (div_le_iff₀ hq).mpr
    linarith only [hxm]
  · intro j hj
    rw [pa_mix, pa_pair hd.le hi hj, pa_pair hd hi hj, Nat.cast_succ]
    change ((t:ℝ)+x)/D.card ≤ _
    exact le_of_eq (by ring)

def weight (a : Finset (Fin m) → ℝ) (i : Fin m) (T : Finset (Fin m)) :=
  if i ∈ T then a T else 0

theorem w_sum (a : Finset (Fin m) → ℝ) (i : Fin m) :
    ∑ T ∈ (univ : Finset (Fin m)).powerset, weight a i T = val a {i} := by
  simp [val,weight]

theorem d_sum (a : Finset (Fin m) → ℝ) (i : Fin m) (D : Finset (Fin m)) :
    ∑ T ∈ (univ : Finset (Fin m)).powerset, weight a i T * ((T ∩ D).card:ℝ) =
      ∑ j ∈ D, val a {i,j} := by
  unfold val
  rw [sum_comm (s := D)]
  apply sum_congr rfl
  intro T _
  have eq : D.filter (fun j => j ∈ T) = T ∩ D := by ext; simp [and_comm]
  calc
    _ = ∑ j ∈ D, if j ∈ T then weight a i T else 0 := by
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      by_cases hj : j ∈ T <;> simp [weight,hj,insert_subset_iff]

theorem r_sum (a : Finset (Fin m) → ℝ) (i : Fin m) (D : Finset (Fin m)) (r : ℕ) :
    ∑ T ∈ (univ : Finset (Fin m)).powerset, weight a i T * (Nat.choose (T ∩ D).card r : ℝ) =
      ∑ S ∈ D.powersetCard r, val a (insert i S) := by
  unfold val
  rw [sum_comm (s := D.powersetCard r)]
  apply sum_congr rfl
  intro T _
  have eq : (D.powersetCard r).filter (fun S => S ⊆ T) = (T ∩ D).powersetCard r := by
    ext
    simp only [mem_filter,mem_powersetCard,subset_inter_iff]
    tauto
  calc
    _ = ∑ S ∈ D.powersetCard r, if S ⊆ T then weight a i T else 0 := by
      rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]
    _ = _ := by
      apply sum_congr rfl
      intro S _
      by_cases hs : S ⊆ T <;> simp [weight,hs,insert_subset_iff]

theorem step_choose {r : ℕ} (hr : 2 ≤ r) (k : ℕ) :
    (Nat.choose (k+1) r:ℝ) = Nat.choose k (r-1) + (Nat.choose k r:ℝ) := by
  have h := Nat.choose_succ_succ' k (r-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at h
  exact_mod_cast h

theorem strict_choose {r x y : ℕ} (hr : 2 ≤ r) (hy : r-1 ≤ y) (h : x < y) :
    (Nat.choose x (r-1):ℝ) < Nat.choose y (r-1) := by
  have hm := Nat.choose_le_choose (r-1) (show x ≤ y-1 by omega)
  have ha := Nat.choose_succ_succ' (y-1) (r-1-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ y), Nat.sub_add_cancel (by omega : 1 ≤ r-1)] at ha
  have hp := Nat.choose_pos (show r-1-1 ≤ y-1 by omega)
  exact_mod_cast (show Nat.choose x (r-1) < Nat.choose y (r-1) by omega)

def gap (r t k : ℕ) : ℝ := k * (Nat.choose t (r-1):ℝ) - Nat.choose k r

theorem gap_bound {r t : ℕ} (hr : 2 ≤ r) (ht : r-1 ≤ t) (k : ℕ) :
    gap r t k ≤ gap r t t ∧ (gap r t k = gap r t t ↔ k=t ∨ k=t+1) := by
  have step (n : ℕ) : gap r t (n+1) = gap r t n + ((Nat.choose t (r-1):ℝ)-Nat.choose n (r-1)) := by
    unfold gap
    rw [step_choose hr]
    push_cast
    ring
  have h1 : gap r t (t+1) = gap r t t := by rw [step]; ring
  have left (x : ℕ) (hx : x < t) : gap r t x < gap r t t := by
    have hm : MonotoneOn (gap r t) (Set.Iic t) := by
      apply monotoneOn_of_le_succ (Set.ordConnected_Iic)
      intro y _ _ hy
      change gap r t y ≤ gap r t (y+1)
      rw [step]
      have hy' : y < t := hy
      linarith [strict_choose hr ht hy']
    have h2 := hm (show x+1 ∈ Set.Iic t from hx) (Set.mem_Iic.mpr le_rfl) hx
    rw [step] at h2
    linarith [strict_choose hr ht hx]
  have right (x : ℕ) (hx : t+1 < x) : gap r t x < gap r t t := by
    change t+1+1 ≤ x at hx
    induction x, hx using Nat.le_induction with
    | base =>
      rw [step]
      linarith [strict_choose hr (show r-1 ≤ t+1 by omega) (Nat.lt_succ_self t)]
    | succ x h ih =>
      rw [step]
      linarith [strict_choose hr (show r-1 ≤ x by omega) (show t < x by omega)]
  by_cases h : k = t ∨ k = t+1
  · have hh : gap r t k = gap r t t := by rcases h with rfl | rfl; rfl; exact h1
    exact ⟨hh.le,iff_of_true hh h⟩
  have hh := (show k < t ∨ t+1 < k by omega).elim (left k) (right k)
  exact ⟨hh.le,iff_of_false hh.ne h⟩

theorem dual {D : Finset (Fin m)} {i : Fin m} (hi : i ∉ D) (hD : D.Nonempty)
    {r : ℕ} (hr : r+1 = K) {L M C B ε : ℝ} (hL : 0 < L) (hM : 0 ≤ M) (hC : 0 < C)
    (hB : D.card*B*L = C + D.card.choose r * ε * M)
    (envelope : ∀ k : ℕ, k ≤ D.card → (k:ℝ)*L - k.choose r * M ≤ C)
    {a : Finset (Fin m) → ℝ} (ha : feasible K ε a) :
    (∀ x : ℝ, (∀ j ∈ D, x ≤ val a {i,j}) → x ≤ B) ∧
    ((∀ j ∈ D, B ≤ val a {i,j}) ↔
      (val a {i}=1 ∧
      (∀ T, i ∈ T → 0 < a T → ((T ∩ D).card:ℝ)*L - (T ∩ D).card.choose r*M = C) ∧
      (0 < M → ∀ S ∈ D.powersetCard r, val a (insert i S)=ε) ∧
      (∀ j ∈ D, ∀ k ∈ D, val a {i,j}=val a {i,k}))) := by
  let W := (univ : Finset (Fin m)).powerset
  let z := fun T : Finset (Fin m) => ((T ∩ D).card:ℝ)*L - (T ∩ D).card.choose r*M
  let F := fun j => val a {i,j}
  let H := fun S => val a (insert i S)
  let Y := D.powersetCard r
  have wp (T : Finset (Fin m)) : 0 ≤ weight a i T := by
    unfold weight; split; exact ha.1 T; exact le_rfl
  have Zd : ∀ T ∈ W, weight a i T * z T ≤ weight a i T * C := by
    intro T _
    exact mul_le_mul_of_nonneg_left (envelope _ (card_le_card inter_subset_right)) (wp T)
  have Hz : ∀ S ∈ Y, H S ≤ ε := by
    intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    exact ha.2.2 _ (by rw [card_insert_of_notMem (mt (@hs i) hi),hc,hr])
  have hW : ∑ T ∈ W, weight a i T * C = val a {i} * C := by rw [← sum_mul,w_sum]
  have hY : ∑ _S ∈ Y, ε = D.card.choose r * ε := by
    simp [Y,card_powersetCard]
  have sumZ : ∑ T ∈ W, weight a i T * z T =
      (∑ j ∈ D, F j)*L - (∑ S ∈ Y, H S)*M := by
    unfold z W
    simp only [mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul,d_sum,r_sum]
    rfl
  have haW := sum_le_sum Zd
  have haY := sum_le_sum Hz
  rw [hW,sumZ] at haW
  rw [hY] at haY
  have hu := mul_le_mul_of_nonneg_right haY hM
  have hm := mul_le_mul_of_nonneg_right (ha.2.1 i) hC.le
  have dp : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr hD
  have top : ∑ j ∈ D, F j ≤ (D.card:ℝ)*B :=
    le_of_mul_le_mul_right (by linarith only [haW,hu,hm,hB]) hL
  have bot (x : ℝ) (hx : ∀ j ∈ D, x ≤ F j) : D.card*x ≤ ∑ j ∈ D, F j := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hx
  refine ⟨fun x hx => le_of_mul_le_mul_left ((bot x hx).trans top) dp,?_⟩
  constructor
  · intro hh
    have eF := (bot B hh).antisymm top
    have eC : val a {i} = 1 := by
      apply mul_right_cancel₀ hC.ne'
      linarith only [haW,hm,hu,hB,congrArg (fun x => x*L) eF]
    have eW : ∑ T ∈ W, weight a i T * z T = ∑ T ∈ W, weight a i T * C := by
      rw [sumZ,hW]
      linarith only [haW,hm,hu,hB,congrArg (fun x => x*L) eF]
    refine ⟨eC,?_,?_,?_⟩
    · intro T hit hT
      have hp : 0 < weight a i T := by simpa [weight,hit] using hT
      exact mul_left_cancel₀ hp.ne' ((sum_eq_sum_iff_of_le Zd).mp eW T (by simp [W]))
    · intro mp
      have eY : ∑ S ∈ Y, H S = ∑ _S ∈ Y, ε := by
        rw [hY]
        apply mul_right_cancel₀ mp.ne'
        linarith only [haW,hm,hu,hB,congrArg (fun x => x*L) eF]
      exact (sum_eq_sum_iff_of_le Hz).mp eY
    · have ee : ∀ j ∈ D, B = F j := (sum_eq_sum_iff_of_le hh).mp (by
        rw [sum_const,nsmul_eq_mul]; exact eF)
      exact fun j hj k hk => (ee j hj).symm.trans (ee k hk)
  · rintro ⟨hi1,ht,hS,hf⟩ j hj
    have eW : ∑ T ∈ W, weight a i T * z T = ∑ T ∈ W, weight a i T * C := by
      apply sum_congr rfl
      intro T _
      by_cases hit : i ∈ T
      · rcases (ha.1 T).eq_or_lt with he|he
        · simp [weight,hit,← he]
        · rw [show z T = C from ht T hit he]
      · simp [weight,hit]
    have eY : (∑ S ∈ Y, H S)*M = D.card.choose r * ε * M := by
      rcases hM.eq_or_lt with h|h
      · rw [← h,mul_zero,mul_zero]
      · rw [← hY, sum_congr rfl (hS h)]
    have eF : ∑ k ∈ D, F k = D.card * val a {i,j} := by
      rw [sum_congr rfl (fun k hk => hf k hk j hj),sum_const,nsmul_eq_mul]
    rw [sumZ,hW,eF,eY,hi1] at eW
    apply le_of_mul_le_mul_left _ dp
    apply le_of_mul_le_mul_right _ hL
    linarith only [eW,hB]

theorem low_hit {ε : ℝ} {i : Fin m} {D : Finset (Fin m)} (he : 0 ≤ ε)
    (hi : i ∉ D) (low : D.card < K-1 ∨ ε=1) :
    ∃ a, feasible K ε a ∧ ∀ j ∈ D, (1:ℝ) ≤ val a {i,j} := by
  let a := fun T : Finset (Fin m) => if T = insert i D then (1:ℝ) else 0
  have hv (S : Finset (Fin m)) : val a S = if S ⊆ insert i D then 1 else 0 := by
    unfold val
    rw [sum_eq_single_of_mem (insert i D) (by simp)]
    · simp [a]
    · intro T _ ht; simp [a,ht]
  refine ⟨a,⟨fun T => ?_,fun j => ?_,fun S hS => ?_⟩,fun j hj => ?_⟩
  · unfold a; split <;> norm_num
  · rw [hv]; split <;> norm_num
  · rw [hv]
    split
    · next hs =>
        rcases low with l|l
        · have h := card_le_card hs
          rw [card_insert_of_notMem hi,hS] at h
          omega
        · exact l.ge
    · exact he
  · rw [hv]
    simp [insert_subset_iff,hj]

theorem pick_t {d r : ℕ} {ε : ℝ} (hr : 2 ≤ r) (hrd : r ≤ d)
    (he : ε ∈ Set.Ico (0:ℝ) 1) :
    ∃ t : ℕ, r-1 ≤ t ∧ t < d ∧ (t.choose r:ℝ) ≤ ε*d.choose r ∧ ε*d.choose r < (t+1).choose r := by
  let P := fun k : ℕ => ε*(d.choose r:ℝ) < k.choose r
  have pd : P d := mul_lt_of_lt_one_left (by exact_mod_cast Nat.choose_pos hrd) he.2
  have ex : ∃ k, P k := ⟨d,pd⟩
  have hn := Nat.find_spec ex
  have hd := Nat.find_min' ex pd
  have hh : r ≤ Nat.find ex := by
    by_contra! h
    unfold P at hn
    rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero] at hn
    exact hn.not_ge (mul_nonneg he.1 (by positivity))
  refine ⟨Nat.find ex - 1,by omega,by omega,not_lt.mp (Nat.find_min ex (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ Nat.find ex by omega)]

theorem low_balance {i : Fin m} {D : Finset (Fin m)} (a : Finset (Fin m) → ℝ)
    (ha : ∀ T, 0 ≤ a T) (hh : ∀ T, i ∈ T → 0 < a T → D ⊆ T) :
    ∀ j ∈ D, val a {i,j} = val a {i} := by
  intro j hj
  unfold val
  apply sum_congr rfl
  intro T _
  by_cases hit : i ∈ T
  · rcases (ha T).eq_or_lt with h|h
    · simp [← h]
    · simp [insert_subset_iff,hit,hh T hit h hj]
  · simp [insert_subset_iff,hit]

theorem local_bound (hK : 3 ≤ K) :
    ∀ ε ∈ Set.Icc (0:ℝ) 1, ∀ i : Fin m, ∀ D : Finset (Fin m), i ∉ D → D.Nonempty →
     let r := K-1
     let d := D.card
     let V := ε*Nat.choose d r
     let low := d < r ∨ ε=1
     ∃ t : ℕ, (¬low → r-1 ≤ t ∧ t < d ∧ (Nat.choose t r:ℝ) ≤ V ∧ V < Nat.choose (t+1) r) ∧
     let B := if low then (1:ℝ) else ((t:ℝ)+(V-Nat.choose t r)/Nat.choose t (r-1))/d
     IsGreatest {x : ℝ | ∃ a, feasible K ε a ∧ ∀ j ∈ D, x ≤ val a {i,j}} B ∧
     ∀ a, feasible K ε a →
     ((∀ j ∈ D, B ≤ val a {i,j}) ↔ (val a {i}=1 ∧
     (∀ T, i ∈ T → 0 < a T → (if low then D ⊆ T else (T ∩ D).card=t ∨ (T ∩ D).card=t+1)) ∧
     (¬low → (∀ S ∈ D.powersetCard r, val a (insert i S)=ε) ∧ (∀ j ∈ D, ∀ k ∈ D, val a {i,j}=val a {i,k}))))  := by
  intro ε he i D hi hD
  let r := K-1
  have hr : 2 ≤ r := by unfold r; omega
  have rk : r+1 = K := Nat.sub_add_cancel (by omega)
  have dp : 0 < (D.card:ℝ) := by exact_mod_cast card_pos.mpr hD
  dsimp only
  by_cases hl : D.card < K-1 ∨ ε=1
  · refine ⟨0,fun h => (h hl).elim,?_⟩
    simp only [hl,ite_true,not_true_eq_false,false_implies,and_true]
    have cert := fun {a : Finset (Fin m) → ℝ} (ha : feasible K ε a) =>
      dual (L := 1) (M := 0) (C := D.card) (B := 1) hi hD rk zero_lt_one le_rfl dp
        (by ring) (fun k hk => by simpa using (show (k:ℝ) ≤ D.card by exact_mod_cast hk)) ha
    refine ⟨⟨low_hit he.1 hi hl,?_⟩,?_⟩
    · rintro x ⟨a,ha,hx⟩
      exact (cert ha).1 x hx
    · intro a ha
      constructor
      · intro hh
        obtain ⟨h1,h2,_⟩ := (cert ha).2.mp hh
        refine ⟨h1,fun T ht hp => ?_⟩
        have hcard : ((T ∩ D).card:ℝ) = D.card := by simpa using h2 T ht hp
        have eq : T ∩ D = D := eq_of_subset_of_card_le inter_subset_right (by exact_mod_cast hcard.ge)
        exact (inter_eq_right.mp eq)
      · rintro ⟨h1,h2⟩ j hj
        exact le_of_eq ((low_balance a ha.1 h2 j hj).trans h1).symm
  · have hrd : r ≤ D.card := le_of_not_gt (fun h => hl (Or.inl h))
    have he1 : ε < 1 := he.2.lt_of_ne (fun h => hl (Or.inr h))
    obtain ⟨t,ht,hd,hlo,hhi⟩ := pick_t hr hrd ⟨he.1,he1⟩
    refine ⟨t,fun _ => ⟨ht,hd,hlo,hhi⟩,?_⟩
    simp only [hl,ite_false,not_false_eq_true,true_implies]
    let L := (t.choose (r-1):ℝ)
    let B := price D.card r t ε
    have lp : 0 < L := by unfold L; exact_mod_cast Nat.choose_pos ht
    have gp : 0 < gap r t t := by
      obtain ⟨hle,hiff⟩ := gap_bound hr ht 0
      have hl' := hle.lt_of_ne (mt hiff.mp (by omega))
      simpa [gap,Nat.choose_eq_zero_of_lt (show 0 < r by omega)] using hl'
    have be : D.card*B*L = gap r t t + D.card.choose r * ε * 1 := by
      change D.card * (((t:ℝ) + (ε*D.card.choose r-t.choose r)/L)/D.card) * L = _
      rw [mul_div_cancel₀ _ dp.ne',add_mul,div_mul_cancel₀ _ lp.ne']
      unfold L gap
      ring
    have cert := fun {a : Finset (Fin m) → ℝ} (ha : feasible K ε a) =>
      dual hi hD rk lp zero_le_one gp be (fun k _ => by
        rw [mul_one]; exact (gap_bound hr ht k).1) ha
    refine ⟨⟨attain hK he hi hrd ht hd hlo hhi,?_⟩,?_⟩
    · rintro x ⟨a,ha,hx⟩
      exact (cert ha).1 x hx
    · intro a ha
      constructor
      · intro hh
        obtain ⟨h1,h2,h3,h4⟩ := (cert ha).2.mp hh
        refine ⟨h1,fun T ht' hp => ?_,h3 zero_lt_one,h4⟩
        apply (gap_bound hr ht (T ∩ D).card).2.mp
        simpa only [mul_one,gap,L] using h2 T ht' hp
      · rintro ⟨h1,h2,h3,h4⟩
        apply (cert ha).2.mpr
        refine ⟨h1,fun T ht' hp => ?_,fun _ => h3,h4⟩
        rw [mul_one]
        exact (gap_bound hr ht _).2.mpr (h2 T ht' hp)

end
end PartnerCounts
