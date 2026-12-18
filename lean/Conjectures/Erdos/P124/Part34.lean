import Conjectures.Erdos.P124.Part33
-- Adapted from https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859
section EPKClassRoot
open Finset
open scoped Classical
variable {d b c i j n : ℕ} {D : Finset ℕ}

noncomputable def epkBase (d : ℕ) :=
  if h : 1 < d then Classical.choose (et_root h) else 1

noncomputable def epkPower (d : ℕ) := Nat.log (epkBase d) d

lemma epk_is_root (hd : 1 < d) : etRoot d (epkBase d) := by
  rw [epkBase,dite_eq_left hd]
  exact Classical.choose_spec (et_root hd)

lemma epk_base_ge (hd : 1 < d) : 2 ≤ epkBase d := (epk_is_root hd).1

lemma epk_pow_eq (hd : 1 < d) : epkBase d ^ epkPower d = d := by
  obtain ⟨i,hi⟩ := (epk_is_root hd).2.1
  unfold epkPower
  have he : Nat.log (epkBase d) d = i := by
    conv_lhs => arg 2; rw [← hi]
    exact Nat.log_pow (epk_base_ge hd) i
  rw [he,hi]

lemma epk_pow_pos (hd : 1 < d) : 0 < epkPower d := by
  have h := epk_pow_eq hd
  by_contra! h'
  rw [Nat.eq_zero_of_le_zero h',pow_zero] at h
  omega

lemma epk_base_le (hd : 1 < d) : epkBase d ≤ d :=
  (Nat.le_self_pow (epk_pow_pos hd).ne' _).trans_eq (epk_pow_eq hd)

lemma epk_primitive (hd : 1 < d) (he : epkBase d = c^i) : epkBase d = c := by
  have h := epk_base_ge hd
  have hi : i ≠ 0 := by intro hi;rw [hi,pow_zero] at he;omega
  have hc : 2 ≤ c := (Nat.one_lt_pow_iff hi).mp (he ▸ h)
  have : ¬2 ≤ i := fun hi' => et_root_not_power (epk_is_root hd) hc hi' he
  rwa [show i=1 by omega,pow_one] at he

lemma epk_base_sep (hd : 1 < d) (hb : 1 < b) (hi : 0 < i)
    (he : epkBase d ^ i = epkBase b ^ j) : epkBase d = epkBase b := by
  obtain ⟨c,hc,hc'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (.inl hi.ne') he
  exact (epk_primitive hd hc).trans (epk_primitive hb hc').symm

lemma epk_base_pow (hd : 1 < d) (hi : 0 < i) (he : epkBase d^i = b) :
    epkBase b = epkBase d ∧ epkPower b = i := by
  have hr := epk_base_ge hd
  have hb : 1 < b := he ▸ one_lt_pow₀ (show 1 < epkBase d from hr) hi.ne'
  have hh := epk_base_sep hd hb hi (he.trans (epk_pow_eq hb).symm)
  refine ⟨hh.symm,?_⟩
  apply (Nat.pow_right_injective (show 1 < epkBase d from hr))
  dsimp only
  rw [hh,epk_pow_eq hb,← hh,he]

lemma epk_is_power (hd : d ≤ epkMaxN) (hb : 2 ≤ b) :
    epkIsPower d b = true ↔ ∃ i : ℕ, b^i = d := by
  simp only [epkIsPower,Bool.not_eq_true',Bool.eq_false_iff,Ne,epg_nat_all,Nat.beq_eq]
  push Not
  refine ⟨fun ⟨i,_,he⟩ => ⟨i,he⟩,?_⟩
  rintro ⟨i,hi⟩
  refine ⟨i,?_,hi⟩
  by_contra! h
  have h' := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (Nat.pow_le_pow_left hb i)
  rw [hi] at h'
  exact (by decide : ¬2^9 ≤ epkMaxN) (h'.trans hd)

lemma epk_rootN_eq (hd : 3 ≤ d) (hn : d ≤ epkMaxN) : epkRootN d = epkBase d := by
  have h := (epg_nat_all _ _).mp epk_root_table (d-3) (by omega)
  rw [Nat.sub_add_cancel hd] at h
  simp only [epkRootCheck,Bool.and_eq_true,Nat.ble_eq,epg_nat_all,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨hd',_⟩,hb⟩,hle⟩,hpow⟩,hmin⟩ := h
  have hr := epk_is_root (show 1 < d by omega)
  refine le_antisymm ?_ (hr.2.2 _ hb ((epk_is_power hn hb).mp hpow))
  by_contra! hu
  have hh := hr.1
  have hlt : epkBase d < 19 := by
    by_contra! h'
    have h₂ : 2 ≤ epkPower d := by
      have h := epk_pow_pos (show 1 < d by omega)
      by_contra! h₁
      have he := epk_pow_eq (show 1 < d by omega)
      rw [show epkPower d = 1 by omega,pow_one] at he
      omega
    have h₃ := (Nat.pow_le_pow_left h' 2).trans (Nat.pow_le_pow_right (by omega) h₂)
    rw [epk_pow_eq (show 1 < d by omega)] at h₃
    exact (by decide : ¬19^2 ≤ epkMaxN) (h₃.trans hn)
  have hq := (epk_is_power hn hh).mpr hr.2.1
  specialize hmin (epkBase d) hlt
  rcases hmin with h|h
  · omega
  exact h hq

end EPKClassRoot

section EPKClassBid
open Finset
open scoped Classical
variable {d b c i j n P k : ℕ} {D E : Finset ℕ} {s : ℝ}

def epkOffer (D : Finset ℕ) (b : ℕ) (s : ℝ) :=
  (∃ d ∈ D, epkBase d = b ∧ 5 ≤ d ∧ epgFairRate d = s) ∨
    ∃ (E : Finset ℕ) (P k : ℕ), (b,E,P,k) ∈ epgSelected ∧
      (∀ e ∈ E, b^e ∈ D) ∧ (k:ℝ)/10000 = s

noncomputable def epkOffers (D : Finset ℕ) (b : ℕ) :=
  insert (0:ℝ)
    (((D.filter (fun d => epkBase d=b ∧ 5 ≤ d)).image epgFairRate) ∪
      ((epgSelected.filter (fun r => r.1=b ∧ ∀ e ∈ r.2.1, b^e ∈ D)).image
        (fun r => (r.2.2.2:ℝ)/10000)))

lemma epk_offers_mem : s ∈ epkOffers D b ↔ s=0 ∨ epkOffer D b s := by
  simp only [epkOffers,mem_insert,mem_union,mem_image,mem_filter,epkOffer,
    Prod.exists,and_assoc]
  simp only [and_left_comm,and_assoc]
  grind

lemma epk_offers_nonempty (D : Finset ℕ) (b : ℕ) : (epkOffers D b).Nonempty :=
  ⟨0,epk_offers_mem.mpr (.inl rfl)⟩

noncomputable def epkPrice (D : Finset ℕ) (b : ℕ) :=
  (epkOffers D b).max' (epk_offers_nonempty D b)

lemma epk_price_nn (D : Finset ℕ) (b : ℕ) : 0 ≤ epkPrice D b :=
  le_max' _ _ (epk_offers_mem.mpr (.inl rfl))

lemma epk_price_max (h : epkOffer D b s) : s ≤ epkPrice D b :=
  le_max' _ _ (epk_offers_mem.mpr (.inr h))

lemma epk_price_big (h : d ∈ D) (hd : 5 ≤ d) :
    epgFairRate d ≤ epkPrice D (epkBase d) :=
  epk_price_max (.inl ⟨d,h,rfl,hd,rfl⟩)

lemma epk_price_row (hr : (b,E,P,k) ∈ epgSelected) (h : ∀ e ∈ E, b^e ∈ D) :
    (k:ℝ)/10000 ≤ epkPrice D b :=
  epk_price_max (.inr ⟨E,P,k,hr,h,rfl⟩)

lemma epk_price_pos (hd : ∀ d ∈ D, 3 ≤ d) (hb : b ∈ D.image epkBase) :
    0 < epkPrice D b := by
  obtain ⟨d,hh,rfl⟩ := mem_image.mp hb
  have h := hd d hh
  by_cases h5 : 5 ≤ d
  · have hl := Real.log_pos (show (1:ℝ) < d by exact_mod_cast (show 1 < d by omega))
    exact (show 0 < 0.6*Real.log 2/Real.log d from
      div_pos (mul_pos (by norm_num) (Real.log_pos one_lt_two)) hl).trans_le
        ((epg_single_ge h5).trans (epk_price_big hh h5))
  have hr := epk_rootN_eq h (show d ≤ epkMaxN by unfold epkMaxN;omega)
  rw [← hr]
  interval_cases d
  · have he : (3,{1},1,3941) ∈ epgSelected := by decide
    rw [show epkRootN 3=3 by decide]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<3941/10000) (by
      simpa using epk_price_row he (D:=D) (by simpa using hh))
  · have he : (2,{2},2,3341) ∈ epgSelected := by decide
    rw [show epkRootN 4=2 by decide]
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<3341/10000) (by
      simpa using epk_price_row he (D:=D) (by simpa using hh))

lemma epk_price_offer (hd : ∀ d ∈ D, 3 ≤ d) (hb : b ∈ D.image epkBase) :
    epkOffer D b (epkPrice D b) :=
  (epk_offers_mem.mp (max'_mem _ (epk_offers_nonempty D b))).resolve_left
    (epk_price_pos hd hb).ne'

lemma epk_selected_periods :
    ∀ r ∈ epgSelected, 0 < r.2.2.1 ∧ r.2.2.1 ∣ 840 ∧
      ∀ e ∈ r.2.1, 0 < e ∧ e ∣ r.2.2.1 := by
  decide +kernel

end EPKClassBid

section EPKClassScores
open Finset
open scoped Classical
variable {d b c i j n P k : ℕ} {D E : Finset ℕ} {s : ℝ} {A : List ℕ}

lemma epk_basic_score (hd : d ≤ epkMaxN) (h : 5 ≤ d) :
    (epkBasicN d:ℝ) ≤ 1000*epgFairRate d := by
  have hc := (epg_nat_all _ _).mp epk_basic_table d (by omega)
  rw [epkBasicCheck,ite_eq_left h,Nat.ble_eq] at hc
  have hp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have he : (0:ℝ)<epkSingleN d := by unfold epkSingleN;split <;> norm_num
  have hl := Real.log_le_log (by positivity)
    (show (d:ℝ)^epkBasicN d * 50^1000 ≤ (epkSingleN d:ℝ)^1000 by exact_mod_cast hc)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at hl
  have heq : epgFairRate d = Real.log ((epkSingleN d:ℝ)/50) / Real.log d := by
    unfold epgFairRate epkSingleN
    split <;> norm_num
  rw [heq,Real.log_div he.ne' (by norm_num),← mul_div_assoc,le_div_iff₀ (Real.log_pos hp)]
  push_cast at hl
  linarith

lemma epk_one_score (hd : 3 ≤ d) (hn : d ≤ epkMaxN) (hd' : d ∈ D) (b : ℕ) :
    (epkOneValue b d:ℝ) ≤ 10000*epkPrice D b := by
  have hz : (0:ℝ) ≤ 10000*epkPrice D b := mul_nonneg (by norm_num) (epk_price_nn _ _)
  rw [epkOneValue,epk_rootN_eq hd hn]
  split
  · rename_i he
    by_cases h : 5 ≤ d
    · have hp := epk_price_big hd' h
      rw [he] at hp
      push_cast
      linarith [epk_basic_score hn h]
    · have hh := (epg_nat_all _ _).mp epk_basic_table d (by omega)
      rw [epkBasicCheck,ite_eq_right h,Nat.beq_eq] at hh
      simpa only [hh,mul_zero,Nat.cast_zero] using hz
  · simpa only [Nat.cast_zero] using hz

lemma epk_rows (b : ℕ) :
    ∀ r ∈ epkRows b, (b,r.1.toFinset,r.2.1,r.2.2) ∈ epgSelected := by
  unfold epkRows
  split_ifs with h₁ h₂ h₃ h₄
  · subst b;decide +kernel
  · subst b;decide +kernel
  · subst b;decide +kernel
  · subst b;decide +kernel
  · simp

lemma epk_row_score (hA : ∀ d ∈ A, d ∈ D) {r : epkRow} (hr : r ∈ epkRows b) :
    (epkRowValue A b r:ℝ) ≤ 10000*epkPrice D b := by
  unfold epkRowValue
  split
  · rename_i h
    have hh := epk_price_row (epk_rows b r hr) (D:=D) (by
      intro e he
      exact hA _ (List.contains_iff_mem.mp ((List.all_eq_true.mp h) e (List.mem_toFinset.mp he))))
    linarith
  · rw [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (epk_price_nn _ _)

lemma epk_peak_le {α : Type} (L : List α) (f : α → ℕ) (hs : 0 ≤ s)
    (h : ∀ a ∈ L, (f a:ℝ) ≤ s) : (epkPeak f L:ℝ) ≤ s := by
  induction L with
  | nil => simpa [epkPeak] using hs
  | cons a L ih =>
    rw [epkPeak,Nat.cast_max]
    exact max_le (h a (by simp)) (ih (fun u hu => h u (by simp [hu])))

lemma epk_score_le (hA : ∀ d ∈ A, d ∈ D ∧ 3 ≤ d ∧ d ≤ epkMaxN) (b : ℕ) :
    (epkScore A b:ℝ) ≤ 10000*epkPrice D b := by
  have hz : (0:ℝ) ≤ 10000*epkPrice D b := mul_nonneg (by norm_num) (epk_price_nn _ _)
  rw [epkScore,Nat.cast_max]
  exact max_le (epk_peak_le _ _ hz (fun d hd =>
    epk_one_score (hA d hd).2.1 (hA d hd).2.2 (hA d hd).1 _))
    (epk_peak_le _ _ hz (fun _ hr => epk_row_score (fun d hd => (hA d hd).1) hr))

end EPKClassScores

section EPKClassPrefix
open Finset
open scoped Classical
variable {d b c i j n P k : ℕ} {D E : Finset ℕ} {s : ℝ} {A : List ℕ}

def epkStatus (D : Finset ℕ) (A : List ℕ) (n : ℕ) :=
  A.Nodup ∧ ∀ d, d ∈ A ↔ d ∈ D ∧ d < n

def epkOld (A : List ℕ) := (2::3::epkSeen A).toFinset
noncomputable def epkFresh (D : Finset ℕ) (A : List ℕ) := (D.image epkBase) \ epkOld A

lemma epk_tally (hA : A.Nodup) (f : ℕ → ℕ) :
    epkTally f A = ∑ a ∈ A.toFinset, f a := by
  induction A with
  | nil => simp [epkTally]
  | cons a A ih =>
    rw [List.nodup_cons] at hA
    rw [epkTally,List.toFinset_cons,sum_insert (by simpa using hA.1),ih hA.2]

lemma epk_tally_real (hA : A.Nodup) (f : ℕ → ℕ) :
    (epkTally f A:ℝ) = ∑ a ∈ A.toFinset, (f a:ℝ) := by
  rw [epk_tally hA,Nat.cast_sum]

lemma epk_old_mem : b ∈ epkOld A ↔ b=2 ∨ b=3 ∨ b ∈ (epkSeen A).toFinset := by
  simp [epkOld]

lemma epk_status_range (hd : ∀ d ∈ D, 3 ≤ d) (hn : n ≤ epkMaxN) (ha : epkStatus D A n) :
    ∀ d ∈ A, d ∈ D ∧ 3 ≤ d ∧ d ≤ epkMaxN := by
  intro d h
  obtain ⟨hd',h'⟩ := (ha.2 d).mp h
  exact ⟨hd',hd d hd',h'.le.trans hn⟩

lemma epk_seen_mem (hd : ∀ d ∈ D, 3 ≤ d) (hn : n ≤ epkMaxN) (ha : epkStatus D A n) :
    b ∈ (epkSeen A).toFinset ↔ ∃ d ∈ A, epkBase d = b := by
  simp only [epkSeen,List.mem_toFinset,List.mem_dedup,List.mem_map]
  apply exists_congr
  intro d
  apply and_congr_right
  intro hh
  obtain ⟨_,hl,hu⟩ := epk_status_range hd hn ha d hh
  rw [epk_rootN_eq hl hu]

lemma epk_seen_le (hd : ∀ d ∈ D, 3 ≤ d) (hn : n ≤ epkMaxN) (ha : epkStatus D A n) :
    (epkSeen A).toFinset ⊆ D.image epkBase := by
  intro b hb
  obtain ⟨d,h,rfl⟩ := (epk_seen_mem hd hn ha).mp hb
  exact mem_image_of_mem _ ((ha.2 d).mp h).1

lemma epk_old_lb (hd : ∀ d ∈ D, 3 ≤ d) (hn : n ≤ epkMaxN) (ha : epkStatus D A n)
    (hb : b ∈ epkOld A) : 2 ≤ b := by
  rcases epk_old_mem.mp hb with rfl|rfl|hb
  · exact le_rfl
  · decide
  obtain ⟨d,h,rfl⟩ := (epk_seen_mem hd hn ha).mp hb
  exact epk_base_ge (by have := (epk_status_range hd hn ha d h).2.1;omega)

lemma epk_total_le (hd : ∀ d ∈ D, 3 ≤ d) (hn : n ≤ epkMaxN) (ha : epkStatus D A n) :
    (epkTotal A:ℝ) ≤ 10000*∑ b ∈ (epkSeen A).toFinset, epkPrice D b := by
  have hh : (epkSeen A).Nodup := List.nodup_dedup _
  rw [epkTotal,epk_tally_real hh,mul_sum]
  exact sum_le_sum (fun b _ => epk_score_le (epk_status_range hd hn ha) b)

lemma epk_residue (hd : ∀ d ∈ D, 3 ≤ d) (hn : n ≤ epkMaxN) (ha : epkStatus D A n)
    (h : ∑ b ∈ D.image epkBase, epkPrice D b < 1) :
    (epkTotal A:ℝ) + 10000*(∑ b ∈ epkFresh D A, epkPrice D b) < 10000 := by
  have hs : Disjoint (epkSeen A).toFinset (epkFresh D A) := by
    refine disjoint_left.mpr ?_
    intro b hb hf
    exact (mem_sdiff.mp hf).2 (epk_old_mem.mpr (.inr (.inr hb)))
  have he : (epkSeen A).toFinset ∪ epkFresh D A ⊆ D.image epkBase :=
    union_subset (epk_seen_le hd hn ha) sdiff_subset
  have hc := sum_le_sum_of_subset_of_nonneg (f:=epkPrice D) he (fun b _ _ => epk_price_nn _ _)
  rw [sum_union hs] at hc
  linarith only [h,hc,epk_total_le hd hn ha]

lemma epk_status_start (hd : ∀ d ∈ D, 3 ≤ d) : epkStatus D [] 3 := by
  refine ⟨List.nodup_nil,fun d => ?_⟩
  simp only [List.not_mem_nil,false_iff,not_and,not_lt]
  exact hd d

lemma epk_status_skip (ha : epkStatus D A n) (h : n ∉ D) : epkStatus D A (n+1) := by
  refine ⟨ha.1,fun d => ?_⟩
  rw [ha.2 d]
  apply and_congr_right
  intro hd
  have h' : d ≠ n := by rintro rfl;contradiction
  omega

lemma epk_status_take (ha : epkStatus D A n) (h : n ∈ D) : epkStatus D (n::A) (n+1) := by
  refine ⟨List.nodup_cons.mpr ⟨fun h => (lt_irrefl n) ((ha.2 n).mp h).2,ha.1⟩,fun d => ?_⟩
  rw [List.mem_cons,ha.2 d]
  constructor
  · rintro (rfl|⟨hd,h'⟩)
    · exact ⟨h,lt_add_one _⟩
    exact ⟨hd,by omega⟩
  rintro ⟨hd,h'⟩
  exact or_iff_not_imp_left.mpr fun hne => ⟨hd,by omega⟩

end EPKClassPrefix

section EPKClassCap
open Finset
open scoped Classical
variable {d b c i j n P k a : ℕ} {D E : Finset ℕ} {s : ℝ} {A : List ℕ}

noncomputable def epkMass (D : Finset ℕ) := ∑ d ∈ D, ((d:ℝ)-1)⁻¹

lemma epk_mass_one (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) : 1 ≤ epkMass D := by
  have he := (Rat.cast_le (K:=ℝ)).mpr hs
  simpa [epkMass] using he

lemma epk_same_sep (hd : 1 < d) (hb : 1 < b) (he : epkBase d = epkBase b)
    (h : d < b) : epkBase d*d ≤ b := by
  have hx : epkBase d^epkPower b = b := by rw [he,epk_pow_eq hb]
  have hr := epk_base_ge hd
  have hp := (Nat.pow_lt_pow_iff_right hr).mp
    (show epkBase d^epkPower d < epkBase d^epkPower b by rw [epk_pow_eq hd,hx];exact h)
  exact (le_of_eq (by rw [pow_succ',epk_pow_eq hd] : epkBase d*d = epkBase d^(epkPower d+1))).trans
    ((Nat.pow_le_pow_right (by omega) hp).trans_eq hx)

lemma epk_cap_mass (hc : 2 ≤ c) (ha : 2 ≤ a) (h : ∀ d ∈ D, a ≤ d ∧ epkBase d = b)
    (hb : c ≤ b) :
    epkMass D ≤ c/(((c:ℝ)-1)*((a:ℝ)-1)) := by
  have he := et_cap_sum (n:=0) D hc ha (fun d hd => (h d hd).1) (by
    intro d hd e he hde
    obtain ⟨hl,hu⟩ := h d hd
    obtain ⟨hl',hu'⟩ := h e he
    rw [← hu] at hb
    exact (Nat.mul_le_mul_right d hb).trans
      (epk_same_sep (by omega) (by omega) (hu.trans hu'.symm) hde))
  have hr := (Rat.cast_le (K:=ℝ)).mpr he
  simpa [epkMass,etWeight,etCap] using hr

lemma epk_first_ge (n i : ℕ) (hb : 2 ≤ b) (ha : 2 ≤ a) :
    2 ≤ epkFirst n b a i := by
  induction i generalizing a with
  | zero => exact ha
  | succ i ih =>
    rw [epkFirst]
    split
    · exact ha
    exact ih (ha.trans (Nat.le_mul_of_pos_left _ (by omega)))

lemma epk_first_le (i : ℕ) (hh : n ≤ d) (hb : 2 ≤ b)
    (hd : b^j = d) (h : a ≤ j) :
    epkFirst n b (b^a) i ≤ d := by
  induction i generalizing a with
  | zero => exact (Nat.pow_le_pow_right (by omega) h).trans_eq hd
  | succ i ih =>
    rw [epkFirst]
    split
    · exact (Nat.pow_le_pow_right (by omega) h).trans_eq hd
    rename_i h'
    have h₁ : a < j := lt_of_le_of_ne h (by rintro rfl;omega)
    rw [← pow_succ']
    exact ih h₁

lemma epk_div_ceil (a : ℕ) (hb : 0 < b) : a/(b:ℝ) ≤ ((↑(a/b):ℝ)+1) := by
  rw [div_le_iff₀' (by positivity)]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

lemma epk_cap_known (hb : 2 ≤ b)
    (h : ∀ d ∈ E, 3 ≤ d ∧ n ≤ d ∧ epkBase d=b) :
    (epkR:ℝ)*epkMass E ≤ epkCap n b := by
  let a := epkFirst n b b 9
  have ha : 2 ≤ a := epk_first_ge n 9 hb hb
  have hs : ∀ d ∈ E, a ≤ d ∧ epkBase d=b := by
    intro d hd
    obtain ⟨hd',hn,he⟩ := h d hd
    have hh := epk_pow_eq (show 1 < d by omega)
    rw [he] at hh
    exact ⟨by simpa only [pow_one] using (epk_first_le 9 hn hb hh
      (show 1 ≤ epkPower d from epk_pow_pos (by omega))),he⟩
  apply (mul_le_mul_of_nonneg_left (epk_cap_mass hb ha hs le_rfl) (Nat.cast_nonneg epkR)).trans
  have hh := epk_div_ceil (epkR*b) (show 0 < (a-1)*(b-1) from Nat.mul_pos (by omega) (by omega))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (show 1 ≤ a by omega),
    Nat.cast_sub (show 1 ≤ b by omega),Nat.cast_one] at hh
  rw [← mul_div_assoc,mul_comm ((b:ℝ)-1),epkCap,Nat.cast_add,Nat.cast_one]
  exact hh

end EPKClassCap

section EPKClassRatio
open Finset
open scoped Classical
variable {d b c i j n P k a : ℕ} {D E : Finset ℕ} {s : ℝ} {A : List ℕ}

noncomputable def epkFactor (n : ℕ) := 25*epkCeil n/(12*((n:ℝ)-1))

lemma epk_factor_nn (hn : 3 ≤ n) : 0 ≤ epkFactor n := by
  have hh : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact div_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr hh))

lemma epk_log_ceiling (hn : n ≤ epkMaxN) : n ≤ 2^epkCeil n := by
  unfold epkMaxN at hn
  unfold epkCeil
  split_ifs <;> omega

lemma epk_log_mono {x y : ℝ} (hx : 1 < x) (h : x ≤ y) :
    (x-1)*Real.log y ≤ (y-1)*Real.log x := by
  have hp := zero_lt_one.trans hx
  have hp' := hp.trans_le h
  have hu := Real.log_le_sub_one_of_pos (div_pos hp' hp)
  rw [Real.log_div hp'.ne' hp.ne'] at hu
  have hl := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hp)
  rw [Real.log_div one_ne_zero hp.ne',Real.log_one] at hl
  have h₁ : (x-1)/x ≤ Real.log x := by
    rw [sub_div,div_self hp.ne']
    linarith
  have h₂ : Real.log y - Real.log x ≤ (y-x)/x := by
    rw [sub_div,div_self hp.ne']
    exact hu
  have he := (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx.le)).trans
    ((le_of_eq (show (x-1)*((y-x)/x) = ((x-1)/x)*(y-x) by ring)).trans
      (mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h)))
  linarith

lemma epk_log_factor (h₀ : 3 ≤ n) (hn : n ≤ epkMaxN) (hd : n ≤ d) :
    5/(4*((d:ℝ)-1)) ≤ epkFactor n*(0.6*Real.log 2/Real.log d) := by
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have he : (n:ℝ) ≤ d := by exact_mod_cast hd
  have h' := hp.trans_le he
  have hh := Real.log_le_log (zero_lt_one.trans hp)
    (show (n:ℝ) ≤ 2^epkCeil n by exact_mod_cast epk_log_ceiling hn)
  rw [Real.log_pow] at hh
  have hs := (epk_log_mono hp he).trans (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h'.le))
  have hl := Real.log_pos h'
  have hu := sub_pos.mpr hp
  have hv := sub_pos.mpr h'
  unfold epkFactor
  field_simp
  linarith

lemma epk_fresh_base (hd : ∀ d ∈ D, 3 ≤ d) (hb : b ∈ epkFresh D A) :
    5 ≤ b := by
  obtain ⟨hb',hn⟩ := mem_sdiff.mp hb
  obtain ⟨d,h,rfl⟩ := mem_image.mp hb'
  have hr := epk_is_root (show 1 < d by have := hd d h;omega)
  have h₀ := hr.1
  have h1 : epkBase d ≠ 4 := fun e => et_root_not_power hr (by decide : 2 ≤ 2)
    (by decide : 2 ≤ 2) e
  rw [epk_old_mem] at hn
  omega

lemma epk_cap_fresh (h₀ : 3 ≤ n) (hn : n ≤ epkMaxN)
    (hd : ∀ d ∈ D, 3 ≤ d) (hb : b ∈ epkFresh D A)
    (h : ∀ d ∈ E, d ∈ D ∧ n ≤ d ∧ epkBase d=b) :
    epkMass E ≤ epkFactor n * epkPrice D b := by
  by_cases hE : E.Nonempty
  · let d := E.min' hE
    have hh := E.min'_mem hE
    obtain ⟨hD,h₁,hb'⟩ := h d hh
    have h5 := epk_fresh_base hd hb
    have h5' : 5 ≤ d :=
      (h5.trans_eq hb'.symm).trans (epk_base_le (by omega))
    have he := epk_cap_mass (by decide : 2 ≤ 5) (show 2 ≤ d by omega)
      (D:=E) (fun d' hd' => ⟨E.min'_le _ hd',(h d' hd').2.2⟩) h5
    have hm : epkMass E ≤ 5/(4*((d:ℝ)-1)) := by norm_num at he;exact he
    have hp := (epg_single_ge h5').trans (epk_price_big hD h5')
    rw [hb'] at hp
    exact hm.trans ((epk_log_factor h₀ hn h₁).trans (mul_le_mul_of_nonneg_left hp (epk_factor_nn h₀)))
  · rw [not_nonempty_iff_eq_empty.mp hE,epkMass,sum_empty]
    exact mul_nonneg (epk_factor_nn h₀) (epk_price_nn _ _)

end EPKClassRatio

section EPKClassMass
open Finset
open scoped Classical
variable {d b c i j n P k a : ℕ} {D E : Finset ℕ} {s : ℝ} {A : List ℕ}

lemma epk_prefix_mass (hd : ∀ d ∈ D, 3 ≤ d) (ha : epkStatus D A n) :
    (epkR:ℝ)*epkMass (D.filter (· < n)) ≤ epkPrefix A := by
  have he : A.toFinset = D.filter (· < n) := by
    ext d
    rw [List.mem_toFinset,mem_filter,ha.2 d]
  rw [epkPrefix,epk_tally_real ha.1,he,epkMass,mul_sum]
  apply sum_le_sum
  intro d h
  have hh := hd d (mem_filter.mp h).1
  have hu := epk_div_ceil epkR (show 0<d-1 by omega)
  rw [Nat.cast_sub (show 1≤d by omega),Nat.cast_one,div_eq_mul_inv] at hu
  rw [Nat.cast_add,Nat.cast_one]
  exact hu

lemma epk_suffix_mass (h₀ : 3 ≤ n) (hn : n ≤ epkMaxN) (hd : ∀ d ∈ D, 3 ≤ d)
    (ha : epkStatus D A n) :
    (epkR:ℝ)*epkMass (D.filter (fun d => ¬d<n)) ≤ epkTail A n +
      (epkR:ℝ)*epkFactor n*(∑ b ∈ epkFresh D A,epkPrice D b) := by
  let E := D.filter (fun d => ¬d<n)
  have he : ∀ d ∈ E, epkBase d ∈ epkOld A ∪ epkFresh D A := by
    intro d h
    rw [epkFresh,union_sdiff_self_eq_union]
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mp h).1)
  have hs : Disjoint (epkOld A) (epkFresh D A) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  rw [epkMass,← sum_fiberwise_of_maps_to he, sum_union hs,mul_add,
    epkTail,epk_tally_real (List.nodup_dedup _),List.toFinset_dedup,
    mul_sum,mul_sum,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro b hb
    apply epk_cap_known (epk_old_lb hd hn ha hb)
    intro d hh
    obtain ⟨h,h'⟩ := mem_filter.mp hh
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨hd d h₁,not_lt.mp h₂,h'⟩
  apply sum_le_sum
  intro b hb
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply epk_cap_fresh h₀ hn hd hb
  intro d h
  obtain ⟨h,h'⟩ := mem_filter.mp h
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact ⟨h₁,not_lt.mp h₂,h'⟩

lemma epk_global_mass (h₀ : 3 ≤ n) (hn : n ≤ epkMaxN) (hd : ∀ d ∈ D, 3 ≤ d)
    (ha : epkStatus D A n) :
    (epkR:ℝ)*epkMass D ≤ (epkPrefix A:ℝ) + epkTail A n +
      (epkR:ℝ)*epkFactor n*(∑ b ∈ epkFresh D A,epkPrice D b) := by
  rw [epkMass,← sum_filter_add_sum_filter_not D (· < n),mul_add,add_assoc]
  exact add_le_add (epk_prefix_mass hd ha) (epk_suffix_mass h₀ hn hd ha)

end EPKClassMass

section EPKClassClose
open Finset
open scoped Classical
variable {d b c i j n P k a : ℕ} {D E : Finset ℕ} {s : ℝ} {A : List ℕ}

lemma epk_num_check (h₀ : 3 ≤ n) {v T : ℕ} (h : v ≤ 10000)
    (hh : (epkR:ℝ) ≤ T + (epkR:ℝ)*epkFactor n*((10000-(v:ℝ))/10000)) :
    epkR*(12*(n-1)*10000) ≤ T*(12*(n-1)*10000) + epkR*25*epkCeil n*(10000-v) := by
  have hp : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have he : (epkR:ℝ)*(12*((↑(n-1):ℝ))*10000) ≤
      T*(12*((↑(n-1):ℝ))*10000) + (epkR:ℝ)*25*epkCeil n*(↑(10000-v):ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_sub h,Nat.cast_one]
    norm_num only [Nat.cast_ofNat]
    have hn := sub_pos.mpr hp
    unfold epkFactor at hh
    field_simp at hh
    linarith only [hh]
  exact_mod_cast he

lemma epk_skip_sound (h₀ : 3 ≤ n) (hn : n ≤ epkMaxN) (hd : ∀ d ∈ D, 3 ≤ d)
    (ha : epkStatus D A n) (hm : 1 ≤ epkMass D)
    (hp : ∑ b ∈ D.image epkBase,epkPrice D b < 1)
    (h : epkSkip A n = true) :
    3∈D ∧ 4∈D ∧ (6∈D ∨ 7∈D) := by
  have hr := epk_residue hd hn ha hp
  have hf : 0 ≤ ∑ b ∈ epkFresh D A,epkPrice D b := sum_nonneg fun b _ => epk_price_nn _ _
  have hv : epkTotal A < 10000 := by
    exact_mod_cast (show (epkTotal A:ℝ) < 10000 by linarith only [hr,hf])
  simp only [epkSkip,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    Nat.ble_eq] at h
  rcases h with ((h|⟨⟨h3,h4⟩,h6⟩)|h)
  · exact False.elim (hv.not_ge h)
  · exact ⟨((ha.2 3).mp h3).1,((ha.2 4).mp h4).1,
      h6.imp (fun h => ((ha.2 6).mp h).1) (fun h => ((ha.2 7).mp h).1)⟩
  have hs : (∑ b ∈ epkFresh D A,epkPrice D b) ≤ (10000-(epkTotal A:ℝ))/10000 := by
    linarith only [hr]
  have hu := (show (epkR:ℝ) ≤ (epkR:ℝ)*epkMass D by
    simpa using mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg epkR)).trans
      (epk_global_mass h₀ hn hd ha)
  have he := hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (Nat.cast_nonneg epkR) (epk_factor_nn h₀))))
  rw [← Nat.cast_add] at he
  exact False.elim ((Nat.not_lt.mpr (epk_num_check h₀ hv.le he)) h)

end EPKClassClose

section EPKClassResult
open Finset
open scoped Classical
variable {n : ℕ} {D : Finset ℕ} {A : List ℕ}

lemma epk_search_sound (i : ℕ) (h₀ : 3 ≤ n) (hn : n+i ≤ epkMaxN)
    (hd : ∀ d ∈ D, 3 ≤ d) (ha : epkStatus D A n) (hm : 1 ≤ epkMass D)
    (hp : ∑ b ∈ D.image epkBase,epkPrice D b < 1)
    (h : epkSearch A n i = true) :
    3∈D ∧ 4∈D ∧ (6∈D ∨ 7∈D) := by
  induction i generalizing A n with
  | zero =>
    rw [epkSearch] at h
    exact epk_skip_sound h₀ hn hd ha hm hp h
  | succ i ih =>
    rw [epkSearch,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with h|⟨h,h'⟩
    · exact epk_skip_sound h₀ (by omega) hd ha hm hp h
    by_cases hD : n∈D
    · exact ih (by omega) (by omega) (epk_status_take ha hD) h'
    exact ih (by omega) (by omega) (epk_status_skip ha hD) h

lemma epk_dichotomy (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    1 ≤ ∑ b ∈ D.image epkBase,epkPrice D b ∨
    (3∈D ∧ 4∈D ∧ (6∈D ∨ 7∈D)) := by
  apply or_iff_not_imp_left.mpr
  intro hp
  exact epk_search_sound _ le_rfl (by decide : 3+(epkMaxN-3) ≤ epkMaxN) hd
    (epk_status_start hd) (epk_mass_one hs) (lt_of_not_ge hp) epk_search_all

end EPKClassResult

section EPKClassLaw
open Finset
open scoped Classical
variable {A B S : Finset epLabel} {μ ν : epgWeight} {q b : ℕ} {F G : ℝ → ℝ}

def epkProb (A : Finset epLabel) (μ : epgWeight) :=
  (∑ U ∈ A.powerset, μ U) = 1 ∧
  (∀ U ⊆ A, 0 < μ U) ∧ (∀ U ⊆ A, μ U = μ (A \ U))

noncomputable def epkPush (A : Finset epLabel) (μ : epgWeight) (i : ℕ) :=
  ∑ U ∈ A.powerset with epWeight U = i, μ U

noncomputable def epkChar (A : Finset epLabel) (μ : epgWeight) (x : ℝ) :=
  ∑ U ∈ A.powerset, (μ U:ℂ) * epfUnit (epWeight U*x)

def epkPlan (A : Finset epLabel) (F : ℝ → ℝ) :=
  ∃ μ : epgWeight, epkProb A μ ∧ ∀ x, ‖epkChar A μ x‖ ≤ F x

lemma epk_char_push (h : epWeight A < b) (μ : epgWeight) (x : ℝ) :
    epfRay b (epkPush A μ) x = epkChar A μ x := by
  have he : ∀ U ∈ A.powerset, epWeight U ∈ range b := by
    intro U hU
    exact mem_range.mpr (lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
      (mem_powerset.mp hU) (fun _ _ _ => Nat.zero_le _)) h)
  rw [epf_ray_sum,epkChar,← sum_fiberwise_of_maps_to he]
  apply sum_congr rfl
  intro i hi
  rw [epkPush,Complex.ofReal_sum,sum_mul]
  exact sum_congr rfl fun U hU => by rw [(mem_filter.mp hU).2]

lemma epk_prob_uniform (A : Finset epLabel) :
    epkProb A (fun _ => (A.powerset.card:ℝ)⁻¹) := by
  have hp : (0:ℝ) < A.powerset.card := by
    rw [card_powerset]
    positivity
  exact ⟨by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne'],
    fun _ _ => inv_pos.mpr hp,fun _ _ => rfl⟩

lemma epk_char_norm (h : epkProb A μ) (x : ℝ) : ‖epkChar A μ x‖ ≤ 1 := by
  unfold epkChar
  apply (norm_sum_le _ _).trans
  refine le_trans (sum_le_sum ?_) h.1.le
  intro U hU
  rw [norm_mul,epf_unit_abs,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (h.2.1 U (mem_powerset.mp hU))]

lemma epk_plan_unit (A : Finset epLabel) : epkPlan A (fun _ => 1) :=
  ⟨_,epk_prob_uniform A,epk_char_norm (epk_prob_uniform A)⟩

lemma epk_plan_nn (h : epkPlan A F) (x : ℝ) : 0 ≤ F x := by
  obtain ⟨μ,_,hμ⟩ := h
  exact (norm_nonneg _).trans (hμ x)

lemma epk_plan_eq (h : epkPlan A F) (he : ∀ x, F x = G x) : epkPlan A G :=
  (funext he : F = G) ▸ h

lemma epk_weight_build (M : epqBase) (Q : ℕ → (ℕ → ℝ) → Prop)
    (h : ∀ b ∈ M.B, ∃ μ, epkProb (M.labels b) μ ∧ Q b (epkPush (M.labels b) μ)) :
    ∃ W : epqWeight M, ∀ b ∈ M.B, Q b (W.p b) := by
  have hall : ∀ b, ∃ μ, epkProb (M.labels b) μ ∧
      (b ∈ M.B → Q b (epkPush (M.labels b) μ)) := by
    intro b
    by_cases hb : b ∈ M.B
    · obtain ⟨μ,hμ,hQ⟩ := h b hb
      exact ⟨μ,hμ,fun _ => hQ⟩
    exact ⟨_,epk_prob_uniform _,fun h => False.elim (hb h)⟩
  choose μ hμ hQ using hall
  have hp : ∀ b, 0 < μ b ∅ := fun b => (hμ b).2.1 ∅ (empty_subset _)
  let W : epqWeight M :=
    { r := fun b U => μ b U / μ b ∅
      empty := fun b => div_self (hp b).ne'
      pos := fun b U hU => div_pos ((hμ b).2.1 _ hU) (hp b)
      symm := fun b U hU => congrArg (· / μ b ∅) ((hμ b).2.2 _ hU) }
  refine ⟨W,fun b hb => ?_⟩
  have he : W.p b = epkPush (M.labels b) (μ b) := by
    funext x
    simp only [W,epqWeight.p,epqWeight.digit,epqWeight.Z,epkPush,← sum_div,
      (hμ b).1,div_div_div_cancel_right₀ (hp b).ne',div_one]
  rw [he]
  exact hQ b hb

end EPKClassLaw

section EPKClassProduct
open Finset
open scoped Classical
variable {A B S : Finset epLabel} {μ ν : epgWeight} {q b : ℕ} {F G : ℝ → ℝ}

lemma epk_left_union {U V : Finset epLabel} (hu : U⊆A) (hv : V⊆B)
    (h : Disjoint A B) : (U ∪ V) ∩ A = U := by
  rw [union_inter_distrib_right,inter_eq_left.mpr hu,disjoint_iff_inter_eq_empty.mp
      (h.symm.mono_left hv),union_empty]

lemma epk_right_union {U V : Finset epLabel} (hu : U⊆A) (hv : V⊆B)
    (h : Disjoint A B) : (U ∪ V) ∩ B = V := by
  rw [union_comm,epk_left_union hv hu h.symm]

lemma epk_product_sums {R : Type} [NonUnitalNonAssocSemiring R]
    (h : Disjoint A B) {f g p : Finset epLabel → R}
    (hp : ∀ U ⊆ A, ∀ V ⊆ B, p (U ∪ V) = f U * g V) :
    (∑ T ∈ (A ∪ B).powerset,p T) = (∑ U ∈ A.powerset,f U)*(∑ V ∈ B.powerset,g V) := by
  rw [sum_mul_sum,← sum_product' (f:=fun U V => f U * g V)]
  symm
  apply sum_nbij' (fun z => z.1 ∪ z.2) (fun T => (T ∩ A,T ∩ B))
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hu) (mem_powerset.mp hv))
  · exact fun _ _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact Prod.ext (epk_left_union (mem_powerset.mp hu) (mem_powerset.mp hv) h)
      (epk_right_union (mem_powerset.mp hu) (mem_powerset.mp hv) h)
  · intro T hT
    exact (inter_union_distrib_left T A B).symm.trans (inter_eq_left.mpr (mem_powerset.mp hT))
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_product.mp hz
    exact (hp _ (mem_powerset.mp hu) _ (mem_powerset.mp hv)).symm

lemma epk_plan_product (h : Disjoint A B) (hf : epkPlan A F) (hg : epkPlan B G) :
    epkPlan (A ∪ B) (fun x => F x * G x) := by
  obtain ⟨μ,hμ,hf⟩ := hf
  obtain ⟨ν,hν,hg⟩ := hg
  let p := fun U => μ (U ∩ A)*ν (U ∩ B)
  have he : ∀ U ⊆ A, ∀ V ⊆ B, p (U ∪ V) = μ U * ν V := by
    intro U hu V hv
    simp only [p,epk_left_union hu hv h,epk_right_union hu hv h]
  refine ⟨p,⟨?_,?_,?_⟩,?_⟩
  · rw [epk_product_sums h he,hμ.1,hν.1,one_mul]
  · exact fun _ _ => mul_pos (hμ.2.1 _ inter_subset_right) (hν.2.1 _ inter_subset_right)
  · intro U _
    have ha : ((A ∪ B) \ U) ∩ A = A \ (U ∩ A) := by ext; simp;tauto
    have hb : ((A ∪ B) \ U) ∩ B = B \ (U ∩ B) := by ext; simp;tauto
    unfold p
    rw [ha,hb,hμ.2.2 _ inter_subset_right,hν.2.2 _ inter_subset_right]
  intro x
  have hc : epkChar (A ∪ B) p x = epkChar A μ x * epkChar B ν x := by
    apply epk_product_sums h
    intro U hU V hV
    have hw : epWeight (U ∪ V) = epWeight U + epWeight V := sum_union (h.mono hU hV)
    rw [he _ hU _ hV,hw,Complex.ofReal_mul,Nat.cast_add,add_mul,epf_unit_add]
    ring
  rw [hc,norm_mul]
  exact mul_le_mul (hf x) (hg x) (norm_nonneg _) ((norm_nonneg _).trans (hf x))

lemma epk_plan_extend (h : A⊆B) (hf : epkPlan A F) : epkPlan B F := by
  have hp := epk_plan_product (disjoint_sdiff_self_right : Disjoint A (B \ A)) hf
    (epk_plan_unit (B \ A))
  rw [union_sdiff_of_subset h] at hp
  exact epk_plan_eq hp (fun _ => mul_one _)

lemma epk_plan_biUnion {ι : Type} {I : Finset ι} {U : ι → Finset epLabel}
    {f : ι → ℝ → ℝ} (hd : (I:Set ι).PairwiseDisjoint U)
    (hf : ∀ i ∈ I, epkPlan (U i) (f i)) :
    epkPlan (I.biUnion U) (fun x => ∏ i∈I,f i x) := by
  induction I using Finset.induction_on with
  | empty => simpa using epk_plan_unit ∅
  | @insert i I hi ih =>
    have he : Disjoint (U i) (I.biUnion U) := by
      apply (disjoint_biUnion_right _ _ _).mpr
      exact fun j hj => hd (mem_insert_self _ _) (mem_insert_of_mem hj)
        (show i ≠ j by rintro rfl; contradiction)
    have h' := ih (fun _ hj _ hk => hd (mem_insert_of_mem hj) (mem_insert_of_mem hk))
      (fun j hj => hf j (mem_insert_of_mem hj))
    rw [biUnion_insert]
    exact epk_plan_eq (epk_plan_product he (hf i (mem_insert_self _ _)) h')
      (fun x => (prod_insert (f:=fun i => f i x) hi).symm)

end EPKClassProduct

section EPKClassTransfer
open Finset
open scoped Classical
variable {A B S : Finset epLabel} {μ ν : epgWeight} {q b : ℕ} {F G : ℝ → ℝ}

lemma epk_plan_image {f : epLabel → epLabel} (h : Set.InjOn f A)
    (hq : ∀ a ∈ A, epValue (f a) = q * epValue a) (hf : epkPlan A F) :
    epkPlan (A.image f) (fun x => F (q*x)) := by
  obtain ⟨μ,hμ,hf⟩ := hf
  let j := fun V : Finset epLabel => A.filter fun a => f a ∈ V
  have hj : ∀ U ⊆ A, j (U.image f) = U := by
    intro U hU
    ext a
    simp only [j,mem_filter,mem_image]
    exact ⟨fun ⟨ha,b,hb,he⟩ => (h (hU hb) ha he) ▸ hb,fun ha => ⟨hU ha,a,ha,rfl⟩⟩
  have hi : Set.InjOn (fun U : Finset epLabel => U.image f) A.powerset := by
    intro U hU V hV he
    exact (hj U (mem_powerset.mp hU)).symm.trans
      ((congrArg j he).trans (hj V (mem_powerset.mp hV)))
  have ht : ∀ V, j V ⊆ A := fun _ => filter_subset _ _
  refine ⟨fun V => μ (j V),⟨?_,?_,?_⟩,?_⟩
  · rw [powerset_image,sum_image hi,← hμ.1]
    exact sum_congr rfl fun U hU => congrArg μ (hj _ (mem_powerset.mp hU))
  · exact fun V _ => hμ.2.1 _ (ht V)
  · intro V _
    have he : j (A.image f \ V) = A \ j V := by
      ext a
      simp only [j,mem_filter,mem_sdiff]
      exact ⟨fun ⟨ha,_,hn⟩ => ⟨ha,fun h => hn h.2⟩,
        fun ⟨ha,h⟩ => ⟨ha,mem_image_of_mem f ha,fun hh => h ⟨ha,hh⟩⟩⟩
    dsimp only
    rw [he,hμ.2.2 _ (ht V)]
  intro x
  have he : epkChar (A.image f) (fun V => μ (j V)) x = epkChar A μ (q*x) := by
    rw [epkChar,powerset_image,sum_image hi,epkChar]
    apply sum_congr rfl
    intro U hu
    have hu' := mem_powerset.mp hu
    have hw : epWeight (U.image f) = q*epWeight U := by
      rw [epWeight,sum_image (h.mono hu'),epWeight,mul_sum]
      exact sum_congr rfl fun a ha => hq a (hu' ha)
    rw [hj _ hu',hw,Nat.cast_mul,mul_comm (q:ℝ),mul_assoc]
  rw [he]
  exact hf _

end EPKClassTransfer

section EPKClassTemplate
open Finset
open scoped Classical
variable {A : Finset epLabel} {m b d : ℕ} {u w : ℕ → ℕ} {F : ℝ → ℝ} {L : epgMix}

def epkTemplate (A : Finset epLabel) (b d : ℕ) (u w : ℕ → ℕ) : Prop :=
  epWeight A < b ∧ 0 < d ∧ (∑ U ∈ A.powerset, u (epWeight U)) = d ∧
  (∀ U ∈ A.powerset, 0 < u (epWeight U) ∧ u (epWeight U) = u (epWeight (A \ U))) ∧
  (∀ i ∈ range b, (∑ U ∈ A.powerset with epWeight U = i, u (epWeight U)) = w i)

lemma epk_template_push (h : epkTemplate A b d u w) :
    ∃ μ, epkProb A μ ∧ ∀ i < b, epkPush A μ i = (w i:ℝ)/d := by
  obtain ⟨_,hd,hm,hu,hw⟩ := h
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  refine ⟨fun U => (u (epWeight U):ℝ)/d,⟨?_,?_,?_⟩,?_⟩
  · rw [← sum_div,← Nat.cast_sum,hm,div_self hp.ne']
  · intro U hU
    exact div_pos (by exact_mod_cast (hu U (mem_powerset.mpr hU)).1) hp
  · intro U hU
    simp only [(hu U (mem_powerset.mpr hU)).2]
  · intro i hi
    simp only [epkPush,← sum_div,← Nat.cast_sum,hw i (mem_range.mpr hi)]

lemma epk_template_plan (h : epkTemplate A b (2*epgMixTot L) u w)
    (hc : epgActualCheck b m L w=true) (he : ∀ x, F x = |epgCosLaw L x|) :
    epkPlan A F := by
  obtain ⟨μ,hμ,hp⟩ := epk_template_push h
  refine ⟨μ,hμ,fun x => ?_⟩
  rw [← epk_char_push h.1,he,epg_actual_ray hc]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using hp

def epkFairSet : Finset epLabel := {(3,0)}
def epkPairSet : Finset epLabel := {(3,0),(9,0)}
def epkNineSet : Finset epLabel := {(3,0),(9,0),(3,1)}
def epkTernarySet : Finset epLabel := {(3,0),(3,1),(3,2),(3,3)}

lemma epk_template_fair : epkPlan epkFairSet epgFair := by
  refine epk_template_plan (b:=2) (m:=1) (u:=fun _ => 1) (w:=fun _ => 1)
    (L:=epgFairMix) ?_ ?_ ?_
  · unfold epkTemplate; decide +kernel
  · decide +kernel
  · intro x
    simp [epgFair,epgCosLaw,epgFairMix,epgMixVal,epgMixTot]

lemma epk_template_pair (b : ℕ) : epkPlan epkPairSet (epgRepeated b 2) := by
  by_cases hb : b=2
  · subst b
    refine epk_template_plan (b:=3) (m:=2) (u:=fun i => if i=1 then 2 else 3)
      (w:=fun i => if i=1 then 4 else 3) (L:=epcRepeated 2 2) ?_ ?_
      (epc_repeated_eq _ (by decide))
    · unfold epkTemplate; decide +kernel
    · decide +kernel
  refine epk_template_plan (b:=3) (m:=2) (u:=fun i => if i=1 then 1 else 2)
    (w:=fun _ => 2) (L:=epcRepeated b 2) ?_ ?_
    (epc_repeated_eq _ (by decide))
  · rw [show epcRepeated b 2 = epcRepeated 3 2 by simp [epcRepeated,hb]]
    unfold epkTemplate; decide +kernel
  · rw [show epcRepeated b 2 = epcRepeated 3 2 by simp [epcRepeated,hb]]
    decide +kernel

lemma epk_template_nine : epkPlan epkNineSet epgNine := by
  refine epk_template_plan (b:=6) (m:=5)
    (u:=fun i => if i=0 ∨ i=5 then 20 else if i=1 ∨ i=4 then 17 else 46)
    (w:=fun i => if i=0 ∨ i=5 then 20 else if i=1 ∨ i=4 then 34 else 46)
    (L:=epcNine) ?_ ?_ epc_nine_eq
  · unfold epkTemplate; decide +kernel
  · decide +kernel

lemma epk_template_ternary :
    epkTemplate epkTernarySet 81 16000 epgTernaryMass epgTernaryMass := by
  unfold epkTemplate; decide +kernel

end EPKClassTemplate

section EPKClassPhysical
open Finset
open scoped Classical
variable {A : Finset epLabel} {a c : epLabel} {b q : ℕ}

lemma epk_plan_single (a : epLabel) :
    epkPlan {a} (fun x => epgFair (epValue a*x)) := by
  have he := epk_plan_image (q:=epValue a) (f:=fun _ => a)
    (A:=epkFairSet) (by simp [Set.InjOn,epkFairSet])
    (by simp [epkFairSet,epValue]) epk_template_fair
  simpa only [epkFairSet,image_singleton] using he

lemma epk_plan_fair (A : Finset epLabel) :
    epkPlan A (fun x => ∏ a ∈ A, epgFair (epValue a*x)) := by
  have h : (A:Set epLabel).PairwiseDisjoint (fun a => ({a}:Finset epLabel)) := by
    intro a _ c _ he
    simpa using he
  have hh := epk_plan_biUnion (f:=fun a x => epgFair (epValue a*x)) h
    (fun a _ => epk_plan_single a)
  simpa using hh

lemma epk_plan_pair (b : ℕ) (hne : a ≠ c) (ha : epValue a=q) (hc : epValue c=q) :
    epkPlan {a,c} (fun x => epgRepeated b 2 (q*x)) := by
  let f := fun p : epLabel => if p.1=3 then a else c
  have hi : Set.InjOn f epkPairSet := by
    intro u hu v hv
    simp only [mem_coe,epkPairSet,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> simp [f,hne,hne.symm]
  have hv : ∀ a ∈ epkPairSet, epValue (f a) = q * epValue a := by
    intro p hp
    simp only [epkPairSet,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> simp [f,ha,hc,show epValue (3,0)=1 by rfl,
      show epValue (9,0)=1 by rfl]
  simpa [f,epkPairSet] using epk_plan_image hi hv (epk_template_pair b)

lemma epk_plan_repeated (b : ℕ) (h : ∀ a ∈ A, epValue a=q) :
    epkPlan A (fun x => epgRepeated b A.card (q*x)) := by
  by_cases h0 : A.card=0
  · simpa [epgRepeated,h0] using epk_plan_unit A
  by_cases h1 : A.card=1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h1
    simpa [epgRepeated,h a (mem_singleton_self _)] using epk_plan_single a
  obtain ⟨a,ha,c,hc,hne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  let T : Finset epLabel := {a,c}
  have ht : T⊆A := insert_subset ha (singleton_subset_iff.mpr hc)
  have he : T.card=2 := by simp [T,hne]
  have hp := epk_plan_product (disjoint_sdiff_self_right : Disjoint T (A\T))
    (epk_plan_pair b hne (h a ha) (h c hc)) (epk_plan_fair _)
  rw [union_sdiff_of_subset ht] at hp
  refine epk_plan_eq hp ?_
  intro x
  have hu : (∏ p ∈ A\T,epgFair (epValue p*x)) = epgFair (q*x)^(A.card-2) := by
    rw [prod_congr rfl (g:=fun _ => epgFair (q*x))
      (fun p hp => by rw [h p (mem_sdiff.mp hp).1]),
      prod_const,card_sdiff_of_subset ht,he]
  rw [hu]
  simp [epgRepeated,h0,h1]

def epkNineMove (i : ℕ) (p : epLabel) : epLabel :=
  (p.1,p.2+(if p.1=3 then 2*i else i))

lemma epk_nine_inj (i : ℕ) : Function.Injective (epkNineMove i) := by
  rintro ⟨a,j⟩ ⟨b,k⟩ h
  simp only [epkNineMove,Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  simp only [Nat.add_right_cancel h]

lemma epk_nine_value (i : ℕ) (p : epLabel) (h : p ∈ epkNineSet) :
    epValue (epkNineMove i p) = (9:ℕ)^i * epValue p := by
  simp only [epkNineSet,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl <;>
    simp [epValue,epkNineMove,pow_add,pow_mul,mul_comm] <;>
    rw [← pow_mul,Nat.mul_comm i,pow_mul,show (3:ℕ)^2=9 by decide]

lemma epk_plan_nine (i : ℕ) :
    epkPlan (epkNineSet.image (epkNineMove i)) (fun x => epgNine ((9:ℝ)^i*x)) := by
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using epk_plan_image
    (epk_nine_inj i).injOn (epk_nine_value i) epk_template_nine

end EPKClassPhysical

section EPKClassModel
open Finset
open scoped Classical
variable {D E : Finset ℕ} {a b d i j n N : ℕ}

def epkPeriod (D : Finset ℕ) (N : ℕ) :=
  0 < N ∧ 840 ∣ N ∧ ∀ d ∈ D, epkPower d ∣ N

lemma epk_period_exists (hd : ∀ d ∈ D, 3 ≤ d) : ∃ N, epkPeriod D N := by
  refine ⟨840*∏d ∈ D,epkPower d,?_,dvd_mul_right _ _,fun d h => ?_⟩
  · exact Nat.mul_pos (by decide)
      (prod_pos fun d h => epk_pow_pos (by have := hd d h;omega))
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem _ h) _

lemma epk_period_pos (h : epkPeriod D N) (hd : ∀ d ∈ D, 3 ≤ d) (hd' : d ∈ D) :
    0 < N / epkPower d :=
  Nat.div_pos (Nat.le_of_dvd h.1 (h.2.2 d hd')) (epk_pow_pos (by have := hd d hd';omega))

noncomputable def epkModel (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N) : epqBase where
  D := D
  R := fun d => epkBase d ^ N
  L := fun d => N / epkPower d
  min := hd
  pos := fun _ h' => epk_period_pos h hd h'
  radix := by
    intro d h'
    have h₀ : 1 < d := by have := hd d h';omega
    conv_lhs => arg 1; rw [← epk_pow_eq h₀]
    rw [← pow_mul,Nat.mul_div_cancel' (h.2.2 d h')]

lemma epk_model_bases (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N) :
    (epkModel hd h).B = (D.image epkBase).image (· ^ N) := by
  rw [image_image]
  rfl

lemma epk_model_mem (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N) {p : epLabel} :
    p ∈ (epkModel hd h).labels (b^N) ↔
      p.1 ∈ D ∧ epkBase p.1=b ∧ p.2 < N / epkPower p.1 := by
  rw [epqBase.mem_labels]
  change _ ∧ epkBase p.1 ^ N = b ^ N ∧ _ ↔ _
  rw [(Nat.pow_left_injective h.1.ne').eq_iff]
  rfl

lemma epk_model_independent (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N) :
    (epkModel hd h).independent := by
  intro b hb c hc hne i j hi hj he
  rw [epk_model_bases] at hb hc
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  obtain ⟨d,hd',rfl⟩ := mem_image.mp hc
  obtain ⟨a,ha0,rfl⟩ := mem_image.mp ha
  obtain ⟨d,hd0,rfl⟩ := mem_image.mp hd'
  have ha' := hd a ha0
  have hd'' := hd d hd0
  rw [← pow_mul,← pow_mul] at he
  exact hne (congrArg (·^N) (epk_base_sep (by omega) (by omega) (Nat.mul_pos h.1 hi) he))

end EPKClassModel

section EPKClassValid
open Finset
open scoped Classical
variable {D E : Finset ℕ} {a b d i j n N : ℕ}

lemma epk_label_geom (hd : 3 ≤ d) (he : d^i=b) :
    (↑(epWeight ({d} ×ˢ range i)):ℝ) = ((b:ℝ)-1)*((d:ℝ)-1)⁻¹ := by
  have hp : (1:ℝ)<d := by exact_mod_cast (show 1 < d by omega)
  rw [epWeight,sum_product,sum_singleton,Nat.cast_sum,← div_eq_mul_inv,
    eq_div_iff (sub_pos.mpr hp).ne']
  simp only [epValue,Nat.cast_pow,geom_sum_mul,← he]

lemma epk_label_mass (M : epqBase) (b : ℕ) :
    (↑(epWeight (M.labels b)):ℝ) = ((b:ℝ)-1)*epkMass (M.D.filter (fun d => M.R d = b)) := by
  have hh : ((M.D.filter (fun d => M.R d = b)):Set ℕ).PairwiseDisjoint
      (fun d => ({d}:Finset ℕ) ×ˢ range (M.L d)) := by
    intro d _ e _ hne
    refine disjoint_left.mpr ?_
    intro z h h'
    exact hne ((mem_singleton.mp (mem_product.mp h).1).symm.trans
      (mem_singleton.mp (mem_product.mp h').1))
  rw [epWeight,epqBase.labels,sum_biUnion hh,Nat.cast_sum,epkMass,mul_sum]
  apply sum_congr rfl
  intro d h
  obtain ⟨hd,hb⟩ := mem_filter.mp h
  exact epk_label_geom (M.min d hd) ((M.radix d hd).trans hb)

lemma epk_model_valid (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N) :
    (epkModel hd h).valid := by
  intro y hy
  have hy' := (epkModel hd h).bmin hy
  rw [epk_model_bases] at hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha,he⟩ := mem_image.mp hb
  have h2 : 2 ≤ b := he ▸ epk_base_ge (by have := hd a ha;omega)
  have hc : epkMass ((epkModel hd h).D.filter (fun d => (epkModel hd h).R d = b^N)) ≤ 1 := by
    refine (epk_cap_mass (by decide : 2≤2) (by decide : 2≤3) ?_ h2).trans (by norm_num)
    intro d h'
    obtain ⟨hd',he⟩ := mem_filter.mp h'
    exact ⟨hd d hd',Nat.pow_left_injective h.1.ne' he⟩
  have hp : (1:ℝ) ≤ ↑(b^N:ℕ) := by exact_mod_cast (show 1 ≤ b^N by omega)
  have hr := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hp)
  rw [← epk_label_mass,mul_one] at hr
  exact_mod_cast (hr.trans_lt (sub_lt_self _ (by norm_num)))

end EPKClassValid

section EPKClassPicks
open Finset
open scoped Classical
variable {D E : Finset ℕ} {a b d i j n N P k : ℕ}

def epkPicks (b : ℕ) (E : Finset ℕ) (j : ℕ) :=
  (E.filter (· ∣ j)).image fun e => (b^e,j/e)

lemma epk_picks_card (hb : 2 ≤ b) (E : Finset ℕ) (j : ℕ) :
    (epkPicks b E j).card = (E.filter (· ∣ j)).card := by
  apply card_image_of_injOn
  intro e _ f _ he
  exact Nat.pow_right_injective hb (congrArg Prod.fst he)

lemma epk_picks_value {p : epLabel} (h : p ∈ epkPicks b E j) :
    epValue p = b^j := by
  obtain ⟨e,he,rfl⟩ := mem_image.mp h
  simp only [epValue,← pow_mul,Nat.mul_div_cancel' (mem_filter.mp he).2]

lemma epk_picks_sep (hb : 2 ≤ b) (E : Finset ℕ) (N : ℕ) :
    (range N : Set ℕ).PairwiseDisjoint (epkPicks b E) := by
  intro i _ j _ he
  exact disjoint_left.mpr fun p hp hp' => he (Nat.pow_right_injective hb
    ((epk_picks_value hp).symm.trans (epk_picks_value hp')))

lemma epk_picks_plan (hb : 2 ≤ b) (E : Finset ℕ) (N : ℕ) :
    epkPlan ((range N).biUnion (epkPicks b E))
      (fun x => ∏ j ∈ range N,epgRepeated b (E.filter (· ∣ j)).card ((b:ℝ)^j*x)) := by
  apply epk_plan_biUnion (epk_picks_sep hb E N)
  intro j hj
  simpa only [epk_picks_card hb,Nat.cast_pow] using
    epk_plan_repeated (A:=epkPicks b E j) b (fun _ h => epk_picks_value h)

lemma epk_picks_subset (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (hb : b ∈ D.image epkBase) (he : ∀ e∈E, b^e ∈ D)
    (hp : ∀ e∈E,0<e ∧ e ∣ N) :
    (range N).biUnion (epkPicks b E) ⊆ (epkModel hd h).labels (b^N) := by
  intro p h'
  obtain ⟨j,hj,h'⟩ := mem_biUnion.mp h'
  obtain ⟨e,he',rfl⟩ := mem_image.mp h'
  have he' := (mem_filter.mp he').1
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  obtain ⟨h₁,h₂⟩ := hp e he'
  have ha' : 1 < a := by have := hd a ha;omega
  obtain ⟨hb',hp'⟩ := epk_base_pow ha' h₁ (rfl : epkBase a^e = _)
  rw [epk_model_mem]
  refine ⟨he e he',hb',?_⟩
  rw [hp']
  exact (Nat.div_lt_div_right h₁.ne' h₂).mpr (mem_range.mp hj)

lemma epk_repeated_plan (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (hb : b ∈ D.image epkBase) (he : ∀ e∈E, b^e ∈ D)
    (hp : ∀ e∈E,0<e ∧ e ∣ N) :
    epkPlan ((epkModel hd h).labels (b^N))
      (fun x => ∏ j ∈ range N,epgRepeated b (E.filter (· ∣ j)).card ((b:ℝ)^j*x)) := by
  apply epk_plan_extend (epk_picks_subset hd h hb he hp)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact epk_picks_plan (epk_base_ge (by have := hd a ha;omega)) E N

end EPKClassPicks

section EPKClassNine
open Finset
open scoped Classical
variable {D E : Finset ℕ} {a b d i j n N P k : ℕ}

lemma epk_nine_sep (T : ℕ) :
    (range T : Set ℕ).PairwiseDisjoint (fun i => epkNineSet.image (epkNineMove i)) := by
  intro i _ j _ he
  refine disjoint_left.mpr ?_
  intro p h h'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h
  obtain ⟨v,hv,heq⟩ := mem_image.mp h'
  simp only [epkNineSet,mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    simp [epkNineMove] at heq <;> omega

lemma epk_nine_subset (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (h3 : 3 ∈ D) (h9 : 9 ∈ D) :
    (range (N/2)).biUnion (fun i => epkNineSet.image (epkNineMove i)) ⊆
      (epkModel hd h).labels (3^N) := by
  have hb : epkBase 3=3 := (epk_rootN_eq (by decide : 3≤3) (by decide)).symm.trans
    (by decide : epkRootN 3=3)
  have he3 : epkPower 3=1 := (epk_base_pow (by decide : 1<3) (by decide : 0<1)
    (by rw [hb,pow_one] : epkBase 3^1=3)).2
  obtain ⟨he9,hp9⟩ := epk_base_pow (by decide : 1<3) (by decide : 0<2)
    (by rw [hb];decide : epkBase 3^2=9)
  intro p hp0
  obtain ⟨i,hi,h'⟩ := mem_biUnion.mp hp0
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h'
  have hi' := mem_range.mp hi
  rw [epk_model_mem]
  simp only [epkNineSet,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl <;>
    simp [epkNineMove,h3,h9,he3,he9,hp9,hb] <;> omega

lemma epk_nine_group (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (h3 : 3 ∈ D) (h9 : 9 ∈ D) :
    epkPlan ((epkModel hd h).labels (3^N))
      (fun x => ∏ i ∈ range (N/2),epgNine ((9:ℝ)^i*x)) := by
  apply epk_plan_extend (epk_nine_subset hd h h3 h9)
  exact epk_plan_biUnion (epk_nine_sep _) (fun i _ => epk_plan_nine i)

end EPKClassNine

section EPKClassPattern
open Finset
open scoped Classical
variable {D E : Finset ℕ} {a b d i j n N P k : ℕ}

lemma epk_period_divisors (hp : ∀ e∈E,0<e ∧ e ∣ P) (i j : ℕ) :
    E.filter (· ∣ P*i+j) = E.filter (· ∣ j) := by
  refine filter_congr ?_
  intro e he
  exact Nat.dvd_add_right (dvd_mul_of_dvd_left (hp e he).2 _)

lemma epk_period_product (hp : ∀ e∈E,0<e ∧ e ∣ P) (T : ℕ)
    (hn : ¬(b=3 ∧ E={1,2})) (x : ℝ) :
    (∏ j ∈ range (P*T),epgRepeated b (E.filter (· ∣ j)).card ((b:ℝ)^j*x)) =
      ∏ i ∈ range T,epgPattern b E P ((↑(b^P:ℕ):ℝ)^i*x) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.mul_succ,prod_range_add,ih,prod_range_succ,epgPattern,ite_eq_right hn]
    refine congrArg (_*·) (prod_congr rfl ?_)
    intro j _
    rw [epk_period_divisors hp,Nat.cast_pow,pow_add,pow_mul]
    exact congrArg (epgRepeated _ _) (by ring)

lemma epk_nine_selected :
    ∀ r ∈ epgSelected, r.1=3 → r.2.1={1,2} → r.2.2.1=2 := by decide +kernel

lemma epk_pattern_group (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (hb : b ∈ D.image epkBase) (he : ∀ e∈E, b^e ∈ D)
    (hr : (b,E,P,k) ∈ epgSelected) :
    epkPlan ((epkModel hd h).labels (b^N))
      (fun x => ∏ i ∈ range (N/P),epgPattern b E P ((↑(b^P:ℕ):ℝ)^i*x)) := by
  obtain ⟨_,hp,hq⟩ := epk_selected_periods _ hr
  have hp' : P ∣ N := hp.trans h.2.1
  by_cases hn : b=3 ∧ E={1,2}
  · have hh : P=2 := epk_nine_selected _ hr hn.1 hn.2
    obtain ⟨rfl,rfl⟩ := hn
    subst P
    have h3 := he 1 (by decide)
    have h9 := he 2 (by decide)
    simpa [epgPattern,show (3:ℕ)^2=9 by decide,show (3:ℝ)^2=9 by norm_num] using
      epk_nine_group hd h h3 h9
  refine epk_plan_eq (epk_repeated_plan hd h hb he
      (fun e h' => ⟨(hq e h').1,(hq e h').2.trans hp'⟩)) ?_
  intro x
  have hu := epk_period_product hq (N/P) hn x
  rw [Nat.mul_div_cancel' hp'] at hu
  exact hu

lemma epk_singleton_group (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (hD : d ∈ D) :
    epkPlan ((epkModel hd h).labels (epkBase d^N))
      (fun x => ∏ i ∈ range (N/epkPower d),epgFair ((d:ℝ)^i*x)) := by
  have hs : {d} ×ˢ range (N/epkPower d) ⊆ (epkModel hd h).labels (epkBase d^N) := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_product.mp hp
    rw [epk_model_mem,mem_singleton.mp hp]
    exact ⟨hD,rfl,mem_range.mp hp'⟩
  refine epk_plan_eq (epk_plan_extend hs (epk_plan_fair _)) ?_
  intro x
  rw [prod_product,prod_singleton]
  simp only [epValue,Nat.cast_pow]

end EPKClassPattern

section EPKClassSharp
open Finset
open scoped Classical
variable {D E : Finset ℕ} {a b d i j n N P k t : ℕ} {A : Finset epLabel}
    {K : ℝ} {F : ℝ → ℝ}

lemma epk_sharp_plan (ht : 0 < t) (he : b^t=a) (hv : epWeight A < a)
    (hf : epgSharp b F K) (hn : ∀ x, 0 ≤ F x)
    (hp : epkPlan A (fun x => ∏ i ∈ range t, F ((b:ℝ)^i*x))) :
    ∃ μ, epkProb A μ ∧ epgSharp a (fun x => ‖epfRay a (epkPush A μ) x‖) K := by
  obtain ⟨μ,hμ,hp⟩ := hp
  refine ⟨μ,hμ,?_⟩
  subst a
  refine epg_sharp_group hf ht hn ?_
  intro x
  rw [epk_char_push hv]
  exact hp _

lemma epk_sharp_offer (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (hb : b ∈ D.image epkBase) (ho : epkOffer D b K) :
    ∃ μ, epkProb ((epkModel hd h).labels (b^N)) μ ∧
      epgSharp (b^N)
        (fun x => ‖epfRay (b^N) (epkPush ((epkModel hd h).labels (b^N)) μ) x‖) K := by
  have hv := epk_model_valid hd h (b^N) (by
    rw [epk_model_bases]
    exact mem_image_of_mem (·^N) hb)
  rcases ho with ⟨d,hD,rfl,h₀,rfl⟩|⟨E,P,k,hr,he,rfl⟩
  · have hh : d^(N/epkPower d) = epkBase d^N := (epkModel hd h).radix d hD
    exact epk_sharp_plan (epk_period_pos h hd hD) hh hv (epg_single_sharp h₀)
      (fun x => abs_nonneg _) (epk_singleton_group hd h hD)
  obtain ⟨hp,hq,_⟩ := epk_selected_periods _ hr
  have hp' : P ∣ N := hq.trans h.2.1
  have ht := Nat.div_pos (Nat.le_of_dvd h.1 hp') hp
  have hh : (b^P)^(N/P) = b^N := by rw [← pow_mul,Nat.mul_div_cancel' hp']
  exact epk_sharp_plan ht hh hv (epg_selected_sharp hr) (epg_pattern_nn _ _ _)
    (epk_pattern_group hd h hb he hr)

lemma epk_price_lt (hd : ∀ d ∈ D, 3 ≤ d) (hb : b ∈ D.image epkBase) :
    epkPrice D b < 1 := by
  rcases epk_price_offer hd hb with ⟨d,_,_,hD,he⟩|⟨E,P,k,hr,_,he⟩
  · rw [← he,epgFairRate]
    have h₀ : (5:ℝ) ≤ d := by exact_mod_cast hD
    rw [div_lt_one (Real.log_pos (by linarith : (1:ℝ)<d))]
    split <;> apply Real.log_lt_log (by norm_num) <;> linarith
  have hh : ∀ r ∈ epgSelected, r.2.2.2 < 10000 := by decide +kernel
  rw [← he,div_lt_one (by norm_num)]
  exact_mod_cast (show k<10000 from hh _ hr)

end EPKClassSharp

section EPKClassStrict
open Finset
open scoped Classical
variable {B D : Finset ℕ} {a b d n N : ℕ} {κ κ₀ τ τ' : ℝ} {p : ℕ → ℝ}

lemma epk_rate_weaken (hb : 3 ≤ b) (hκ : κ₀ ≤ κ) (ht : τ' ≤ τ)
    (h : epfRate b (epfFloor b p τ) (1-κ)) :
    epfRate b (epfFloor b p τ') (1-κ₀) := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨Z,hZ,hz⟩ := hN n hn
  refine ⟨Z,fun a ha => ⟨(hZ a ha).1,fun x hx hx' => ?_⟩,?_⟩
  · exact (prod_le_prod₀ (s:=range n)
      (fun i _ => (norm_nonneg _).trans (le_max_right _ _))
      (fun i _ => max_le_max ht le_rfl)).trans ((hZ a ha).2 x hx hx')
  · refine hz.trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_)
    · exact_mod_cast (show 1 ≤ b by omega)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

lemma epk_strict_collect {K : ℕ → ℝ} {P : ℕ → ℕ → ℝ}
    (hb : ∀ b∈B,3 ≤ b)
    (hs : 1 ≤ ∑ b∈B,K b)
    (hh : ∀ b∈B, 0 ≤ K b ∧ K b < 1 ∧ epgSharp b (fun x => ‖epfRay b (P b) x‖) (K b)) :
    epfStrict B P := by
  have hn : B.Nonempty := by
    by_contra! h
    norm_num [h] at hs
  have hw : ∀ b∈B, ∃ k t : ℝ, K b < k ∧ k ≤ 1 ∧ 0 < t ∧ t < 1 ∧
      epfRate b (epfFloor b (P b) t) (1-k) := by
    intro b h
    obtain ⟨_,hk,k,t,hk',ht,ht',hr⟩ := hh b h
    exact ⟨min k 1,t,lt_min hk' hk,min_le_right _ _,ht,ht',
      epk_rate_weaken (hb b h) (min_le_left _ _) le_rfl hr⟩
  choose! k t hk using hw
  obtain ⟨b,hb',ht⟩ := exists_min_image B t hn
  refine ⟨t b,k,(hk _ hb').2.2.1,(hk _ hb').2.2.2.1,
    hs.trans_lt (sum_lt_sum_of_nonempty hn (fun i h => (hk i h).1)),?_⟩
  intro i h
  obtain ⟨hk₁,hk₂,_,_,hr⟩ := hk i h
  exact ⟨(hh i h).1.trans_lt hk₁,hk₂,epk_rate_weaken (hb i h) le_rfl (ht i h) hr⟩

lemma epk_model_price (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (hb : b ∈ D.image epkBase) :
    epkPrice D (epkBase (b^N)) = epkPrice D b := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  have ha' : 1 < a := by have := hd a ha;omega
  rw [(epk_base_pow ha' h.1 (rfl : epkBase a^N = _)).1]

lemma epk_strict_build (hd : ∀ d ∈ D, 3 ≤ d) (h : epkPeriod D N)
    (hs : 1 ≤ ∑ b ∈ D.image epkBase,epkPrice D b) :
    ∃ W : epqWeight (epkModel hd h), epfStrict (epkModel hd h).B W.p := by
  let M := epkModel hd h
  let K := fun y => epkPrice D (epkBase y)
  let Q := fun y p => 0 ≤ K y ∧ K y < 1 ∧ epgSharp y (fun x => ‖epfRay y p x‖) (K y)
  have he : ∀ y ∈ M.B, ∃ μ, epkProb (M.labels y) μ ∧ Q y (epkPush (M.labels y) μ) := by
    intro y hy
    rw [show M.B = _ from epk_model_bases hd h] at hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨μ,hμ,h'⟩ := epk_sharp_offer hd h hb (epk_price_offer hd hb)
    refine ⟨μ,hμ,?_⟩
    unfold Q K
    rw [epk_model_price hd h hb]
    exact ⟨epk_price_nn _ _,epk_price_lt hd hb,h'⟩
  obtain ⟨W,hW⟩ := epk_weight_build M Q he
  refine ⟨W,epk_strict_collect (K:=K) (fun _ => M.bmin) ?_ hW⟩
  rw [epk_model_bases hd h,sum_image (Nat.pow_left_injective h.1.ne').injOn]
  exact hs.trans_eq (sum_congr rfl fun b hb => (epk_model_price hd h hb).symm)

end EPKClassStrict

section EPKClassTriple
open Finset
open scoped Classical
variable {D : Finset ℕ} {a b d n : ℕ}

def epkTriple (hd : d=6 ∨ d=7) : epqBase where
  D := {3,4,d}
  R := fun a => if a=3 then 81 else a
  L := fun a => if a=3 then 4 else 1
  min := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    omega
  pos := by intro a _; split <;> decide
  radix := by
    intro a _
    by_cases h : a=3 <;> simp [h]

lemma epk_triple_bases (hd : d=6 ∨ d=7) : (epkTriple hd).B = {81,4,d} := by
  rcases hd with rfl|rfl <;> decide +kernel

lemma epk_triple_valid (hd : d=6 ∨ d=7) : (epkTriple hd).valid := by
  unfold epqBase.valid
  rcases hd with rfl|rfl <;> decide +kernel

lemma epk_triple_roots (hd : d=6 ∨ d=7) :
    ∀ a ∈ (epkTriple hd).B, ∀ b ∈ (epkTriple hd).B,
      epkRootN a = epkRootN b → a=b := by
  rcases hd with rfl|rfl <;> decide +kernel

lemma epk_triple_independent (hd : d=6 ∨ d=7) : (epkTriple hd).independent := by
  have he (a : ℕ) (h : a ∈ (epkTriple hd).B) : epkRootN a = epkBase a := by
    apply epk_rootN_eq ((epkTriple hd).bmin h)
    rw [epk_triple_bases] at h
    simp only [mem_insert,mem_singleton] at h
    unfold epkMaxN;omega
  intro a ha b hb hn i j hi hj h
  have ha' : 1<a := by have := (epkTriple hd).bmin ha;omega
  have hb' : 1<b := by have := (epkTriple hd).bmin hb;omega
  refine hn (epk_triple_roots hd a ha b hb ?_)
  rw [he _ ha,he _ hb]
  apply epk_base_sep ha' hb' (Nat.mul_pos (epk_pow_pos ha') hi)
    (j:=epkPower b*j)
  rw [pow_mul,pow_mul,epk_pow_eq ha',epk_pow_eq hb',h]

lemma epk_triple_mass (hd : d=6 ∨ d=7) :
    1 ≤ ∑ a ∈ (epkTriple hd).D, (a-1:ℚ)⁻¹ := by
  rcases hd with rfl|rfl <;> norm_num [epkTriple]

lemma epk_triple_gcd (hd : d=6 ∨ d=7) : (epkTriple hd).D.gcd id = 1 := by
  rcases hd with rfl|rfl <;> decide +kernel

lemma epk_triple_template (hd : d=6 ∨ d=7) (hb : b ∈ (epkTriple hd).B) :
    ∃ μ, epkProb ((epkTriple hd).labels b) μ ∧ ∀ i < b,
      epkPush ((epkTriple hd).labels b) μ i = epgTripleDigit b i := by
  rw [epk_triple_bases] at hb
  by_cases h : b=81
  · subst b
    rw [show (epkTriple hd).labels 81 = epkTernarySet by
      rcases hd with rfl|rfl <;> decide +kernel]
    simpa [epgTripleDigit] using epk_template_push epk_template_ternary
  have ht : epkTemplate ((epkTriple hd).labels b) b 2 (fun _ => 1)
      (fun i => if i<2 then 1 else 0) := by
    simp only [mem_insert,mem_singleton,h,false_or] at hb
    unfold epkTemplate
    rcases hd with rfl|rfl <;> rcases hb with rfl|rfl <;> decide +kernel
  obtain ⟨μ,hμ,h'⟩ := epk_template_push ht
  refine ⟨μ,hμ,fun i hi => ?_⟩
  rw [h' i hi]
  by_cases h2 : i<2 <;> simp [epgTripleDigit,h,h2]

lemma epk_triple_build (hd : d=6 ∨ d=7) :
    ∃ W : epqWeight (epkTriple hd), ∃ τ : ℝ, epfTriple (epkTriple hd).B W.p d τ := by
  obtain ⟨W,hW⟩ := epk_weight_build (epkTriple hd)
    (fun b p => ∀ i < b, p i = epgTripleDigit b i)
    (fun _ hb => epk_triple_template hd hb)
  exact ⟨W,epg_triple_cert hd (epk_triple_bases hd) hW⟩

end EPKClassTriple

section EPKClassModels
open Finset
open scoped Classical

theorem epg_models {D : Finset ℕ}
    (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hg : D.gcd id = 1) :
    ∃ (M : epqBase) (W : epqWeight M), M.D ⊆ D ∧
      (1 ≤ ∑ d ∈ M.D, (d - 1 : ℚ)⁻¹) ∧ M.D.gcd id = 1 ∧ M.valid ∧ M.independent ∧
      (epfStrict M.B W.p ∨ ∃ d τ, (d = 6 ∨ d = 7) ∧ M.D = {3,4,d} ∧
        M.B = {81,4,d} ∧ epfTriple M.B W.p d τ) := by
  rcases epk_dichotomy hd hs with h|⟨h3,h4,h67⟩
  · obtain ⟨N,hN⟩ := epk_period_exists hd
    obtain ⟨W,hW⟩ := epk_strict_build hd hN h
    exact ⟨epkModel hd hN,W,Subset.refl D,hs,hg,epk_model_valid hd hN,
      epk_model_independent hd hN,.inl hW⟩
  have he : ∃ d ∈ D, d=6 ∨ d=7 :=
    h67.elim (fun h => ⟨6,h,.inl rfl⟩) (fun h => ⟨7,h,.inr rfl⟩)
  obtain ⟨d,hD,hd'⟩ := he
  obtain ⟨W,τ,hW⟩ := epk_triple_build hd'
  exact ⟨epkTriple hd',W,insert_subset h3 (insert_subset h4 (singleton_subset_iff.mpr hD)),
    epk_triple_mass hd',epk_triple_gcd hd',epk_triple_valid hd',epk_triple_independent hd',
    .inr ⟨d,τ,hd',rfl,epk_triple_bases hd',hW⟩⟩

end EPKClassModels

section EPHClose
open Finset Filter
open scoped Classical

open scoped Pointwise

lemma epg_represent_more {D E : Finset ℕ} (hd : ∀ d ∈ D, 3 ≤ d) (he : E ⊆ D)
    {k n : ℕ} (hn : n ∈ ∑ d ∈ E, Erdos124.sumsOfDistinctPowers d k) :
    n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  have he' : ∀ d ∈ E, 3 ≤ d := fun d h => hd d (he h)
  apply (ep_relation hd (lt_add_one n)).mp
  refine ep_fs_mono (E:=epCoins E k (n+1)) ?_
    ((ep_relation he' (lt_add_one n)).mpr hn)
  intro p hp
  obtain ⟨h,h'⟩ := (ep_mem he').mp hp
  exact (ep_mem hd).mpr ⟨he h,h'⟩

theorem ep_all_conditional
    (hc : ∀ {B : Finset ℕ} {p : ℕ → ℕ → ℝ}, epfModel B p → epfClockCover B)
    (ht : ∀ {B : Finset ℕ} {p : ℕ → ℕ → ℝ} {d : ℕ} {τ : ℝ},
      epfModel B p → epfTriple B p d τ → epfClockCover B →
      epgHash B p τ → epgAtlas B p τ → epgLift B p d →
      ∀ i A, epfMeans A → epfTrials B p i A → epfTripChain B i A d)
    (k : ℕ) (D : Finset ℕ) (hd : ∀ d ∈ D, 3 ≤ d) (hs : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hg : D.gcd id = 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  obtain ⟨M,W,he,hs',hg',hm,hi,hh⟩ := epg_models hd hs hg
  have hp := W.model hm hi hg'
  have hc' := hc hp
  have hw : ∀ᶠ n in atTop, n ∈ ∑ d ∈ M.D, Erdos124.sumsOfDistinctPowers d k := by
    rcases hh with hh|⟨d,τ,hd',_,he',hh⟩
    · exact ep_suffices_strict hs' hg' hm hi hh hc' k
    exact ep_suffices_positive hs' hg' hm hi (epq_strong_triple hp hh)
      (eph_positive hs' hg' hm hi hd' he' hh
        (ht hp hh hc' (epg_hash hp hh) (epg_atlas hp hh) (epg_lift hp hh))) k
  exact hw.mono fun _ hn => epg_represent_more hd he hn

end EPHClose

section EPFGrants
open Finset
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}

def epfCreditor (a b E : ℕ) (U : Finset ℕ) (N t : ℕ) : Prop :=
  ∀ l R, a+E+8 ≤ l → 8*l ≤ R → t+R ≤ N → epfClear a b t l R →
    ∃ i ∈ U, t+l ≤ i ∧ i < t+R

lemma epfRoute.creditor (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hw : epfWits u v S T) (ht : t ∈ T) : epfCreditor a b E U N t := by
  obtain ⟨hl,_,x,hx,y,hy,hj⟩ := hw _ ht
  exact fun _ _ h₁ h₂ h₃ h₄ => F.paid H h₁ h₂ h₄ hl h₃ hx hy hj

def epfConsec (V : Finset ℕ) (t s : ℕ) :=
  t ∈ V ∧ s ∈ V ∧ t < s ∧ ∀ z ∈ V, t < z → s ≤ z

lemma epfConsec.left {z : ℕ} (h : epfConsec V t s) (h' : epfConsec V z s) : t = z := by
  obtain ⟨ht,_,hs,hh⟩ := h
  obtain ⟨hz,_,hz',hh'⟩ := h'
  exact le_antisymm (not_lt.mp (fun h => hs.not_ge (hh' _ ht h)))
    (not_lt.mp (fun h => hz'.not_ge (hh _ hz h)))

noncomputable def epfAward (V U : Finset ℕ) (right : Bool) (i : ℕ) :=
  V.filter fun t =>
    (if right then ∀ z ∈ V, z < t → z + 2^i ≤ t
      else ∀ z ∈ V, t < z → t + 2^i ≤ z) ∧
    ∃ y ∈ U, t + 2^i ≤ y ∧ y < t+2*2^i

noncomputable def epfScore (V U : Finset ℕ) (N : ℕ) (right : Bool) (t : ℕ) :=
  ((range (N+1)).filter fun i => t ∈ epfAward V U right i).card

lemma epf_score_sum (V U : Finset ℕ) (N : ℕ) (right : Bool) :
    ∑ t ∈ V, epfScore V U N right t ≤ 32*(V.card+U.card) := by
  have hh : ∑ i ∈ range (N+1), (epfAward V U right i).card ≤ 32*(V ∪ U).card := by
    refine epf_paid_scales _ _ _ ?_ ?_
    · intro i _ t ht
      obtain ⟨ht,_,y,hy,h₁,h₂⟩ := mem_filter.mp ht
      exact ⟨mem_union_left _ ht,y,mem_union_right _ hy,h₁,h₂⟩
    · intro i _ t ht s hs hts
      obtain ⟨hVt,ht',_⟩ := mem_filter.mp ht
      obtain ⟨hVs,hs',_⟩ := mem_filter.mp hs
      cases right
      · exact ht' _ hVs hts
      · exact hs' _ hVt hts
  refine le_trans ?_ (hh.trans (Nat.mul_le_mul_left _ (card_union_le _ _)))
  unfold epfScore
  simp only [Finset.card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [← Finset.card_filter]
  exact card_le_card (fun _ h => (mem_filter.mp h).2)

lemma epf_scale_of {y j : ℕ} (h₁ : t+2^i ≤ y) (h₂ : y < t+2^j) :
    ∃ k, i ≤ k ∧ k < j ∧ t+2^k ≤ y ∧ y < t+2*2^k := by
  have hp := Nat.two_pow_pos i
  have h₃ := Nat.pow_log_le_self 2 (show y-t ≠ 0 by omega)
  have h₄ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (y-t)
  rw [pow_succ'] at h₄
  exact ⟨Nat.log 2 (y-t),(Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega),
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega),by omega,by omega⟩

lemma epf_grant {j : ℕ} (hts : epfConsec V t s) (h₁ : t+2^j ≤ s) (h₂ : s+2^j ≤ N)
    (hl : (∃ z ∈ U, t+2^i ≤ z ∧ z < t+2^j) ∨ ∃ z ∈ U, s+2^i ≤ z ∧ z < s+2^j) :
    ∃ k, i ≤ k ∧ k < j ∧ k ∈ range (N+1) ∧
      (t ∈ epfAward V U false k ∨ s ∈ epfAward V U true k) := by
  obtain ⟨ht,hs,hts,hh⟩ := hts
  have hp := j.lt_two_pow_self
  rcases hl with ⟨z,hz,h₃,h₄⟩|⟨z,hz,h₃,h₄⟩
  · obtain ⟨k,hk,hk',h₅,h₆⟩ := epf_scale_of h₃ h₄
    refine ⟨k,hk,hk',mem_range.mpr (by omega),Or.inl (mem_filter.mpr
      ⟨ht,?_,z,hz,h₅,h₆⟩)⟩
    change ∀ x ∈ V, t < x → t+2^k ≤ x
    intro x hx h'
    have h₇ := Nat.pow_le_pow_right (by decide : 0 < 2) hk'.le
    exact le_trans (by omega : t+2^k ≤ s) (hh _ hx h')
  · obtain ⟨k,hk,hk',h₅,h₆⟩ := epf_scale_of h₃ h₄
    refine ⟨k,hk,hk',mem_range.mpr (by omega),Or.inr (mem_filter.mpr
      ⟨hs,?_,z,hz,h₅,h₆⟩)⟩
    change ∀ x ∈ V, x < s → x+2^k ≤ s
    intro x hx h'
    have h₇ := Nat.pow_le_pow_right (by decide : 0 < 2) hk'.le
    have hu : x ≤ t := not_lt.mp (fun h => h'.not_ge (hh _ hx h))
    omega

end EPFGrants

section EPFScore
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i K : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}

lemma epf_score_le {K A W : ℕ}
    (h : ∀ i ∈ range K, ∃ k, A+i*W ≤ k ∧ k < A+i*W+W ∧ k ∈ range (N+1) ∧
      (t ∈ epfAward V U false k ∨ s ∈ epfAward V U true k)) :
    K ≤ epfScore V U N false t + epfScore V U N true s := by
  choose! f hf hf' hn hm using h
  have hh (i) (hi : i ∈ range K) (j) (hj : j ∈ range K) (hij : i < j) : f i < f j := by
    have hu := Nat.mul_le_mul_right W (show i+1 ≤ j from hij)
    rw [add_mul,one_mul] at hu
    have h₁ := hf' i hi
    have h₂ := hf j hj
    omega
  have hg : Set.InjOn f (range K) := by
    intro i hi j hj he
    exact le_antisymm (not_lt.mp (fun h => (hh _ hj _ hi h).ne he.symm))
      (not_lt.mp (fun h => (hh _ hi _ hj h).ne he))
  unfold epfScore
  refine le_trans ?_ (card_union_le _ _)
  rw [← card_range K]
  apply card_le_card_of_injOn f _ hg
  intro i hi
  rcases hm _ hi with h₁|h₁
  · exact mem_union_left _ (mem_filter.mpr ⟨hn _ hi,h₁⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨hn _ hi,h₁⟩)

lemma epfAxes.large_score (H : epfAxes a b) (E K : ℕ) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ {U V : Finset ℕ} {N t s : ℕ}, epfConsec V t s →
      epfCreditor a b E U N t → epfCreditor a b E U N s →
      ∀ y : ℕ, Y ≤ y → t+2^y ≤ s → s ≤ t+2^(2*(y+1)) → s+2^y ≤ N →
      K ≤ epfScore V U N false t + epfScore V U N true s := by
  obtain ⟨D,hD,hd⟩ := H.splitguard
  change epfSplit a b D at hd
  obtain ⟨B,hB,hb⟩ := epf_walk_width D 2
  obtain ⟨Y,hY⟩ := eventually_atTop.1 (epf_walk_wide (a+E+8) (K*B))
  refine ⟨Y+1,by omega,?_⟩
  intro U V N t s hts ht hs y hy h₁ h₂ h₃
  let W := B*epfBitLen y
  have hw : D*(2*(y+1))^3 ≤ 2^W := hb _ _ (by nlinarith [Nat.zero_le (y^3)])
  have he := hY y (by omega)
  rw [mul_assoc K] at he
  apply epf_score_le (A:=a+E+8) (W:=W)
  intro i hi
  let j := a+E+8+i*W
  have hj : j+W ≤ y := by
    have hh := Nat.mul_le_mul_right W (show i+1 ≤ K from mem_range.mp hi)
    rw [add_mul,one_mul] at hh
    dsimp [j,W] at *
    omega
  obtain ⟨hr,hh⟩ := hd.step hD (by omega) hw h₁ h₂ hj
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have hl : a+E+8 ≤ 2^j := (Nat.le_add_right _ _).trans j.lt_two_pow_self.le
  apply epf_grant hts (by omega : t+2^(j+W) ≤ s) (by omega)
  rcases hh with hh|hh
  · exact Or.inl (ht _ _ hl hr (by omega) hh)
  · exact Or.inr (hs _ _ hl hr (by omega) hh)

end EPFScore

section EPFAcross
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i K : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}

noncomputable def epfRepeat (V : Finset ℕ) (N : ℕ) :=
  V.filter fun t => ∃ s, epfConsec V t s ∧ epfTier (N-t) = epfTier (N-s)

lemma epf_repeat_mem (ht : t ∈ V) (hs : s ∈ V) (h : t < s)
    (he : epfTier (N-t) = epfTier (N-s)) : t ∈ epfRepeat V N := by
  let Z := V.filter fun i => t < i
  have hz : s ∈ Z := mem_filter.mpr ⟨hs,h⟩
  let z := Z.min' ⟨s,hz⟩
  have h₁ : z ∈ Z := min'_mem _ _
  have h₂ : z ≤ s := min'_le _ _ hz
  obtain ⟨hz',h₃⟩ := mem_filter.mp h₁
  refine mem_filter.mpr ⟨ht,z,⟨ht,hz',h₃,fun i hi hti => min'_le Z i
    (mem_filter.mpr ⟨hi,hti⟩)⟩,?_⟩
  exact le_antisymm (he.le.trans (epf_tier_mono (by omega : N-s ≤ N-z)))
    (epf_tier_mono (by omega : N-z ≤ N-t))

lemma epf_repeat_card (hV : V ⊆ Ico u N) :
    V.card ≤ (epfRepeat V N).card + (epfTier (N-u)+1) := by
  let P := V \ epfRepeat V N
  have hp (t) (ht : t ∈ P) : epfTier (N-t) ∈ range (epfTier (N-u)+1) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (hV (mem_sdiff.mp ht).1)
    exact mem_range.mpr (Nat.lt_succ_of_le (epf_tier_mono (by omega : N-t ≤ N-u)))
  have hi : Set.InjOn (fun t => epfTier (N-t)) P := by
    intro t ht s hs he
    obtain ⟨ht',ht''⟩ := mem_sdiff.mp ht
    obtain ⟨hs',hs''⟩ := mem_sdiff.mp hs
    exact le_antisymm (not_lt.mp (fun h => hs'' (epf_repeat_mem hs' ht' h he.symm)))
      (not_lt.mp (fun h => ht'' (epf_repeat_mem ht' hs' h he)))
  have hc := card_le_card_of_injOn _ hp hi
  rw [card_range] at hc
  change (V \ epfRepeat V N).card ≤ _ at hc
  rw [card_sdiff_of_subset (show epfRepeat V N ⊆ V from filter_subset _ _)] at hc
  omega

lemma epf_repeat_score (hV : V ⊆ Ico u N)
    (h : ∀ t s, epfConsec V t s → epfTier (N-t) = epfTier (N-s) →
        K ≤ epfScore V U N false t + epfScore V U N true s) :
    K*V.card ≤ 64*(V.card+U.card)+K*(epfTier (N-u)+1) := by
  let Q := epfRepeat V N
  choose! f hf he using fun t (ht : t ∈ Q) => (mem_filter.mp ht).2
  have hi : Set.InjOn f Q := by
    intro t ht s hs hh
    exact (hf t ht).left (by rw [hh]; exact hf s hs)
  have h₁ : ∑ t ∈ Q, epfScore V U N false t ≤ 32*(V.card+U.card) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans
      (epf_score_sum _ _ _ _)
  have hs : Q.image f ⊆ V := by
    intro s hh
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hh
    exact (hf t ht).2.1
  have h₂ : ∑ t ∈ Q, epfScore V U N true (f t) ≤ 32*(V.card+U.card) := by
    rw [← sum_image hi]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)).trans
      (epf_score_sum _ _ _ _)
  have h₃ := sum_le_sum (s:=Q) fun t ht => h _ _ (hf t ht) (he t ht)
  rw [sum_const,smul_eq_mul,mul_comm Q.card,sum_add_distrib] at h₃
  have h₄ := Nat.mul_le_mul_left K (epf_repeat_card hV)
  change K*V.card ≤ K*(Q.card + _) at h₄
  rw [mul_add] at h₄
  omega

lemma epfAxes.across (H : epfAxes a b) (E K : ℕ) :
    ∃ G : ℕ, 1 ≤ G ∧ ∀ {U V : Finset ℕ} {u N : ℕ}, V ⊆ Ico u N →
      (∀ t ∈ V, epfCreditor a b E U N t) →
      (∀ t ∈ V, ∀ s ∈ V, t < s → t+G ≤ s) →
      K*V.card ≤ 64*(V.card+U.card)+K*(epfTier (N-u)+1) := by
  obtain ⟨Y,hY,hh⟩ := H.large_score E K
  refine ⟨2^(2*Y),Nat.two_pow_pos _,?_⟩
  intro U V u N hV hu hs
  apply epf_repeat_score hV
  intro t s hts he
  have h₁ := hs t hts.1 s hts.2.1 hts.2.2.1
  have h₂ := (mem_Ico.mp (hV hts.2.1)).2.le
  by_contra hn
  refine (epf_tier_drop hY (by omega : 2^(2*Y) ≤ s-t) h₂ ?_).ne he.symm
  exact fun y hy h₃ h₄ h₅ => hn (hh hts (hu _ hts.1) (hu _ hts.2.1) y hy h₃ h₄ h₅)

lemma epfAxes.across_real (H : epfAxes a b) (E : ℕ) (he : 0 < ε) :
    ∃ G : ℕ, 1 ≤ G ∧ ∀ {U V : Finset ℕ} {u N : ℕ}, V ⊆ Ico u N →
      (∀ t ∈ V, epfCreditor a b E U N t) →
      (∀ t ∈ V, ∀ s ∈ V, t < s → t+G ≤ s) →
      (V.card:ℝ) ≤ ε*U.card+16*epfLL (N-u) := by
  obtain ⟨K,hK⟩ := exists_nat_ge (max 128 (128/ε))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hK
  rw [div_le_iff₀ he] at h₂
  have hp : (0:ℝ) < K := by linarith
  obtain ⟨G,hG,hh⟩ := H.across E K
  refine ⟨G,hG,?_⟩
  intro U V u N hV hu hs
  have h₃ : (K:ℝ)*V.card ≤ 64*(V.card+U.card)+K*(epfTier (N-u)+1) := by
    exact_mod_cast hh hV hu hs
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) V.card),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_left (epf_tier_bound (N-u)) hp.le]

end EPFAcross

section EPFWindows
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i K : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε : ℝ} {G : ℕ → ℝ}
    {ι : Type} {I : Finset ι} {lo hi : ι → ℕ}

structure epfWindows (I : Finset ι) (lo hi : ι → ℕ) (u N : ℕ) : Prop where
  range : ∀ i ∈ I, u ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ N
  apart : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i

lemma epfWindows.unique (h : epfWindows I lo hi u N)
    {i j : ι} (hi' : i ∈ I) (hj : j ∈ I) (ht : t ∈ Ico (lo i) (hi i))
    (hs : s ∈ Ico (lo j) (hi j)) (hts : t ≤ s) (hsi : s < hi i) :
    i = j := by
  by_contra hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp ht
  obtain ⟨hl',hu'⟩ := mem_Ico.mp hs
  have hh := h.apart i hi' j hj hn
  omega

lemma epfWindows.total (h : epfWindows I lo hi u N) (V : ι → Finset ℕ)
    (hv : ∀ i ∈ I, V i ⊆ Ico (lo i) (hi i)) :
    ∑ i ∈ I, ((V i).card:ℝ) = (I.biUnion V).card := by
  have hd : (I:Set ι).PairwiseDisjoint V := by
    intro i hi' j hj hn
    exact disjoint_left.mpr fun t ht hs => hn (h.unique hi' hj (hv _ hi' ht)
      (hv _ hj hs) le_rfl (mem_Ico.mp (hv _ hi' ht)).2)
  rw [card_biUnion hd,Nat.cast_sum]

lemma epfWindows.charge (h : epfWindows I lo hi u N) (U : Finset ℕ) :
    ∑ i ∈ I, epfCount U (lo i) (hi i) ≤ U.card := by
  have hh := h.total (fun i => epfSlice U (lo i) (hi i)) (fun _ _ => filter_subset _ _)
  unfold epfCount
  rw [hh]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  obtain ⟨i,hi,ht⟩ := mem_biUnion.mp ht
  exact (epf_slice_mem.mp ht).2.2

def epfTrim (U : Finset ℕ) (v K : ℕ) := U.filter fun t => t+K ≤ v

lemma epf_trim (h : T ⊆ Ico u v) (K : ℕ) :
    (T.card:ℝ) ≤ (epfTrim T v K).card+K := by
  have hh : T ⊆ epfTrim T v K ∪ Ico (v-K) v := by
    intro t ht
    obtain ⟨hl,hu⟩ := mem_Ico.mp (h ht)
    by_cases hn : t+K ≤ v
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,hn⟩)
    exact mem_union_right _ (mem_Ico.mpr ⟨by omega,hu⟩)
  have hc := (card_le_card hh).trans (card_union_le _ _)
  rw [Nat.card_Ico] at hc
  exact_mod_cast hc.trans (Nat.add_le_add_left (show v-(v-K) ≤ K by omega) _)

lemma epf_nearby_apart (h : ∀ y : ℕ, Y ≤ y → t+2^y ≤ s → s ≤ t+2^(2*(y+1)) →
    s+2^y ≤ v → False) (hm : t + 2^(2*Y) ≤ s) (hs : s+K ≤ v) : t+K ≤ s := by
  by_contra! hK
  let y := Nat.log 2 (s-t)/2
  have hp := Nat.two_pow_pos (2*Y)
  have hY : Y ≤ y := by
    have hh := (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (by omega : s-t ≠ 0)).mpr (by omega : 2^(2*Y) ≤ s-t)
    dsimp [y]
    omega
  have h₃ : 2^y ≤ s-t := by
    exact (Nat.pow_le_pow_right (by decide) (by dsimp [y]; omega :
      y ≤ Nat.log 2 (s-t))).trans (Nat.pow_log_le_self _ (by omega))
  have h₄ : s-t ≤ 2^(2*(y+1)) := by
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [y]; omega))
  exact h y hY (by omega) (by omega) (by omega)

end EPFWindows

section EPFTogether
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i K : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε η : ℝ} {G : ℕ → ℝ}
    {ι : Type} {I : Finset ι} {lo hi : ι → ℕ}

lemma epfAxes.cross_count (H : epfAxes a b) (E : ℕ) (hD : 0 < D) (he : 0 < η) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {U V : Finset ℕ} {u N : ℕ}, V ⊆ Ico u N →
      (∀ t ∈ V, epfCreditor a b E U N t) →
      (∀ t ∈ V, ∀ s ∈ V, t+D ≤ s → t+K ≤ s) →
      (V.card:ℝ) ≤ η*U.card + 16*D*epfLL (N-u) := by
  obtain ⟨K,hK,hh⟩ := H.across_real E (by positivity : 0 < η/D)
  refine ⟨K,hK,?_⟩
  intro U V u N hV hu hs
  have hc := epf_clock_sum V (range D) (fun t r => t % D=r) (fun _ => 1)
    (fun _ _ => zero_le_one) (fun t _ => ⟨t % D,mem_range.mpr (Nat.mod_lt _ hD),rfl⟩)
    (D:=η/D*U.card+16*epfLL (N-u)) (by
      intro i _
      let Z := V.filter fun t => t % D=i
      have hZ : Z ⊆ V := filter_subset _ _
      have hh' := hh (Subset.trans hZ hV) (fun _ h => hu _ (hZ h)) (by
        intro t ht s hs' hts
        have hm := (mem_filter.mp ht).2.trans (mem_filter.mp hs').2.symm
        have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hts) ((Nat.modEq_iff_dvd' hts.le).mp hm)
        exact hs t (hZ ht) s (hZ hs') (by omega))
      rw [sum_const,nsmul_eq_mul,mul_one]
      refine le_trans ?_ hh'
      exact Nat.cast_le.mpr (card_le_card (by intro t ht; simpa [Z] using ht)))
  rw [card_range,sum_const,nsmul_eq_mul,mul_one,mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity)] at hc
  linarith

lemma epfWindows.joint (h : epfWindows I lo hi u N)
    (V : ι → Finset ℕ) (hv : ∀ i ∈ I, V i ⊆ Ico (lo i) (hi i))
    (h₁ : ∀ i ∈ I, ∀ t ∈ V i, epfCreditor a b E U N t)
    (h₂ : ∀ i ∈ I, ∀ t ∈ V i, ∀ s ∈ V i, ∀ y : ℕ, Y ≤ y →
      t+2^y ≤ s → s ≤ t+2^(2*(y+1)) → s+2^y ≤ hi i → False)
    (h₃ : ∀ {V : Finset ℕ}, V ⊆ Ico u N → (∀ t ∈ V, epfCreditor a b E U N t) →
      (∀ t ∈ V, ∀ s ∈ V, t+2^(2*Y) ≤ s → t+K ≤ s) →
      (V.card:ℝ) ≤ η*U.card + 16*((2^(2*Y):ℕ):ℝ)*epfLL (N-u)) :
    ∑ i ∈ I, ((V i).card:ℝ) ≤ η*U.card + 16*((2^(2*Y):ℕ):ℝ)*epfLL (N-u)+I.card*K := by
  let W := fun i => epfTrim (V i) (hi i) K
  have hw (i) (hi' : i ∈ I) : W i ⊆ Ico (lo i) (hi i) :=
    fun _ ht => hv i hi' (mem_filter.mp ht).1
  have hm := sum_le_sum (s:=I) fun i hi' => epf_trim (hv i hi') K
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,h.total W hw] at hm
  refine hm.trans (add_le_add ?_ le_rfl)
  apply h₃
  · intro t ht
    obtain ⟨i,hi',ht⟩ := mem_biUnion.mp ht
    obtain ⟨h₄,_,h₅⟩ := h.range i hi'
    obtain ⟨h₆,h₇⟩ := mem_Ico.mp (hw i hi' ht)
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro t ht
    obtain ⟨i,hi',ht⟩ := mem_biUnion.mp ht
    exact h₁ _ hi' _ (mem_filter.mp ht).1
  intro t ht s hs hts
  obtain ⟨i,hi',ht⟩ := mem_biUnion.mp ht
  obtain ⟨j,hj,hs⟩ := mem_biUnion.mp hs
  rcases le_or_gt (hi i) s with hsi|hsi
  · exact (mem_filter.mp ht).2.trans hsi
  have hh := Nat.two_pow_pos (2*Y)
  obtain rfl := h.unique hi' hj (hw _ hi' ht) (hw _ hj hs) (by omega) hsi
  exact epf_nearby_apart (h₂ _ hi' _ (mem_filter.mp ht).1 _ (mem_filter.mp hs).1)
    hts (mem_filter.mp hs).2

end EPFTogether

section EPFGlobal
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i K : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε η : ℝ} {G : ℕ → ℝ}
    {ι : Type} {I : Finset ι} {lo hi : ι → ℕ}

lemma epf_union_active (a b k E J : ℕ) (C : Finset α) (H : epfAxes a b)
    (he : 0 < ε) (hη : 0 < η) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type} {I : Finset ι} {lo hi : ι → ℕ} {U : Finset ℕ}
      {u N : ℕ} {S : ι → Finset ℝ} {G : ι → ℕ → ℝ} {T : ι → Finset ℕ},
      epfWindows I lo hi u N →
      (∀ i ∈ I, Nonempty (epfRoute a b k E U (lo i) N (S i) C)) →
      (∀ i ∈ I, epfActive (G i) (lo i) (hi i) (S i) U (T i) J (epfGamma C k) ε) →
      ∑ i ∈ I, epfCount (epfTwice (lo i) (hi i) U (T i) ε) (lo i) (hi i) ≤
        η*U.card + L*(epfLL (N-u)+I.card) := by
  obtain ⟨Y,hY,hd⟩ := epf_apart a b k E J C H he
  let D := 2^(2*Y)
  obtain ⟨K,hK,hc⟩ := H.cross_count E (D:=D) (by unfold D; positivity) hη
  let L := 16*D+(K:ℝ)
  have hl : 1 ≤ L := by dsimp [L]; linarith [show (1:ℝ) ≤ K by exact_mod_cast hK]
  refine ⟨L,hl,?_⟩
  intro ι I lo hi U u N S G T hw hf ha
  let V := fun i => epfTwice (lo i) (hi i) U (T i) ε
  have hh (i) (hi' : i ∈ I) : epfWits (lo i) (hi i) (S i) (V i) :=
    (ha i hi').wits.subset (epf_twice_sub he)
  have hv (i) (hi' : i ∈ I) : V i ⊆ Ico (lo i) (hi i) :=
    fun t ht => mem_Ico.mpr ⟨(hh i hi' t ht).1,(hh i hi' t ht).2.1⟩
  have h₁ (i) (hi' : i ∈ I) (t) (ht : t ∈ V i) : epfCreditor a b E U N t := by
    obtain ⟨F⟩ := hf i hi'
    exact F.creditor H (hh _ hi') ht
  have h₂ (i) (hi' : i ∈ I) (t) (ht : t ∈ V i) (s) (hs : s ∈ V i)
      (y : ℕ) (hy : Y ≤ y) (h₁ : t+2^y ≤ s) (h₂ : s ≤ t+2^(2*(y+1)))
      (h₃ : s+2^y ≤ hi i) : False := by
    obtain ⟨F⟩ := hf i hi'
    exact hd F (hw.range i hi').2.2 (ha i hi') t ht s hs y hy h₁ h₂ h₃
  have h₃ := hw.joint V hv h₁ h₂ hc
  refine (sum_le_sum (s:=I) fun i _ => epf_count_card (V i) (lo i) (hi i)).trans
    (h₃.trans ?_)
  dsimp [L,D]
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (zero_le_one.trans (epf_ll_one (N-u))),
    show (0:ℝ) ≤ ((2^(2*Y):ℕ):ℝ)*I.card by positivity]

end EPFGlobal

section EPFFullCost
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i K : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε η : ℝ} {G : ℕ → ℝ}
    {ι : Type} {I : Finset ι} {lo hi : ι → ℕ}

lemma epfGauge.steps (hg : epfGauge u v S G) (ht : u ≤ t) (hn : t+n ≤ v) :
    G (t+n)-G t ≤ 11*n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc] at hn ⊢
    rw [Nat.cast_succ]
    linarith [ih (by omega),hg.step (by omega : u ≤ t+n) hn]

lemma epfRoute.span_count (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (ht : u ≤ t) (hn : t+(n+E) ≤ N) (Q : Finset ℝ) (hq : Q ⊆ S)
    (h₁ : epfSep (t+n) Q) (h₂ : epfSpan t Q) :
    (Q.card:ℝ) ≤ Real.exp ((epfBoxes a).card+C.card*k*epfCount U t (t+(n+E))) := by
  rcases Q.eq_empty_or_nonempty with rfl|⟨z,hz⟩
  · rw [card_empty,Nat.cast_zero]; exact (Real.exp_pos _).le
  let f := fun x => (epfTick a t (x-z),F.tag t (n+E) x)
  have he (x) (hx : x ∈ Q) : f x ∈ epfBoxes a ×ˢ S.image (F.tag t (n+E)) :=
    mem_product.mpr ⟨epf_tick_mem H.left le_rfl (h₂ _ hx _ hz),mem_image_of_mem _ (hq hx)⟩
  have hi : Set.InjOn f Q := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    have hh := epf_tick_close he₁
    rw [mul_sub,mul_sub,sub_sub_sub_cancel_right] at hh
    have hh' := epf_small_mod (F.near t t (n+E) _ (hq hx) _ (hq hy) he₂ a (by simp)) hh
    rw [← mul_sub,abs_mul,Nat.abs_cast,pow_add] at hh'
    have h₃ := h₁ _ hx _ hy hn
    rw [pow_add] at h₃
    have h₄ := mul_le_mul_of_nonneg_left (epfQ_ge_real H.left t)
      (by positivity : 0 ≤ (2:ℝ)^n*2^E*|x-y|)
    linarith [mul_lt_mul_of_pos_right h₃ (by positivity : 0 < (2:ℝ)^E),
      show (E:ℝ) < 2^E by exact_mod_cast E.lt_two_pow_self]
  have hc := card_le_card_of_injOn f he hi
  rw [card_product] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_mul,Real.exp_add]
  exact mul_le_mul (by linarith [Real.add_one_le_exp (epfBoxes a).card]) (F.fixed ht hn)
    (Nat.cast_nonneg _) (Real.exp_pos _).le

lemma epfRoute.cost (F : epfRoute a b k E U u N S C) (H : epfAxes a b)
    (hg : epfGauge u v S G) (ht : u ≤ t) (hn : t+n ≤ v) (hv : v ≤ N) :
    G (t+n)-G t ≤ (epfBoxes a).card + 11*E + C.card*k*epfCount U t (t+n) := by
  rcases le_total n E with h|h
  · have hh := epf_count_nonneg U t (t+n)
    have h₁ := hg.steps ht hn
    linarith [show (n:ℝ) ≤ E by exact_mod_cast h,
      show 0 ≤ (C.card:ℝ)*k*epfCount U t (t+n) by positivity]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  have hh : G (t+m)-G t ≤ (epfBoxes a).card+C.card*k*epfCount U t (t+(m+E)) := by
    rw [← Real.exp_le_exp]
    exact hg.bound _ _ ht (by omega) (by omega) _
      (F.span_count H ht (hn.trans hv))
  have h₁ := hg.steps (by omega : u ≤ t+m) (by omega : t+m+E ≤ v)
  rw [← Nat.add_assoc t m E]
  rw [← Nat.add_assoc t m E] at hh
  linarith

noncomputable def epfTax (C : Finset α) (k : ℕ) := 2*((C.card:ℝ)*k+1)

noncomputable def epfLevy (U V : Finset ℕ) (C : Finset α) (k : ℕ) (ε : ℝ) (t : ℕ) :=
  ε*epfAt U t + epfTax C k*epfAt V t

lemma epf_tax_pos (C : Finset α) (k : ℕ) : 0 < epfTax C k := by unfold epfTax; positivity

lemma epf_levy_ge (U V : Finset ℕ) (C : Finset α) (k : ℕ) (ε : ℝ) (t : ℕ) :
    ε*epfAt U t ≤ epfLevy U V C k ε t :=
  le_add_of_nonneg_right (mul_nonneg (epf_tax_pos _ _).le (epf_at_nonneg _ _))

lemma epf_levy_sum (U V : Finset ℕ) (C : Finset α) (k : ℕ) (ε : ℝ) (u v : ℕ) :
    ∑ i ∈ Ico u v, epfLevy U V C k ε i = ε*epfCount U u v + epfTax C k*epfCount V u v := by
  simp only [epfLevy,sum_add_distrib,← mul_sum,epf_count_sum]

end EPFFullCost

section EPFLevy
open Finset Filter
open scoped Classical

variable {a b k E t s u v N n m l R h J A D W Y i K : ℕ} {S : Finset ℝ} {U T V : Finset ℕ}
    {α : Type} [Zero α] {C : Finset α} {x y : ℝ} {ε η γ : ℝ} {G : ℕ → ℝ}
    {ι : Type} {I : Finset ι} {lo hi : ι → ℕ}

def epfOrdinary (U V : Finset ℕ) (u v J : ℕ) (γ : ℝ) : Prop :=
  ∀ t, u ≤ t → ∀ n : ℕ, J ≤ n → t+n ≤ v →
    epfCount U t (t+n) ≤ γ*n + epfCount V t (t+n)

lemma epfRoute.active (F : epfRoute a b k E U u N S C) (H : epfAxes a b) (hv : v ≤ N)
    (hg : epfGauge u v S G) (he : 0 < ε) (hγ : 0 < γ) (hJ : J ≤ K)
    (hK : (epfBoxes a).card + 11*E ≤ γ/2*K) (ho : epfOrdinary U V u v J (γ/4)) :
    epfActive G u v S U (epfGood u v G (epfLevy U V C k ε)) K γ ε := by
  apply epf_good_active hg (epf_levy_ge _ _ _ _ _) he
  intro t ht n hn ht'
  obtain ⟨hl,hu,hh⟩ := epf_good_mem.mp ht
  rcases Nat.eq_zero_or_pos n with rfl|hp
  · simp [epf_count_sum]
  specialize hh _ (by omega : t < t+n) ht'
  rw [epf_levy_sum,epfTax] at hh
  have h₀ := F.cost H hg hl ht' hv
  have h₁ := hK.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))
  have h₂ := ho t hl n (hJ.trans hn) ht'
  by_contra! h
  have h₃ : epfCount U t (t+n) ≤ 2*epfCount V t (t+n) := by
    linarith [epf_count_nonneg U t (t+n)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (C.card:ℝ)*k)
  linarith [mul_nonneg he.le (epf_count_nonneg U t (t+n))]

lemma epf_levy_bound (hg : epfGauge u v S G) (U V : Finset ℕ) (C : Finset α) (k : ℕ)
    (he : 0 < ε) (hu : u ≤ v) :
    G v - G u ≤ 3*ε*epfCount U u v + epfTax C k*epfCount V u v +
    11 * epfCount (epfTwice u v U (epfGood u v G (epfLevy U V C k ε)) ε) u v := by
  have hh := epf_good_master (U:=U) hg (f:=epfLevy U V C k ε)
    (fun t => (mul_nonneg he.le (epf_at_nonneg _ _)).trans (epf_levy_ge _ _ _ _ _ _)) he hu
  rw [epf_levy_sum] at hh
  linarith

lemma epf_levy_all (a b k E J : ℕ) (C : Finset α) (H : epfAxes a b) (he : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ {ι : Type} {I : Finset ι} {lo hi : ι → ℕ} {U V : Finset ℕ}
      {u N : ℕ} {S : ι → Finset ℝ} {G : ι → ℕ → ℝ},
      epfWindows I lo hi u N →
      (∀ i ∈ I, Nonempty (epfRoute a b k E U (lo i) N (S i) C)) →
      (∀ i ∈ I, epfGauge (lo i) (hi i) (S i) (G i)) →
      (∀ i ∈ I, epfOrdinary U V (lo i) (hi i) J (epfGamma C k/4)) →
      ∑ i ∈ I, (G i (hi i)-G i (lo i)) ≤ ε*U.card + epfTax C k*V.card +
        L*(epfLL (N-u)+I.card) := by
  have hp := epf_gamma_pos C k
  obtain ⟨K',hK'⟩ := exists_nat_ge (((epfBoxes a).card + 11*E)/(epfGamma C k/2))
  rw [div_le_iff₀ (by positivity),mul_comm (K':ℝ)] at hK'
  let K := max J K'
  have hK := hK'.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_max_right J K'))
    (by positivity))
  have hd : 0 < ε/14 := by positivity
  obtain ⟨L,hL,hg⟩ := epf_union_active a b k E K C H hd hd
  refine ⟨11*L,by linarith,?_⟩
  intro ι I lo hi U V u N S G hw hf ha ho
  let T := fun i => epfGood (lo i) (hi i) (G i) (epfLevy U V C k (ε/14))
  have h₁ (i) (hi' : i ∈ I) :
      epfActive (G i) (lo i) (hi i) (S i) U (T i) K (epfGamma C k) (ε/14) := by
    obtain ⟨F⟩ := hf i hi'
    exact F.active H (hw.range _ hi').2.2 (ha i hi') hd hp (le_max_left _ _) hK (ho i hi')
  have h₂ := hg hw hf h₁
  refine (sum_le_sum (s:=I) fun i hi' => epf_levy_bound (ha i hi') U V C k hd
    (hw.range i hi').2.1).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  dsimp only [T] at h₂
  linarith [mul_le_mul_of_nonneg_left (hw.charge U) he.le,
    mul_le_mul_of_nonneg_left (hw.charge V) (epf_tax_pos C k).le]

end EPFLevy
