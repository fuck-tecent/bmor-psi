import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part022

section
open Real

section

variable {c : SqPrSizes}

lemma SqPrSized.v (h : SqPrSized c) : 2 ≤ c.sample.v := by
  simp only [SqPrSizes.sample]
  linarith [h.large]

lemma SqPrSized.h (h : SqPrSized c) : exp c.x ≤ c.plan.h :=
  exp_le_exp.mpr (by linarith [h.x0])

lemma SqPrSized.positions (h : SqPrSized c) : (c.N:ℝ) ≤ exp (c.plan.h*c.sample.v/8) := by
  refine h.list.trans (exp_le_exp.mpr ?_)
  have hz : 0 ≤ c.plan.h := (exp_pos _).le
  have hh := h.L.trans h.h
  linarith only [hh,le_mul_of_one_le_right hz (show 1 ≤ c.sample.v by linarith [h.v])]

lemma SqPrSized.rare (h : SqPrSized c) :
    c.plan.k * c.q * c.plan.E ≤ c.sample.e * c.d * c.sample.a := by
  simp only [SqPrSizes.plan,SqPrSizes.sample,← h.scale]
  calc
    _ = c.q * c.s^2 * (exp (100*c.x) * exp (-1400*c.x)) := by ring
    _ ≤ c.q * c.s^2 * (exp (-40*c.x) * exp (-1002*c.x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith [h.x0]
    _ = _ := by ring

lemma SqPrSized.bins_min (h : SqPrSized c) : 2100*c.x ≤ (c.sample.bins:ℝ) := by
  have h0 : (2:ℝ)^15 ≤ exp ((15:ℕ)*(1:ℝ)) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _
  norm_num at h0
  have h1 := h0.trans (exp_le_exp.mpr (by linarith [h.large] : 15 ≤ c.x/2))
  have h2 := add_one_le_exp (c.x/2)
  have he : exp (c.x/2) * exp (c.x/2) = exp c.x := by
    rw [← exp_add,add_halves]
  simp only [SqPrSizes.sample]
  have h3 := mul_le_mul h1 h2 (by linarith [h.large]) (exp_pos _).le
  linarith only [h3,he,Nat.lt_floor_add_one (exp c.x),h.large]

lemma SqPrSized.bins (h : SqPrSized c) : c.plan.U < SqPrDya c.sample.a c.sample.bins := by
  have h2 : exp (1/2) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [SqPr_exp_sq,show (2:ℝ)*(1/2)=1 by norm_num]
    linarith [exp_one_lt_three]
  have h3 := pow_le_pow_left₀ (exp_pos _).le h2 c.sample.bins
  rw [← exp_nat_mul] at h3
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h3 (exp_pos _).le)
  change exp ((-1000/6)*c.x) < exp (-1002*c.x) * _
  rw [← exp_add,exp_lt_exp]
  linarith [h.bins_min,h.x0]

lemma SqPrSized.budget (h : SqPrSized c) :
    c.q * c.sample.a + c.sample.bins * (2*c.sample.e) ≤ exp (-c.x)/2 := by
  simp only [SqPrSizes.sample,h.draws]
  have ha : exp (1000*c.x) * exp (-1002*c.x) = exp (-2*c.x) := by
    rw [← exp_add]
    congr 1
    ring
  have hb : (⌊exp c.x⌋₊:ℝ) * (2*exp (-40*c.x)) ≤ 2*exp (-2*c.x) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith [h.x0]
  have hc : 6*exp (-2*c.x) ≤ exp (-c.x) := by
    refine (mul_le_mul_of_nonneg_right (by linarith [h.X] : 6 ≤ exp c.x) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  linarith

lemma SqPrSized.delta (h : SqPrSized c) : exp (-c.x) ≤ c.plan.δ := by
  simp only [SqPrSizes.plan,exp_neg]
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h.X])

lemma SqPrSized.grid (h : SqPrSized c) : 2*(1+c.sample.R) ≤ exp (c.sample.C-1) := by
  have h2 : 4 ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_gt_two]
  simp only [SqPrSizes.sample]
  rw [show 1000*c.x + 3 - 1 = 2 + 1000*c.x by ring,exp_add,← h.draws]
  linarith only [h.q1,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg c.q)]

lemma SqPrSized.few (h : SqPrSized c) :
    6 * (c.sample.r:ℝ) * (c.sample.r * (2 * (c.sample.repeats:ℝ)))^2 ≤ c.q := by
  have hr : (c.sample.r:ℝ) ≤ exp (100*c.x) := Nat.floor_le (exp_pos _).le
  rw [h.draws]
  calc
    _ = 2400 * (c.sample.r:ℝ)^2 * c.sample.r := by
      simp only [SqPrSizes.sample]
      push_cast
      ring
    _ ≤ exp c.x * exp (100*c.x)^2 * exp (100*c.x) := by
      have hh : 2400 ≤ exp c.x := by linarith only [h.X]
      gcongr
    _ ≤ _ := by
      simp only [SqPr_exp_sq,← exp_add,exp_le_exp]
      linarith [h.x0]

theorem SqPrSized.sampling (h : SqPrSized c) : SqPrSampling c.plan c.sample c.d c.q c.N := by
  have hx := h.x0
  refine ⟨h.norm,h.scale,(one_le_exp hx.le).trans h.h,rfl,h.v,?_,h.positions,
    exp_pos _,exp_pos _,?_,h.rare,h.bins,h.budget.trans (by gcongr; exact h.delta),le_rfl,
    ?_,(show 0 < (c.q:ℝ) by linarith [h.q1]),?_,h.grid,h.list,h.entropy,h.few⟩
  · rw [h.draws,exp_le_exp]
    simp only [SqPrSizes.sample]
    linarith
  · simp only [SqPrSizes.plan,SqPrSizes.sample,← exp_add,exp_le_exp]
    linarith
  · refine (mul_le_mul_of_nonneg_right h.L (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact (exp_le_one_iff.mpr (by linarith)).trans (by norm_num)
  · simp only [SqPrSizes.sample,SqPrSizes.plan,pow_two]
    exact mul_le_mul_of_nonneg_left h.radius (Nat.cast_nonneg _)



theorem SqPrSized.strong {W D A : Type*} [Fintype D] [Fintype A]
    (h : SqPrSized c) (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q)
    {i : W → D → A} {b : W → D → ℝ} (hr : SqPrReady c.plan i b)
    {δ : ℝ} (hδ : exp (-c.x) ≤ δ) :
    SqPrStrong i b c.plan.U c.plan.E δ 1024 := by
  have hs := h.sampling
  have ha := SqPr_strong_of_inc (δ := δ) hr.2.1 hr.1 (exp_pos _).le (exp_pos _).le (by norm_num)
    hs.a hs.e hs.cut (by rw [hd,hq]; exact h.rare) h.bins
    (by rw [hq]; exact h.budget.trans (by gcongr))
  norm_num at ha
  exact ha

end
end




section
open Real

section

variable {c : SqPrSizes}

lemma SqPrSized.S_cost (h : SqPrSized c) {X u : ℝ} (hx : X ≤ c.s^2 * exp u) :
    1024 * c.q * X / c.plan.δ^2 ≤ c.d * exp (c.x+u) := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by positivity))
    (sq_nonneg _)).trans ?_
  change _ / (1/60 : ℝ)^2 ≤ _
  rw [← h.scale,exp_add]
  have hc : 3686400 ≤ exp c.x := by linarith only [h.X]
  have hh := mul_le_mul_of_nonneg_left hc
    (show 0 ≤ c.q * c.s^2 * exp u by positivity)
  calc
    _ = c.q * c.s^2 * exp u * 3686400 := by ring
    _ ≤ _ := hh.trans (le_of_eq (by ring))

lemma SqPrSized.step (h : SqPrSized c) :
    c.plan.step c.q ≤ c.d * exp (-1101*c.x) := by
  refine (h.S_cost (h.orig_sq h.small)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  linarith [h.x0]

lemma SqPrSized.omitted_words (h : SqPrSized c) :
    64 * c.plan.z / c.plan.y ≤ c.d * exp (-1101*c.x) := by
  simp only [SqPrSizes.plan]
  rw [div_le_iff₀ (exp_pos _),mul_left_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (by linarith only [h.X] : 64 ≤ exp c.x)
    (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith [h.x0]

lemma SqPrSized.direction_words (h : SqPrSized c) :
    c.plan.N * (1024 * c.q * (c.plan.scale^2 * (c.plan.R*c.plan.M)) / c.plan.δ^2) ≤
      c.d * exp (-1101*c.x) := by
  refine (mul_le_mul_of_nonneg_left (h.S_cost h.dir_sq) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (SqPrSized.dirs c) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [h.x0]

lemma SqPrSized.loss (h : SqPrSized c) :
    2 * c.plan.loss c.q + c.plan.step c.q ≤ c.d * exp (-1100*c.x) := by
  have hh : 5 * (c.d * exp (-1101*c.x)) ≤ c.d * exp (-1100*c.x) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    refine (mul_le_mul_of_nonneg_right (by linarith only [h.X] : 5 ≤ exp c.x)
      (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  unfold SqPrPlan.loss
  linarith only [h.step,h.omitted_words,h.direction_words,hh]

lemma SqPrSized.n (h : SqPrSized c) : 16*(c.d:ℝ) ≤ c.n := by
  have h1 : 1 ≤ 1000*c.x+3 := by linarith only [h.x0]
  linarith only [le_mul_of_one_le_right (Nat.cast_nonneg c.d) h1,h.entropy]

lemma SqPrSized.size (h : SqPrSized c) : 2*c.plan.loss c.q + c.plan.step c.q ≤ c.n/16 := by
  have h1 : exp (-1100*c.x) ≤ 1 := exp_le_one_iff.mpr (by linarith only [h.x0])
  refine h.loss.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) h1).trans ?_)
  linarith only [h.n]

lemma SqPrSized.deletions (h : SqPrSized c) :
    2*c.plan.loss c.q ≤ c.d * (c.q:ℝ)^(-(11/10:ℝ)) := by
  rw [h.rpow,show 1000*(-(11/10:ℝ)) = -1100 by norm_num]
  exact (le_add_of_nonneg_right h.valid.step0).trans h.loss

lemma SqPrSized.target (h : SqPrSized c) :
    2*c.plan.loss c.q ≤ c.d * (c.q:ℝ)^(-(9/10:ℝ)) := by
  refine h.deletions.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le h.q1 (by norm_num)

end
end





section
open Real

section

variable {c : SqPrSizes}

lemma SqPrSized.d0 (h : SqPrSized c) : 0 < (c.d:ℝ) := zero_lt_one.trans_le h.d1

lemma SqPrSized.incidence_failure (h : SqPrSized c) :
    c.d * (c.N:ℝ) * exp (-(c.plan.h*c.sample.v/8)) ≤ 1/c.d := by
  rw [le_div_iff₀ h.d0]
  have hv : 100 ≤ c.sample.v := by
    simp only [SqPrSizes.sample]
    linarith only [h.large]
  have ht := mul_le_mul h.h hv (by norm_num) (le_trans (exp_pos _).le h.h)
  calc
    _ ≤ exp (exp c.x) * exp (c.L/8) * exp (-(c.plan.h*c.sample.v/8)) * exp (exp c.x) := by
      have hd := h.maximum
      have hN := h.list
      gcongr
    _ ≤ _ := by
      simp only [← exp_add]
      exact exp_le_one_iff.mpr (by linarith only [ht,h.L,h.X])

lemma SqPrSized.few_failure (h : SqPrSized c) :
    (c.N:ℝ)^2 * (((2:ℝ)*c.q)^2/c.d)^c.sample.repeats ≤ 1/c.d := by
  have hd := h.d0
  have hq : (4:ℝ)^10 ≤ c.q := by
    rw [h.draws]
    refine le_trans (b := exp c.x) (by norm_num; linarith only [h.X]) ?_
    exact exp_le_exp.mpr (by linarith only [h.x0])
  have hh : (4:ℝ)^10 * (c.q:ℝ)^20 ≤ (c.d:ℝ)^3 := by
    refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
    rw [show (c.q:ℝ) * (c.q:ℝ)^20 = ((c.q:ℝ)^7)^3 by ring]
    exact pow_le_pow_left₀ (by positivity) h.minimum 3
  rw [le_div_iff₀ hd]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h.count 2) (by positivity)) hd.le).trans ?_
  simp only [SqPrSizes.sample]
  rw [div_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ = (c.d:ℝ)^7 * (4^10 * (c.q:ℝ)^20) := by ring
    _ ≤ (c.d:ℝ)^7 * (c.d:ℝ)^3 := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

lemma SqPrSized.uniform_failure (h : SqPrSized c) :
    (c.N + (1:ℝ)) * exp (-(c.plan.L * (c.plan.n:ℝ))/16) ≤ 1/c.d := by
  have hd : (c.d:ℝ) ≤ exp c.d := by linarith only [add_one_le_exp c.d]
  have hl : 1 ≤ (c.L:ℝ) := by exact_mod_cast h.length
  have hp : (c.N:ℝ)+1 ≤ exp (c.L/8) * exp 1 := by
    have hh := one_le_exp (show 0 ≤ (c.L:ℝ)/8 by positivity)
    linarith only [h.list,hh,mul_le_mul_of_nonneg_left exp_one_gt_two.le (exp_pos (c.L/8)).le]
  have hn : (c.d:ℝ)*3 ≤ c.n/16 := by
    refine le_trans ?_ h.entropy
    exact mul_le_mul_of_nonneg_left (by linarith only [h.x0]) (Nat.cast_nonneg _)
  have he : c.L/8 + (1:ℝ) - c.L*c.n/16 + c.d ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg c.L),
      mul_le_mul_of_nonneg_left h.d1 (Nat.cast_nonneg c.L),
      mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg c.d),hl,h.d1]
  rw [le_div_iff₀ h.d0]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hp (exp_pos _).le) hd
    (Nat.cast_nonneg _) (by positivity)).trans ?_
  simp only [SqPrSizes.plan,← exp_add]
  exact exp_le_one_iff.mpr (by linarith only [he])

theorem SqPrSized.failure (h : SqPrSized c) :
    SqPrFailure c.plan c.sample c.d c.q c.N ≤ 3/c.d := by
  unfold SqPrFailure
  exact (add_le_add (add_le_add h.incidence_failure h.few_failure)
    h.uniform_failure).trans (le_of_eq (by ring))

lemma SqPrSized.failure_lt_one (h : SqPrSized c) : 3/(c.d:ℝ) < 1 := by
  have hq : exp c.x ≤ (c.q:ℝ) := by
    rw [h.draws,exp_le_exp]
    linarith only [h.x0]
  have hd : (c.q:ℝ) ≤ c.d :=
    (le_self_pow₀ h.q1 (by norm_num : (7:ℕ) ≠ 0)).trans h.minimum
  exact (div_lt_iff₀ h.d0).mpr (by linarith only [hq,hd,h.X])

end
end





section
open Finset
open scoped Classical

section

variable {W : Type*} {level : W → ℕ} {S T : Finset W} {L k V : ℕ} {a b : ℝ}

lemma SqPrPrefix_lower (hp : SqPrPrefix level L k a T) {j : ℕ} (hj : k < j)
    (hj' : j ≤ L) :
    ((j:ℝ)-k)*a ≤ (T.filter fun w => level w < j).card := by
  linarith only [hp.2.2 _ hj hj']

lemma SqPrPrefix_stable [DecidableEq W] (hp : SqPrPrefix level L k (a+b) T)
    (hs : S ⊆ T) (hcut : ((T \ S).card:ℝ) ≤ b) : SqPrPrefix level L k a S := by
  refine ⟨hp.1,fun _ hw => hp.2.1 _ (hs hw),?_⟩
  intro j hj hj'
  let F (A : Finset W) := A.filter fun w => level w < j
  have he : F T ⊆ F S ∪ (T \ S) := by
    intro w hw
    obtain ⟨ht,hl⟩ := mem_filter.mp hw
    by_cases hw' : w ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hw',hl⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨ht,hw'⟩)
  have hc : ((F T).card:ℝ) ≤ (F S).card + (T \ S).card := by
    exact_mod_cast (card_le_card he).trans (card_union_le _ _)
  have hb : 0 ≤ b := (Nat.cast_nonneg _).trans hcut
  have hjr : (k:ℝ) + 1 ≤ j := by exact_mod_cast hj
  dsimp only [F] at hc
  linarith only [hc,hcut,hp.2.2 j hj hj',mul_le_mul_of_nonneg_right hjr hb]

lemma SqPrPrefix_stable_half [DecidableEq W] (hp : SqPrPrefix level L k (2*a) T)
    (hs : S ⊆ T) (hcut : ((T \ S).card:ℝ) ≤ a) : SqPrPrefix level L k a S := by
  rw [two_mul] at hp
  exact SqPrPrefix_stable hp hs hcut

lemma SqPrPrefix_first (hp : SqPrPrefix level L k a T) (ha : 0 < a) (hn : T.Nonempty)
    (hl : ∀ w ∈ T, level w < L) : k < L ∧ ∃ w ∈ T, level w = k := by
  obtain ⟨w,hw⟩ := hn
  have hkl := lt_of_le_of_lt (hp.2.1 w hw) (hl w hw)
  have hh := hp.2.2 (k+1) (by omega) hkl
  push_cast at hh
  have hpos : 0 < ((T.filter fun w => level w < k+1).card:ℝ) := by linarith
  obtain ⟨z,hz⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  obtain ⟨hzt,hzl⟩ := mem_filter.mp hz
  exact ⟨hkl,z,hzt,le_antisymm (Nat.le_of_lt_succ hzl) (hp.2.1 z hzt)⟩



lemma SqPrPrefix_extend (hp : SqPrPrefix level L k a T) (ha : 0 ≤ a)
    (hl : ∀ w ∈ T, level w < L) (hm : V*a ≤ (T.card:ℝ))
    (mask : ℕ → W → Prop)
    (hmask : ∀ j < V, ∀ w ∈ T, level w < k+j+1 → mask j w) :
    ∀ j < V, ((j:ℝ)+1)*a ≤ (T.filter (mask j)).card := by
  intro j hj
  by_cases hj' : k+j+1 ≤ L
  · have hh := SqPrPrefix_lower hp (j := k+j+1) (by omega) hj'
    push_cast at hh
    have hs : (T.filter fun w => level w < k+j+1) ⊆ T.filter (mask j) := by
      intro w hw
      obtain ⟨ht,h⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨ht,hmask j hj w ht h⟩
    exact le_trans (by linarith only [hh]) (Nat.cast_le.mpr (card_le_card hs))
  · have he : T.filter (mask j) = T := filter_true_of_mem fun w hw =>
      hmask j hj w hw (lt_trans (hl w hw) (not_le.mp hj'))
    rw [he]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ)+1 ≤ V) ha).trans hm

end
end





section
open Real Finset
open scoped Classical

section

variable {W A D Z Y : Type*} [Fintype A] [Fintype D] [Fintype Z]
  {i : W → D → A} {b : W → D → ℝ} {S T U : Finset W} {O : W → Z → ℝ}
  {c : SqPrSizes} {s M u ρ₀ δ m C : ℝ}

omit [Fintype Z] in
lemma SqPrLocal_mono {r t : ℕ} (h : SqPrLocal i b r C) (ht : t ≤ r) :
    SqPrLocal i b t C := fun _ hs => h _ (hs.trans ht)

theorem SqPrCross_offsets [Fintype Y] (hp : SqPrCross i b O s M u ρ₀ δ m C T)
    {O' : W → Y → ℝ} (h : ∀ v, ∃ z, ∀ w ∈ T, SqPrOffset O' v w = SqPrOffset O z w) :
    SqPrCross i b O' s M u ρ₀ δ m C T := by
  intro x v ρ hρ hr hx hu he
  obtain ⟨z,hz⟩ := h v
  refine hp _ z _ hρ hr hx hu (le_trans (le_of_eq ?_) he)
  exact sum_congr rfl fun w hw => by rw [hz w hw]

theorem SqPrCross_rescale (hp : SqPrCross i b O s M u ρ₀ δ m C T)
    {O' : W → Z → ℝ} (f : Z → ℝ) (h : ∀ w ∈ T, ∀ z, O' w z = O w z * f z) :
    SqPrCross i b O' s M u ρ₀ δ m C T := by
  refine SqPrCross_offsets hp fun v => ⟨fun z => f z * v z,fun w hw => ?_⟩
  simp only [SqPrOffset,h w hw,mul_assoc]

lemma SqPrSized.n0 (h : SqPrSized c) : 0 < c.n :=
  Nat.cast_pos.mp (by linarith only [h.d1,h.n] : 0 < (c.n:ℝ))

omit [Fintype A] [Fintype D] [Fintype Z] in
lemma SqPrSized.nonempty (h : SqPrSized c) (hn : 2*c.n ≤ U.card) : U.Nonempty := by
  have hn' := h.n0
  exact card_pos.mp (by omega)

variable [Fintype W] [DecidableEq W]

theorem SqPrSized.prune_prefix (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q) (ha : Fintype.card Z = c.a)
    (hr : SqPrReady c.plan i b) (O : W → Z → ℝ)
    (hn : 2*c.n ≤ U.card) (level : W → ℕ) {J : ℕ} {a : ℝ} (ha0 : 0 ≤ a)
    (hsize : 8*(J*a) ≤ (U.card:ℝ)) :
    ∃ T ⊆ U, ∃ k, SqPrPrefix level J k a T ∧ (U.card:ℝ) ≤ 2*T.card ∧
      (U.card:ℝ) ≤ T.card + J*a + c.d*(c.q:ℝ)^(-(11/10:ℝ)) ∧
      SqPrCross i b O c.s c.M c.plan.u c.plan.ρ c.plan.δ U.card c.plan.cross T := by
  have hv : SqPrValid c.plan (Fintype.card A) (Fintype.card D) (Fintype.card Z) := by
    rw [hd,hq,ha]
    exact h.valid
  have hm : 2*(c.n:ℝ) ≤ U.card := by exact_mod_cast hn
  obtain ⟨T,ht,k,hk,h1,h2,h3⟩ := SqPr_prune_prefix hv hr O (h.nonempty hn) hn level
    (L := J) ha0 (by rw [hq]; linarith only [hm,h.size,hsize,h.valid.step0,Nat.cast_nonneg (α := ℝ) c.n])
    (by rw [hq]; linarith only [hm,h.size,hsize,Nat.cast_nonneg (α := ℝ) c.n])
  rw [hq] at h2
  exact ⟨T,ht,k,hk,h1,h2.trans (add_le_add le_rfl h.deletions),h3⟩



theorem SqPrSized.trim (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q) (ha : Fintype.card Z = c.a)
    (hr : SqPrReady c.plan i b) (O : W → Z → ℝ)
    (hn : 2*c.n ≤ U.card) (level : W → ℕ) {J : ℕ} {a : ℝ} (ha0 : 0 < a)
    (hl : ∀ w ∈ U, level w < J) (hsize : 16*(J*a) ≤ (U.card:ℝ)) :
    ∃ T ⊆ U, ∃ k < J, (∃ w ∈ T, level w = k) ∧ SqPrPrefix level J k (2*a) T ∧
      (U.card:ℝ) ≤ 2*T.card ∧
      (U.card:ℝ) ≤ T.card + 2*(J*a) + c.d*(c.q:ℝ)^(-(11/10:ℝ)) ∧
      SqPrCross i b O c.s c.M c.plan.u c.plan.ρ c.plan.δ U.card c.plan.cross T := by
  obtain ⟨T,ht,k,hk,h1,h2,h3⟩ := h.prune_prefix hd hq ha hr O hn level
    (a := 2*a) (by positivity) (J := J) (by linarith only [hsize])
  have hn' : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (h.nonempty hn))
  have ht' : T.Nonempty := card_pos.mp (Nat.cast_pos.mp (by linarith : 0 < (T.card:ℝ)))
  obtain ⟨hkj,hfirst⟩ := SqPrPrefix_first hk (by positivity) ht' (fun w hw => hl w (ht hw))
  exact ⟨T,ht,k,hkj,hfirst,hk,h1,by linarith only [h2],h3⟩

theorem SqPrSized.prune (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q) (ha : Fintype.card Z = c.a)
    (hr : SqPrReady c.plan i b) (O : W → Z → ℝ) (hn : 2*c.n ≤ U.card) :
    ∃ T ⊆ U, ((U \ T).card:ℝ) ≤ c.d*(c.q:ℝ)^(-(11/10:ℝ)) ∧
      SqPrCross i b O c.s c.M c.plan.u c.plan.ρ c.plan.δ U.card c.plan.cross T := by
  have hv : SqPrValid c.plan (Fintype.card A) (Fintype.card D) (Fintype.card Z) := by
    rw [hd,hq,ha]
    exact h.valid
  have hm : 2*(c.n:ℝ) ≤ U.card := by exact_mod_cast hn
  obtain ⟨T,ht,h1,h2⟩ := SqPr_prune hv hr O (h.nonempty hn) hn
    (by rw [hq]; linarith only [hm,h.size,Nat.cast_nonneg (α := ℝ) c.n])
  rw [hq] at h1
  exact ⟨T,ht,h1.trans h.deletions,h2⟩

end
end





section
open Real Finset
open scoped Classical

section

variable {W A D : Type*} [Fintype A] [Fintype D] {B : ℕ} {c : SqPrSizes}



noncomputable def SqPrInteger (x : A → ℝ) (g : D → A × Fin B × Fin B) : ℝ :=
  ∑ j, (((g j).2.1.val:ℤ) - (g j).2.2.val) • x (g j).1

omit [Fintype A] in
lemma SqPrEval_integer (x : A → ℝ) (g : W → D → A × Fin B × Fin B) (w : W) :
    SqPrEval (SqPrLetters g w) (SqPrCoeffs SqPrDifference g w) (fun a => B*x a) =
      SqPrInteger x (g w) := by
  refine sum_congr rfl fun j _ => ?_
  have hb : 0 < (B:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt (g w j).2.1.isLt
  simp only [SqPrCoeffs,SqPrDifference,SqPrUniform,SqPrLetters,zsmul_eq_mul,Int.cast_sub,
    Int.cast_natCast]
  field_simp

lemma SqPrSized.input (h : SqPrSized c) {ρ : ℝ} {x : A → ℝ}
    (hx : (B:ℝ)^2 * c.q * SqPrSq x ≤ c.d * (ρ^2*c.M)) :
    SqPrSq (fun a => B*x a) ≤ (c.s*ρ)^2*c.M := by
  have hq : 0 < (c.q:ℝ) := by linarith only [h.q1]
  apply le_of_mul_le_mul_left _ hq
  rw [SqPrSq_scale,mul_pow]
  rw [← h.scale] at hx
  linarith only [hx]

lemma SqPrSized.u (h : SqPrSized c) : c.plan.u = (c.q:ℝ)^(-(1/5:ℝ)) := by
  rw [h.rpow,show 1000*(-(1/5:ℝ)) = -200 by norm_num]
  rfl

lemma SqPrSized.rho (h : SqPrSized c) : c.plan.ρ = (c.q:ℝ)^(-(3/4:ℝ)) := by
  rw [h.rpow,show 1000*(-(3/4:ℝ)) = -750 by norm_num]
  rfl

lemma SqPrSized.local_size (h : SqPrSized c) : c.sample.r = ⌊(c.q:ℝ)^(1/10:ℝ)⌋₊ := by
  rw [h.rpow,show 1000*(1/10:ℝ) = 100 by norm_num]
  rfl




def SqPrP [DecidableEq W] (q d n a : ℕ) (M : ℝ) (g : W → D → A × Fin B × Fin B) : Prop :=
  ∀ (U : Finset W), 2*n ≤ U.card → ∀ O : W → Fin a → ℝ,
  ∃ T ⊆ U, ((U \ T).card:ℝ) ≤ d * (q:ℝ)^(-(9/10:ℝ)) ∧
  ∀ (x : A → ℝ) (z : Fin a → ℝ) (ρ : ℝ), 0 < ρ → ρ ≤ (q:ℝ)^(-(3/4:ℝ)) →
    (B:ℝ)^2 * q * SqPrSq x ≤ d * (ρ^2*M) →
    (∀ i, |B*x i| ≤ (q:ℝ)^(-(1/5:ℝ))) →
    (∑ w ∈ T, (SqPrInteger x (g w) + SqPrOffset O z w)^2) ≤ U.card * ρ^2 →
    ((SqPrSpikes T (fun w => SqPrInteger x (g w)) (1/20)).card:ℝ) ≤
      1179648103219200 * d * ρ^2

variable [Fintype W] [DecidableEq W]

theorem SqPrSized.main (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q)
    {g : W → D → A × Fin B × Fin B} (hg : SqPrGood c.plan c.sample SqPrDifference g) :
    SqPrP c.q c.d c.n c.a c.M g := by
  intro U hn O
  obtain ⟨T,ht,h1,h2⟩ := h.prune hd hq (Fintype.card_fin c.a) hg.1 O hn
  have h3 : ((U \ T).card:ℝ) ≤ c.d * (c.q:ℝ)^(-(9/10:ℝ)) :=
    h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h.q1 (by norm_num))
      (Nat.cast_nonneg _))
  refine ⟨T,ht,h3,?_⟩
  intro x z ρ hρ hr hx hu he
  rw [h.u,h.rho] at h2
  have hp := h2 (fun a => B*x a) z ρ hρ hr (h.input hx) hu
  simp only [SqPrEval_integer,c.threshold,c.cross,hd] at hp
  exact hp he

variable [Nonempty A] [Nonempty D] [DecidableEq A] [DecidableEq D]

theorem SqPrSized.probability (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q)
    (hN : Fintype.card W = c.N) (hb : 2 ≤ B) :
    SqPrProb (fun g : W → D → A × Fin B × Fin B =>
      ¬ SqPrGood c.plan c.sample SqPrDifference g) ≤ 3/c.d := by
  have hs : SqPrSampling c.plan c.sample (Fintype.card A) (Fintype.card D)
      (Fintype.card W) := by
    rw [hd,hq,hN]
    exact h.sampling
  refine (SqPr_smooth_probability hs hb).trans ?_
  rw [hd,hq,hN]
  exact h.failure


theorem SqPr_main_probability (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q)
    (hN : Fintype.card W = c.N) (hb : 2 ≤ B) :
    SqPrProb (fun g : W → D → A × Fin B × Fin B => ¬ SqPrP c.q c.d c.n c.a c.M g) ≤
      3/c.d :=
  (SqPrProb_mono fun _ hf hg => hf (h.main hd hq hg)).trans (h.probability hd hq hN hb)


theorem SqPr_main_exists (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card D = c.q)
    (hN : Fintype.card W = c.N) (hb : 2 ≤ B) :
    ∃ g : W → D → A × Fin B × Fin B,
      SqPrGood c.plan c.sample SqPrDifference g ∧ SqPrP c.q c.d c.n c.a c.M g := by
  have : NeZero B := ⟨by omega⟩
  obtain ⟨g,hg⟩ := SqPrProb_exists ((h.probability hd hq hN hb).trans_lt h.failure_lt_one)
  exact ⟨g,not_not.mp hg,h.main hd hq (not_not.mp hg)⟩

end
end




section
open Finset

variable {ι T A Z : Type*} [Fintype ι] [Fintype T] [Fintype A] [Fintype Z]
  {c : SqPrSizes} {t m r B n : ℕ} {δ μ : ℝ} {S : Finset ι} {O : ι → Z → ℝ}
  {x : ι → T → SqMdDraw A B}

noncomputable def SqRdCrossConstant : ℝ := 1179648103219200

omit [Fintype ι] [Fintype T] [Fintype A] [Fintype Z] in
theorem SqRd_prune_power (h : SqPrSized c) (k : ℕ) :
    SqRdRoot c.q ^ k = Real.exp ((k:ℝ)*1000*c.x/600) := by
  have hq : 0 < c.q := Nat.cast_pos (α := ℝ) |>.mp (zero_lt_one.trans_le h.q1)
  rw [SqRd_root_exp hq,h.draws,Real.log_exp]
  congr 1
  ring

omit [Fintype ι] [Fintype T] [Fintype A] [Fintype Z] in
theorem SqRd_prune_inv (h : SqPrSized c) (k : ℕ) :
    1/SqRdRoot c.q ^ k = Real.exp (-((k:ℝ)*1000*c.x/600)) := by
  rw [SqRd_prune_power h,Real.exp_neg,one_div]

omit [Fintype ι] in
theorem SqRd_prune_cross (h : SqPrSized c)
    {i : ι → T → A} {b : ι → T → ℝ}
    (hp : SqPrCross i b O c.s c.M c.plan.u c.plan.ρ c.plan.δ μ c.plan.cross S) :
    SqPrCross i b O c.s c.M (1/SqRdRoot c.q^120) (1/SqRdRoot c.q^450)
      (1/60) μ SqRdCrossConstant S := by
  rw [SqRd_prune_inv h,SqRd_prune_inv h,
    show -(((120:ℕ):ℝ)*1000*c.x/600) = -200*c.x by ring,
    show -(((450:ℕ):ℝ)*1000*c.x/600) = -750*c.x by ring]
  rw [c.cross] at hp
  exact hp

omit [Fintype ι] [Fintype Z] in
theorem SqRd_observed (h : SqPrSized c) (hd : Fintype.card A = c.d)
    (hq : Fintype.card T = c.q) (hδ : Real.exp (-c.x) ≤ δ)
    (hg : SqPrGood c.plan c.sample SqPrDifference x)
    (he : SqRdDrawn t n (SqRdRoot c.q) x) :
    SqRdObserved t n c.sample.r (SqRdRoot c.q) δ 64 x := by
  refine ⟨he,?_,?_,hg.2⟩
  · rw [SqRd_prune_power h,show ((60:ℕ):ℝ)*1000*c.x/600 = 100*c.x by ring]
    exact hg.1.2.1
  · have hs : (Fintype.card A:ℝ)/Fintype.card T = c.s^2 := by
      have hh := zero_lt_one.trans_le h.q1
      rw [hd,hq,← h.scale,mul_div_cancel_left₀ _ hh.ne']
    rw [hs,SqRd_prune_inv h,show -(((100:ℕ):ℝ)*1000*c.x/600) = (-1000/6)*c.x by ring,
      div_eq_mul_one_div (c.s^2), SqRd_prune_inv h,
      show -(((840:ℕ):ℝ)*1000*c.x/600) = -1400*c.x by ring]
    exact h.strong hd hq hg.1 hδ

variable [Nonempty A] [Nonempty T] [DecidableEq ι] [DecidableEq T] [DecidableEq A]

omit [Fintype Z] in
theorem SqRd_joint_probability (h : SqPrSized c)
    (hd : Fintype.card A = c.d) (hq : Fintype.card T = c.q)
    (hN : Fintype.card ι = c.N) (hb : 2 ≤ B) (hδ : Real.exp (-c.x) ≤ δ)
    (hs : SqRdSize t m c.d c.q r (SqRdRoot c.q))
    (hd' : c.d ≤ t^3) (hN' : c.N ≤ t^3)
    (hn : 64*(c.d:ℝ)*Real.log c.q ≤ n) (hn' : 4 ≤ n) :
    SqPrProb (fun x : ι → T → SqMdDraw A B =>
      ¬ (SqPrGood c.plan c.sample SqPrDifference x ∧
        SqRdObserved t n c.sample.r (SqRdRoot c.q) δ 64 x)) ≤ 3/(c.d:ℝ)+3/(t:ℝ) := by
  let P (x : ι → T → SqMdDraw A B) := SqPrGood c.plan c.sample SqPrDifference x
  let H (x : ι → T → SqMdDraw A B) := SqRdDrawn t n (SqRdRoot c.q) x
  have he : SqPrProb (fun x => ¬ H x) ≤ 3/(t:ℝ) := by
    exact SqRd_drawn_probability (m := m) (r := r)
      (by rwa [hd,hq]) (hd.trans_le hd') (hN.trans_le hN') (by rwa [hd,hq]) hn' hb
  apply le_trans _ ((SqPrProb_or (fun x => ¬ P x) (fun x => ¬ H x)).trans
    (add_le_add (h.probability hd hq hN hb) he))
  apply SqPrProb_mono
  intro x hx
  by_cases hp : P x
  · exact Or.inr fun ht => hx ⟨hp,SqRd_observed h hd hq hδ hp ht⟩
  · exact Or.inl hp

end




section
open Finset

noncomputable def SqRdBandH (t d q : ℕ) : ℝ := 1600*Real.log t*(d/(q:ℝ))
noncomputable def SqRdBandE (m : ℕ) : ℝ := m/50000
noncomputable def SqRdBandU (B : ℕ) (X : ℝ) : ℝ := 1/(8*B*X^120)
noncomputable def SqRdBandGamma (t : ℕ) (Y : ℝ) : ℝ := 1/(Y*(t:ℝ)^200)
noncomputable def SqRdBandDelta (t : ℕ) : ℝ := 1/(t:ℝ)^200

noncomputable def SqRdBandRadius (t m d q B : ℕ) (Λ E : ℝ) : ℝ :=
  32000000*(Real.log t)^3 * (d/(q:ℝ)) * E / (Λ*m*(B:ℝ)^2)

noncomputable def SqRdBandHeavy (u G : ℝ) : ℕ := ⌊G/u^2⌋₊

noncomputable def SqRdBandStrip (t : ℕ) (G F E : ℝ) : ℝ :=
  100000000*(F+G)*(Real.log t)^4*E

def SqRdBandScalar {ι : Type*} (z : ι → ℤ) (S : Finset ι) (t : ℕ) (Y G F : ℝ) : Prop :=
  ∀ E, (Real.log t)^10 ≤ E → ∃ J : ℕ, (J:ℝ) ≤ Real.exp (E/8) ∧
    SqAnScalarCover z S (SqRdBandStrip t G F E) (SqRdBandGamma t Y) J

structure SqRdBand (t m d q r Q B : ℕ) (X Y Λ ε D : ℝ) : Prop where
  size : SqRdSize t m d q r X
  rank : d ≤ m
  gain : 1 ≤ Λ
  gainUpper : Λ ≤ t
  level : 50000*(27*ε) ≤ 1
  scalar : 1 ≤ Y
  ratio : (q:ℝ)^2*Q ≤ Y
  range : 2 ≤ B
  rangeUpper : B ≤ q
  robust : 1 ≤ D
  loss : 2700*D*Λ ≤ (Real.log t)^2

variable {t m d q r Q B : ℕ} {X Y Λ ε D E : ℝ}

theorem SqRdBand.dot (h : SqRdBand t m d q r Q B X Y Λ ε D) : (Q:ℝ) ≤ Y := by
  have hh : 1 ≤ (q:ℝ) := by linarith [h.size.qLarge]
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hh)).trans h.ratio

theorem SqRdBand.letter (h : SqRdBand t m d q r Q B X Y Λ ε D) :
    1 ≤ (B:ℝ) ∧ (B:ℝ) ≤ t := by
  have hb : 1 ≤ B := by have := h.range; omega
  exact ⟨by exact_mod_cast hb,Nat.cast_le.mpr (h.rangeUpper.trans h.size.drawsUpper)⟩

theorem SqRdBand.rankTime (h : SqRdBand t m d q r Q B X Y Λ ε D) : (d:ℝ) ≤ (t:ℝ)^2 := by
  exact_mod_cast h.rank.trans h.size.upper

theorem SqRdSize.bandH (h : SqRdSize t m d q r X) : 1 ≤ SqRdBandH t d q := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr h.draws
  exact one_le_mul_of_one_le_of_one_le (by linarith [h.log] : 1 ≤ 1600*Real.log t)
    ((one_le_div hq).mpr (Nat.cast_le.mpr h.letters))

theorem SqRdSize.bandDepth (h : SqRdSize t m d q r X) :
    (t:ℝ) ≤ ((2^SqRdFlatLength t:ℕ):ℝ) := by
  have ht := h.time
  rw [Nat.cast_pow,← Real.log_le_log_iff ht (by positivity),Real.log_pow]
  have h₂ : (1:ℝ)/2 ≤ Real.log (↑(2:ℕ) : ℝ) := by
    norm_num
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂
    (Nat.cast_nonneg (α := ℝ) (SqRdFlatLength t)))
  linarith only [h.flat_length.1,h.log]

theorem SqRdSize.depth (h : SqRdSize t m d q r X) (he : 1 ≤ E) :
    SqRdBandE m ≤ ((2^SqRdFlatLength t:ℕ):ℝ)^2 * (27*E) := by
  have hm : (m:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast h.upper
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) h.bandDepth 2
  exact (show SqRdBandE m ≤ (t:ℝ)^2 from by
    unfold SqRdBandE
    linarith only [hm,sq_nonneg (t:ℝ)]).trans
    (hh.trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith)))

theorem SqRdBand.level_le (h : SqRdBand t m d q r Q B X Y Λ ε D) (he : E ≤ ε*m) :
    27*E ≤ SqRdBandE m := by
  unfold SqRdBandE
  linarith only [he,mul_le_mul_of_nonneg_right h.level (Nat.cast_nonneg (α := ℝ) m)]

theorem SqRdSize.time_pow (h : SqRdSize t m d q r X) {n : ℕ} (hn : 1 ≤ n) :
    100 ≤ (t:ℝ)^n := h.large.trans (by simpa using pow_le_pow_right₀ h.one hn)

theorem SqRdSize.band_grid (h : SqRdSize t m d q r X) :
    0 < SqRdBandDelta t ∧ 1 < ((t^201:ℕ):ℝ)*SqRdBandDelta t := by
  have ht := h.time
  unfold SqRdBandDelta
  refine ⟨by positivity,?_⟩
  rw [Nat.cast_pow,show (t:ℝ)^201*(1/(t:ℝ)^200) = t by field_simp]
  linarith only [h.large]

end




section
variable {t m d q r Q B : ℕ} {X Y Λ ε D E : ℝ}

theorem SqRdBand.robust_size (h : SqRdBand t m d q r Q B X Y Λ ε D) :
    512000*D*Real.log t ≤ X^450 := by
  have hd : D ≤ (Real.log t)^2 := by
    linarith only [h.loss, h.robust, le_mul_of_one_le_right
      (zero_le_one.trans h.robust) h.gain]
  have hl := zero_lt_one.trans_le h.size.logOne
  refine le_trans ?_ (show X ≤ X^450 by
    simpa using pow_le_pow_right₀ h.size.rootOne (by decide : 1 ≤ 450))
  have hs := mul_le_mul_of_nonneg_right hd hl.le
  linarith only [hs,h.size.growth,pow_le_pow_right₀ h.size.logOne (by decide : 3 ≤ 6),
    one_le_pow₀ (n := 3) h.size.logOne]

theorem SqRdBand.omitted (h : SqRdBand t m d q r Q B X Y Λ ε D) :
    4*SqRdBandH t d q ≤ (⌊(d:ℝ)/X^150⌋₊:ℝ) ∧
    4*((((2:ℕ):ℝ)^2)*(10*D*SqRdBandH t d q)) ≤ (⌊(d:ℝ)/X^150⌋₊:ℝ) := by
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hs := mul_le_mul_of_nonneg_right h.robust_size (by positivity : 0 ≤ d/(q:ℝ))
  have he : X^450*(d/(q:ℝ)) = d/X^150 := by rw [← h.size.root]; field_simp
  rw [he] at hs
  have hp := h.size.bandH
  have hh : 320*D*SqRdBandH t d q ≤ d/X^150 := by
    unfold SqRdBandH
    linarith only [hs]
  have hh' := le_mul_of_one_le_left (zero_le_one.trans hp) h.robust
  norm_num
  constructor <;> linarith only [hh,hh',hp,Nat.lt_floor_add_one (d/X^150)]

theorem SqRdBand.angular_loss (h : SqRdBand t m d q r Q B X Y Λ ε D) (he : 0 ≤ E) :
    40*D*SqRdBandH t d q*(27*E) ≤ (B:ℝ)^2*SqRdBandRadius t m d q B Λ E*SqRdBandE m := by
  have hb := zero_lt_one.trans_le h.letter.1
  have hm := Nat.cast_pos (α := ℝ) |>.mpr h.size.mass
  have hΛ := zero_lt_one.trans_le h.gain
  have hl := zero_lt_one.trans_le h.size.logOne
  have hp : 2700*D ≤ (Real.log t)^2/Λ := (le_div_iff₀ hΛ).mpr h.loss
  unfold SqRdBandH SqRdBandRadius SqRdBandE
  calc
    _ = (2700*D)*(640*Real.log t*(d/(q:ℝ))*E) := by ring
    _ ≤ ((Real.log t)^2/Λ)*(640*Real.log t*(d/(q:ℝ))*E) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by field_simp; ring

theorem SqRdBand.energy_mesh (h : SqRdBand t m d q r Q B X Y Λ ε D) (he : 1 ≤ E) :
    SqRdBandE m * (B:ℝ)^2 * (d*SqRdBandDelta t ^ 2) ≤ SqRdBandH t d q * (27*E) := by
  have ht := h.size.time
  have hm : (m:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast h.size.upper
  have hb := h.letter.2
  have hd := h.rankTime
  have h₁ : SqRdBandE m ≤ (t:ℝ)^2 := by
    unfold SqRdBandE
    linarith only [hm,sq_nonneg (t:ℝ)]
  have he' : (t:ℝ)^2 * (t:ℝ)^2 * ((t:ℝ)^2 * SqRdBandDelta t ^ 2) ≤ 1 := by
    unfold SqRdBandDelta
    rw [show (t:ℝ)^2 * (t:ℝ)^2 * ((t:ℝ)^2 * (1/(t:ℝ)^200)^2) = 1/(t:ℝ)^394 by field_simp]
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h.size.one)).trans_eq (one_div_one)
  have he'' : 1 ≤ SqRdBandH t d q * (27*E) :=
    one_le_mul_of_one_le_of_one_le h.size.bandH (by linarith)
  apply le_trans _ (he'.trans he'')
  have : 0 ≤ SqRdBandE m := by unfold SqRdBandE; positivity
  gcongr

end



section
variable {t m d q r Q B : ℕ} {X Y Λ ε D E : ℝ}

set_option maxRecDepth 16384 in
theorem SqRdBand.gamma (h : SqRdBand t m d q r Q B X Y Λ ε D) :
    0 < SqRdBandGamma t Y ∧ Q*SqRdBandGamma t Y ≤ SqRdBandDelta t := by
  have ht := h.size.time
  have hy := zero_lt_one.trans_le h.scalar
  have hg : 0 < SqRdBandGamma t Y := by unfold SqRdBandGamma; positivity
  refine ⟨hg,(mul_le_mul_of_nonneg_right h.dot hg.le).trans_eq ?_⟩
  unfold SqRdBandGamma SqRdBandDelta
  field_simp

theorem SqRdBand.width (h : SqRdBand t m d q r Q B X Y Λ ε D) :
    8*(B:ℝ)*X^120 ≤ 8*(t:ℝ)^2 := by
  have hx : X^120 ≤ q := by
    rw [← h.size.root]
    exact pow_le_pow_right₀ h.size.rootOne (by decide)
  have he := hx.trans (Nat.cast_le.mpr h.size.drawsUpper)
  have hb := h.letter.2
  rw [pow_two,← mul_assoc]
  gcongr

set_option maxRecDepth 16384 in
theorem SqRdBand.grid_main (h : SqRdBand t m d q r Q B X Y Λ ε D) :
    0 < SqRdBandU B X ∧ 1 < ((t^4:ℕ):ℝ)*SqRdBandU B X := by
  have hb := zero_lt_one.trans_le h.letter.1
  have hx := zero_lt_one.trans_le h.size.rootOne
  have ht := h.size.time
  unfold SqRdBandU
  refine ⟨by positivity,?_⟩
  rw [Nat.cast_pow,← mul_div_assoc,mul_one,one_lt_div (by positivity)]
  exact h.width.trans_lt ((mul_lt_mul_of_pos_right
    (by linarith only [h.size.time_pow (by decide : 1 ≤ 2)] : 8 < (t:ℝ)^2) (by positivity)).trans_eq
      (show (t:ℝ)^2*(t:ℝ)^2 = (t:ℝ)^4 by ring))

theorem SqRdBand.sup (h : SqRdBand t m d q r Q B X Y Λ ε D) :
    B*(2*SqRdBandU B X + Q*SqRdBandGamma t Y) ≤ 1/(2*X^120) := by
  have hb := zero_lt_one.trans_le h.letter.1
  have hx := zero_lt_one.trans_le h.size.rootOne
  have ht := h.size.time
  have hu : SqRdBandDelta t ≤ 2*SqRdBandU B X := by
    unfold SqRdBandU SqRdBandDelta
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hh := pow_le_pow_right₀ h.size.one (by decide : 4 ≤ 200)
    have h₁ : 8*(t:ℝ)^2 ≤ (t:ℝ)^4 := by
      have h₂ : 8 ≤ (t:ℝ)^2 := by linarith only [h.size.time_pow (by decide : 1 ≤ 2)]
      exact (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)).trans_eq (by ring)
    exact h.width.trans ((h₁.trans hh).trans (by linarith only [h.size.time_pow (by decide : 1 ≤ 200)]))
  calc
    _ ≤ B*(2*SqRdBandU B X + 2*SqRdBandU B X) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (h.gamma.2.trans hu) _) hb.le
    _ = _ := by unfold SqRdBandU; field_simp; ring

set_option maxRecDepth 16384 in
theorem SqRdBand.relation (h : SqRdBand t m d q r Q B X Y Λ ε D)
    {w : ℝ} (hw : w ≤ X^60) :
    w*(2*SqRdBandU B X + Q*SqRdBandGamma t Y) < 1 := by
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hh := h.grid_main.1
  have hg := h.gamma.1
  have hm := (le_mul_of_one_le_left
    (show 0 ≤ 2*SqRdBandU B X + Q*SqRdBandGamma t Y by positivity) h.letter.1).trans h.sup
  apply lt_of_le_of_lt (mul_le_mul hw hm (by positivity) (by positivity))
  rw [← mul_div_assoc,mul_one,div_lt_one (by positivity)]
  linarith only [pow_le_pow_right₀ h.size.rootOne (by decide : 60 ≤ 120),
    one_le_pow₀ (n := 120) h.size.rootOne]

set_option maxRecDepth 16384 in
theorem SqRdBand.error (h : SqRdBand t m d q r Q B X Y Λ ε D)
    {z : ℝ} (hz : z ≤ 3*Y) :
    z*SqRdBandGamma t Y + SqRdBandDelta t ≤ 1/(t:ℝ)^150 := by
  have ht := h.size.time
  have hy := zero_lt_one.trans_le h.scalar
  apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right hz h.gamma.1.le) _)
  unfold SqRdBandGamma SqRdBandDelta
  calc
    _ = 4/(t:ℝ)^200 := by field_simp; ring
    _ = (4/(t:ℝ)^50)*(1/(t:ℝ)^150) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [h.size.time_pow (by decide : 1 ≤ 50)]))

theorem SqRdBand.flat_sup (h : SqRdBand t m d q r Q B X Y Λ ε D) :
    2*SqRdBandU B X ≤ 1/(B*X^100) := by
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hb := zero_lt_one.trans_le h.letter.1
  have hh := pow_le_pow_right₀ h.size.rootOne (by decide : 100 ≤ 120)
  unfold SqRdBandU
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  linarith only [mul_le_mul_of_nonneg_left hh hb.le,show 0 ≤ (B:ℝ)*X^100 by positivity]

end



section
variable {t m d q r Q B : ℕ} {X Y Λ ε D E : ℝ}

theorem SqRdBand.radius_pos (h : SqRdBand t m d q r Q B X Y Λ ε D) (he : 0 < E) :
    0 < SqRdBandRadius t m d q B Λ E := by
  have hb := zero_lt_one.trans_le h.letter.1
  have hm := Nat.cast_pos (α := ℝ) |>.mpr h.size.mass
  have hq := Nat.cast_pos (α := ℝ) |>.mpr h.size.draws
  have hd := h.size.main
  have hl := zero_lt_one.trans_le h.size.logOne
  have hΛ := zero_lt_one.trans_le h.gain
  unfold SqRdBandRadius
  positivity

theorem SqRdBand.radius_main (h : SqRdBand t m d q r Q B X Y Λ ε D) (E : ℝ) :
    (B:ℝ)^2*SqRdBandRadius t m d q B Λ E =
      32000000*(Real.log t)^3 * (d/(q:ℝ)) * E / (Λ*m) := by
  have hb := zero_lt_one.trans_le h.letter.1
  unfold SqRdBandRadius
  rw [← div_div, mul_div_cancel₀ _ (by positivity)]

theorem SqRdBand.radius_min (h : SqRdBand t m d q r Q B X Y Λ ε D) (he : 1 ≤ E) :
    1/(t:ℝ)^3 ≤ (B:ℝ)^2*SqRdBandRadius t m d q B Λ E := by
  have ht := h.size.time
  have hm := Nat.cast_pos (α := ℝ) |>.mpr h.size.mass
  have hΛ := zero_lt_one.trans_le h.gain
  have hq := Nat.cast_pos (α := ℝ) |>.mpr h.size.draws
  have hr : 1 ≤ d/(q:ℝ) := (one_le_div hq).mpr (Nat.cast_le.mpr h.size.letters)
  have he' : (m:ℝ) ≤ (t:ℝ)^2 := by exact_mod_cast h.size.upper
  have hu : Λ*m ≤ (t:ℝ)^3 := by
    rw [pow_succ',pow_succ',pow_one]
    rw [pow_two] at he'
    have := h.gainUpper
    gcongr
  rw [h.radius_main]
  refine (one_div_le_one_div_of_le (by positivity) hu).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.size.logOne)) hr) he

set_option maxRecDepth 16384 in
theorem SqRdBand.radius_total (h : SqRdBand t m d q r Q B X Y Λ ε D) (he : 1 ≤ E) :
    (B:ℝ)^2*(2*(SqRdBandRadius t m d q B Λ E + d*(Q*SqRdBandGamma t Y)^2)) ≤
      ((Real.log t)^3 * (d/(q:ℝ)) / (Λ*m/128000000))*E := by
  have ht := h.size.time
  have hb := h.letter.2
  have hd := h.rankTime
  have hg := h.gamma.1
  have hγ := h.gamma.2
  have hh : (B:ℝ)^2*(d*(Q*SqRdBandGamma t Y)^2) ≤ 1/(t:ℝ)^3 := by
    calc
      _ ≤ (t:ℝ)^2*((t:ℝ)^2*SqRdBandDelta t ^2) := by gcongr
      _ = 1/(t:ℝ)^396 := by unfold SqRdBandDelta; field_simp
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h.size.one (by decide))
  have hm := hh.trans (h.radius_min he)
  calc
    _ ≤ 4*((B:ℝ)^2*SqRdBandRadius t m d q B Λ E) := by linarith only [hm]
    _ = _ := by rw [h.radius_main]; ring

set_option maxRecDepth 16384 in
theorem SqRdBand.heavy_bound (h : SqRdBand t m d q r Q B X Y Λ ε D) (he : 0 < E) :
    56*Real.log t*(SqRdBandHeavy (SqRdBandU B X) (SqRdBandRadius t m d q B Λ E):ℝ) ≤ E := by
  have ht := h.size.time
  have hl := zero_lt_one.trans_le h.size.logOne
  have hx := zero_lt_one.trans_le h.size.rootOne
  have hΛ := zero_lt_one.trans_le h.gain
  have hm := Nat.cast_pos (α := ℝ) |>.mpr h.size.mass
  have hb := zero_lt_one.trans_le h.letter.1
  have hp := h.radius_pos he
  have hu := h.grid_main.1
  have hf := Nat.floor_le (by positivity :
    0 ≤ SqRdBandRadius t m d q B Λ E / (SqRdBandU B X)^2)
  apply (mul_le_mul_of_nonneg_left hf (show 0 ≤ 56*Real.log t by positivity)).trans
  have hh : 114688000000*(Real.log t)^4 ≤ X^360 := by
    have hh := pow_le_pow_right₀ h.size.rootOne (by decide : 2 ≤ 360)
    have hl' := pow_le_pow_right₀ h.size.logOne (by decide : 4 ≤ 6)
    have h₁ : 1000 ≤ X := by
      linarith only [h.size.growth,one_le_pow₀ (n := 6) h.size.logOne]
    have h₂ : 1000*X ≤ X^2 := by nlinarith
    linarith only [hh,h₂,h.size.growth,hl',one_le_pow₀ (n := 4) h.size.logOne]
  have hr : d/(Λ*m) ≤ 1 :=
    (div_le_one (by positivity)).mpr ((Nat.cast_le.mpr h.rank).trans (le_mul_of_one_le_left hm.le h.gain))
  have hw : 114688000000*(Real.log t)^4 / X^360 ≤ 1 := (div_le_one (by positivity)).mpr hh
  calc
    _ = (114688000000*(Real.log t)^4 / X^360)*(d/(Λ*m))*E := by
      unfold SqRdBandU SqRdBandRadius
      rw [← h.size.root]
      field_simp
      ring
    _ ≤ E := mul_le_of_le_one_left he.le ((mul_le_of_le_one_left (by positivity) hw).trans hr)

set_option maxRecDepth 16384 in
theorem SqRdBand.heavy (h : SqRdBand t m d q r Q B X Y Λ ε D) (E : ℝ) :
    SqRdBandRadius t m d q B Λ E <
      ((SqRdBandHeavy (SqRdBandU B X) (SqRdBandRadius t m d q B Λ E):ℝ)+1)*(SqRdBandU B X)^2 :=
  (div_lt_iff₀ (pow_pos h.grid_main.1 _)).mp (Nat.lt_floor_add_one _)

end




section
variable {t m d q r Q B P N j : ℕ} {X Y Λ ε D E : ℝ}

theorem SqRd_band_exp (ht : 0 < (t:ℝ)) {k : ℕ} (h : N ≤ t^k)
    (he : (k:ℝ)*Real.log t ≤ E) : (N:ℝ) ≤ Real.exp E :=
  (Nat.cast_le.mpr h).trans ((SqRd_exp_pow ht k).symm.trans_le (Real.exp_le_exp.mpr he))

theorem SqRd_band_four {a b c d : ℕ} (ha : (a:ℝ) ≤ Real.exp (E/8))
    (hb : (b:ℝ) ≤ Real.exp (E/8)) (hc : (c:ℝ) ≤ Real.exp (E/8))
    (hd : (d:ℝ) ≤ Real.exp (E/8)) :
    ((a*b*c*d:ℕ):ℝ) ≤ Real.exp (E/2) := by
  push_cast
  calc
    _ ≤ Real.exp (E/8)*Real.exp (E/8)*Real.exp (E/8)*Real.exp (E/8) := by gcongr
    _ = _ := by rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]; congr 1; ring

theorem SqRdSize.band_coarse (h : SqRdSize t m d q r X) (he : (Real.log t)^10 ≤ E)
    (hp : P ≤ t^110) :
    ((P^(SqRdFlatLength t+1):ℕ):ℝ) ≤ Real.exp (E/8) := by
  have hh : P^(SqRdFlatLength t+1) ≤ t^(110*(SqRdFlatLength t+1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hp _
  apply SqRd_band_exp h.time hh
  push_cast
  have hl := zero_lt_one.trans_le h.logOne
  have hu : (SqRdFlatLength t:ℝ)+1 ≤ 6*Real.log t := by linarith [h.flat_length.2,h.log]
  calc
    _ ≤ 110*(6*Real.log t)*Real.log t := by gcongr
    _ = 660*(Real.log t)^2 := by ring
    _ ≤ ((Real.log t)^8/8)*(Real.log t)^2 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) h.log 8
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (Real.log t)^10/8 := by ring
    _ ≤ _ := by gcongr

theorem SqRdSize.band_grids (h : SqRdSize t m d q r X) (he : (Real.log t)^10 ≤ E) :
    ((t^201*t^201:ℕ):ℝ) ≤ Real.exp (E/8) := by
  apply SqRd_band_exp h.time (show t^201*t^201 ≤ t^402 by rw [← pow_add])
  have hl := zero_lt_one.trans_le h.logOne
  have hh : ((402:ℕ):ℝ) ≤ (Real.log t)^9/8 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) h.log 9
    norm_num
    linarith
  linarith only [mul_le_mul_of_nonneg_right hh hl.le,he]

theorem SqRdBand.heavy_cost (h : SqRdBand t m d q r Q B X Y Λ ε D)
    (hj : 56*Real.log t*j ≤ E) : (((d*t^4+1)^j:ℕ):ℝ) ≤ Real.exp (E/8) := by
  have ht := h.size.time
  have hd : d*t^4+1 ≤ t^7 := by
    have ht' : 2 ≤ t := by
      have hh : 100 ≤ t := by exact_mod_cast h.size.large
      omega
    have hh : d*t^4 ≤ t^6 := by
      have h₁ := Nat.mul_le_mul_right (t^4) (h.rank.trans h.size.upper)
      rwa [← pow_add] at h₁
    have he : t^6+1 ≤ t^6*t := by
      have h₁ := Nat.mul_le_mul_left (t^6) ht'
      have h₂ : 1 ≤ t^6 := one_le_pow₀ (by omega)
      omega
    exact (Nat.add_le_add_right hh _).trans (he.trans_eq (pow_succ t 6).symm)
  apply SqRd_band_exp ht (show (d*t^4+1)^j ≤ t^(7*j) by rw [pow_mul]; exact Nat.pow_le_pow_left hd _)
  push_cast
  linarith only [hj]

theorem SqRdBand.price (h : SqRdBand t m d q r Q B X Y Λ ε D)
    (he : (Real.log t)^10 ≤ E) (hp : P ≤ t^110) (hn : (N:ℝ) ≤ Real.exp (E/8)) :
    ((P^(SqRdFlatLength t+1) * (t^201*t^201) * (d*t^4+1)^
      SqRdBandHeavy (SqRdBandU B X) (SqRdBandRadius t m d q B Λ E) * N:ℕ):ℝ) ≤
      Real.exp (E/2) := by
  have he' := zero_lt_one.trans_le ((one_le_pow₀ h.size.logOne).trans he)
  exact SqRd_band_four (h.size.band_coarse he hp) (h.size.band_grids he)
    (h.heavy_cost (h.heavy_bound he')) hn

end




section
open Finset
variable {t m d q r Q B : ℕ} {X Y Λ ε D E F G : ℝ}

theorem SqRdBand.strip_mass (h : SqRdBand t m d q r Q B X Y Λ ε D) (he : 0 ≤ E) :
    q*((B:ℝ)^2*SqRdBandRadius t m d q B Λ E) ≤ 32000000*(Real.log t)^3*E := by
  have hq := Nat.cast_pos (α := ℝ) |>.mpr h.size.draws
  have hm := Nat.cast_pos (α := ℝ) |>.mpr h.size.mass
  have hl := zero_lt_one.trans_le h.size.logOne
  have hΛ := zero_lt_one.trans_le h.gain
  rw [h.radius_main]
  calc
    _ = (32000000*(Real.log t)^3*E)*(d/(Λ*m)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
      ((Nat.cast_le.mpr h.rank).trans (le_mul_of_one_le_left hm.le h.gain)))

theorem SqRdBand.strip_all (h : SqRdBand t m d q r Q B X Y Λ ε D)
    (hg : 1 ≤ G) (hf : 1 ≤ F) (he : 0 ≤ E)
    (hc : (d/(q:ℝ))/(G*Real.log t)/(B:ℝ)^2 ≤ SqRdBandRadius t m d q B Λ E) :
    (m:ℝ) ≤ SqRdBandStrip t G F E := by
  have hl := zero_lt_one.trans_le h.size.logOne
  have hG := zero_lt_one.trans_le hg
  have hb := zero_lt_one.trans_le h.letter.1
  have hq := Nat.cast_pos (α := ℝ) |>.mpr h.size.draws
  have hd := h.size.main
  have hm := Nat.cast_pos (α := ℝ) |>.mpr h.size.mass
  have ha := zero_lt_one.trans_le h.gain
  unfold SqRdBandRadius at hc
  field_simp at hc
  have hh : (m:ℝ) ≤ 32000000*G*(Real.log t)^4*E := by
    linarith only [hc,le_mul_of_one_le_left hm.le h.gain]
  have hu : 32000000*G ≤ 100000000*(F+G) := by linarith
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (by positivity)) he)

theorem SqRdBand.strip_partial (h : SqRdBand t m d q r Q B X Y Λ ε D)
    (hg : 1 ≤ G) (hf : 1 ≤ F) (he : 0 ≤ E) :
    160000*(27*E) + F*q*(B:ℝ)^2*SqRdBandRadius t m d q B Λ E ≤
    SqRdBandStrip t G F E := by
  have hF := zero_lt_one.trans_le hf
  have hh := mul_le_mul_of_nonneg_left (h.strip_mass he) hF.le
  have he' : E ≤ F*(Real.log t)^4*E :=
    le_mul_of_one_le_left he (one_le_mul_of_one_le_of_one_le hf (one_le_pow₀ h.size.logOne))
  have hl := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.size.logOne (by decide : 3 ≤ 4)) (mul_nonneg hF.le he)
  have hn := mul_nonneg (mul_nonneg (zero_le_one.trans hg) (pow_nonneg
    (zero_le_one.trans h.size.logOne) 4)) he
  unfold SqRdBandStrip
  linarith only [hh,he',hl,hn,he]

theorem SqRd_band_strip {ι A : Type*} [Fintype A] {S : Finset ι} {w : ι → A → ℤ}
    (h : SqRdBand t S.card (Fintype.card A) q r Q B X Y Λ ε D)
    (hg : 1 ≤ G) (hf : 1 ≤ F) (he : 0 ≤ E)
    (ha : SqAnFlat w S (1/(B*X^100))
      ((Fintype.card A/(q:ℝ))/(G*Real.log t)/(B:ℝ)^2) (1/200) (F*q*(B:ℝ)^2)) :
    SqAnStripBudget w S (2*SqRdBandU B X) (SqRdBandRadius t S.card (Fintype.card A) q B Λ E)
      (27*E) (SqRdBandStrip t G F E) := by
  have hF := zero_lt_one.trans_le hf
  rcases le_total ((Fintype.card A/(q:ℝ))/(G*Real.log t)/(B:ℝ)^2)
      (SqRdBandRadius t S.card (Fintype.card A) q B Λ E) with hh|hh
  · exact Or.inl (h.strip_all hg hf he hh)
  · exact Or.inr ⟨_,by positivity,SqAnFlat_mono ha h.flat_sup hh le_rfl le_rfl,
      h.strip_partial hg hf he⟩

end




section
open Finset
variable {ι π A : Type*} [Fintype A] {S : Finset ι}
  {R : π → A → ℤ} {n : π → ℤ} {b : A → ℝ} {w : ι → A → ℤ} {z : ι → ℤ}
  {t q r Q B P m d a : ℕ} {X Y Λ ε D F G C u δ I : ℝ}

set_option maxRecDepth 16384 in
theorem SqRd_band_build
    (h : SqRdBand t S.card (Fintype.card A) q r Q B X Y Λ ε D)
    (hg : 1 ≤ G) (hf : 1 ≤ F) (C : ℝ)
    (hd : SqAnRobust R ⌊(Fintype.card A:ℝ)/X^150⌋₊ D)
    (hr : ∀ j, SqAnDot (R j) b = (n j : ℝ)) (hb : ∀ i, |b i| ≤ 1)
    (hR : ∀ j, SqAnLength (R j) ≤ X^60)
    (hz : ∀ i ∈ S, |(z i:ℝ)+SqAnDot (w i) ((Q:ℝ) • b)| ≤ 3*Y)
    (hc : SqAnCoarse w z S B (SqRdBandH t (Fintype.card A) q) (SqRdBandE S.card) P)
    (hp : P ≤ t^110)
    (hflat : SqAnFlat w S (1/(B*X^100))
      ((Fintype.card A/(q:ℝ))/(G*Real.log t)/(B:ℝ)^2) (1/200) (F*q*(B:ℝ)^2))
    (hs : SqRdBandScalar z S t Y G F) :
    SqRdAnglesOn (SqRdSchedule t S.card (Fintype.card A) q X Λ ε C G) R n Q b w z S B := by
  intro E hl he
  change (Real.log t)^10 < E at hl
  have he' : 1 ≤ E := (one_le_pow₀ h.size.logOne).trans hl.le
  have hpos : 0 < E := zero_lt_one.trans_le he'
  obtain ⟨J,hJ,hsc⟩ := hs E hl.le
  have hstrip := SqRd_band_strip h hg hf hpos.le hflat
  have hh := SqAnAngular_level hd h.robust h.letter.1 hr hb hc
    (show 0 < 27*E by positivity) (h.level_le he.le) (h.size.depth he')
    h.size.band_grid.1 h.size.band_grid.2 (h.energy_mesh he')
    h.omitted.1 h.omitted.2 (h.radius_pos hpos).le (h.angular_loss hpos.le)
    h.grid_main.1 h.grid_main.2 (h.heavy E) (fun j => h.relation (hR j)) hstrip hsc
  exact ⟨_,_,_,_,_,h.price hl.le hp hJ,h.sup,h.radius_total he',fun i hi => h.error (hz i hi),hh⟩

omit [Fintype A] in
theorem SqRdLimits.band (h : SqRdLimits t m d q r Q B a X Y Λ u ε C G F D δ I)
    (hd : 1 ≤ D) (he : 50000*(27*ε) ≤ 1) (hl : 2700*D*Λ ≤ (Real.log t)^2) :
    SqRdBand t m d q r Q B X Y Λ ε D := by
  have hh : 1 ≤ 1024*SqRdK*D :=
    one_le_mul_of_one_le_of_one_le (by rw [SqRdK_value]; norm_num) hd
  have hdm : d ≤ m := Nat.cast_le (α := ℝ) |>.mp
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) hh).trans h.tail)
  exact ⟨h.size,hdm,h.gain,h.gainUpper,he,h.scalar,h.scalarRatio,h.range,h.rangeUpper,hd,hl⟩

end




section
open Finset

variable {ι A : Type*} [Fintype A] {S : Finset ι}
    {w : ι → A → ℤ} {z z₀ : ι → ℤ} {k l : ℤ}
    {B H E H' E' : ℝ} {P P' n t q : ℕ}

theorem SqRd_coarse_change (h : SqAnCoarse w z₀ S B H E P)
    (hk : k ≠ 0) (hz : ∀ i ∈ S, z₀ i = k*z i + l)
    (hh : H ≤ H') (he : E' ≤ E) (hp : P ≤ P') :
    SqAnCoarse w z S B H' E' P' := by
  let v (θ : UnitAddCircle) := SqAnMod (SqAnCenter θ/(k:ℝ))
  have hv (θ : UnitAddCircle) : k • v θ = θ := by
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
    unfold v
    rw [← SqAnMod_zsmul,mul_div_cancel₀ _ hk',SqAnCenter_mod]
  let f (a : SqAnPhase A) : SqAnPhase A :=
    (a.1,v a.2.1,a.2.2-l • v a.2.1)
  have heq (a : SqAnPhase A) (i : ι) (hi : i ∈ S) :
      SqAnValue (w i) (z₀ i) (f a) = SqAnValue (w i) (z i) a := by
    simp only [SqAnValue,f,hz i hi,add_smul,mul_comm k (z i),mul_smul,hv]
    abel
  let X := {a : SqAnPhase A // SqAnLevel w z S a ≤ E'}
  have hl (a : X) : SqAnLevel w z₀ S (f a.val) ≤ E := by
    apply le_trans _ (a.prop.trans he)
    exact le_of_eq (sum_congr rfl fun i hi => by rw [heq a.val i hi])
  exact SqAnCover_mono (SqAnCoarse_use h (fun a : X => f a.val) hl) hp
    (fun _ _ h' => h'.trans hh)

theorem SqRd_coarse_div (h : SqAnCoarse w z₀ S B H E P)
    (hk : k ≠ 0) (hz : ∀ i ∈ S, z₀ i = k*z i) :
    SqAnCoarse w z S B H E P :=
  SqRd_coarse_change h hk (l := 0) (fun i hi => by rw [hz i hi,add_zero]) le_rfl le_rfl le_rfl

def SqRdBroad (w : ι → A → ℤ) (z : ι → ℤ) (n : ℕ) (B H : ℝ) (P : ℕ) : Prop :=
  ∀ S : Finset ι, n ≤ S.card → ∀ E : ℝ, 50000*E ≤ S.card → SqAnCoarse w z S B H E P

theorem SqRdBroad.div (h : SqRdBroad w z₀ n B H P) (hs : n ≤ S.card)
    (hk : k ≠ 0) (hz : ∀ i ∈ S, z₀ i = k*z i) (he : 50000*E ≤ S.card) :
    SqAnCoarse w z S B H E P :=
  SqRd_coarse_div (h S hs E he) hk hz

theorem SqRdBroad.band (h : SqRdBroad w z₀ n B H P) (hs : n ≤ S.card)
    (hk : k ≠ 0) (hz : ∀ i ∈ S, z₀ i = k*z i)
    (hh : H ≤ SqRdBandH t (Fintype.card A) q) :
    SqAnCoarse w z S B (SqRdBandH t (Fintype.card A) q) (SqRdBandE S.card) P := by
  have he : 50000*SqRdBandE S.card ≤ S.card := by unfold SqRdBandE; linarith
  exact SqRd_coarse_change (h S hs _ he) hk (l := 0) (fun i hi => by rw [hz i hi,add_zero])
    hh le_rfl le_rfl

end




section
open Filter
variable {α κ K Λ w : ℝ} {a d t D k C q : ℕ}

noncomputable def SqTgBudget (q : ℕ) : ℕ := ⌊(q:ℝ)^(1/10:ℝ)⌋₊
noncomputable def SqTgLowLevel (t : ℕ) : ℝ := (Real.log t)^10

noncomputable def SqTgDefault (t q D k C : ℕ) (κ : ℝ) : SqTgParams where
  budget := SqTgBudget q
  localBound := 3*(2*(D:ℝ)) + 27*SqTgBudget q
  cutoff := κ*t
  loss := k+2
  colors := t^C
  tiny := 1/(t:ℝ)^100
  small := 1/(t:ℝ)^20
  large := (q:ℝ)^(1/80:ℝ)
  exceptions := ⌊(q:ℝ)^(1/60:ℝ)⌋₊
  tolerance := 4*SqTgLowLevel t

lemma SqTgBudget_le (hq : 1 ≤ q) : SqTgBudget q ≤ q := by
  have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
  have he := Real.rpow_le_rpow_of_exponent_le hh (show (1/10:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at he
  exact Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans he)

lemma SqTgDraw_le (hq : 1 ≤ q) : ⌈(q:ℝ)^(1/100:ℝ)⌉₊ ≤ q := by
  have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
  have he := Real.rpow_le_rpow_of_exponent_le hh (show (1/100:ℝ) ≤ 1 by norm_num)
  rw [Real.rpow_one] at he
  exact Nat.ceil_le.mpr he

lemma SqTgBudget_scaled (hα : α ≤ 1/4) (ht : 1 ≤ t)
    (ha : 10000 ≤ SqTgScale α d t) :
    (SqTgScale α d t:ℝ)*SqTgBudget (SqTgQ α t) ≤ (t:ℝ) := by
  have ha1 : (1:ℝ) ≤ SqTgScale α d t := by exact_mod_cast (show 1 ≤ _ by omega)
  have hq : (SqTgScale α d t:ℝ) ≤ SqTgQ α t := by
    simpa using (pow_le_pow_right₀ ha1 (show 1 ≤ 4 by decide)).trans (SqTgQ_min ha)
  have hq1 := ha1.trans hq
  have hb : (SqTgBudget (SqTgQ α t):ℝ) ≤ SqTgQ α t :=
    Nat.cast_le.mpr (SqTgBudget_le (by exact_mod_cast hq1))
  refine (mul_le_mul hq hb (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ?_
  rw [← pow_two]
  exact (pow_le_pow_right₀ hq1 (by decide : 2 ≤ 4)).trans (SqTgQ_fourth hα ht)

lemma SqTgDefault_gram (hα : α ≤ 1/4) (ht : 1 ≤ t)
    (ha : 10000 ≤ SqTgScale α d t) (hκ : 0 < κ)
    (hδ : 54000/κ ≤ (SqTgScale α d t:ℝ)) (hD : 12000*D ≤ κ*t)
    (k C : ℕ) :
    (SqTgDefault t (SqTgQ α t) D k C κ).localBound ≤ κ*t/1000 := by
  have h1 := mul_le_mul_of_nonneg_right ((div_le_iff₀' hκ).mp hδ)
    (Nat.cast_nonneg (α := ℝ) (SqTgBudget (SqTgQ α t)))
  have h2 := mul_le_mul_of_nonneg_left (SqTgBudget_scaled hα ht ha) hκ.le
  dsimp only [SqTgDefault]
  linarith only [h1,h2,hD]

lemma SqTgDefault_campaign (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hK : 0 ≤ K) (hk : (k:ℝ) ≤ K*Real.log t) (ht : 1 ≤ Real.log t)
    (hg : (SqTgDefault t (SqTgQ α t) D k C κ).localBound ≤ κ*t/1000) :
    SqTgCampaign (SqTgDefault t (SqTgQ α t) D k C κ) α (K+4) C 10 t := by
  have hcut : κ*t ≤ (t:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hκ'
  refine ⟨le_rfl,?_,hg.trans ?_,?_,hcut,?_,le_rfl,le_rfl,?_,le_rfl,?_,?_,rfl,rfl⟩
  · dsimp only [SqTgDefault]
    positivity
  · linarith [Nat.cast_nonneg (α := ℝ) t]
  · dsimp only [SqTgDefault]
    positivity
  · dsimp only [SqTgDefault]
    push_cast
    linarith
  · dsimp only [SqTgDefault]
    positivity
  · dsimp only [SqTgDefault,SqTgLowLevel]
    positivity
  · exact mul_le_mul_of_nonneg_right (by linarith) (Even.pow_nonneg (by decide) _)

lemma SqTgDefault_main_size (hD : 12000*D ≤ κ*t) (hκ : κ ≤ 1) : D ≤ t := by
  have hcut : κ*t ≤ (t:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hκ
  exact (Nat.cast_le (α := ℝ)).mp (by linarith [Nat.cast_nonneg (α := ℝ) D])



theorem SqTgDefault_eventually (hα : 0 < α) (hα' : α ≤ 1/4)
    (hκ : 0 < κ) (hκ' : κ ≤ 1) (hK : 0 ≤ K)
    (hΛ : 0 < Λ) (hw : 0 < w) (C : ℕ) :
    ∃ d : ℕ, ∀ᶠ t : ℕ in atTop, ∀ D k : ℕ,
      12000*D ≤ κ*t → (k:ℝ) ≤ K*Real.log t →
      let q := SqTgQ α t
      let a := SqTgScale α d t
      let b := SqTgDefault t q D k C κ
      SqTgScaleInput b t a d C ∧
      SqTgLowBudget b (SqTgSchedule b t a d C) (SqTgLowLevel t) Λ w ∧
      (t:ℝ) ≤ a*b.cutoff ∧ 1 ≤ b.cutoff ∧ D ≤ t ∧ 1 ≤ q ∧
      q ≤ t ∧ ⌈(q:ℝ)^(1/100:ℝ)⌉₊ ≤ t := by
  obtain ⟨d,hd⟩ := SqTgCap_exists hα C
  have hα1 : α ≤ 1 := by linarith
  refine ⟨d,?_⟩
  filter_upwards [SqTgScale_eventually hα hα1 (K+4) 10 hd,
    SqTgLow_eventually hα hα1 (K+4) 10 hd hκ hΛ hw,
    (SqTgScale_tendsto hα d).eventually_ge_atTop 10000,
    (SqTgScale_real hα d).eventually_ge_atTop (54000/κ),eventually_ge_atTop (1:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with t hs hl ha hδ ht hlog
  intro D k hD hk
  let b := SqTgDefault t (SqTgQ α t) D k C κ
  have hg := SqTgDefault_gram hα' ht ha hκ hδ hD k C
  have hb := SqTgDefault_campaign hκ hκ' hK hk hlog hg
  have h1 : 1 ≤ κ*(SqTgScale α d t:ℝ) :=
    le_trans (by norm_num : (1:ℝ) ≤ 54000) ((div_le_iff₀' hκ).mp hδ)
  have hc := SqTgScale_cutoff (b:=b) hα1 ht ha hκ h1 le_rfl
  have ha1 : (1:ℝ) ≤ SqTgScale α d t := by exact_mod_cast (show 1 ≤ _ by omega)
  have hq : 1 ≤ SqTgQ α t := by
    exact_mod_cast (one_le_pow₀ ha1).trans (SqTgQ_min ha)
  have hq' := SqTgQ_le hα1 ht
  refine ⟨hs _ hb,hl _ hb le_rfl hg _ rfl,?_,(one_le_pow₀ ha1).trans hc,
    SqTgDefault_main_size hD hκ',hq,hq',(SqTgDraw_le hq).trans hq'⟩
  dsimp only [SqTgDefault]
  linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) t)]

end


section
open Finset

open scoped Classical RealInnerProductSpace

variable {ι κ D I Γ : Type*} [Fintype ι] [Fintype D] [AddCommGroup Γ]
    {R : κ → ι → ℤ} {s L K M C H ρ : ℝ} {Z n k B Q : ℕ} {r : ι → ℝ}
    {v : ι → Γ} {e g : Γ} {z : I → ℤ} {d : κ → ℤ}
    {A : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)}
    {W : I → D → SqMdDraw ι B} {T : Finset I}

theorem SqAnAngular_mono {w : I → ι → ℤ} {U u G γ δ : ℝ}
    {N N' : ℕ} (h : SqAnAngular R d Q r w z T U u G γ δ N) (hn : N ≤ N') :
    SqAnAngular R d Q r w z T U u G γ δ N' :=
  SqAnCover_mono h hn (fun _ _ => id)



def SqAnTagC (p : SqTgParams) (R : κ → ι → ℤ) (d : κ → ℤ) (Q : ℕ)
    (r : ι → ℝ) (w : I → ι → ℤ) (z : I → ℤ) (T : Finset I) (σ L : ℝ) : Prop :=
  (∃ u G γ δ, SqAnAngular R d Q r w z T p.tiny u G γ δ p.colors ∧
    σ*G + L^2*γ^2 + δ^2 ≤ p.small^2) ∧
  ∃ u G γ δ C, SqAnAngular R d Q r w z T p.large u G γ δ p.colors ∧
    SqAnFlat w T u G (1/200) C ∧ 0 ≤ C ∧ 0 ≤ γ ∧ 3*L*γ + δ ≤ 1/5 ∧ C*G ≤ p.exceptions




theorem SqAnModel_inputs (p : SqTgParams)
    (h : SqAnModel R ((Q:ℝ) • r) v e g A (s/B) L)
    (hr : SqAnRelations R d Q v e) (hgen : SqAnGenerate v e g)
    (hB : 0 < (B:ℝ)) (hL : 0 < L) (hs : 0 < s)
    (hscale : (Fintype.card D:ℝ)*s^2 = Fintype.card ι)
    (hz : ∀ i ∈ T, |(z i:ℝ)+SqAnDot (SqAnWord (W i)) ((Q:ℝ) • r)| ≤ 3*L)
    (hU : SqPrU (SqPrLetters W) (SqPrCoeffs SqPrDifference W) s ρ K H n (k+1))
    (hrob : SqAnRealRobust R Z C) (hC : 0 < C)
    (hM : K*C ≤ M^2) (hH : M^2 ≤ H) (hρ : 0 < ρ)
    (hZ : ((k+1:ℕ):ℝ)*(s^2*M^2) ≤ Z*ρ^2)
    (ht : n + p.budget ≤ T.card) (hb : M^2*p.cutoff ≤ 10*n)
    (hk : k+2 ≤ p.loss)
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) p.budget 2)
    (hcost : 3*(2*Fintype.card ι : ℝ) + 27*p.budget ≤ p.localBound)
    (htiny : 0 ≤ p.tiny) (hsmall : 0 ≤ p.small) (hlarge : 0 ≤ p.large)
    (hc : ∀ S, SqTgThin T S p.budget →
      SqAnTagC p R d Q r (SqAnWord ∘ W) z S ((s/B)⁻¹^2) L) :
    SqTgInputs p A (SqAnRows v e g (SqAnWord ∘ W) z) T := by
  have hd := SqAnModel_dual h (by positivity) hL.ne'
  constructor
  · intro F hF hf x
    exact (SqAnModel_local h hB hL hl (by norm_num) hscale hz F hF hf x).trans
      (mul_le_mul_of_nonneg_right hcost (sq_nonneg _))
  · intro S hS
    have hn : n ≤ S.card := Nat.le_of_add_le_add_right (ht.trans hS.2)
    have hc' : M^2*p.cutoff ≤ 10*S.card :=
      hb.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num))
    obtain ⟨J,inst,hJ,P,hP⟩ :=
      SqAnModel_spectral (z:=z) h hB hU hrob hC hM hH hρ hZ hn hc'
    exact ⟨J,inst,hJ.trans hk,P,hP⟩
  · intro S hS
    obtain ⟨u,G,γ,δ,ha,he⟩ := (hc S hS).1
    exact SqAnAngular_tiny ha hr hgen hd htiny (sq_nonneg _) (sq_nonneg _) hsmall he
  · intro S hS
    obtain ⟨u,G,γ,δ,C',ha,hf,hC',hγ,he,he'⟩ := (hc S hS).2
    exact SqAnAngular_large ha hr hgen hd hlarge hf hC' (fun i hi =>
      (add_le_add_left (mul_le_mul_of_nonneg_right (hz i (hS.1 hi)) hγ) δ).trans he) he'

end




section
open Finset
variable {ι I D : Type*} [Fintype ι] [Fintype D] {B f : ℕ} {u G E : ℝ}
    {W : I → D → SqMdDraw ι B} {b : SqTgParams} {t a d C : ℕ}

noncomputable def SqTgFlatCost (q B : ℕ) : ℝ := 80000*q*(B:ℝ)^2

lemma SqTgFlatCost_nonneg (q B : ℕ) : 0 ≤ SqTgFlatCost q B := by
  unfold SqTgFlatCost
  positivity

lemma SqTgFlat_local_one (hB : 0 < (B:ℝ))
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) f 2)
    (x : ι → ℝ) (F : Finset I) (hf : F.card ≤ f)
    (hs : ∀ i ∈ F, 1/200 ≤ |SqAnDot (SqAnWord (W i)) x|) :
    (F.card:ℝ) ≤ SqTgFlatCost (Fintype.card D) B * (∑ j, (x j)^2) := by
  have hh (i : I) : SqAnDot (SqAnWord (W i)) x =
      B*SqPrEval (SqPrLetters W i) (SqPrCoeffs SqPrDifference W i) x :=
    SqAnWord_real hB _ _
  have h1 := SqPr_square_lower (f := fun i => SqAnDot (SqAnWord (W i)) x)
    (by norm_num : (0:ℝ) ≤ 1/200) hs
  simp_rw [hh, mul_pow, ← mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (hl F hf x) (sq_nonneg _))
  unfold SqTgFlatCost
  unfold SqPrSq at h2
  linarith only [h2]

theorem SqTgFlat_local (hB : 0 < (B:ℝ))
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) f 2)
    (hG : SqTgFlatCost (Fintype.card D) B*G < f) (T : Finset I) (u : ℝ) :
    SqAnFlat (SqAnWord ∘ W) T u G (1/200) (SqTgFlatCost (Fintype.card D) B) := by
  classical
  intro x _ hx
  let F := T.filter fun i => 1/200 ≤ |SqAnDot (SqAnWord (W i)) x|
  have hF (S : Finset I) (hS : S ⊆ F) (hf : S.card ≤ f) :
      (S.card:ℝ) ≤ SqTgFlatCost (Fintype.card D) B * (∑ j, (x j)^2) :=
    SqTgFlat_local_one hB hl x S hf (fun _ hi => (mem_filter.mp (hS hi)).2)
  have he : F.card ≤ f := by
    by_contra! h
    obtain ⟨S,hS,hf⟩ := exists_subset_card_eq h.le
    have hh := (hF S hS hf.le).trans (mul_le_mul_of_nonneg_left hx
      (SqTgFlatCost_nonneg _ _))
    rw [hf] at hh
    exact hG.not_ge hh
  have hh : ∑ i ∈ T, SqAnInd (1/200 ≤ |SqAnDot ((SqAnWord ∘ W) i) x|) = (F.card:ℝ) := by
    simp only [SqAnInd,Function.comp_apply,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  exact hh.le.trans (hF F Subset.rfl he)

lemma SqTgScale_exception_lt (h : SqTgScaleInput b t a d C) :
    b.exceptions < b.budget := by
  have ha := h.scale
  refine h.exceptionsUpper.trans_lt (lt_of_lt_of_le ?_ h.budget)
  exact (pow_lt_pow_iff_right₀ (show 1 < a by omega)).mpr (by omega)

lemma SqTgScale_flatCost (h : SqTgScaleInput b t a d C) {q : ℕ}
    (hG : (q:ℝ)*B^2*G ≤ a*b.large) :
    160000*b.large + SqTgFlatCost q B*G ≤ b.exceptions := by
  have ha := h.scale
  have ha' : (10000:ℝ) ≤ a := by exact_mod_cast ha
  have hp : (1:ℝ) ≤ a := by linarith
  have h1 : 160000+80000*(a:ℝ) ≤ (a:ℝ)^3 := by
    have h2 := mul_le_mul_of_nonneg_right ha' (sq_nonneg (a:ℝ))
    have h3 := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) a)
    linarith
  have h0 := le_trans (by positivity) h.large
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  have h3 := mul_le_mul_of_nonneg_left h.largeUpper (by positivity : 0 ≤ (a:ℝ)^3)
  have h4 : (a:ℝ)^3 * (a:ℝ)^(140*(d+1)) ≤ b.exceptions := by
    rw [← pow_add]
    refine (pow_le_pow_right₀ hp (show 3+140*(d+1) ≤ 150*(d+1) by omega)).trans ?_
    exact_mod_cast h.exceptions
  unfold SqTgFlatCost
  linarith only [h2,h3,h4,hG]

theorem SqTgScale_flat (h : SqTgScaleInput b t a d C) (hB : 0 < (B:ℝ))
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) b.budget 2)
    (hG : (Fintype.card D:ℝ)*B^2*G ≤ a*b.large) (T : Finset I) (u : ℝ) :
    SqAnFlat (SqAnWord ∘ W) T u G (1/200) (SqTgFlatCost (Fintype.card D) B) := by
  refine SqTgFlat_local hB hl ?_ T u
  have he : (b.exceptions:ℝ) < b.budget := by exact_mod_cast SqTgScale_exception_lt h
  have h0 : 0 ≤ b.large := le_trans (by positivity) h.large
  linarith only [SqTgScale_flatCost h hG,h0,he]

theorem SqTgScale_strip (h : SqTgScaleInput b t a d C) (hB : 0 < (B:ℝ))
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) b.budget 2)
    (hE : E ≤ b.large) (hG : (Fintype.card D:ℝ)*B^2*G ≤ a*b.large)
    (T : Finset I) (u : ℝ) :
    SqAnStripBudget (SqAnWord ∘ W) T u G E b.exceptions :=
  Or.inr ⟨_,SqTgFlatCost_nonneg _ _,SqTgScale_flat h hB hl hG T u,
    by linarith only [SqTgScale_flatCost h hG,hE]⟩

end




section
open Finset
variable {t a d C q B : ℕ} {s G L γ δ : ℝ} {b : SqTgParams}

lemma SqTgAngles_scalar (ht : (100:ℝ) ≤ t) (hγ : |L*γ| ≤ 1/(t:ℝ)^21)
    (hδ : |δ| ≤ 1/(t:ℝ)^21) : 3*L*γ + δ ≤ 1/5 := by
  have hp : (100:ℝ) ≤ (t:ℝ)^21 := SqTgPower_le ht (by decide)
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 100) hp
  linarith only [he,(le_abs_self _).trans hγ,(le_abs_self _).trans hδ]

set_option maxRecDepth 16384 in
lemma SqTgAngles_smallCost (ht : (100:ℝ) ≤ t) (ha : a ≤ t) :
    (a:ℝ)*(1/(t:ℝ)^100) + (1/(t:ℝ)^21)^2 + (1/(t:ℝ)^21)^2 ≤ (1/(t:ℝ)^20)^2 := by
  have ht0 : (0:ℝ) < t := by linarith
  have ht1 : (1:ℝ) ≤ t := by linarith
  have h1 : (a:ℝ)*(1/(t:ℝ)^100) ≤ 1/(t:ℝ)^42 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha)
      (by positivity : 0 ≤ (t:ℝ)^42)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ ht1 (by decide)
  refine (add_le_add_left (add_le_add_left h1 _) _).trans ?_
  rw [div_pow,one_pow,← pow_mul,div_pow,one_pow,← pow_mul]
  change 1/(t:ℝ)^42+1/(t:ℝ)^42+1/(t:ℝ)^42 ≤ 1/(t:ℝ)^40
  field_simp
  nlinarith

lemma SqTgAngles_small {D : ℕ} (ht : (100:ℝ) ≤ t) (ha : a ≤ t)
    (hD : 1 ≤ D) (hs : 0 < s) (hB : 0 < (B:ℝ))
    (hn : (q:ℝ)*s^2 = D) (hG : (q:ℝ)*B^2*G ≤ a*(1/(t:ℝ)^100))
    (hγ : |L*γ| ≤ 1/(t:ℝ)^21) (hδ : |δ| ≤ 1/(t:ℝ)^21) :
    (s/B)⁻¹^2*G + L^2*γ^2 + δ^2 ≤ (1/(t:ℝ)^20)^2 := by
  have hD' : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hm : (s/B)⁻¹^2*G ≤ a*(1/(t:ℝ)^100) := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hD')
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hD')
    rw [← hn,show (q:ℝ)*s^2*((s/B)⁻¹^2*G) = q*B^2*G by field_simp]
    exact hG
  have h2 : L^2*γ^2 ≤ (1/(t:ℝ)^21)^2 := by
    simpa only [sq_abs,mul_pow L γ] using pow_le_pow_left₀ (abs_nonneg _) hγ 2
  have h3 : δ^2 ≤ (1/(t:ℝ)^21)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hδ 2
  exact (add_le_add (add_le_add hm h2) h3).trans (SqTgAngles_smallCost ht ha)

variable {ι κ I D : Type*} [Fintype ι] [Fintype D]
    {R : κ → ι → ℤ} {l : κ → ℤ} {Q : ℕ} {r : ι → ℝ}
    {W : I → D → SqMdDraw ι B} {z : I → ℤ} {T : Finset I}



def SqTgAngle (b : SqTgParams) (t a : ℕ) (R : κ → ι → ℤ)
    (l : κ → ℤ) (Q : ℕ) (r : ι → ℝ) (W : I → D → SqMdDraw ι B)
    (z : I → ℤ) (T : Finset I) (L E : ℝ) : Prop :=
  ∃ (u G γ δ : ℝ) (N : ℕ), N ≤ b.colors ∧
    SqAnAngular R l Q r (SqAnWord ∘ W) z T E u G γ δ N ∧
    (Fintype.card D:ℝ)*B^2*G ≤ a*E ∧
    0 ≤ γ ∧ |L*γ| ≤ 1/(t:ℝ)^21 ∧ |δ| ≤ 1/(t:ℝ)^21

theorem SqTgAngles_tag (h : SqTgScaleInput b t a d C)
    (htiny : b.tiny = 1/(t:ℝ)^100) (hsmall : b.small = 1/(t:ℝ)^20)
    (hD : 1 ≤ Fintype.card ι) (hs : 0 < s) (hB : 0 < (B:ℝ))
    (hn : (Fintype.card D:ℝ)*s^2 = Fintype.card ι)
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) b.budget 2)
    (h1 : SqTgAngle b t a R l Q r W z T L b.tiny)
    (h2 : SqTgAngle b t a R l Q r W z T L b.large) :
    SqAnTagC b R l Q r (SqAnWord ∘ W) z T ((s/B)⁻¹^2) L := by
  have ha := h.scale
  have hat := h.order
  have ht : (100:ℝ) ≤ t := by exact_mod_cast (show 100 ≤ t by omega)
  constructor
  · obtain ⟨u,G,γ,δ,N,hN,hc,hG,_,hγ,hd⟩ := h1
    refine ⟨u,G,γ,δ,SqAnAngular_mono hc hN,?_⟩
    rw [htiny] at hG
    rw [hsmall]
    exact SqTgAngles_small ht hat hD hs hB hn hG hγ hd
  · obtain ⟨u,G,γ,δ,N,hN,hc,hG,h0,hγ,hd⟩ := h2
    refine ⟨u,G,γ,δ,_,SqAnAngular_mono hc hN,SqTgScale_flat h hB hl hG T u,
      SqTgFlatCost_nonneg _ _,h0,SqTgAngles_scalar ht hγ hd,?_⟩
    have hu : 0 ≤ b.large := le_trans (by positivity) h.large
    linarith only [SqTgScale_flatCost h hG,hu]

end




section
variable {α : ℝ} {a d t C j q : ℕ} {b : SqTgParams}

def SqTgStride (a d : ℕ) : ℕ := a^(1000*(d+1))

lemma SqTgStride_min (ha : 1 ≤ a) (d : ℕ) : a ≤ SqTgStride a d := by
  simpa only [SqTgStride,pow_one] using Nat.pow_le_pow_right ha
    (show 1 ≤ 1000*(d+1) by omega)

lemma SqTgStride_ten (a d : ℕ) : SqTgStride a d ^ 10 = a^(10000*(d+1)) := by
  rw [SqTgStride,← pow_mul,show 1000*(d+1)*10 = 10000*(d+1) by omega]

lemma SqTgStride_eleven (a d : ℕ) : SqTgStride a d ^ 11 = a^(11000*(d+1)) := by
  rw [SqTgStride,← pow_mul,show 1000*(d+1)*11 = 11000*(d+1) by omega]

lemma SqTgStride_range (ha : 10000 ≤ SqTgScale α d t) :
    (SqTgStride (SqTgScale α d t) d)^10 ≤ SqTgQ α t ∧
    (t:ℝ)^α ≤ (SqTgStride (SqTgScale α d t) d:ℝ)^11 := by
  rw [SqTgStride_ten,← Nat.cast_pow,SqTgStride_eleven,Nat.cast_pow]
  exact ⟨(SqTgScale_bounds ha).1,(SqTgScale_bounds ha).2.2⟩

lemma SqTgStride_depth_exists (hα : 0 < α) : ∃ j : ℕ, (1111:ℝ) ≤ α*j := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1111/α)
  exact ⟨j,((div_lt_iff₀' hα).mp hj).le⟩

set_option maxRecDepth 16384 in
lemma SqTgStride_depth (ha : 10000 ≤ SqTgScale α d t) (ht : 1 ≤ t)
    (hj : (1111:ℝ) ≤ α*j) :
    t^101 ≤ (SqTgStride (SqTgScale α d t) d)^j := by
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have he := Real.rpow_le_rpow_of_exponent_le ht1 hj
  rw [Real.rpow_mul_natCast (Nat.cast_nonneg _)] at he
  have hh := he.trans (pow_le_pow_left₀ (by positivity) (SqTgStride_range ha).2 _)
  have he' : ((t:ℝ)^101)^11 ≤ ((SqTgStride (SqTgScale α d t) d:ℝ)^j)^11 := by
    rw [← pow_mul,← pow_mul, mul_comm j, pow_mul _ 11]
    simpa only [show 101*11 = 1111 by decide, Real.rpow_ofNat] using hh
  by_contra! h
  have hl : (SqTgStride (SqTgScale α d t) d:ℝ)^j < (t:ℝ)^101 := by exact_mod_cast h
  exact he'.not_gt (pow_lt_pow_left₀ hl (by positivity) (by decide))

lemma SqTgStride_lt (ha : 10000 ≤ a) (hq : a^(10000*(d+1)) ≤ q) :
    SqTgStride a d < q := by
  unfold SqTgStride
  refine lt_of_lt_of_le ?_ hq
  exact (pow_lt_pow_iff_right₀ (show 1 < a by omega)).mpr (by omega)

set_option maxRecDepth 65536 in
lemma SqTgStride_large (h : SqTgScaleInput b t a d C)
    (hq : a^(10000*(d+1)) ≤ q) :
    (a:ℝ)*b.large*(SqTgStride a d:ℝ)^4 < q := by
  have ha := h.scale
  have ha1 : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.largeUpper (Nat.cast_nonneg _)) (by positivity)) ?_
  rw [SqTgStride,Nat.cast_pow,← pow_mul (a:ℝ) _ 4,mul_assoc, ← pow_add _ (140*(d+1)),← pow_succ']
  have aux (i j : ℕ) (hij : i < j) (hbound : (a:ℝ)^j ≤ q) : (a:ℝ)^i < q :=
    (pow_lt_pow_right₀ ha1 hij).trans_le hbound
  refine aux _ (10000*(d+1)) ?_ ?_
  · omega
  · exact_mod_cast hq

set_option maxRecDepth 65536 in
lemma SqTgStride_early (h : SqTgScaleInput b t a d C)
    (hq : a^(10000*(d+1)) ≤ q) (hqt : q ≤ t) {a₀ : ℝ} (ha₀ : Real.sqrt t ≤ a₀) :
    100*(b.exceptions:ℝ) < a₀ := by
  have ha := h.scale
  have ha1 : (1:ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have ha100 : (100:ℝ) ≤ a := by linarith [show (10000:ℝ) ≤ a by exact_mod_cast ha]
  have he : (b.exceptions:ℝ) ≤ (a:ℝ)^(200*(d+1)) := by exact_mod_cast h.exceptionsUpper
  refine lt_of_lt_of_le ?_ ha₀
  rw [Real.lt_sqrt (by positivity)]
  refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (mul_le_mul ha100 he (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _) ?_
  rw [← pow_succ',← pow_mul]
  have aux (i j : ℕ) (hij : i < j) (hbound : (a:ℝ)^j ≤ t) : (a:ℝ)^i < t :=
    (pow_lt_pow_right₀ ha1 hij).trans_le hbound
  refine aux _ (10000*(d+1)) ?_ ?_
  · omega
  · exact_mod_cast hq.trans hqt

lemma SqTgStride_count {P A p k : ℕ} (ht : 1 ≤ t) (hP : P ≤ t^p)
    (hA : A ≤ t^k) (hj : p*(j+1)+202+k ≤ C) :
    P^(j+1)*(t^101*t^101)*A ≤ t^C := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP (j+1))) hA).trans ?_
  rw [← pow_mul,← pow_add _ 101,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right ht hj

end




section
variable {t a M E E₀ H C B D q Z G γ L Q X : ℝ}

lemma SqTgPatch_depth (ht : 1 ≤ t) (hE : 1/t^100 ≤ E) (he : E₀ ≤ t)
    (hx : t^101 ≤ X) : E₀ ≤ X^2*E := by
  have ht0 : 0 < t := by linarith
  have h1 : 1 ≤ X := (one_le_pow₀ ht).trans hx
  refine he.trans (le_trans ?_ (mul_le_mul (hx.trans (by nlinarith)) hE
    (by positivity) (sq_nonneg _)))
  rw [pow_succ t 100]
  exact le_of_eq (by field_simp)

lemma SqTgPatch_z (h0 : 1 ≤ M) (hC : 1 ≤ C) (hH : 1 ≤ H) (ha : a ≤ M)
    (hq : M^10 ≤ q) (hZ : 0 ≤ Z) (hz : E₀ ≤ Z*M^5)
    (hc : 160*C*H*q ≤ a*E₀) (ha' : 0 ≤ a) :
    4*H ≤ Z ∧ 4*(M^2*(10*C*H)) ≤ Z := by
  have hq0 : 0 < q := zero_lt_one.trans_le ((one_le_pow₀ h0).trans hq)
  have hc0 : 0 < C := by linarith
  have hh0 : 0 < H := by linarith
  have hm0 : 0 < M := by linarith
  have h1 : 4*(M^2*(10*C*H)) ≤ Z := by
    apply le_of_mul_le_mul_right _ hq0
    have hu := mul_le_mul_of_nonneg_right
      (hc.trans (mul_le_mul_of_nonneg_left hz ha')) (sq_nonneg M)
    have hv := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ Z*M^7)
    have hw := mul_le_mul_of_nonneg_left
      ((pow_le_pow_right₀ h0 (by decide : 8 ≤ 10)).trans hq) hZ
    linarith only [hu,hv,hw,show 0 ≤ Z*q by positivity]
  refine ⟨le_trans ?_ h1,h1⟩
  have hu := mul_le_mul_of_nonneg_right hC hh0.le
  have hv := le_mul_of_one_le_left (show 0 ≤ 10*C*H by positivity) (one_le_pow₀ h0 (n:=2))
  linarith only [hu,hv,hh0]

lemma SqTgPatch_margin (ht : 1 ≤ t) (hq' : q ≤ t)
    (hb : 0 ≤ B) (hb' : B ≤ t) (hd : 0 ≤ D) (hd' : D ≤ t)
    (hx : 0 ≤ X) (hx' : X ≤ 1/t^100) :
    q*B^2*(D*X^2) ≤ 1/t^100 := by
  have ht0 : 0 < t := by linarith
  have h1 := mul_le_mul hq' (pow_le_pow_left₀ hb hb' 2) (sq_nonneg _) ht0.le
  have h2 := mul_le_mul hd' (pow_le_pow_left₀ hx hx' 2) (sq_nonneg _) ht0.le
  refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans ?_
  have h3 := one_le_pow₀ ht (n := 96)
  field_simp
  exact h3

lemma SqTgPatch_tiny (ht : 1 ≤ t) : 1/t^100 ≤ 1/t^21 :=
  one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans_le ht) _)
    (pow_le_pow_right₀ ht (by decide))

lemma SqTgPatch_mass (ha : 4 ≤ a) (hE : 1/t^100 ≤ E) (ht : 1 ≤ t)
    (hq' : q ≤ t) (hb : 0 ≤ B) (hb' : B ≤ t)
    (hd : 0 ≤ D) (hd' : D ≤ t) (hx : 0 ≤ X) (hx' : X ≤ 1/t^100)
    (hg : q*B^2*G = a*E/4) :
    q*B^2*(2*(G + D*X^2)) ≤ a*E := by
  have ht' : 0 < t := by linarith
  have he : 0 ≤ E := le_trans (by positivity) hE
  have hh := SqTgPatch_margin ht hq' hb hb' hd hd' hx hx'
  linarith only [hh,hg,hE,mul_le_mul_of_nonneg_right ha he]

lemma SqTgPatch_width (ht : 100 ≤ t) (hM : 100 ≤ M) (hm : M ≤ t)
    (hx : 0 ≤ X) (hx' : X ≤ 1/t^100) {R : ℝ} (hr : R ≤ M) :
    R*(2*(1/M^2)+X) < 1 := by
  have hM0 : 0 < M := by linarith
  have ht0 : 0 < t := by linarith
  have hh : M*(2*(1/M^2)) ≤ 1/10 := by
    field_simp
    linarith
  have hk : t*(1/t^100) ≤ 1/10 := by
    have hw := SqTgPower_le ht (n := 99) (by decide)
    field_simp
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (by positivity)) ?_
  rw [mul_add]
  linarith only [hh,hk,mul_le_mul hm hx' hx ht0.le]

lemma SqTgPatch_light (hm : 0 < M) (hq : 0 < q) (hb : 1 ≤ B)
    (hG : q*B^2*G ≤ a*E) (hG' : a*E*M^4 < q) (hg : 0 ≤ G) :
    G < (1/M^2)^2 := by
  rw [div_pow,one_pow,← pow_mul,show 2*2 = 4 by decide,lt_div_iff₀ (by positivity)]
  have hh := le_mul_of_one_le_left hg (one_le_pow₀ hb (n := 2))
  have hk : q*G ≤ a*E := (mul_le_mul_of_nonneg_left hh hq.le).trans (by rwa [← mul_assoc])
  apply lt_of_mul_lt_mul_left _ hq.le
  linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ M^4 by positivity),hG']

lemma SqTgPatch_target (hq : 0 < q) (he : 0 ≤ E)
    (hc : 160*C*H*q ≤ a*E₀) (hg : q*B^2*G = a*E/4) :
    40*C*H*E ≤ B^2*G*E₀ := by
  apply le_of_mul_le_mul_left _ hq
  linarith only [mul_le_mul_of_nonneg_right hc he,congrArg (fun x => x*E₀) hg]

end




section
variable {t a d j q D B Q Z C : ℕ} {K H E₀ E γ L : ℝ} {b : SqTgParams}

structure SqTgDilation (b : SqTgParams) (t a d j q D B Q Z : ℕ)
    (K H E₀ γ L : ℝ) : Prop where
  range : a^(10000*(d+1)) ≤ q
  draws : q ≤ t
  letters : D ≤ t
  bound : B ≤ t
  digit : 0 < (B:ℝ)
  depth : t^101 ≤ (SqTgStride a d)^j
  coarse : b.large ≤ E₀
  level : E₀ ≤ t
  mass : 1 ≤ H
  robust : 1 ≤ K
  main : 160*K*H*q ≤ a*E₀
  erase : E₀ ≤ Z*(SqTgStride a d:ℝ)^5
  scale : (Q:ℝ) ≤ L
  width : 0 ≤ γ
  mesh : L*γ ≤ 1/(t:ℝ)^100

noncomputable def SqTgPatchG (a q B : ℕ) (E : ℝ) : ℝ :=
  a*E/(4*q*(B:ℝ)^2)

lemma SqTgDilation_stride (h : SqTgScaleInput b t a d C)
    (hd : SqTgDilation b t a d j q D B Q Z K H E₀ γ L) :
    (100:ℝ) ≤ SqTgStride a d ∧ (a:ℝ) ≤ SqTgStride a d ∧
    (SqTgStride a d:ℝ) ≤ t ∧ (0:ℝ) < q := by
  have ha := h.scale
  have hm := SqTgStride_min (show 1 ≤ a by omega) d
  have hq := SqTgStride_lt ha hd.range
  have hqt := hd.draws
  exact ⟨by exact_mod_cast (show 100 ≤ SqTgStride a d by omega),Nat.cast_le.mpr hm,
    Nat.cast_le.mpr (hq.le.trans hqt),by exact_mod_cast (show 0 < q by omega)⟩

lemma SqTgDilation_G (h : SqTgScaleInput b t a d C)
    (hd : SqTgDilation b t a d j q D B Q Z K H E₀ γ L)
    (he : 0 ≤ E) (he' : E ≤ b.large) :
    let G := SqTgPatchG a q B E
    (q:ℝ)*B^2*G = a*E/4 ∧ 0 ≤ G ∧ (q:ℝ)*B^2*G ≤ a*b.large ∧
    40*K*H*E ≤ (B:ℝ)^2*G*E₀ ∧ G < ((0:ℕ)+1:ℝ)*(1/(SqTgStride a d:ℝ)^2)^2 := by
  obtain ⟨hm,_,_,hq⟩ := SqTgDilation_stride h hd
  have hB := hd.digit
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by exact_mod_cast hB)
  let G := SqTgPatchG a q B E
  have h₁ : (q:ℝ)*B^2*G = a*E/4 := by unfold G SqTgPatchG; field_simp
  have h₂ : (q:ℝ)*B^2*G ≤ a*b.large := by
    have hu := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) a)
    linarith only [hu,h₁,mul_nonneg (Nat.cast_nonneg (α := ℝ) a) he]
  have h₃ : 0 ≤ G := by unfold G SqTgPatchG; positivity
  refine ⟨h₁,h₃,h₂,SqTgPatch_target hq he hd.main h₁,?_⟩
  simpa only [Nat.cast_zero,zero_add,one_mul] using
    SqTgPatch_light (show 0 < (SqTgStride a d:ℝ) by linarith) hq hB' h₂
      (SqTgStride_large h hd.range) h₃

lemma SqTgDilation_mesh (h : SqTgScaleInput b t a d C)
    (hd : SqTgDilation b t a d j q D B Q Z K H E₀ γ L)
    (he : 1/(t:ℝ)^100 ≤ E) :
    E₀*(B:ℝ)^2 * (D*(1/(t:ℝ)^100)^2) ≤ H*E ∧
    (q:ℝ)*B^2*(2*(SqTgPatchG a q B E + D*(Q*γ)^2)) ≤ a*E ∧
    |L*γ| ≤ 1/(t:ℝ)^21 ∧ |1/(t:ℝ)^100| ≤ 1/(t:ℝ)^21 := by
  have ha := h.scale
  have ht := h.order
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have he' : 0 ≤ E := le_trans (by positivity) he
  have hB := hd.digit
  have hq := (SqTgDilation_stride h hd).2.2.2
  have hG : (q:ℝ)*B^2*SqTgPatchG a q B E = a*E/4 := by
    unfold SqTgPatchG
    field_simp
  have hγ := hd.width
  have hL : 0 ≤ L := (Nat.cast_nonneg _).trans hd.scale
  have h1 := (mul_le_mul_of_nonneg_right hd.scale hγ).trans hd.mesh
  have hb : (B:ℝ) ≤ t := Nat.cast_le.mpr hd.bound
  have hD : (D:ℝ) ≤ t := Nat.cast_le.mpr hd.letters
  refine ⟨(SqTgPatch_margin ht1 hd.level (Nat.cast_nonneg _) hb (Nat.cast_nonneg _) hD
    (by positivity) le_rfl).trans (he.trans (le_mul_of_one_le_left he' hd.mass)),
    SqTgPatch_mass (by exact_mod_cast (show 4 ≤ a by omega)) he ht1 (Nat.cast_le.mpr hd.draws)
      (Nat.cast_nonneg _) hb (Nat.cast_nonneg _) hD (by positivity) h1 hG,?_,?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact hd.mesh.trans (SqTgPatch_tiny ht1)
  · rw [abs_of_nonneg (by positivity)]
    exact SqTgPatch_tiny ht1

lemma SqTgDilation_robust (h : SqTgScaleInput b t a d C)
    (hd : SqTgDilation b t a d j q D B Q Z K H E₀ γ L) :
    4*H ≤ Z ∧ 4*((SqTgStride a d:ℝ)^2*(10*K*H)) ≤ Z := by
  obtain ⟨hm,ha,_,_⟩ := SqTgDilation_stride h hd
  have hq : (SqTgStride a d:ℝ)^10 ≤ q := by
    exact_mod_cast (SqTgStride_ten a d).le.trans hd.range
  exact SqTgPatch_z (by linarith) hd.robust hd.mass ha hq (Nat.cast_nonneg _)
    hd.erase hd.main (Nat.cast_nonneg _)

lemma SqTgDilation_relations (h : SqTgScaleInput b t a d C)
    (hd : SqTgDilation b t a d j q D B Q Z K H E₀ γ L)
    {R : ℝ} (hr : R ≤ SqTgStride a d) :
    R*(2*(1/(SqTgStride a d:ℝ)^2)+Q*γ) < 1 := by
  obtain ⟨hm,_,ht,_⟩ := SqTgDilation_stride h hd
  exact SqTgPatch_width (hm.trans ht) hm ht
    (mul_nonneg (Nat.cast_nonneg _) hd.width)
    ((mul_le_mul_of_nonneg_right hd.scale hd.width).trans hd.mesh) hr

end




section
open Finset
variable {ι κ I D : Type*} [Fintype ι] [Fintype D]
    {R : κ → ι → ℤ} {l : κ → ℤ} {r : ι → ℝ}
    {t a d j B Q Z C P A : ℕ} {K H E₀ E γ L s : ℝ} {b : SqTgParams}
    {W : I → D → SqMdDraw ι B} {z : I → ℤ} {T : Finset I}

lemma SqTgDilation_net {t M : ℕ} (ht : (100:ℝ) ≤ t) (hm : (100:ℝ) ≤ M) :
    1 < ((t^101:ℕ):ℝ)*(1/(t:ℝ)^100) ∧
    1 < ((2*M^2:ℕ):ℝ)*(1/(M:ℝ)^2) := by
  have ht0 : (0:ℝ) < t := by linarith
  have hm0 : (0:ℝ) < M := by linarith
  push_cast
  constructor
  · rw [pow_succ' (t:ℝ) 100,mul_assoc,mul_one_div,div_self (by positivity),mul_one]
    linarith
  · rw [mul_assoc,mul_one_div,div_self (by positivity),mul_one]
    norm_num



set_option maxRecDepth 16384 in
theorem SqTgAngle_of_coarse (h : SqTgScaleInput b t a d C)
    (hd : SqTgDilation b t a d j (Fintype.card D) (Fintype.card ι) B Q Z K H E₀ γ L)
    (hrob : SqAnRobust R Z K)
    (hr : ∀ i, SqAnDot (R i) r = (l i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hlen : ∀ i, SqAnLength (R i) ≤ SqTgStride a d)
    (hc : SqAnCoarse (SqAnWord ∘ W) z T B H E₀ P)
    (hp : SqAnScalarCover z T b.exceptions γ A)
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) b.budget 2)
    (hN : P^(j+1)*(t^101*t^101)*A ≤ b.colors)
    (he : 1/(t:ℝ)^100 ≤ E) (he' : E ≤ b.large) :
    SqTgAngle b t a R l Q r W z T L E := by
  obtain ⟨hm,_,hm',_⟩ := SqTgDilation_stride h hd
  have ht := hm.trans hm'
  have ht0 : (0:ℝ) < t := by linarith
  have hm0 : (0:ℝ) < SqTgStride a d := by linarith
  have he0 : 0 < E := lt_of_lt_of_le (by positivity) he
  have hB : 1 ≤ (B:ℝ) := by exact_mod_cast (show 1 ≤ B by exact_mod_cast hd.digit)
  have hdepth := SqTgPatch_depth (by linarith : (1:ℝ) ≤ t) he hd.level
    (show (t:ℝ)^101 ≤ ((SqTgStride a d ^ j:ℕ):ℝ) by exact_mod_cast hd.depth)
  obtain ⟨hn₁,hn₂⟩ := SqTgDilation_net ht hm
  obtain ⟨_,hg,hg',hg'',hlight⟩ := SqTgDilation_G h hd he0.le he'
  obtain ⟨hmesh,hG,hγ,hδ⟩ := SqTgDilation_mesh h hd he
  obtain ⟨hz₀,hz⟩ := SqTgDilation_robust h hd
  have ha := SqAnAngular_level (S:=0) hrob hd.robust hB hr hb hc he0 (he'.trans hd.coarse)
    hdepth (by positivity) hn₁ hmesh hz₀ hz hg hg'' (by positivity) hn₂ hlight
    (fun i => SqTgDilation_relations h hd (hlen i))
    (SqTgScale_strip h hd.digit hl he' hg' T _) hp
  simp only [pow_zero,mul_one] at ha
  exact ⟨_,_,_,_,_,hN,ha,hG,hd.width,hγ,hδ⟩

lemma SqTgTiny_le_large (h : SqTgScaleInput b t a d C) :
    1/(t:ℝ)^100 ≤ b.large := by
  have ha := h.scale
  have ht := h.order
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have ha1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  exact (div_le_one (pow_pos (zero_lt_one.trans_le ht1) _)).mpr (one_le_pow₀ ht1) |>.trans
    ((one_le_pow₀ ha1).trans h.large)

theorem SqTgAngles_of_coarse (h : SqTgScaleInput b t a d C)
    (hd : SqTgDilation b t a d j (Fintype.card D) (Fintype.card ι) B Q Z K H E₀ γ L)
    (htiny : b.tiny = 1/(t:ℝ)^100) (hsmall : b.small = 1/(t:ℝ)^20)
    (hD : 1 ≤ Fintype.card ι) (hs : 0 < s) (hn : (Fintype.card D:ℝ)*s^2 = Fintype.card ι)
    (hrob : SqAnRobust R Z K)
    (hr : ∀ i, SqAnDot (R i) r = (l i:ℝ)) (hb : ∀ i, |r i| ≤ 1)
    (hlen : ∀ i, SqAnLength (R i) ≤ SqTgStride a d)
    (hc : SqAnCoarse (SqAnWord ∘ W) z T B H E₀ P)
    (hp : SqAnScalarCover z T b.exceptions γ A)
    (hl : SqPrLocal (SqPrLetters W) (SqPrCoeffs SqPrDifference W) b.budget 2)
    (hN : P^(j+1)*(t^101*t^101)*A ≤ b.colors) :
    SqAnTagC b R l Q r (SqAnWord ∘ W) z T ((s/B)⁻¹^2) L := by
  have ht := SqTgTiny_le_large h
  exact SqTgAngles_tag h htiny hsmall hD hs hd.digit hn hl
    (SqTgAngle_of_coarse h hd hrob hr hb hlen hc hp hl hN htiny.ge (htiny.le.trans ht))
    (SqTgAngle_of_coarse h hd hrob hr hb hlen hc hp hl hN ht le_rfl)

end
