import Mathlib

section
namespace LA1

open MeasureTheory Set Real

private noncomputable def sieveBetaFn : ℕ → ℝ → ℝ :=
  Nat.rec (fun _ : ℝ => (1:ℝ)) (fun _ g u =>
    if u ≤ 2 then 1 else 1 + ∫ t in (1:ℝ)..(u-1), g t/t)

private lemma betaFn_step (n : ℕ) (x : ℝ) :
    sieveBetaFn (n+1) x = if x ≤ 2 then 1 else
      1 + ∫ t in (1:ℝ)..(x-1), sieveBetaFn n t/t := by
  rfl

private lemma betaFn_left {x : ℝ} (hx : x ≤ 2) : sieveBetaFn 3 x = 1 := by
  rw [show (3 : ℕ) = 2+1 by rfl, betaFn_step, ite_eq_left hx]

private lemma betaFn_right {x : ℝ} (hx : x ∈ Icc (2:ℝ) 3) :
    sieveBetaFn 3 x = 1 + Real.log (x-1) := by
  obtain ⟨hl,hu⟩ := hx
  rcases eq_or_lt_of_le hl with he | he
  · subst x
    rw [betaFn_left le_rfl]
    norm_num
  rw [show (3 : ℕ) = 2+1 by rfl, betaFn_step, ite_eq_right (not_le.mpr he)]
  have h0 : 0 ∉ uIcc (1:ℝ) (x-1) := by
    rw [uIcc_of_le (by linarith), Set.mem_Icc]
    norm_num
  have hi : (∫ t in (1:ℝ)..(x-1), sieveBetaFn 2 t/t) =
      ∫ t in (1:ℝ)..(x-1), 1/t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [uIcc_of_le (by linarith), Set.mem_Icc] at ht
    rw [show (2:ℕ) = 1+1 by rfl, betaFn_step, ite_eq_left (by linarith [ht.2])]
  rw [hi, integral_one_div h0, div_one]

private lemma betaFn_left_int :
    IntervalIntegrable (fun t => sieveBetaFn 3 t/t) volume (1:ℝ) 2 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  apply ContinuousOn.congr (f := fun t : ℝ => t⁻¹)
  · exact continuousOn_id.inv₀ (fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) ht.1))
  · intro t ht
    dsimp only
    rw [betaFn_left ht.2, one_div]

private lemma betaFn_right_int :
    IntervalIntegrable (fun t => sieveBetaFn 3 t/t) volume (2:ℝ) 3 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  apply ContinuousOn.congr (f := fun t : ℝ => (1+Real.log (t-1))/t)
  · have hlog : ContinuousOn (fun t => Real.log (t-1)) (Icc (2:ℝ) 3) :=
      (continuousOn_id.sub continuousOn_const).log (by
        intro t ht
        change t-1 ≠ 0
        linarith [ht.1])
    exact (continuousOn_const.add hlog).div continuousOn_id
      (fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ht.1))
  · intro t ht
    dsimp only
    rw [betaFn_right ht]

private lemma betaFn_tangent {t : ℝ} (ht : t ∈ Icc (2:ℝ) 3) :
    sieveBetaFn 3 t/t ≤ 2/3 - (2/3 - 406/1000) * t⁻¹ := by
  have hp : 0 < t-1 := by linarith [ht.1]
  have ht0 : 0 < t := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < (t-1)/(3/2) by positivity)
  rw [Real.log_div hp.ne' (by norm_num), Real.log_div (by norm_num) (by norm_num)] at h
  rw [betaFn_right ht, div_le_iff₀ ht0, sub_mul, mul_assoc, inv_mul_cancel₀ ht0.ne']
  linarith only [h, Real.log_three_lt_d9, Real.log_two_gt_d9]

private lemma betaFn_right_upper :
    (∫ t in (2:ℝ)..3, sieveBetaFn 3 t/t) ≤
      2/3 - (2/3 - 406/1000) * Real.log (3/2) := by
  have hi : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 2 3 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact continuousOn_id.inv₀ (fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) ht.1))
  have hc : IntervalIntegrable (fun _ : ℝ => (2:ℝ)/3) volume 2 3 :=
    intervalIntegrable_const
  have hg := hi.const_mul ((2:ℝ)/3 - 406/1000)
  apply le_trans (intervalIntegral.integral_mono_on (by norm_num) betaFn_right_int
      (hc.sub hg) (fun _ ht => betaFn_tangent ht))
  rw [intervalIntegral.integral_sub hc hg, intervalIntegral.integral_const_mul,
    integral_inv_of_pos (by norm_num) (by norm_num), intervalIntegral.integral_const,
    smul_eq_mul]
  norm_num

private lemma betaFn_upper :
    sieveBetaFn 4 4 ≤ 113/50 := by
  rw [show (4:ℕ) = 3+1 by rfl, betaFn_step, ite_eq_right (by norm_num), show (4:ℝ)-1 = 3 by norm_num]
  rw [← intervalIntegral.integral_add_adjacent_intervals betaFn_left_int betaFn_right_int]
  have hleft : (∫ t in (1:ℝ)..2, sieveBetaFn 3 t/t) = ∫ t in (1:ℝ)..2, 1/t := by
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [uIcc_of_le (by norm_num)] at ht
    rw [betaFn_left ht.2]
  rw [hleft, integral_one_div (by norm_num [uIcc_of_le]), div_one]
  have h := betaFn_right_upper
  rw [Real.log_div (by norm_num) (by norm_num)] at h
  linarith only [h, Real.log_three_gt_d9, Real.log_two_lt_d9]

private lemma betaFn_pos : 0 < sieveBetaFn 4 4 := by
  rw [show (4:ℕ) = 3+1 by rfl, betaFn_step, ite_eq_right (by norm_num), show (4:ℝ)-1 = 3 by norm_num]
  apply add_pos_of_pos_of_nonneg zero_lt_one
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  apply div_nonneg _ (by linarith [ht.1])
  rcases le_total t 2 with h|h
  · rw [betaFn_left h]; norm_num
  · rw [betaFn_right ⟨h,ht.2⟩]
    exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))

theorem beta_lower : (50:ℝ)/113 ≤
    (let f : ℕ → ℝ → ℝ := Nat.rec (fun _ : ℝ => (1:ℝ)) (fun _ g u =>
      if u ≤ 2 then 1 else 1 + ∫ t in (1:ℝ)..(u-1), g t/t)
     let F := fun u : ℝ => f ⌈u⌉₊ u
     1/F 4) := by
  change (50:ℝ)/113 ≤ 1/sieveBetaFn ⌈(4:ℝ)⌉₊ 4
  rw [show ⌈(4:ℝ)⌉₊ = 4 by norm_num, le_div_iff₀ betaFn_pos]
  linarith only [betaFn_upper]

end LA1
end

section
namespace LA1

def One : Prop :=
  ∀ (q : ℕ) (W : Finset ℕ), 3 ≤ q → Odd q → W ⊆ Finset.range q →
    let K := (Finset.range q).filter fun x =>
      Nat.Coprime x q ∧ ∀ i ∈ Finset.range q, (x+2^i) % q ∈ W
    ∃ (Q : ℕ) (ρ : ℕ → ℝ), 0 < Q ∧ q ∣ Q ∧
      (∑ y ∈ Finset.range Q, ρ y) = Q ∧
      (∑ y ∈ Finset.range Q, (ρ y)^2) / Q ≤ 1053/1000 ∧
      (K.card:ℝ)/q.totient ≤ (∑ y ∈ Finset.range Q, if y % q ∈ W then ρ y else 0) / Q

private lemma range_mean {q Q : ℕ} {W : Finset ℕ} (hq : 0 < q) (hQ : 0 < Q)
    (hW : W ⊆ Finset.range q) (hd : q ∣ Q) :
    (∑ y ∈ Finset.range Q, if y % q ∈ W then (1:ℝ) else 0) / Q =
       (W.card:ℝ) / q := by
  have hstep (m : ℕ) :
      (∑ y ∈ Finset.range (q*m), if y % q ∈ W then (1:ℝ) else 0) =
        (m:ℝ) * W.card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
      congr 1
      calc
        _ = ∑ i ∈ Finset.range q, if i ∈ W then (1:ℝ) else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have h : i % q = i := Nat.mod_eq_of_lt (Finset.mem_range.mp hi)
          simp only [Nat.add_mod, Nat.mul_mod_right, zero_add, h]
        _ = (W.card : ℝ) := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hW]
          simp
  obtain ⟨m, rfl⟩ := hd
  rw [hstep, div_eq_div_iff (by positivity) (by positivity), Nat.cast_mul]
  ring

private lemma tangent (a : ℝ) (P : Prop) [Decidable P] :
    (if P then a else 0) ≤
      a^2 - 5/3*a + 25/36 + 13/12*(if P then 1 else 0) := by
  by_cases h : P
  · rw [ite_eq_left h, ite_eq_left h]
    linarith only [sq_nonneg (a - 4/3)]
  · rw [ite_eq_right h, ite_eq_right h]
    linarith only [sq_nonneg (a - 5/6)]

private lemma one_bound (one : One) (q : ℕ) (W : Finset ℕ)
    (hq : 3 ≤ q) (ho : Odd q) (hW : W ⊆ Finset.range q) :
    let K := (Finset.range q).filter fun x =>
      Nat.Coprime x q ∧ ∀ i ∈ Finset.range q, (x+2^i) % q ∈ W
    (K.card:ℝ) / q.totient ≤ 13/12 * ((W.card:ℝ) / q) + 727/9000 := by
  obtain ⟨Q, ρ, hQ, hd, hmean, hs, hK⟩ := one q W hq ho hW
  refine le_trans hK ?_
  have ht := Finset.sum_le_sum (s := Finset.range Q) fun y _ => tangent (ρ y) (y % q ∈ W)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hmean, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at ht
  have hQr : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hdv := div_le_div_of_nonneg_right ht hQr.le
  rw [add_div, add_div, sub_div,
      mul_div_cancel_right₀ _ hQr.ne', mul_div_cancel_left₀ _ hQr.ne',
      mul_div_assoc, range_mean (by omega) hQ hW hd] at hdv
  linarith only [hdv, hs]

theorem mix (one : One) : (
open scoped Classical in
let f : ℕ → ℝ → ℝ := Nat.rec (fun _ : ℝ => (1:ℝ)) (fun _ g u =>
 if u ≤ 2 then 1 else 1 + ∫ t in (1:ℝ)..(u-1), g t/t)
let F := fun u : ℝ => f ⌈u⌉₊ u
let β := 1/F 4
∃ c : ℝ, 0 < c ∧ ∀ l : ℕ, ∀ (q : Fin l → ℕ) (W : Fin l → Finset ℕ) (w : Fin l → ℝ),
 (∀ j, 3 ≤ q j ∧ Odd (q j) ∧ W j ⊆ Finset.range (q j) ∧ 0 ≤ w j) →
 (∑ j, w j) = 1 → (∑ j, w j*(W j).card/q j) ≤ 1/3 →
 let K := fun j => (Finset.range (q j)).filter fun x =>
    Nat.Coprime x (q j) ∧ ∀ i ∈ Finset.range (q j), (x+2^i) % q j ∈ W j
 (∑ j, w j*(K j).card/(q j).totient) ≤ β-c
) := by
  refine ⟨1/2000, by norm_num, ?_⟩
  intro l q W w h hw ha K
  have hb : (∑ j, w j * (K j).card / (q j).totient) ≤
      ∑ j, (13/12 * (w j * (W j).card / q j) + w j * (727/9000)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hq, ho, hW, hwj⟩ := h j
    have t := mul_le_mul_of_nonneg_left (one_bound one (q j) (W j) hq ho hW) hwj
    rw [mul_add, mul_left_comm (w j) (13/12:ℝ), ← mul_div_assoc, ← mul_div_assoc] at t
    exact t
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw] at hb
  refine le_trans hb (le_trans ?_ (sub_le_sub_right beta_lower (1/2000)))
  linarith only [ha]

end LA1
end

section
namespace LA1

open Finset

private lemma sum_inj_range {Q : ℕ} (g : ℕ → ℕ) (h : ∀ y, g y < Q)
    (hi : ∀ i < Q, ∀ j < Q, g i = g j → i = j) (f : ℕ → ℝ) :
    (∑ y ∈ range Q, f (g y)) = ∑ y ∈ range Q, f y := by
  have hinj : Set.InjOn g ↑(range Q) :=
    fun _ h1 _ h2 he => hi _ (mem_range.mp h1) _ (mem_range.mp h2) he
  have he : (range Q).image g = range Q := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨y, _, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (h y)
    · rw [card_image_of_injOn hinj]
  rw [← sum_image hinj, he]

theorem sum_mul_perm (Q : ℕ) (hQ : 0 < Q) (a : ℕ) (ha : a.Coprime Q) (f : ℕ → ℝ) :
    (∑ y ∈ Finset.range Q, f ((y*a) % Q)) = ∑ y ∈ Finset.range Q, f y := by
  apply sum_inj_range _ (fun _ => Nat.mod_lt _ hQ)
  intro i hi j hj he
  exact Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.cancel_right_of_coprime (m:=Q) (c:=a) ha.symm he) hi hj

theorem sum_add_perm (Q : ℕ) (hQ : 0 < Q) (a : ℕ) (f : ℕ → ℝ) :
    (∑ y ∈ Finset.range Q, f ((y+a) % Q)) = ∑ y ∈ Finset.range Q, f y := by
  apply sum_inj_range _ (fun _ => Nat.mod_lt _ hQ)
  intro i hi j hj he
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' a he) hi hj

private lemma shifted_sum {m a : ℕ} (ha : 0 < a) (hc : m.Coprime a)
    (y : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range a, f ((y+i*m) % a)) = ∑ t ∈ range a, f t := by
  calc
    _ = ∑ i ∈ range a, f (((i*m) % a+y) % a) := by
      apply sum_congr rfl
      intro i _
      rw [Nat.mod_add_mod, Nat.add_comm y]
    _ = ∑ i ∈ range a, f ((i+y) % a) :=
      sum_mul_perm a ha m hc (fun z => f ((z+y) % a))
    _ = _ := sum_add_perm a ha y f

private lemma mean_step (S : Finset ℕ) {a Q : ℕ}
    (ha : 0 < a) (hQ : 0 < Q) (hc : (∏ b ∈ S, b).Coprime a)
    (haQ : a ∣ Q) (hmQ : (∏ b ∈ S, b) ∣ Q) (f : ℕ → ℕ → ℝ) :
    (∑ y ∈ range Q, f a (y % a) * ∏ b ∈ S, f b (y % b)) / (Q:ℝ) =
      ((∑ i ∈ range a, f a i)/(a:ℝ)) *
      ((∑ y ∈ range Q, ∏ b ∈ S, f b (y % b))/(Q:ℝ)) := by
  let M := ∏ b ∈ S, b
  let G := fun y : ℕ => ∏ b ∈ S, f b (y % b)
  let F := fun y : ℕ => f a (y % a) * G y
  have hG (y i : ℕ) : G ((y+i*M) % Q) = G y := by
    apply Finset.prod_congr rfl
    intro b hb
    have hbM : b ∣ M := dvd_prod_of_mem id hb
    rw [Nat.mod_mod_of_dvd _ (dvd_trans hbM hmQ), Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hbM i), Nat.add_zero, Nat.mod_mod]
  have hF (y : ℕ) : (∑ i ∈ range a, F ((y+i*M) % Q)) = (∑ i ∈ range a, f a i) * G y := by
    rw [← shifted_sum ha hc y (f a), sum_mul]
    apply sum_congr rfl
    intro i _
    unfold F
    rw [hG, Nat.mod_mod_of_dvd _ haQ]
  have ht : (a:ℝ) * (∑ y ∈ range Q, F y) =
      (∑ i ∈ range a, f a i) * ∑ y ∈ range Q, G y := by
    calc
      _ = ∑ i ∈ range a, ∑ y ∈ range Q, F ((y+i*M) % Q) := by
        simp_rw [sum_add_perm Q hQ _ F]
        rw [sum_const, card_range, nsmul_eq_mul]
      _ = _ := by rw [sum_comm, mul_sum]; exact sum_congr rfl (fun y _ => hF y)
  change (∑ y ∈ range Q, F y) / (Q:ℝ) =
      ((∑ i ∈ range a, f a i)/(a:ℝ)) * ((∑ y ∈ range Q, G y)/(Q:ℝ))
  rw [div_mul_div_comm, ← ht, mul_div_mul_left _ _ (by exact_mod_cast ha.ne' : (a:ℝ) ≠ 0)]

theorem mean_crt (B : Finset ℕ) (hb : ∀ b ∈ B, 0 < b)
    (hpair : (B : Set ℕ).Pairwise Nat.Coprime) (Q : ℕ) (hQ : 0 < Q)
    (hd : (∏ b ∈ B, b) ∣ Q) (f : ℕ → ℕ → ℝ) :
    (∑ y ∈ Finset.range Q, ∏ b ∈ B, f b (y % b)) / (Q:ℝ) =
      ∏ b ∈ B, ((∑ i ∈ Finset.range b, f b i) / (b:ℝ)) := by
  induction B using Finset.induction_on with
  | empty =>
    simp [show (Q:ℝ) ≠ 0 by exact_mod_cast hQ.ne']
  | @insert a S has ih =>
    have hsub : S ⊆ insert a S := subset_insert a _
    have ha' : a ∈ insert a S := mem_insert_self _ _
    have hpair' : (S : Set ℕ).Pairwise Nat.Coprime := by
      intro i hi j hj hne
      exact hpair (hsub hi) (hsub hj) hne
    have hc : (∏ b ∈ S, b).Coprime a :=
      Nat.Coprime.prod_left (fun b hb' => hpair (hsub hb') ha'
        (by intro he; subst b; contradiction))
    rw [prod_insert has] at hd
    have haQ : a ∣ Q := dvd_trans (dvd_mul_right _ _) hd
    have hmQ : (∏ b ∈ S, b) ∣ Q := dvd_trans (dvd_mul_left _ _) hd
    simp_rw [prod_insert has]
    rw [mean_step S (hb a ha') hQ hc haQ hmQ f, ih (fun b hb' => hb b (hsub hb')) hpair' hmQ]

private lemma group_average {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (φ : G →* H) (hs : Function.Surjective φ) (f : H → ℝ) :
    (∑ x : G, f (φ x)) / (Fintype.card G : ℝ) =
      (∑ y : H, f y) / (Fintype.card H : ℝ) := by
  have h1 (y : H) : (∑ x : G, f (φ x*y)) = ∑ x : G, f (φ x) := by
    obtain ⟨z,rfl⟩ := hs y
    simpa using Equiv.sum_comp (Equiv.mulRight z) (fun x : G => f (φ x))
  have h2 (x : G) : (∑ y : H, f (φ x*y)) = ∑ y : H, f y :=
    Equiv.sum_comp (Equiv.mulLeft (φ x)) f
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hH : (0:ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff hG.ne' hH.ne', mul_comm, mul_comm _ (Fintype.card G : ℝ)]
  calc
    _ = ∑ y : H, ∑ x : G, f (φ x*y) := by
      simp_rw [h1]
      rw [sum_const, card_univ, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      simp_rw [h2]
      rw [sum_const,card_univ,nsmul_eq_mul]

private lemma unit_sum (n : ℕ) [NeZero n] (f : ℕ → ℝ) :
    (∑ i ∈ (range n).filter (fun i => i.Coprime n), f i) =
      ∑ u : (ZMod n)ˣ, f (u : ZMod n).val := by
  let v := fun u : (ZMod n)ˣ => (u : ZMod n).val
  have hv : Function.Injective v := fun _ _ he => Units.ext (ZMod.val_injective n he)
  have hset : (range n).filter (fun i => i.Coprime n) = univ.image v := by
    ext i
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hi,hc⟩
      refine ⟨ZMod.unitOfCoprime i hc,mem_univ _,?_⟩
      unfold v
      rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt hi]
    · rintro ⟨u,_,rfl⟩
      exact ⟨ZMod.val_lt _,ZMod.val_coe_unit_coprime u⟩
  rw [hset, Finset.sum_image hv.injOn]

theorem unit_lift (q Q : ℕ) (hq : 0 < q) (hQ : 0 < Q) (hd : q ∣ Q)
    (K : Finset ℕ) (hk : ∀ k ∈ K, k < q ∧ k.Coprime q) :
    (∑ x ∈ Finset.range Q, if x.Coprime Q ∧ x % q ∈ K then (1:ℝ) else 0) /
      Q.totient = (K.card:ℝ)/q.totient := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero Q := ⟨hQ.ne'⟩
  let f := fun k : ℕ => if k ∈ K then (1:ℝ) else 0
  have hK : (∑ u : (ZMod q)ˣ, f (u : ZMod q).val) = (K.card:ℝ) := by
    rw [← unit_sum]
    have hh : ((range q).filter (fun i => i.Coprime q)).filter (fun i => i ∈ K) = K := by
      ext i
      simp only [mem_filter,mem_range]
      exact ⟨And.right, fun hi => ⟨hk i hi,hi⟩⟩
    unfold f
    rw [← sum_filter, hh, sum_const, nsmul_eq_mul, mul_one]
  have hl : (∑ x ∈ Finset.range Q, if x.Coprime Q ∧ x % q ∈ K then (1:ℝ) else 0) =
      ∑ u : (ZMod Q)ˣ, f (ZMod.unitsMap hd u : ZMod q).val := by
    calc
      _ = ∑ x ∈ (range Q).filter (fun i => i.Coprime Q), f (x % q) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro x _
        unfold f
        split_ifs <;> tauto
      _ = _ := by
        rw [unit_sum Q (fun x => f (x % q))]
        apply sum_congr rfl
        intro u _
        change f ((u:ZMod Q).val % q) = f ((ZMod.castHom hd (ZMod q)) (u:ZMod Q)).val
        rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  have hh := group_average (ZMod.unitsMap hd) (ZMod.unitsMap_surjective hd)
    (fun u : (ZMod q)ˣ => f (u:ZMod q).val)
  rw [ZMod.card_units_eq_totient,ZMod.card_units_eq_totient,hK] at hh
  rw [hl]
  exact hh

end LA1
end

section
namespace LA1

open Finset

noncomputable def rho (V : ℕ → ℝ) (Q D y : ℕ) : ℝ :=
  (∑ i ∈ Finset.range D, V ((y*2^i + (Q-1)) % Q)) / D

private lemma coup_shift {Q D i : ℕ} (hQ : 0 < Q) (hpow : 2^D % Q = 1)
    (hi : i < D) (x : ℕ) :
    (((x+2^(D-i)) % Q)*2^i+(Q-1)) % Q = (x*2^i) % Q := by
  have h1 : 1 < Q := hpow ▸ Nat.mod_lt (2^D) hQ
  have hp : 2^D ≡ 1 [MOD Q] := by
    change 2^D % Q = 1 % Q
    rw [hpow,Nat.mod_eq_of_lt h1]
  rw [← Nat.mod_add_mod, Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mul, ← pow_add,
    Nat.sub_add_cancel hi.le]
  have h := (hp.add_left (x*2^i)).add_right (Q-1)
  apply Eq.trans h
  rw [Nat.add_assoc, Nat.add_sub_of_le hQ,Nat.add_mod_right]

private lemma coup_project (Q D : ℕ) (V J : ℕ → ℝ) (hQ : 0 < Q) (hpow : 2^D % Q = 1) :
    (∑ y ∈ range Q, J y * rho V Q D y) =
    ∑ x ∈ range Q, (∑ i ∈ range D, J ((x+2^(D-i)) % Q) * V ((x*2^i) % Q)) / D := by
  unfold rho
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← sum_div, ← sum_div, sum_comm, sum_comm (s := range Q)]
  apply congrArg (fun t : ℝ => t / D)
  apply sum_congr rfl
  intro i hi
  rw [← sum_add_perm Q hQ (2^(D-i)) (fun y => J y * V ((y*2^i+(Q-1)) % Q))]
  apply sum_congr rfl
  intro x _
  rw [coup_shift hQ hpow (mem_range.mp hi)]

private lemma coup_mass (Q D : ℕ) (V : ℕ → ℝ) (hQ : 0 < Q) (hpow : 2^D % Q = 1)
    (hn : ∀ x : ℕ, (∑ i ∈ Finset.range D, V ((x * 2^i) % Q)) / D =
      if x.Coprime Q then (Q : ℝ)/Q.totient else 0) :
    (∑ y ∈ range Q, rho V Q D y) = Q := by
  have h := coup_project Q D V (fun _ => 1) hQ hpow
  simp only [one_mul] at h
  rw [h]
  simp_rw [hn]
  have ht : ((range Q).filter (fun x => x.Coprime Q)).card = Q.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext x
    rw [mem_filter, mem_filter, Nat.coprime_comm]
  rw [← sum_filter, sum_const, ht, nsmul_eq_mul,
    mul_div_cancel₀ _ (show (Q.totient : ℝ) ≠ 0 by exact_mod_cast (Nat.totient_pos.mpr hQ).ne')]

private lemma coup_euler (q : ℕ) (hq : 3 ≤ q) (ho : Odd q) (j : ℕ) :
    ∃ i ∈ range q, 2^j ≡ 2^i [MOD q] := by
  refine ⟨j % q.totient,mem_range.mpr (lt_of_lt_of_le
    (Nat.mod_lt _ (Nat.totient_pos.mpr (by omega))) (Nat.totient_le q)),?_⟩
  have h := ((Nat.ModEq.pow_totient ho.coprime_two_left).pow (j/q.totient)).mul_left
    (2^(j % q.totient))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div,one_pow, mul_one] at h
  exact h

private lemma coup_point {q Q D x : ℕ} {W K : Finset ℕ} (V : ℕ → ℝ)
    (hq : 3 ≤ q) (ho : Odd q) (hd : q ∣ Q)
    (hk : ∀ k ∈ K, ∀ i ∈ range q, (k+2^i) % q ∈ W)
    (hv : ∀ t, 0 ≤ V t)
    (hn : (∑ i ∈ range D, V ((x*2^i) % Q)) / D = if x.Coprime Q then (Q:ℝ)/Q.totient else 0) :
    (if x.Coprime Q ∧ x % q ∈ K then (1:ℝ) else 0) * ((Q:ℝ)/Q.totient) ≤
      (∑ i ∈ range D, (if ((x+2^(D-i)) % Q) % q ∈ W then (1:ℝ) else 0) *
        V ((x*2^i) % Q)) / D := by
  split
  next hx =>
    have hc (i : ℕ) : ((x+2^(D-i)) % Q) % q ∈ W := by
      obtain ⟨j,hj,hj'⟩ := coup_euler q hq ho (D-i)
      rw [Nat.mod_mod_of_dvd _ hd, show (x+2^(D-i)) % q = (x+2^j) % q from hj'.add_left x,
        ← Nat.mod_add_mod]
      exact hk _ hx.2 j hj
    simp_rw [hc, ite_true, one_mul]
    rw [hn, ite_eq_left hx.1]
  next =>
    rw [zero_mul]
    exact div_nonneg (sum_nonneg (fun i _ =>
      mul_nonneg (by split <;> norm_num) (hv _))) (Nat.cast_nonneg _)

theorem coupling (q : ℕ) (W : Finset ℕ) (hq : 3 ≤ q) (ho : Odd q)
    (_hw : W ⊆ Finset.range q) (Q D : ℕ) (V : ℕ → ℝ) (hQ : 0 < Q) (hd : q ∣ Q)
    (_hD : 0 < D) (hpow : 2^D % Q = 1) (hv : ∀ x, 0 ≤ V x)
    (hn : ∀ x : ℕ, (∑ i ∈ Finset.range D, V ((x * 2^i) % Q)) / D =
      if x.Coprime Q then (Q : ℝ)/Q.totient else 0) :
    let K := (Finset.range q).filter fun x =>
      Nat.Coprime x q ∧ ∀ i ∈ Finset.range q, (x+2^i) % q ∈ W
    (∑ y ∈ Finset.range Q, rho V Q D y) = Q ∧
    (K.card:ℝ)/q.totient ≤ (∑ y ∈ Finset.range Q, if y % q ∈ W then rho V Q D y else 0)/Q := by
  intro K
  refine ⟨coup_mass Q D V hQ hpow hn,?_⟩
  have hk : ∀ k ∈ K, k < q ∧ k.Coprime q := by
    intro k h
    obtain ⟨hl,hc,_⟩ := mem_filter.mp h
    exact ⟨mem_range.mp hl,hc⟩
  have hk' : ∀ k ∈ K, ∀ i ∈ range q, (k+2^i) % q ∈ W :=
    fun _ h => (mem_filter.mp h).2.2
  let J := fun y : ℕ => if y % q ∈ W then (1:ℝ) else 0
  have hw : (∑ y ∈ range Q, if y % q ∈ W then rho V Q D y else 0) =
      ∑ y ∈ range Q, J y * rho V Q D y := by
    apply sum_congr rfl
    intro y _
    unfold J
    split <;> simp
  rw [hw, coup_project Q D V J hQ hpow, ← unit_lift q Q (by omega) hQ hd K hk]
  have hQ' : (0:ℝ) < Q := by exact_mod_cast hQ
  calc
    _ = (∑ x ∈ range Q, (if x.Coprime Q ∧ x % q ∈ K then (1:ℝ) else 0) *
          ((Q:ℝ)/Q.totient)) / Q := by
      rw [← sum_mul]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (sum_le_sum (fun x _ => coup_point V hq ho hd hk' hv (hn x))) hQ'.le

end LA1
end

section
namespace LA1

open scoped BigOperators
open Finset

noncomputable def corr (V : ℕ → ℝ) (Q s : ℕ) : ℝ :=
  (∑ y ∈ Finset.range Q, V ((y + (Q-1)) % Q) * V ((y*2^s + (Q-1)) % Q)) / Q

private def momSeq (V : ℕ → ℝ) (Q i y : ℕ) : ℝ :=
  V ((y*2^i + (Q-1)) % Q)

private lemma momPeriod (V : ℕ → ℝ) (Q D : ℕ) (hpow : 2^D % Q = 1) :
    Function.Periodic (momSeq V Q) D := by
  intro i
  funext y
  have h : (y * 2^(i+D)) % Q = (y * 2^i) % Q := by
    rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_mod (y * 2^i) (2^D) Q, hpow, mul_one,
      Nat.mod_mod]
  unfold momSeq
  rw [Nat.add_mod (y*2^(i+D)), Nat.add_mod (y*2^i), h]

private lemma momRightMod (a b Q : ℕ) : (a % Q * b) % Q = (a*b) % Q := by
  rw [Nat.mul_mod (a % Q) b Q, Nat.mod_mod, ← Nat.mul_mod a b Q]

private lemma momSeq_mul (V : ℕ → ℝ) (Q i j y : ℕ) :
    momSeq V Q (i+j) y = momSeq V Q j ((y*2^i) % Q) := by
  unfold momSeq
  rw [Nat.pow_add, ← Nat.mul_assoc, Nat.add_mod (y*2^i*2^j),
    Nat.add_mod ((y*2^i) % Q*2^j), momRightMod]

private lemma momCross (V : ℕ → ℝ) (Q : ℕ) (hQ : 0 < Q) (ho : Odd Q) (i j : ℕ) :
    (∑ y ∈ range Q, momSeq V Q i y * momSeq V Q (i+j) y) / Q = corr V Q j := by
  let g (y : ℕ) : ℝ := V ((y + (Q-1)) % Q) * momSeq V Q j y
  have hcongr :
      (∑ y ∈ range Q, momSeq V Q i y * momSeq V Q (i+j) y) =
        ∑ y ∈ range Q, g ((y*2^i) % Q) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [momSeq_mul]
    unfold g
    unfold momSeq
    rw [Nat.mod_add_mod]
  rw [hcongr, sum_mul_perm Q hQ (2^i) ((Nat.coprime_two_left.mpr ho).pow_left i)]
  rfl

private lemma momRangePeriod (u : ℕ → ℝ) (D : ℕ) (h : Function.Periodic u D) (j : ℕ) :
    (∑ i ∈ range D, u (i+j)) = ∑ i ∈ range D, u i := by
  have h₁ := Finset.sum_range_add u j D
  have h₂ := Finset.sum_range_add u D j
  rw [Nat.add_comm D j] at h₂
  rw [h₁] at h₂
  have he : (∑ x ∈ range j, u (D+x)) = ∑ x ∈ range j, u x := by
    exact sum_congr rfl (fun x _ => by rw [Nat.add_comm D x, h x])
  rw [he, add_comm (∑ x ∈ range D, u x)] at h₂
  exact add_left_cancel (by simpa only [Nat.add_comm j] using h₂)

theorem moment (V : ℕ → ℝ) (Q D : ℕ) (hQ : 0 < Q) (ho : Odd Q)
    (hD : 0 < D) (hpow : 2^D % Q = 1) :
    (∑ y ∈ range Q, (rho V Q D y)^2)/Q = (∑ i ∈ range D, corr V Q i)/D := by
  have hDr : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hQr : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hper := momPeriod V Q D hpow
  have hc (i j : ℕ) :
      (∑ y ∈ range Q, momSeq V Q i y * momSeq V Q (i+j) y) = (Q:ℝ) * corr V Q j := by
    rw [mul_comm]
    exact (div_eq_iff hQr).mp (momCross V Q hQ ho i j)
  have henergy :
      (∑ y ∈ range Q, (∑ i ∈ range D, momSeq V Q i y)^2) =
        (D:ℝ) * ∑ j ∈ range D, (Q:ℝ) * corr V Q j := by
    simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i ∈ range D, ∑ y ∈ range Q,
          momSeq V Q i y * ∑ j ∈ range D, momSeq V Q (i+j) y := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.mul_sum]
        congr 1
        symm
        simpa only [Nat.add_comm i] using momRangePeriod (fun j => momSeq V Q j y) D
          (fun j => congrFun (hper j) y) i
      _ = ∑ _i ∈ range D, ∑ j ∈ range D, (Q:ℝ) * corr V Q j := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => hc i j)
      _ = _ := by simp [Finset.mul_sum]
  change (∑ y ∈ range Q, ((∑ i ∈ range D, momSeq V Q i y)/D)^2)/Q =
    (∑ i ∈ range D, corr V Q i)/D
  simp_rw [div_pow]
  rw [← Finset.sum_div, henergy, ← Finset.mul_sum]
  field_simp

theorem realize (V : ℕ → ℝ) (Q D : ℕ) (hQ : 0 < Q) (ho : Odd Q)
    (_hD : 0 < D) (hpow : 2^D % Q = 1) :
    ∃ f : ℕ → Fin Q → ℝ, Function.Periodic f D ∧
      ∀ i j : ℕ, (∑ a, f i a * f (i+j) a) = corr V Q j := by
  refine ⟨fun i a => momSeq V Q i a / Real.sqrt Q, ?_, ?_⟩
  · intro i
    funext a
    change momSeq V Q (i+D) a / Real.sqrt Q = momSeq V Q i a / Real.sqrt Q
    rw [show momSeq V Q (i+D) a = momSeq V Q i a from congrFun (momPeriod V Q D hpow i) a]
  · intro i j
    simp_rw [div_mul_div_comm, ← pow_two (Real.sqrt ↑Q), Real.sq_sqrt (Nat.cast_nonneg Q)]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun y => momSeq V Q i y * momSeq V Q (i+j) y)]
    exact momCross V Q hQ ho i j

private lemma mom_minus {b Q : ℕ} (hb : 0 < b) (hQ : 0 < Q) (hd : b ∣ Q) :
    (Q-1) % b = b-1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := by
    by_contra! hn
    have h0 : k = 0 := by omega
    simp [h0] at hQ
  have hbk : b ≤ b*k := calc
    b = b*1 := by rw [Nat.mul_one]
    _ ≤ b*k := Nat.mul_le_mul_left b hk
  have hrep : b*k-1 = (b-1) + b*(k-1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [hrep, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : b-1 < b)]

private lemma mom_residue {b Q : ℕ} (hb : 0 < b) (hQ : 0 < Q) (hd : b ∣ Q) (y t : ℕ) :
    ((y*t+(Q-1)) % Q) % b = (y % b*t+(b-1)) % b := by
  rw [Nat.mod_mod_of_dvd _ hd, Nat.add_mod (y*t), Nat.add_mod (y % b*t), momRightMod,
    mom_minus hb hQ hd, Nat.mod_eq_of_lt (by omega : b-1 < b)]

theorem corr_prod (B : Finset ℕ) (hb : ∀ b ∈ B, 0 < b)
    (hpair : (B : Set ℕ).Pairwise Nat.Coprime) (Q : ℕ) (hQ : 0 < Q)
    (hd : (∏ b ∈ B, b) ∣ Q) (w : ℕ → ℕ → ℝ) (s : ℕ) :
    corr (fun x => ∏ b ∈ B, w b (x % b)) Q s = ∏ b ∈ B, corr (w b) b s := by
  let F (b u : ℕ) : ℝ := w b ((u+(b-1)) % b) * w b ((u*2^s+(b-1)) % b)
  unfold corr
  simp_rw [← Finset.prod_mul_distrib]
  calc
    _ = (∑ y ∈ range Q, ∏ b ∈ B, F b (y % b)) / Q := by
      congr 1
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.prod_congr rfl
      intro b hbB
      have hbQ : b ∣ Q := dvd_trans (Finset.dvd_prod_of_mem id hbB) hd
      have hf := mom_residue (hb b hbB) hQ hbQ y 1
      simp only [mul_one] at hf
      unfold F
      rw [hf, mom_residue (hb b hbB) hQ hbQ y (2^s)]
    _ = _ := mean_crt B hb hpair Q hQ hd F

end LA1
end

section
namespace LA1

noncomputable def regular (p x : ℕ) : ℝ :=
  if x % p = 0 then 0 else (p:ℝ)/(p-1:ℝ)

private lemma two_cop (p : ℕ) (hp : p.Prime) (hb : 29 < p) (i : ℕ) :
    Nat.Coprime (2^i) p := by
  apply Nat.Coprime.pow_left
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).symm

theorem regular_scale (p : ℕ) (hp : p.Prime) (hb : 29 < p) (x i : ℕ) :
    regular p ((x*2^i) % p) = if x.Coprime p then (p:ℝ)/p.totient else 0 := by
  have hc : ¬ p ∣ 2^i := hp.coprime_iff_not_dvd.mp (two_cop p hp hb i).symm
  have h : (x*2^i) % p = 0 ↔ ¬x.Coprime p := by
    rw [← Nat.dvd_iff_mod_eq_zero, hp.dvd_mul, or_iff_left hc,
        Nat.coprime_comm, hp.coprime_iff_not_dvd, not_not]
  unfold regular
  simp only [Nat.mod_mod, h, Nat.totient_prime hp, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  by_cases hx : x.Coprime p <;> simp [hx]

theorem regular_nonneg (p : ℕ) (hb : 29 < p) (x : ℕ) : 0 ≤ regular p x := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  unfold regular
  split
  · exact le_rfl
  · exact div_nonneg (by positivity) (sub_nonneg.mpr h.le)

private lemma regular_le (p : ℕ) (hb : 29 < p) (x : ℕ) :
    regular p x ≤ (p:ℝ)/(p-1:ℝ) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast (show 1 < p by omega)
  unfold regular
  split
  · exact div_nonneg (by positivity) (sub_nonneg.mpr h.le)
  · exact le_rfl

private lemma reg_vanish (p : ℕ) (hp : 1 < p) (x : ℕ) (hx : x % p = 1) :
    regular p ((x+(p-1)) % p) = 0 := by
  have h : (x+(p-1)) % p = 0 := by
    rw [← Nat.mod_add_mod, hx, show 1+(p-1) = p by omega, Nat.mod_self]
  simp [regular, h]

private lemma two_inv (p : ℕ) (hp : p.Prime) (hb : 29 < p) (i : ℕ)
    (hne : ¬p ∣ 2^i - 1) :
    ∃ z ∈ (Finset.range p).erase 1, (z*2^i) % p = 1 := by
  let z := ((2^i)^(p.totient-1)) % p
  have hz : (z*2^i) % p = 1 := by
    dsimp only [z]
    rw [Nat.mod_mul_mod, ← pow_succ, Nat.sub_add_cancel (Nat.totient_pos.mpr hp.pos)]
    exact Eq.trans (Nat.ModEq.pow_totient (two_cop p hp hb i))
      (show 1 % p = 1 from Nat.mod_eq_of_lt hp.one_lt)
  refine ⟨z, Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩, hz⟩
  intro he
  rw [he, one_mul] at hz
  apply hne
  refine (Nat.modEq_iff_dvd' (show 0 < 2^i by positivity)).mp ?_
  exact (Nat.mod_eq_of_lt hp.one_lt).trans hz.symm

private lemma one_zero_sum (S : Finset ℕ) (f : ℕ → ℝ) {c : ℝ}
    (hle : ∀ x, f x ≤ c) (z : ℕ) (hz : z ∈ S) (hf : f z = 0) :
    ∑ x ∈ S, f x ≤ ((S.card:ℝ) - 1) * c := by
  rw [← Finset.sum_erase_add _ _ hz, hf, add_zero]
  calc
    _ ≤ ∑ _x ∈ S.erase z, c := Finset.sum_le_sum fun i _ => hle i
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hz,
          Nat.cast_sub (Finset.card_pos.mpr ⟨z,hz⟩), Nat.cast_one]

private lemma corr_scale_one (p : ℝ) (hp : 2 < p) :
    (p-1)*(p/(p-1))^2 / p ≤ (p-1)/(p-2) := by
  have hp1 : 0 < p-1 := by linarith
  have hp2 : 0 < p-2 := by linarith
  have hp0 : 0 < p := by linarith
  field_simp
  linarith

private lemma corr_scale_two (p : ℝ) (hp : 2 < p) :
    (p-2)*(p/(p-1))^2 / p ≤ 1 := by
  have hp1 : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  field_simp
  linarith

private lemma regular_corr_point (p : ℕ) (hp : p.Prime) (hb : 29 < p) (i : ℕ) :
    corr (regular p) p i ≤ if p ∣ 2^i - 1 then ((p:ℝ)-1)/((p:ℝ)-2) else 1 := by
  let f := fun y => regular p ((y + (p-1)) % p) * regular p ((y*2^i + (p-1)) % p)
  have hf (x : ℕ) : f x ≤ ((p:ℝ)/(p-1))^2 := by
    dsimp only [f]
    rw [sq]
    exact mul_le_mul (regular_le p hb _) (regular_le p hb _) (regular_nonneg p hb _)
      ((regular_nonneg p hb 0).trans (regular_le p hb 0))
  have h1 : 1 ∈ Finset.range p := Finset.mem_range.mpr hp.one_lt
  have hf1 : f 1 = 0 := by
    dsimp only [f]
    rw [reg_vanish p hp.one_lt 1 (Nat.mod_eq_of_lt hp.one_lt), zero_mul]
  have hp2 : 2 < (p:ℝ) := by exact_mod_cast (show 2 < p by omega)
  change (∑ x ∈ Finset.range p, f x) / p ≤ _
  split
  · have h := one_zero_sum (Finset.range p) f hf 1 h1 hf1
    rw [Finset.card_range] at h
    exact (div_le_div_of_nonneg_right h (by positivity)).trans (corr_scale_one p hp2)
  next hne =>
    obtain ⟨z, hz, hinv⟩ := two_inv p hp hb i hne
    have hfz : f z = 0 := by
      dsimp only [f]
      rw [reg_vanish p hp.one_lt _ hinv, mul_zero]
    have h := one_zero_sum ((Finset.range p).erase 1) f hf z hz hfz
    rw [Finset.card_erase_of_mem h1, Finset.card_range, Nat.cast_sub hp.one_lt.le,
        Nat.cast_one, show (p:ℝ)-1-1 = p-2 by ring] at h
    rw [← Finset.sum_erase_add _ _ h1, hf1, add_zero]
    exact (div_le_div_of_nonneg_right h (by positivity)).trans (corr_scale_two p hp2)

theorem regular_corr (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) (i : ℕ) :
    (∏ p ∈ P, corr (regular p) p i) ≤
      ∏ p ∈ P.filter (fun p => p ∣ 2^i - 1), ((p:ℝ)-1)/((p:ℝ)-2) := by
  rw [Finset.prod_filter]
  apply Finset.prod_le_prod₀
  · intro p h
    exact div_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (regular_nonneg p (hp p h).2 _) (regular_nonneg p (hp p h).2 _))
      (by positivity)
  · intro p h
    exact regular_corr_point p (hp p h).1 (hp p h).2 i

end LA1
end

section
namespace LA1
namespace MertensProof

open Finset Real

private noncomputable def A (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, Real.log p / ((p:ℝ)-1)

private noncomputable def M (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (p:ℝ) / ((p:ℝ)-1)

private def sm (S : Finset ℕ) (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun m => m.primeFactors ⊆ S)

private noncomputable def W (S : Finset ℕ) (n : ℕ) (L : ℝ) : ℝ :=
  ∑ m ∈ sm S n, (L - Real.log m) / m

private lemma mem_sm {S : Finset ℕ} {m n : ℕ} :
    m ∈ sm S n ↔ (1 ≤ m ∧ m ≤ n) ∧ m.primeFactors ⊆ S := by
  rw [sm, mem_filter, mem_Icc]

private lemma mem_sm_mul {S : Finset ℕ} {n p m : ℕ} (hp : p.Prime) (hps : p ∈ S)
    (hm : m ∈ sm S (n/p)) : p*m ∈ sm S n := by
  obtain ⟨⟨hm1,hmn⟩,hsub⟩ := mem_sm.mp hm
  rw [mem_sm, Nat.primeFactors_mul hp.ne_zero (by omega), hp.primeFactors]
  refine ⟨⟨Nat.mul_pos hp.pos hm1, ?_⟩, union_subset (singleton_subset_iff.mpr hps) hsub⟩
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le hp.pos).mp hmn

private lemma M_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) : 0 ≤ M S := by
  refine Finset.prod_nonneg fun p hp => div_nonneg (Nat.cast_nonneg _) ?_
  have h : (1:ℝ) < p := by exact_mod_cast (hS p hp).one_lt
  exact sub_nonneg.mpr h.le

private lemma A_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) : 0 ≤ A S := by
  refine Finset.sum_nonneg fun p hp => div_nonneg (Real.log_natCast_nonneg p) ?_
  have h : (1:ℝ) < p := by exact_mod_cast (hS p hp).one_lt
  exact sub_nonneg.mpr h.le

private lemma wt_nonneg {x : ℝ} {m : ℕ} (hm : m ∈ Icc 1 ⌊x⌋₊) :
    0 ≤ (Real.log x - Real.log m) / m := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  have h0 : (0:ℝ) < m := by exact_mod_cast h1
  exact div_nonneg (sub_nonneg.mpr (Real.log_le_log h0 ((Nat.le_floor_iff' (by omega)).mp h2))) h0.le

private lemma W_nonneg (S : Finset ℕ) (x : ℝ) : 0 ≤ W S ⌊x⌋₊ (Real.log x) := by
  exact Finset.sum_nonneg fun _ hm => wt_nonneg (mem_filter.mp hm).1

private lemma add_step {S : Finset ℕ} {p : ℕ} (hp : Nat.Prime p) (hpS : p ∉ S)
    {x : ℝ} (hx : 0 < x) :
    W S ⌊x⌋₊ (Real.log x) +
      W (insert p S) ⌊x/(p:ℝ)⌋₊ (Real.log (x/(p:ℝ))) / (p:ℝ) ≤
        W (insert p S) ⌊x⌋₊ (Real.log x) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  let T := sm (insert p S) ⌊x/(p:ℝ)⌋₊
  have hsub : sm S ⌊x⌋₊ ∪ T.image (fun i => p*i) ⊆ sm (insert p S) ⌊x⌋₊ := by
    apply union_subset
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_sm.mp hi
      exact mem_sm.mpr ⟨h1, h2.trans (subset_insert p S)⟩
    · intro i hi
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hi
      apply mem_sm_mul hp (mem_insert_self _ _)
      obtain ⟨⟨h1,h2⟩,h3⟩ := mem_sm.mp hm
      refine mem_sm.mpr ⟨⟨h1,(Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩,h3⟩
      apply (Nat.le_floor_iff hx.le).mpr
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hp0).mp ((Nat.le_floor_iff (div_nonneg hx.le hp0.le)).mp h2)
  have hdis : Disjoint (sm S ⌊x⌋₊) (T.image (fun i => p*i)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨m, _, rfl⟩ := mem_image.mp hi'
    obtain ⟨⟨hl,_⟩,hsub'⟩ := mem_sm.mp hi
    exact hpS (hsub' (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_right _ _,by omega⟩))
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun m : ℕ => (Real.log x - Real.log m)/(m:ℝ)) hsub
    (fun _ hi _ => wt_nonneg (mem_filter.mp hi).1)
  rw [Finset.sum_union hdis, Finset.sum_image (by
    intro i _ j _ h
    exact Nat.mul_left_cancel hp.pos h)] at h
  apply le_trans _ h
  unfold W
  rw [Finset.sum_div]
  refine add_le_add le_rfl (le_of_eq (Finset.sum_congr rfl ?_))
  intro i hi
  have hi0 : (0:ℝ) < i := by exact_mod_cast (mem_sm.mp hi).1.1
  rw [Nat.cast_mul, Real.log_mul hp0.ne' hi0.ne', Real.log_div hx.ne' hp0.ne']
  ring

private lemma rec_identity {S : Finset ℕ} {p : ℕ} (hp : Nat.Prime p) (hpS : p ∉ S)
    {x : ℝ} (hx : 0 < x) :
    M (insert p S) * (Real.log x - A (insert p S)) =
      M S * (Real.log x - A S) +
      M (insert p S) * (Real.log (x/(p:ℝ)) - A (insert p S)) / (p:ℝ) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold M A
  rw [prod_insert hpS, sum_insert hpS, Real.log_div hx.ne' hp0.ne']
  field_simp
  ring

private lemma lower (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (x : ℝ) (hx : 0 < x) :
    M S * (Real.log x - A S) ≤ W S ⌊x⌋₊ (Real.log x) := by
  suffices H : ∀ N : ℕ, ∀ (S : Finset ℕ) (x : ℝ), S.card + ⌊x⌋₊ = N →
      (∀ p ∈ S, Nat.Prime p) → 0 < x →
      M S * (Real.log x - A S) ≤ W S ⌊x⌋₊ (Real.log x) from H _ S x rfl hS hx
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro U y hN hU hy
    rcases le_or_gt 1 y with h1 | h1
    · have hfloor : 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy.le).mpr (by simpa using h1)
      induction U using Finset.induction_on with
      | empty =>
        have hmem : (1:ℕ) ∈ sm ∅ ⌊y⌋₊ := by simp [mem_sm,hfloor]
        have h := Finset.single_le_sum (s := sm ∅ ⌊y⌋₊)
          (f := fun m : ℕ => (Real.log y - Real.log m)/(m:ℝ))
          (fun _ hm => wt_nonneg (mem_filter.mp hm).1) hmem
        simpa [M,A,W] using h
      | @insert p S hpS _ =>
        have hp := hU p (mem_insert_self _ _)
        have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
        have hlt : ⌊y/(p:ℝ)⌋₊ < ⌊y⌋₊ := by
          have hdiv : ⌊y/(p:ℝ)⌋₊ ≤ ⌊y⌋₊ / p := by
            rw [Nat.le_div_iff_mul_le hp.pos, Nat.le_floor_iff hy.le, Nat.cast_mul]
            exact (le_div_iff₀ hp0).mp (Nat.floor_le (div_nonneg hy.le hp0.le))
          exact lt_of_le_of_lt hdiv (Nat.div_lt_self hfloor hp.one_lt)
        rw [rec_identity hp hpS hy]
        apply le_trans _ (add_step hp hpS hy)
        apply add_le_add
        · apply ih _ _ S y rfl (fun q hq => hU q (mem_insert_of_mem hq)) hy
          rw [card_insert_of_notMem hpS] at hN
          omega
        · apply div_le_div_of_nonneg_right _ hp0.le
          apply ih _ _ (insert p S) (y/p) rfl hU (by positivity)
          omega
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (M_nonneg hU)
        (sub_nonpos.mpr (le_trans (Real.log_nonpos hy.le h1.le) (A_nonneg hU)))) (W_nonneg U y)


private lemma log_step {n : ℕ} (hn : 1 ≤ n) :
    (1:ℝ)/((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) - Real.log n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
  rw [Real.log_div hn0.ne' (by positivity)] at h
  have h1 : (n:ℝ)/(n+1) - 1 = -(1/(n+1)) := by field_simp; ring
  linarith only [h1,h]

private lemma weight_step {L : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hL : Real.log ((n:ℝ)+1) ≤ L) :
    (L - Real.log ((n:ℝ)+1)) / (n+1) + (L - Real.log ((n:ℝ)+1))^2 / 2 ≤
     (L - Real.log n)^2 / 2 := by
  have h := mul_le_mul_of_nonneg_left (log_step hn) (sub_nonneg.mpr hL)
  rw [← mul_one_div (L - Real.log ((n:ℝ)+1))]
  nlinarith only [h, sq_nonneg (Real.log ((n:ℝ)+1) - Real.log n)]

private lemma weight_sum {L : ℝ} (n : ℕ) (hn : 1 ≤ n) (hL : Real.log n ≤ L) :
    (∑ m ∈ Icc 1 n, (L - Real.log m) / (m:ℝ)) + (L - Real.log n)^2/2 ≤ L + L^2/2 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one, add_assoc]
    rw [Nat.cast_add, Nat.cast_one] at hL
    exact le_trans (add_le_add le_rfl (weight_step hn hL))
      (ih (le_trans (Real.log_le_log hn0 (by linarith)) hL))

private lemma upper (S : Finset ℕ) (x : ℝ) (hx : 1 ≤ x) :
    W S ⌊x⌋₊ (Real.log x) ≤ Real.log x + (Real.log x)^2/2 := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hx2 : (0:ℝ) < ⌊x⌋₊ := by exact_mod_cast hx1
  unfold W
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (show sm S ⌊x⌋₊ ⊆ Icc 1 ⌊x⌋₊ from Finset.filter_subset _ _) (fun _ hm _ => wt_nonneg hm))
  have hs := weight_sum _ hx1 (Real.log_le_log hx2 (Nat.floor_le hx0))
  exact le_trans (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num))) hs


private noncomputable def corr (m : ℕ) : ℝ := Real.log m / ((m:ℝ)*(m-1:ℝ))

private lemma corr_step {n : ℕ} (hn : 1 ≤ n) :
    corr (n+1) + (Real.log (n+1:ℝ) + 2)/(n+1:ℝ) ≤ (Real.log n + 2)/(n:ℝ) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) hn0.ne'] at hh
  have h1 : ((n:ℝ)+1)/n - 1 = 1/n := by field_simp; ring
  have h2 : ((n:ℝ)+1)/n ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
  have h3 := mul_le_mul_of_nonneg_left (le_trans hh h1.le) (show 0 ≤ (n:ℝ)+1 by positivity)
  rw [mul_one_div] at h3
  unfold corr
  rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  field_simp
  linarith only [h2,h3]

private lemma corr_sum (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Icc 2 n, corr m) + (Real.log n + 2)/(n:ℝ) ≤ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one, add_assoc]
    exact le_trans (add_le_add le_rfl (corr_step hn)) ih

private lemma prime_corr (n : ℕ) (hn : 1 ≤ n) :
    (∑ p ∈ (Icc 1 n).filter Nat.Prime, corr p) ≤ 2 := by
  have hsub : (Icc 1 n).filter Nat.Prime ⊆ Icc 2 n := by
    intro m hm
    obtain ⟨hm, hp⟩ := mem_filter.mp hm
    exact mem_Icc.mpr ⟨hp.two_le,(mem_Icc.mp hm).2⟩
  have hpos (m : ℕ) (hm : m ∈ Icc 2 n) : 0 ≤ corr m := by
    have h : (2:ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
    exact div_nonneg (Real.log_natCast_nonneg m)
      (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  exact le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hpos m hm))
    (le_trans (le_add_of_nonneg_right (div_nonneg
      (add_nonneg (Real.log_natCast_nonneg n) (by norm_num)) (Nat.cast_nonneg n))) (corr_sum n hn))

private lemma factorial_log (n : ℕ) :
    (∑ p ∈ (Icc 1 n).filter Nat.Prime, (↑(n/p) : ℝ) * Real.log p) ≤ (n:ℝ) * Real.log n := by
  have hsub : (Icc 1 n).filter Nat.Prime ⊆ n.factorial.primeFactors := by
    intro m hm
    obtain ⟨hm, hp⟩ := mem_filter.mp hm
    exact Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_factorial hp.pos (mem_Icc.mp hm).2,
      Nat.factorial_ne_zero n⟩
  have h1 : (∑ p ∈ (Icc 1 n).filter Nat.Prime, (↑(n/p) : ℝ) * Real.log p) ≤
    ∑ p ∈ n.factorial.primeFactors, (↑(n/p) : ℝ) * Real.log p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
  have hfac : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, (p:ℝ)^(n.factorial.factorization p) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n))
  have hf : Real.log (n.factorial:ℝ) ≤ (n:ℝ) * Real.log n := by
    have hf' := Real.log_le_log (show 0 < (n.factorial:ℝ) by positivity)
      (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
    rwa [Real.log_pow] at hf'
  apply le_trans h1
  apply le_trans _ hf
  rw [hfac, Real.log_prod (by
    intro m hm
    have hp : 0 < m := (Nat.mem_primeFactors.mp hm).1.pos
    positivity)]
  apply Finset.sum_le_sum
  intro m hm
  have hp := (Nat.mem_primeFactors.mp hm).1
  rw [Real.log_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg m)
  norm_cast
  rw [Nat.factorization_factorial hp (show Nat.log m n < Nat.log m n + 2 by omega)]
  have hs := Finset.single_le_sum (s := Ico 1 (Nat.log m n + 2))
    (f := fun i => n / m^i) (fun i _ => Nat.zero_le _) (mem_Ico.mpr
      ⟨show 1 ≤ (1:ℕ) by rfl,by omega⟩)
  simpa using hs

private lemma theta_bound (n : ℕ) :
    (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p) ≤ 2*(n:ℝ) := by
  have h := Chebyshev.theta_le_log4_mul_x (show 0 ≤ (n:ℝ) by positivity)
  rw [Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast] at h
  have hh : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  apply le_trans _ (le_trans h (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)))
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => Real.log_natCast_nonneg p)
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hp).2⟩,hp'⟩

private lemma prime_basic (n p : ℕ) (hp : p.Prime) :
    (n:ℝ) * (Real.log p / ((p:ℝ)-1)) ≤
    (↑(n/p) : ℝ) * Real.log p + Real.log p + (n:ℝ)*corr p := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  have h : (n:ℝ)/(p:ℝ) ≤ (↑(n/p):ℝ) + 1 := by
    apply (div_le_iff₀ hp0).mpr
    rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ n hp.pos).le
  have hh : (n:ℝ) * (Real.log p / ((p:ℝ)-1)) =
      (n:ℝ)/(p:ℝ)*Real.log p + (n:ℝ)*corr p := by
    unfold corr
    field_simp
    ring
  rw [hh, ← add_one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg p)) le_rfl

private lemma A_upper (n : ℕ) (hn : 1 ≤ n) :
    A ((Icc 1 n).filter Nat.Prime) ≤ Real.log n + 4 := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ h0).mp
  unfold A
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun p hp => prime_basic n p (mem_filter.mp hp).2))
  rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (prime_corr n hn) h0.le
  linarith only [factorial_log n, theta_bound n, h1]

private lemma main_bound (y : ℝ) (h : 16 ≤ Real.log y) (hy : 0 < y) :
    M ((Icc 1 ⌊y⌋₊).filter Nat.Prime) ≤ (17:ℝ)/6 * Real.log y := by
  have hy1 : 1 ≤ y := by
    by_contra! hh
    linarith only [h,Real.log_nonpos hy.le hh.le]
  have hn : 1 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy.le).mpr (by simpa using hy1)
  have hn0 : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast hn
  let S := (Icc 1 ⌊y⌋₊).filter Nat.Prime
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2
  have hA : A S ≤ Real.log y + 4 :=
    le_trans (A_upper _ hn) (add_le_add (Real.log_le_log hn0 (Nat.floor_le hy.le)) le_rfl)
  have hy2 : 1 ≤ y^2 := by nlinarith only [hy1]
  have hh := le_trans (lower S hS (y^2) (by positivity)) (upper S _ hy2)
  rw [Real.log_pow] at hh
  norm_num at hh
  apply (mul_le_mul_iff_left₀ (show 0 < Real.log y - 4 by linarith only [h])).mp
  apply le_trans (mul_le_mul_of_nonneg_left
    (show Real.log y - 4 ≤ 2*Real.log y - A S by linarith only [hA]) (M_nonneg hS))
  apply le_trans hh
  nlinarith only [h]

end MertensProof

theorem mertens16 (y : ℝ) (h : 16 ≤ Real.log y) (hy : 0 < y) :
    (∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (p : ℝ) / (p - 1 : ℝ)) ≤
      (17:ℝ)/6 * Real.log y :=
  MertensProof.main_bound y h hy

theorem mertens (y : ℝ) (h : 20 ≤ Real.log y) (hy : 0 < y) :
    (∏ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, (p : ℝ) / (p - 1 : ℝ)) ≤
      (7:ℝ)/2 * Real.log y := by
  linarith only [h, mertens16 y (by linarith only [h]) hy]

end LA1
end

section
namespace LA1
namespace OrderBound

open Finset Real

private def small : Finset ℕ := {2,3,5,7,11,13,17,19,23,29}

private noncomputable def euler (p : ℕ) : ℝ := (p : ℝ) / ((p : ℝ)-1)
private noncomputable def fac (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)
private noncomputable def correction (p : ℕ) : ℝ :=
  ((p:ℝ)-1)^2 / ((p:ℝ)*((p:ℝ)-2))

private lemma small_lower : (63:ℝ)/10 ≤ ∏ p ∈ small, euler p := by
  norm_num [small,euler,Finset.prod_insert]

private lemma small_fact : ∀ p ∈ small, Nat.Prime p ∧ p ≤ 29 := by decide

private lemma outside {p : ℕ} (hp : Nat.Prime p) (h : p ∉ small) : 31 ≤ p := by
  by_contra! hlt
  have ht : ∀ i : Fin 31, Nat.Prime i.val → i.val ∈ small := by decide
  exact h (ht ⟨p,hlt⟩ hp)

private lemma euler_ge {p : ℕ} (hp : Nat.Prime p) : 1 ≤ euler p := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold euler
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma fac_ge {p : ℕ} (hp : 31 ≤ p) : 1 ≤ fac p := by
  have hp1 : (31:ℝ) ≤ p := by exact_mod_cast hp
  unfold fac
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma corr_ge {p : ℕ} (hp : 31 ≤ p) : 1 ≤ correction p := by
  have hp1 : (31:ℝ) ≤ p := by exact_mod_cast hp
  unfold correction
  rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  nlinarith

private lemma corr_eq {p : ℕ} (hp : 31 ≤ p) : fac p = euler p * correction p := by
  have hp1 : (31:ℝ) ≤ p := by exact_mod_cast hp
  have hp2 : (2:ℝ) < p := by linarith
  have hp3 : (1:ℝ) < p := by linarith
  have hp4 : (0:ℝ) < p := by linarith
  unfold fac euler correction
  field_simp

private lemma corr_all {n : ℕ} (hn : 30 ≤ n) :
    ∏ m ∈ Icc 31 n, correction m = ((30:ℝ)/29) * (((n:ℝ)-1)/n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [prod_Icc_succ_top (by omega), ih]
    unfold correction
    rw [Nat.cast_add, Nat.cast_one]
    have hk' : (30:ℝ) ≤ k := by exact_mod_cast hk
    have h0 : 0 < (k:ℝ) := by linarith
    have h1 : 1 < (k:ℝ) := by linarith
    rw [show (k:ℝ)+1-2 = k-1 by ring,add_sub_cancel_right]
    field_simp

private lemma small_part {P : Finset ℕ} {y : ℝ} (hy : 30 ≤ y) (hlog : 16 ≤ Real.log y)
    (h : ∀ p ∈ P, Nat.Prime p ∧ p ∉ small ∧ (p:ℝ) ≤ y) :
    (∏ p ∈ P, fac p) ≤ (17:ℝ)/6 * Real.log y / (63/10) * (30/29) := by
  have hy0 : 0 < y := by linarith
  have hfloor : 30 ≤ ⌊y⌋₊ := (Nat.le_floor_iff hy0.le).mpr (by norm_num; exact hy)
  have hsub : P ∪ small ⊆ (Icc 1 ⌊y⌋₊).filter Nat.Prime := by
    intro p hp
    rw [mem_filter,mem_Icc]
    rcases mem_union.mp hp with h1 | h1
    · exact ⟨⟨(h p h1).1.pos,(Nat.le_floor_iff hy0.le).mpr (h p h1).2.2⟩,(h p h1).1⟩
    obtain ⟨h2,h3⟩ := small_fact p h1
    exact ⟨⟨h2.pos, by omega⟩, h2⟩
  have hdis : Disjoint P small := Finset.disjoint_left.mpr fun p hp => (h p hp).2.1
  have he := Finset.prod_le_prod_of_subset_of_one_le₀ (f := euler) hsub
    (fun _ hi => le_trans zero_le_one (euler_ge (mem_filter.mp (hsub hi)).2))
    (fun _ hi _ => euler_ge (mem_filter.mp hi).2)
  rw [Finset.prod_union hdis] at he
  have hpos : 0 ≤ ∏ p ∈ P, euler p :=
    prod_nonneg (fun p hp => le_trans zero_le_one (euler_ge (h p hp).1))
  have hbound : (∏ p ∈ P, euler p) ≤ (17:ℝ)/6 * Real.log y / (63/10) := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 63/10)).mpr
    exact le_trans (mul_le_mul_of_nonneg_left small_lower hpos) (le_trans he (mertens16 y hlog hy0))
  have hc : P ⊆ Icc 31 ⌊y⌋₊ := by
    intro p hp
    exact mem_Icc.mpr ⟨outside (h p hp).1 (h p hp).2.1,(Nat.le_floor_iff hy0.le).mpr (h p hp).2.2⟩
  have hcb := Finset.prod_le_prod_of_subset_of_one_le₀ (f := correction) hc
    (fun _ hi => le_trans zero_le_one (corr_ge (mem_Icc.mp (hc hi)).1))
    (fun _ hi _ => corr_ge (mem_Icc.mp hi).1)
  rw [corr_all hfloor] at hcb
  have h0 : (0:ℝ) < ⌊y⌋₊ := by exact_mod_cast (show 0 < ⌊y⌋₊ by omega)
  have hc' : (∏ p ∈ P, correction p) ≤ 30/29 := by
    apply le_trans hcb
    apply mul_le_of_le_one_right (by norm_num)
    exact (div_le_iff₀ h0).mpr (by linarith)
  rw [Finset.prod_congr rfl (fun p hp => corr_eq (mem_Icc.mp (hc hp)).1), prod_mul_distrib]
  exact mul_le_mul hbound hc' (Finset.prod_nonneg fun _ hi =>
    le_trans zero_le_one (corr_ge (mem_Icc.mp (hc hi)).1)) (le_trans hpos hbound)

private lemma nat_prod_bound (P : Finset ℕ) (n : ℕ)
    (h : ∀ p ∈ P, Nat.Prime p)
    (hd : ∀ p ∈ P, ∃ d : ℕ, 0 < d ∧ d ≤ n ∧ p ∣ 2^d-1) :
    (∏ p ∈ P, p) ≤ 2^(n*n) := by
  let B : ℕ := ∏ d ∈ Icc 1 n, (2^d-1)
  have hB : 0 < B := by
    refine Finset.prod_pos ?_
    intro d hd'
    have h0 := (mem_Icc.mp hd').1
    exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hsub : P ⊆ B.primeFactors := by
    intro p hp
    obtain ⟨d, hd0, hdn, hdiv⟩ := hd p hp
    exact Nat.mem_primeFactors.mpr ⟨h p hp, dvd_trans hdiv
      (dvd_prod_of_mem (fun i => 2^i-1) (mem_Icc.mpr ⟨hd0,hdn⟩)), hB.ne'⟩
  have hle : (∏ p ∈ P, p) ≤ B := Nat.le_of_dvd hB
    (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hsub) (Nat.prod_primeFactors_dvd B))
  apply le_trans hle
  calc
    B ≤ ∏ _ ∈ Icc 1 n, (2:ℕ)^n := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (by
      intro d hd'
      exact le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by norm_num) (mem_Icc.mp hd').2))
    _ = 2^(n*n) := by rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, pow_mul]

private lemma big_card {P : Finset ℕ} {x : ℝ} (hx : 4096 ≤ x)
    (hl : 16 ≤ Real.log (x^2))
    (h : ∀ p ∈ P, Nat.Prime p ∧ x^2 < (p:ℝ))
    (hd : ∀ p ∈ P, ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ x ∧ p ∣ 2^d-1) :
    (P.card : ℝ) / (x^2-2) ≤ 1/20 := by
  have hx0 : 0 < x := by linarith
  have hprod := nat_prod_bound P ⌊x⌋₊ (fun p hp => (h p hp).1) (by
    intro p hp
    obtain ⟨d,h1,h2,h3⟩ := hd p hp
    exact ⟨d,h1,(Nat.le_floor_iff hx0.le).mpr h2,h3⟩)
  have hlog := Real.log_le_log (show (0:ℝ) < (∏ p ∈ P, (p:ℝ)) from
    prod_pos fun p hp => by exact_mod_cast (h p hp).1.pos)
    (show (∏ p ∈ P, (p:ℝ)) ≤ (2:ℝ)^(⌊x⌋₊*⌊x⌋₊) by
      have hcast : (↑(∏ p ∈ P, p) : ℝ) ≤ ↑((2:ℕ)^(⌊x⌋₊*⌊x⌋₊)) := Nat.cast_le.mpr hprod
      simpa only [Nat.cast_prod,Nat.cast_pow,Nat.cast_ofNat] using hcast)
  rw [Real.log_prod (fun p hp => by exact_mod_cast (h p hp).1.ne_zero),
    Real.log_pow, Nat.cast_mul] at hlog
  have h1 : (P.card:ℝ)*16 ≤ ∑ p ∈ P, Real.log p := by
    simpa only [sum_const, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := P) (f := fun _ => (16:ℝ)) (g := fun p : ℕ => Real.log p)
        (fun p hp => le_trans hl (Real.log_le_log (by positivity) (h p hp).2.le)))
  have h2 : (⌊x⌋₊:ℝ) * ⌊x⌋₊ * Real.log 2 ≤ x^2 * (7/10) := by
    rw [sq]
    exact mul_le_mul (mul_self_le_mul_self (by positivity) (Nat.floor_le hx0.le))
      (by linarith only [Real.log_two_lt_d9]) (Real.log_nonneg (by norm_num)) (by positivity)
  rw [div_le_iff₀ (by nlinarith only [hx] : 0 < x^2-2)]
  nlinarith only [le_trans h1 (le_trans hlog h2),hx]

private lemma big_part {P : Finset ℕ} {x : ℝ} (hx : 4096 ≤ x)
    (hl : 16 ≤ Real.log (x^2))
    (h : ∀ p ∈ P, Nat.Prime p ∧ x^2 < (p:ℝ))
    (hd : ∀ p ∈ P, ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ x ∧ p ∣ 2^d-1) :
    (∏ p ∈ P, fac p) ≤ 20/19 := by
  have hx2 : 0 < x^2-2 := by nlinarith only [hx]
  have hfact : ∀ p ∈ P, 0 ≤ fac p ∧ fac p ≤ Real.exp (1/(x^2-2)) := by
    intro p hp
    have hp' := (h p hp).2
    have hp0 : 0 < (p:ℝ)-2 := by linarith
    unfold fac
    refine ⟨div_nonneg (by linarith) hp0.le, ?_⟩
    rw [show ((p:ℝ)-1)/((p:ℝ)-2) = 1/((p:ℝ)-2)+1 by field_simp;ring]
    exact le_trans (add_le_add (one_div_le_one_div_of_le hx2 (by linarith)) le_rfl)
      (Real.add_one_le_exp _)
  apply le_trans (Finset.prod_le_prod₀ (fun p hp => (hfact p hp).1)
    (fun p hp => (hfact p hp).2))
  rw [← Real.exp_sum, sum_const, nsmul_eq_mul, mul_one_div]
  apply le_trans (Real.exp_le_exp.mpr (big_card hx hl h hd))
  exact le_trans (Real.exp_bound_div_one_sub_of_interval
    (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num)) (by norm_num)

end OrderBound

open Finset OrderBound

theorem orderprod (P : Finset ℕ)
    (h : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,13,17,19,23,29} : Finset ℕ))
    (x : ℝ) (hx : 4096 ≤ x)
    (hd : ∀ p ∈ P, ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ x ∧ p ∣ 2^d - 1) :
    (∏ p ∈ P, ((p:ℝ)-1) / ((p:ℝ)-2)) ≤ Real.log x := by
  have hx0 : 0 < x := by linarith
  have hu : 8 ≤ Real.log x := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 4096) hx
    rw [show (4096:ℝ) = 2^12 by norm_num, Real.log_pow] at hh
    norm_num at hh
    linarith only [Real.log_two_gt_d9,hh]
  have hlu : 16 ≤ Real.log (x^2) := by rw [Real.log_pow];norm_num;linarith
  have hy : 30 ≤ x^2 := by nlinarith only [hx]
  let S := P.filter (fun p : ℕ => (p:ℝ) ≤ x^2)
  let T := P.filter (fun p : ℕ => ¬ (p:ℝ) ≤ x^2)
  have hS : ∀ p ∈ S, p.Prime ∧ p ∉ small ∧ (p:ℝ) ≤ x^2 := by
    intro p hp
    obtain ⟨hp',hpx⟩ := mem_filter.mp hp
    obtain ⟨h0,h1,h2⟩ := h p hp'
    exact ⟨h0,by rw [small,mem_insert];exact not_or.mpr ⟨h1,h2⟩,hpx⟩
  have hT : ∀ p ∈ T, p.Prime ∧ x^2 < (p:ℝ) := by
    intro p hp
    obtain ⟨hp',hpx⟩ := mem_filter.mp hp
    exact ⟨(h p hp').1,lt_of_not_ge hpx⟩
  have hs := small_part hy hlu hS
  have ht := big_part hx hlu hT (fun p hp => hd p (mem_filter.mp hp).1)
  have hSp : 0 ≤ ∏ p ∈ S, fac p := Finset.prod_nonneg (fun p hp =>
    le_trans zero_le_one (fac_ge (outside (hS p hp).1 (hS p hp).2.1)))
  change (∏ p ∈ P, fac p) ≤ Real.log x
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ => (p:ℝ) ≤ x^2)]
  apply le_trans (mul_le_mul_of_nonneg_left ht hSp)
  apply le_trans (mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 20/19))
  rw [Real.log_pow]
  norm_num
  linarith only [hu]

theorem orderprod_weak (P : Finset ℕ)
    (h : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,13,17,19,23,29} : Finset ℕ))
    (x : ℝ) (hx : 4096 ≤ x)
    (hd : ∀ p ∈ P, ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ x ∧ p ∣ 2^d - 1) :
    (∏ p ∈ P, ((p:ℝ)-1) / ((p:ℝ)-2)) ≤ (3:ℝ)/2 * Real.log x := by
  exact le_trans (orderprod P h x hx hd)
    (le_mul_of_one_le_left (Real.log_nonneg (by linarith)) (by norm_num))

end LA1
end

section
namespace LA1

open scoped BigOperators
open Finset

private noncomputable def expOrder (p : ℕ) : ℕ := orderOf (2 : ZMod p)

private lemma expOrder_dvd (p i : ℕ) : expOrder p ∣ i ↔ p ∣ 2^i-1 := by
  have hs : ((2^i-1 : ℕ) : ZMod p) = (2 : ZMod p)^i - 1 := by
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
    norm_num
  rw [expOrder, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, hs, sub_eq_zero]

private noncomputable def expWeight (p : ℕ) : ℝ := 1 / ((p:ℝ)-2)

private lemma expWeight_nonneg {p : ℕ} (hp : 29 < p) : 0 ≤ expWeight p := by
  have h : (29:ℝ) < p := by exact_mod_cast hp
  exact div_nonneg zero_le_one (by linarith [h])

private lemma expFactor {p : ℕ} (hp : 29 < p) :
    ((p:ℝ)-1)/((p:ℝ)-2) = 1 + expWeight p := by
  have h : (29:ℝ) < p := by exact_mod_cast hp
  unfold expWeight
  have hn : (p:ℝ)-2 ≠ 0 := by linarith
  field_simp
  ring

private lemma expExpand (P : Finset ℕ) (hp : ∀ p ∈ P, 29 < p) :
    (∏ p ∈ P, ((p:ℝ)-1)/((p:ℝ)-2)) =
      ∑ U ∈ P.powerset, ∏ p ∈ U, expWeight p := by
  rw [Finset.prod_congr rfl (fun p hm => expFactor (hp p hm)), Finset.prod_one_add]

private lemma expGroup (P : Finset ℕ) (A : ℕ → Prop) [DecidablePred A] :
    (∑ m ∈ (P.powerset.image (fun U => U.lcm expOrder)).filter A,
      ∑ U ∈ P.powerset.filter (fun U => U.lcm expOrder = m), ∏ p ∈ U, expWeight p) =
    ∑ U ∈ P.powerset.filter (fun U => A (U.lcm expOrder)), ∏ p ∈ U, expWeight p := by
  rw [Finset.sum_fiberwise_eq_sum_filter]
  congr 1
  ext U
  constructor
  · intro hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp (mem_filter.mp hu).2).2⟩
  · intro hu
    obtain ⟨hu, ha⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hu, mem_filter.mpr ⟨mem_image.mpr ⟨U, hu, rfl⟩, ha⟩⟩

/-- Expand the divisor-sensitive product into nonnegative weights grouped by the
least common multiple of multiplicative orders, with logarithmic cumulative bound. -/
theorem expand_orders (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 29 < p)
    (D : ℕ) (hD : 0 < D) (hd : ∀ p ∈ P, p ∣ 2^D - 1) :
    ∃ (S : Finset ℕ) (c : ℕ → ℝ), (∀ m ∈ S, 0 ≤ c m) ∧ (∀ m ∈ S, m ∣ D) ∧
      (∀ x : ℝ, 4096 ≤ x → (∑ m ∈ S.filter (fun m : ℕ => (m:ℝ) ≤ x), c m) ≤ Real.log x) ∧
      (∀ i : ℕ, (∏ p ∈ P.filter (fun p => p ∣ 2^i - 1), ((p:ℝ)-1)/((p:ℝ)-2)) =
        ∑ m ∈ S.filter (fun m => m ∣ i), c m) := by
  classical
  let S : Finset ℕ := P.powerset.image (fun U => U.lcm expOrder)
  let w (U : Finset ℕ) : ℝ := ∏ p ∈ U, expWeight p
  let c (m : ℕ) : ℝ := ∑ U ∈ P.powerset.filter (fun U => U.lcm expOrder = m), w U
  have hpos {U : Finset ℕ} (hU : U ⊆ P) : 0 ≤ w U :=
    Finset.prod_nonneg (fun p h => expWeight_nonneg (hp p (hU h)).2)
  have hord (p : ℕ) (hm : p ∈ P) : expOrder p ∣ D := (expOrder_dvd p D).2 (hd p hm)
  have hlcm {U : Finset ℕ} (hU : U ⊆ P) : U.lcm expOrder ∣ D :=
    Finset.lcm_dvd_iff.mpr (fun p hm => hord p (hU hm))
  have hdivpos {m : ℕ} (h : m ∣ D) : 0 < m := by
    by_contra! hm
    have hz : m = 0 := by omega
    rw [hz, zero_dvd_iff] at h
    omega
  refine ⟨S, c, ?_, ?_, ?_, ?_⟩
  · intro m _
    exact Finset.sum_nonneg fun U hU => hpos (mem_powerset.mp (mem_filter.mp hU).1)
  · intro m hm
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hm
    exact hlcm (mem_powerset.mp hU)
  · intro x hx
    let Q : Finset ℕ := P.filter (fun p : ℕ => (expOrder p : ℝ) ≤ x)
    have hq (p : ℕ) (hq : p ∈ Q) : p.Prime ∧ p ≠ 2 ∧
        p ∉ ({3,5,7,11,13,17,19,23,29} : Finset ℕ) := by
      have hp' := hp p (mem_filter.mp hq).1
      refine ⟨hp'.1, by omega, ?_⟩
      intro h
      simp only [mem_insert, mem_singleton] at h
      omega
    have hdQ (p : ℕ) (hq : p ∈ Q) : ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ x ∧ p ∣ 2^d - 1 :=
      ⟨expOrder p, hdivpos (hord p (mem_filter.mp hq).1), (mem_filter.mp hq).2,
        (expOrder_dvd p _).1 dvd_rfl⟩
    have hsub : P.powerset.filter (fun U => (Nat.cast (U.lcm expOrder) : ℝ) ≤ x) ⊆ Q.powerset := by
      intro U hU
      obtain ⟨hU, hxU⟩ := mem_filter.mp hU
      have hUP := mem_powerset.mp hU
      apply mem_powerset.mpr
      intro p hpU
      refine mem_filter.mpr ⟨hUP hpU, ?_⟩
      have hle := Nat.le_of_dvd (hdivpos (hlcm hUP)) (Finset.dvd_lcm (f := expOrder) hpU)
      exact (Nat.cast_le.mpr hle).trans hxU
    have hnon : ∀ U ∈ Q.powerset, 0 ≤ w U := by
      intro U hU
      exact hpos fun p hm => (mem_filter.mp (mem_powerset.mp hU hm)).1
    calc
      (∑ m ∈ S.filter (fun m : ℕ => (m:ℝ) ≤ x), c m) =
          ∑ U ∈ P.powerset.filter (fun U => (Nat.cast (U.lcm expOrder) : ℝ) ≤ x), w U :=
        expGroup P (fun m : ℕ => (m:ℝ) ≤ x)
      _ ≤ ∑ U ∈ Q.powerset, w U :=
        sum_le_sum_of_subset_of_nonneg hsub (fun U hU _ => hnon U hU)
      _ = ∏ p ∈ Q, ((p:ℝ)-1)/((p:ℝ)-2) :=
        (expExpand Q (fun p hm => (hp p (mem_filter.mp hm).1).2)).symm
      _ ≤ Real.log x := orderprod Q hq x hx hdQ
  · intro i
    let Q := P.filter (fun p => p ∣ 2^i - 1)
    have he : Q.powerset = P.powerset.filter (fun U => U.lcm expOrder ∣ i) := by
      ext U
      simp only [mem_powerset, mem_filter, Finset.lcm_dvd_iff, expOrder_dvd]
      constructor
      · intro h
        exact ⟨fun p hm => (mem_filter.mp (h hm)).1, fun p hm => (mem_filter.mp (h hm)).2⟩
      · intro h p hm
        exact mem_filter.mpr ⟨h.1 hm, h.2 p hm⟩
    calc
      (∏ p ∈ Q, ((p:ℝ)-1)/((p:ℝ)-2)) = (∑ U ∈ Q.powerset, w U) :=
        expExpand Q (fun p hpQ => (hp p (mem_filter.mp hpQ).1).2)
      _ = ∑ U ∈ P.powerset.filter (fun U => U.lcm expOrder ∣ i), w U := by rw [he]
      _ = ∑ m ∈ S.filter (fun m => m ∣ i), c m := (expGroup P (fun m => m ∣ i)).symm

end LA1
end

section
open scoped BigOperators
open Finset Set Filter MeasureTheory

namespace LA1

private lemma fejer_period_sum {β : Type} [AddCommMonoid β] (u : ℕ → β)
    [IsCancelAdd β] (D : ℕ) (h : Function.Periodic u D) (j : ℕ) :
    (∑ i ∈ range D, u (i+j)) = ∑ i ∈ range D, u i := by
  have h₁ := Finset.sum_range_add u j D
  have h₂ := Finset.sum_range_add u D j
  rw [Nat.add_comm D j] at h₂
  rw [h₁] at h₂
  have he : (∑ x ∈ range j, u (D+x)) = ∑ x ∈ range j, u x := by
    exact sum_congr rfl (fun x _ => by rw [Nat.add_comm D x, h x])
  rw [he, add_comm (∑ x ∈ range D, u x)] at h₂
  exact add_left_cancel (by simpa only [Nat.add_comm j] using h₂)

private def fejerWin {α : Type} (f : ℕ → α → ℝ) (N i : ℕ) (a : α) : ℝ :=
  ∑ j ∈ range N, f (i+j) a

private def fejerTri (R : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ range N, ((N : ℝ) - j - 1) * R (j+1)

private lemma fejerTri_succ (R : ℕ → ℝ) (N : ℕ) :
    fejerTri R (N+1) = fejerTri R N + ∑ j ∈ range N, R (j+1) := by
  unfold fejerTri
  rw [Finset.sum_range_succ]
  push_cast
  have he : ∀ j : ℕ, ((N : ℝ) + 1 - j - 1) * R (j+1) =
      ((N : ℝ) - j - 1) * R (j+1) + R (j+1) := by
    intro j
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  ring

private lemma fejer_reflect (R : ℕ → ℝ) (N : ℕ) :
    (∑ j ∈ range N, R (N-j)) = ∑ j ∈ range N, R (j+1) := by
  rw [← Finset.sum_range_reflect (fun j => R (j+1))]
  apply Finset.sum_congr rfl
  intro j hj
  have hh := Finset.mem_range.mp hj
  congr 1
  omega

private lemma fejerWin_succ_energy {α : Type} [Fintype α] (f : ℕ → α → ℝ)
    (R : ℕ → ℝ) (hR : ∀ i j : ℕ, (∑ a, f i a * f (i+j) a) = R j) (i N : ℕ) :
    (∑ a, fejerWin f (N+1) i a ^ 2) =
      (∑ a, fejerWin f N i a ^ 2) + (2 * ∑ j ∈ range N, R (j+1)) + R 0 := by
  have hdiag : (∑ a, f (i+N) a ^ 2) = R 0 := by
    simpa only [pow_two, Nat.add_zero] using hR (i+N) 0
  have hcross : (∑ a, fejerWin f N i a * f (i+N) a) = ∑ j ∈ range N, R (j+1) := by
    simp only [fejerWin, Finset.sum_mul]
    rw [Finset.sum_comm, ← fejer_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hh := Finset.mem_range.mp hj
    have he : (i+j)+(N-j) = i+N := by omega
    rw [← hR (i+j) (N-j), he]
  have hw (a : α) : fejerWin f (N+1) i a = fejerWin f N i a + f (i+N) a :=
    Finset.sum_range_succ _ _
  simp_rw [hw, show ∀ x y : ℝ, (x+y)^2 = x^2 + 2*(x*y) + y^2 by intro x y; ring,
    Finset.sum_add_distrib]
  rw [← Finset.mul_sum, hcross, hdiag]

private lemma fejerWin_energy {α : Type} [Fintype α] (f : ℕ → α → ℝ)
    (R : ℕ → ℝ) (hR : ∀ i j : ℕ, (∑ a, f i a * f (i+j) a) = R j) (i N : ℕ) :
    (∑ a, fejerWin f N i a ^ 2) = (N:ℝ) * R 0 + 2 * fejerTri R N := by
  induction N with
  | zero => simp [fejerWin, fejerTri]
  | succ N ih =>
    rw [fejerWin_succ_energy f R hR, ih, fejerTri_succ]
    push_cast
    ring

private lemma fejerTri_eq (R : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    fejerTri R N = ∑ j ∈ Ico 1 N, ((N : ℝ) - j) * R j := by
  unfold fejerTri
  rw [Finset.sum_Ico_eq_sum_range]
  have hp : N - 1 + 1 = N := by omega
  conv_lhs => rw [← hp]
  rw [Finset.sum_range_succ, hp]
  have hp' : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast hp
  have hz : ((N:ℝ) - ((N - 1 : ℕ) : ℝ) - 1) * R N = 0 := by
    rw [show (N:ℝ) - ((N-1:ℕ):ℝ) - 1 = 0 by linarith]
    simp
  rw [hz, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_comm 1 j]
  push_cast
  ring

private lemma fejer_period_energy {α : Type} [Fintype α] (f : ℕ → α → ℝ)
    (R : ℕ → ℝ) (D : ℕ) (hf : Function.Periodic f D)
    (hR : ∀ i j : ℕ, (∑ a, f i a * f (i+j) a) = R j) :
    (∑ a, (∑ i ∈ range D, f i a) ^ 2) = (D:ℝ) * ∑ j ∈ range D, R j := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i ∈ range D, ∑ a, f i a * (∑ j ∈ range D, f (i+j) a) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro a _
      rw [← Finset.mul_sum]
      congr 1
      symm
      simpa only [Nat.add_comm i] using fejer_period_sum (fun j => f j a) D
        (fun j => congrFun (hf j) a) i
    _ = ∑ _i ∈ range D, ∑ j ∈ range D, R j := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => hR i j)
    _ = _ := by simp [Finset.mul_sum]

private lemma fejerWin_mass {α : Type} (f : ℕ → α → ℝ)
    (D N : ℕ) (hf : Function.Periodic f D) (a : α) :
    (∑ i ∈ range D, fejerWin f N i a) = (N:ℝ) * ∑ i ∈ range D, f i a := by
  unfold fejerWin
  rw [Finset.sum_comm]
  calc
    _ = ∑ _j ∈ range N, ∑ i ∈ range D, f i a := by
      apply Finset.sum_congr rfl
      intro j _
      exact fejer_period_sum (fun i => f i a) D (fun i => congrFun (hf i) a) j
    _ = _ := by simp

private lemma fejer_core {α : Type} [Fintype α] (f : ℕ → α → ℝ)
    (R : ℕ → ℝ) (D N : ℕ) (hD : 0 < D) (hN : 0 < N) (hf : Function.Periodic f D)
    (hR : ∀ i j : ℕ, (∑ a, f i a * f (i+j) a) = R j) :
    (∑ j ∈ range D, R j) / D ≤ (R 0 / N) +
      (2 / ((N:ℝ)^2)) * ∑ j ∈ Ico 1 N, ((N:ℝ)-j) * R j := by
  have hc (a : α) : (∑ i ∈ range D, fejerWin f N i a)^2 ≤
      (D:ℝ) * (∑ i ∈ range D, fejerWin f N i a ^ 2) := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (range D) (fun _ => (1 : ℝ)) (fun i => fejerWin f N i a)
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset α)) (fun a _ => hc a)
  simp_rw [fejerWin_mass f D N hf, mul_pow, ← Finset.mul_sum] at hh
  rw [fejer_period_energy f R D hf hR, Finset.sum_comm (s := (Finset.univ : Finset α))] at hh
  simp_rw [fejerWin_energy f R hR, fejerTri_eq R hN] at hh
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  have hDr : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  apply (div_le_iff₀ hDr).mpr
  apply (mul_le_mul_iff_of_pos_left (show 0 < (N:ℝ)^2 * D by positivity)).mp
  convert hh using 1 <;> field_simp

private def fejerRestrict {α : Type} (f : ℕ → α → ℝ) (m : ℕ) (hm : 0 < m)
    (i : ℕ) (z : α × Fin m) : ℝ :=
  if z.2 = (⟨i % m, Nat.mod_lt i hm⟩ : Fin m) then f i z.1 else 0

private lemma fejerRestrict_period {α : Type} (f : ℕ → α → ℝ) {D m : ℕ}
    (hm : 0 < m) (hd : m ∣ D) (hf : Function.Periodic f D) :
    Function.Periodic (fejerRestrict f m hm) D := by
  intro i
  funext z
  have he : (i+D) % m = i % m := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
  simp only [fejerRestrict, Fin.ext_iff, he, hf i]

private lemma fejerRestrict_corr {α : Type} [Fintype α] (f : ℕ → α → ℝ)
    (R : ℕ → ℝ) (hR : ∀ i j : ℕ, (∑ a, f i a * f (i+j) a) = R j) (m : ℕ) (hm : 0 < m)
    (i j : ℕ) :
    (∑ z, fejerRestrict f m hm i z * fejerRestrict f m hm (i+j) z) =
      if m ∣ j then R j else 0 := by
  rw [Fintype.sum_prod_type]
  let u : Fin m := ⟨i % m, Nat.mod_lt i hm⟩
  let v : Fin m := ⟨(i+j) % m, Nat.mod_lt _ hm⟩
  change (∑ a : α, ∑ r : Fin m, (if r=u then f i a else 0) *
    (if r=v then f (i+j) a else 0)) = if m ∣ j then R j else 0
  have he : u = v ↔ m ∣ j := by
    constructor
    · intro e
      have he' : i ≡ i+j [MOD m] := congrArg Fin.val e
      have hz : i+0 ≡ i+j [MOD m] := by simpa only [Nat.add_zero] using he'
      have he'' : j % m = 0 % m := (Nat.ModEq.add_left_cancel' i hz).symm
      exact Nat.dvd_of_mod_eq_zero (he''.trans (Nat.zero_mod m))
    · intro h
      apply Fin.ext
      change i % m = (i+j) % m
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h, Nat.add_zero, Nat.mod_mod]
  by_cases hj : m ∣ j
  · rw [ite_eq_left hj, ← hR i j]
    apply Finset.sum_congr rfl
    intro a _
    rw [← he.mpr hj]
    simp_rw [show ∀ r : Fin m, ((if r=u then f i a else 0) *
        (if r=u then f (i+j) a else 0)) =
        (if r=u then f i a * f (i+j) a else 0) by
      intro r
      by_cases hr : r = u <;> simp [hr]]
    simp
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r = u
    · subst r
      simp [mt he.mp hj]
    · simp [hr]

private lemma fejer_mask_late (R : ℕ → ℝ) {m N : ℕ} (hmN : N ≤ m) :
    (∑ i ∈ Ico 1 N, ((N:ℝ) - i) * (if m ∣ i then R i else 0)) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hh := Finset.mem_Ico.mp hi
  have hn : ¬ m ∣ i := by
    intro h
    exact (not_le_of_gt (hh.2.trans_le hmN)) (Nat.le_of_dvd (by omega) h)
  simp [hn]

private lemma fejer_one {α : Type} [Fintype α] (f : ℕ → α → ℝ)
    (R : ℕ → ℝ) (D T m : ℕ) (hD : 0 < D) (hT : 0 < T)
    (hf : Function.Periodic f D) (hR : ∀ i j : ℕ, (∑ a, f i a * f (i+j) a) = R j)
    (hm : m ∣ D) :
    (∑ i ∈ range D, (if m ∣ i then R i else 0)) / D ≤
      R 0 / max (T:ℝ) (m:ℝ) +
      (2 / ((T:ℝ)^2)) * ∑ i ∈ Ico 1 T, ((T:ℝ)-i) * (if m ∣ i then R i else 0) := by
  have hmp : 0 < m := Nat.pos_of_dvd_of_pos hm hD
  let g := fejerRestrict f m hmp
  let r (i : ℕ) : ℝ := if m ∣ i then R i else 0
  have hg := fejerRestrict_period f hmp hm hf
  have hr := fejerRestrict_corr f R hR m hmp
  by_cases hmt : m ≤ T
  · rw [max_eq_left (show (m:ℝ) ≤ T by exact_mod_cast hmt)]
    simpa only [r, dvd_zero, ite_true] using fejer_core g r D T hD hT hg hr
  · have htm : T ≤ m := by omega
    rw [max_eq_right (show (T:ℝ) ≤ m by exact_mod_cast htm),
      fejer_mask_late R htm, mul_zero, add_zero]
    have hs := fejer_core g r D m hD hmp hg hr
    simpa only [r, dvd_zero, ite_true, fejer_mask_late R (le_refl m), mul_zero, add_zero] using hs

private lemma fejer_swap (I S : Finset ℕ) (w c : ℕ → ℝ) :
    (∑ i ∈ I, w i * ∑ m ∈ S.filter (fun m => m ∣ i), c m) =
      ∑ m ∈ S, c m * ∑ i ∈ I, (if m ∣ i then w i else 0) := by
  simp_rw [Finset.sum_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by
    by_cases h : m ∣ i <;> simp [h, mul_comm]

private lemma fejer_inv_sq {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => (x^2)⁻¹) (Ioi t) volume ∧
      (∫ x in Ioi t, (x^2)⁻¹) = t⁻¹ := by
  have hd : ∀ x ∈ Ici t, HasDerivAt (fun x : ℝ => -x⁻¹) ((x^2)⁻¹) x := by
    intro x hx
    have hn : x ≠ 0 := ne_of_gt (ht.trans_le hx)
    have h' := ((hasDerivAt_id x).inv hn).neg
    convert h' using 1
    · rfl
    · simp only [id_eq, neg_div, neg_neg, one_div]
  have hp : ∀ x ∈ Ioi t, (0:ℝ) ≤ (x^2)⁻¹ := by
    intro x _
    positivity
  have hl : Tendsto (fun x : ℝ => -x⁻¹) atTop (nhds 0) := by
    simpa only [neg_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl,
    by simpa only [zero_sub, neg_neg] using integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl⟩

private lemma fejer_log_inv_sq {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun x : ℝ => Real.log x * (x^2)⁻¹) (Ioi t) volume ∧
      (∫ x in Ioi t, Real.log x * (x^2)⁻¹) = (1+Real.log t) / t := by
  have hd : ∀ x ∈ Ici t, HasDerivAt (fun x : ℝ => -((Real.log x + 1) / x))
      (Real.log x * (x^2)⁻¹) x := by
    intro x hx
    have hn : x ≠ 0 := ne_of_gt (zero_lt_one.trans_le (ht.trans hx))
    have h' := (((Real.hasDerivAt_log hn).add_const 1).div (hasDerivAt_id x) hn).neg
    have he : -((x⁻¹ * x - (Real.log x + 1) * 1) / x ^ 2) =
        Real.log x * (x^2)⁻¹ := by field_simp; ring
    convert h' using 1
    · rfl
    · simpa only [id_eq] using he.symm
  have hp : ∀ x ∈ Ioi t, (0:ℝ) ≤ Real.log x * (x^2)⁻¹ := by
    intro x hx
    exact mul_nonneg (Real.log_nonneg (ht.trans hx.le)) (by positivity)
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hl : Tendsto (fun x : ℝ => -((Real.log x + 1) / x)) atTop (nhds 0) := by
    simpa only [add_div, one_div, add_zero, neg_zero] using
      (hlog.add (tendsto_inv_atTop_zero (𝕜 := ℝ))).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hl]
  ring

private lemma fejer_tail (S : Finset ℕ) (c : ℕ → ℝ) (t K : ℝ)
    (ht : 1 ≤ t) (hc : ∀ m ∈ S, 0 ≤ c m)
    (hcum : ∀ x : ℝ, t ≤ x → (∑ m ∈ S.filter (fun m : ℕ => (m:ℝ) ≤ x), c m) ≤
      K * Real.log x) :
    (∑ m ∈ S, c m / max t (m:ℝ)) ≤ K * (1+Real.log t) / t := by
  classical
  let q (m : ℕ) := (Ioi (m:ℝ)).indicator (fun x : ℝ => c m * (x^2)⁻¹)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hi (m : ℕ) : IntegrableOn (q m) (Ioi t) volume :=
    ((fejer_inv_sq ht').1.const_mul (c m)).indicator measurableSet_Ioi
  have he (m : ℕ) : (∫ x in Ioi t, q m x) = c m / max t (m:ℝ) := by
    unfold q
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    have hs : Ioi (m:ℝ) ∩ Ioi t = Ioi (max t (m:ℝ)) := by
      ext x
      simp [max_lt_iff, and_comm]
    rw [hs, integral_const_mul, (fejer_inv_sq (ht'.trans_le (le_max_left _ _))).2, div_eq_mul_inv]
  have hInt : IntegrableOn (fun x : ℝ => ∑ m ∈ S, q m x) (Ioi t) volume :=
    integrable_finsetSum S (fun m _ => hi m)
  have hmono := setIntegral_mono_on hInt ((fejer_log_inv_sq ht).1.const_mul K) measurableSet_Ioi
    (fun x hx => show (∑ m ∈ S, q m x) ≤ K * (Real.log x * (x^2)⁻¹) from by
      have heq : (∑ m ∈ S, q m x) = (∑ m ∈ S.filter (fun m : ℕ => (m:ℝ) < x), c m) * (x^2)⁻¹ := by
        rw [Finset.sum_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro m _
        by_cases h : (m:ℝ) < x <;> simp [q, h]
      have hbound : (∑ m ∈ S.filter (fun m : ℕ => (m:ℝ) < x), c m) ≤ K * Real.log x := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun m hm _ => hc m
          (Finset.mem_filter.mp hm).1)).trans (hcum x hx.le)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.le⟩
      rw [heq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hbound (by positivity))
  rw [integral_finsetSum S (fun m _ => hi m), integral_const_mul, (fejer_log_inv_sq ht).2] at hmono
  simpa only [he, mul_div_assoc] using hmono

/-- Shift-averaged squares bound a periodic correlation tested against nonnegative
divisor weights, with a finite-window Fejér sum and a cumulative-weight tail. -/
theorem fejer {α : Type} [Fintype α] (f : ℕ → α → ℝ) (R c : ℕ → ℝ) (S : Finset ℕ)
    (D T : ℕ) (K : ℝ) (hK : 0 ≤ K) (hD : 0 < D) (hT : 4096 ≤ T)
    (hf : Function.Periodic f D)
    (hR : ∀ i j : ℕ, (∑ a, f i a * f (i+j) a) = R j)
    (hc : ∀ m ∈ S, 0 ≤ c m) (hm : ∀ m ∈ S, m ∣ D)
    (hcum : ∀ x : ℝ, 4096 ≤ x →
      (∑ m ∈ S.filter (fun m : ℕ => (m:ℝ) ≤ x), c m) ≤ K * Real.log x) :
    (∑ i ∈ range D, R i * (∑ m ∈ S.filter (fun m => m ∣ i), c m)) / D ≤
      R 0 * K * (1 + Real.log T) / T +
      (2 / ((T:ℝ)^2)) * ∑ i ∈ Ico 1 T, ((T:ℝ) - i) * R i *
        (∑ m ∈ S.filter (fun m => m ∣ i), c m) := by
  classical
  have hTr : (4096:ℝ) ≤ T := by exact_mod_cast hT
  have hT' : (1:ℝ) ≤ T := (by norm_num : (1:ℝ) ≤ 4096).trans hTr
  have hpT : 0 < T := by omega
  have hR0 : 0 ≤ R 0 := by
    rw [← hR 0 0]
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg (f 0 a)
  have htail := fejer_tail S c T K hT' hc (fun x hx => hcum x (hTr.trans hx))
  have hu := Finset.sum_le_sum (s := S) (fun m hmS =>
    mul_le_mul_of_nonneg_left (fejer_one f R D T m hD hpT hf hR (hm m hmS)) (hc m hmS))
  have hleft :
      (∑ i ∈ range D, R i * (∑ m ∈ S.filter (fun m => m ∣ i), c m)) / D =
      ∑ m ∈ S, c m * ((∑ i ∈ range D, (if m ∣ i then R i else 0)) / D) := by
    rw [fejer_swap, Finset.sum_div]
    simp_rw [mul_div_assoc]
  have hright :
      (∑ m ∈ S, c m * (R 0 / max (T:ℝ) (m:ℝ) +
        (2 / ((T:ℝ)^2)) * ∑ i ∈ Ico 1 T, ((T:ℝ) - i) * (if m ∣ i then R i else 0))) =
      R 0 * (∑ m ∈ S, c m / max (T:ℝ) (m:ℝ)) +
        (2 / ((T:ℝ)^2)) * (∑ i ∈ Ico 1 T, ((T:ℝ) - i) * R i *
          (∑ m ∈ S.filter (fun m => m ∣ i), c m)) := by
    have he (m : ℕ) :
        c m * (R 0 / max (T:ℝ) (m:ℝ) +
          (2 / ((T:ℝ)^2)) * ∑ i ∈ Ico 1 T, ((T:ℝ) - i) * (if m ∣ i then R i else 0)) =
        R 0 * (c m / max (T:ℝ) (m:ℝ)) +
          (2 / ((T:ℝ)^2)) *
            (c m * ∑ i ∈ Ico 1 T, ((T:ℝ) - i) * (if m ∣ i then R i else 0)) := by
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [fejer_swap]
    congr 2
    exact Finset.sum_congr rfl fun m _ => by
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h : m ∣ i <;> simp [h]
  rw [hleft]
  refine hu.trans (hright.trans_le ?_)
  have _hK := hK
  apply add_le_add_left
  simpa only [mul_div_assoc, ← mul_assoc] using mul_le_mul_of_nonneg_left htail hR0

end LA1
end

section
namespace LA1

open Finset

def blocks : Finset ℕ := {1365,11,17,19,23,29}

def prior (b : ℕ) : ℕ :=
  if b=1365 then 1 else if b=11 then 12 else if b=17 then 60
  else if b=19 then 120 else if b=23 then 360 else 3960

def span (b : ℕ) : ℕ :=
  if b=1365 then 12 else if b=11 then 5 else if b=17 then 2
  else if b=19 then 3 else if b=23 then 11 else 7

def RowLaw (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ b ∈ blocks, ∀ x : ℕ, x < b →
    (∑ i ∈ Finset.range (span b), w b ((x*2^(prior b*i)) % b)) / (span b:ℝ) =
      if x.Coprime b then (b:ℝ)/b.totient else 0

theorem blocks_pair : (blocks : Set ℕ).Pairwise Nat.Coprime := by
  have h : ∀ b ∈ blocks, ∀ c ∈ blocks, b ≠ c → Nat.Coprime b c := by decide
  exact fun _ hb _ hc hne => h _ hb _ hc hne

theorem blocks_prod : (∏ b ∈ blocks, b) = 3234846615 := by
  norm_num [blocks]

private def bOrder (b : ℕ) : ℕ :=
  if b=1365 then 12 else if b=11 then 10 else if b=17 then 8
  else if b=19 then 18 else if b=23 then 11 else 28

private lemma bFacts : ∀ b ∈ blocks, 0 < b ∧ 0 < span b ∧ Odd b ∧
    2^(bOrder b) ≡ 1 [MOD b] ∧ bOrder b ∣ 27720 := by
  have h : ∀ b ∈ blocks, 0 < b ∧ 0 < span b ∧ b % 2=1 ∧
      2^(bOrder b) % b = 1 % b ∧ bOrder b ∣ 27720 := by decide
  simp only [Nat.odd_iff]
  exact h

private lemma bPerm (D : ℕ) (hD : 0 < D) (a : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range D, f ((i+a) % D)) = ∑ i ∈ range D, f i := by
  let g := fun i : ℕ => (i+a) % D
  have hinj : Set.InjOn g ↑(range D) := by
    intro i hi j hj he
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' a he)
      (mem_range.mp hi) (mem_range.mp hj)
  have he : (range D).image g = range D := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨y, _, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.mod_lt _ hD)
    · rw [card_image_of_injOn hinj]
  change (∑ i ∈ range D, f (g i)) = _
  rw [← sum_image hinj, he]

private lemma bReduce {b : ℕ} (hb : b ∈ blocks) (x i : ℕ) :
    (x*2^(i % bOrder b)) % b = (x*2^i) % b := by
  have hp := (bFacts b hb).2.2.2.1
  have h := (hp.pow (i/bOrder b)).mul_left (2^(i % bOrder b))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at h
  exact (h.symm.mul_left x)

private lemma bShift {b D : ℕ} (hb : b ∈ blocks) (hd : 27720 ∣ D) (x i a : ℕ) :
    (x*2^((i+a) % D)) % b = (x*2^(i+a)) % b := by
  rw [← bReduce hb x ((i+a) % D),Nat.mod_mod_of_dvd _ (dvd_trans (bFacts b hb).2.2.2.2 hd),
    bReduce hb x (i+a)]

private lemma bFix {b D : ℕ} (hb : b ∈ blocks) (hd : 27720 ∣ D)
    (x i a : ℕ) (ha : bOrder b ∣ a) :
    (x*2^((i+a) % D)) % b = (x*2^i) % b := by
  rw [bShift hb hd, ← bReduce hb x (i+a), Nat.add_mod, Nat.mod_eq_zero_of_dvd ha,
    Nat.add_zero, Nat.mod_mod, bReduce hb x i]

private lemma row_shift (w : ℕ → ℕ → ℝ) (hw : RowLaw w) {b D : ℕ}
    (hb : b ∈ blocks) (hd : 27720 ∣ D) (x i : ℕ) :
    (∑ j ∈ range (span b), w b ((x*2^((i+prior b*j) % D)) % b)) =
      (if x.Coprime b then (b:ℝ)/b.totient else 0)*(span b:ℝ) := by
  obtain ⟨hp,hsp,ho,_,_⟩ := bFacts b hb
  have hc : ((x*2^i) % b).Coprime b ↔ x.Coprime b := by
    change Nat.gcd ((x*2^i) % b) b = 1 ↔ _
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    change (x*2^i).Coprime b ↔ _
    rw [Nat.coprime_mul_iff_left, and_iff_left (ho.coprime_two_left.pow_left i)]
  have h := hw b hb _ (Nat.mod_lt (x*2^i) hp)
  rw [if_congr hc rfl rfl, div_eq_iff (by positivity : (span b:ℝ) ≠ 0)] at h
  rw [← h]
  apply sum_congr rfl
  intro j _
  rw [bShift hb hd, pow_add, ← mul_assoc, Nat.mod_mul_mod]

private noncomputable def rowMass (x b : ℕ) : ℝ :=
  if x.Coprime b then (b:ℝ)/b.totient else 0

private def NormAt (w : ℕ → ℕ → ℝ) (D x : ℕ) (S : Finset ℕ) : Prop :=
  (∑ i ∈ range D, ∏ b ∈ S, w b ((x*2^i) % b)) / D = ∏ b ∈ S, rowMass x b

private lemma step_norm (w : ℕ → ℕ → ℝ) (hw : RowLaw w) (D : ℕ) (hD : 0 < D)
    (hd : 27720 ∣ D) (x : ℕ) {b : ℕ} {S : Finset ℕ}
    (hb : b ∈ blocks) (hn : b ∉ S) (hs : S ⊆ blocks)
    (he : ∀ t ∈ S, bOrder t ∣ prior b)
    (hprev : NormAt w D x S) :
    NormAt w D x (insert b S) := by
  let G := fun i : ℕ => ∏ t ∈ S, w t ((x*2^i) % t)
  let F := fun i : ℕ => w b ((x*2^i) % b) * G i
  have hG (i j : ℕ) : G ((i+prior b*j) % D) = G i := by
    apply prod_congr rfl
    intro t ht
    rw [bFix (hs ht) hd x i (prior b*j) (dvd_mul_of_dvd_left (he t ht) j)]
  have hF (i : ℕ) :
      (∑ j ∈ range (span b), F ((i+prior b*j) % D)) =
        rowMass x b * (span b:ℝ) * G i := by
    unfold F rowMass
    simp_rw [hG]
    rw [← sum_mul, row_shift w hw hb hd x i]
  have ht : (span b:ℝ) * (∑ i ∈ range D, F i) =
      rowMass x b * (span b:ℝ) * ∑ i ∈ range D, G i := by
    calc
      _ = ∑ j ∈ range (span b), ∑ i ∈ range D, F ((i+prior b*j) % D) := by
        simp_rw [bPerm D hD _ F]
        rw [sum_const,card_range,nsmul_eq_mul]
      _ = _ := by rw [sum_comm,mul_sum];exact sum_congr rfl (fun i _ => hF i)
  have hsp : (0:ℝ) < span b := by exact_mod_cast (bFacts b hb).2.1
  have heq : (∑ i ∈ range D, F i) = rowMass x b * ∑ i ∈ range D, G i := by
    apply mul_left_cancel₀ hsp.ne'
    rw [ht,mul_comm (rowMass x b),mul_assoc]
  unfold NormAt
  simp_rw [prod_insert hn]
  change (∑ i ∈ range D, F i) / D = rowMass x b * ∏ t ∈ S, rowMass x t
  rw [heq,mul_div_assoc]
  exact congrArg (fun s => rowMass x b * s) hprev

theorem block_norm (w : ℕ → ℕ → ℝ) (hw : RowLaw w) (D : ℕ) (hD : 0 < D)
    (hd : 27720 ∣ D) (x : ℕ) :
    (∑ i ∈ Finset.range D, ∏ b ∈ blocks, w b ((x*2^i) % b)) / D =
      ∏ b ∈ blocks, if x.Coprime b then (b:ℝ)/b.totient else 0 := by
  change NormAt w D x blocks
  rw [show blocks = ({29,23,19,17,11,1365} : Finset ℕ) by decide]
  refine step_norm w hw D hD hd x (by decide) (by decide) (by decide) (by decide) ?_
  refine step_norm w hw D hD hd x (by decide) (by decide) (by decide) (by decide) ?_
  refine step_norm w hw D hD hd x (by decide) (by decide) (by decide) (by decide) ?_
  refine step_norm w hw D hD hd x (by decide) (by decide) (by decide) (by decide) ?_
  refine step_norm w hw D hD hd x (by decide) (by decide) (by decide) (by decide) ?_
  rw [show ({1365} : Finset ℕ) = insert 1365 ∅ by rfl]
  refine step_norm w hw D hD hd x (by decide) (by decide) (by decide) (by decide) ?_
  simp [NormAt,show (D:ℝ) ≠ 0 by exact_mod_cast hD.ne']

end LA1
end

section
namespace LA1

open scoped BigOperators
open Finset

noncomputable def joint (w : ℕ → ℕ → ℝ) (P : Finset ℕ) (x : ℕ) : ℝ :=
  (∏ b ∈ blocks, w b (x % b)) * (∏ p ∈ P, regular p (x % p))

noncomputable def response (w : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ b ∈ blocks, corr (w b) b i

private lemma bridge_pos : ∀ b ∈ blocks, 0 < b := by decide

private lemma bridge_cross {p b : ℕ} (hp : p.Prime) (hgt : 29 < p) (hb : b ∈ blocks) :
    p.Coprime b := by
  have hbdiv : b ∣ 3234846615 := by
    rw [← blocks_prod]
    exact Finset.dvd_prod_of_mem id hb
  have hs (t : ℕ) (h0 : 0 < t) (ht : t ≤ 29) : p.Coprime t := by
    refine hp.coprime_iff_not_dvd.mpr (fun h => ?_)
    exact (Nat.not_le.mpr (lt_of_le_of_lt ht hgt)) (Nat.le_of_dvd h0 h)
  refine Nat.Coprime.coprime_dvd_right hbdiv ?_
  rw [show (3234846615:ℕ) = 3*(5*(7*(11*(13*(17*(19*(23*29))))))) by decide]
  repeat first
    | apply Nat.Coprime.mul_right
    | exact hs _ (by decide) (by decide)

private lemma bridge_block_nonneg (w : ℕ → ℕ → ℝ) (hw : ∀ b x, 0 ≤ w b x) (i : ℕ) :
    0 ≤ response w i := by
  unfold response
  apply Finset.prod_nonneg
  intro b _
  unfold corr
  exact div_nonneg (Finset.sum_nonneg (fun y _ => mul_nonneg (hw b _) (hw b _))) (Nat.cast_nonneg b)

private lemma bridge_joint_corr (w : ℕ → ℕ → ℝ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 29 < p) (Q : ℕ) (hQ : 0 < Q)
    (hd : (∏ b ∈ blocks, b) * (∏ p ∈ P, p) ∣ Q) (i : ℕ) :
    corr (joint w P) Q i = response w i * ∏ p ∈ P, corr (regular p) p i := by
  classical
  have hdis : Disjoint blocks P := Finset.disjoint_left.mpr (fun p hb hpP => by
    have hc := (Nat.coprime_self p).1 (bridge_cross (hp p hpP).1 (hp p hpP).2 hb)
    have hg := (hp p hpP).2
    omega)
  have hpair : (↑(blocks ∪ P) : Set ℕ).Pairwise Nat.Coprime := by
    intro a ha b hb hne
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact blocks_pair ha hb hne
    · exact (bridge_cross (hp b hb).1 (hp b hb).2 ha).symm
    · exact bridge_cross (hp a ha).1 (hp a ha).2 hb
    · exact (Nat.coprime_primes (hp a ha).1 (hp b hb).1).2 hne
  have hpos : ∀ b ∈ blocks ∪ P, 0 < b := by
    intro b hb
    obtain hb | hb := mem_union.mp hb
    · exact bridge_pos b hb
    · exact (hp b hb).1.pos
  let z (b x : ℕ) : ℝ := if b ∈ blocks then w b x else regular b x
  have hzb (b : ℕ) (hb : b ∈ blocks) : z b = w b := by
    funext x
    simp [z, hb]
  have hzp (p : ℕ) (hpP : p ∈ P) : z p = regular p := by
    have hnb : p ∉ blocks := fun h => Finset.disjoint_left.mp hdis h hpP
    funext x
    simp [z, hnb]
  have hz : joint w P = fun x => ∏ b ∈ blocks ∪ P, z b (x % b) := by
    funext x
    rw [joint, prod_union hdis]
    apply congrArg₂ (fun a b : ℝ => a*b)
    · exact Finset.prod_congr rfl (fun b hb => by rw [hzb b hb])
    · exact Finset.prod_congr rfl (fun p hpP => by rw [hzp p hpP])
  have hu : (∏ b ∈ blocks ∪ P, b) ∣ Q := by
    rw [prod_union hdis]
    exact hd
  rw [hz, corr_prod _ hpos hpair Q hQ hu z, prod_union hdis]
  unfold response
  apply congrArg₂ (fun a b : ℝ => a*b)
  · exact Finset.prod_congr rfl (fun b hb => by rw [hzb b hb])
  · exact Finset.prod_congr rfl (fun p hpP => by rw [hzp p hpP])

theorem bridge (w : ℕ → ℕ → ℝ) (hw : ∀ b x, 0 ≤ w b x)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 29 < p)
    (Q D : ℕ) (hQ : 0 < Q) (ho : Odd Q) (hD : 0 < D) (hpow : 2^D % Q = 1)
    (hd : (∏ b ∈ blocks, b) * (∏ p ∈ P, p) ∣ Q)
    (hnum : response w 0 * (1 + Real.log 4096) / 4096 + (2 / ((4096:ℝ)^2)) *
      (∑ i ∈ Finset.Ico (1:ℕ) 4096, (4096 - (i:ℝ)) * response w i *
        (∏ p ∈ P.filter (fun p => p ∣ 2^i - 1), ((p:ℝ)-1)/((p:ℝ)-2))) ≤ 1053/1000) :
    (∑ y ∈ Finset.range Q, (rho (joint w P) Q D y)^2)/Q ≤ 1053/1000 := by
  have hdb : (∏ b ∈ blocks, b) ∣ Q := dvd_trans (dvd_mul_right _ _) hd
  have hdp : (∏ p ∈ P, p) ∣ Q := dvd_trans (dvd_mul_left _ _) hd
  have hdP (p : ℕ) (hpP : p ∈ P) : p ∣ 2^D-1 := by
    have hdQ : p ∣ Q := dvd_trans (Finset.dvd_prod_of_mem id hpP) hdp
    have hm : ((2^D) % p) = 1 % p := by
      rw [← Nat.mod_mod_of_dvd _ hdQ, hpow]
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hm.symm
  obtain ⟨S,c,hc,hm,hs,hprod⟩ := expand_orders P hp D hD hdP
  let Bfun (x : ℕ) : ℝ := ∏ b ∈ blocks, w b (x % b)
  obtain ⟨f,hf,hR⟩ := realize Bfun Q D hQ ho hD hpow
  have hR' (i j : ℕ) : (∑ a, f i a * f (i+j) a) = response w j :=
    (hR i j).trans (corr_prod blocks bridge_pos blocks_pair Q hQ hdb w j)
  have hfej := fejer f (response w) c S D 4096 1 (by norm_num) hD le_rfl hf hR' hc hm
    (fun x hx => by simpa only [one_mul] using hs x hx)
  simp only [mul_one, Nat.cast_ofNat] at hfej
  simp_rw [← hprod] at hfej
  have hsmall (i : ℕ) : corr (joint w P) Q i ≤
      response w i * (∏ p ∈ P.filter (fun p => p ∣ 2^i - 1), ((p:ℝ)-1)/((p:ℝ)-2)) := by
    rw [bridge_joint_corr w P hp Q hQ hd i]
    exact mul_le_mul_of_nonneg_left (regular_corr P hp i) (bridge_block_nonneg w hw i)
  have hsum := Finset.sum_le_sum (s := range D) (fun i _ => hsmall i)
  rw [moment (joint w P) Q D hQ ho hD hpow]
  exact (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg D)).trans (hfej.trans hnum)

end LA1
end
