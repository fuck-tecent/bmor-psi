import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.Vaughan

/- 
SPDX-License-Identifier: Apache-2.0
Adapted from gfhdhytghd and contributors, Goldbach-Proofs
PortWangRefinedExcludedSemiprimeUpper/Order.lean at 685f375c964fea0d1fdcc0638ef9dc3d42e0d15b.
The factor exponent is 717/1000. The dyadic sides now run from
0.415 through 0.585 to include the enlarged strip.
-/

/- SquareTail -/
section

/-! A proper prime power contains a square whose root has cube at least
the prime power. Count multiples of each such square by a telescoping sum. -/

open Finset Filter BB.Blocks
open scoped Classical
noncomputable section
namespace Wedge717

private def cutoff (H : ℕ) : ℕ := ⌊(H:ℝ)^(0.008:ℝ)⌋₊

private theorem large_square {H n : ℕ} (hH : 1 ≤ H) (hn : n ∈ exceptional H) :
    ∃ t : ℕ, cutoff H < t ∧ t ≤ H ∧ t^2 ∣ n := by
  obtain ⟨hn',m,hm,hlo,hpp,hp⟩ := mem_filter.mp hn
  obtain ⟨hn0,hnH⟩ := mem_Ioc.mp hn'
  obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff m).mp hpp
  have hk2 : 2 ≤ k := by
    have hk1 : k ≠ 1 := by
      intro he
      rw [he,pow_one] at hp
      exact hp hp'
    omega
  let t := p^(k/2)
  have hsq : t^2 ∣ n := by
    rw [show t^2 = p^(k/2*2) from (pow_mul p (k/2) 2).symm]
    exact (pow_dvd_pow p (by omega : k/2*2 ≤ k)).trans hm
  have hc : p^k ≤ t^3 := by
    dsimp [t]
    rw [← pow_mul]
    exact pow_le_pow_right₀ hp'.one_le (by omega)
  refine ⟨t, ?_, (Nat.le_of_dvd hn0 ((dvd_pow_self t (by decide : 2 ≠ 0)).trans hsq)).trans hnH, hsq⟩
  rw [cutoff, Nat.floor_lt (by positivity)]
  have h0 : (H:ℝ)^bottom < ((p^k:ℕ):ℝ) :=
    (Nat.floor_lt (by positivity : 0 ≤ (H:ℝ)^bottom)).mp hlo
  have h1 : ((H:ℝ)^(0.008:ℝ))^3 ≤ (H:ℝ)^bottom := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH) (by norm_num [bottom])
  by_contra! he
  have h2 : ((p^k:ℕ):ℝ) ≤ (t:ℝ)^3 := by exact_mod_cast hc
  exact (h1.trans_lt h0).not_ge (h2.trans (pow_le_pow_left₀ (by positivity) he 3))

private def multiples (H i : ℕ) :=
  (Ioc 0 (H / (i+1)^2)).image fun j => (i+1)^2 * j

private theorem exceptional_cover {H : ℕ} (hH : 1 ≤ H) :
    exceptional H ⊆ (Ico (cutoff H) H).biUnion (multiples H) := by
  intro n hn
  obtain ⟨t,hlo,hhi,hd⟩ := large_square hH hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  obtain ⟨hn0,hnH⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  obtain ⟨j,hj⟩ := hd
  subst n
  refine mem_biUnion.mpr ⟨i,mem_Ico.mpr (by omega),mem_image.mpr ⟨j,mem_Ioc.mpr ⟨?_,?_⟩,rfl⟩⟩
  · exact Nat.pos_of_mul_pos_left hn0
  · exact (Nat.le_div_iff_mul_le (by positivity)).mpr ((mul_comm _ _).trans_le hnH)

private theorem multiples_bound (H i : ℕ) (hi : 0 < i) :
    ((multiples H i).card:ℝ) ≤ -((H:ℝ)/(i+1:ℕ)) - -((H:ℝ)/i) := by
  have hcard : (multiples H i).card ≤ H / (i+1)^2 :=
    card_image_le.trans_eq (by rw [Nat.card_Ioc, Nat.sub_zero])
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  calc
    _ ≤ ((H / (i+1)^2:ℕ):ℝ) := by exact_mod_cast hcard
    _ ≤ (H:ℝ) / (((i+1)^2:ℕ):ℝ) := Nat.cast_div_le
    _ ≤ _ := by
      push_cast
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) H]

private theorem card_bound {H : ℕ} (hH : 1 ≤ H) :
    ((exceptional H).card:ℝ) ≤ (H:ℝ)/cutoff H := by
  have h0 : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have h1 : 1 ≤ cutoff H := by
    exact Nat.le_floor (by simpa using Real.one_le_rpow h0 (by norm_num : (0:ℝ) ≤ 0.008))
  have h2 : cutoff H ≤ H := by
    apply Nat.floor_le_of_le
    simpa using Real.rpow_le_rpow_of_exponent_le h0 (by norm_num : (0.008:ℝ) ≤ 1)
  calc
    _ ≤ ((∑ i ∈ Ico (cutoff H) H, (multiples H i).card : ℕ):ℝ) := by
      exact_mod_cast (card_le_card (exceptional_cover hH)).trans card_biUnion_le
    _ = ∑ i ∈ Ico (cutoff H) H, ((multiples H i).card:ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ i ∈ Ico (cutoff H) H, (-((H:ℝ)/(i+1:ℕ)) - -((H:ℝ)/i)) :=
      sum_le_sum fun i hi => multiples_bound H i (h1.trans (mem_Ico.mp hi).1)
    _ = -((H:ℝ)/H) - -((H:ℝ)/cutoff H) := sum_Ico_sub (fun i => -((H:ℝ)/(i:ℕ))) h2
    _ ≤ _ := by linarith only [show 0 ≤ (H:ℝ)/H by positivity]

theorem exceptional_small (p : ℕ) :
    ∀ᶠ k : ℕ in atTop, ((exceptional (2^k)).card : ℝ) ≤ Wang2.Pack.save (2^k) p := by
  have ht : Tendsto (fun k : ℕ => ((2^k:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  have hp : (0:ℝ) < 0.008 := by norm_num
  have hlog := (isLittleO_log_rpow_rpow_atTop (p:ℝ) hp).bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [ht.eventually hlog,(tendsto_rpow_atTop hp |>.comp ht).eventually_ge_atTop 2,
    ht.eventually (eventually_gt_atTop 1)] with k hk hk2 hk1
  let H := (2:ℕ)^k
  change (1:ℝ) < H at hk1
  change (2:ℝ) ≤ (H:ℝ)^(0.008:ℝ) at hk2
  change ‖Real.log H ^ (p:ℝ)‖ ≤ 1/2 * ‖(H:ℝ)^(0.008:ℝ)‖ at hk
  have hl := Real.log_pos hk1
  rw [Real.rpow_natCast,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at hk
  refine (card_bound (H:=H) (by dsimp [H]; exact one_le_pow₀ (by decide))).trans ?_
  unfold Wang2.Pack.save
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg H) (pow_pos hl p)
  unfold cutoff
  linarith only [hk,hk2,Nat.lt_floor_add_one ((H:ℝ)^(0.008:ℝ))]

end Wedge717
end

end

/- VaughanId -/
section

/-! Vaughan's identity with the cutoff applied separately to the two
long factors. The exceptional divisors are the only place where a prime
power can survive in the long von Mangoldt factor. -/
open Finset Goldbach.Dyadic2k.HighModulus BB.Blocks
open Wang2.Pack (Weight clean clean_apply clean_mul mul_item)
open ArithmeticFunction (vonMangoldt)
open scoped Classical
noncomputable section
namespace Wedge717

private lemma diff_eval {X Y : Weight} {n : ℕ} : (X - Y) n = X n - Y n := by
  simp [sub_eq_add_neg]

private lemma vaughan_clean (L : ℕ) (X Y : Weight) :
    clean L vonMangoldt =
      Y + clean L (basic .loga) * X - clean L (basic .plain) * (Y * X) +
      (clean L (basic .mob) - X) * (clean L (basic .plain) * (clean L vonMangoldt - Y)) := by
  have hz : clean L (basic .plain) * clean L (basic .mob) = 1 := by
    rw [← clean_mul, basic, basic, ArithmeticFunction.coe_zeta_mul_coe_moebius, clean_one]
  have hl : clean L (basic .plain) * clean L vonMangoldt = clean L (basic .loga) := by
    rw [← clean_mul, basic, basic, ArithmeticFunction.zeta_mul_vonMangoldt]
  rw [← hl]
  linear_combination (Y - clean L vonMangoldt) * hz

variable {H L n : ℕ}

private lemma theta_on_divisors (hn : n ∈ Ioc 0 H) (hgood : n ∉ exceptional H) {d : ℕ}
    (hd : d ∣ n) (hl : low H < d) :
    clean L BB.Count.thetaWeight d = clean L vonMangoldt d := by
  rw [clean_apply,clean_apply,BB.Count.theta_apply]
  by_cases hp : d.Prime
  · rw [ite_eq_left hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · have h0 : vonMangoldt d = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr
      (fun h => hgood (mem_filter.mpr ⟨hn,d,hd,hl,h,hp⟩))
    rw [ite_eq_right hp,h0]

private lemma long_replace (hn : n ∈ Ioc 0 H) (hgood : n ∉ exceptional H) (F : Weight) :
    ((clean L vonMangoldt - tiny H L vonMangoldt) * F) n = (tailTheta H L * F) n := by
  refine BB.Blocks.mul_congr fun d hd => ?_
  have hdp := Nat.pos_of_mem_divisors hd
  have hdd := Nat.dvd_of_mem_divisors hd
  have hle := (Nat.le_of_dvd (mem_Ioc.mp hn).1 hdd).trans (mem_Ioc.mp hn).2
  simp only [diff_eval,tiny,tailTheta,smooth,cut_apply,mem_Ioc]
  rcases lt_or_ge (low H) d with h|h
  · rw [ite_eq_right (by omega),ite_eq_left ⟨h,hle⟩,sub_zero,theta_on_divisors hn hgood hdd h]
  · rw [ite_eq_left ⟨hdp,h⟩,ite_eq_right (by omega),sub_self]

variable [R6Large H]

private lemma split_basic (hn : n ∈ Ioc 0 H) (i : Kind) (F : Weight) :
    (clean L (basic i) * F) n =
    (tiny H L (basic i) * F) n + (centralLeaf H L i * F) n + (big H L (basic i) * F) n := by
  rw [← add_apply,← add_apply,← add_mul,← add_mul]
  refine BB.Blocks.mul_congr fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hle := (Nat.le_of_dvd (mem_Ioc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans
    (mem_Ioc.mp hn).2
  have hcut : low H ≤ high H := Nat.floor_mono (r6_mono (H:=H)
    (show bottom ≤ BB.Blocks.top by norm_num [bottom,BB.Blocks.top]))
  simp only [tiny,centralLeaf,big,add_apply,smooth,cut_apply,mem_Ioc]
  split_ifs <;> first | omega | ring

omit [R6Large H] in
private lemma small_item {F : Weight} {x : ℕ} (hx : tiny H L F x ≠ 0) :
    (x:ℝ) ≤ (H:ℝ)^bottom :=
  (Nat.cast_le.mpr (mem_Ioc.mp (cut_mem hx).1).2).trans (Nat.floor_le (by positivity))

private lemma tiny_two (hn : (H:ℝ)^(0.415:ℝ) < n) (X Y : Weight) :
    (tiny H L X * tiny H L Y) n = 0 := by
  by_contra h
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item h
  refine hn.not_ge (le_trans ?_ (r6_mono (show bottom + bottom ≤ (0.415:ℝ) by norm_num [bottom])))
  rw [Nat.cast_mul, Real.rpow_add r6_pos]
  exact mul_le_mul (small_item hx) (small_item hy) (by positivity) (by positivity)

private lemma tiny_three (hn : (H:ℝ)^(0.415:ℝ) < n) (X Y Z : Weight) :
    (tiny H L X * (tiny H L Y * tiny H L Z)) n = 0 := by
  by_contra h
  obtain ⟨x,t,rfl,hx,ht⟩ := mul_item h
  obtain ⟨y,z,rfl,hy,hz⟩ := mul_item ht
  refine hn.not_ge (le_trans ?_ (r6_mono (show bottom + (bottom + bottom) ≤ (0.415:ℝ)
    by norm_num [bottom])))
  rw [Nat.cast_mul,Nat.cast_mul,Real.rpow_add r6_pos,Real.rpow_add r6_pos]
  exact mul_le_mul (small_item hx)
    (mul_le_mul (small_item hy) (small_item hz) (by positivity) (by positivity))
    (by positivity) (by positivity)

omit [R6Large H] in
private lemma wide_item {F : Weight} {x : ℕ} (hx : big H L F x ≠ 0) :
    (H:ℝ)^BB.Blocks.top < (x:ℝ) :=
  (Nat.floor_lt (by positivity)).mp (mem_Ioc.mp (cut_mem hx).1).1

private lemma wide_two (hn : (n:ℝ) ≤ (H:ℝ)^(0.585:ℝ)) (X F Y : Weight) :
    (big H L X * (F * big H L Y)) n = 0 := by
  by_contra h
  obtain ⟨x,t,rfl,hx,ht⟩ := mul_item h
  obtain ⟨z,y,rfl,hz,hy⟩ := mul_item ht
  have hz1 : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr fun e => hz (by simp [e])
  have hsmall : ((x * y : ℕ):ℝ) ≤ (H:ℝ)^(BB.Blocks.top + BB.Blocks.top) := by
    refine le_trans ?_ (hn.trans (r6_mono (by norm_num [BB.Blocks.top])))
    exact Nat.cast_le.mpr (Nat.mul_le_mul_left x (Nat.le_mul_of_pos_left y hz1))
  rw [Nat.cast_mul,Real.rpow_add r6_pos] at hsmall
  exact hsmall.not_gt (mul_lt_mul_of_pos_of_nonneg (wide_item hx).le (wide_item hy)
    (Real.rpow_pos_of_pos r6_pos _) (by positivity))

private lemma theta_split (hn : n ∈ Ioc 0 H) (F : Weight) :
    (tailTheta H L * F) n =
      (midTheta H L * F) n + (big H L BB.Count.thetaWeight * F) n := by
  rw [← add_apply,← add_mul]
  refine BB.Blocks.mul_congr fun d hd => ?_
  have hle := (Nat.le_of_dvd (mem_Ioc.mp hn).1 (Nat.dvd_of_mem_divisors hd)).trans
    (mem_Ioc.mp hn).2
  have hcut : low H ≤ high H := Nat.floor_mono (r6_mono (H:=H)
    (show bottom ≤ BB.Blocks.top by norm_num [bottom,BB.Blocks.top]))
  simp only [tailTheta,midTheta,big,add_apply,smooth,cut_apply,mem_Ioc]
  split_ifs <;> first | omega | ring

private lemma last_piece (hn : n ∈ Ioc 0 H) (hgood : n ∉ exceptional H)
    (hu : (n:ℝ) ≤ (H:ℝ)^(0.585:ℝ)) :
    ((clean L (basic .mob) - tiny H L (basic .mob)) *
      (clean L (basic .plain) * (clean L vonMangoldt - tiny H L vonMangoldt))) n =
    m3 H L n + m4 H L n := by
  have swap (X Y Z : Weight) : X * (Y * Z) = Z * (Y * X) := by ring
  rw [swap,long_replace hn hgood,swap,sub_mul,diff_eval,split_basic hn]
  rw [swap (big H L (basic .mob)),theta_split hn,wide_two hu]
  unfold m3 m4
  ring

theorem model_eq {H L a b n : ℕ} [R6Large H]
    (hl : (H:ℝ)^(0.415:ℝ) ≤ a) (hu : (b:ℝ) ≤ (H:ℝ)^(0.585:ℝ))
    (hn : n ∈ Finset.Ioc 0 H) (hgood : n ∉ exceptional H) :
    BB.Blocks.smooth L a b BB.Count.thetaWeight n = model H L a b n := by
  by_cases hi : n ∈ Ioc a b
  · have hlow : (H:ℝ)^(0.415:ℝ) < n := hl.trans_lt (Nat.cast_lt.mpr (mem_Ioc.mp hi).1)
    have htop : (n:ℝ) ≤ (H:ℝ)^(0.585:ℝ) := (Nat.cast_le.mpr (mem_Ioc.mp hi).2).trans hu
    have hlt : low H < n := (Nat.floor_lt (by positivity)).mpr
      ((r6_mono (show bottom ≤ (0.415:ℝ) by norm_num [bottom])).trans_lt hlow)
    have ht : tiny H L vonMangoldt n = 0 := by
      rw [tiny,smooth,cut_apply,ite_eq_right (fun h => hlt.not_ge (mem_Ioc.mp h).2)]
    simp only [smooth,model,add_apply,diff_eval,cut_apply,ite_eq_left hi]
    rw [theta_on_divisors hn hgood (dvd_refl n) hlt,
      vaughan_clean L (tiny H L (basic .mob)) (tiny H L vonMangoldt)]
    rw [add_apply,diff_eval,add_apply,ht,last_piece hn hgood htop,
      split_basic hn .loga,split_basic hn .plain,tiny_two hlow,tiny_three hlow]
    unfold m1 m2 w1 w2
    ring
  · simp [smooth,model,cut_apply,hi]

end Wedge717
end

end
