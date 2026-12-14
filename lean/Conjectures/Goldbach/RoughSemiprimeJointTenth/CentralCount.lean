import Conjectures.Goldbach.RoughSemiprimeJointTenth.ProductCount
import Conjectures.Goldbach.RoughSemiprimeJointTenth.PrimeMass

/-! The lower bound for primes with a rough reflection. -/

section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace JointTenth.Count
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks
open Layers (Certificate z total upperRate lowerRate)

open Dyadic2k.P3star (properPowerCover card_properPowerCover_le mem_properPowerCover)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_le_log
  vonMangoldt_apply_prime vonMangoldt_eq_zero_iff)

def thetaWeight := keep Nat.Prime vonMangoldt

lemma theta_apply (n : ℕ) :
    thetaWeight n = if n.Prime then Real.log n else 0 := by
  by_cases hp : n.Prime
  · simpa [thetaWeight,keep,hp] using vonMangoldt_apply_prime hp
  simp [thetaWeight,keep,hp]

theorem proper_card (a : ℕ) : ∀ᶠ k : ℕ in atTop,
    ((properPowerCover (2^k)).card:ℝ) ≤ save (2^k) a := by
  filter_upwards [casting.eventually (abl_eventually_logPower_mul_le_rpow (a+2)
    (C:=1) (by norm_num) (η:=1/2) (by norm_num)),logs.eventually_gt_atTop 0,
    Pack.k_log] with k ht hl hk
  let H := (2^k:ℕ)
  have hp : 0 < Real.log H := hl
  have hs : (H.sqrt:ℝ) ≤ Real.sqrt (H:ℝ) := by
    apply (sq_le_sq₀ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity),pow_two]
    exact_mod_cast Nat.sqrt_le H
  have hu : (Nat.log 2 H:ℝ) ≤ (Real.log H)^2 := by
    rw [show Nat.log 2 H = k from Nat.log_pow (by decide : 1 < (2:ℕ)) k]
    have : (k:ℝ)*4+1 ≤ (Real.log H)^2 := hk
    linarith
  have hr : (Real.log H)^(a+2) ≤ Real.sqrt (H:ℝ) := by
    simpa only [H,Real.sqrt_eq_rpow,one_mul] using ht
  refine (Nat.cast_le.mpr (card_properPowerCover_le H)).trans ?_
  rw [Nat.cast_mul,save]
  refine (mul_le_mul hs hu (by positivity) (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm ((Real.log H)^2),← pow_add]
  exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (Real.mul_self_sqrt (by positivity))

lemma tame_mangoldt (H : ℕ) : Tame H 1 0 vonMangoldt := by
  intro n hn
  obtain ⟨hp,hh⟩ := mem_Ioc.mp hn
  rw [abs_of_nonneg vonMangoldt_nonneg,pow_one,pow_zero,mul_one]
  exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast hh))

lemma proper_remove (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w : Weight, Ready k L J w →
      |probe H L w (clean L thetaWeight) - probe H L w (clean L vonMangoldt)| ≤ save H a := by
  filter_upwards [proper_card (thinPower a),logs.eventually_ge_atTop 16,dyadic.eventually r6_large]
    with k hc hl hh H L h w hw
  have : R6Large H := hh
  have hm := (tame_mangoldt H).increase (by linarith : 1 ≤ Real.log H)
    (by decide : 1 ≤ 7) (by decide : 0 ≤ 6)
  refine sparse h hw hl (((hm.kept _).kept _).kept _) ((hm.kept _).kept _) _ hc fun n hn he => ?_
  have hp : thetaWeight n = vonMangoldt n := by
    by_cases hnp : n.Prime
    · simp [thetaWeight,keep,hnp]
    have hh' : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr
      (fun hv => he (mem_properPowerCover ((mem_Ico.mp hn).2.le.trans h.high) hv hnp))
    simp [thetaWeight,keep,hnp,hh']
  simp only [core,cut_apply,clean_apply,hp]

theorem theta_saving (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) (J : ℕ) :
    Good J (fun _ L => clean L thetaWeight) := by
  intro a
  filter_upwards [proper_remove J (a+1),mangoldt_saving hgrh J (a+1),
    logs.eventually_ge_atTop 2] with k hu hv hl H L h w hw
  simpa only [sub_add_cancel] using (abs_add_le ..).trans
    ((add_le_add (hu L h w hw) (hv L h w hw)).trans (save_join hl a))

end JointTenth.Count

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace JointTenth.Count
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks
open Layers (Certificate z total upperRate lowerRate)

def pool (L : ℕ) := (Ioc (lo L) (hi L)).filter (fun n => n.Prime ∧ L.Coprime n)
def volume (L : ℕ) : ℝ := ∑ p ∈ pool L, Real.log p
def revenue (L : ℕ) (w : Weight) := ∑ p ∈ pool L, Real.log p * divisorSum w (L-p)

variable {k L J p d : ℕ} {x y w : Weight}

lemma mem_pool : p ∈ pool L ↔ (L < 3*p ∧ 3*p < 2*L) ∧ p.Prime ∧ L.Coprime p := by
  rw [pool,mem_filter,core_mem]

lemma pool_lt (hp : p ∈ pool L) : p < L := by have := (mem_pool.mp hp).1;omega

lemma pool_sum (s : Site k L) (d : ℕ) :
    hbCentered L d (core L (clean L thetaWeight)) =
      ∑ p ∈ pool L, Real.log p * hbKernel L d p := by
  have he : pool L ⊆ (Ico 1 L).filter Odd := by
    intro p hp
    obtain ⟨_,hh,hu⟩ := mem_pool.mp hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.pos,pool_lt hp⟩,
      Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp s.even) hu.symm)⟩
  have ht (n : ℕ) :
      core L (clean L thetaWeight) n = if n ∈ pool L then Real.log n else 0 := by
    simp only [core,cut_apply,clean_apply,theta_apply,pool,mem_filter]
    split_ifs <;> tauto
  have hf : ((Ico 1 L).filter Odd).filter (· ∈ pool L) = pool L := by
    ext n;rw [mem_filter,and_iff_right_iff_imp];exact fun h => he h
  simp only [hbCentered,ht,ite_mul,zero_mul,← sum_filter,hf]

lemma pool_unit [R6Large (2^k)] (s : Site k L) (hw : Scope k w)
    (hp : p ∈ pool L) (hd : w d ≠ 0) : p.Coprime d := by
  have hh := (mem_pool.mp hp)
  have hu := mem_Icc.mp (mem_filter.mp (hw d hd)).1
  have := overall s
  exact hh.2.1.coprime_iff_not_dvd.mpr (fun hv => by
    have := Nat.le_of_dvd hu.1 hv
    omega)

lemma pool_price [R6Large (2^k)] (s : Site k L) (hw : Scope k w) :
    probe (2^k) L w (clean L thetaWeight) = revenue L w - volume L * Price k w := by
  simp only [probe,action,assess,pool_sum s,mul_sum]
  rw [sum_comm,revenue,volume,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [← mul_sub,← kernel_reflection s hw (pool_lt hp) (fun d hd => pool_unit s hw hp hd),
    assess,mul_sum]
  exact sum_congr rfl fun d _ => by ring

lemma pool_three (H L : ℕ) (x y w F : Weight) :
    probe H L (x+(y-w)) F = probe H L x F + (probe H L y F - probe H L w F) := by
  simp only [probe,action,assess,add_apply,sub_apply,add_mul,sub_mul,
    sum_add_distrib,sum_sub_distrib]

end JointTenth.Count

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace JointTenth.Count
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks
open Layers (Certificate z total upperRate lowerRate)

variable {k L J p : ℕ} {x y w : Weight}

lemma strict_minfac (s : Site k L) (hp : p ∈ pool L)
    (hv : ∀ d ∈ primeSet z L, ¬d ∣ L-p) : L < (L-p).minFac^5 := by
  let q := (L-p).minFac
  have hi := (mem_pool.mp hp).1
  have hu := (Nat.coprime_self_sub_right (pool_lt hp).le).mpr (mem_pool.mp hp).2.2
  have hl := s.big
  have hq : q.Prime := Nat.minFac_prime (by omega : L-p ≠ 1)
  have hd : q ∣ L-p := Nat.minFac_dvd _
  have he := hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hd hu.symm)
  have ho := hq.odd_of_ne_two (fun h => he (h.symm ▸ even_iff_two_dvd.mp s.even))
  by_contra! hh
  have hr : (q:ℝ) ≤ (L:ℝ)^z := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (5:ℕ) ≠ 0 by decide),
      ← Real.rpow_mul_natCast (by positivity : 0 ≤ (L:ℝ))]
    norm_num [z]
    exact_mod_cast hh
  exact hv q (primeSet_mem.mpr ⟨hq,ho,he,hr⟩) hd

lemma central_indicator (s : Site k L) (hp : p ∈ pool L) :
    sieveSetIndicator (primeSet z L) (L-p) ≤ if p ∈ central L then (1:ℝ) else 0 := by
  obtain ⟨⟨h₁,h₂⟩,h₃,_⟩ := mem_pool.mp hp
  have := s.big
  unfold sieveSetIndicator
  split
  · rename_i he
    have hc : p ∈ central L := mem_filter.mpr ⟨mem_range.mpr (pool_lt hp),
      h₃,h₁,h₂,by omega,strict_minfac s hp he⟩
    simp [hc]
  split <;> norm_num

lemma revenue_le (s : Site k L) (hc : Certificate k L J x y w) :
    revenue L (x+(y-w)) ≤ ((central L).card:ℝ) * Real.log L := by
  have ha (p) (hp : p ∈ pool L) : Real.log p * divisorSum (x+(y-w) : Weight) (L-p) ≤
      if p ∈ central L then Real.log L else 0 := by
    have he := (hc.point _ (Nat.sub_pos_of_lt (pool_lt hp)).ne').1.trans (central_indicator s hp)
    refine (mul_le_mul_of_nonneg_left he (Real.log_natCast_nonneg p)).trans ?_
    split
    · rw [mul_one]
      exact Real.log_le_log (by exact_mod_cast (mem_pool.mp hp).2.1.pos)
        (Nat.cast_le.mpr (pool_lt hp).le)
    rw [mul_zero]
  refine (sum_le_sum ha).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
    (fun _ hv => (mem_filter.mp hv).2))) (Real.log_natCast_nonneg _)

lemma income [R6Large (2^k)] (s : Site k L) (hc : Certificate k L J x y w)
    {E : ℝ} (hx : |probe (2^k) L x (clean L thetaWeight)| ≤ E)
    (hy : |probe (2^k) L y (clean L thetaWeight)| ≤ E)
    (hw : |probe (2^k) L w (clean L thetaWeight)| ≤ E) :
    volume L * Price k (x+(y-w)) - 3*E ≤ ((central L).card:ℝ) * Real.log L := by
  have he := pool_price s (scope_three s hc)
  rw [pool_three] at he
  exact le_trans (by linarith only [he,(abs_le.mp hx).1,(abs_le.mp hy).1,(abs_le.mp hw).2])
    (revenue_le s hc)

end JointTenth.Count

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace JointTenth.Count
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks
open Layers (Certificate z total upperRate lowerRate)

open Real
variable {L p : ℕ}

def front (L : ℕ) := (L:ℝ)/3
def back (L : ℕ) := (666666/1000000)*(L:ℝ)

lemma front_close (h : Big L) : (999999/1000000)*log L ≤ log (front L) := by
  rw [front,log_div h.Xpos.ne' (by norm_num : (3:ℝ) ≠ 0)]
  linarith only [h.hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]

lemma pool_inclusion (h : Big L) :
    piSet (back L) ⊆ (pool L ∪ piSet (front L)) ∪ {L/2} := by
  intro p hp
  obtain ⟨ha,hp⟩ := mem_filter.mp hp
  have hb := ((Nat.cast_le (α:=ℝ) |>.mpr (mem_Icc.mp ha).2).trans
    (Nat.floor_le (show 0 ≤ back L by unfold back;positivity)))
  by_cases hx : (p:ℝ) ≤ front L
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hp.pos,Nat.le_floor hx⟩,hp⟩))
  have h₁ : L < 3*p := by
    unfold front at hx
    exact_mod_cast (by linarith : (L:ℝ) < 3*p)
  have h₂ : 3*p < 2*L := by
    unfold back at hb
    exact_mod_cast (by linarith [h.Xpos] : 3*(p:ℝ) < 2*L)
  by_cases hd : p ∣ L
  · obtain ⟨m,he⟩ := hd
    have hl : 1 < m := Nat.lt_of_mul_lt_mul_left (by rw [← he,mul_one];omega : p*1 < p*m)
    have hu : m < 3 := Nat.lt_of_mul_lt_mul_left (by rw [← he,mul_comm p 3];exact h₁ : p*m < p*3)
    rw [show m = 2 by omega] at he
    exact mem_union_right _ (mem_singleton.mpr (by omega))
  exact mem_union_left _ (mem_union_left _ (mem_pool.mpr
    ⟨⟨h₁,h₂⟩,hp,(hp.coprime_iff_not_dvd.mpr hd).symm⟩))

lemma pool_count (h : Big L) : ((piSet (back L)).card:ℝ) ≤
    (pool L).card + ((piSet (front L)).card:ℝ) + 1 := by
  have he := ((card_le_card (pool_inclusion h)).trans (card_union_le ..)).trans
    (Nat.add_le_add_right (card_union_le ..) _)
  rw [card_singleton] at he
  exact_mod_cast he

lemma pool_floor (h : Big L) :
    ((pool L).card:ℝ) * ((999999/1000000)*log L) ≤ volume L := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => (front_close h).trans (log_le_log
    (by have := h.Xpos;unfold front;positivity) ?_)
  have ht : (L:ℝ) < 3*p := by exact_mod_cast (mem_pool.mp hp).1.1
  unfold front
  linarith

lemma pool_num (h : Big L) (hx : Accurate (front L)) (hy : Accurate (back L))
    (hl : 1000000*log L ≤ L) :
    (33332/100000)*(L:ℝ) ≤ ((pool L).card:ℝ) * log L := by
  have h₁ := h.Lpos
  have h₂ : 0 < log (front L) := by linarith [front_close h]
  have h₃ : log (front L) ≤ log (back L) := by
    apply Real.log_le_log <;> unfold front <;> try unfold back
    all_goals linarith [h.Xpos]
  have h₄ : log (back L) ≤ log L := by
    apply Real.log_le_log <;> unfold back <;> linarith [h.Xpos]
  have hx' := hx.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by unfold front;positivity) (by positivity) (front_close h)) (by norm_num))
  have hy' := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by unfold back;positivity) (h₂.trans_le h₃) h₄)
    (by norm_num : 0 ≤ (999999:ℝ)/1000000)).trans hy.1
  have ha := (hy'.trans (pool_count h)).trans
    (add_le_add_left (add_le_add_right hx' _) _)
  unfold front back at ha
  field_simp at ha
  linarith only [ha,hl,h.Xpos]

theorem volume_eventually :
    ∀ᶠ L : ℕ in atTop, (3333/10000)*(L:ℝ) ≤ volume L := by
  have ht : Tendsto front atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const (by norm_num : (0:ℝ)<3)
  have hu : Tendsto back atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<666666/1000000)
  filter_upwards [big_eventually,ht.eventually accurate,hu.eventually accurate,
    tendsto_natCast_atTop_atTop.eventually (abl_eventually_logPower_mul_le_rpow 1
      (C:=1000000) (by norm_num) (η:=1) (by norm_num))] with L h hx hy hl
  have he := pool_num h hx hy (by simpa only [pow_one,Real.rpow_one] using hl)
  refine le_trans ?_ (pool_floor h)
  linarith only [he,h.Xpos]

end JointTenth.Count

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section
namespace JointTenth.Count
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks
open Layers (Certificate z total upperRate lowerRate)

def supply : ℝ := 14425/10000

variable {k L J : ℕ} {x y w : Weight}

lemma main_gain (h : Big L) (hc : Certificate k L J x y w)
    (hv : (3333/10000)*(L:ℝ) ≤ volume L) :
    (3333/10000)*lowerRate*base L ≤ volume L * Price k (x+(y-w)) := by
  have hb := base_pos universal_half (by exact_mod_cast h.one : 1 < L)
  have hh : lowerRate * base L ≤ (L:ℝ)*Price k (x+(y-w)) := hc.lower
  have hp : 0 < Price k (x+(y-w)) := pos_of_mul_pos_right
    ((mul_pos (by norm_num [lowerRate]) hb).trans_le hh) (by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 3333/10000)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv hp.le

lemma lower_cost (h : Big L) : 3*save L 2 ≤ 1/10000*base L := by
  have hs := sing_lower universal_half L
  have hl := h.Lpos
  have hv : 30000 ≤ sing L * Real.log L := by
    nlinarith only [mul_le_mul_of_nonneg_right hs hl.le,h.hl]
  rw [base,save]
  have := h.Xpos
  field_simp
  linarith

lemma divide_log (h : Big L)
    (hh : supply*base L ≤ ((central L).card:ℝ)*Real.log L) :
    supply*unitSize L (sing L) ≤ ((central L).card:ℝ) := by
  apply le_of_mul_le_mul_right _ h.Lpos
  refine le_trans (le_of_eq ?_) hh
  unfold base unitSize
  have := h.Lpos
  field_simp

lemma central_lower [R6Large (2^k)] (s : Site k L) (h : Big L)
    (hc : Certificate k L J x y w) (hv : (3333/10000)*(L:ℝ) ≤ volume L)
    (hs : ∀ f : Weight, Ready k L J f → |probe (2^k) L f (clean L thetaWeight)| ≤ save (2^k) 3) :
    supply*unitSize L (sing L) ≤ ((central L).card:ℝ) := by
  have ht (f : Weight) (hf : Ready k L J f) := (hs f hf).trans (scale_down s h 2)
  have he := income s hc (ht x hc.rx) (ht y hc.ry) (ht w hc.rw)
  have ha := main_gain h hc hv
  have hz := mul_le_mul_of_nonneg_right
    (by norm_num [supply,lowerRate] : supply ≤ (3333/10000)*lowerRate-1/10000)
    (base_pos universal_half (by exact_mod_cast h.one : 1 < L)).le
  apply divide_log h
  linarith only [he,ha,hz,lower_cost h]

lemma ratio_tenth (h : Big L) (hm : PrimeMass L) (hl : 400000 * binCost ≤ Real.log L)
    (hu : BoxEstimate L (sing L) upperRate)
    (hd : supply * unitSize L (sing L) ≤ ((central L).card:ℝ)) :
    10*(target L).card ≤ (central L).card := by
  simpa only [one_mul] using ratio_of_bounds h hm hl (sing_lower universal_half L)
    (by norm_num [upperRate]) hu hd (a:=10) (b:=1) (by norm_num [supply,upperRate])

end JointTenth.Count

end
end
