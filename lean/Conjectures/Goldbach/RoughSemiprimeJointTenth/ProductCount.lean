import Conjectures.Goldbach.RoughSemiprimeJointTenth.PrimeDistribution
import Conjectures.Goldbach.RoughSemiprimeJointTenth.PrimeMass

/-! The upper bound on the restricted products of two primes. -/

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pairs
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks

open Dyadic2k.P3star

def chiPrime (n : ℕ) : ℂ := if n.Prime then 1 else 0

variable {H u q j a b : ℕ} {C : ℝ}

lemma price_character (hC : 0 < C) (hH : 2 ≤ (H:ℝ)) (hl : 0 < Real.log H)
    (hq : 0 < q) (hj : 0 < j) (hb : 2 ≤ b) (hq' : (q:ℝ) ≤ H)
    (hj' : (j:ℝ) ≤ (H:ℝ)^3) (hb' : b ≤ H) (ht : (H:ℝ)^(7/100:ℝ) ≤ b)
    (hc : (72*C)*(Real.log H)^(u+2) ≤ (H:ℝ)^(7/200:ℝ)) :
    C * Real.sqrt (b:ℝ) * Real.log (2 * ((q*j:ℕ):ℝ) * b) ^ 2 ≤
      (b:ℝ)/(2*(Real.log H)^u) := by
  have h₁ : 1 ≤ 2*((q*j:ℕ):ℝ)*b := by exact_mod_cast
    (show 1 ≤ 2*(q*j)*b from Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos hq hj))
      (by omega))
  have h₂ : 2*((q*j:ℕ):ℝ)*b ≤ (H:ℝ)^6 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul (mul_le_mul hH (mul_le_mul hq' hj' (by positivity) (by positivity))
      (by positivity) (by positivity)) (Nat.cast_le.mpr hb') (by positivity) (by positivity)).trans_eq ?_
    ring
  have h₃ := Real.log_le_log (zero_lt_one.trans_le h₁) h₂
  rw [Real.log_pow,Nat.cast_ofNat] at h₃
  have h₄ : (72*C)*(Real.log H)^(u+2) ≤ Real.sqrt (b:ℝ) := by
    apply hc.trans
    rw [Real.sqrt_eq_rpow,show (7/200:ℝ)=(7/100)*(1/2) by norm_num,
      Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) ht (by norm_num)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ C * Real.sqrt (b:ℝ) * (6*Real.log H)^2 * (2*(Real.log H)^u) := by
      have := Real.log_nonneg h₁
      gcongr
    _ = (72*C)*(Real.log H)^(u+2) * Real.sqrt (b:ℝ) := by rw [pow_add];ring
    _ ≤ Real.sqrt (b:ℝ)*Real.sqrt (b:ℝ) := mul_le_mul_of_nonneg_right h₄ (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)

lemma cancelling_primes (hgrh : DirichletGRH) (u : ℕ) :
    ∀ᶠ k : ℕ in atTop, Cancel (2^k) u chiPrime := by
  obtain ⟨C,hC,h⟩ := grh_prime_interval_nonprincipal hgrh
  filter_upwards [casting.eventually_ge_atTop 2,logs.eventually_gt_atTop 0,
    casting.eventually ((tendsto_rpow_atTop (by norm_num : 0 < (7/100:ℝ))).eventually_ge_atTop 2),
    casting.eventually (abl_eventually_logPower_mul_le_rpow u (C:=1) (by norm_num)
      (η:=1) (by norm_num)),casting.eventually (abl_eventually_logPower_mul_le_rpow
      (u+2) (C:=72*C) (by positivity) (η:=7/200) (by norm_num))]
    with k hh hl ht hr hs q _ χ hχ hq j a b hj hj' ha hab hb
  have h₂ : 2 ≤ a := by exact_mod_cast ht.trans ha
  have hu : (q:ℝ) ≤ ((2^k:ℕ):ℝ) := hq.trans (by simpa only [one_mul,Real.rpow_one] using hr)
  have : NeZero (q*j) := ⟨(Nat.mul_pos (NeZero.pos q) hj).ne'⟩
  have hc := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right q j)).mp hχ
  rw [← sum_changeLevel_natCast]
  simp only [chiPrime,ite_mul,one_mul,zero_mul,← sum_filter]
  exact (h _ _ hc a b h₂ hab).trans (price_character hC hh hl (NeZero.pos q) hj
    (h₂.trans hab) hu hj' hb (ha.trans (Nat.cast_le.mpr hab)) hs)

end JointTenth.Pairs

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pairs
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks

def live (L : ℕ) (S : Finset ℕ) := S.filter (fun n => L.Coprime n ∧ n ≠ 0)
def label (L : ℕ) (S : Finset ℕ) : Weight :=
  ⟨fun n => if n ∈ live L S then 1 else 0, by simp [live]⟩

def first (L j : ℕ) := label L (small L j)
def second (L j : ℕ) := label L (large L j)
def beg (L j : ℕ) := r3Left (JointTenth.edge L j)

variable {H L j k n : ℕ} {S : Finset ℕ}

lemma label_apply (L : ℕ) (S : Finset ℕ) (n : ℕ) :
    label L S n = if n ∈ live L S then 1 else 0 := rfl

lemma label_ne : label L S n ≠ 0 ↔ n ∈ live L S := by simp [label_apply]

lemma label_unit (L : ℕ) (S : Finset ℕ) : Pack.Unit L (label L S) :=
  fun _ hn => (mem_filter.mp (label_ne.mp hn)).2.1

lemma label_tame (hl : 1 ≤ Real.log H) (L : ℕ) (S : Finset ℕ) :
    Tame H 1 0 (label L S) := by
  intro n _
  rw [label_apply]
  split <;> simp [hl,Real.log_natCast_nonneg]

lemma cast_beg (hL : 0 < L) (j n : ℕ) :
    n ≤ beg L j ↔ (n:ℝ) < JointTenth.edge L j := by
  rw [beg,r3Left,← Nat.lt_ceil]
  have := Nat.ceil_pos.mpr (edge_pos hL j)
  omega

lemma short_mem (h : Big L) (hj : j < bins L) :
    n ∈ small L j ↔ n ∈ Ioc (beg L j) (beg L (j+1)) ∧ n.Prime := by
  have hl : JointTenth.edge L (j+1) ≤ L :=
    (h.edge_quarter hj).trans ((h.hp (by norm_num : (1:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one _))
  have he := not_congr (cast_beg h.pos j n)
  rw [not_le,not_lt] at he
  simp only [small,mem_filter,mem_Icc,mem_Ioc,he,cast_beg h.pos]
  exact ⟨fun ⟨_,p,u,v⟩ => ⟨⟨u,v⟩,p⟩,fun ⟨⟨u,v⟩,p⟩ =>
    ⟨⟨p.pos,Nat.cast_le.mp (v.le.trans hl)⟩,p,u,v⟩⟩

lemma first_interval (h : Big L) (hj : j < bins L) :
    Interval L (beg L j) (beg L (j+1)) (first L j) chiPrime := by
  intro n
  simp only [first,label_apply,live,mem_filter,short_mem h hj,hbMasked,chiPrime,
    Nat.coprime_comm (m:=n)]
  by_cases hp : n.Prime
  · simp only [hp,hp.ne_zero,ne_eq,not_false_eq_true,and_true,ite_true]
    split_ifs <;> simp_all only [and_false,Complex.ofReal_one,
      Complex.ofReal_zero] <;> tauto
  simp [hp]

lemma beg_size [R6Large (2^k)] (s : Site k L) (h : Big L) (hj : j < bins L) :
    4 ≤ beg L j ∧ 2*beg L j ≤ 2^k ∧ Pack.middle (2^k) (beg L j) ∧
    beg L (j+1) ≤ 2*beg L j := by
  let H := (2^k:ℕ)
  have h₀ : (H:ℝ) ≤ 2*L := by exact_mod_cast s.low
  have h₁ : (H:ℝ)^(8/100:ℝ) ≤ (L:ℝ)^(1/10:ℝ) := by
    have he : ((H:ℝ)^(8/100:ℝ))^10 ≤ L := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      have hc := (r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).times
        (r6_exact H ((8/100)*(10:ℕ)))
      have ht := (hc.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _)
      linarith
    rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (10:ℕ) ≠ 0),
      ← Real.rpow_mul_natCast (show 0 ≤ (L:ℝ) by positivity)]
    norm_num at he ⊢
    exact he
  have h₂ := h.edge_tenth j
  have he : JointTenth.edge L j ≤ (beg L j:ℝ)+1 := r3_le_left_add_one _
  have h₃ : 1 ≤ (H:ℝ)^(8/100:ℝ) :=
    Real.one_le_rpow (by exact_mod_cast s.scale.le : 1 ≤ (H:ℝ)) (by norm_num)
  have h₄ := (r3_left_lt (edge_pos h.pos j)).le.trans (edge_high h.pos hj)
  have hu : (beg L j:ℝ) ≤ (H:ℝ)^(4286/10000:ℝ) :=
    h₄.trans ((Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr s.high)
      (by norm_num : 0 ≤ (21/100:ℝ))).trans (r6_mono (by norm_num)))
  obtain ⟨hn,ht,hm⟩ := middle_range (by linarith : (H:ℝ)^(8/100:ℝ) ≤ beg L j) hu
  refine ⟨hn,ht,hm,?_⟩
  have hr : (beg L (j+1):ℝ) < JointTenth.edge L (j+1) := r3_left_lt (edge_pos h.pos _)
  rw [edge_succ,JointTenth.ratio] at hr
  have hp : (4:ℝ) ≤ beg L j := by exact_mod_cast hn
  exact_mod_cast (by linarith : (beg L (j+1):ℝ) ≤ 2 * beg L j)

end JointTenth.Pairs

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pairs
open Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open Blocks

variable {L k H j n m : ℕ}

lemma box_range (hl : 0 < L) (hn : n ∈ small L j) (hm : m ∈ large L j) :
    L < 4*(m*n) ∧ 4*(m*n) < 3*L := by
  obtain ⟨_,_,ha,hb⟩ := mem_filter.mp hn
  obtain ⟨_,hp,hc,hd⟩ := mem_filter.mp hm
  have hu : (0:ℝ) < m := by exact_mod_cast hp.pos
  have hr := (div_lt_iff₀ (mul_pos (by norm_num : 0 < (3:ℝ)) (edge_pos hl _))).mp hc
  have hs := (le_div_iff₀ (mul_pos (by norm_num : 0 < (3:ℝ)) (edge_pos hl _))).mp hd
  rw [edge_succ,JointTenth.ratio] at hr hb
  have ht := mul_lt_mul_of_pos_left hb hu
  have hw := mul_le_mul_of_nonneg_left ha hu.le
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  constructor
  · exact_mod_cast (by linarith only [hr,hw,hl'] : (L:ℝ) < 4*((m:ℝ)*n))
  · exact_mod_cast (by linarith only [hs,ht,hl'] : 4*((m:ℝ)*n) < 3*L)

lemma pair_body (s : Site k L) (hl : 1 ≤ Real.log ((2^k:ℕ):ℝ)) (j : ℕ) :
    Body (2^k) L (second L j) (first L j) := by
  refine ⟨?_,(label_tame hl _ _).increase hl (by decide) (by decide)⟩
  intro n m hn hm
  have ht := box_range s.pos (mem_filter.mp (label_ne.mp hn)).1 (mem_filter.mp (label_ne.mp hm)).1
  have := s.low
  rw [mul_assoc]
  omega

lemma tiny_prime_bound [R6Large H] (hl : 1000 ≤ Real.log (Real.log H)) :
    (ablRoughPrimeBound H:ℝ) ≤ (H:ℝ)^(1/1000000:ℝ) := by
  refine (Nat.floor_le (show 0 ≤ ablRoughCutoff H by unfold ablRoughCutoff;positivity)).trans ?_
  rw [ablRoughCutoff,Real.rpow_def_of_pos r6_pos,Real.exp_le_exp]
  have hh : 0 < Real.log (Real.log H) := by linarith
  rw [div_le_iff₀ (pow_pos hh 2),mul_assoc]
  refine le_mul_of_one_le_right (Real.log_natCast_nonneg _) ?_
  nlinarith

lemma pair_short [R6Large (2^k)] (s : Site k L) (h : Big L) (hj : j < bins L)
    (hl : 1 ≤ Real.log ((2^k:ℕ):ℝ)) (ht : 1000 ≤ Real.log (Real.log ((2^k:ℕ):ℝ))) :
    Short (2^k) L (beg L j) (first L j) chiPrime := by
  obtain ⟨h₁,h₂,hu,hb⟩ := beg_size s h hj
  refine ⟨h₁,h₂,hu,⟨_,hb,first_interval h hj⟩,?_,label_tame hl _ _⟩
  intro n hn p hp hd
  obtain ⟨hi,hp'⟩ := (short_mem h hj).mp (mem_filter.mp (label_ne.mp hn)).1
  have he := (Nat.prime_dvd_prime_iff_eq (Nat.mem_primesLE.mp hp).2 hp').mp hd
  have hc := ((Nat.cast_le (α:=ℝ) |>.mpr (Nat.mem_primesLE.mp hp).1).trans
    (tiny_prime_bound ht)).trans (r6_mono
      ((by norm_num : (1:ℝ)/1000000 ≤ 8/100).trans hu.1))
  rw [r6_log_eq (show 0 < beg L j by omega),he] at hc
  exact (mem_Ioc.mp hi).1.not_ge (Nat.cast_le.mp hc)

lemma boxes_save (hgrh : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → Big L → ∀ w : Weight, Ready k L J w →
      ∀ j < bins L, |action (2^k) L w (first L j * second L j)| ≤ save (2^k) a := by
  filter_upwards [medium_save J a,cancelling_primes hgrh (Blocks.fee J a),
    logs.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp logs).eventually_ge_atTop 1000,
    dyadic.eventually r6_large] with k he hc hl ht hh L s h w hw j hj
  have : R6Large (2^k) := hh
  exact he L s w hw _ _ _ _ (pair_short s h hj hl ht) hc (pair_body s hl j)

end JointTenth.Pairs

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

def Scope (k : ℕ) (w : Weight) := ∀ d, w d ≠ 0 → d ∈ oddModuli (total k)

def Price (k : ℕ) (w : Weight) := oddTotientMass (total k) w

variable {k L J n d : ℕ} {x y w : Weight}

lemma scope (h : Site k L) (hw : Ready k L J w) : Scope k w := by
  intro d hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Pack.pos hd,Nat.le_floor (hw.level _ hd).le⟩,
    hw.unit.odd h.even d hd⟩

lemma scope_three (h : Site k L) (hc : Certificate k L J x y w) :
    Scope k (x+(y-w)) := by
  intro d hd
  by_contra hu
  have hz {F : Weight} (hw : Ready k L J F) : F d = 0 :=
    not_not.mp (fun hh => hu (scope h hw _ hh))
  exact hd (by rw [add_apply,sub_apply,hz hc.rx,hz hc.ry,hz hc.rw];ring)

lemma overall [R6Large (2^k)] (h : Site k L) : 4*total k ≤ L := by
  have ht : R6Up (2^k) (total k) (57102/100000) := ⟨by positivity,
    Nat.floor_le (by positivity)⟩
  have he := (r6_cst (H:=2^k) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)).times ht
  have hu : 8*total k ≤ 2^k := by
    exact_mod_cast (he.raise (b:=1) (by norm_num [r6ι])).le.trans_eq (Real.rpow_one _)
  have := h.low
  omega

lemma location [R6Large (2^k)] (h : Site k L) :
    oddModuli (total k) ⊆ Icc 1 (2^k) := by
  intro d hd
  have ht := overall h
  have := h.high
  have hh := mem_Icc.mp (mem_filter.mp hd).1
  exact mem_Icc.mpr ⟨hh.1,by omega⟩

lemma price_sum [R6Large (2^k)] (h : Site k L) (hw : Scope k w) :
    Price k w = ∑ d ∈ Icc 1 (2^k), w d / d.totient := by
  exact sum_subset (location h) fun _ _ hd => by
    rw [not_not.mp (fun h' => hd (hw _ h')),zero_div]

lemma residue (h : Site k L) (w : Weight) (hn : n < L) :
    (∑ d ∈ Icc 1 (2^k), w d * (if n % d = L % d then 1 else 0)) =
      divisorSum w (L-n) := by
  have he : (Icc 1 (2^k)).filter (fun d => n % d = L % d) = (L-n).divisors := by
    ext d
    have hm : n % d = L % d ↔ d ∣ L-n := Nat.modEq_iff_dvd' hn.le
    rw [mem_filter,hm,Nat.mem_divisors,mem_Icc]
    have hu := Nat.sub_pos_of_lt hn
    exact ⟨fun hh => ⟨hh.2,hu.ne'⟩, fun hh => ⟨⟨Nat.pos_of_dvd_of_pos hh.1 hu,
      (Nat.le_of_dvd hu hh.1).trans ((Nat.sub_le ..).trans h.high)⟩,hh.1⟩⟩
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,he,divisorSum]

lemma kernel_reflection [R6Large (2^k)] (h : Site k L) (hw : Scope k w) (hn : n < L)
    (hu : ∀ d, w d ≠ 0 → n.Coprime d) :
    assess (2^k) w (fun d => hbKernel L d n) = divisorSum w (L-n) - Price k w := by
  unfold assess hbKernel
  simp only [mul_sub,sum_sub_distrib]
  rw [residue h w hn,price_sum h hw]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : w d = 0
  · simp [hd]
  rw [ite_eq_left (hu d hd),div_eq_mul_inv]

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

open Pairs
variable {k L J n m d j p : ℕ} {x y w : Weight}

lemma prime_above (s : Site k L) (h : Big L) (hp : p.Prime) (he : start L ≤ p) :
    start L < p := by
  apply lt_of_le_of_ne he
  intro eq
  have ht : (4:ℝ) ≤ p := h.start_four.trans he
  have hu := hp.odd_of_ne_two (by
    have : 4 ≤ p := by exact_mod_cast ht
    omega)
  have hv : (L:ℝ) = (p:ℝ)^5 := by
    rw [← eq,start,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have he' : L = p^5 := by exact_mod_cast hv
  exact Nat.not_even_iff_odd.mpr hu.pow (he' ▸ s.even)

lemma lower_pair (s : Site k L) (h : Big L) (hj : j < bins L)
    (hn : n ∈ small L j) (hm : m ∈ large L j) : start L < n ∧ start L < m := by
  have ha := (mem_filter.mp hn).2
  have hb := (mem_filter.mp hm).2
  exact ⟨prime_above s h ha.1 ((edge_low s.pos _).trans ha.2.1),
    ((h.hp (by norm_num : (1:ℝ)/5 ≤ 3/4)).trans (h.lower_pow hj)).trans_lt hb.2.1⟩

lemma prime_unit (hc : Certificate k L J x y w) (hd : w d ≠ 0)
    (hp : p.Prime) (he : start L < p) : p.Coprime d := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hm
  have hh := hc.primes_w d hd (Nat.mem_primeFactors.mpr ⟨hp,hm,(Pack.pos hd).ne'⟩)
  exact he.not_ge (primeSet_mem.mp hh).2.2.2

lemma big_product (s : Site k L) (h : Big L) (hj : j < bins L)
    (hn : n ∈ small L j) (hm : m ∈ large L j) :
    n < L-m*n ∧ m < L-m*n ∧ m*n < L := by
  obtain ⟨ha,hb⟩ := lower_pair s h hj hn hm
  have he := box_range s.pos hn hm
  have hx : 4 ≤ n := by exact_mod_cast h.start_four.trans ha.le
  have hy : 4 ≤ m := by exact_mod_cast h.start_four.trans hb.le
  have hu := Nat.mul_le_mul_left m hx
  have hv := Nat.mul_le_mul_right n hy
  rw [mul_comm m 4] at hu
  omega

lemma hit_unit (s : Site k L) (h : Big L) (hj : j < bins L)
    (hn : n ∈ small L j) (hm : m ∈ large L j) (hp : (L-m*n).Prime) :
    L.Coprime m ∧ L.Coprime n := by
  have he := big_product s h hj hn hm
  have hx := (mem_filter.mp hn).2.1
  have hy := (mem_filter.mp hm).2.1
  have hu : (L-m*n).Coprime (m*n) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_mul,Nat.prime_dvd_prime_iff_eq hp hy,
      Nat.prime_dvd_prime_iff_eq hp hx]
    omega
  exact Nat.coprime_mul_iff_right.mp ((Nat.coprime_sub_self_right he.2.2.le).mp hu.symm).symm

lemma survives (s : Site k L) (h : Big L) (hj : j < bins L)
    (hn : n ∈ small L j) (hm : m ∈ large L j) (hp : (L-m*n).Prime) :
    sieveSetIndicator (primeSet z L) (L-m*n) = 1 := by
  have hx := (lower_pair s h hj hn hm).1.trans
    (Nat.cast_lt.mpr (big_product s h hj hn hm).1)
  refine ite_eq_left fun p ha hd => ?_
  have h₁ := primeSet_mem.mp ha
  have he := (Nat.prime_dvd_prime_iff_eq h₁.1 hp).mp hd
  exact hx.not_ge (he ▸ h₁.2.2.2)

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

open Pairs
variable {k L J j n m d : ℕ} {x y w : Weight}

def rectangle (L j : ℕ) := live L (large L j) ×ˢ live L (small L j)

lemma live_mass (L j : ℕ) : ((rectangle L j).card:ℝ) ≤ boxMass L j := by
  rw [rectangle,card_product,Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.mpr (card_filter_le ..))
    (Nat.cast_le.mpr (card_filter_le ..)) (by positivity) (by positivity)

lemma live_hits (s : Site k L) (h : Big L) (hj : j < bins L) :
    boxCount L j = ∑ t ∈ rectangle L j, if (L-t.1*t.2).Prime then (1:ℝ) else 0 := by
  rw [boxCount,boxPairs,card_sigma,Nat.cast_sum,rectangle,sum_product]
  symm
  refine sum_congr_of_eq_on_inter ?_ ?_ ?_
  rotate_left 2
  · intro m hm hm'
    have he : hits L j m =
        (live L (small L j)).filter (fun n => (L-m*n).Prime) := by
      ext n
      simp only [hits,live,mem_filter]
      exact ⟨fun ⟨hn,_,hp⟩ => ⟨⟨hn,(hit_unit s h hj hn hm' hp).2,
        (mem_filter.mp hn).2.1.ne_zero⟩,hp⟩,fun ⟨⟨hn,_⟩,hp⟩ =>
          ⟨hn,(big_product s h hj hn hm').2.2,hp⟩⟩
    simp only [← sum_filter,← he,sum_const,nsmul_eq_mul,mul_one]
  · intro m hm hn
    exact False.elim (hn (mem_filter.mp hm).1)
  intro m hm hn
  have he : hits L j m = ∅ := by
    refine eq_empty_of_forall_notMem fun n ha => ?_
    obtain ⟨h₁,_,hp⟩ := mem_filter.mp ha
    exact hn (mem_filter.mpr ⟨hm,(hit_unit s h hj h₁ hm hp).1,(mem_filter.mp hm).2.1.ne_zero⟩)
  simp [he]

lemma pair_charge (s : Site k L) (h : Big L) (hj : j < bins L)
    (hc : Certificate k L J x y w) :
    boxCount L j ≤ ∑ t ∈ rectangle L j, divisorSum w (L-t.1*t.2) := by
  rw [live_hits s h hj]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hm,hn⟩ := mem_product.mp ht
  have ha := (mem_filter.mp hn).1
  have hb := (mem_filter.mp hm).1
  have he := (big_product s h hj ha hb).2.2
  refine le_trans ?_ (hc.point _ (Nat.sub_pos_of_lt he).ne').2
  split
  · rename_i hp
    exact (survives s h hj ha hb hp).ge
  unfold sieveSetIndicator
  split <;> norm_num

lemma label_sum {S : Finset ℕ} (s : Site k L) (hs : S ⊆ Icc 1 L) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 (2^k), label L S n * f n) = ∑ n ∈ live L S, f n := by
  have he : (Ioc 0 (2^k)).filter (· ∈ live L S) = live L S := by
    ext n
    rw [mem_filter,and_iff_right_iff_imp]
    intro hn
    have ht := mem_Icc.mp (hs (mem_filter.mp hn).1)
    exact mem_Ioc.mpr ⟨ht.1,ht.2.trans s.high⟩
  simp only [label_apply,ite_mul,one_mul,zero_mul,← sum_filter,he]

lemma pair_flat (s : Site k L) (j d : ℕ) :
    hbCentered L d (first L j * second L j) =
      ∑ t ∈ rectangle L j, hbKernel L d (t.1*t.2) := by
  have ht (m n : ℕ) (hm : second L j m ≠ 0) (hn : first L j n ≠ 0) : m*n < L := by
    have he := box_range s.pos (mem_filter.mp (label_ne.mp hn)).1 (mem_filter.mp (label_ne.mp hm)).1
    omega
  rw [mul_comm (first L j),flat_product (X:=second L j) (Y:=first L j) s
    ((label_unit _ _).times (label_unit _ _)) ht,
    rectangle,sum_product]
  unfold first second
  rw [label_sum (S:=large L j) s (filter_subset _ _)]
  exact sum_congr rfl fun m _ => label_sum s (filter_subset _ _) _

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

open Pairs
variable {k L J j : ℕ} {x y w : Weight}

lemma pair_price [R6Large (2^k)] (s : Site k L) (h : Big L) (hj : j < bins L)
    (hc : Certificate k L J x y w) :
    action (2^k) L w (first L j * second L j) =
      (∑ t ∈ rectangle L j, divisorSum w (L-t.1*t.2)) - (rectangle L j).card * Price k w := by
  unfold action assess
  simp only [pair_flat s,mul_sum]
  rw [sum_comm]
  have he (t : ℕ × ℕ) (ht : t ∈ rectangle L j) :
      (∑ d ∈ Icc 1 (2^k), w d * hbKernel L d (t.1*t.2)) =
        divisorSum w (L-t.1*t.2) - Price k w := by
    obtain ⟨hm,hn⟩ := mem_product.mp ht
    have ha := (mem_filter.mp hn).1
    have hb := (mem_filter.mp hm).1
    obtain ⟨h₁,h₂⟩ := lower_pair s h hj ha hb
    exact kernel_reflection s (scope s hc.rw) (big_product s h hj ha hb).2.2
      (fun d hd => (prime_unit hc hd (mem_filter.mp hb).2.1 h₂).mul_left
        (prime_unit hc hd (mem_filter.mp ha).2.1 h₁))
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul]

lemma price_upper (h : Big L) (hc : Certificate k L J x y w) :
    Price k w ≤ upperRate * sing L / Real.log L := by
  apply le_of_mul_le_mul_left _ h.Xpos
  refine hc.upper.trans_eq ?_
  rw [base];ring

lemma cash [R6Large (2^k)] (s : Site k L) (h : Big L) (hj : j < bins L)
    (hc : Certificate k L J x y w) :
    boxCount L j ≤ upperRate * sing L * boxMass L j / Real.log L +
      |action (2^k) L w (first L j * second L j)| := by
  have hm := pair_price s h hj hc
  have hu : 0 ≤ upperRate * sing L / Real.log L := by
    have h₁ := sing_lower universal_half L
    have : 0 ≤ sing L := by linarith
    have h₂ := h.Lpos
    unfold upperRate;positivity
  have hh : (rectangle L j).card * Price k w ≤ upperRate * sing L * boxMass L j / Real.log L := by
    refine (mul_le_mul_of_nonneg_left (price_upper h hc)
      (Nat.cast_nonneg (rectangle L j).card)).trans ?_
    exact (mul_le_mul_of_nonneg_right (live_mass L j) hu).trans_eq (by ring)
  refine (pair_charge s h hj hc).trans ?_
  linarith only [hh,hm,le_abs_self (action (2^k) L w (first L j * second L j))]

lemma scale_down (s : Site k L) (h : Big L) (a : ℕ) :
    save (2^k) (a+1) ≤ save L a := by
  let H := (2^k:ℕ)
  have hh : (H:ℝ) ≤ 2*L := by exact_mod_cast s.low
  have hp := h.Lpos
  have hx : Real.log L ≤ Real.log H := Real.log_le_log h.Xpos (Nat.cast_le.mpr s.high)
  have h₂ : 2 ≤ Real.log H := by linarith [h.hl]
  have h₁ : 0 < Real.log H := hp.trans_le hx
  unfold save
  change (H:ℝ)/Real.log H ^ (a+1) ≤ _
  rw [pow_succ,← div_div,div_right_comm]
  have hv : (H:ℝ)/Real.log H ≤ L := (div_le_iff₀ h₁).mpr (by nlinarith)
  exact (div_le_div_of_nonneg_right hv (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hp.le hx _))

theorem boxes_eventually (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) (J : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → Big L → ∀ x y w : Weight, Certificate k L J x y w →
      BoxEstimate L (sing L) upperRate := by
  filter_upwards [dyadic.eventually r6_large,boxes_save hgrh J 5] with k hh hs L s h x y w hc j hj
  have : R6Large (2^k) := hh
  exact (cash s h hj hc).trans (add_le_add le_rfl
    ((hs L s h w hc.rw j hj).trans (scale_down s h 4)))

end JointTenth.Count

end
end
