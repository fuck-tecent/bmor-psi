import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open ArithmeticFunction Filter
open Finset hiding tsum_subtype
noncomputable section
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology
section

private def sfU (a p : ℕ) : ℝ := if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2
private def sfC (a : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∏ p ∈ n.primeFactors,
    (-1:ℝ)^(n.factorization p - 1) * (sfU a p - 1),by simp⟩
private def sfMu (n : ℕ) := (μ n:ℝ)
private def sfSq : ArithmeticFunction ℝ :=
  ⟨fun n => if Nat.sqrt n ^ 2 = n then sfMu (Nat.sqrt n) else 0,by simp [sfMu]⟩
private def sfB (a : ℕ) := sfC a * sfSq
private def sfL (t : ℕ) := ∏ p ∈ t.primeFactors,
  let x := (p:ℝ)
  let u := (x/(x-1))^2
  u/((1-1/x)*(1+u/x))
private lemma sfCp (a : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sfC a (p^(k+1)) = (-1:ℝ)^k * (sfU a p - 1) := by
  simp [sfC,hp.ne_zero,Nat.primeFactors_pow_succ,hp.primeFactors,hp.factorization_pow]

private lemma sfCm (a : ℕ) : (sfC a).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sfC],?_⟩
  intro m n hm hn hc
  simp only [sfC,coe_mk,mul_ne_zero hm hn,hm,hn,↓reduceIte,hc.primeFactors_mul,
    prod_union hc.disjoint_primeFactors,Nat.factorization_mul hm hn,Finsupp.add_apply]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    have he : ¬p ∣ n := by
      intro h
      exact disjoint_left.mp hc.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,h,hn⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd he,add_zero]
  · refine prod_congr rfl fun p hp => ?_
    have he : ¬p ∣ m := by
      intro h
      exact disjoint_left.mp hc.symm.disjoint_primeFactors hp (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp,h,hm⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd he,zero_add]


private lemma sfTest (u U : ℕ → ℝ) (hn : ∀ n, 0 ≤ u n) (h0 : u 0 = 0)
    (h1 : u 1 = 1) (hm : ∀ {m n : ℕ}, m.Coprime n → u (m*n) = u m*u n)
    (ht : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => u (p^k)))
    (hU : Summable U) (hu : ∀ n, 0 ≤ U n)
    (hb : ∀ p : ℕ, p.Prime → (∑' k : ℕ, u (p^k)) ≤ 1+U p) : Summable u := by
  refine summable_of_sum_range_le hn (c := Real.exp (∑' p, U p)) fun N => ?_
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := u) h1 hm (fun {p} hp => (ht hp).norm) N).2
  have hs' := hasSum_subtype_iff_indicator.mp hs
  calc
    _ = ∑ i ∈ range N, (N.smoothNumbers).indicator u i := by
      refine sum_congr rfl fun i hi => ?_
      by_cases h : i = 0
      · subst i; simp [Set.indicator,h0]
      · exact (Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt
          (Nat.pos_of_ne_zero h) (mem_range.mp hi)) u).symm
    _ ≤ ∏ p ∈ N.primesBelow, ∑' k, u (p^k) :=
      by rw [← hs'.tsum_eq]; exact hs'.summable.sum_le_tsum _ fun i _ => Set.indicator_nonneg (fun i _ => hn i) i
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (U p) := by
      refine Finset.prod_le_prod₀ (fun i _ => tsum_nonneg fun k => hn (i^k)) ?_
      intro p hp
      have h := (Nat.mem_primesBelow.mp hp).2
      linarith [hb p h,Real.add_one_le_exp (U p)]
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (hU.sum_le_tsum _ fun i _ => hu i)

private lemma sfGeo (a : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => |sfC a (p^(k+1))|/(↑(p^(k+1):ℕ):ℝ))
      (|sfU a p - 1|/(p:ℝ)*(1-1/(p:ℝ))⁻¹) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  refine ((hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ 1/p)
    ((div_lt_one (by linarith)).mpr (by linarith))).mul_left _).congr_fun ?_
  intro k
  rw [sfCp a hp,Nat.cast_pow,pow_succ]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    div_pow,div_eq_mul_inv,mul_inv]
  ring

private lemma sfBound (a : ℕ) (ha : 0 < a) {p : ℕ} (hp : p.Prime) :
    |sfU a p - 1| ≤ ((a:ℝ)+8)/p := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : (0:ℝ) < p-1 := by linarith
  unfold sfU
  split
  next hd =>
    have hh : (p:ℝ) ≤ a := by exact_mod_cast Nat.le_of_dvd ha hd
    norm_num
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  next =>
    have he : ((p:ℝ)/(p-1))^2-1 = (2*(p:ℝ)-1)/(p-1)^2 := by field_simp;ring
    rw [he,abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg _))]
    apply (div_le_div_of_nonneg_right (show (8:ℝ) ≤ a+8 by simp) (by positivity : (0:ℝ) ≤ p)).trans'
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-2)]

private lemma sfCS (a : ℕ) (ha : 0 < a) :
    Summable (fun n : ℕ => |sfC a n|/(n:ℝ)) := by
  have ht : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => |sfC a (p^k)|/(↑(p^k:ℕ):ℝ)) :=
    fun {_} hp => (summable_nat_add_iff 1).mp (sfGeo a hp).summable
  refine sfTest _ (fun p => (2*((a:ℝ)+8))*(1/(p:ℝ)^2)) (fun n => by positivity)
    (by simp) (by simp [(sfCm a).map_one]) ?_ ht
    ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left _)
    (fun p => by positivity) ?_
  · intro m n h
    rw [(sfCm a).map_mul_of_coprime h,Nat.cast_mul,abs_mul,div_mul_div_comm]
  intro p hp
  rw [(ht hp).tsum_eq_zero_add,(sfGeo a hp).tsum_eq,pow_zero,(sfCm a).map_one,
    Nat.cast_one,abs_one,div_one]
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  have hi : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_one hp').mpr (by linarith))
  gcongr 1 + ?_
  calc
    _ ≤ (((a:ℝ)+8)/p)/p * (1-1/(p:ℝ))⁻¹ := by gcongr;exact sfBound a ha hp
    _ ≤ (((a:ℝ)+8)/p)/p * 2 := by
      gcongr
      rw [inv_le_iff_one_le_mul₀ hi];field_simp;linarith
    _ = _ := by ring

private lemma sfMS : Summable (fun n : ℕ => ‖sfMu n/(n:ℝ)^2‖) := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  intro n
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  by_cases h : μ n = 0
  · simp [sfMu,h]
  rcases moebius_ne_zero_iff_eq_or.mp h with h|h <;> simp [sfMu,h]

private def sfT (a D : ℕ) (p : ℕ × ℕ) : ℝ :=
  if D ∣ p.1*p.2^2 then (sfC a p.1 / (p.1:ℝ))*(sfMu p.2 / (p.2:ℝ)^2) else 0
private def sfR (a D : ℕ) (p : ℕ × ℕ) : ℝ :=
  if D ∣ p.1*p.2 then (sfC a p.1 / (p.1:ℝ))*(sfSq p.2 / (p.2:ℝ)) else 0
private def sfW (a D n : ℕ) : ℝ := if D ∣ n then sfB a n / (n:ℝ) else 0
private def sfZ (a D : ℕ) := ∑' n, sfW a D n

private lemma sfTS (a D : ℕ) (ha : 0 < a) : Summable (sfT a D) := by
  have hc : Summable (fun n : ℕ => ‖sfC a n / (n:ℝ)‖) := by
    simpa only [Real.norm_eq_abs,abs_div,Nat.abs_cast] using sfCS a ha
  refine ((summable_mul_of_summable_norm hc sfMS).indicator {p | D ∣ p.1*p.2^2}).congr fun p => ?_
  simp [Set.indicator,sfT]

end
private def lfQ (d n : ℕ) : ℝ := if d ∣ n then ((d:ℝ)/n)^2 else 0
private lemma lfQ0 (d n : ℕ) : 0 ≤ lfQ d n := by unfold lfQ;split <;> positivity
private lemma lfTail (A B d : ℕ) (hd : 0 < d) (hB : A ≤ B) :
    (∑ n ∈ Ioc A B, lfQ d n) ≤ 2/((↑(A/d:ℕ):ℝ)+1) := by
  let g (k : ℕ) := 2/(k:ℝ) - 2/((k:ℝ)+1)
  have h1 (k : ℕ) (hk : 1 ≤ k) : (1/(k:ℝ))^2 ≤ g k := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    unfold g
    field_simp
    nlinarith
  unfold lfQ
  rw [← sum_filter]
  have he : (∑ k ∈ Ico (A/d+1) (B/d+1), g k) ≤ 2/((↑(A/d:ℕ):ℝ)+1) := by
    have hi := sum_Ico_sub (fun n : ℕ => -(2/(n:ℝ))) (show A/d+1 ≤ B/d+1 by
      exact Nat.add_le_add_right (Nat.div_le_div_right hB) 1)
    simp only [Nat.cast_add,Nat.cast_one,neg_sub_neg] at hi
    unfold g
    rw [hi]; exact sub_le_self _ (by positivity)
  refine le_trans (sum_le_sum_of_injOn (fun n => n/d) ?_ ?_ ?_ ?_) he
  · intro n hn m hm h
    exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
      ((congrArg (· * d) h).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  · intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    obtain ⟨hi,hj⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    have h₃ : A/d < n/d := by rw [Nat.div_lt_iff_lt_mul hd,Nat.div_mul_cancel hj];exact h₁
    exact mem_Ico.mpr ⟨h₃,Nat.lt_succ_of_le (Nat.div_le_div_right h₂)⟩
  · intro n hn
    obtain ⟨hi,hj⟩ := mem_filter.mp hn
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
    have hk : 1 ≤ n/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [one_mul];exact Nat.le_of_dvd (by omega) hj)
    have he' : (↑(n/d:ℕ):ℝ) * d = n := by exact_mod_cast Nat.div_mul_cancel hj
    rw [show (d:ℝ)/n = 1/(↑(n/d:ℕ):ℝ) by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr;rw [mul_comm,he',one_mul]]
    exact h1 _ hk
  · intro k hk _
    exact (sq_nonneg _).trans (h1 k ((Nat.succ_le_succ (Nat.zero_le _)).trans (mem_Ico.mp hk).1))
private lemma lfGcd {r s : ℕ} (hr : 0 < r) :
    (r^2).gcd (s^2) = (r.gcd s)^2 := by
  have hc := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left s hr)).pow 2 2
  calc
    _ = ((r.gcd s * (r/r.gcd s))^2).gcd ((r.gcd s*(s/r.gcd s))^2) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = _ := by rw [mul_pow,mul_pow,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

private def vxP (n : ℕ) := (n:ℝ)^(1/4:ℝ)
private def vxW (a d : ℕ) := |sfC a d| / vxP d
private lemma vxP0 {d : ℕ} (hd : 0 < d) : 0 < vxP d := by unfold vxP;positivity
private lemma vxP2 (d : ℕ) : vxP d ^ 2 = Real.sqrt d := by
  rw [vxP,← Real.rpow_mul_natCast (by positivity),Real.sqrt_eq_rpow]
  norm_num
private lemma vxW0 (a d : ℕ) : 0 ≤ vxW a d := by unfold vxW vxP;positivity
private lemma vxGeo (a : ℕ) {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => vxW a (p^(k+1)))
      (|sfU a p - 1|/vxP p*(1-1/vxP p)⁻¹) := by
  have h : 1 < vxP p := Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by norm_num)
  have h1 := vxP0 hp.pos
  refine ((hasSum_geometric_of_lt_one (by positivity : (0:ℝ) ≤ 1/vxP p)
    ((div_lt_one h1).mpr h)).mul_left _).congr_fun ?_
  intro k
  have e : vxP (p^(k+1)) = vxP p ^ (k+1) := by
    rw [vxP,vxP,Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity),mul_comm (↑(k+1:ℕ):ℝ)]
  rw [vxW,sfCp a hp,e,pow_succ]
  simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,div_pow,div_eq_mul_inv,mul_inv]
  ring

private lemma vxWS (a : ℕ) (ha : 0 < a) : Summable (vxW a) := by
  let C := (1-1/vxP 2)⁻¹
  have h2 : 1 < vxP 2 := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hc : 0 < C := inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr h2))
  have ht : ∀ {p : ℕ}, p.Prime → Summable (fun k : ℕ => vxW a (p^k)) :=
    fun {_} hp => (summable_nat_add_iff 1).mp (vxGeo a hp).summable
  refine sfTest _ (fun p => (((a:ℝ)+8)*C)*(1/(p:ℝ)^(1+1/4:ℝ))) (vxW0 a)
    (by simp [vxW]) (by simp [vxW,vxP,(sfCm a).map_one]) ?_ ht
    ((Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 1+1/4)).mul_left _)
    (fun p => by positivity) ?_
  · intro m n h
    rw [vxW,vxW,vxW,(sfCm a).map_mul_of_coprime h,abs_mul,div_mul_div_comm]
    simp only [vxP,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  intro p hp
  have hm : vxP 2 ≤ vxP p := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp.two_le) (by norm_num)
  have h : 0 < vxP p := vxP0 hp.pos
  have h0 := hp.pos
  have hi : 0 < 1-1/vxP p := sub_pos.mpr ((div_lt_one h).mpr (h2.trans_le hm))
  have hj : (1-1/vxP p)⁻¹ ≤ C := by
    unfold C
    exact inv_anti₀ (by rw [sub_pos,div_lt_one (by linarith)];exact h2)
      (sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hm) _)
  have he : vxW a 1 = 1 := by simp [vxW,vxP,(sfCm a).map_one]
  rw [(ht hp).tsum_eq_zero_add,(vxGeo a hp).tsum_eq,pow_zero,he]
  gcongr 1 + ?_
  refine (mul_le_mul (div_le_div_of_nonneg_right (sfBound a ha hp) h.le) hj
    (inv_nonneg.mpr hi.le) (by positivity)).trans_eq ?_
  rw [Real.rpow_add (by positivity : 0 < (p:ℝ)),Real.rpow_one,vxP]
  ring


private lemma vxInt {a n : ℕ} (ha : 0 < a) (hn : 0 < n)
    {u : ℚ} (hu : 0 < u) (hd : (u/(a:ℚ)).den ∣ n) :
    (↑⌊(u:ℝ)/a*n⌋₊:ℝ) = (u:ℝ)/a*n := by
  let v := u/(a:ℚ)
  have hv : 0 < v := by unfold v;positivity
  have hp : 0 ≤ v.num := (Rat.num_nonneg.mpr hv.le)
  obtain ⟨k,hk⟩ := hd
  change n = v.den*k at hk
  have he : (u:ℝ)/a*n = (↑(v.num.toNat*k:ℕ):ℝ) := by
    rw [show (u:ℝ)/a = (v:ℝ) by simp [v],hk]
    have e := congrArg (Rat.cast : ℚ → ℝ) (Rat.num_div_den v)
    push_cast at e
    have h' : (v.num.toNat:ℝ) = v.num := by exact_mod_cast Int.toNat_of_nonneg hp
    rw [← e,Nat.cast_mul,Nat.cast_mul,h',← mul_assoc,div_mul_cancel₀ _ (by exact_mod_cast v.den_ne_zero)]
  rw [he,Nat.floor_natCast]

private lemma vxCount {a n : ℕ} (ha : 0 < a) (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (F : Finset ℚ) (hf : ∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ 5/h)
    (hd : ∀ u ∈ F, (u/(a:ℚ)).den ∣ n) :
    (F.card:ℝ) ≤ 5*n/h := by
  let f (u : ℚ) := ⌊(u:ℝ)/a*n⌋₊
  have hc : F.card ≤ (Icc 1 ⌊5*n/h⌋₊).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro u hu
      have h1 : (0:ℝ) < u := Rat.cast_pos.mpr (hf u hu).1
      have he : (f u:ℝ) = (u:ℝ)/a*n := vxInt ha hn (hf u hu).1 (hd u hu)
      refine mem_Icc.mpr ⟨?_,Nat.le_floor ?_⟩
      · exact_mod_cast (show (0:ℝ) < f u by rw [he];positivity)
      rw [he]
      refine (mul_le_mul_of_nonneg_right ((div_le_self h1.le (by exact_mod_cast ha)).trans
        (hf u hu).2) (Nat.cast_nonneg n)).trans_eq ?_
      ring
    · intro u hu v hv huv
      have e := congrArg (Nat.cast : ℕ → ℝ) huv
      change (f u:ℝ) = f v at e
      unfold f at e
      rw [vxInt ha hn (hf u hu).1 (hd u hu),vxInt ha hn (hf v hv).1 (hd v hv)] at e
      exact Rat.cast_injective (div_left_inj₀ (by positivity : (a:ℝ) ≠ 0) |>.mp
        (mul_right_cancel₀ (by positivity : (n:ℝ) ≠ 0) e))
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by positivity))


private lemma vxTel (L x y : ℝ) (hl : 0 < L) (hx : 1 ≤ x)
    (h₁ : y*L^2 ≤ 1) (h₂ : y*x^2 ≤ 1) :
    y ≤ 6/(L+x) - 6/(L+(x+1)) := by
  have h : 0 < x := by linarith
  rw [show 6/(L+x) - 6/(L+(x+1)) = 6/((L+x)*(L+(x+1))) by field_simp;ring]
  by_cases hy : y ≤ 0
  · exact hy.trans (by positivity)
  rw [le_div_iff₀ (by positivity)]
  rcases le_total x L with h'|h'
  · calc
      _ ≤ y*((2*L)*(3*L)) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith
  · calc
      _ ≤ y*((2*x)*(3*x)) := by gcongr <;> linarith
      _ ≤ _ := by nlinarith
private def vxY (h : ℝ) (d A g : ℕ) : ℝ :=
  if h ≤ 5*d*(g:ℝ)^2 then 1/(((g:ℝ)*(↑(A/g:ℕ)+1))^2) else 0
private lemma vxSum {h L : ℝ} {d A : ℕ} (hl : 0 < L)
    (hd : 0 < d) (hb : 5*d*L^2 ≤ h ∨ L ≤ (A:ℝ)+1) (B : ℕ) :
    ∑ g ∈ Icc 1 B, vxY h d A g ≤ 6/L := by
  let w (i : ℕ) := -(6/(L+i))
  calc
    _ ≤ ∑ g ∈ Icc 1 B, (w (g+1)-w g) := by
      refine sum_le_sum fun g hg => ?_
      have hg' := (mem_Icc.mp hg).1
      have hx : (1:ℝ) ≤ g := by exact_mod_cast hg'
      have h1 : (g:ℝ) ≤ (g:ℝ)*(↑(A/g:ℕ)+1) := by
        exact le_mul_of_one_le_right (by positivity) (by simp)
      have h2 : (A:ℝ)+1 ≤ (g:ℝ)*(↑(A/g:ℕ)+1) := by
        rw [mul_add,mul_one,mul_comm (g:ℝ)]
        exact_mod_cast (show A+1 ≤ A/g*g+g from Nat.lt_div_mul_add hg')
      unfold w
      rw [neg_sub_neg,Nat.cast_add,Nat.cast_one]
      apply vxTel L g _ hl hx
      · unfold vxY
        split
        next hh =>
          have h3 : L ≤ (g:ℝ)*(↑(A/g:ℕ)+1) := by
            rcases hb with h|h
            · have h4 := le_of_mul_le_mul_left (h.trans hh) (by positivity : 0 < 5*(d:ℝ))
              exact (le_of_sq_le_sq h4 (by positivity)).trans h1
            exact h.trans h2
          rw [one_div_mul_eq_div,div_le_one (by positivity)]
          gcongr
        simp
      · unfold vxY
        split
        · rw [one_div_mul_eq_div,div_le_one (by positivity)]
          gcongr
        simp
    _ ≤ _ := by
      rw [← Ico_add_one_right_eq_Icc,sum_Ico_sub w (by omega)]
      unfold w
      rw [neg_sub_neg]
      exact (sub_le_self _ (by positivity)).trans (by gcongr; simp)


private def vxG (a : ℕ) (u : ℚ) (p : ℕ × ℕ) :=
  if 0 < p.1 ∧ 0 < p.2 ∧ (u/(a:ℚ)).den ∣ p.1*p.2^2 then
   sfC a p.1 * sfMu p.2 / ((a:ℝ)*(p.1:ℝ)*(p.2:ℝ)^2) else 0
private lemma vxGS (a : ℕ) (ha : 0 < a) (u : ℚ) : Summable (vxG a u) := by
  have hg : vxG a u = fun p => sfT a (u/(a:ℚ)).den p / (a:ℝ) := by
    funext p
    rcases p with ⟨n,k⟩
    by_cases hn : n = 0
    · simp [hn,vxG,sfT]
    by_cases hk : k = 0
    · simp [hk,vxG,sfT]
    simp only [vxG,Nat.pos_of_ne_zero hn,Nat.pos_of_ne_zero hk,true_and,sfT]
    split <;> ring
  rw [hg]
  exact (sfTS a _ ha).div_const _

private lemma vxGB {a d r : ℕ} (ha : 0 < a) (hd : 0 < d) (hr : 0 < r) (u : ℚ) :
    |vxG a u (d,r)| ≤ |sfC a d|/((d:ℝ)*r^2) := by
  unfold vxG
  split
  · rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < (a:ℝ)*d*r^2)]
    have h : |sfMu r| ≤ 1 := by
      by_cases hh : μ r = 0
      · simp [sfMu,hh]
      rcases moebius_ne_zero_iff_eq_or.mp hh with hh|hh <;> simp [sfMu,hh]
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    exact div_le_div₀ (abs_nonneg _) (mul_le_of_le_one_right (abs_nonneg _) h)
      (by positivity) (by gcongr;exact le_mul_of_one_le_left (by positivity) ha')
  · rw [abs_zero];positivity

private def vxCoef (a d : ℕ) (h : ℝ) := 5*|sfC a d|^2/(h*d)
private def vxWt (a d : ℕ) (h : ℝ) (g : ℕ) :=
  if h ≤ 5*d*(g:ℝ)^2 then vxCoef a d h/(g:ℝ)^2 else 0
private lemma vxEntry {a d r s : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hr : 0 < r) (hs : 0 < s) {h : ℝ} (hh : 0 < h)
    (F : Finset ℚ) (hf : ∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ 5/h) :
    (∑ u ∈ F, vxG a u (d,r)*vxG a u (d,s)) ≤
      vxWt a d h (r.gcd s)*lfQ (r.gcd s) r*lfQ (r.gcd s) s := by
  let g := r.gcd s
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hr
  let E := F.filter fun u => (u/(a:ℚ)).den ∣ d*g^2
  have he : (∑ u ∈ F, vxG a u (d,r)*vxG a u (d,s)) =
      ∑ u ∈ E, vxG a u (d,r)*vxG a u (d,s) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro u hu he
    unfold vxG
    split
    next h1 =>
      split
      next h2 =>
        have h3 := Nat.dvd_gcd h1.2.2 h2.2.2
        rw [Nat.gcd_mul_left,lfGcd hr] at h3
        exact (he (mem_filter.mpr ⟨hu,h3⟩)).elim
      rw [mul_zero]
    rw [zero_mul]
  rw [he]
  have hc := vxCount ha (Nat.mul_pos hd (pow_pos hg 2)) hh E
    (fun u hu => hf u (mem_filter.mp hu).1) (fun u hu => (mem_filter.mp hu).2)
  push_cast at hc
  by_cases h0 : E.Nonempty
  · have he' : (1:ℝ) ≤ E.card := by exact_mod_cast card_pos.mpr h0
    have h1 : h ≤ 5*(d:ℝ)*g^2 := by
      have := (le_div_iff₀ hh).mp (he'.trans hc)
      linarith
    rw [vxWt,ite_eq_left h1,lfQ,lfQ,ite_eq_left (Nat.gcd_dvd_left _ _),
      ite_eq_left (Nat.gcd_dvd_right _ _)]
    refine (sum_le_sum (g:=fun _ => (|sfC a d|/((d:ℝ)*r^2))*(|sfC a d|/((d:ℝ)*s^2))) fun u _ => (le_abs_self _).trans ?_).trans ?_
    · rw [abs_mul]
      exact mul_le_mul (vxGB ha hd hr u) (vxGB ha hd hs u) (abs_nonneg _) (by positivity)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    unfold vxCoef
    change _ = 5*|sfC a d|^2/(h*d)/(g:ℝ)^2*((g:ℝ)/r)^2*((g:ℝ)/s)^2
    field_simp
  rw [not_nonempty_iff_eq_empty.mp h0,sum_empty]
  exact mul_nonneg (mul_nonneg (by unfold vxWt vxCoef;split <;> positivity) (lfQ0 _ _)) (lfQ0 _ _)

private lemma vxDom (A B : ℕ) (w : ℕ → ℝ) (hw : ∀ d, 0 ≤ w d)
    (F : ℕ → ℕ → ℝ) (hf : ∀ i ∈ Ioc A B, ∀ j ∈ Ioc A B,
      F i j ≤ w (i.gcd j)*lfQ (i.gcd j) i*lfQ (i.gcd j) j) :
    ∑ i ∈ Ioc A B, ∑ j ∈ Ioc A B, F i j ≤
      ∑ d ∈ Icc 1 B, w d*(∑ i ∈ Ioc A B, lfQ d i)*(∑ j ∈ Ioc A B, lfQ d j) := by
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm (s:=Ioc A B) (t:=Ioc A B)]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨h,hi''⟩ := mem_Ioc.mp hi
  have hi' : 0 < i := by omega
  have hd : i.gcd j ∈ Icc 1 B := mem_Icc.mpr
    ⟨Nat.gcd_pos_of_pos_left j hi',(Nat.le_of_dvd hi' (Nat.gcd_dvd_left i j)).trans hi''⟩
  refine (hf i hi j hj).trans ?_
  exact single_le_sum (f:=fun d => w d*lfQ d i*lfQ d j)
    (fun d _ => mul_nonneg (mul_nonneg (hw d) (lfQ0 _ _)) (lfQ0 _ _)) hd


private def vxRow (a d A B : ℕ) (u : ℚ) := ∑ r ∈ Ioc A B, vxG a u (d,r)
private lemma vxRowB {a d A B : ℕ} (ha : 0 < a) (hd : 0 < d) (hab : A ≤ B)
    {h L : ℝ} (hh : 0 < h) (hl : 0 < L) (hb : 5*d*L^2 ≤ h ∨ L ≤ (A:ℝ)+1)
    (F : Finset ℚ) (hf : ∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ 5/h) :
    (∑ u ∈ F, vxRow a d A B u ^ 2) ≤ (4*vxCoef a d h)*(6/L) := by
  have hw (g : ℕ) : 0 ≤ vxWt a d h g := by unfold vxWt vxCoef;split <;> positivity
  have hc : 0 ≤ vxCoef a d h := by unfold vxCoef;positivity
  have he : (∑ u ∈ F, vxRow a d A B u ^ 2) =
      ∑ r ∈ Ioc A B, ∑ s ∈ Ioc A B, ∑ u ∈ F, vxG a u (d,r)*vxG a u (d,s) := by
    simp_rw [vxRow,sq,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_comm
  rw [he]
  have hr (r : ℕ) (h : r ∈ Ioc A B) : 0 < r := lt_of_le_of_lt (Nat.zero_le A) (mem_Ioc.mp h).1
  refine (vxDom A B _ hw _ (fun r h1 s h2 => vxEntry ha hd (hr r h1) (hr s h2) hh F hf)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (vxSum hl hd hb B) (by positivity : 0 ≤ 4*vxCoef a d h))
  rw [mul_sum]
  refine sum_le_sum fun g hg => ?_
  have h0 := (mem_Icc.mp hg).1
  have ht := lfTail A B g h0 hab
  refine (mul_le_mul (mul_le_mul_of_nonneg_left ht (hw g)) ht
    (sum_nonneg (fun _ _ => lfQ0 _ _)) (mul_nonneg (hw g) (by positivity))).trans_eq ?_
  unfold vxWt vxY
  split
  · field_simp <;> ring
  · ring

private lemma vxTri {h : ℝ} (hh : 0 < h) (F : Finset ℚ) (s : Finset ℕ)
    (f : ℕ → ℚ → ℝ) (w : ℕ → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, h * (∑ u ∈ F, (f i u)^2) ≤ (w i)^2) :
    h*(∑ u ∈ F, (∑ i ∈ s, f i u)^2) ≤ (∑ i ∈ s, w i)^2 := by
  have h1 (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      h*(∑ u ∈ F, f i u * f j u) ≤ w i * w j := by
    apply le_of_sq_le_sq _ (mul_nonneg (hw i hi) (hw j hj))
    rw [mul_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq F (f i) (f j)) (sq_nonneg h)).trans ?_
    rw [sq h,mul_mul_mul_comm]
    exact mul_le_mul (hf i hi) (hf j hj) (by positivity) (sq_nonneg _)
  have he : (∑ u ∈ F, (∑ i ∈ s, f i u)^2) =
      ∑ i ∈ s, ∑ j ∈ s, ∑ u ∈ F, f i u * f j u := by
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [he,sq,sum_mul,mul_sum]
  exact sum_le_sum fun i hi => by rw [mul_sum,mul_sum];exact sum_le_sum (h1 i hi)

private lemma vxScale {d a : ℕ} (hd : 0 < d) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    h^(3/2:ℝ) * (4*vxCoef a d h * (6/(Real.sqrt h/(3*Real.sqrt d*t^2)))) =
      360*(t*vxW a d)^2 := by
  have he : h^(3/2:ℝ) = h*Real.sqrt h := by
    rw [Real.sqrt_eq_rpow,show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hh,Real.rpow_one]
  rw [he,vxCoef,mul_pow t,vxW,div_pow,vxP2]
  have hp : 0 < Real.sqrt d := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

private lemma vxRowScaled {a d A B : ℕ} (ha : 0 < a) (hd : 0 < d) (hab : A ≤ B)
    {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (hb : t = 1 ∨ Real.sqrt h ≤ ((A:ℝ)+1)*t^2)
    (F : Finset ℚ) (hf : ∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ 5/h) :
    h^(3/2:ℝ)*(∑ u ∈ F, vxRow a d A B u ^ 2) ≤ (20*(t*vxW a d))^2 := by
  let L := Real.sqrt h/(3*Real.sqrt d*t^2)
  have hl : 0 < L := by unfold L;positivity
  have h1 : 5*d*L^2 ≤ h ∨ L ≤ (A:ℝ)+1 := by
    rcases hb with h2|h2
    · left
      unfold L
      rw [h2,one_pow,mul_one,div_pow,mul_pow,Real.sq_sqrt hh.le,Real.sq_sqrt (by positivity)]
      field_simp
      norm_num
    · right
      have h3 := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ d by exact_mod_cast hd)
      unfold L
      rw [div_le_iff₀ (by positivity)]
      exact h2.trans (by gcongr;exact le_mul_of_one_le_left (by positivity) (by linarith))
  refine (mul_le_mul_of_nonneg_left (vxRowB ha hd hab hh hl h1 F hf)
    (by positivity : 0 ≤ h^(3/2:ℝ))).trans ?_
  unfold L
  rw [vxScale hd hh ht,mul_pow (20:ℝ)]
  gcongr
  norm_num


private def vxRect (a D R : ℕ) (u : ℚ) :=
  ∑ d ∈ Ioc 0 D, ∑ r ∈ Ioc 0 R, vxG a u (d,r)
private lemma vxLimit {a : ℕ} (ha : 0 < a) (u : ℚ) :
    Tendsto (fun N => vxRect a N N u) atTop (𝓝 (∑' p, vxG a u p)) := by
  have ht : Tendsto (fun N : ℕ => range (N+1) ×ˢ range (N+1)) atTop atTop := by
    refine tendsto_atTop.mpr fun s => ?_
    filter_upwards [eventually_ge_atTop (s.sup fun p => max p.1 p.2)] with N hn
    intro p hp
    have h := (le_sup (f:=fun p : ℕ × ℕ => max p.1 p.2) hp).trans hn
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (max_le_iff.mp h).1),
      mem_range.mpr (Nat.lt_succ_of_le (max_le_iff.mp h).2)⟩
  have hs := (vxGS a ha u).hasSum
  apply (hs.comp ht).congr'
  refine Eventually.of_forall fun N => ?_
  simp only [Function.comp_apply,sum_product,vxRect]
  have hi : Ioc 0 N ⊆ range (N+1) :=
    fun i h => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp h).2)
  symm
  refine (sum_congr rfl (fun d _ => sum_subset hi (f:=fun r => vxG a u (d,r)) ?_)).trans
    (sum_subset hi ?_)
  · intro r hr h
    have h1 := mem_range.mp hr
    have h2 : r = 0 := by simp only [mem_Ioc] at h;omega
    simp [vxG,h2]
  · intro d hd h
    have h1 := mem_range.mp hd
    have h2 : d = 0 := by simp only [mem_Ioc] at h;omega
    simp [vxG,h2]

private lemma vxCut {A B C : ℕ} (h1 : A ≤ B) (h2 : B ≤ C) (f : ℕ → ℝ) :
    (∑ i ∈ Ioc A C, f i) = (∑ i ∈ Ioc A B, f i) + (∑ i ∈ Ioc B C, f i) := by
  have he : Ioc A C = Ioc A B ∪ Ioc B C := by ext i;simp only [mem_Ioc,mem_union];omega
  rw [he,sum_union]
  exact disjoint_left.mpr fun i h h' => (not_lt_of_ge (mem_Ioc.mp h).2) (mem_Ioc.mp h').1
private def vxCutoff (D R d : ℕ) := if d ≤ D then R else 0
private lemma vxDiff {D R N : ℕ} (hd : D ≤ N) (hr : R ≤ N) (a : ℕ) (u : ℚ) :
    vxRect a N N u - vxRect a D R u =
      ∑ d ∈ Ioc 0 N, vxRow a d (vxCutoff D R d) N u := by
  rw [vxRect,vxRect,vxCut D.zero_le hd,vxCut D.zero_le hd (fun d => vxRow a d (vxCutoff D R d) N u)]
  rw [add_sub_right_comm,← sum_sub_distrib]
  congr 1
  · refine sum_congr rfl fun d h => ?_
    rw [vxCut R.zero_le hr,vxRow,vxCutoff,ite_eq_left (mem_Ioc.mp h).2,add_sub_cancel_left]
  · refine sum_congr rfl fun d h => ?_
    rw [vxRow,vxCutoff,ite_eq_right (not_le.mpr (mem_Ioc.mp h).1)]

private def vxRate (t : ℝ) (D d : ℕ) := if d ≤ D then t else 1
private lemma vxSmall {a : ℕ} (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D → ∃ t : ℝ, 0 < t ∧
    ∀ N : ℕ, D ≤ N →
      (∑ d ∈ Ioc 0 N, 20*(vxRate t D d*vxW a d)) ≤ Real.sqrt ε := by
  have hs := vxWS a ha
  have he' : 0 < Real.sqrt ε/40 := by positivity
  obtain ⟨s,hs'⟩ := (summable_iff_vanishing_norm.mp hs) _ he'
  refine ⟨s.sup id + 1,by omega,?_⟩
  intro D hD
  let W := ∑ d ∈ Ioc 0 D, vxW a d
  have hw : 0 ≤ W := sum_nonneg fun _ _ => vxW0 _ _
  let t := Real.sqrt ε/40/(W+1)
  have ht : 0 < t := by unfold t;positivity
  refine ⟨t,ht,?_⟩
  intro N hN
  have h : Disjoint (Ioc D N) s := by
    refine disjoint_left.mpr fun d hd hds => ?_
    have h1 : d ≤ s.sup id := le_sup (f:=id) hds
    have h2 := (mem_Ioc.mp hd).1
    omega
  have h1 : (∑ d ∈ Ioc D N, vxW a d) ≤ Real.sqrt ε/40 := by
    have h2 := hs' (Ioc D N) h
    rw [Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans h2.le
  have h2 : t*W ≤ Real.sqrt ε/40 :=
    (mul_le_mul_of_nonneg_left (show W ≤ W+1 by linarith) ht.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  have heq : (∑ d ∈ Ioc 0 N, 20*(vxRate t D d*vxW a d)) =
      20*(t*W + ∑ d ∈ Ioc D N, vxW a d) := by
    rw [← mul_sum,vxCut D.zero_le hN]
    congr 2
    · unfold W
      rw [mul_sum]
      exact sum_congr rfl fun d hd => by rw [vxRate,ite_eq_left (mem_Ioc.mp hd).2]
    · exact sum_congr rfl fun d hd => by rw [vxRate,ite_eq_right (not_le.mpr (mem_Ioc.mp hd).1),one_mul]
  rw [heq]
  linarith

private lemma vxLarge {t : ℝ} (ht : 0 < t) :
    ∀ᶠ h : ℝ in atTop, Real.sqrt h ≤ ((↑⌊h^(51/100:ℝ)⌋₊:ℝ)+1)*t^2 := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/100)).eventually (eventually_ge_atTop (1/t^2))]
    with h hh h1
  have h0 : 0 < h := by linarith
  change 1/t^2 ≤ h^(1/100:ℝ) at h1
  have h2 := (div_le_iff₀ (by positivity)).mp h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one _).le (sq_nonneg t))
  rw [Real.sqrt_eq_rpow,show (51/100:ℝ) = 1/2+1/100 by norm_num,Real.rpow_add h0,mul_assoc]
  exact le_mul_of_one_le_right (by positivity) h2


private lemma vxFinite {a D R : ℕ} (ha : 0 < a) {h t ε : ℝ} (he : 0 < ε)
    (hh : 0 < h) (ht : 0 < t) (hb : Real.sqrt h ≤ ((R:ℝ)+1)*t^2)
    (hw : ∀ N : ℕ, D ≤ N → (∑ d ∈ Ioc 0 N, 20*(vxRate t D d*vxW a d)) ≤ Real.sqrt ε)
    (F : Finset ℚ) (hf : ∀ u ∈ F, 0 < u ∧ (u:ℝ) ≤ 5/h) :
    h^(3/2:ℝ)*(∑ u ∈ F, (vxRect a D R u - (∑' p, vxG a u p))^2) ≤ ε := by
  have hl : Tendsto (fun N => h^(3/2:ℝ)*(∑ u ∈ F, (vxRect a N N u - vxRect a D R u)^2))
      atTop (𝓝 (h^(3/2:ℝ)*(∑ u ∈ F, (vxRect a D R u - (∑' p, vxG a u p))^2))) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun u _ => ?_)
    rw [sub_sq_comm]
    exact ((vxLimit ha u).sub tendsto_const_nhds).pow 2
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_ge_atTop D,eventually_ge_atTop R] with N hd hr
  have ht' (d : ℕ) : 0 < vxRate t D d := by unfold vxRate;split <;> positivity
  have hw' (d : ℕ) (_ : d ∈ Ioc 0 N) : 0 ≤ 20*(vxRate t D d*vxW a d) :=
    mul_nonneg (by norm_num) (mul_nonneg (ht' d).le (vxW0 _ _))
  simp_rw [vxDiff hd hr]
  refine (vxTri (by positivity : 0 < h^(3/2:ℝ)) F (Ioc 0 N)
    (fun d => vxRow a d (vxCutoff D R d) N) _ hw' ?_).trans
      ((pow_le_pow_left₀ (sum_nonneg hw') (hw N hd) 2).trans_eq (Real.sq_sqrt he.le))
  intro d h'
  have h1 : vxCutoff D R d ≤ N := by unfold vxCutoff;split <;> omega
  refine vxRowScaled ha (mem_Ioc.mp h').1 h1 hh (ht' d) ?_ F hf
  unfold vxRate vxCutoff
  split
  · exact Or.inr hb
  · exact Or.inl rfl

private def vxQ (a D : ℕ) (h : ℝ) (u : ℚ) :=
  if 0 < u ∧ (u:ℝ) ≤ 5/h then
    (vxRect a D ⌊h^(51/100:ℝ)⌋₊ u - (∑' p, vxG a u p))^2 else 0

private lemma vxDone {a : ℕ} (ha : 0 < a) {ε : ℝ} (he : 0 < ε) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
    ∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
      Summable (vxQ a D h) ∧ h^(3/2:ℝ)*(∑' u, vxQ a D h u) ≤ ε := by
  obtain ⟨D₀,hD,H⟩ := vxSmall ha he
  refine ⟨D₀,hD,?_⟩
  intro D hd
  obtain ⟨t,ht,hw⟩ := H D hd
  obtain ⟨h₀,hb⟩ := eventually_atTop.mp (vxLarge ht)
  refine ⟨max 2 h₀,le_max_left _ _,?_⟩
  intro h h'
  obtain ⟨hh,h1⟩ := max_le_iff.mp h'
  have h0 : 0 < h := by linarith
  have hn : 0 ≤ vxQ a D h := by intro u;unfold vxQ;split <;> positivity
  have hF (F : Finset ℚ) : (∑ u ∈ F, vxQ a D h u) ≤ ε/h^(3/2:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    unfold vxQ
    rw [← sum_filter]
    exact vxFinite ha he h0 ht (hb h h1) hw _ (fun u hu => (mem_filter.mp hu).2)
  have hs := summable_of_sum_le hn hF
  refine ⟨hs,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  exact le_of_tendsto hs.hasSum (Eventually.of_forall hF)


end

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SF6 : (let μ : ℕ → ℝ := fun r => (ArithmeticFunction.moebius r:ℝ)
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let g : ℕ → ℚ → ℕ × ℕ → ℝ := fun a u p =>
 if 0 < p.1 ∧ 0 < p.2 ∧ (u/(a:ℚ)).den ∣ p.1*p.2^2 then
   c a p.1 * μ p.2 / ((a:ℝ)*(p.1:ℝ)*(p.2:ℝ)^2) else 0
let V : ℕ → ℚ → ℝ := fun a u => ∑' p, g a u p
∀ a : ℕ, 0 < a →
(∀ u : ℚ, 0 < u → Summable (fun p => |g a u p|)) ∧
∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ h₀ : ℝ, 2 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
let T : ℚ → ℝ := fun u => ∑ d ∈ Finset.Icc 1 D,
 ∑ r ∈ Finset.Icc 1 ⌊h^(51/100:ℝ)⌋₊, g a u (d,r)
let Q : ℚ → ℝ := fun u => if 0 < u ∧ (u:ℝ) ≤ 5/h then (T u-V a u)^2 else 0
Summable Q ∧ h^(3/2:ℝ)*(∑' u, Q u) ≤ ε) := by
  intro mu c g V a ha
  refine ⟨fun u _ => (vxGS a ha u).abs,?_⟩
  intro ε he
  have heq (n : ℕ) : Icc 1 n = Ioc 0 n := by
    ext i;simp only [mem_Icc,mem_Ioc];omega
  simp_rw [heq]
  exact vxDone ha he
