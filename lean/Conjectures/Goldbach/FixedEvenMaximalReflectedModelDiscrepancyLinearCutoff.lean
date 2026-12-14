import Mathlib
import Conjectures.Goldbach.KcOmegaFundamentalSieve
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.PrimeDistributionChebyshev
import Conjectures.Goldbach.KcTargetThm12Asymptotic.PrimeAP
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloor

open Finset Real Filter
open scoped Classical
noncomputable section
namespace RefCut

def ap (L U q a : ℕ) := (Ico L U).filter (fun m => m % q = a % q)
def rho (q p : ℕ) := if p ∣ q then 0 else (1 : ℕ)
def cls (q p : ℕ) : Finset ℕ := if p ∣ q then ∅ else {0}
def cof (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)
def den (q : ℕ) (Y : Finset ℕ) := ∏ p ∈ Y, (1 - (rho q p : ℝ) / p)
def rough (Y : Finset ℕ) (m : ℕ) := ∀ p ∈ Y, ¬p ∣ m
def emb : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
lemma res (m p : ℕ) (hp : 0 < p) :
    (emb m % (p : ℤ)).toNat = 0 ↔ p ∣ m := by
  change ((m : ℤ) % p).toNat = 0 ↔ _
  rw [← Int.natCast_mod, Int.toNat_natCast, Nat.dvd_iff_mod_eq_zero]

lemma local_count (L U q a d : ℕ) (hL : 0 < L) (hq : 0 < q) (hd : Squarefree d) :
    ∃ e : ℝ, |e| ≤ (∏ p ∈ d.primeFactors, (rho q p : ℝ)) ∧
    (((((ap L U q a).map emb).filter (fun m => ∀ p ∈ d.primeFactors,
        (m % (p:ℤ)).toNat ∈ cls q p)).card : ℝ) =
      ((U-L : ℕ) : ℝ) / q * (∏ p ∈ d.primeFactors, (rho q p : ℝ)) / d + e) := by
  rw [filter_map, card_map]
  by_cases h : q.Coprime d
  · have hn (p) (hp : p ∈ d.primeFactors) : ¬p ∣ q := by
      intro hq'
      exact Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, Nat.prime_of_mem_primeFactors hp, hq', Nat.dvd_of_mem_primeFactors hp⟩ h
    rw [prod_eq_one (fun p hp => by simp [rho, hn p hp]), mul_one, div_div,
        ← Nat.cast_mul]
    let c := (Nat.chineseRemainder h a 0).val
    have hcrt := (Nat.chineseRemainder h a 0).property
    have he : ((ap L U q a).filter fun m => ∀ p ∈ d.primeFactors,
        (emb m % (p:ℤ)).toNat ∈ cls q p) = ap L U (q*d) c := by
      ext m
      simp only [ap, mem_filter, and_assoc]
      refine and_congr_right fun hm => ?_
      have hm0 := (hL.trans_le (mem_Ico.mp hm).1).ne'
      change (Nat.ModEq q m a ∧ _) ↔ Nat.ModEq (q*d) m c
      rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
      refine and_congr ⟨fun t => t.trans hcrt.1.symm, fun t => t.trans hcrt.1⟩ ?_
      have ha : Nat.ModEq d m c ↔ d ∣ m :=
        (show Nat.ModEq d m c ↔ Nat.ModEq d m 0 from
          ⟨fun t => t.trans hcrt.2, fun t => t.trans hcrt.2.symm⟩).trans Nat.modEq_zero_iff_dvd
      rw [ha]
      have hdv := Nat.prod_primeFactors_dvd_iff (n := d) hm0
      rw [Nat.prod_primeFactors_of_squarefree hd] at hdv
      rw [hdv]
      refine forall_congr' fun p => forall_congr' fun hp => ?_
      simp only [cls, if_neg (hn p hp), mem_singleton, res m p (Nat.prime_of_mem_primeFactors hp).pos]
      simp [Nat.mem_primeFactors, Nat.prime_of_mem_primeFactors hp, hm0]
    erw [he]
    have hqd := Nat.mul_pos hq (Nat.pos_of_ne_zero hd.ne_zero)
    have hh := AlpogeAquilaCutoffGap.abs_card_Ico_mod_sub_le L U (q*d) (c % (q*d))
      hqd (Nat.mod_lt _ hqd)
    rw [Nat.card_Ico] at hh
    exact ⟨_, hh, (add_sub_cancel _ _).symm⟩
  · obtain ⟨p,hp,hpq,hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.ne_zero⟩
    rw [prod_eq_zero hmem (by simp [rho, hpq]), filter_eq_empty_iff.mpr (by
      intro m _ ht
      simpa [cls, hpq] using ht p hmem)]
    exact ⟨0, by simp, by simp⟩

def primes (z : ℕ) := (range (z+1)).filter Nat.Prime

lemma sieve : ∃ B : ℝ, 0 < B ∧ ∀ (L U q a z : ℕ) (R : ℝ),
    0 < L → L < U → 0 < q → a.Coprime q → 2 ≤ z → (z : ℝ) < R →
    |(((ap L U q a).filter (rough (primes z))).card : ℝ) -
      ((U-L : ℕ) : ℝ) / q * den q (primes z)| ≤
      B * (((U-L : ℕ) : ℝ) / q * den q (primes z) *
        exp (-(log R / log z)) + R * log R) := by
  obtain ⟨B,hB,H⟩ := Conjectures.Goldbach.KcOmegaFundamentalSieve
  refine ⟨B,hB,?_⟩
  intro L U q a z R hL hlu hq hc hz hR
  have hu := Nat.sub_pos_of_lt hlu
  have hh := H z R (rho q) (cls q) ((ap L U q a).map emb) (((U-L : ℕ) : ℝ) / q)
    (by exact_mod_cast hz) hR (by positivity) (by
      intro p hp _
      have := hp.two_le
      by_cases hd : p ∣ q <;> simp [cls,rho,hd] <;> omega)
    (fun d hd _ _ => local_count L U q a d hL hq hd)
  dsimp only at hh
  rw [Nat.floor_natCast, filter_map, card_map] at hh
  have he : ((ap L U q a).filter ((fun m : ℤ => ∀ p ∈ primes z,
      (m % (p : ℤ)).toNat ∉ cls q p) ∘ emb)) = (ap L U q a).filter (rough (primes z)) := by
    apply filter_congr
    intro m hm
    have hm' : Nat.ModEq q m a := (mem_filter.mp hm).2
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    have hp' := (mem_filter.mp hp).2
    by_cases hd : p ∣ q
    · have hn : ¬p ∣ m := fun h => Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p,hp',(hm'.dvd_iff hd).mp h,hd⟩ hc
      simp [cls,hd,hn]
    · simp only [cls, if_neg hd, mem_singleton, res m p hp'.pos]
  unfold primes at he
  erw [he] at hh
  exact hh

def mult (Y : Finset ℕ) := ∏ p ∈ Y, (cof p)⁻¹

lemma cofp {p : ℕ} (hp : p.Prime) : 0 < cof p := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)

lemma multp (z : ℕ) : 0 < mult (primes z) :=
  prod_pos fun _ h => inv_pos.mpr (cofp (mem_filter.mp h).2)

lemma den_bounds (q z : ℕ) : 0 ≤ den q (primes z) ∧ den q (primes z) ≤ 1 := by
  have hn : ∀ p ∈ primes z, 0 ≤ 1 - (rho q p : ℝ) / p := by
    intro p hp
    by_cases h : p ∣ q
    · simp [rho,h]
    · simpa [rho,h,cof] using (cofp (mem_filter.mp hp).2).le
  exact ⟨prod_nonneg hn, prod_le_one₀ hn (fun p _ => sub_le_self _ (by positivity))⟩

lemma pf_count {q : ℕ} (hq : 0 < q) :
    (q.primeFactors.card : ℝ) ≤ 2 * log q := by
  have hl : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hp (p) (h : p ∈ q.primeFactors) : (2 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have hh : (q.primeFactors.card : ℝ) * (1/2) ≤ log q := by
    calc
      _ = ∑ _p ∈ q.primeFactors, (1/2 : ℝ) := by simp
      _ ≤ ∑ p ∈ q.primeFactors, log (p : ℝ) :=
        sum_le_sum fun p h => hl.trans (log_le_log (by norm_num) (hp p h))
      _ = log (∏ p ∈ q.primeFactors, (p : ℝ)) :=
        (log_prod (fun p h => by linarith [hp p h])).symm
      _ ≤ log q := log_le_log (prod_pos fun p h => by linarith [hp p h])
        (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hq q.prod_primeFactors_dvd)
  linarith

lemma tail (s : Finset ℕ) (E : ℝ) (hE : 0 < E)
    (hs : ∀ p ∈ s, p.Prime ∧ E ≤ (p : ℝ)) :
    (∏ p ∈ s, cof p) ≤ 1 ∧ 1 - (∏ p ∈ s, cof p) ≤ (s.card : ℝ) / E := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hn ih =>
    obtain ⟨hp,he⟩ := hs p (mem_insert_self _ _)
    obtain ⟨h1,h2⟩ := ih (fun l hl => hs l (mem_insert_of_mem hl))
    rw [prod_insert hn,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,add_div]
    have hp0 := cofp hp
    have h3 := one_div_le_one_div_of_le hE he
    unfold cof at hp0 ⊢
    constructor
    · exact (mul_le_of_le_one_right hp0.le h1).trans (sub_le_self _ (by positivity))
    · unfold cof at h1 h2
      nlinarith [mul_le_of_le_one_right (show (0:ℝ) ≤ 1 / p by positivity) h1]

lemma density (q z : ℕ) (hq : 0 < q) :
    mult (primes z) * den q (primes z) * q.totient =
      (q : ℝ) * ∏ p ∈ q.primeFactors \ primes z, cof p := by
  have ht : (q.totient : ℝ) = (q:ℝ) * ∏ p ∈ q.primeFactors, cof p := by
    have hh := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    simpa [cof, one_div] using hh
  have he : mult (primes z) * den q (primes z) =
      ∏ p ∈ q.primeFactors ∩ primes z, (cof p)⁻¹ := by
    unfold mult den
    rw [← prod_mul_distrib, inter_comm, ← filter_mem_eq_inter, prod_filter]
    apply prod_congr rfl
    intro p hp
    have hp' := (mem_filter.mp hp).2
    by_cases hd : p ∣ q
    · simp [rho,hd,Nat.mem_primeFactors,hp',hq.ne']
    · simp only [rho,if_neg hd,Nat.cast_one]
      change (cof p)⁻¹ * cof p = _
      simp [Nat.mem_primeFactors,hd,(cofp hp').ne']
  have hs : q.primeFactors \ (q.primeFactors ∩ primes z) = q.primeFactors \ primes z := by ext; simp
  rw [ht,he,prod_inv_distrib,← prod_sdiff (inter_subset_left (s₁ := q.primeFactors) (s₂ := primes z)) (f := cof),hs]
  have hne : (∏ p ∈ q.primeFactors ∩ primes z, cof p) ≠ 0 :=
    (prod_pos (fun p hp => cofp (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1))).ne'
  field_simp


lemma density_err (q z : ℕ) (hq : 0 < q) (L E W : ℝ) (hL : 1 ≤ L)
    (hlog : log q ≤ L) (he : 4*L ≤ E) (hz : ∀ p : ℕ, z < p → E ≤ (p : ℝ))
    (hc : mult (primes z) ≤ L) (hw : 0 ≤ W) :
    |W * (mult (primes z) * den q (primes z)) - W * q / q.totient| ≤
        4 * W * L^2 / E := by
  have hE : 0 < E := by linarith
  let s := q.primeFactors \ primes z
  let P := ∏ p ∈ s, cof p
  have hcard : (s.card : ℝ) ≤ 2*L := by
    exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans
      ((pf_count hq).trans (by linarith))
  obtain ⟨h1,h2⟩ := tail s E hE (by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hp
    have hp' := Nat.prime_of_mem_primeFactors ha
    exact ⟨hp',hz p (by simpa [primes,hp'] using hb)⟩)
  have h3 : 1-P ≤ 2*L/E := h2.trans (div_le_div_of_nonneg_right hcard hE.le)
  have h4 : 1/2 ≤ P := by linarith [(div_le_iff₀ hE).mpr (by linarith : 2*L ≤ 1/2*E)]
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hp : 0 < P := by linarith
  let V := mult (primes z) * den q (primes z)
  have hV : V ≤ L := (mul_le_of_le_one_right (multp z).le (den_bounds q z).2).trans hc
  have heq : (q : ℝ) / q.totient * P = V := by
    rw [div_mul_eq_mul_div,div_eq_iff ht.ne']
    exact (density q z hq).symm
  have hqf : (q : ℝ) / q.totient ≤ 2*L := by
    nlinarith [show 0 ≤ (q : ℝ) / q.totient by positivity]
  change |W * V - _| ≤ _
  rw [← heq, mul_div_assoc, show W * ((q:ℝ) / q.totient * P) - W * ((q:ℝ) / q.totient)
      = -(W * ((q:ℝ) / q.totient) * (1-P)) by ring, abs_neg, abs_of_nonneg
        (mul_nonneg (by positivity) (sub_nonneg.mpr h1))]
  calc
    _ ≤ W * (2 * L) * (2 * L / E) := by gcongr
    _ = _ := by ring

open AnalyticNumberTheory.PrimeDistribution

lemma mult_le (z : ℕ) (T : ℝ) (hz : 2 ≤ z) (ht : 1 ≤ T) (hzT : (z : ℝ) ≤ exp T)
    (hc : exp (2*mertensOneBound + 1 + eulerMascheroniConstant) ≤ T) :
    mult (primes z) ≤ T^2 := by
  let P := ∏ p ∈ Nat.primesLE ⌊exp T⌋₊, (1 - (p : ℝ)⁻¹)
  have hsub : primes z ⊆ Nat.primesLE ⌊exp T⌋₊ := by
    intro p hp
    simp only [primes,mem_filter,mem_range,Nat.mem_primesLE] at *
    exact ⟨le_trans (by omega : p ≤ z) (Nat.le_floor hzT),hp.2⟩
  have hpos (p) (hp : p ∈ Nat.primesLE ⌊exp T⌋₊) : 0 < 1 - (p : ℝ)⁻¹ := by
    simpa [cof,one_div] using cofp (Nat.mem_primesLE.mp hp).2
  have hp : 0 < P := prod_pos hpos
  have hle : mult (primes z) ≤ P⁻¹ := by
    unfold mult P
    rw [← prod_inv_distrib]
    simp only [cof,one_div]
    apply prod_le_prod_of_subset_of_one_le₀ hsub (fun p h => (inv_pos.mpr (hpos p (hsub h))).le)
    intro p h _
    exact one_le_inv₀ (hpos p h) |>.mpr (sub_le_self _ (by positivity))
  have h2 : (2 : ℝ) ≤ exp T := le_trans (by exact_mod_cast hz) hzT
  have h := abs_log_mertens_three_sub_le h2
  rw [log_exp] at h
  have hB := mertensOneBound_pos
  have h1 := (abs_le.mp h).1
  have h3 : (2*mertensOneBound+1)/T ≤ 2*mertensOneBound+1 :=
    div_le_self (by linarith) ht
  have h4 := log_le_log (exp_pos _) hc
  rw [log_exp] at h4
  apply hle.trans
  apply (log_le_log_iff (by positivity) (pow_pos (by linarith : 0 < T) 2)).mp
  rw [log_inv,log_pow]
  norm_num
  unfold P
  linarith

structure Data (x z : ℕ) (L E R : ℝ) : Prop where
  xlarge : 3 ≤ x
  logx : log (x : ℝ) = L
  Lone : 2 ≤ L
  Ebig : 4 * L ≤ E
  ztwo : 2 ≤ z
  zbig : ∀ p : ℕ, z < p → E ≤ (p : ℝ)
  zlt : (z : ℝ) < R
  Rle : R ≤ sqrt x
  logR : log R ≤ L
  esmall : exp (-(log R / log z)) ≤ 1/E
  cle : mult (primes z) ≤ L

lemma params (κ A : ℝ) (hk : 0 < κ) (ha : 0 < A) :
    ∀ᶠ x : ℕ in atTop,
      let L := log (x : ℝ)
      let T := L ^ (1/10 : ℝ)
      let z := ⌈exp T⌉₊ - 1
      let E := L^A * L^3
      Data x z L E (exp (T^2)) ∧ E ≤ (x:ℝ)^κ := by
  have ht : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).comp ht
  have hA : 0 < A+3 := by linarith
  have hh := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/10 by norm_num)).bound
    (show 0 < 1/(A+3) by positivity)
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop 2),
    ht'.eventually (eventually_ge_atTop 2), ht.eventually hh,
    ht'.eventually (eventually_ge_atTop (exp (2*mertensOneBound + 1 + eulerMascheroniConstant))),
    ht'.eventually (eventually_ge_atTop (1/κ))] with x hx hl ht2 hsmall hc hk'
  let L := log (x:ℝ)
  let T := L ^ (1/10 : ℝ)
  let z := ⌈exp T⌉₊ - 1
  let E := L^A * L^3
  change 2 ≤ L at hl
  change 2 ≤ T at ht2
  change 1/κ ≤ T at hk'
  have hl0 : 0 < L := by linarith
  have ht0 : 0 < T := by linarith
  have hx0 : 0 < (x:ℝ) := by positivity
  have hpow : T^10 = L := by
    unfold T
    rw [← rpow_mul_natCast hl0.le]
    norm_num
  have hs : T^2 ≤ L/2 := by
    have h8 : 2 ≤ T^8 := le_trans ht2 (le_self_pow₀ (by linarith) (by decide))
    nlinarith only [mul_le_mul_of_nonneg_left h8 (sq_nonneg T),hpow]
  have he : E ≤ exp T := by
    change ‖log L‖ ≤ 1/(A+3) * ‖T‖ at hsmall
    rw [norm_eq_abs,norm_eq_abs,abs_of_pos ht0,abs_of_nonneg (log_nonneg (by linarith))] at hsmall
    rw [one_div,inv_mul_eq_div,le_div_iff₀ hA] at hsmall
    unfold E
    rw [← Real.rpow_natCast L 3, ← rpow_add hl0, rpow_def_of_pos hl0]
    exact exp_le_exp.mpr (by norm_num; exact hsmall)
  have he4 : 4*L ≤ E := by
    have ha' := Real.one_le_rpow (show 1 ≤ L by linarith) ha.le
    exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right (show 4 ≤ L^2 by nlinarith) hl0.le] :
      4*L ≤ L^3) (le_mul_of_one_le_left (by positivity) ha')
  have hceil := Nat.le_ceil (exp T)
  have hz : 2 ≤ z := by
    have h : (3 : ℝ) ≤ (⌈exp T⌉₊ : ℝ) := by linarith
    have : 3 ≤ ⌈exp T⌉₊ := by exact_mod_cast h
    omega
  have hzT : (z : ℝ) ≤ exp T := by
    unfold z
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (exp_pos T).le]
  have hzl : 0 < log (z:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < z))
  have hzl' := log_le_log (by positivity) hzT
  rw [log_exp] at hzl'
  have htk : T ≤ L * κ := by
    have h := (div_le_iff₀ hk).mp hk'
    nlinarith [mul_le_mul_of_nonneg_left h ht0.le,mul_le_mul_of_nonneg_right hs hk.le,
      mul_pos hl0 hk]
  refine ⟨⟨hx,rfl,hl,he4,hz,fun p h => he.trans (hceil.trans (by exact_mod_cast
    (by change z < p at h; omega : ⌈exp T⌉₊ ≤ p))),hzT.trans_lt (exp_lt_exp.mpr (by nlinarith)),?_,?_,?_,?_⟩,?_⟩
  · rw [Real.sqrt_eq_rpow, rpow_def_of_pos hx0]
    exact exp_le_exp.mpr (by change T^2 ≤ L*(1/2); linarith)
  · rw [log_exp]; linarith
  · rw [log_exp, exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by linarith : 0 < E)
    exact he.trans (exp_le_exp.mpr ((le_div_iff₀ hzl).mpr (by nlinarith)))
  · exact (mult_le z T hz (by linarith) hzT hc).trans (by linarith)
  · rw [rpow_def_of_pos hx0]
    exact he.trans (exp_le_exp.mpr htk)

def psum (l u q a : ℕ) :=
  ∑ m ∈ (ap l u q a).filter Nat.Prime, log (m : ℝ)
def cnt (l u q a z : ℕ) : ℝ :=
  ((ap l u q a).filter (rough (primes z))).card
def large (a z : ℕ) := a.primeFactors.filter (z < ·)
def bad (a z q : ℕ) := ∑ p ∈ large a z, if p ∣ q then (1:ℝ) else 0

lemma reflect (x l r q z : ℕ) (S : ℝ) (hr : r ≤ x) :
    (∑ n ∈ (Ioc l r).filter (fun n => q ∣ n),
      ((if (2*x-n).Prime then log (2*x-n : ℕ) / S else 0) -
        (if rough (primes z) (2*x-n) then mult (primes z)/S else 0))) =
    (psum (2*x-r) (2*x-l) q (2*x) - mult (primes z) * cnt (2*x-r) (2*x-l) q (2*x) z) / S := by
  have he : ∀ f : ℕ → ℝ, (∑ n ∈ (Ioc l r).filter (fun n => q ∣ n), f (2*x-n)) =
      ∑ m ∈ ap (2*x-r) (2*x-l) q (2*x), f m := by
    intro f
    apply sum_bij' (fun n _ => 2*x-n) (fun m _ => 2*x-m)
    · intro n hn
      simp only [mem_filter,mem_Ioc] at hn
      refine mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩
      apply (Nat.modEq_iff_dvd' (by omega : 2*x-n ≤ 2*x) (n := q)).mpr
      rw [Nat.sub_sub_self (by omega : n ≤ 2*x)] <;> exact hn.2
    · intro m hm
      simp only [ap,mem_filter,mem_Ico] at hm
      exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega), (Nat.modEq_iff_dvd' (by omega : m ≤ 2*x)).mp hm.2⟩
    · intro n hn; simp only [mem_filter,mem_Ioc] at hn; omega
    · intro m hm; simp only [ap,mem_filter,mem_Ico] at hm; omega
    · intros; rfl
  rw [he (fun m => (if m.Prime then log m / S else 0) -
    (if rough (primes z) m then mult (primes z)/S else 0)),sum_sub_distrib,
    ← sum_filter,← sum_filter,← sum_div,sum_const,nsmul_eq_mul,sub_div]
  unfold psum cnt
  ring

lemma qbounds {x z q : ℕ} {L E R : ℝ} (h : Data x z L E R)
    (hq : 0 < q) (hqe : (q : ℝ) * E ≤ sqrt x) :
    q < x ∧ sqrt x ≤ (x : ℝ) / q / E ∧ 1 ≤ (x : ℝ) / q := by
  have hx := h.xlarge
  have hL := h.Lone
  have hE := h.Ebig
  have he : 0 < E := by linarith
  have hq' : 0 < (q:ℝ) := by positivity
  have hx' : (3:ℝ) ≤ x := by exact_mod_cast hx
  have hs := Real.sq_sqrt (Nat.cast_nonneg x)
  have hq1 : (q:ℝ) < (x:ℝ) := by nlinarith [show sqrt x < x by nlinarith]
  refine ⟨by exact_mod_cast hq1,?_,(one_le_div hq').mpr hq1.le⟩
  rw [le_div_iff₀ he,le_div_iff₀ hq']
  nlinarith only [hs,mul_le_mul_of_nonneg_left hqe (sqrt_nonneg (x:ℝ))]

lemma prime_estimate :
    ∃ D : ℝ, 0 < D ∧ ∀ (x q l u : ℕ) (L : ℝ),
    3 ≤ x → 0 < q → q < x → l ≤ u → u ≤ 2*x → log x = L → 2 ≤ L → (2*x).Coprime q →
    |psum l u q (2*x) - ((u-l : ℕ):ℝ) / q.totient| ≤ D * sqrt x * L^2 := by
  obtain ⟨D,hD,H⟩ := KcThm12.theta_ap_interval
  refine ⟨8*D,by positivity,?_⟩
  intro x q l u L hx hq hqx hlu hu hl hL hc
  by_cases hu0 : u = 0
  · have : l = 0 := by omega
    simp [psum,ap,this,hu0]
    positivity
  have h := H q (2*x) l (u-1) (2*x) hq hc (by omega) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at h
  have hh : ((ap l u q (2*x)).filter Nat.Prime) =
      (Icc l (u-1)).filter (fun p => p.Prime ∧ p % q = (2*x) % q) := by
    ext p
    simp only [ap,mem_filter,mem_Icc,mem_Ico]
    have he : p < u ↔ p ≤ u-1 := by omega
    rw [he]; tauto
  unfold psum
  rw [hh]
  apply h.trans
  push_cast
  have hs : sqrt (2*x) ≤ 2 * sqrt x := by
    rw [sqrt_mul (by norm_num)]
    gcongr
    norm_num
  have ht : log (2*x) ≤ 2*L := by
    rw [log_mul (by norm_num) (by positivity),hl]
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hn : 0 ≤ log (2*x) := log_nonneg (by
    have : (3:ℝ) ≤ x := by exact_mod_cast hx
    linarith)
  calc
    _ ≤ D * (2 * sqrt x) * (2 * L)^2 := by gcongr
    _ = _ := by ring

lemma exceptional {x z q l u : ℕ} {L E R : ℝ} (h : Data x z L E R)
    (hq : 0 < q) (hqe : (q : ℝ) * E ≤ sqrt x)
    (hl : x ≤ l) (hux : u-l ≤ x) (hc : ¬(2*x).Coprime q) :
    |psum l u q (2*x) - mult (primes z) * cnt l u q (2*x) z| ≤
      2*L*x * (bad (2*x) z q / q) := by
  obtain ⟨hqx,_,hq1⟩ := qbounds h hq hqe
  obtain ⟨p,hp,hpa,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpq' := Nat.le_of_dvd hq hpq
  have hd (m) (hm : m ∈ ap l u q (2*x)) : p ∣ m :=
    ((show Nat.ModEq q m (2*x) from (mem_filter.mp hm).2).dvd_iff hpq).mpr hpa
  have hp0 : psum l u q (2*x) = 0 := by
    unfold psum
    apply sum_eq_zero
    intro m hm
    obtain ⟨hm,hm'⟩ := mem_filter.mp hm
    have he := (Nat.prime_dvd_prime_iff_eq hp hm').mp (hd m hm)
    have := (mem_Ico.mp (mem_filter.mp hm).1).1
    omega
  have hc0 : 0 ≤ cnt l u q (2*x) z := Nat.cast_nonneg _
  have hb0 : 0 ≤ bad (2*x) z q := sum_nonneg (fun _ _ => by split <;> norm_num)
  have hL := h.Lone
  rw [hp0,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (multp _).le hc0)]
  by_cases hz : p ≤ z
  · have he : cnt l u q (2*x) z = 0 := by
      unfold cnt
      rw [filter_eq_empty_iff.mpr (by
        intro m hm hs
        exact hs p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩) (hd m hm))]
      simp
    rw [he,mul_zero]
    positivity
  have hb : 1 ≤ bad (2*x) z q := by
    have hm : p ∈ large (2*x) z := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpa,by omega⟩, by omega⟩
    unfold bad
    exact (show (1:ℝ) ≤ if p ∣ q then (1:ℝ) else 0 by simp [hpq]).trans
      (single_le_sum (f := fun p => if p ∣ q then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) hm)
  have hm := AlpogeAquilaCutoffGap.abs_card_Ico_mod_sub_le l u q ((2*x) % q) hq (Nat.mod_lt _ hq)
  rw [Nat.card_Ico] at hm
  have hcc : cnt l u q (2*x) z ≤ 2*((x:ℝ)/q) := by
    have ht : ((u-l : ℕ):ℝ) / q ≤ (x:ℝ)/q := by gcongr
    refine le_trans (Nat.cast_le.mpr (card_filter_le (ap l u q (2*x)) _)) ?_
    unfold ap
    linarith [(abs_le.mp hm).2]
  calc
    _ ≤ L * (2*((x:ℝ)/q)) * bad (2*x) z q := by
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hb)
      exact mul_le_mul h.cle hcc hc0 (by linarith)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma rows :
    ∃ K : ℝ, 0 < K ∧ ∀ (x z q l u : ℕ) (L E R : ℝ), Data x z L E R →
    0 < q → (q : ℝ) * E ≤ sqrt x → x ≤ l → l ≤ u → u ≤ 2*x →
    |psum l u q (2*x) - mult (primes z) * cnt l u q (2*x) z| ≤
      K*x*L^2/E * (1/(q:ℝ)) + 2*L*x * (bad (2*x) z q / q) := by
  obtain ⟨B,hB,H⟩ := sieve
  obtain ⟨D,hD,G⟩ := prime_estimate
  refine ⟨D+2*B+4,by positivity,?_⟩
  intro x z q l u L E R h hq hqe hl hlu hu
  have hL := h.Lone
  have hE := h.Ebig
  have he : 0 < E := by linarith
  have hx := h.xlarge
  obtain ⟨hqx,hs,hqx'⟩ := qbounds h hq hqe
  by_cases hc : (2*x).Coprime q
  case neg => exact (exceptional h hq hqe hl (by omega) hc).trans (le_add_of_nonneg_left (by positivity))
  have hb0 : 0 ≤ bad (2*x) z q := sum_nonneg (fun _ _ => by split <;> norm_num)
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  rcases hlu.eq_or_lt with rfl|hlt
  · simp [psum,cnt,ap]; positivity
  let W := ((u-l : ℕ) : ℝ)/q
  let V := den q (primes z)
  let C := mult (primes z)
  let J := (x:ℝ)/q/E
  have hJ : 0 ≤ J := by unfold J; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hw' : W ≤ (x:ℝ)/q := by unfold W; gcongr; omega
  have hv : 0 ≤ V := (den_bounds q z).1
  have hv' : V ≤ 1 := (den_bounds q z).2
  have hcp := multp z
  have hlog : log q ≤ L := by rw [← h.logx]; exact log_le_log (by positivity) (by exact_mod_cast hqx.le)
  have hd := density_err q z hq L E W (by linarith) hlog hE h.zbig h.cle hw
  have hmain : W * (q:ℝ) = ((u-l : ℕ) : ℝ) := div_mul_cancel₀ _ (by positivity)
  rw [hmain] at hd
  have hdd : |W * (C * V) - ((u-l : ℕ):ℝ) / q.totient| ≤ 4*J*L^2 := by
    refine hd.trans ?_
    calc
      _ ≤ 4*((x:ℝ)/q)*L^2/E := by gcongr
      _ = _ := by unfold J; ring
  have hg := G x q l u L hx hq hqx hlt.le hu h.logx hL hc
  have hg' := hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hD.le) (sq_nonneg L))
  have hh := H l u q (2*x) z R (by omega) hlt hq hc h.ztwo h.zlt
  have h1 : W*V*exp (-(log R / log z)) ≤ J := by
    calc
      _ ≤ ((x:ℝ)/q) * (1/E) := mul_le_mul
        ((mul_le_of_le_one_right hw hv').trans hw') h.esmall (exp_pos _).le (by positivity)
      _ = J := by unfold J; ring
  have hR := h.zlt
  have h2 : R * log R ≤ J * L := by
    have hr : 0 ≤ R := (Nat.cast_nonneg _).trans hR.le
    exact (mul_le_mul_of_nonneg_left h.logR hr).trans
      (mul_le_mul_of_nonneg_right (h.Rle.trans hs) (by linarith))
  have hm : |C * cnt l u q (2*x) z - W * (C * V)| ≤ 2*B*J*L^2 := by
    rw [show C * cnt l u q (2*x) z - W * (C * V) = C * (cnt l u q (2*x) z - W*V) by ring,
      abs_mul,abs_of_pos hcp]
    have hj : J + J * L ≤ 2*J*L := by nlinarith
    calc
      _ ≤ L * (B * (2*J*L)) := mul_le_mul h.cle
        (hh.trans (mul_le_mul_of_nonneg_left ((add_le_add h1 h2).trans hj) hB.le))
        (abs_nonneg _) (by linarith)
      _ = _ := by ring
  rw [show (D+2*B+4)*x*L^2/E * (1/(q:ℝ)) = D * J * L^2 + 2*B*J*L^2 + 4*J*L^2 by unfold J; ring]
  change |psum l u q (2*x) - C * cnt l u q (2*x) z| ≤ _
  change |_ - _| ≤ D * J * L^2 at hg'
  rw [abs_le] at hm hdd hg' ⊢
  constructor <;> linarith only [hm,hdd,hg']

lemma hsum {x z : ℕ} {L E R : ℝ} (h : Data x z L E R) (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, 0 < q ∧ (q:ℝ)*E ≤ sqrt x) :
    (∑ q ∈ Q, 1/(q:ℝ)) ≤ 2*L ∧ (∑ q ∈ Q, bad (2*x) z q / q) ≤ 8*L^2/E := by
  have hx := h.xlarge
  have hl := h.Lone
  have he := h.Ebig
  have he0 : 0 < E := by linarith
  have hsub : Q ⊆ Icc 1 x := by
    intro q hq'
    obtain ⟨ha,hb⟩ := hq q hq'
    exact mem_Icc.mpr ⟨ha,(qbounds h ha hb).1.le⟩
  have hm : (∑ q ∈ Icc 1 x, 1/(q:ℝ)) ≤ 2*L :=
    (AlpogeAquilaCutoffGap.harmonic_sum_le x (by omega)).trans (by linarith [h.logx])
  refine ⟨(sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hm,?_⟩
  have hc : ((large (2*x) z).card : ℝ) ≤ 4*L := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans
      ((pf_count (by omega : 0 < 2*x)).trans ?_)
    push_cast
    rw [log_mul (by norm_num) (by positivity),h.logx]
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  unfold bad
  simp only [Finset.sum_div]
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ large (2*x) z, 2*L/E := by
      refine sum_le_sum fun p hp => ?_
      have hp0 := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
      have hpE := h.zbig p (mem_filter.mp hp).2
      have hsub' : Q.filter (fun q => p ∣ q) ⊆ (Icc 1 x).image (fun k => p*k) := by
        intro q hq'
        obtain ⟨hh,k,rfl⟩ := mem_filter.mp hq'
        obtain ⟨hl',hu'⟩ := mem_Icc.mp (hsub hh)
        exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl',
          (Nat.le_mul_of_pos_left k hp0).trans hu'⟩,rfl⟩
      simp only [ite_div,zero_div,← sum_filter]
      refine (sum_le_sum_of_subset_of_nonneg hsub' (fun _ _ _ => by positivity)).trans ?_
      rw [sum_image (by exact (mul_right_injective₀ hp0.ne').injOn)]
      calc
        _ = (∑ k ∈ Icc 1 x, 1/(k:ℝ)) / p := by
          rw [sum_div]; apply sum_congr rfl; intros; push_cast; ring
        _ ≤ _ := (div_le_div_of_nonneg_right hm (Nat.cast_nonneg p)).trans (div_le_div_of_nonneg_left (by linarith) he0 hpE)
    _ = ((large (2*x) z).card : ℝ) * (2*L/E) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 4*L * (2*L/E) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by ring

def sing (x : ℕ) : ℝ := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ (2*x).primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)

lemma sing_one {x : ℕ} (hx : 3 ≤ x) : 1 ≤ sing x := by
  have h : 1/2 ≤ sing x * (Real.pi/8) :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtSingularSeriesWallisFloor.2 (2*x)
      (by omega) (even_two_mul x)
  by_contra! hn
  nlinarith [Real.pi_lt_four,mul_lt_mul_of_pos_right hn Real.pi_pos]

end RefCut
end

open Finset Real Filter RefCut
open scoped Classical
set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.FixedEvenMaximalReflectedModelDiscrepancyLinearCutoff : (by
  classical
  exact ∀ (κ A : ℝ), 0 < κ → 0 < A → ∃ C₁ : ℝ, 0 < C₁ ∧
    ∃ x₀ : ℕ, 2 ≤ x₀ ∧ ∀ x ≥ x₀,
      let L := Real.log (x : ℝ)
      let N := 2*x
      let S := 2 * (∏' l : ℕ, if l.Prime ∧ 2 < l then
        1 - 1 / ((l : ℝ)-1)^2 else 1) *
        ∏ l ∈ N.primeFactors.filter (fun l => 2 < l), ((l : ℝ)-1)/((l : ℝ)-2)
      let a := fun n : ℕ => if (N-n).Prime then Real.log (N-n : ℕ) / S else 0
      let y := Real.exp (Real.rpow L (1/10))
      let Y := (Finset.range (Nat.ceil y)).filter Nat.Prime
      let C := ∏ l ∈ Y, (1-1/(l : ℝ))⁻¹
      let b := fun n : ℕ => if ∀ l ∈ Y, ¬ l ∣ N-n then C/S else 0
      let Q := Finset.Icc 1 (Nat.floor (Real.rpow (x : ℝ) (1/2-κ)))
      ∀ (l r : ℕ → ℕ), (∀ q ∈ Q, x/2 ≤ l q ∧ l q ≤ r q ∧ r q ≤ x) →
      (∑ q ∈ Q, |∑ n ∈ (Finset.Ioc (l q) (r q)).filter (fun n => q ∣ n),
        (a n-b n)|) ≤ C₁*(x : ℝ)/Real.rpow L A) := by
  classical
  intro κ A hk ha
  obtain ⟨K,hK,H⟩ := rows
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 (params κ A hk ha)
  refine ⟨2*K+16,by positivity,max x₀ 2,le_max_right _ _,?_⟩
  intro x hx
  let L := log (x:ℝ)
  let T := L ^ (1/10:ℝ)
  let z := ⌈exp T⌉₊ - 1
  let E := L^A * L^3
  let R := exp (T^2)
  let Q := Icc 1 ⌊(x:ℝ)^(1/2-κ)⌋₊
  have hh : Data x z L E R ∧ E ≤ (x:ℝ)^κ := hx₀ x (le_trans (le_max_left _ _) hx)
  obtain ⟨h,hE⟩ := hh
  have hx' := h.xlarge
  have hx0 : 0 < (x:ℝ) := by positivity
  have hL : 0 < L := by linarith [h.Lone]
  have he : 0 < E := by linarith [h.Ebig]
  have hq : ∀ q ∈ Q, 0 < q ∧ (q:ℝ)*E ≤ sqrt x := by
    intro q hq'
    obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq'
    refine ⟨hq1,?_⟩
    have hb : (q : ℝ) ≤ (x:ℝ)^(1/2-κ) :=
      (Nat.cast_le.mpr hq2).trans (Nat.floor_le (by positivity))
    calc
      _ ≤ (x:ℝ)^(1/2-κ) * (x:ℝ)^κ := by gcongr
      _ = _ := by rw [← rpow_add hx0,sub_add_cancel,Real.sqrt_eq_rpow]
  have hz : (range ⌈exp T⌉₊).filter Nat.Prime = primes z := by
    have hp : 0 < ⌈exp T⌉₊ := Nat.ceil_pos.mpr (exp_pos _)
    unfold primes z
    rw [Nat.sub_add_cancel hp]
  dsimp only
  intro l r hlr
  have iteR (Y : Finset ℕ) (m : ℕ) (c : ℝ) : (if ∀ p ∈ Y, ¬ p ∣ m then c else 0) =
      (if rough Y m then c else 0) := by
        unfold rough
        split <;> rfl
  simp_rw [iteR]
  change (∑ q ∈ Q, |∑ n ∈ (Ioc (l q) (r q)).filter (fun n => q ∣ n),
      ((if (2*x-n).Prime then log (2*x-n : ℕ) / sing x else 0) -
        (if rough ((range ⌈exp T⌉₊).filter Nat.Prime) (2*x-n) then
          mult ((range ⌈exp T⌉₊).filter Nat.Prime)/sing x else 0))|) ≤
      (2*K+16)*(x:ℝ)/L^A
  rw [hz]
  obtain ⟨hs1,hs2⟩ := hsum h Q hq
  calc
    _ ≤ ∑ q ∈ Q, (K*x*L^2/E * (1/(q:ℝ)) + 2*L*x * (bad (2*x) z q / q)) := by
      apply sum_le_sum
      intro q hq'
      obtain ⟨_,hl,hr⟩ := hlr q hq'
      obtain ⟨h1,h2⟩ := hq q hq'
      rw [reflect x (l q) (r q) q z (sing x) hr, abs_div, abs_of_pos (by linarith [sing_one hx'] : 0 < sing x)]
      exact (div_le_self (abs_nonneg _) (sing_one hx')).trans
        (H x z q (2*x-r q) (2*x-l q) L E R h h1 h2 (by omega) (by omega) (by omega))
    _ ≤ K*x*L^2/E * (2*L) + 2*L*x * (8*L^2/E) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
        (mul_le_mul_of_nonneg_left hs2 (by positivity))
    _ = _ := by unfold E; field_simp; ring
