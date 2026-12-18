import Mathlib
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.SingularWheel
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.IntervalSieve

/- The interval sieve bound is supplied by the verified module
   KcDeviationComparisonEquivalence.IntervalSieve of moonlight-wanderer-0406. -/
namespace LogPairs
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology

def band (T a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b*T⌋₊).filter (fun p => a*T < p)
def pool (T : ℝ) := band T 1 2
def R (X : ℕ) := Icc X (5*X/4)
def mass (X : ℕ) (z : ℕ → ℝ) := ∑ k ∈ R X, z k
def cost (X : ℕ) (z : ℕ → ℝ) (p : ℕ) := ∑ k ∈ R X, if p ∣ k then z k else 0
def bl (X : ℕ) (δ : ℝ) (i : ℕ) : ℝ := (X:ℝ)^(1/2-δ/2) * 2^i

lemma band_mem {T a b : ℝ} {p : ℕ} (hb : 0 ≤ b*T) :
    p ∈ band T a b ↔ p.Prime ∧ a*T < p ∧ (p:ℝ) ≤ b*T := by
  simp only [band,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hb]
  tauto

private lemma primeScaled (c : ℝ) (hc : 0 < c) :
    Tendsto (fun T : ℝ => (Nat.primeCounting ⌊c*T⌋₊ : ℝ) * Real.log T / T)
      atTop (𝓝 c) := by
  have ht : Tendsto (fun T : ℝ => c*T) atTop atTop := tendsto_id.const_mul_atTop hc
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hp : Tendsto (fun T : ℝ =>
      (Nat.primeCounting ⌊c*T⌋₊ : ℝ) / (c*T / Real.log (c*T))) atTop (𝓝 1) :=
    ((Asymptotics.isEquivalent_iff_tendsto_one (v := fun x : ℝ => x / Real.log x)
      hne).mp Nat.isEquivalent_primeCounting).comp ht
  have hs : Tendsto (fun T : ℝ => Real.log c / Real.log (c*T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ht)
  have h := (hp.mul ((tendsto_const_nhds (x := (1:ℝ))).sub hs)).mul_const c
  rw [sub_zero, mul_one, one_mul] at h
  apply h.congr'
  filter_upwards [ht.eventually_gt_atTop 1, eventually_gt_atTop (0:ℝ)] with T hct hT
  have hL := (Real.log_pos hct).ne'
  change (Nat.primeCounting ⌊c*T⌋₊ : ℝ) / (c*T / Real.log (c*T)) *
    (1 - Real.log c / Real.log (c*T)) * c = _
  rw [div_div_eq_mul_div, ← div_self hL, ← sub_div,
    show Real.log (c*T) - Real.log c = Real.log T by rw [Real.log_mul hc.ne' hT.ne']; ring]
  field_simp

private lemma primeBandLower (a b : ℝ) (ha : 0 < a) (hgap : 1/2000 < b-a) :
    ∀ᶠ T : ℝ in atTop, T/(2000*Real.log T) ≤ ((band T a b).card : ℝ) := by
  have hab : a ≤ b := by linarith
  have hl := ((primeScaled b (ha.trans_le hab)).sub (primeScaled a ha)).eventually_const_lt hgap
  filter_upwards [hl, eventually_gt_atTop (1:ℝ)] with T h T1
  have hT : 0 < T := by linarith
  have hlog := Real.log_pos T1
  have hsub : ⌊a*T⌋₊ ≤ ⌊b*T⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_right hab hT.le)
  have hset : (Nat.primesLE ⌊b*T⌋₊).filter (fun p : ℕ => ¬ a*T < (p:ℝ)) =
      Nat.primesLE ⌊a*T⌋₊ := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesLE, not_lt,
      ← Nat.le_floor_iff (mul_nonneg ha.le hT.le)]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hsub, h.2⟩, h.1⟩⟩
  have hcnt := card_filter_add_card_filter_not (s := Nat.primesLE ⌊b*T⌋₊)
    (fun p : ℕ => a*T < (p:ℝ))
  rw [hset, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcnt
  have hreal : ((band T a b).card : ℝ) + (Nat.primeCounting ⌊a*T⌋₊ : ℝ) =
      (Nat.primeCounting ⌊b*T⌋₊ : ℝ) := by
    unfold band
    exact_mod_cast hcnt
  change 1/2000 < (Nat.primeCounting ⌊b*T⌋₊ : ℝ) * Real.log T / T -
    (Nat.primeCounting ⌊a*T⌋₊ : ℝ) * Real.log T / T at h
  rw [← sub_div, ← sub_mul, ← hreal, add_sub_cancel_right, lt_div_iff₀ hT] at h
  rw [div_le_iff₀ (by positivity)]
  linarith only [h]

lemma plentiful : ∀ᶠ T : ℝ in atTop,
    T/(2000*Real.log T) ≤ ((band T 1 (1001/1000)).card : ℝ) ∧
    T/(2000*Real.log T) ≤ ((band T (1015/1000) (1016/1000)).card : ℝ) :=
  (primeBandLower 1 (1001/1000) (by norm_num) (by norm_num)).and
    (primeBandLower (1015/1000) (1016/1000) (by norm_num) (by norm_num))



private lemma costPool {X i p : ℕ} {δ : ℝ} (hp : p ∈ pool (bl X δ i)) :
    p.Prime ∧ bl X δ i < p ∧ (p:ℝ) ≤ 2 * bl X δ i := by
  have ht : 0 ≤ 2 * bl X δ i := by unfold bl; positivity
  simpa only [one_mul] using (band_mem (a := 1) ht).mp hp

private lemma costGap {X i j p : ℕ} {δ : ℝ} (hij : i < j)
    (hi : p ∈ pool (bl X δ i)) (hj : p ∈ pool (bl X δ j)) : False := by
  have hle : 2 * bl X δ i ≤ bl X δ j := by
    unfold bl
    calc
      _ = (X:ℝ)^(1/2-δ/2) * 2^(i+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i+1 ≤ j from hij)) (by positivity)
  exact (not_lt_of_ge ((costPool hi).2.2.trans hle)) (costPool hj).2.1

private lemma costPower {X p i : ℕ} {δ : ℝ} (hx : 16 ≤ X) (hδ : δ < 1/4)
    (hp : p ∈ pool (bl X δ i)) : X ≤ p^4 := by
  have hx1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have ht : (X:ℝ)^(1/4:ℝ) ≤ p := by
    calc
      _ ≤ (X:ℝ)^(1/2-δ/2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ ≤ bl X δ i := by
        unfold bl
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ _ := (costPool hp).2.1.le
  have hu := pow_le_pow_left₀ (by positivity) ht 4
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X),
    show (1/4:ℝ) * (↑(4:ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hu
  exact_mod_cast hu

private lemma costCard (X N : ℕ) (δ : ℝ) (hx : 16 ≤ X) (hδ : δ < 1/4)
    {k : ℕ} (hk : k ∈ R X) :
    (((range N).biUnion (fun i => pool (bl X δ i))).filter (fun p => p ∣ k)).card ≤ 8 := by
  let S := ((range N).biUnion (fun i => pool (bl X δ i))).filter (fun p => p ∣ k)
  change S.card ≤ 8
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hk
  have hk0 : 0 < k := by omega
  have hsub : S ⊆ k.primeFactors := by
    intro p hp
    obtain ⟨hm,hdiv⟩ := mem_filter.mp hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    exact Nat.mem_primeFactors.mpr ⟨(costPool hi).1,hdiv,hk0.ne'⟩
  have hpk : (∏ p ∈ S, p) ≤ k := Nat.le_of_dvd hk0
    ((Finset.prod_dvd_prod_of_subset S k.primeFactors (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd k))
  have hl : X^S.card ≤ ∏ p ∈ S, p^4 := by
    apply Finset.pow_card_le_prod
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    exact costPower hx hδ hi
  have hkX : k < X^2 := by
    rw [sq]
    have := Nat.mul_le_mul_right X hx
    omega
  have hlt : X^S.card < X^8 := by
    calc
      _ ≤ ∏ p ∈ S, p^4 := hl
      _ = (∏ p ∈ S, p)^4 := Finset.prod_pow S 4 (fun p => p)
      _ ≤ k^4 := Nat.pow_le_pow_left hpk 4
      _ < (X^2)^4 := Nat.pow_lt_pow_left hkX (by decide)
      _ = _ := by rw [← pow_mul]
  by_contra! hc
  exact (not_lt_of_ge (Nat.pow_le_pow_right (show 0 < X by omega) hc.le)) hlt

lemma cheap (X N : ℕ) (δ : ℝ) (z : ℕ → ℝ) (hx : 16 ≤ X) (hδ : δ < 1/4)
    (hz : ∀ k, 0 ≤ z k) (hn : 0 < N) :
    ∃ i < N, (N:ℝ)*(∑ p ∈ pool (bl X δ i), cost X z p) ≤ 8 * mass X z := by
  have hd : Set.PairwiseDisjoint (↑(range N) : Set ℕ) (fun i => pool (bl X δ i)) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    rcases lt_or_gt_of_ne hij with h|h
    · exact costGap h hp hq
    · exact costGap h hq hp
  have hu : (∑ i ∈ range N, ∑ p ∈ pool (bl X δ i), cost X z p) ≤ 8 * mass X z := by
    rw [← Finset.sum_biUnion hd]
    unfold cost mass
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (hz k)
    exact_mod_cast costCard X N δ hx hδ hk
  by_contra! hf
  have hlt : (∑ _i ∈ range N, 8 * mass X z) <
      ∑ i ∈ range N, (N:ℝ)*(∑ p ∈ pool (bl X δ i), cost X z p) := by
    exact Finset.sum_lt_sum_of_nonempty ⟨0,mem_range.mpr hn⟩ fun i hi => hf i (mem_range.mp hi)
  rw [Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum] at hlt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N))) hlt


private def coverJ (p q : ℕ) (b : ℝ) : Set ℝ :=
  Set.Icc (Real.log ((q:ℝ)/p)) (Real.log ((q:ℝ)/p)+b)

open scoped Classical in
set_option maxHeartbeats 600000 in
private lemma coverCount (T b δ L : ℝ) (p : ℕ) (Q : Finset ℕ)
    (ht : 0 < T) (hb : 0 < b) (hd : 0 < δ) (hl : 0 < L)
    (pp : 0 < (p:ℝ)) (hq : Q ⊆ band T (1015/1000) (1016/1000))
    (htb : 1 ≤ T*b) (hlog : δ/2*L ≤ Real.log (T*b))
    (hsieve : ∀ a n : ℕ, T*b ≤ n →
      (((Ico a (a+n)).filter Nat.Prime).card:ℝ) ≤ 100*n/Real.log n)
    (h : ℝ) (hex : ∃ q ∈ Q, h ∈ coverJ p q b) :
    ((Q.filter fun q => h ∈ coverJ p q b).card:ℝ) ≤ 1000*(T*b)/(δ*L) := by
  let J := Q.filter fun q => h ∈ coverJ p q b
  have hne : J.Nonempty := by
    obtain ⟨q,hqQ,e⟩ := hex
    exact ⟨q, mem_filter.mpr ⟨hqQ,e⟩⟩
  let a := J.min' hne
  have ha : a ∈ J := J.min'_mem hne
  have am := mem_filter.mp ha
  obtain ⟨_,al,_⟩ :=
    (band_mem (by positivity : 0 ≤ (1016/1000:ℝ)*T)).mp (hq am.1)
  have ap : 0 < (a:ℝ) := by linarith only [ht,al]
  let n := ⌈4*T*b⌉₊
  have hn : 4*T*b ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 5*(T*b) := by
    have e : (n:ℝ) < 4*T*b+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [e,htb]
  have hn0 : T*b ≤ (n:ℝ) := by linarith only [htb,hn]
  have sub : J ⊆ (Ico a (a+n)).filter Nat.Prime := by
    intro q qJ
    have qm := mem_filter.mp qJ
    obtain ⟨pr,ql,qr⟩ :=
      (band_mem (by positivity : 0 ≤ (1016/1000:ℝ)*T)).mp (hq qm.1)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨J.min'_le q qJ, ?_⟩,pr⟩
    have qp : 0 < (q:ℝ) := by linarith only [ht,ql]
    have e := Real.one_sub_inv_le_log_of_pos (div_pos qp ap)
    rw [inv_div, Real.log_div qp.ne' ap.ne'] at e
    have x : Real.log ((q:ℝ)/p) ≤ h := qm.2.1
    have y : h ≤ Real.log ((a:ℝ)/p)+b := am.2.2
    rw [Real.log_div qp.ne' pp.ne'] at x
    rw [Real.log_div ap.ne' pp.ne'] at y
    have e' : 1-b ≤ (a:ℝ)/q := by linarith only [x,y,e]
    have e'' := (le_div_iff₀ qp).mp e'
    have e3 : (q:ℝ) < a + (n:ℝ) := by
      linarith only [e'', hn, mul_le_mul_of_nonneg_right qr hb.le, htb]
    exact_mod_cast e3
  have dl := hlog.trans (Real.log_le_log (mul_pos ht hb) hn0)
  have ln : 0 < Real.log n := lt_of_lt_of_le (by positivity) dl
  calc
    (J.card:ℝ) ≤ (((Ico a (a+n)).filter Nat.Prime).card:ℝ) := by
      exact_mod_cast card_le_card sub
    _ ≤ 100*n/Real.log n := hsieve a n hn0
    _ ≤ 1000*(T*b)/(δ*L) := by
      rw [div_le_div_iff₀ ln (show 0 < δ*L by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hn' (show 0 ≤ δ*L by positivity),
        mul_le_mul_of_nonneg_left dl (show 0 ≤ T*b by positivity)]

open scoped Classical in
set_option maxHeartbeats 600000 in
private lemma cover (T b δ L : ℝ) (p : ℕ) (Q : Finset ℕ)
    (ht : 0 < T) (hb : 0 < b) (hb' : b ≤ 1/1000) (hd : 0 < δ) (hl : 0 < L)
    (hp : p ∈ band T 1 (1001/1000)) (hq : Q ⊆ band T (1015/1000) (1016/1000))
    (hc : T/(4000*L) ≤ Q.card) (htb : 1 ≤ T*b) (hlog : δ/2*L ≤ Real.log (T*b))
    (hsieve : ∀ a n : ℕ, T*b ≤ n →
      (((Ico a (a+n)).filter Nat.Prime).card:ℝ) ≤ 100*n/Real.log n) :
    ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Set.Icc (1/100:ℝ) (1/50) ∧
      δ/4000000 ≤ (volume S).toReal ∧
      ∀ h ∈ S, ∃ q ∈ Q, |h-Real.log ((q:ℝ)/p)| ≤ b := by
  obtain ⟨_,pl,ph⟩ :=
    (band_mem (by positivity : 0 ≤ (1001/1000:ℝ)*T)).mp hp
  have pp : 0 < (p:ℝ) := by linarith only [pl,ht]
  let S : Set ℝ := ⋃ q ∈ Q, coverJ p q b
  have hs : MeasurableSet S :=
    Q.measurableSet_biUnion (f := fun q => coverJ p q b) fun _ _ => measurableSet_Icc
  have ex (h : ℝ) (hh : h ∈ S) : ∃ q ∈ Q, h ∈ coverJ p q b := by
    obtain ⟨q,e⟩ := Set.mem_iUnion.mp hh
    obtain ⟨qQ,m⟩ := Set.mem_iUnion.mp e
    exact ⟨q,qQ,m⟩
  have hsub (q : ℕ) (qQ : q ∈ Q) : coverJ p q b ⊆ S := by
    intro h hh
    exact Set.mem_iUnion.mpr ⟨q,Set.mem_iUnion.mpr ⟨qQ,hh⟩⟩
  have ss : S ⊆ Set.Icc (1/100:ℝ) (1/50) := by
    intro h hh
    obtain ⟨q,qQ,e⟩ := ex h hh
    obtain ⟨_,ql,qr⟩ :=
      (band_mem (by positivity : 0 ≤ (1016/1000:ℝ)*T)).mp (hq qQ)
    have qp : 0 < (q:ℝ) := by linarith only [ht,ql]
    constructor
    · have el := Real.one_sub_inv_le_log_of_pos (div_pos qp pp)
      rw [inv_div] at el
      have er : (p:ℝ)/q ≤ 99/100 :=
        (div_le_iff₀ qp).mpr (by linarith only [ph,ql,ht])
      linarith only [er, el, e.1]
    · have el := Real.log_le_sub_one_of_pos (div_pos qp pp)
      have er : (q:ℝ)/p ≤ 1016/1000 :=
        (div_le_iff₀ pp).mpr (by linarith only [pl,qr])
      linarith only [er, el, e.2, hb']
  refine ⟨S,hs,ss,?_,?_⟩
  · let W (q : ℕ) : ℝ → ℝ := (coverJ p q b).indicator (fun _ => (1:ℝ))
    have iw (q : ℕ) : IntegrableOn (W q) S := by
      have j : Integrable (W q) :=
        (integrable_indicator_iff (show MeasurableSet (coverJ p q b) from
          measurableSet_Icc)).mpr (integrableOn_const measure_Icc_lt_top.ne)
      exact j.integrableOn
    have finiteS : volume S ≠ ⊤ := measure_ne_top_of_subset ss measure_Icc_lt_top.ne
    have ident (q : ℕ) (qQ : q ∈ Q) : (∫ h in S, W q h) = b := by
      unfold W
      rw [setIntegral_indicator (show MeasurableSet (coverJ p q b) from measurableSet_Icc),
        Set.inter_eq_right.mpr (hsub q qQ),setIntegral_const,coverJ,
        Real.volume_real_Icc_of_le (le_add_of_nonneg_right hb.le), smul_eq_mul]
      ring
    have point (h : ℝ) (hh : h ∈ S) :
        (∑ q ∈ Q, W q h) ≤ 1000*(T*b)/(δ*L) := by
      simp only [W,Set.indicator_apply,← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact coverCount T b δ L p Q ht hb hd hl pp hq htb hlog hsieve h (ex h hh)
    have hi : T/(4000*L)*b ≤ (volume S).toReal * (1000*(T*b)/(δ*L)) := by
      calc
        _ ≤ (Q.card:ℝ)*b := mul_le_mul_of_nonneg_right hc hb.le
        _ = ∑ _q ∈ Q, b := by rw [sum_const,nsmul_eq_mul]
        _ = ∑ q ∈ Q, ∫ h in S, W q h := sum_congr rfl fun q qQ => (ident q qQ).symm
        _ = ∫ h in S, ∑ q ∈ Q, W q h :=
          (integral_finsetSum Q (f := W) (μ := volume.restrict S) (fun q _ => iw q)).symm
        _ ≤ ∫ _h in S, 1000*(T*b)/(δ*L) :=
          setIntegral_mono_on (integrable_finsetSum Q (f := W) (fun q _ => iw q))
            (integrableOn_const finiteS) hs point
        _ = _ := by rw [setIntegral_const,smul_eq_mul] <;> rfl
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)] at hi
    apply le_of_mul_le_mul_right _ (show 0 < T*b*L by positivity)
    linarith only [hi]
  · intro h hh
    obtain ⟨q,qQ,e⟩ := ex h hh
    refine ⟨q,qQ,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e.1)]
    linarith only [e.2]


lemma scales (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1/4) (T₀ : ℝ) (N₀ : ℕ) (_hN : 4 ≤ N₀) :
    ∀ᶠ X : ℕ in atTop, 16 ≤ X ∧ (X:ℝ)^(-(1/2:ℝ)+δ) ≤ 1/1000 ∧
      ∃ N : ℕ, 0 < N ∧ δ*Real.log X ≤ 16*(N:ℝ) ∧
       ∀ i < N, let T := bl X δ i
                let b := (X:ℝ)^(-(1/2:ℝ)+δ)
                (X:ℝ)^(1/2-δ/2) ≤ T ∧ 2*T ≤ Real.sqrt X ∧ T₀ ≤ T ∧ 1 < T ∧
                (N₀:ℝ) ≤ T*b ∧ δ/2*Real.log X ≤ Real.log (T*b) := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ha := (tendsto_rpow_atTop (by linarith : (0:ℝ) < 1/2-δ/2)).comp hx
  have hb := (tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < 1/2-δ)).comp hx
  have hc := (tendsto_rpow_atTop (by linarith : (0:ℝ) < δ/2)).comp hx
  have hl := Real.tendsto_log_atTop.comp hx
  filter_upwards [eventually_ge_atTop 16, ha.eventually (eventually_ge_atTop T₀),
    ha.eventually (eventually_gt_atTop 1), hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000)),
    hc.eventually (eventually_ge_atTop (N₀:ℝ)),hl.eventually (eventually_ge_atTop (16/δ))]
    with X hX ht ha' hb' hc' hl'
  simp only [Function.comp_apply] at ht ha' hb' hc' hl'
  rw [neg_sub, sub_eq_add_neg, add_comm] at hb'
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 16 ≤ δ*Real.log X := by linarith only [(div_le_iff₀ hd).mp hl']
  let N := ⌊δ*Real.log X/8⌋₊
  have hn : δ*Real.log X/8 < (N:ℝ)+1 := Nat.lt_floor_add_one _
  have hn' : (N:ℝ) ≤ δ*Real.log X/8 := Nat.floor_le (by linarith)
  refine ⟨hX,hb'.le,N,(Nat.cast_pos (α:=ℝ)).mp (by linarith),by linarith,?_⟩
  intro i hi
  let T := bl X δ i
  have hlt : (X:ℝ)^(1/2-δ/2) ≤ T :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hT := ha'.trans_le hlt
  have ht0 : 0 < T := by linarith
  refine ⟨hlt,?_,ht.trans hlt,hT,?_,?_⟩
  · apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr hx0)).mp
    unfold bl
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hx0, Real.log_pow,Real.log_sqrt hx0.le]
    have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
    have hbnd := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      (show 0 ≤ (i:ℝ)+1 by positivity)
    linarith only [hbnd,hi',hp,hn']
  · apply hc'.trans
    rw [show δ/2 = (1/2-δ/2)+(-(1/2:ℝ)+δ) by ring, Real.rpow_add hx0]
    exact mul_le_mul_of_nonneg_right hlt (by positivity)
  · rw [← Real.log_rpow hx0]
    apply Real.log_le_log (by positivity)
    rw [show δ/2 = (1/2-δ/2)+(-(1/2:ℝ)+δ) by ring, Real.rpow_add hx0]
    exact mul_le_mul_of_nonneg_right hlt (by positivity)

def Gd (δ : ℝ) (X : ℕ) (z : ℕ → ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ (X:ℝ)^(1/2-δ/2) ≤ p ∧ (p:ℝ) ≤ Real.sqrt X ∧
    (p:ℝ) * cost X z p ≤ (100000000/δ)*(X:ℝ)*(mass X z/X)

lemma selection (X N : ℕ) (δ T : ℝ) (z : ℕ → ℝ) (S : Finset ℕ)
    (hx : 16 ≤ X) (hd : 0 < δ) (hz : ∀ k, 0 ≤ z k) (hn : δ*Real.log X ≤ 16*(N:ℝ))
    (ht : 1 < T) (hl : (X:ℝ)^(1/2-δ/2) ≤ T) (hu : 2*T ≤ Real.sqrt X)
    (hzs : (N:ℝ)*(∑ p ∈ pool T, cost X z p) ≤ 8 * mass X z)
    (hs : S ⊆ pool T) (hc : T/(2000*Real.log T) ≤ S.card) :
    ∃ Q : Finset ℕ, Q ⊆ S ∧ (∀ p ∈ Q, Gd δ X z p) ∧ T/(4000*Real.log X) ≤ Q.card := by
  classical
  have hx' : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hx0 := zero_lt_one.trans hx'
  have hT : 0 < T := by linarith
  have hL := Real.log_pos hx'
  have hTx := hu.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx'.le))
  have hlog := Real.log_le_log hT (by linarith : T ≤ X)
  have hpos := Real.log_pos ht
  have hsize : T/(2000*Real.log X) ≤ S.card :=
    (div_le_div_of_nonneg_left hT.le (by positivity) (by linarith)).trans hc
  have hm : 0 ≤ mass X z := sum_nonneg fun k _ => hz k
  have hn' (p : ℕ) : 0 ≤ cost X z p :=
    sum_nonneg fun k _ => by split <;> simp [hz]
  let Q := S.filter (Gd δ X z)
  refine ⟨Q,filter_subset _ _,fun p h => (mem_filter.mp h).2,?_⟩
  let B := S \ Q
  have hb : B ⊆ pool T := sdiff_subset.trans hs
  have hbsize : (B.card:ℝ) ≤ T/(4000*Real.log X) := by
    by_cases hnB : B.Nonempty
    · have hpt (p : ℕ) (hbp : p ∈ B) :
          100000000/δ * mass X z < 2*T*cost X z p := by
        obtain ⟨pp,plo,phi⟩ := (band_mem (by positivity : 0 ≤ 2*T)).mp (hb hbp)
        rw [one_mul] at plo
        have hbnot : ¬ Gd δ X z p :=
          fun hg => (mem_sdiff.mp hbp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hbp).1,hg⟩)
        have hnot : (100000000/δ)*X*(mass X z/X) < (p:ℝ)*cost X z p :=
          lt_of_not_ge fun h => hbnot ⟨pp,hl.trans plo.le,phi.trans hu,h⟩
        rw [mul_assoc,mul_div_cancel₀ _ hx0.ne'] at hnot
        exact hnot.trans_le (mul_le_mul_of_nonneg_right phi (hn' p))
      have hsum := sum_lt_sum_of_nonempty hnB hpt
      rw [sum_const,nsmul_eq_mul,← mul_sum] at hsum
      have hbs := sum_le_sum_of_subset_of_nonneg hb (fun p _ _ => hn' p)
      have hlarge := hsum.trans_le (mul_le_mul_of_nonneg_left hbs (by positivity))
      have htiny := mul_lt_mul_of_pos_left hlarge (mul_pos hd hL)
      have hzt : δ*Real.log X*(∑ p ∈ pool T, cost X z p) ≤ 128*mass X z := by
        have h' := mul_le_mul_of_nonneg_right hn (sum_nonneg (s:=pool T)
          (fun p _ => hn' p))
        linarith only [h',hzs]
      have heq : δ*Real.log X*((B.card:ℝ)*(100000000/δ*mass X z)) =
          100000000*Real.log X*B.card*mass X z := by field_simp
      rw [heq] at htiny
      by_contra! hBig
      have hh := (div_lt_iff₀ (by positivity : 0 < 4000*Real.log X)).mp hBig
      linarith only [htiny,mul_le_mul_of_nonneg_left hzt hT.le,
        mul_le_mul_of_nonneg_right hh.le hm,mul_nonneg hT.le hm]
    · rw [not_nonempty_iff_eq_empty.mp hnB,card_empty,Nat.cast_zero]
      positivity
  have hsum : (B.card:ℝ) + Q.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show Q ⊆ S from filter_subset _ _)
  rw [show T/(2000*Real.log X) = 2*(T/(4000*Real.log X)) by ring] at hsize
  linarith only [hsize,hbsize,hsum]
lemma subpool {a b T : ℝ} (ha : 1 ≤ a) (hb : b ≤ 2) (hb0 : 0 < b)
    (ht : 0 < T) : band T a b ⊆ pool T := by
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := (band_mem (mul_pos hb0 ht).le).mp hp
  exact (band_mem (by positivity : 0 ≤ 2*T)).mpr
    ⟨h₁,(mul_le_mul_of_nonneg_right ha ht.le).trans_lt h₂,
      h₃.trans (mul_le_mul_of_nonneg_right hb ht.le)⟩
end
end LogPairs

open LogPairs


theorem Conjectures.TriangleLogSaving.Ix1 : (∀ δ : ℝ, 0 < δ → δ < 1/4 →
∃ C c : ℝ, 0 < C ∧ 0 < c ∧
∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
∀ z : ℕ → ℝ, (∀ k : ℕ, 0 ≤ z k) →
let R := Finset.Icc X (5*X/4)
let M := (∑ k ∈ R, z k)/(X:ℝ)
let good := fun p : ℕ => p.Prime ∧ (X:ℝ)^(1/2-δ/2) ≤ p ∧ (p:ℝ) ≤ Real.sqrt X ∧
 (p:ℝ)*(∑ k ∈ R, if p ∣ k then z k else 0) ≤ C*X*M
∃ p : ℕ, good p ∧ ∃ S : Set ℝ, MeasurableSet S ∧
 S ⊆ Set.Icc (1/100:ℝ) (1/50) ∧ c ≤ (MeasureTheory.volume S).toReal ∧
 ∀ h ∈ S, ∃ q : ℕ, good q ∧ |h-Real.log ((q:ℝ)/p)| ≤ (X:ℝ)^(-(1/2:ℝ)+δ)) := by
  intro δ hδ hδ4
  obtain ⟨N₀,hn,hs⟩ := KcDev.IntervalSieve.brun_titchmarsh_1d
  obtain ⟨T₀,ht⟩ := Filter.eventually_atTop.mp plentiful
  obtain ⟨X₀,hx⟩ := Filter.eventually_atTop.mp (scales δ hδ hδ4 T₀ N₀ hn)
  refine ⟨100000000/δ,δ/4000000,by positivity,by positivity,max X₀ 16,
    le_max_right _ _,?_⟩
  intro X hX z hz
  obtain ⟨h16,hb',N,hN,hL,hscale⟩ := hx X ((le_max_left _ _).trans hX)
  obtain ⟨i,hi,hcost⟩ := cheap X N δ z h16 hδ4 hz hN
  let T := bl X δ i
  let b := (X:ℝ)^(-(1/2:ℝ)+δ)
  have hx1 : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have hx0 := zero_lt_one.trans hx1
  have hlog := Real.log_pos hx1
  obtain ⟨hl,hu,ht0,ht1,hmin,hlb⟩ := hscale i hi
  have hT : 0 < T := zero_lt_one.trans ht1
  obtain ⟨h₁,h₂⟩ := ht T ht0
  have sel := selection X N δ T z
  obtain ⟨P,hsP,hgP,hcP⟩ := sel (band T 1 (1001/1000)) h16 hδ hz hL ht1 hl hu hcost
    (subpool (by norm_num) (by norm_num) (by norm_num) hT) h₁
  obtain ⟨Q,hsQ,hgQ,hcQ⟩ := sel (band T (1015/1000) (1016/1000)) h16 hδ hz hL ht1 hl hu hcost
    (subpool (by norm_num) (by norm_num) (by norm_num) hT) h₂
  have hcp : 0 < P.card := (Nat.cast_pos (α:=ℝ)).mp (lt_of_lt_of_le (by positivity) hcP)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hcp
  have hbt : 1 ≤ T*b := (show (1:ℝ) ≤ N₀ by exact_mod_cast (by omega : 1 ≤ N₀)).trans hmin
  obtain ⟨S,hm,hsub,hvol,hq⟩ := cover T b δ (Real.log X) p Q hT (by unfold b; positivity)
    hb' hδ hlog (hsP hp) hsQ hcQ hbt hlb (fun a n h =>
      hs a n (by exact_mod_cast (hmin.trans h)))
  refine ⟨p,hgP p hp,S,hm,hsub,hvol,?_⟩
  intro s h
  obtain ⟨q,hq',he⟩ := hq s h
  exact ⟨q,hgQ q hq',he⟩
