import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic

open Filter
open Filter Asymptotics Real
open Finset
open scoped Topology

private theorem productAsymp (k ε B D : ℝ) (hk : 0 < k) (hε : 0 < ε)
    (hε' : ε < 1/2) (_hB : 0 < B) (hD : 0 < D) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ Q : ℕ, 2*(Q : ℝ) ≤ (N : ℝ)^(1-ε) →
      let U := ⌊(N : ℝ)^(ε/8)⌋₊
      max (5 : ℝ) ((U : ℝ)+1) ≤ Real.sqrt N/4 ∧
        Real.log (N : ℝ)/4 ≤ Real.log (Real.sqrt N/4) ∧
        D*(Q : ℝ)*(Real.log (N : ℝ))^B ≤ (k/2)*(N : ℝ)/(Real.log (N : ℝ))^2 := by
  have hpoly := (isLittleO_log_rpow_rpow_atTop (B+2) hε).def (div_pos hk hD)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hpoly)
  have ht := (tendsto_rpow_atTop (y := (1/4:ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (ht.eventually_ge_atTop 8)
  refine ⟨max 4 (max N₁ N₂), le_max_left _ _, ?_⟩
  intro N hN Q hQ U
  have hn : 4 ≤ N := (le_max_left _ _).trans hN
  have hn1 := (le_max_left N₁ N₂).trans ((le_max_right 4 _).trans hN)
  have hn2 := (le_max_right N₁ N₂).trans ((le_max_right 4 _).trans hN)
  have hNpos : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hNp : 0 < (N : ℝ) := by linarith
  let t := (N : ℝ)^(1/4:ℝ)
  have ht8 : 8 ≤ t := hN₂ N hn2
  have ht0 : 0 < t := by linarith
  have hsq : t^2 = Real.sqrt N := by
    rw [Real.sqrt_eq_rpow, show t^2 = t^(2:ℝ) by simp, ← Real.rpow_mul hNp.le]
    norm_num
  have hmargin : t+1 ≤ Real.sqrt N/4 := by
    rw [← hsq]
    nlinarith only [ht8, mul_nonneg (show 0 ≤ t-8 by linarith) ht0.le]
  have hU : (U:ℝ) ≤ t := (Nat.floor_le (Real.rpow_nonneg hNp.le (ε/8))).trans
    (Real.rpow_le_rpow_of_exponent_le hNpos.le (by linarith))
  refine ⟨max_le (by linarith) (by linarith), ?_, ?_⟩
  · have hlog := Real.log_le_log ht0 (by linarith : t ≤ Real.sqrt N/4)
    change Real.log ((N : ℝ)^(1/4:ℝ)) ≤ _ at hlog
    rw [Real.log_rpow hNp] at hlog
    linarith
  · let L := Real.log (N : ℝ)
    have hL : 0 < L := Real.log_pos hNpos
    have hsmall : L^(B+2) ≤ (k/D)*(N:ℝ)^ε := by
      simpa only [L, Real.norm_of_nonneg (Real.rpow_nonneg hL.le (B+2)),
        Real.norm_of_nonneg (Real.rpow_nonneg hNp.le ε)] using hN₁ N hn1
    have hprod : (N:ℝ)^(1-ε) * (N:ℝ)^ε = (N:ℝ) := by
      rw [← Real.rpow_add hNp]; simp
    change D * (Q : ℝ) * L^B ≤ _ / L^2
    apply (le_div_iff₀ (sq_pos_of_pos hL)).mpr
    calc
      _ = D * (Q : ℝ) * L^(B+2) := by rw [Real.rpow_add hL, Real.rpow_two]; ring
      _ ≤ D * (Q : ℝ) * ((k/D) * (N:ℝ)^ε) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = ((2 * (Q : ℝ)) * (N : ℝ)^ε) * (k/2) := by field_simp
      _ ≤ ((N:ℝ)^(1-ε) * (N:ℝ)^ε) * (k/2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg hNp.le _))
          (by positivity)
      _ = _ := by rw [hprod, mul_comm]

private theorem primeScaledCount (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x/c⌋₊ : ℝ)*log x/x) atTop (𝓝 (1/c)) := by
  have hp : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)*log x/x) atTop (𝓝 1) := by
    have h := (isEquivalent_iff_tendsto_one (v := fun x : ℝ => x / log x) (by
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      exact div_ne_zero (by linarith) (log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
    apply h.congr'
    filter_upwards with x
    simp [Pi.div_apply, div_div_eq_mul_div]
  have hd : Tendsto (fun x : ℝ => x/c) atTop atTop := tendsto_id.atTop_div_const hc
  have hlog : Tendsto (fun x : ℝ => log x / log (x/c)) atTop (𝓝 1) := by
    have hsmall : Tendsto (fun x : ℝ => log c / log (x/c)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp hd)
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).add hsmall
    rw [add_zero] at h1
    apply h1.congr'
    filter_upwards [hd.eventually_gt_atTop 1, eventually_gt_atTop (0:ℝ)] with x hxc hx
    have h := Real.log_div hx.ne' hc.ne'
    field_simp [(log_pos hxc).ne']
    linarith
  have hh := ((hp.comp hd).mul hlog).div_const c
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [hd.eventually_gt_atTop 1, eventually_gt_atTop (0:ℝ)] with x hxc hx
  dsimp only [Function.comp_def]
  field_simp [hc.ne', hx.ne', (log_pos hxc).ne']

private theorem primeIocCard (a b : ℕ) (hab : a ≤ b) :
    ((Finset.Ioc a b).filter Nat.Prime).card = b.primeCounting-a.primeCounting := by
  unfold Nat.primeCounting Nat.primeCounting'
  simp only [Nat.count_eq_card_filter_range]
  have he : (Finset.Ioc a b).filter Nat.Prime =
      ((Finset.range (b+1)).filter Nat.Prime) \ ((Finset.range (a+1)).filter Nat.Prime) := by
    ext n
    by_cases h : n.Prime <;> simp [h]
    omega
  rw [he, Finset.card_sdiff_of_subset]
  exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))

private theorem countDistinctPrimeProducts (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (((P.product P).filter (fun v => v.1<v.2)).image (fun v => v.1*v.2)).card = P.card.choose 2 := by
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_product_filter_lt (s := P)
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd heq
  obtain ⟨hpab,hab⟩ := Finset.mem_filter.mp hab
  obtain ⟨hpcd,hcd⟩ := Finset.mem_filter.mp hcd
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpab
  obtain ⟨hc,hd⟩ := Finset.mem_product.mp hpcd
  change a*b=c*d at heq
  change a<b at hab
  change c<d at hcd
  have had : a ∣ c*d := heq ▸ dvd_mul_right a b
  rcases (hp a ha).dvd_mul.mp had with hac | had
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq (hp a ha) (hp c hc)).mp hac
    have h := Nat.eq_of_mul_eq_mul_left (hp a ha).pos heq
    simp [h]
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq (hp a ha) (hp d hd)).mp had
    rw [mul_comm c a] at heq
    have h := Nat.eq_of_mul_eq_mul_left (hp a ha).pos heq
    omega

private theorem productCountLower : ∃ k : ℝ, 0 < k ∧ ∀ᶠ N : ℕ in atTop,
    let P := (Finset.Icc (2 : ℕ) N).filter (fun (p : ℕ) => p.Prime ∧ Real.sqrt N/4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt N/3)
    let S := ((P.product P).filter (fun v => v.1<v.2)).image (fun v => v.1*v.2)
    k*(N:ℝ)/(Real.log N)^2 ≤ (S.card:ℝ) := by
  have ht : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := ((primeScaledCount 3 (by norm_num)).sub (primeScaledCount 4 (by norm_num))).comp ht
  have h1 := hlim.eventually_const_lt (show (1/24:ℝ) < 1/3-1/4 by norm_num)
  have hsmall := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).eventually_lt_const
    (show (0:ℝ) < 1/100 by norm_num)
  refine ⟨1/576, by norm_num, ?_⟩
  filter_upwards [h1, hsmall, eventually_gt_atTop (4:ℕ)] with N h1 hsmall hN
  dsimp only
  let t := Real.sqrt N
  let a := ⌊t/4⌋₊
  let b := ⌊t/3⌋₊
  let P := (Finset.Icc (2 : ℕ) N).filter (fun (p : ℕ) => p.Prime ∧ t/4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ t/3)
  change 1/576*(N:ℝ)/(Real.log N)^2 ≤ ((((P.product P).filter (fun v => v.1<v.2)).image (fun v => v.1*v.2)).card:ℝ)
  have ht0 : 0 < t := Real.sqrt_pos_of_pos (by positivity)
  have ht2 : t^2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hab : a ≤ b := Nat.floor_mono (by linarith : t/4 ≤ t/3)
  have hsub : (Finset.Ioc a b).filter Nat.Prime ⊆ P := by
    intro p hp
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨ha,hb⟩ := Finset.mem_Ioc.mp hi
    have hpa : t/4 < (p:ℝ) := (Nat.floor_lt (by positivity)).mp ha
    have hpb : (p:ℝ) ≤ t/3 := (Nat.le_floor_iff (by positivity)).mp hb
    have hnr : (4:ℝ) < N := by exact_mod_cast hN
    have hpn : (p:ℝ) ≤ N := by nlinarith [sq_nonneg (t-1)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, by exact_mod_cast hpn⟩, hp, hpa.le, hpb⟩
  have hcount := Finset.card_le_card hsub
  rw [primeIocCard a b hab] at hcount
  have hdiff : (b.primeCounting:ℝ)-(a.primeCounting:ℝ) ≤ P.card := by
    have h : ((b.primeCounting-a.primeCounting:ℕ):ℝ) ≤ P.card := by exact_mod_cast hcount
    rwa [Nat.cast_sub (Nat.monotone_primeCounting hab)] at h
  change (1/24:ℝ) < (b.primeCounting:ℝ)*log t/t-(a.primeCounting:ℝ)*log t/t at h1
  change log t / t < 1/100 at hsmall
  have hlogN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogt : log t = log N/2 := Real.log_sqrt (Nat.cast_nonneg _)
  have hlogt0 : 0 ≤ log t / t := div_nonneg (by linarith) ht0.le
  have h := mul_le_mul_of_nonneg_right hdiff hlogt0
  have hP : 1/24 < (P.card:ℝ)*(log t / t) := h1.trans_le (by
    simpa only [sub_mul, mul_div_assoc] using h)
  have hP2 : (2:ℝ) ≤ P.card := by nlinarith [mul_nonneg (show (0:ℝ) ≤ P.card by positivity) (le_of_lt hsmall |> sub_nonneg.mpr)]
  have hlinear : t ≤ 12*(P.card:ℝ)*log N := by
    rw [← mul_div_assoc, lt_div_iff₀ ht0] at hP
    rw [hlogt] at hP
    linarith
  rw [countDistinctPrimeProducts P (fun p hp => (Finset.mem_filter.mp hp).2.1), Nat.cast_choose_two]
  apply (div_le_iff₀ (sq_pos_of_pos hlogN)).mpr
  have hsquared := pow_le_pow_left₀ ht0.le hlinear 2
  have hhalf := mul_nonneg (show (0:ℝ) ≤ P.card by positivity) (sub_nonneg.mpr hP2)
  nlinarith only [ht2, hsquared, mul_nonneg hhalf (sq_nonneg (log (N:ℝ)))]

private theorem productWeightF {p r U : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r)
    (hU : 1 ≤ U) (hup : U < p) (hur : U < r) :
    (∑ m ∈ (p*r).divisors.filter (fun m => U < m ∧ U < (p*r)/m),
      (ArithmeticFunction.moebius m : ℝ) *
        ∑ d ∈ ((p*r)/m).divisors.filter (fun d => U < d), ArithmeticFunction.vonMangoldt d) =
      -(Real.log (p : ℝ) + Real.log (r : ℝ)) := by
  have hpos := Nat.mul_pos hp.pos hr.pos
  have hpair : (p*r).divisors.filter (fun m => U<m ∧ U<(p*r)/m) = {p,r} := by
    ext m
    simp only [mem_filter, Nat.mem_divisors, hpos.ne', ne_eq, not_false_eq_true, and_true,
      mem_insert, mem_singleton]
    constructor
    · rintro ⟨hm, h1, h2⟩
      obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hm
      rcases (Nat.dvd_prime hp).mp ha with rfl | rfl <;> rcases (Nat.dvd_prime hr).mp hb with rfl | rfl <;>
        simp_all [Nat.div_self hpos]
    · rintro (rfl | rfl)
      · simp [hup, hur, Nat.mul_div_cancel_left _ hp.pos]
      · simp [hup, hur, Nat.mul_div_cancel _ hr.pos]
  have hprime (q : ℕ) (hq : q.Prime) (huq : U < q) :
      (∑ d ∈ q.divisors.filter (fun d => U < d), ArithmeticFunction.vonMangoldt d) = Real.log q := by
    have hset : q.divisors.filter (fun d => U < d) = {q} := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, hq.ne_zero, ne_eq, not_false_eq_true, and_true,
        Nat.dvd_prime hq, mem_singleton]
      grind
    simp [hset, ArithmeticFunction.vonMangoldt_apply_prime hq]
  rw [hpair]
  simp [hpr.ne, Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hr.pos,
    hprime p hp hup, hprime r hr hur, ArithmeticFunction.moebius_apply_prime hp,
    ArithmeticFunction.moebius_apply_prime hr]

private theorem productWeightG {p r Q : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hp5 : 5 ≤ p) (hr5 : 5 ≤ r) (hQ : 0 < Q) :
    1/10 ≤ ∑ q ∈ (Ioc Q (2*Q)).filter (fun q => (p*r).Coprime q), (1:ℝ)/(q.totient:ℝ) := by
  let I := Ioc Q (2*Q)
  let G := I.filter (fun q => (p*r).Coprime q)
  let B := I.filter (fun q => ¬(p*r).Coprime q)
  have hcard : G.card + B.card = Q := by
    have h := card_filter_add_card_filter_not (s := I) (fun q => (p*r).Coprime q)
    simpa [G, B, I, show 2*Q-Q=Q by omega] using h
  have hmul (s : ℕ) (hs : 5 ≤ s) : (I.filter (fun q => s ∣ q)).card * 5 ≤ 2*Q := by
    have hsub : I.filter (fun q => s ∣ q) ⊆ (Ioc 0 (2*Q)).filter (fun q => s ∣ q) :=
      filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le _))
    have hcount := card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hcount
    exact (Nat.mul_le_mul hcount hs).trans (Nat.div_mul_le_self _ _)
  have hbad : B ⊆ (I.filter (fun q => p ∣ q)) ∪ (I.filter (fun q => r ∣ q)) := by
    intro q hq
    obtain ⟨hI, hcop⟩ := mem_filter.mp hq
    simp only [Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, hr.coprime_iff_not_dvd] at hcop
    simp [hI]
    tauto
  have hsum := (card_le_card hbad).trans (card_union_le ..)
  have hcnt : Q ≤ 5 * G.card := by have := hmul p hp5; have := hmul r hr5; omega
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have hgr : (Q:ℝ) ≤ 5 * G.card := by exact_mod_cast hcnt
  calc
    _ ≤ (G.card : ℝ) * (1/(2*(Q:ℝ))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    _ = ∑ _q ∈ G, (1:ℝ)/(2*Q) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hqlo,hqhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1
      have hpos : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
      exact one_div_le_one_div_of_le hpos (by exact_mod_cast q.totient_le.trans hqhi)

theorem Conjectures.TwinPrimes.VaughanProductBackgroundObstruction : (by
  classical
  exact
    let β := fun V r : ℕ => ∑ d ∈ r.divisors.filter (fun d => V<d), ArithmeticFunction.vonMangoldt d
        ∀ ε B D : ℝ, 0<ε → ε<1/2 → 0<B → 0<D → ∃ c : ℝ, 0<c ∧ ∃ N₀ : ℕ, 4≤N₀ ∧
        ∀ N≥N₀, ∀ Q : ℕ, Real.sqrt N < (Q : ℝ) → 2*(Q : ℝ)≤(N : ℝ)^(1-ε) →
        let U := ⌊(N : ℝ)^(ε/8)⌋₊
        let P := (Finset.Icc (2 : ℕ) N).filter (fun (p : ℕ) => p.Prime ∧ Real.sqrt N/4 ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.sqrt N/3)
        let S := ((P.product P).filter (fun v => v.1<v.2)).image (fun v => v.1*v.2)
        let f := fun n : ℕ => ∑ m ∈ n.divisors.filter (fun m => U < m ∧ U < n/m), (ArithmeticFunction.moebius m : ℝ)*β U (n/m)
        let g := fun n : ℕ => ∑ q ∈ (Finset.Ioc Q (2*Q)).filter (fun q => n.Coprime q), (1 : ℝ)/q.totient
        ∀ H : Finset ℕ, (H.card : ℝ) ≤ D*(Q : ℝ)*(Real.log (N : ℝ))^B →
          c*(N : ℝ)/Real.log (N : ℝ) ≤ ∑ n ∈ S \ H, |f n| * g n) := by
  classical
  intro β ε B D hε hε' hB hD
  obtain ⟨k,hk,hkN⟩ := productCountLower
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 hkN
  obtain ⟨x₂,hx4,hx₂⟩ := productAsymp k ε B D hk hε hε' hB hD
  refine ⟨k/80, by positivity, max x₁ x₂, hx4.trans (le_max_right ..), ?_⟩
  intro N hN Q hq hq' U P S f g H hH
  have h4 : 4 ≤ N := hx4.trans ((le_max_right ..).trans hN)
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hL := Real.log_pos hN1
  obtain ⟨hpmin,hlog,hdel⟩ := hx₂ N ((le_max_right ..).trans hN) Q hq'
  have hcount : k*(N:ℝ)/(Real.log N)^2 ≤ (S.card : ℝ) := hx₁ N ((le_max_left ..).trans hN)
  have hsurv : (k/2)*(N:ℝ)/(Real.log N)^2 ≤ ((S \ H).card : ℝ) := by
    have hfin : (S.card : ℝ) ≤ ((S \ H).card : ℝ) + (H.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := S) (t := H))
    calc
      _ = k*(N:ℝ)/(Real.log N)^2 - (k/2)*(N:ℝ)/(Real.log N)^2 := by ring
      _ ≤ (S.card:ℝ) - (H.card:ℝ) := sub_le_sub hcount (hH.trans hdel)
      _ ≤ _ := by linarith only [hfin]
  have hU : 1 ≤ U := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hN1.le (show 0 ≤ ε / 8 by positivity))
  have hQ : 0 < Q := by exact_mod_cast (Real.sqrt_nonneg (N:ℝ)).trans_lt hq
  have hpoint (n : ℕ) (hn : n ∈ S \ H) : Real.log N / 40 ≤ |f n| * g n := by
    have hnS := (Finset.mem_sdiff.mp hn).1
    obtain ⟨⟨p,r⟩, hpairs, rfl⟩ := Finset.mem_image.mp hnS
    obtain ⟨hmem, hpr⟩ := Finset.mem_filter.mp hpairs
    obtain ⟨hpP,hrP⟩ := Finset.mem_product.mp hmem
    obtain ⟨hp, hpLo, _⟩ := (Finset.mem_filter.mp hpP).2
    obtain ⟨hr, hrLo, _⟩ := (Finset.mem_filter.mp hrP).2
    have hp5 : 5 ≤ p := by exact_mod_cast (le_max_left ..).trans (hpmin.trans hpLo)
    have hr5 : 5 ≤ r := by omega
    have hup : U < p := by
      have hu : (U : ℝ)+1 ≤ p := (le_max_right ..).trans (hpmin.trans hpLo)
      exact_mod_cast (by linarith : (U : ℝ) < p)
    have hlp : Real.log (N:ℝ)/4 ≤ Real.log (p:ℝ) :=
      hlog.trans (Real.log_le_log (by positivity) hpLo)
    have hlr : 0 ≤ Real.log (r:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
    have hf : f (p*r) = -(Real.log p + Real.log r) :=
      productWeightF hp hr hpr hU hup (by omega)
    have hg : (1:ℝ)/10 ≤ g (p*r) := productWeightG hp hr hp5 hr5 hQ
    change Real.log N / 40 ≤ |f (p*r)| * g (p*r)
    rw [hf, abs_neg, abs_of_nonneg (by linarith)]
    calc
      _ = (Real.log N / 4) * (1/10) := by ring
      _ ≤ _ := mul_le_mul (by linarith) hg (by norm_num) (by linarith)
  calc
    _ = ((k/2)*(N:ℝ)/(Real.log N)^2) * (Real.log N / 40) := by field_simp; ring
    _ ≤ ((S \ H).card:ℝ) * (Real.log N / 40) := mul_le_mul_of_nonneg_right hsurv (by positivity)
    _ = ∑ _n ∈ S \ H, Real.log N / 40 := by simp [nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hpoint
