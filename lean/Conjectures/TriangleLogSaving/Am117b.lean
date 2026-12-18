import Mathlib

noncomputable section
namespace Large117
open MeasureTheory Finset Filter Topology
open scoped Classical

def I (v : ℝ) (K : ℕ) : Finset ℕ :=
  (Finset.Icc (2:ℕ) K).filter fun (p : ℕ) => p.Prime ∧ (K:ℝ)^v < p
def D (v : ℝ) (K : ℕ) (u : ℕ → ℂ) :=
  (∑ n ∈ Finset.Icc 1 K, ‖1-∏ p ∈ I v K, u p ^ n.factorization p‖^2 / (n:ℝ)) -
  (∑ p ∈ I v K, Real.log ((K:ℝ)/p)*‖1-u p‖^2 / (p:ℝ))
def err (x : ℝ) := (harmonic ⌊x⌋₊:ℝ) - Real.log x
def total (v : ℝ) (K : ℕ) := ∑ p ∈ I v K, err ((K:ℝ)/p) / p
def mass (v : ℝ) (K : ℕ) := ∑ p ∈ I v K, 1/(p:ℝ)

lemma bounds {v : ℝ} {K p : ℕ} (hp : p ∈ I v K) : p.Prime ∧ p ≤ K ∧ (K:ℝ)^v < p := by
  obtain ⟨h,hp,ht⟩ := mem_filter.mp hp
  exact ⟨hp,(mem_Icc.mp h).2,ht⟩


lemma large {v : ℝ} {K : ℕ} (hv : 1/2 ≤ v) (hk : 2 ≤ K)
    {p q : ℕ} (hp : p ∈ I v K) (hq : q ∈ I v K) : K < p*q := by
  have h : Real.sqrt K ≤ (K:ℝ)^v := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ K)) hv
  have ha := h.trans_lt (bounds hp).2.2
  have hb := h.trans_lt (bounds hq).2.2
  have hh : (K:ℝ) < (p:ℝ)*(q:ℝ) := by
    calc
      _ = Real.sqrt K * Real.sqrt K := (Real.mul_self_sqrt (by positivity)).symm
      _ < _ := mul_lt_mul_of_nonneg_of_pos ha hb.le (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans_lt hb)
  exact_mod_cast hh

lemma contrib {v : ℝ} {K : ℕ} (hv : 1/2 ≤ v) (hk : 2 ≤ K)
    (u : ℕ → ℂ) {n : ℕ} (hn : n ∈ Icc 1 K) :
    ‖1-∏ p ∈ I v K, u p ^ n.factorization p‖^2 / (n:ℝ) =
      ∑ p ∈ I v K, if p ∣ n then ‖1-u p‖^2 / (n:ℝ) else 0 := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hn
  by_cases he : ∃ p ∈ I v K, p ∣ n
  · obtain ⟨p,hp,hpn⟩ := he
    have hu (q : ℕ) (hq : q ∈ I v K) (hne : q ≠ p) : ¬ q ∣ n := by
      intro hd
      have hc := (Nat.coprime_primes (bounds hq).1 (bounds hp).1).mpr hne
      exact (large hv hk hq hp).not_ge
        ((Nat.le_of_dvd hl (hc.mul_dvd_of_dvd_of_dvd hd hpn)).trans hh)
    have hpow : n.factorization p = 1 := by
      have h1 := (bounds hp).1.factorization_pos_of_dvd (Nat.ne_of_gt hl) hpn
      have h2 : ¬ 2 ≤ n.factorization p := by
        intro h
        have hd := ((bounds hp).1.pow_dvd_iff_le_factorization (Nat.ne_of_gt hl)).mpr h
        rw [sq] at hd
        exact (large hv hk hp hp).not_ge ((Nat.le_of_dvd hl hd).trans hh)
      omega
    rw [prod_eq_single_of_mem p hp (fun q hq hne => by
      rw [Nat.factorization_eq_zero_of_not_dvd (hu q hq hne),pow_zero]),
      sum_eq_single_of_mem p hp (fun q hq hne => ite_eq_right (hu q hq hne)),
      hpow,pow_one,ite_eq_left hpn]
  · push Not at he
    rw [prod_eq_one (fun p hp => by rw [Nat.factorization_eq_zero_of_not_dvd (he p hp),pow_zero]),
      sum_eq_zero (fun p hp => ite_eq_right (he p hp))]
    simp

lemma mult_sum (p K : ℕ) (hp : p.Prime) (w : ℝ) :
    (∑ n ∈ Icc 1 K, if p ∣ n then w/(n:ℝ) else 0) =
      (harmonic ⌊(K:ℝ)/p⌋₊:ℝ) * w / p := by
  rw [Nat.floor_div_natCast,Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,sum_mul,sum_div,
    ← sum_filter]
  symm
  refine sum_bij (fun n _ => p*n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hl,
      (mul_comm p n).le.trans ((Nat.le_div_iff_mul_le hp.pos).mp hh)⟩,dvd_mul_right _ _⟩
  · intro n _ m _ h
    exact Nat.mul_left_cancel hp.pos h
  · intro n hn
    obtain ⟨hn,m,hm⟩ := mem_filter.mp hn
    obtain ⟨hl,hh⟩ := mem_Icc.mp hn
    refine ⟨m,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩,hm.symm⟩
    · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    · rw [mul_comm,← hm]; exact hh
  · intro n _
    rw [Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

lemma D_eq {v : ℝ} {K : ℕ} (hv : 1/2 ≤ v) (hk : 2 ≤ K) (u : ℕ → ℂ) :
    D v K u = ∑ p ∈ I v K, (err ((K:ℝ)/p) / p) * ‖1-u p‖^2 := by
  unfold D
  rw [sum_congr rfl (fun _ hn => contrib hv hk u hn),sum_comm,← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  rw [mult_sum _ _ (bounds hp).1,err]
  ring


lemma err_pos {x : ℝ} (hx : 1 ≤ x) : 0 ≤ err x :=
  sub_nonneg.mpr (log_le_harmonic_floor x (by linarith))

lemma err_bound {x : ℝ} (hx : 1 ≤ x) :
    |err x - Real.eulerMascheroniConstant| ≤ 2/x := by
  let n := ⌊x⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff x).mpr hx
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hx0 : 0 < x := by linarith
  have hf : (n:ℝ) ≤ x := Nat.floor_le hx0.le
  have hg : x < (n:ℝ) + 1 := Nat.lt_floor_add_one x
  have he := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hu := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp only [Real.eulerMascheroniSeq,Real.eulerMascheroniSeq',Nat.ne_of_gt hn,ite_false] at he hu
  have hl := Real.log_le_log hn0 hf
  have hr := Real.log_le_log hx0 hg.le
  have hm := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (n:ℝ)+1) hn0)
  rw [Real.log_div (by positivity) hn0.ne',add_div,div_self hn0.ne'] at hm
  have he' : 1/(n:ℝ) ≤ 2/x := (div_le_div_iff₀ hn0 hx0).mpr (by linarith)
  change |(harmonic n:ℝ) - Real.log x - Real.eulerMascheroniConstant| ≤ _
  rw [abs_le]
  constructor <;> linarith

lemma spec {v : ℝ} {K : ℕ} (hv : 1/2 ≤ v) (hk : 2 ≤ K) (u : ℕ → ℂ)
    (hu : ∀ p ∈ I v K, ‖u p‖=1) : 0 ≤ D v K u ∧ D v K u ≤ 4*total v K := by
  have he (p : ℕ) (hp : p ∈ I v K) : 0 ≤ err ((K:ℝ)/p)/p := by
    have ht := (bounds hp).1.pos
    refine div_nonneg (err_pos ((one_le_div (by positivity : (0:ℝ)<p)).mpr ?_)) (by positivity)
    exact_mod_cast (bounds hp).2.1
  rw [D_eq hv hk,total,mul_sum]
  constructor
  · exact sum_nonneg fun p hp => mul_nonneg (he p hp) (sq_nonneg _)
  · apply sum_le_sum
    intro p hp
    rw [mul_comm 4]
    apply mul_le_mul_of_nonneg_left _ (he p hp)
    have h := norm_sub_le (1:ℂ) (u p)
    rw [norm_one,hu p hp] at h
    nlinarith [norm_nonneg (1-u p)]

lemma neg_spec {v : ℝ} {K : ℕ} (hv : 1/2 ≤ v) (hk : 2 ≤ K) :
    D v K (fun _ => -1) = 4*total v K := by
  rw [D_eq hv hk,total,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [sub_neg_eq_add,one_add_one_eq_two]
  norm_num [mul_comm]


def pi (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊
def normpi (x : ℝ) := pi x * Real.log x / x
def dens (x : ℝ) := 1 / (x * Real.log x)
def dg (x : ℝ) := deriv (fun t : ℝ => t⁻¹) x * pi x

lemma pnt : Tendsto normpi atTop (𝓝 1) := by
  have hl := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
  simpa only [Pi.div_def,div_div_eq_mul_div] using! hl

lemma pi_lim : Tendsto (fun x => pi x/x) atTop (𝓝 0) := by
  apply (pnt.div_atTop Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [normpi,div_right_comm,mul_div_cancel_right₀ _ (Real.log_pos hx).ne']

def pr (n : ℕ) : ℝ := if n.Prime then 1 else 0

lemma psum (x : ℝ) : (∑ k ∈ Icc 0 ⌊x⌋₊, pr k) = pi x := by
  unfold pr pi
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← Nat.primesLE_card_eq_primeCounting]
  congr 2
  ext k
  simp [Nat.mem_primesLE]

lemma dinv {a b : ℝ} (ha : 1 < a) :
    IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc a b) := by
  have hn (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := by linarith [hx.1]
  have hc : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Set.Icc a b) :=
    ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero 2 (hn x hx))).neg
  apply (hc.congr _).integrableOn_compact isCompact_Icc
  intro x hx
  exact (hasDerivAt_inv (hn x hx)).deriv

lemma dg_int {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : IntervalIntegrable dg volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have h := integrableOn_mul_sum_Icc pr (m:=0) (by linarith : 0 ≤ a)
    (dinv (b:=b) ha)
  simpa only [psum] using! h

lemma abel {v : ℝ} {K : ℕ} (hy : 1 < (K:ℝ)^v) (hyk : (K:ℝ)^v ≤ K) :
    mass v K = pi K/K - pi ((K:ℝ)^v)/((K:ℝ)^v) - ∫ t in (K:ℝ)^v..(K:ℝ), dg t := by
  have he := sum_mul_eq_sub_sub_integral_mul pr (f:=fun t : ℝ => t⁻¹)
    (by linarith : 0 ≤ (K:ℝ)^v) hyk
    (fun x hx => (hasDerivAt_inv (by linarith [hx.1] : x ≠ 0)).differentiableAt) (dinv hy)
  simp only [psum] at he
  simp only [Nat.floor_natCast] at he
  have hs : I v K = (Ioc ⌊(K:ℝ)^v⌋₊ K).filter Nat.Prime := by
    ext p
    simp only [I,mem_filter,mem_Icc,mem_Ioc,Nat.floor_lt (show (0:ℝ) ≤ (K:ℝ)^v by positivity)]
    exact ⟨fun h => ⟨⟨h.2.2,h.1.2⟩,h.2.1⟩,
      fun h => ⟨⟨h.2.two_le,h.1.2⟩,h.2,h.1.1⟩⟩
  rw [mass,hs,sum_filter,intervalIntegral.integral_of_le hyk]
  simp only [pr,mul_ite,mul_one,mul_zero] at he
  simpa only [dg,one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using! he


lemma dens_int {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : IntervalIntegrable dens volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  have hp (x : ℝ) (hx : x ∈ Set.Icc a b) : 1 < x := ha.trans_le hx.1
  have h0 (x : ℝ) (hx : x ∈ Set.Icc a b) : x ≠ 0 := ne_of_gt (zero_lt_one.trans (hp x hx))
  exact continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log h0))
    (fun x hx => mul_ne_zero (h0 x hx) (Real.log_pos (hp x hx)).ne')

lemma dens_eval {b v : ℝ} (hb : 1 < b) (hv : 0 < v) (hu : v < 1) :
    (∫ t in b^v..b, dens t) = -Real.log v := by
  have ha := Real.one_lt_rpow hb hv
  have hab : b^v ≤ b :=
    (Real.rpow_le_rpow_of_exponent_le hb.le hu.le).trans_eq (Real.rpow_one _)
  have hd (x : ℝ) (hx : x ∈ Set.uIcc (b^v) b) :
      HasDerivAt (fun t => Real.log (Real.log t)) (dens x) x := by
    rw [Set.uIcc_of_le hab] at hx
    have h1 := ha.trans_le hx.1
    have hl := Real.hasDerivAt_log (zero_lt_one.trans h1).ne'
    simpa only [dens,div_mul_eq_div_div,one_div] using hl.log (Real.log_pos h1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (dens_int ha hab),
    Real.log_rpow (zero_lt_one.trans hb),Real.log_mul hv.ne' (Real.log_pos hb).ne']
  ring

lemma dg_cmp {x d : ℝ} (hx : 1 < x) (hd : |normpi x-1| ≤ d) :
    ‖dg x + dens x‖ ≤ d * dens x := by
  have h0 : 0 < x := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have he : dg x + dens x = -(normpi x-1) * dens x := by
    unfold dg normpi dens
    rw [(hasDerivAt_inv h0.ne').deriv]
    field_simp
    ring
  have hn : 0 ≤ dens x := by unfold dens;positivity
  rw [he,norm_mul,norm_neg,Real.norm_eq_abs,Real.norm_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right hd hn

lemma dg_lim {v : ℝ} (hv : 0 < v) (hu : v < 1) :
    Tendsto (fun b : ℝ => ∫ t in b^v..b, dg t) atTop (𝓝 (Real.log v)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hl := Real.log_neg hv hu
  have hr : 0 < -Real.log v := neg_pos.mpr hl
  let d := ε/(-Real.log v)/2
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp pnt d hd)
  filter_upwards [eventually_gt_atTop 1,(tendsto_rpow_atTop hv).eventually
    (eventually_ge_atTop N)] with b hb hn
  have ha := Real.one_lt_rpow hb hv
  have hab : b^v ≤ b :=
    (Real.rpow_le_rpow_of_exponent_le hb.le hu.le).trans_eq (Real.rpow_one _)
  have hi := dens_int ha hab
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f:=fun t => dg t + dens t) hab (g:=fun t => d * dens t)
    (Eventually.of_forall (fun t ht => dg_cmp (ha.trans ht.1)
      (by rw [← Real.dist_eq];exact (hN _ (hn.trans ht.1.le)).le)))
    (hi.const_mul d)
  rw [intervalIntegral.integral_add (dg_int ha hab) hi,
    intervalIntegral.integral_const_mul,dens_eval hb hv hu] at h
  rw [dist_eq_norm,sub_eq_add_neg]
  apply h.trans_lt
  unfold d
  rw [div_right_comm,div_mul_cancel₀ _ hr.ne']
  linarith

lemma mass_lim {v : ℝ} (hv : 0 < v) (hu : v < 1) : Tendsto (mass v) atTop (𝓝 (-Real.log v)) := by
  have h := ((pi_lim.sub (pi_lim.comp (tendsto_rpow_atTop hv))).sub
    (dg_lim hv hu)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [sub_self,zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with K hK
  have hb : 1 < (K:ℝ) := by exact_mod_cast (by omega : 1 < K)
  exact (abel (Real.one_lt_rpow hb hv)
    ((Real.rpow_le_rpow_of_exponent_le hb.le hu.le).trans_eq (Real.rpow_one _))).symm


lemma total_err (v : ℝ) {K : ℕ} (hk : 2 ≤ K) :
    |total v K - Real.eulerMascheroniConstant * mass v K| ≤ 2*(pi K/K) := by
  have hCard : ((I v K).card:ℝ) ≤ pi K := by
    rw [pi,Nat.floor_natCast,← Nat.primesLE_card_eq_primeCounting]
    norm_cast
    exact card_le_card (fun p hp => Nat.mem_primesLE.mpr ⟨(bounds hp).2.1,(bounds hp).1⟩)
  have hk0 : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  rw [total,mass,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ I v K, 2/(K:ℝ) := by
      apply sum_le_sum
      intro p hp
      have hp0 : 0 < (p:ℝ) := by exact_mod_cast (bounds hp).1.pos
      have he := err_bound (x:=(K:ℝ)/p) ((one_le_div hp0).mpr (by exact_mod_cast (bounds hp).2.1))
      rw [← div_eq_mul_one_div,← sub_div,abs_div,abs_of_pos hp0]
      apply (div_le_div_of_nonneg_right he hp0.le).trans
      rw [div_div_eq_mul_div,div_right_comm,mul_div_cancel_right₀ _ hp0.ne']
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      calc
        _ ≤ pi K * (2/(K:ℝ)) := mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = _ := by ring

lemma total_lim {v : ℝ} (hv : 0 < v) (hu : v < 1) :
    Tendsto (fun K => 4*total v K) atTop (𝓝 (-4 * Real.eulerMascheroniConstant * Real.log v)) := by
  have h : Tendsto (fun K => total v K - Real.eulerMascheroniConstant*mass v K) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h0 := (pi_lim.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 2
    rw [mul_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall (fun i => norm_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [Real.norm_eq_abs]
    exact total_err v hk
  have he := (h.add ((mass_lim hv hu).const_mul Real.eulerMascheroniConstant)).const_mul 4
  simp only [sub_add_cancel,zero_add] at he
  convert he using 2
  ring

lemma main (v : ℝ) (hv : 1/2 ≤ v) (hu : v < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 2 ≤ M ∧ ∀ K : ℕ, M ≤ K →
    (∀ u : ℕ → ℂ, (∀ p ∈ I v K, ‖u p‖ = 1) → 0 ≤ D v K u ∧
      D v K u ≤ -4*Real.eulerMascheroniConstant*Real.log v+ε) ∧
    |D v K (fun _ => -1)+4*Real.eulerMascheroniConstant*Real.log v| ≤ ε := by
  intro ε he
  obtain ⟨m,h⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.mp (total_lim (by linarith : 0 < v) hu) ε he)
  refine ⟨max 2 m,le_max_left _ _,?_⟩
  intro K hk
  have hk' := (le_max_left _ _).trans hk
  have ht := h K ((le_max_right _ _).trans hk)
  rw [Real.dist_eq] at ht
  constructor
  · intro u hU
    have hh := spec hv hk' u hU
    exact ⟨hh.1,hh.2.trans (by linarith [(abs_lt.mp ht).2])⟩
  · rw [neg_spec hv hk']
    exact (by simpa only [neg_mul,sub_neg_eq_add] using ht.le)


end Large117
end


theorem Conjectures.TriangleLogSaving.Am117b :
open MeasureTheory in
open scoped Classical in
∀ v : ℝ, 1/2 ≤ v → v < 1 →
 let γ := Real.eulerMascheroniConstant
 ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, 2 ≤ M ∧ ∀ K : ℕ, M ≤ K →
 let I : Finset ℕ := (Finset.Icc (2:ℕ) K).filter fun (p : ℕ) => p.Prime ∧ (K:ℝ)^v < p
 let D := fun u : ℕ → ℂ =>
   (∑ n ∈ Finset.Icc 1 K, ‖1-∏ p ∈ I, u p ^ n.factorization p‖^2 / (n:ℝ)) -
   (∑ p ∈ I, Real.log ((K:ℝ)/p)*‖1-u p‖^2 / (p:ℝ))
 (∀ u : ℕ → ℂ, (∀ p ∈ I, ‖u p‖ = 1) → 0 ≤ D u ∧ D u ≤ -4*γ*Real.log v+ε) ∧
 |D (fun _ => -1)+4*γ*Real.log v| ≤ ε := by
  exact Large117.main

