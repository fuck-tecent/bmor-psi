import Mathlib
import Conjectures.TriangleLogSaving.Sf3Cut1

/- The density computation starts with the squarefree expansion and the
   Mobius series proved by kamyururi in TriangleLogSaving.Sf3Cut1. -/
namespace CovSF
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology

def P (a n : ℕ) : Prop := Squarefree n ∧ Nat.Coprime n a
instance (a n : ℕ) : Decidable (P a n) := by unfold P; infer_instance
def rho (a : ℕ) : ℝ := 6/Real.pi^2 * ∏ p ∈ a.primeFactors, (p:ℝ)/(p+1:ℝ)
def w (y : ℝ) : ℝ := Int.fract (1/y^2) * (1-Int.fract (1/y^2))
def W (a M : ℕ) (x : ℝ) : ℝ :=
  (∑ n ∈ (Icc 1 M).filter (P a), w ((n:ℝ)/x)) / x
def Iw : ℝ := ∫ y in Set.Ioi (0:ℝ), w y
def G (d e u v : ℕ) : ℕ := Nat.gcd (d*u^2) (e*v^2)
def coeff (d e u v : ℕ) : ℝ :=
  CutMob.mu u * CutMob.mu v * G d e u v * Real.sqrt (G d e u v) /
    ((d:ℝ)*e*u^2*v^2)
def term (d e : ℕ) (H : ℝ) (z : ℕ × ℕ) : ℝ :=
  if 0 < z.1 ∧ 0 < z.2 ∧ Nat.Coprime z.1 z.2 then
    coeff d e z.1 z.2 * W (z.1*z.2) (⌊H^2⌋₊ / max z.1 z.2)
      (Real.sqrt (H / G d e z.1 z.2))
  else 0

private def dsSet (s : Finset ℕ) (x : ℝ) : Finset ℕ := by
  classical
  exact (Icc 1 ⌊x⌋₊).filter (fun n => Squarefree n ∧ ∀ p ∈ s, ¬p ∣ n)

private def dsRat (s : Finset ℕ) (x : ℝ) := ((dsSet s x).card : ℝ) / x

private lemma dsMem {s : Finset ℕ} {x : ℝ} {n : ℕ} :
    n ∈ dsSet s x ↔ (1 ≤ n ∧ n ≤ ⌊x⌋₊) ∧ Squarefree n ∧ ∀ p ∈ s, ¬p ∣ n := by
  simp only [dsSet, mem_filter, mem_Icc]

set_option maxHeartbeats 540000 in
private lemma dsBase (x : ℝ) (hx : 0 < x) :
    |dsRat ∅ x - ∑ r ∈ range (⌊Real.sqrt x⌋₊ + 1), CutMob.f r| ≤
      (Real.sqrt x)⁻¹ := by
  let B := ⌊Real.sqrt x⌋₊
  have hc : ((dsSet ∅ x).card : ℝ) = ∑ r ∈ Icc 1 B, CutMob.cnt 0 x r := by
    rw [← CutMob.count 0 x le_rfl hx B (by simp [B])]
    have he : dsSet ∅ x = (Ioc 0 ⌊x⌋₊).filter (fun n => Squarefree n) := by
      ext n
      simp [dsMem, Nat.succ_le_iff]
    rw [he, ← sum_boole]
    simp only [Nat.floor_zero, zero_add]
    apply sum_congr rfl
    intro n _
    unfold CutMob.mu
    rw [← Int.cast_pow, ArithmeticFunction.moebius_sq]
    by_cases h : Squarefree n <;> simp [h]
  have hf : ∑ r ∈ Icc 1 B, CutMob.f r = ∑ r ∈ range (B+1), CutMob.f r := by
    apply sum_subset
    · intro r hr
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hr).2)
    intro r hr hn
    have hr' := mem_range.mp hr
    rw [mem_Icc] at hn
    have h0 : r = 0 := by omega
    simp [h0, CutMob.f]
  unfold dsRat
  rw [hc, ← hf, div_sub' hx.ne', abs_div, abs_of_pos hx]
  apply (div_le_iff₀ hx).mpr
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ Icc 1 B, |CutMob.cnt 0 x r - x * CutMob.f r| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ Icc 1 B, (1 : ℝ) := by
      apply sum_le_sum
      intro r hr
      have hr' := (mem_Icc.mp hr).1
      have hm : |CutMob.mu r| ≤ 1 := by
        unfold CutMob.mu
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
      let t := x / (r:ℝ)^2
      have ht : |(⌊t⌋ : ℝ) - t| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [Int.floor_le t, Int.lt_floor_add_one t]
      have he : CutMob.cnt 0 x r - x * CutMob.f r =
          CutMob.mu r * ((⌊t⌋ : ℝ) - t) := by
        simp only [CutMob.cnt, CutMob.f, ite_eq_left hr', zero_add, zero_div, Int.floor_zero,
          Int.cast_zero, sub_zero, t]
        ring
      rw [he, abs_mul]
      simpa only [one_mul] using mul_le_mul hm ht (abs_nonneg _) zero_le_one
    _ = (B : ℝ) := by simp [Nat.card_Icc]
    _ ≤ Real.sqrt x := Nat.floor_le (Real.sqrt_nonneg _)
    _ = (Real.sqrt x)⁻¹ * x := by
      rw [inv_mul_eq_div, eq_div_iff (Real.sqrt_pos.2 hx).ne', ← sq, Real.sq_sqrt hx.le]

private lemma dsStart : Tendsto (dsRat ∅) atTop (𝓝 (6 / Real.pi^2)) := by
  have hs : Tendsto (fun x : ℝ => ∑ r ∈ range (⌊Real.sqrt x⌋₊ + 1), CutMob.f r)
      atTop (𝓝 (6 / Real.pi^2)) :=
    CutMob.sum_mu.tendsto_sum_nat.comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp Real.tendsto_sqrt_atTop))
  have hi : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun x : ℝ => (∑ r ∈ range (⌊Real.sqrt x⌋₊ + 1), CutMob.f r) - (Real.sqrt x)⁻¹)
    (h := fun x : ℝ => (∑ r ∈ range (⌊Real.sqrt x⌋₊ + 1), CutMob.f r) + (Real.sqrt x)⁻¹)
    (by simpa only [sub_zero] using hs.sub hi)
    (by simpa only [add_zero] using hs.add hi)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    linarith only [(abs_le.mp (dsBase x hx)).1]
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    linarith only [(abs_le.mp (dsBase x hx)).2]

set_option maxHeartbeats 540000 in
private lemma dsSplit {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hn : p ∉ s)
    (hs : ∀ q ∈ s, Nat.Prime q) (x : ℝ) (hx : 0 < x) :
    dsRat s x = dsRat (insert p s) x + dsRat (insert p s) (x/p) / p := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hle (m : ℕ) : m ≤ ⌊x/p⌋₊ ↔ p*m ≤ ⌊x⌋₊ := by
    rw [Nat.le_floor_iff (show 0 ≤ x / (p:ℝ) by positivity), le_div_iff₀ hpR, Nat.le_floor_iff hx.le,
      Nat.cast_mul, mul_comm (m:ℝ)]
  have hu : (dsSet s x).filter (fun m => ¬p ∣ m) = dsSet (insert p s) x := by
    ext m
    simp only [mem_filter, dsMem, forall_mem_insert]
    tauto
  have hv : (dsSet (insert p s) (x/p)).card =
      ((dsSet s x).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p*m)
    · intro m hm
      rcases dsMem.mp hm with ⟨⟨hm, hm'⟩, hsf, hd⟩
      refine mem_filter.mpr ⟨dsMem.mpr ⟨⟨Nat.mul_pos hp.pos hm, (hle m).mp hm'⟩,
        Nat.squarefree_mul_iff.mpr ⟨hp.coprime_iff_not_dvd.mpr (hd _ (mem_insert_self _ _)),
          hp.prime.squarefree, hsf⟩, ?_⟩, dvd_mul_right _ _⟩
      intro q hq hdiv
      rcases (hs q hq).dvd_mul.mp hdiv with h|h
      · rcases (Nat.dvd_prime hp).mp h with h1|h2
        · exact (hs q hq).ne_one h1
        · exact hn (h2 ▸ hq)
      · exact hd q (mem_insert_of_mem hq) h
    · intro m _ k _ he
      exact Nat.eq_of_mul_eq_mul_left hp.pos he
    · intro n hn'
      obtain ⟨hm, ⟨m, rfl⟩⟩ := mem_filter.mp hn'
      obtain ⟨⟨hpos, hle'⟩, hsf, hd⟩ := dsMem.mp hm
      obtain ⟨hc, _, hsq⟩ := Nat.squarefree_mul_iff.mp hsf
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
      refine ⟨m, dsMem.mpr ⟨⟨hm1, (hle m).mpr hle'⟩, hsq, ?_⟩, rfl⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hp.coprime_iff_not_dvd.mp hc
      · exact fun h => hd q hq (h.trans (dvd_mul_left _ _))
  have hc := card_filter_add_card_filter_not (s := dsSet s x) (fun n => p ∣ n)
  rw [hu, ← hv] at hc
  unfold dsRat
  rw [← hc, Nat.cast_add]
  field_simp
  ring

set_option maxHeartbeats 540000 in
private lemma dsStep {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hn : p ∉ s)
    (hs : ∀ q ∈ s, Nat.Prime q) {c : ℝ} (hc : Tendsto (dsRat s) atTop (𝓝 c)) :
    Tendsto (dsRat (insert p s)) atTop (𝓝 (c * ((p:ℝ)/(p+1:ℝ)))) := by
  let u := insert p s
  let b := c * ((p:ℝ)/(p+1:ℝ))
  have hpR : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hb : c = b + b/p := by
    unfold b
    field_simp
  have ht : Tendsto (fun x : ℝ => x/p) atTop atTop := tendsto_id.atTop_div_const hp0
  rw [Metric.tendsto_nhds]
  intro ε he
  have he' : 0 < ε/4 := by positivity
  have H (k : ℕ) : ∀ᶠ x : ℝ in atTop,
      |dsRat u x - b| ≤ ε/2 + (1 + |b|) * (1/2:ℝ)^k := by
    induction k with
    | zero =>
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      have hcard : (dsSet u x).card ≤ ⌊x⌋₊ := by
        have h := card_le_card (show dsSet u x ⊆ Icc 1 ⌊x⌋₊ from
          fun _ hn' => mem_Icc.mpr (dsMem.mp hn').1)
        simpa [Nat.card_Icc] using h
      have hle : dsRat u x ≤ 1 := by
        rw [dsRat, div_le_iff₀ hx, one_mul]
        exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hx.le)
      have hge : 0 ≤ dsRat u x := div_nonneg (Nat.cast_nonneg _) hx.le
      rw [pow_zero, mul_one]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hge]; linarith)
    | succ k ih =>
      filter_upwards [eventually_gt_atTop (0:ℝ), (Metric.tendsto_nhds.mp hc) _ he',
        ht.eventually ih] with x hx hcx hk
      rw [Real.dist_eq] at hcx
      have eq : dsRat u x - b = (dsRat s x - c) - (dsRat u (x/p) - b)/p := by
        rw [dsSplit hp hn hs x hx, hb]
        change dsRat u x - b = (dsRat u x + dsRat u (x/p)/p - (b + b/p)) -
          (dsRat u (x/p) - b)/p
        ring
      rw [eq]
      apply (abs_sub _ _).trans
      rw [abs_div, abs_of_pos hp0, pow_succ]
      have hle : |dsRat u (x/p) - b| / p ≤
          (ε/2 + (1 + |b|) * (1/2:ℝ)^k) / 2 :=
        div_le_div₀ (by positivity) hk (by norm_num) hpR
      linarith
  have hlim : Tendsto (fun k : ℕ => (1 + |b|) * (1/2:ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (1 + |b|)
  obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))).exists
  filter_upwards [H k] with x hx
  rw [Real.dist_eq]
  exact hx.trans_lt (by linarith)

private lemma dsAll (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Tendsto (dsRat s) atTop (𝓝 (6/Real.pi^2 * ∏ p ∈ s, (p:ℝ)/(p+1:ℝ))) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty, mul_one] using dsStart
  | @insert p s hn ih =>
    have hs' : ∀ q ∈ s, Nat.Prime q := fun q h => hs q (mem_insert_of_mem h)
    rw [prod_insert hn, mul_comm ((p:ℝ)/(p+1:ℝ)), ← mul_assoc]
    exact dsStep (hs _ (mem_insert_self p s)) hn hs' (ih hs')

private lemma density (a : ℕ) (ha : 0 < a) :
    Tendsto (fun x : ℝ => (((Icc 1 ⌊x⌋₊).filter (P a)).card : ℝ) / x)
      atTop (𝓝 (rho a)) := by
  have h (x : ℝ) : (Icc 1 ⌊x⌋₊).filter (P a) = dsSet a.primeFactors x := by
    ext n
    rw [mem_filter, mem_Icc, P, dsMem]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    constructor
    · intro hc p hp hpn
      obtain ⟨hp', hpa, _⟩ := Nat.mem_primeFactors.mp hp
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp', hpn, hpa⟩) hc
    · intro hd
      exact Nat.coprime_of_dvd fun p hp hpn hpa =>
        hd p (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha.ne'⟩) hpn
  simp_rw [h]
  exact dsAll a.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp


lemma rho_pos (a : ℕ) : 0 < rho a := by
  apply mul_pos (by positivity : 0 < 6/Real.pi^2)
  apply prod_pos
  intro p hp
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  positivity

lemma count_eq (a n : ℕ) :
    ((Icc 1 n).filter (P a)).card = Nat.count (P a) (n+1) := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext m
  simp only [mem_filter, mem_Icc, mem_range]
  have h : P a m → 0 < m := fun u => Nat.pos_of_ne_zero u.1.ne_zero
  exact ⟨fun e => ⟨Nat.lt_succ_of_le e.1.2,e.2⟩,
    fun e => ⟨⟨h e.2,Nat.le_of_lt_succ e.1⟩,e.2⟩⟩

lemma infP (a : ℕ) (ha : 0 < a) : (Set.ofPred (P a)).Infinite := by
  intro hf
  have hsmall : Tendsto (fun x : ℝ => (hf.toFinset.card:ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨x,hx,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((density a ha).eventually (lt_mem_nhds (half_lt_self (rho_pos a)))).and
     (hsmall.eventually (gt_mem_nhds (half_pos (rho_pos a)))))).exists
  have ht : ((((Icc 1 ⌊x⌋₊).filter (P a)).card:ℝ) / x) ≤ hf.toFinset.card / x := by
    rw [count_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.count_le_card hf _)) hx.le
  exact (not_lt_of_ge ht) (h₂.trans h₁)

lemma nthLimit (a : ℕ) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (Nat.nth (P a) n : ℝ) / n) atTop (𝓝 (rho a)⁻¹) := by
  have hi := infP a ha
  have hh : Tendsto (fun n => (Nat.nth (P a) n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.nth_strictMono hi).tendsto_atTop
  have h1 : Tendsto (fun n => (1:ℝ) / Nat.nth (P a) n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hh
  have hd := ((density a ha).comp hh).sub h1
  rw [sub_zero] at hd
  refine (hd.inv₀ (rho_pos a).ne').congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,Nat.floor_natCast,count_eq,Nat.count_nth_succ_of_infinite hi,
    Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_right, inv_div]

lemma gpos {d e u v : ℕ} (hd : 0 < d) (_he : 0 < e) (hu : 0 < u) (_hv : 0 < v) :
    0 < G d e u v :=
  Nat.gcd_pos_of_pos_left _ (by positivity)

lemma w_cont {x : ℝ} (hx : 0 < x) : ContinuousAt w x := by
  have hf : Continuous ((fun z : ℝ => z*(1-z)) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  exact hf.continuousAt.comp (show ContinuousAt (fun y : ℝ => 1/y^2) x by
    exact continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx.ne'))

lemma w_nn (x : ℝ) : 0 ≤ w x :=
  mul_nonneg (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one _).le)

lemma w_bound {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) : ‖w y‖ ≤ 2/(1+x^2) := by
  have h := Int.fract_nonneg (1/y^2)
  have hu : w y ≤ Int.fract (1/y^2) :=
    mul_le_of_le_one_right h (sub_le_self 1 h)
  have hl : Int.fract (1/y^2) ≤ 1/y^2 := by
    rw [Int.fract]
    exact sub_le_self _ (show (0:ℝ) ≤ (⌊1/y^2⌋:ℤ) by exact_mod_cast Int.floor_nonneg.mpr (by positivity : 0 ≤ 1/y^2))
  have hp : 0 < y := hx.trans_le hy
  have hsq : w y * y^2 ≤ 1 := (le_div_iff₀ (by positivity)).mp (hu.trans hl)
  rw [Real.norm_eq_abs,abs_of_nonneg (w_nn _),le_div_iff₀ (by positivity)]
  have hw := hu.trans (Int.fract_lt_one _).le
  linarith only [hw,hsq,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hy 2) (w_nn y)]

lemma major_int : IntegrableOn (fun y : ℝ => 2/(1+y^2)) (Set.Ioi 0) := by
  simpa only [div_eq_mul_inv] using (integrable_inv_one_add_sq.const_mul 2).integrableOn
    (s := Set.Ioi (0:ℝ))

lemma w_int : IntegrableOn w (Set.Ioi 0) := by
  have hc : ContinuousOn w (Set.Ioi (0:ℝ)) := fun _ hx =>
    (w_cont hx).continuousWithinAt
  refine Integrable.mono' major_int (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact w_bound hx le_rfl

lemma iw_pos : 0 < Iw := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ w_nn) w_int).mpr
  have h : 0 < w 2 := by
    have hfrac : Int.fract (1/(2:ℝ)^2) = 1/(2:ℝ)^2 :=
      Int.fract_eq_self.mpr ⟨by norm_num,by norm_num⟩
    unfold w
    rw [hfrac]
    norm_num
  refine Measure.measure_pos_of_mem_nhds volume (x := (2:ℝ)) ?_
  refine inter_mem ?_ (lt_mem_nhds (by norm_num : (0:ℝ) < 2))
  filter_upwards [(w_cont (by norm_num : (0:ℝ) < 2)).eventually (lt_mem_nhds h)] with y hy
  exact ne_of_gt hy
private def wCell (k : ℕ) (x : ℝ) := Set.Ico ((k:ℝ)/x) (((k:ℝ)+1)/x)

private def wRect (a n : ℕ) (x : ℝ) : ℝ → ℝ :=
  (wCell (Nat.count (P a) n) x).indicator (fun _ => w ((n:ℝ)/x))

private def wStep (a M : ℕ) (x y : ℝ) :=
  ∑ n ∈ (Icc 1 M).filter (P a), wRect a n x y

private lemma wCell_iff (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y ∈ wCell k x ↔ ⌊y*x⌋₊ = k := by
  rw [wCell, Set.mem_Ico, div_le_iff₀ hx, lt_div_iff₀ hx, Nat.floor_eq_iff (by positivity)]

private lemma wRect_int (a n : ℕ) (x : ℝ) : Integrable (wRect a n x) := by
  unfold wRect wCell
  exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))

private lemma wRect_value (a n : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ y in Set.Ioi (0:ℝ), wRect a n x y) = w ((n:ℝ)/x)/x := by
  let k := Nat.count (P a) n
  have sub : wCell k x ⊆ Set.Ici 0 := fun _ hy =>
    (show 0 ≤ (k:ℝ)/x by positivity).trans hy.1
  have hle : (k:ℝ)/x ≤ ((k:ℝ)+1)/x :=
    div_le_div_of_nonneg_right (by linarith) hx.le
  rw [← integral_Ici_eq_integral_Ioi]
  unfold wRect
  rw [setIntegral_indicator (show MeasurableSet (wCell k x) from measurableSet_Ico),
      Set.inter_eq_right.mpr sub, setIntegral_const, wCell, Real.volume_real_Ico_of_le hle,
      smul_eq_mul]
  ring

private lemma wStep_int (a M : ℕ) (x : ℝ) : Integrable (wStep a M x) :=
  integrable_finsetSum _ fun n _ => wRect_int a n x

private lemma wStep_value (a M : ℕ) {x : ℝ} (hx : 0 < x) :
    (∫ y in Set.Ioi (0:ℝ), wStep a M x y) = W a M x := by
  unfold wStep W
  rw [integral_finsetSum _ (fun n _ => (wRect_int a n x).integrableOn
    (s := Set.Ioi 0)), Finset.sum_div]
  exact sum_congr rfl fun n _ => wRect_value a n hx

private lemma wNthLower (a : ℕ) (ha : 0 < a) (k : ℕ) :
    k < Nat.nth (P a) k := by
  induction k with
  | zero =>
    exact Nat.pos_of_ne_zero (Nat.nth_mem_of_infinite (infP a ha) 0).1.ne_zero
  | succ k ih =>
    have h := Nat.nth_strictMono (infP a ha) (Nat.lt_succ_self k)
    exact lt_of_le_of_lt ih h

private lemma wStep_eq (a M : ℕ) (ha : 0 < a) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    wStep a M x y = if Nat.nth (P a) ⌊y*x⌋₊ ≤ M then
      w ((Nat.nth (P a) ⌊y*x⌋₊:ℝ)/x) else 0 := by
  let k := ⌊y*x⌋₊
  let b := Nat.nth (P a) k
  have hp : P a b := Nat.nth_mem_of_infinite (infP a ha) k
  have atb : y ∈ wCell (Nat.count (P a) b) x :=
    (wCell_iff _ hx hy).mpr (Nat.count_nth_of_infinite (infP a ha) k).symm
  have off (n : ℕ) (hn : n ∈ (Icc 1 M).filter (P a)) (hne : n ≠ b) :
      wRect a n x y = 0 := by
    unfold wRect
    apply Set.indicator_of_notMem
    intro hh
    have eq : k = Nat.count (P a) n := (wCell_iff _ hx hy).mp hh
    exact hne (by unfold b; rw [eq, Nat.nth_count (mem_filter.mp hn).2])
  unfold wStep
  by_cases h : b ≤ M
  · have hm : b ∈ (Icc 1 M).filter (P a) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hp.1.ne_zero,h⟩, hp⟩
    rw [ite_eq_left h, sum_eq_single_of_mem b hm off, wRect, Set.indicator_of_mem atb]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro n hn
    exact off n hn (fun e => h (e ▸ (mem_Icc.mp (mem_filter.mp hn).1).2))

private lemma wStep_bound (a M : ℕ) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), ‖wStep a M x y‖ ≤ 2/(1+y^2) := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  change 0 < y at hy
  rw [wStep_eq a M ha hx hy]
  split_ifs
  · apply w_bound hy
    apply (le_div_iff₀ hx).mpr
    have hk : (⌊y*x⌋₊:ℝ)+1 ≤ Nat.nth (P a) ⌊y*x⌋₊ := by
      exact_mod_cast (show ⌊y*x⌋₊+1 ≤ Nat.nth (P a) ⌊y*x⌋₊ from wNthLower a ha _)
    exact (Nat.lt_floor_add_one (y*x)).le.trans hk
  · rw [norm_zero]
    positivity

private lemma wmajor (a M : ℕ) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    |W a M x| ≤ ∫ y in Set.Ioi (0:ℝ), 2/(1+y^2) := by
  rw [← wStep_value a M hx, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le major_int (wStep_bound a M ha hx)

private lemma wStep_limit (a : ℕ) (ha : 0 < a) (x : ℝ → ℝ) (m : ℝ → ℕ)
    (hx : Tendsto x atTop atTop) (hm : Tendsto (fun H => (m H:ℝ) / x H) atTop atTop)
    (y : ℝ) (hy : 0 < y) :
    Tendsto (fun H => wStep a (m H) (x H) y) atTop (𝓝 (w ((rho a)⁻¹*y))) := by
  let k := fun H => ⌊y*x H⌋₊
  let b := fun H => Nat.nth (P a) (k H)
  have hk : Tendsto k atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hy hx)
  have hy' : Tendsto (fun H => (k H:ℝ)/x H) atTop (𝓝 y) :=
    (tendsto_nat_floor_mul_div_atTop hy.le).comp hx
  have hv : Tendsto (fun H => (b H:ℝ)/x H) atTop (𝓝 ((rho a)⁻¹*y)) := by
    apply (((nthLimit a ha).comp hk).mul hy').congr'
    filter_upwards [hk.eventually (eventually_gt_atTop 0)] with H hH
    have hn : (k H:ℝ) ≠ 0 := by positivity
    change ((b H:ℝ)/k H)*((k H:ℝ)/x H) = (b H:ℝ)/x H
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn]
  have hpos : 0 < (rho a)⁻¹*y := mul_pos (inv_pos.mpr (rho_pos a)) hy
  apply ((w_cont hpos).tendsto.comp hv).congr'
  let V := (rho a)⁻¹*y + 1
  have lt : (rho a)⁻¹*y < V := lt_add_one _
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    hv.eventually (gt_mem_nhds lt), hm.eventually (eventually_ge_atTop V)] with H hp hl hr
  have hc : b H ≤ m H := Nat.cast_le.mp ((div_le_div_iff_of_pos_right hp).mp
    (le_trans (le_of_lt hl) hr))
  exact ((wStep_eq a (m H) ha hp hy).trans (ite_eq_left hc)).symm

private lemma wlim (a : ℕ) (ha : 0 < a) (x : ℝ → ℝ) (m : ℝ → ℕ)
    (hx : Tendsto x atTop atTop) (hm : Tendsto (fun H => (m H:ℝ) / x H) atTop atTop) :
    Tendsto (fun H => W a (m H) (x H)) atTop (𝓝 (rho a * Iw)) := by
  have hh : Tendsto (fun H => ∫ y in Set.Ioi (0:ℝ), wStep a (m H) (x H) y)
      atTop (𝓝 (∫ y in Set.Ioi (0:ℝ), w ((rho a)⁻¹*y))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ => 2/(1+y^2)) ?_ ?_ major_int ?_
    · exact Eventually.of_forall fun H =>
        (wStep_int a (m H) (x H)).aestronglyMeasurable.restrict
    · filter_upwards [hx.eventually (eventually_gt_atTop 0)] with H hH
      exact wStep_bound a (m H) ha hH
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
      exact wStep_limit a ha x m hx hm y hy
  have ev : (∫ y in Set.Ioi (0:ℝ), w ((rho a)⁻¹*y)) = rho a * Iw := by
    unfold Iw
    rw [integral_comp_mul_left_Ioi w 0 (inv_pos.mpr (rho_pos a)), inv_inv, mul_zero, smul_eq_mul]
  rw [ev] at hh
  apply hh.congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with H hp
  exact wStep_value a (m H) hp


def J (A B : ℕ) (H : ℝ) :=
  let g : ℝ := Nat.gcd A B
  let t := Int.fract (H/g)
  g^2/((A:ℝ)*B)*t*(1-t)

private def primPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 N) ×ˢ (Icc 1 N)).filter (fun z => Nat.Coprime z.1 z.2)

private lemma primMem (u v N : ℕ) :
    (u,v) ∈ primPairs N ↔ ((1 ≤ u ∧ u ≤ N) ∧ (1 ≤ v ∧ v ≤ N)) ∧ Nat.Coprime u v := by
  simp only [primPairs, mem_filter, mem_product, mem_Icc]

private lemma primSum (N : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ r ∈ Icc 1 N, ∑ s ∈ Icc 1 N, f r s) =
    ∑ z ∈ primPairs N, ∑ h ∈ Icc 1 (N / max z.1 z.2), f (h*z.1) (h*z.2) := by
  rw [← Finset.sum_product', Finset.sum_sigma' (σ := fun _ : ℕ × ℕ => ℕ)]
  symm
  refine Finset.sum_nbij'
    (fun a => (a.2*a.1.1,a.2*a.1.2))
    (fun z => ⟨(z.1 / Nat.gcd z.1 z.2, z.2 / Nat.gcd z.1 z.2), Nat.gcd z.1 z.2⟩)
    ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨⟨u,v⟩,h⟩ ha
    simp only [mem_sigma, primMem, mem_Icc] at ha
    obtain ⟨⟨⟨⟨hu,_⟩,⟨hv,_⟩⟩,_⟩,⟨hh,hm⟩⟩ := ha
    have ht := (Nat.le_div_iff_mul_le (show 0 < max u v from
      lt_of_lt_of_le hu (le_max_left _ _))).mp hm
    rw [mul_max_of_nonneg _ _ (Nat.zero_le h), max_le_iff] at ht
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hh hu, ht.1⟩,
      mem_Icc.mpr ⟨Nat.mul_pos hh hv, ht.2⟩⟩
  · rintro ⟨r,s⟩ hz
    simp only [mem_product, mem_Icc] at hz
    obtain ⟨⟨hr,hrN⟩,hs,hsN⟩ := hz
    have hg := Nat.gcd_pos_of_pos_left s hr
    have hu := Nat.div_pos (Nat.gcd_le_left s hr) hg
    have hv := Nat.div_pos (Nat.gcd_le_right r hs) hg
    simp only [mem_sigma, primMem, mem_Icc]
    refine ⟨⟨⟨⟨hu,(Nat.div_le_self _ _).trans hrN⟩,⟨hv,(Nat.div_le_self _ _).trans hsN⟩⟩,
      Nat.coprime_div_gcd_div_gcd hg⟩, hg, ?_⟩
    apply (Nat.le_div_iff_mul_le (lt_of_lt_of_le hu (le_max_left _ _))).mpr
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _), max_le_iff,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left r s), Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)]
    exact ⟨hrN,hsN⟩
  · rintro ⟨⟨u,v⟩,h⟩ ha
    simp only [mem_sigma, primMem, mem_Icc] at ha
    have hh : 0 < h := ha.2.1
    have hc : Nat.Coprime u v := ha.1.2
    simp only [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one, Nat.mul_div_cancel_left _ hh]
  · rintro ⟨r,s⟩ _
    simp only [Nat.mul_div_cancel' (Nat.gcd_dvd_left r s),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right r s)]

private lemma primMu (h u v : ℕ) :
    CutMob.mu (h*u) * CutMob.mu (h*v) =
      if P (u*v) h then CutMob.mu u * CutMob.mu v else 0 := by
  by_cases hp : P (u*v) h
  · rw [ite_eq_left hp]
    obtain ⟨ha,hb⟩ := Nat.coprime_mul_iff_right.mp hp.2
    have hm : (CutMob.mu h)^2 = 1 := by
      unfold CutMob.mu
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hp.1
    have hmul (k : ℕ) (hc : Nat.Coprime h k) : CutMob.mu (h*k) = CutMob.mu h * CutMob.mu k := by
      unfold CutMob.mu
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc, Int.cast_mul]
    rw [hmul u ha, hmul v hb, mul_mul_mul_comm, ← sq, hm, one_mul]
  · rw [ite_eq_right hp]
    by_cases ha : Squarefree (h*u)
    · have hb : ¬ Squarefree (h*v) := fun hs =>
        hp ⟨ha.of_mul_left, (Nat.coprime_of_squarefree_mul ha).mul_right
          (Nat.coprime_of_squarefree_mul hs)⟩
      simp only [CutMob.mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hb,
        Int.cast_zero, mul_zero]
    · simp only [CutMob.mu, ArithmeticFunction.moebius_eq_zero_of_not_squarefree ha,
        Int.cast_zero, zero_mul]

private lemma primJ {d e u v h : ℕ} {H : ℝ} (hd : 0 < d) (he : 0 < e)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < h) (hh : 0 < H) :
    J (d*(h*u)^2) (e*(h*v)^2) H =
      (G d e u v : ℝ)^2 / ((d:ℝ)*e*u^2*v^2) *
      w ((h:ℝ)/Real.sqrt (H/G d e u v)) := by
  have hg : Nat.gcd (d*(h*u)^2) (e*(h*v)^2) = h^2 * G d e u v := by
    rw [show d*(h*u)^2 = h^2*(d*u^2) by ring,
      show e*(h*v)^2 = h^2*(e*v^2) by ring, Nat.gcd_mul_left]
    rfl
  have pg : (0 : ℝ) < G d e u v := by exact_mod_cast gpos hd he hu hv
  have ha : 1 / ((h:ℝ)/Real.sqrt (H/G d e u v))^2 =
      H / ((h:ℝ)^2 * G d e u v) := by
    rw [div_pow, Real.sq_sqrt (div_nonneg hh.le pg.le)]
    field_simp
  simp only [J, hg, Nat.cast_mul, Nat.cast_pow, w, ha]
  field_simp

private lemma primNorm {g H : ℝ} (hg : 0 < g) (hh : 0 < H) :
    g * Real.sqrt g / Real.sqrt (H/g) = g^2 / Real.sqrt H := by
  rw [Real.sqrt_div hh.le, div_div_eq_mul_div, mul_assoc, ← sq, Real.sq_sqrt hg.le, sq]

private lemma primTerm {d e u v h : ℕ} {H : ℝ} (hd : 0 < d) (he : 0 < e)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < h) (hh : 0 < H) :
    CutMob.mu (h*u) * CutMob.mu (h*v) * J (d*(h*u)^2) (e*(h*v)^2) H / Real.sqrt H =
      if P (u*v) h then coeff d e u v * w ((h:ℝ)/Real.sqrt (H/G d e u v)) /
        Real.sqrt (H/G d e u v) else 0 := by
  rw [primMu, primJ hd he hu hv ht hh]
  split
  · have pg : (0 : ℝ) < G d e u v := by exact_mod_cast gpos hd he hu hv
    unfold coeff
    let g := (G d e u v : ℝ)
    let c := CutMob.mu u * CutMob.mu v
    let t := w ((h:ℝ)/Real.sqrt (H/g))
    let l := (d:ℝ)*e*u^2*v^2
    calc
      _ = c * t / l * (g^2 / Real.sqrt H) := by dsimp only [c,t,l,g]; ring
      _ = _ := by dsimp only [c,t,l,g]; rw [← primNorm pg hh]; ring
  · rw [zero_mul, zero_div]

private lemma primTail (d e : ℕ) (H : ℝ) (z : ℕ × ℕ)
    (hz : z ∉ primPairs ⌊H^2⌋₊) : term d e H z = 0 := by
  obtain ⟨u,v⟩ := z
  unfold term
  split
  · rename_i hp
    have hlt : ⌊H^2⌋₊ < max u v := by
      by_contra! hb
      exact hz ((primMem _ _ _).mpr ⟨⟨⟨hp.1,(le_max_left _ _).trans hb⟩,
        ⟨hp.2.1,(le_max_right _ _).trans hb⟩⟩,hp.2.2⟩)
    simp [W, Nat.div_eq_of_lt hlt]
  · rfl

private lemma regroup (d e : ℕ) (hd : 0 < d) (he : 0 < e) {H : ℝ} (hh : 0 < H) :
    (∑ r ∈ Icc 1 ⌊H^2⌋₊, ∑ s ∈ Icc 1 ⌊H^2⌋₊,
      CutMob.mu r * CutMob.mu s * J (d*r^2) (e*s^2) H) / Real.sqrt H =
    ∑' z : ℕ × ℕ, term d e H z := by
  rw [primSum, Finset.sum_div, tsum_eq_sum (primTail d e H)]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ hz
  obtain ⟨⟨⟨hu,_⟩,⟨hv,_⟩⟩,hc⟩ := (primMem u v _).mp hz
  have hp : 0 < u ∧ 0 < v ∧ Nat.Coprime u v := ⟨hu,hv,hc⟩
  simp only [term, ite_eq_left hp]
  rw [Finset.sum_div, W, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh'
  exact primTerm hd he hu hv (mem_Icc.mp hh').1 hh


def Lim (d e : ℕ) (z : ℕ × ℕ) : ℝ :=
  if 0 < z.1 ∧ 0 < z.2 ∧ Nat.Coprime z.1 z.2 then
    coeff d e z.1 z.2 * rho (z.1*z.2) else 0

def Dm (C : ℝ) (d e : ℕ) (z : ℕ × ℕ) : ℝ :=
  ((d:ℝ)*e*C) * (1/(z.1:ℝ)^2 * (1/(z.2:ℝ)^2))

lemma dsumm (C : ℝ) (d e : ℕ) : Summable (Dm C d e) := by
  have hs : Summable (fun n : ℕ => 1/(n:ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  exact (summable_mul_of_summable_norm hs.norm hs.norm).mul_left _

lemma cbound {d e u v : ℕ} (hd : 0 < d) (he : 0 < e) (hu : 0 < u) (hv : 0 < v)
    (hc : Nat.Coprime u v) {C b : ℝ} (hb : |b| ≤ C) :
    |coeff d e u v * b| ≤ Dm C d e (u,v) := by
  have hdv : G d e u v ∣ d*e := by
    have hg₁ : G d e u v ∣ d*e*u^2 := by
      rw [mul_right_comm]
      exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hg₂ : G d e u v ∣ d*e*v^2 := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have h := Nat.dvd_gcd hg₁ hg₂
    rwa [Nat.gcd_mul_left, ((hc.pow_left 2).pow_right 2).gcd_eq_one, mul_one] at h
  have hl : (1:ℝ) ≤ G d e u v := by exact_mod_cast gpos hd he hu hv
  have hG : (G d e u v:ℝ) ≤ (d:ℝ)*e := by exact_mod_cast Nat.le_of_dvd (by positivity) hdv
  have hs : Real.sqrt (G d e u v) ≤ (d:ℝ)*e :=
    (Real.sqrt_le_self_iff.mpr (.inr hl)).trans hG
  have hμ (n : ℕ) : |CutMob.mu n| ≤ 1 := by
    unfold CutMob.mu
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
  have hC := (abs_nonneg b).trans hb
  unfold coeff
  rw [abs_mul,abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (G d e u v)),
    abs_of_nonneg (Real.sqrt_nonneg (G d e u v)),abs_of_pos (by positivity : 0 < (d:ℝ)*e*u^2*v^2)]
  calc
    _ ≤ (1*1*((d:ℝ)*e)*((d:ℝ)*e) / ((d:ℝ)*e*u^2*v^2))*C := by
      gcongr <;> apply hμ
    _ = _ := by simp only [Dm]; field_simp

lemma lsum {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    Summable (fun z => |Lim d e z|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (dsumm (6/Real.pi^2) d e)
  rintro ⟨u,v⟩
  simp only [Lim]
  split
  · next h =>
      apply cbound hd he h.1 h.2.1 h.2.2
      rw [abs_of_pos (rho_pos _)]
      apply mul_le_of_le_one_right (by positivity : 0 ≤ 6/Real.pi^2)
      refine Finset.prod_le_one₀ ?_ ?_
      · intro p _
        exact div_nonneg (Nat.cast_nonneg _) (by positivity)
      · intro p _
        exact (div_le_one (by positivity : 0 < (p:ℝ)+1)).mpr (le_add_of_nonneg_right zero_le_one)
  · rw [abs_zero]
    unfold Dm
    positivity

lemma truncLimit (m g : ℕ) (hm : 0 < m) (hg : 0 < g) :
    Tendsto (fun H : ℝ => ((⌊H^2⌋₊ / m : ℕ) : ℝ) / Real.sqrt (H/g)) atTop atTop := by
  have hm' : (0:ℝ) < m := by positivity
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_div_const
    (by positivity : (0:ℝ) < 2*m))
  filter_upwards [eventually_ge_atTop (2*(m:ℝ)+2)] with H hH
  have h1 : 1 ≤ H := by linarith
  have hp : 0 < H := by linarith
  have hs : Real.sqrt (H/g) ≤ H :=
    (Real.sqrt_le_sqrt (div_le_self hp.le hg')).trans (Real.sqrt_le_self_iff.mpr (.inr h1))
  have hb := Nat.lt_floor_add_one (H^2)
  have hnat : ⌊H^2⌋₊ < (⌊H^2⌋₊ / m + 1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have hcast : (⌊H^2⌋₊:ℝ) < (((⌊H^2⌋₊ / m : ℕ):ℝ)+1)*m := by exact_mod_cast hnat
  refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
  apply (mul_le_mul_of_nonneg_left hs hp.le).trans
  nlinarith only [hcast,hb,hH,show H ≤ H^2 by nlinarith]

lemma limit (d e : ℕ) (hd : 0 < d) (he : 0 < e) :
    Tendsto (fun H => ∑' z, term d e H z) atTop (𝓝 (Iw * ∑' z, Lim d e z)) := by
  let A : ℝ := ∫ y in Set.Ioi (0:ℝ), 2/(1+y^2)
  have ha : 0 ≤ A := integral_nonneg (fun _ => by positivity)
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence (dsumm A d e) ?_ ?_
  · rintro ⟨u,v⟩
    by_cases h : 0 < u ∧ 0 < v ∧ Nat.Coprime u v
    · have hg := gpos hd he h.1 h.2.1
      have hx : Tendsto (fun H : ℝ => Real.sqrt (H / G d e u v)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_div_const (by positivity))
      have hm := truncLimit (max u v) (G d e u v) (lt_max_of_lt_left h.1) hg
      have hlim := (wlim (u*v) (Nat.mul_pos h.1 h.2.1) _ _ hx hm).const_mul
        (coeff d e u v)
      simp only [term,Lim,ite_eq_left h]
      rw [mul_comm Iw, mul_assoc]
      exact hlim
    · simp only [term,Lim,ite_eq_right h,mul_zero]
      exact tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with H hh
    rintro ⟨u,v⟩
    simp only [term,Real.norm_eq_abs]
    split
    · next h =>
        have hg := gpos hd he h.1 h.2.1
        exact cbound hd he h.1 h.2.1 h.2.2 (wmajor _ _ (Nat.mul_pos h.1 h.2.1) (by positivity))
    · rw [abs_zero]
      unfold Dm
      positivity

def L (d e : ℕ) (z : ℕ × ℕ) : ℝ :=
  if 0 < z.1 ∧ 0 < z.2 ∧ Nat.Coprime z.1 z.2 then
    CutMob.mu z.1 * CutMob.mu z.2 * rho (z.1*z.2) * G d e z.1 z.2 *
      Real.sqrt (G d e z.1 z.2) / ((d:ℝ)*e*z.1^2*z.2^2) else 0

lemma l_eq (d e : ℕ) : L d e = Lim d e := by
  funext z
  unfold L Lim
  split
  · unfold coeff
    ring
  · rfl
end
end CovSF

open CovSF


theorem Conjectures.TriangleLogSaving.Fr1 : (let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n:ℝ)
let J := fun (A B : ℕ) (H : ℝ) =>
  let g : ℝ := Nat.gcd A B
  let t := Int.fract (H/g)
  g^2/((A:ℝ)*B)*t*(1-t)
let K := fun (d e : ℕ) (H : ℝ) =>
  let R := Finset.Icc 1 ⌊H^2⌋₊
  ∑ r ∈ R, ∑ s ∈ R, μ r * μ s * J (d*r^2) (e*s^2) H
let f := fun t : ℝ => Int.fract t * (1 - Int.fract t)
let w := fun y : ℝ => f (1/y^2)
let I := ∫ y in Set.Ioi (0:ℝ), w y
MeasureTheory.IntegrableOn w (Set.Ioi 0) ∧ 0 < I ∧
∀ d e : ℕ, 1 ≤ d → 1 ≤ e →
let L := fun z : ℕ × ℕ =>
  let u := z.1
  let v := z.2
  let g : ℝ := Nat.gcd (d*u^2) (e*v^2)
  let ρ := (6/Real.pi^2) * ∏ q ∈ (u*v).primeFactors, (q:ℝ)/(q+1:ℝ)
  if 0 < u ∧ 0 < v ∧ Nat.Coprime u v then
    μ u * μ v * ρ * g * Real.sqrt g / ((d:ℝ)*e*u^2*v^2) else 0
Summable (fun z => |L z|) ∧
∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
 |K d e H / Real.sqrt H - I * ∑' z, L z| ≤ ε) := by
  intro μ J K f w I
  refine ⟨w_int,iw_pos,?_⟩
  intro d e hd he
  change Summable (fun z => |L d e z|) ∧
    ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
    |K d e H / Real.sqrt H - Iw * ∑' z, L d e z| ≤ ε
  rw [l_eq]
  refine ⟨lsum hd he,?_⟩
  intro ε heps
  obtain ⟨H₀,hH₀⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
    (CovSF.limit d e hd he) ε heps)
  refine ⟨max 2 H₀, le_max_left _ _, ?_⟩
  intro H hH
  obtain ⟨ha,hb⟩ := max_le_iff.mp hH
  have eq : K d e H / Real.sqrt H = ∑' z, term d e H z :=
    regroup d e hd he (by linarith : 0 < H)
  rw [eq, ← Real.dist_eq]
  exact (hH₀ H hb).le
