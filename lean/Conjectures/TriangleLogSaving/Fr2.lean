import Mathlib
import Conjectures.TriangleLogSaving.Sf3Cut1
import Conjectures.TriangleLogSaving.SV1

/- The squarefree density lemmas are from our accepted Fr1 proof by sputnikl957.
   The underlying Mobius series and counting formula are by kamyururi in Sf3Cut1. -/
namespace RF
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical

def P (a n : ℕ) : Prop := Squarefree n ∧ Nat.Coprime n a
instance (a n : ℕ) : Decidable (P a n) := by unfold P; infer_instance
def rho (a : ℕ) : ℝ := 6/Real.pi^2 * ∏ p ∈ a.primeFactors, (p:ℝ)/(p+1:ℝ)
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


def c (a n : ℕ) : ℝ := if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
def block (b : ℕ) (H : ℝ) :=
  (Finset.Icc ⌈Real.sqrt (2*H)⌉₊ ⌊Real.sqrt (3*H)⌋₊).filter (P b)
def sqdiv (d : ℕ) := (Finset.Icc 1 d).filter fun t => t^2 ∣ d
def piece (d l R : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 R, if l^2 ∣ d*r^2 then
    CutMob.mu r * (l:ℝ)^2 / (r:ℝ)^2 else 0
def wt (a d : ℕ) := |c a d|/(d:ℝ)^(1/4:ℝ)


private def pcRaw (d l r : ℕ) : ℝ :=
  if l^2 ∣ d*r^2 then CutMob.mu r * (l:ℝ)^2 / (r:ℝ)^2 else 0

private def pcPart (l t r : ℕ) : ℝ :=
  if t ∣ l ∧ l/t ∣ r then (l:ℝ)^2 / (r:ℝ)^2 else 0

private lemma pcRawLe (l r : ℕ) :
    |CutMob.mu r * (l:ℝ)^2 / (r:ℝ)^2| ≤ (l:ℝ)^2 / (r:ℝ)^2 := by
  have hm : |CutMob.mu r| ≤ 1 := by
    unfold CutMob.mu
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := r))
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (l:ℝ)), abs_of_nonneg (sq_nonneg (r:ℝ))]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) hm) (sq_nonneg _)

private lemma pcPartNN (l t r : ℕ) : 0 ≤ pcPart l t r := by
  unfold pcPart
  split <;> positivity

private lemma pcRatio {l t r u m : ℕ} (hu : 0 < u) (hm : 0 < m)
    (hl : t*u = l) (hr : u*m = r) :
    (l:ℝ)^2 / (r:ℝ)^2 = (t:ℝ)^2 * (1 / (m:ℝ)^2) := by
  rw [← hl, ← hr, Nat.cast_mul, Nat.cast_mul]
  field_simp

private lemma pcBasel (s : Finset ℕ) :
    (∑ n ∈ s, (1:ℝ) / (n:ℝ)^2) ≤ 7/4 := by
  have hp : Real.pi ^ 2 / 6 ≤ 7/4 := by
    nlinarith [Real.pi_lt_d2, Real.pi_pos,
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]
  exact (hasSum_zeta_two.summable.sum_le_tsum s (fun n _ => by positivity)).trans
    (hasSum_zeta_two.tsum_eq.le.trans hp)

private lemma pcPartSum (R t : ℕ) {l : ℕ} (hl : 1 ≤ l) :
    (∑ r ∈ Icc 1 R, pcPart l t r) ≤
      (7/4:ℝ) * (if t ∣ l then (t:ℝ)^2 else 0) := by
  by_cases ht : t ∣ l
  · let u := l/t
    have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hl ht) (Nat.pos_of_dvd_of_pos ht hl)
    let A := (Icc 1 R).filter fun r => u ∣ r
    have hinj : Set.InjOn (fun r => r/u) (↑A : Set ℕ) := by
      intro r hr s hs he
      have er : u*(r/u) = r := Nat.mul_div_cancel' (mem_filter.mp hr).2
      have es : u*(s/u) = s := Nat.mul_div_cancel' (mem_filter.mp hs).2
      exact er.symm.trans ((congrArg (fun n => u*n) he).trans es)
    rw [ite_eq_left ht]
    calc
      _ = ∑ r ∈ A, (l:ℝ)^2 / (r:ℝ)^2 := by
        simp only [A, u, Finset.sum_filter, pcPart, ht, true_and]
      _ = (t:ℝ)^2 * ∑ m ∈ A.image (fun r => r/u), (1:ℝ)/(m:ℝ)^2 := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro r hr
        obtain ⟨hr',hdiv⟩ := mem_filter.mp hr
        have hm := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hr').1 hdiv) hu
        exact pcRatio hu hm (Nat.mul_div_cancel' ht) (Nat.mul_div_cancel' hdiv)
      _ ≤ (t:ℝ)^2 * (7/4) :=
        mul_le_mul_of_nonneg_left (pcBasel _) (sq_nonneg _)
      _ = _ := mul_comm _ _
  · simp [pcPart, ht]

private lemma pcOneBound (l r : ℕ) : |pcRaw 1 l r| ≤ pcPart l 1 r := by
  simp only [pcRaw, one_mul, Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0),
    pcPart, one_dvd, true_and, Nat.div_one]
  by_cases h : l ∣ r
  · simp only [ite_eq_left h]
    exact pcRawLe l r
  · simp [h]

lemma pieceLow {l R : ℕ} (hl : 1 ≤ l) (hs : Squarefree l) (hr : l ≤ R) :
    1/4 ≤ |piece 1 l R| := by
  have hmu : |CutMob.mu l| = 1 := by
    unfold CutMob.mu
    exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
  have hll : (0:ℝ) < l := by exact_mod_cast (show 0 < l from hl)
  have he : |pcRaw 1 l l| = 1 := by
    rw [pcRaw, one_mul, ite_eq_left (dvd_refl _), abs_div, abs_mul, hmu, one_mul,
      div_self (by positivity)]
  let s := Icc 1 R
  let f := pcRaw 1 l
  have hlm : l ∈ s := mem_Icc.mpr ⟨hl,hr⟩
  have htot : (∑ r ∈ s, |f r|) ≤ 7/4 := by
    refine (Finset.sum_le_sum fun r _ => pcOneBound l r).trans ?_
    simpa only [one_dvd, ite_true, Nat.cast_one, one_pow, mul_one] using pcPartSum R 1 hl
  have hrest : |∑ r ∈ s.erase l, f r| ≤ 3/4 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h := Finset.sum_erase_add _ (fun r => |f r|) hlm
    change |f l| = 1 at he
    linarith only [h, he, htot]
  have hid : f l = (∑ r ∈ s, f r) - (∑ r ∈ s.erase l, f r) := by
    exact eq_sub_of_add_eq ((add_comm _ _).trans (Finset.sum_erase_add _ f hlm))
  change 1/4 ≤ |∑ r ∈ s, f r|
  have htr : |f l| ≤ |∑ r ∈ s, f r| + |∑ r ∈ s.erase l, f r| :=
    by rw [hid]; exact abs_sub _ _
  change |f l| = 1 at he
  linarith only [htr, he, hrest]

lemma pieceSame {d l : ℕ} (R : ℕ) (hc : Nat.Coprime l d) :
    piece d l R = piece 1 l R := by
  unfold piece
  apply Finset.sum_congr rfl
  intro r _
  have hf : l^2 ∣ d*r^2 ↔ l^2 ∣ r^2 :=
    ⟨(hc.pow_left 2).dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h d⟩
  simp only [one_mul, hf]

private lemma pcFind {d l r : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l) (hf : l^2 ∣ d*r^2) :
    ∃ t ∈ sqdiv d, t ∣ l ∧ l/t ∣ r := by
  let g := Nat.gcd l r
  let t := l/g
  let m := r/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left r hl
  have hgl : g ∣ l := Nat.gcd_dvd_left l r
  have hgr : g ∣ r := Nat.gcd_dvd_right l r
  have hgt : g*t = l := Nat.mul_div_cancel' hgl
  have hgm : g*m = r := Nat.mul_div_cancel' hgr
  have htm : Nat.Coprime t m := Nat.coprime_div_gcd_div_gcd hg
  have haux : g^2*t^2 ∣ g^2*(d*m^2) := by
    rw [← mul_pow, hgt, show g^2*(d*m^2) = d*(g*m)^2 by ring, hgm]
    exact hf
  have hdiv : t^2 ∣ d := ((htm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    ((Nat.mul_dvd_mul_iff_left (pow_pos hg 2)).mp haux)
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hl hgl) hg
  have htd : t ≤ d := Nat.le_of_dvd hd ((dvd_pow_self t (by decide : (2:ℕ) ≠ 0)).trans hdiv)
  refine ⟨t, mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,htd⟩,hdiv⟩, Nat.div_dvd_of_dvd hgl, ?_⟩
  change l / (l/g) ∣ r
  rw [Nat.div_div_self hgl (by omega : l ≠ 0)]
  exact hgr

private lemma pcManyBound {d l : ℕ} (r : ℕ) (hd : 1 ≤ d) (hl : 1 ≤ l) :
    |pcRaw d l r| ≤ ∑ t ∈ sqdiv d, pcPart l t r := by
  unfold pcRaw
  by_cases hf : l^2 ∣ d*r^2
  · rw [ite_eq_left hf]
    obtain ⟨t,ht,ha⟩ := pcFind hd hl hf
    refine (pcRawLe l r).trans ?_
    calc
      _ = pcPart l t r := by rw [pcPart, ite_eq_left ha]
      _ ≤ _ := Finset.single_le_sum (f := fun j => pcPart l j r)
        (fun j _ => pcPartNN l j r) ht
  · rw [ite_eq_right hf, abs_zero]
    exact Finset.sum_nonneg fun t _ => pcPartNN l t r

lemma pieceUp {d l : ℕ} (R : ℕ) (hd : 1 ≤ d) (hl : 1 ≤ l) :
    |piece d l R| ≤ 2 * ∑ t ∈ sqdiv d, if t ∣ l then (t:ℝ)^2 else 0 := by
  change |∑ r ∈ Icc 1 R, pcRaw d l r| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ Icc 1 R, ∑ t ∈ sqdiv d, pcPart l t r :=
      Finset.sum_le_sum fun r _ => pcManyBound r hd hl
    _ = ∑ t ∈ sqdiv d, ∑ r ∈ Icc 1 R, pcPart l t r := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t _
      have hnn : 0 ≤ (if t ∣ l then (t:ℝ)^2 else 0) := by split <;> positivity
      exact (pcPartSum R t hl).trans (mul_le_mul_of_nonneg_right (by norm_num) hnn)


lemma blockMem {b l : ℕ} {H : ℝ} (hH : 4 ≤ H) (hl : l ∈ block b H) :
    1 ≤ l ∧ P b l ∧ l ≤ ⌊H^2⌋₊ ∧
    1/8 ≤ Real.sin (Real.pi*H/(l:ℝ)^2)/Real.pi := by
  obtain ⟨hm,hp⟩ := mem_filter.mp hl
  have lo : Real.sqrt (2*H) ≤ l := Nat.ceil_le.mp (mem_Icc.mp hm).1
  have hi : (l:ℝ) ≤ Real.sqrt (3*H) :=
    (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (mem_Icc.mp hm).2
  have lp : (1:ℝ) ≤ l := (Real.one_le_sqrt.mpr (show 1 ≤ 2*H by linarith only [hH])).trans lo
  have ls : 0 < (l:ℝ)^2 := by
    have : 0 < (l:ℝ) := by linarith only [lp]
    positivity
  have h1 : 2*H ≤ (l:ℝ)^2 := (Real.sqrt_le_iff.mp lo).2
  have h2 : (l:ℝ)^2 ≤ 3*H :=
    (Real.le_sqrt (Nat.cast_nonneg _) (by linarith only [hH])).mp hi
  refine ⟨by exact_mod_cast lp,hp,?_,?_⟩
  · apply (Nat.le_floor_iff (sq_nonneg _)).mpr
    have he : Real.sqrt (3*H) ≤ H :=
      Real.sqrt_le_iff.mpr ⟨by linarith only [hH], by nlinarith only [hH]⟩
    exact (hi.trans he).trans (by nlinarith only [hH])
  · have hpi := Real.pi_pos
    have hhi : Real.pi*H/(l:ℝ)^2 ≤ Real.pi/2 :=
      (div_le_iff₀ ls).mpr (by linarith only [mul_le_mul_of_nonneg_left h1 hpi.le])
    have hlo : Real.pi/6 ≤ Real.pi*H/(l:ℝ)^2 :=
      (le_div_iff₀ ls).mpr (by
        linarith only [mul_le_mul_of_nonneg_left h2 hpi.le, mul_pos hpi (show 0 < H by linarith)])
    have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ Real.pi/6 by linarith only [hpi]) hhi hlo
    rw [Real.sin_pi_div_six] at hs
    exact (le_div_iff₀ hpi).mpr (by linarith only [hs,Real.pi_lt_four])

lemma blockSize (b D : ℕ) (hb : 0 < b) :
    ∀ᶠ H : ℝ in atTop, rho b * Real.sqrt H / 10 ≤ ((block b H).card : ℝ) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ D →
        (((block b H).filter fun l => t ∣ l).card : ℝ) ≤
          4 * rho b * Real.sqrt H / (t:ℝ) := by
  let C (x : ℝ) := (Icc 1 ⌊x⌋₊).filter (P b)
  have hr := rho_pos b
  have env : ∀ᶠ x : ℝ in atTop, 99/100 * rho b * x ≤ ((C x).card : ℝ) ∧
      ((C x).card : ℝ) ≤ 101/100 * rho b * x := by
    filter_upwards [(Metric.tendsto_nhds.mp (density b hb)) (rho b / 100) (by positivity),
      eventually_gt_atTop (0:ℝ)] with x hx hp
    rw [Real.dist_eq] at hx
    change |((C x).card : ℝ)/x - rho b| < rho b / 100 at hx
    obtain ⟨hl,hu⟩ := abs_lt.mp hx
    exact ⟨(le_div_iff₀ hp).mp (by linarith only [hl]),
      (div_le_iff₀ hp).mp (by linarith only [hu])⟩
  obtain ⟨A,hA⟩ := eventually_atTop.mp env
  filter_upwards [eventually_ge_atTop (4:ℝ),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop A),
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (max A 0 * (D:ℝ)))]
    with H hH hA1 hA2
  have hs := Real.sqrt_nonneg H
  have sq := Real.sq_sqrt (show 0 ≤ H by linarith only [hH])
  constructor
  · let x := 3/2 * Real.sqrt H
    let y := 17/10 * Real.sqrt H
    have x0 : 0 ≤ x := by unfold x; positivity
    have hxl : Real.sqrt (2*H) ≤ x := by
      refine Real.sqrt_le_iff.mpr ⟨x0,?_⟩
      unfold x
      rw [mul_pow, sq]
      linarith only [hH]
    have hyu : y ≤ Real.sqrt (3*H) := by
      apply Real.le_sqrt_of_sq_le
      unfold y
      rw [mul_pow, sq]
      linarith only [hH]
    have he : C y ⊆ C x ∪ block b H := by
      intro l hl
      obtain ⟨hlm,pl⟩ := mem_filter.mp hl
      obtain ⟨hl1,hly⟩ := mem_Icc.mp hlm
      by_cases hx : l ≤ ⌊x⌋₊
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hl1,hx⟩,pl⟩))
      · have xl : x < (l:ℝ) := (Nat.floor_lt x0).mp (lt_of_not_ge hx)
        exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.ceil_le.mpr (hxl.trans xl.le), hly.trans (Nat.floor_mono hyu)⟩,pl⟩))
    have hm : ((C y).card : ℝ) ≤ ((C x).card : ℝ) + ((block b H).card : ℝ) := by
      exact_mod_cast (card_le_card he).trans (card_union_le _ _)
    have hl := (hA y (by unfold y; linarith only [hA1,hs])).1
    have hu := (hA x (by unfold x; linarith only [hA1,hs])).2
    unfold y at hl
    unfold x at hu
    unfold x y at hm
    linarith only [hm,hl,hu,mul_nonneg hr.le hs]
  · intro t ht htD
    have tp : (0:ℝ) < t := by exact_mod_cast (show 0 < t from ht)
    let z := 2*Real.sqrt H/(t:ℝ)
    have z0 : 0 ≤ z := by unfold z; positivity
    have hz : A ≤ z := by
      apply (le_div_iff₀ tp).mpr
      have he : A*(t:ℝ) ≤ max A 0 * (D:ℝ) :=
        mul_le_mul (le_max_left _ _) (by exact_mod_cast htD)
          (Nat.cast_nonneg _) (le_max_right _ _)
      linarith only [he,hA2,hs]
    have hm : ((block b H).filter fun l => t ∣ l).card ≤ (C z).card := by
      apply card_le_card_of_injOn (fun l => l/t)
      · intro l hl
        obtain ⟨hlb,htl⟩ := mem_filter.mp hl
        obtain ⟨hl1,pl,_⟩ := blockMem hH hlb
        have he : l/t*t = l := Nat.div_mul_cancel htl
        have hd : l/t ∣ l := ⟨t,he.symm⟩
        have h1 : 1 ≤ l/t := Nat.pos_of_ne_zero (by
          intro hn
          rw [hn,zero_mul] at he
          omega)
        have h2 : l/t ≤ ⌊z⌋₊ := by
          apply (Nat.le_floor_iff z0).mpr
          apply (le_div_iff₀ tp).mpr
          rw [← Nat.cast_mul,he]
          have lu : (l:ℝ) ≤ Real.sqrt (3*H) :=
            (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (mem_Icc.mp (mem_filter.mp hlb).1).2
          exact lu.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by rw [mul_pow, sq]; linarith only [hH]⟩)
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2⟩,
          pl.1.squarefree_of_dvd hd, pl.2.coprime_dvd_left hd⟩
      · intro i hi j hj he
        change i/t = j/t at he
        exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
          ((congrArg (fun r : ℕ => r*t) he).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))
    have hmR : (((block b H).filter fun l => t ∣ l).card : ℝ) ≤ ((C z).card : ℝ) := by
      exact_mod_cast hm
    refine hmR.trans ((hA z hz).2.trans ?_)
    unfold z
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg hr.le hs]) tp.le


private def pcVal (a q : ℕ) : ℝ :=
  if P a q then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0

private lemma pcCount (a Y : ℕ) :
    (((Icc 1 Y).filter (P a)).card : ℝ) ≤ ∑ q ∈ Icc 1 Y, pcVal a q := by
  rw [← Finset.sum_boole]
  refine sum_le_sum fun q hq => ?_
  unfold pcVal
  by_cases h : P a q
  · simp only [ite_eq_left h]
    have hp : 0 < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (show 0 < q from (mem_Icc.mp hq).1)
    apply one_le_pow₀
    rw [le_div_iff₀ hp, one_mul]
    exact Nat.cast_le.mpr (Nat.totient_le q)
  · simp [h]

set_option maxHeartbeats 480000 in
private lemma pcPositive (a : ℕ) (ha : 1 ≤ a) :
    0 < ∑' d : ℕ, c a d / (d:ℝ) := by
  obtain ⟨C, _, hSV⟩ := Conjectures.TriangleLogSaving.SV1.2.2.2
  let K := ∏ p ∈ a.primeFactors, (1 - (p:ℝ)^(-(1/2:ℝ)))⁻¹
  let M := 6/Real.pi^2 * ∑' d : ℕ, c a d / (d:ℝ)
  have hr : 0 < rho a / 2 := half_pos (rho_pos a)
  have ht := (density a ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hc := ht.eventually_const_lt (half_lt_self (rho_pos a))
  have hs : Tendsto (fun Y : ℕ => Real.sqrt (Y:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨Y, hY, hn, hl⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hc.and (hs.eventually_gt_atTop (C*K / (rho a/2))))).exists
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  change rho a/2 < (((Icc 1 ⌊(Y:ℝ)⌋₊).filter (P a)).card : ℝ) / (Y:ℝ) at hn
  rw [Nat.floor_natCast, lt_div_iff₀ hy] at hn
  have hbig : rho a/2 * (Y:ℝ) < ∑ q ∈ Icc 1 Y, pcVal a q :=
    hn.trans_le (pcCount a Y)
  have hsmall : C * Real.sqrt (Y:ℝ) * K < rho a/2 * (Y:ℝ) := by
    calc
      _ = C*K * Real.sqrt (Y:ℝ) := by ring
      _ < Real.sqrt (Y:ℝ) * (rho a/2) * Real.sqrt (Y:ℝ) :=
        mul_lt_mul_of_pos_right ((div_lt_iff₀ hr).mp hl) (Real.sqrt_pos.mpr hy)
      _ = rho a/2 * (Y:ℝ) := by
        rw [mul_comm (Real.sqrt (Y:ℝ)) (rho a/2), mul_assoc, Real.mul_self_sqrt hy.le]
  have hb : |(∑ q ∈ Icc 1 Y, pcVal a q) - M * (Y:ℝ)| ≤
      C * Real.sqrt (Y:ℝ) * K := hSV a Y ha hY
  have hm : 0 < M * (Y:ℝ) := by
    linarith only [(abs_le.mp hb).2, hbig, hsmall]
  by_contra! hnpos
  have hnon : M ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 6/Real.pi^2) hnpos
  exact hm.not_ge (mul_nonpos_of_nonpos_of_nonneg hnon hy.le)

private lemma pcPartial {f : ℕ → ℝ} (hf : Summable f) (h0 : f 0 = 0) :
    Tendsto (fun N : ℕ => ∑ d ∈ Icc 1 N, f d) atTop (𝓝 (∑' d, f d)) := by
  apply (hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr
  intro N
  change (∑ d ∈ range (N+1), f d) = _
  symm
  apply sum_subset
  · intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)
  intro d hd hnot
  rw [mem_Icc] at hnot
  rw [mem_range] at hd
  rwa [show d = 0 by omega]

lemma pickCut (a : ℕ) (ha : 1 ≤ a) :
    ∃ m : ℝ, 0 < m ∧ ∃ L : ℕ, 1 ≤ L ∧
      m ≤ (∑ d ∈ Finset.Icc 1 L, c a d / (d:ℝ)) ∧
      ∀ D : ℕ, L ≤ D → (∑ d ∈ Finset.Ioc L D, wt a d) ≤ m/4000 := by
  obtain ⟨_, _, hOne⟩ := Conjectures.TriangleLogSaving.SV1.2.1 1 one_pos
  obtain ⟨_, _, hQt⟩ := Conjectures.TriangleLogSaving.SV1.2.1 (1/4) (by norm_num)
  have hc : Summable (fun d : ℕ => c a d / (d:ℝ)) := by
    have hs : Summable (fun d : ℕ => |c a d| * (d:ℝ)^(-(1:ℝ))) := (hOne a ha).1
    apply Summable.of_norm
    refine hs.congr fun d => ?_
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, Real.rpow_neg_one, div_eq_mul_inv]
  have hw : Summable (wt a) := by
    have hs : Summable (fun d : ℕ => |c a d| * (d:ℝ)^(-(1/4:ℝ))) := (hQt a ha).1
    refine hs.congr fun d => ?_
    rw [wt, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv]
  let m := (∑' d : ℕ, c a d / (d:ℝ))/2
  have hm : 0 < m := half_pos (pcPositive a ha)
  have h1 := (pcPartial hc (by simp)).eventually_const_lt (half_lt_self (pcPositive a ha))
  have h2 := (pcPartial hw (by simp [wt, c])).eventually_const_lt
    (sub_lt_self (∑' d, wt a d) (show 0 < m/4000 by positivity))
  obtain ⟨L, hL, hlo, hhi⟩ := ((eventually_ge_atTop (1:ℕ)).and (h1.and h2)).exists
  refine ⟨m, hm, L, hL, hlo.le, ?_⟩
  intro D hD
  have hsum : (∑ d ∈ Icc 1 L, wt a d) + (∑ d ∈ Ioc L D, wt a d) =
      ∑ d ∈ Icc 1 D, wt a d := by
    have he (n : ℕ) : Icc 1 n = Ioc 0 n := by
      ext d
      simp only [mem_Icc, mem_Ioc]
      omega
    rw [he L, he D, sum_Ioc_consecutive _ (Nat.zero_le L) hD]
  have hfull : (∑ d ∈ Icc 1 D, wt a d) ≤ ∑' d, wt a d :=
    hw.sum_le_tsum _ fun d _ => by unfold wt; positivity
  change (∑' d, wt a d) - m/4000 < ∑ d ∈ Icc 1 L, wt a d at hhi
  linarith only [hfull, hsum, hhi]


lemma smallSetBound (s : Finset ℕ) (g : ℕ → ℕ) {A M : ℝ}
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hg : ∀ t ∈ s, 1 ≤ g t ∧ (g t:ℝ) ≤ A)
    (hi : Set.InjOn g (↑s : Set ℕ)) (hm : ∀ t ∈ s, (t:ℝ) ≤ M) :
    (∑ t ∈ s, (t:ℝ)) ≤ A * M := by
  have hu : s.card ≤ (Finset.Icc 1 ⌊A⌋₊).card := by
    refine Finset.card_le_card_of_injOn g ?_ hi
    intro t ht
    exact mem_Icc.mpr ⟨(hg t ht).1,Nat.le_floor (hg t ht).2⟩
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hu
  calc
    _ ≤ ∑ _t ∈ s, M := Finset.sum_le_sum hm
    _ = (s.card:ℝ)*M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hu).trans (Nat.floor_le hA)) hM

lemma sqdivBound {d : ℕ} (hd : 1 ≤ d) :
    (∑ t ∈ sqdiv d, (t:ℝ)) ≤ 2*(d:ℝ)^(3/4:ℝ) := by
  let A := (d:ℝ)^(3/8:ℝ)
  let B := (d:ℝ)^(1/4:ℝ)
  let C := (d:ℝ)^(1/2:ℝ)
  let f := fun t : ℕ => d / t^2
  let p := fun t : ℕ => (t:ℝ) ≤ A
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hp (t : ℕ) (ht : t ∈ sqdiv d) : 0 < t := (mem_Icc.mp (mem_filter.mp ht).1).1
  have hf (t : ℕ) (ht : t ∈ sqdiv d) : t^2 * f t = d :=
    Nat.mul_div_cancel' (mem_filter.mp ht).2
  have hf1 (t : ℕ) (ht : t ∈ sqdiv d) : 1 ≤ f t := by
    by_contra! hh
    have he := hf t ht
    rw [show f t = 0 by omega, mul_zero] at he
    omega
  have ha : A * A = (d:ℝ)^(3/4:ℝ) := by
    unfold A
    rw [← Real.rpow_add hd0]
    norm_num
  have hb : B * C = (d:ℝ)^(3/4:ℝ) := by
    unfold B C
    rw [← Real.rpow_add hd0]
    norm_num
  have hc : C ^ 2 = (d:ℝ) := by
    unfold C
    rw [← Real.rpow_mul_natCast hd0.le]
    norm_num
  have hg : A^2 * B = d := by
    rw [sq, ha]
    unfold B
    rw [← Real.rpow_add hd0]
    norm_num
  have h1 : (∑ t ∈ (sqdiv d).filter p, (t:ℝ)) ≤ A*A := by
    refine smallSetBound _ id (by unfold A; positivity) (by unfold A; positivity) ?_
      (fun _ _ _ _ e => e) (fun _ ht => (mem_filter.mp ht).2)
    intro t ht
    exact ⟨hp t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have h2 : (∑ t ∈ (sqdiv d).filter (fun t => ¬ p t), (t:ℝ)) ≤ B*C := by
    refine smallSetBound _ f (by unfold B; positivity) (by unfold C; positivity) ?_ ?_ ?_
    · intro t ht
      obtain ⟨ht,hn⟩ := mem_filter.mp ht
      refine ⟨hf1 t ht, ?_⟩
      have hle : A ≤ (t:ℝ) := le_of_not_ge hn
      have ht2 : 0 < (t:ℝ) := Nat.cast_pos.mpr (hp t ht)
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht2)
      rw [show (t:ℝ)^2 * (f t:ℝ) = d by exact_mod_cast hf t ht, ← hg]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold A; positivity) hle 2)
        (by unfold B; positivity)
    · intro t ht u hu e
      have ht' := (mem_filter.mp ht).1
      have hu' := (mem_filter.mp hu).1
      have eq := (hf t ht').trans (hf u hu').symm
      rw [e] at eq
      have he := Nat.eq_of_mul_eq_mul_right (show 0 < f u from hf1 u hu') eq
      nlinarith
    · intro t ht
      have ht' := (mem_filter.mp ht).1
      have he : t^2 ≤ d := Nat.le_of_dvd hd (mem_filter.mp ht').2
      have hh : (t:ℝ)^2 ≤ (d:ℝ) := by exact_mod_cast he
      have hC : 0 ≤ C := by unfold C; positivity
      nlinarith
  rw [← Finset.sum_filter_add_sum_filter_not (sqdiv d) p (fun t => (t:ℝ))]
  rw [ha] at h1
  rw [hb] at h2
  linarith

def row (a d l R : ℕ) : ℝ := c a d / (d:ℝ) * piece d l R
def total (a D l R : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 D, row a d l R

lemma costRows (a d R : ℕ) (U : Finset ℕ) (Z : ℝ) (hd : 1 ≤ d) (hz : 0 ≤ Z)
    (hl : ∀ l ∈ U, 1 ≤ l)
    (hm : ∀ t : ℕ, 1 ≤ t → t ≤ d →
      (((U.filter fun l => t ∣ l).card : ℝ)) ≤ 4*Z/(t:ℝ)) :
    (∑ l ∈ U, |row a d l R|) ≤ 16*Z * wt a d := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hpiece : (∑ l ∈ U, |piece d l R|) ≤ 16*Z*(d:ℝ)^(3/4:ℝ) := by
    calc
      _ ≤ ∑ l ∈ U, 2 * ∑ t ∈ sqdiv d, if t ∣ l then (t:ℝ)^2 else 0 :=
        sum_le_sum fun l h => pieceUp R hd (hl l h)
      _ = 2 * ∑ t ∈ sqdiv d, ∑ l ∈ U, if t ∣ l then (t:ℝ)^2 else 0 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 2 * ∑ t ∈ sqdiv d, 4*Z*(t:ℝ) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun t ht => ?_) (by norm_num)
        obtain ⟨ht1,htd⟩ := mem_Icc.mp (mem_filter.mp ht).1
        have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr ht1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (hm t ht1 htd) (sq_nonneg (t:ℝ))).trans ?_
        exact le_of_eq (by field_simp)
      _ = 2 * (4*Z * ∑ t ∈ sqdiv d, (t:ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ 2 * (4*Z * (2*(d:ℝ)^(3/4:ℝ))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sqdivBound hd)
          (by positivity)) (by norm_num)
      _ = _ := by ring
  have hr : (d:ℝ)^(3/4:ℝ) * (d:ℝ)^(1/4:ℝ) = d := by
    rw [← Real.rpow_add hp]
    norm_num
  simp only [row,abs_mul,abs_div,Nat.abs_cast,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hpiece (div_nonneg (abs_nonneg (c a d)) hp.le)).trans ?_
  unfold wt
  apply le_of_eq
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_eq_div_iff hp.ne' (by positivity : (d:ℝ)^(1/4:ℝ) ≠ 0)).mpr
  linear_combination 16 * Z * |c a d| * hr

lemma expand (a D l R : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R,
      if l^2 ∣ d*r^2 then c a d*CutMob.mu r/((d:ℝ)*r^2) else 0) * (l:ℝ)^2 =
      total a D l R := by
  unfold total row piece
  rw [Finset.sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine sum_congr rfl fun r _ => ?_
  split <;> ring

lemma mainTail {a L D l R : ℕ} {m : ℝ} (hL : 1 ≤ L) (hD : L ≤ D)
    (hm : 0 < m) (hmL : m ≤ ∑ d ∈ Finset.Icc 1 L, c a d / (d:ℝ))
    (hl : 1 ≤ l) (hs : P (a * Nat.factorial L) l) (hr : l ≤ R) :
    m / 4 ≤ |total a D l R| + ∑ d ∈ Finset.Ioc L D, |row a d l R| := by
  have hs1 : total a L l R = (∑ d ∈ Finset.Icc 1 L, c a d / (d:ℝ)) * piece 1 l R := by
    unfold total
    rw [sum_mul]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨hd1,hdL⟩ := mem_Icc.mp hd
    have hcop : Nat.Coprime l d :=
      Nat.Coprime.of_dvd_right ((Nat.dvd_factorial hd1 hdL).trans
        (dvd_mul_left _ a)) hs.2
    exact congrArg (fun z => c a d / (d:ℝ) * z) (pieceSame R hcop)
  have hh : m / 4 ≤ |total a L l R| := by
    rw [hs1,abs_mul,abs_of_pos (hm.trans_le hmL),div_eq_mul_one_div]
    exact mul_le_mul hmL (pieceLow hl hs.1 hr) (by norm_num) (hm.trans_le hmL).le
  have hsplit : total a D l R = total a L l R + ∑ d ∈ Finset.Ioc L D, row a d l R := by
    have he : Finset.Icc 1 D = Finset.Icc 1 L ∪ Finset.Ioc L D := by
      ext i
      simp only [mem_union,mem_Icc,mem_Ioc]
      omega
    unfold total
    rw [he, sum_union (by
      refine Finset.disjoint_left.mpr ?_
      intro i hi hj
      exact (not_lt.mpr (mem_Icc.mp hi).2) (mem_Ioc.mp hj).1)]
  rw [← sub_eq_iff_eq_add.mpr hsplit] at hh
  exact (hh.trans (abs_sub _ _)).trans
    (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)

def amp (a D : ℕ) (H : ℝ) (l : ℕ) :=
  total a D l ⌊H^2⌋₊ * Real.sin (Real.pi*H/(l:ℝ)^2)/Real.pi

lemma lowerAverage {a D L : ℕ} {m H : ℝ}
    (hL : 1 ≤ L) (hD : L ≤ D) (hm : 0 < m)
    (hmL : m ≤ ∑ d ∈ Finset.Icc 1 L, c a d / (d:ℝ))
    (hw : (∑ d ∈ Finset.Ioc L D, wt a d) ≤ m/4000)
    (hH : 4 ≤ H)
    (U : Finset ℕ) (Z : ℝ) (hz : 0 ≤ Z) (hcard : Z/10 ≤ (U.card:ℝ))
    (hl : ∀ l ∈ U, l ∈ block (a * Nat.factorial L) H)
    (hcount : ∀ t : ℕ, 1 ≤ t → t ≤ D →
      (((U.filter fun l => t ∣ l).card : ℝ)) ≤ 4*Z/(t:ℝ)) :
    Z/10 * (m/64)^2 ≤ ∑ l ∈ U, (amp a D H l)^2 := by
  let R := ⌊H^2⌋₊
  let T := Finset.Ioc L D
  have hl1 (l) (h : l ∈ U) := (blockMem hH (hl l h)).1
  have htail : (∑ l ∈ U, ∑ d ∈ T, |row a d l R|) ≤ (U.card:ℝ)*(m/8) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ d ∈ T, 16*Z * wt a d := by
        refine sum_le_sum fun d hd => ?_
        obtain ⟨hd1,hd2⟩ := mem_Ioc.mp hd
        exact costRows a d R U Z (hL.trans hd1.le) hz hl1
          (fun t ht ht' => hcount t ht (ht'.trans hd2))
      _ ≤ 16*Z*(m/4000) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hcard hm.le]
  have hpoint (l) (h : l ∈ U) :
      m/4 ≤ 8*|amp a D H l| + ∑ d ∈ T, |row a d l R| := by
    obtain ⟨hl0,hs,hr,htrig⟩ := blockMem hH (hl l h)
    refine (mainTail hL hD hm hmL hl0 hs hr).trans (add_le_add ?_ le_rfl)
    unfold amp
    rw [mul_div_assoc, abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) htrig)]
    have h := mul_le_mul_of_nonneg_left htrig (abs_nonneg (total a D l R))
    unfold R at h
    linarith
  have hadd := sum_le_sum hpoint
  rw [sum_const,nsmul_eq_mul,sum_add_distrib, ← Finset.mul_sum] at hadd
  have hs : (U.card:ℝ) * (m/64) ≤ ∑ l ∈ U, |amp a D H l| := by
    linarith only [hadd,htail]
  have hlem (l : ℕ) (_ : l ∈ U) : 2*(m/64)*|amp a D H l| ≤
      (amp a D H l)^2 + (m/64)^2 := by
    nlinarith [sq_nonneg (|amp a D H l| - m/64),sq_abs (amp a D H l)]
  have hbig := sum_le_sum hlem
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hbig
  refine (mul_le_mul_of_nonneg_right hcard (sq_nonneg (m/64))).trans ?_
  linarith only [hbig,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(m/64))]

lemma finalEnergy {a D : ℕ} {H : ℝ} (U : Finset ℕ)
    (hsub : U ⊆ block a H) :
    (∑ l ∈ U, (amp a D H l)^2) ≤
      ∑ l ∈ block a H,
       ((∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊H^2⌋₊,
         if l^2 ∣ d*r^2 then c a d*CutMob.mu r/((d:ℝ)*r^2) else 0) *
           (l:ℝ)^2 * Real.sin (Real.pi*H/(l:ℝ)^2)/Real.pi)^2 := by
  simp_rw [expand]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

end
end RF

open RF Finset Filter


theorem Conjectures.TriangleLogSaving.Fr2 : (
let c : ℕ → ℕ → ℝ := fun a n => if n = 0 then 0 else
  ∏ p ∈ n.primeFactors, (-1:ℝ)^(n.factorization p - 1) *
    ((if p ∣ a then 0 else ((p:ℝ)/((p:ℝ)-1))^2) - 1)
let μ : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n:ℝ)
∀ a : ℕ, 1 ≤ a → ∃ η : ℝ, 0 < η ∧
∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
∃ H₀ : ℝ, 2 ≤ H₀ ∧ ∀ H : ℝ, H₀ ≤ H →
let S := (Finset.Icc ⌈Real.sqrt (2*H)⌉₊ ⌊Real.sqrt (3*H)⌋₊).filter
  (fun l => Squarefree l ∧ Nat.Coprime l a)
let P := fun l : ℕ =>
  ∑ d ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 ⌊H^2⌋₊,
    if l^2 ∣ d*r^2 then c a d*μ r/((d:ℝ)*r^2) else 0
η * Real.sqrt H ≤ ∑ l ∈ S,
  (P l * (l:ℝ)^2 * Real.sin (Real.pi*H/(l:ℝ)^2)/Real.pi)^2) := by
  dsimp only
  intro a ha
  obtain ⟨m,hm,L,hL,hmL,ht⟩ := pickCut a ha
  let b := a * Nat.factorial L
  have hb : 0 < b := Nat.mul_pos ha (Nat.factorial_pos L)
  have hp := rho_pos b
  refine ⟨rho b/10*(m/64)^2,by positivity,L,hL,?_⟩
  intro D hD
  obtain ⟨H₀,hH₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (4:ℝ)).and (blockSize b D hb))
  refine ⟨H₀,by linarith [(hH₀ H₀ le_rfl).1],?_⟩
  intro H hH
  obtain ⟨hH4,hcard,hcount⟩ := hH₀ H hH
  have hsub : block b H ⊆ block a H := by
    intro l hl
    obtain ⟨hi,hs⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hi,hs.1,Nat.Coprime.of_dvd_right (dvd_mul_right a _) hs.2⟩
  have ht1 := lowerAverage hL hD hm hmL (ht D hD) hH4 (block b H)
    (rho b * Real.sqrt H) (by positivity) hcard (fun _ h => h)
    (fun t ht ht' => by rw [← mul_assoc]; exact hcount t ht ht')
  refine le_trans ?_ (finalEnergy (D := D) (block b H) hsub)
  exact le_trans (le_of_eq (by ring)) ht1
