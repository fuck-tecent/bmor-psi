import Mathlib
import Conjectures.Goldbach.Ogp14SieveLimit

-- Adapted from the local OGP14 sieve reductions 9249, 3951 and 2216.
section
-- Balance
open Filter Topology
noncomputable section
namespace SieveBalance

def li (X : ℝ) := ∫ t in (2 : ℝ)..X, 1 / Real.log t

lemma li_bounds {X : ℝ} (h : 4 ≤ X) :
    X / (2 * Real.log X) ≤ li X ∧ li X ≤ X / Real.log 2 := by
  have h2 : 2 ≤ X := by linarith
  have hL := Real.log_pos (show 1 < X by linarith)
  have h2L := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hi : IntervalIntegrable (fun t => 1 / Real.log t) MeasureTheory.volume 2 X := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h2]
    refine continuousOn_const.div (Real.continuousOn_log.mono ?_) ?_
    · intro x hx
      show x ≠ 0
      linarith [hx.1]
    · intro x hx
      exact (Real.log_pos (by linarith [hx.1] : 1 < x)).ne'
  constructor
  · have hlow := intervalIntegral.integral_mono_on h2
      (intervalIntegrable_const (c := 1 / Real.log X)) hi
      (fun x hx => one_div_le_one_div_of_le (Real.log_pos (by linarith [hx.1] : 1 < x))
        (Real.log_le_log (by linarith [hx.1]) hx.2))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hlow
    exact le_trans (by field_simp; linarith) hlow
  · have hhigh := intervalIntegral.integral_mono_on h2 hi
      (intervalIntegrable_const (c := 1 / Real.log 2))
      (fun x hx => one_div_le_one_div_of_le h2L (Real.log_le_log (by norm_num) hx.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hhigh
    exact le_trans hhigh (by field_simp; linarith)

/-- Two approximations to the same quantity at neighboring scales force a rate
    for the limiting coefficient. -/
lemma doubling {f g : ℝ → ℝ} {D b C : ℝ} (hf : Tendsto f atTop (𝓝 D))
    (hb : b < 0) (hc : 0 < C)
    (h : ∀ᶠ x : ℝ in atTop, |g x - f x| ≤ C*x^b ∧ |g x - f (2*x)| ≤ C*x^b) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, |g x - D| ≤ K*x^b := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  have hq := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hb
  let B := 2*C / (1 - 2^b)
  have hB : 0 < B := div_pos (by positivity) (by linarith)
  have eq : 2*C + B*2^b = B := by
    have he : B * (1 - 2^b) = 2*C := div_mul_cancel₀ _ (by linarith)
    linarith
  refine ⟨C+B,by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0] with x hx hpos
  have step (y : ℝ) (hy : M ≤ y) (h0 : 0 < y) :
      |f y - f (2*y)| + B*(2*y)^b ≤ B*y^b := by
    obtain ⟨h1,h2⟩ := hM y hy
    rw [Real.mul_rpow (by norm_num) h0.le, ← mul_assoc]
    rw [abs_sub_comm (g y)] at h1
    have h3 := abs_sub_le (f y) (g y) (f (2*y))
    linarith [congrArg (fun t => t * y^b) eq]
  have bound (n : ℕ) : |f x - f (2^n*x)| + B*(2^n*x)^b ≤ B*x^b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hxn : x ≤ 2^n*x := le_mul_of_one_le_left hpos.le (one_le_pow₀ (by norm_num))
      linarith [step _ (hx.trans hxn) (hpos.trans_le hxn),
        abs_sub_le (f x) (f (2^n*x)) (f (2*(2^n*x)))]
  have lim := hf.comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).atTop_mul_const hpos)
  have close : |f x - D| ≤ B*x^b := by
    refine le_of_tendsto (tendsto_const_nhds.sub lim).abs (Eventually.of_forall fun n => ?_)
    exact (le_add_of_nonneg_right (by positivity)).trans (bound n)
  rw [add_mul]
  exact (abs_sub_le _ (f x) _).trans (add_le_add (hM x hx).1 close)

def alpha (r : ℝ) := (r+4)/(6*r+4)
def saving (r : ℝ) := (r-6)/(6*r+4)

lemma exponents {r : ℝ} (hr : 7 ≤ r) :
    0 < alpha r ∧ alpha r ≤ 1 ∧ 0 < saving r ∧
    1/2 + alpha r * 2 = 1 - saving r ∧
    (1 - alpha r)*(1+2/r) = 1 - saving r ∧
    1 - alpha r ≤ 1 - saving r := by
  have hr0 : 0 < r := by linarith
  unfold alpha saving
  refine ⟨by positivity, ?_, div_pos (by linarith) (by positivity), ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · field_simp; ring
  · field_simp; ring
  · field_simp; nlinarith

lemma powers {X Z r : ℝ} (hr : 7 ≤ r) (hX : 1 ≤ X)
    (hz : X ^ alpha r ≤ Z) (hz' : Z ≤ 2*X ^ alpha r) :
    X/Z + X^((1:ℝ)/2)*Z^2 ≤ 5*X^(1-saving r) ∧
    (X/Z)^(1+2/r) ≤ X^(1-saving r) := by
  have hx : 0 < X := by linarith
  have hr0 : 0 < r := by linarith
  have hp : 0 < X ^ alpha r := by positivity
  have hZ : 0 < Z := hp.trans_le hz
  obtain ⟨_,_,_,he,ht,hl⟩ := exponents hr
  constructor
  · have ha : X/Z ≤ X^(1-saving r) := by
      apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hX hl)
      rw [Real.rpow_sub hx, Real.rpow_one]
      exact div_le_div_of_nonneg_left hx.le hp hz
    have hb : X^((1:ℝ)/2)*Z^2 ≤ 4*X^(1-saving r) := by
      rw [← he, Real.rpow_add hx, Real.rpow_mul hx.le, Real.rpow_two]
      calc
        _ ≤ X^((1:ℝ)/2)*(2*X^alpha r)^2 := by gcongr
        _ = _ := by ring
    linarith
  · rw [← ht, Real.rpow_mul hx.le, Real.rpow_sub hx, Real.rpow_one]
    exact Real.rpow_le_rpow (div_nonneg hx.le (hp.le.trans hz))
      (div_le_div_of_nonneg_left hx.le hp hz) (by positivity)


def FiniteEstimate (r : ℝ) (F : ℝ → ℝ → ℝ) (d : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Z : ℝ, X^alpha r ≤ Z → Z ≤ 2*X^alpha r →
      |F X Z - d ⌊Z⌋₊ * li X| ≤ C*X^e*(X/Z + X^((1:ℝ)/2)*Z^2)

def TailEstimate (r : ℝ) (F : ℝ → ℝ → ℝ) (G : ℝ → ℝ) : Prop :=
  ∃ H : ℝ, 0 < H ∧ ∀ᶠ X : ℝ in atTop,
    ∀ Z : ℝ, X^alpha r ≤ Z → Z ≤ 2*X^alpha r →
      |G X - F X Z| ≤ H*(X/Z)^(1+2/r)

lemma normalize {X e k a b A : ℝ} (hX : 4 ≤ X) (he : 0 < e) (ha : 0 < A)
    (h : |a - b*li X| ≤ A*X^(1-k+e)) :
    |a/li X - b| ≤ (2*A/e)*X^(-k+2*e) := by
  have hx : 0 < X := by linarith
  have hl := Real.log_pos (show 1 < X by linarith)
  have hL := (li_bounds hX).1
  have hli : 0 < li X := lt_of_lt_of_le (by positivity) hL
  rw [div_sub' hli.ne', mul_comm (li X), abs_div, abs_of_pos hli]
  calc
    _ ≤ A*X^(1-k+e) / (X/(2*Real.log X)) := by gcongr
    _ = A*X^(1-k+e)*2*Real.log X / X := by field_simp
    _ ≤ A*X^(1-k+e)*2*(X^e/e) / X := by
      gcongr
      exact Real.log_le_rpow_div hx.le he
    _ = _ := by
      rw [show -k+2*e = (1-k+e)+e-1 by ring, Real.rpow_sub hx, Real.rpow_add hx (1-k+e) e, Real.rpow_one]
      field_simp

theorem assemble {r D : ℝ} {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {d : ℕ → ℝ}
    (hr : 7 ≤ r) (hd : Tendsto d atTop (𝓝 D))
    (hF : FiniteEstimate r F d) (hG : TailEstimate r F G) :
    ∀ ε : ℝ, 0 < ε → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
      |G X - D * li X| ≤ C*X^(1-saving r+ε) := by
  intro ε hε
  obtain ⟨ha,ha1,hk,_⟩ := exponents hr
  let e := min (ε/4) (saving r/4)
  have he : 0 < e := by unfold e; positivity
  have hb : -saving r + 2*e < 0 := by
    linarith [show e ≤ saving r/4 from min_le_right _ _]
  obtain ⟨C,hc,hf⟩ := hF e he
  obtain ⟨H,hh,hg⟩ := hG
  let A := H + 5*C
  have hA : 0 < A := by unfold A; positivity
  let f := fun X : ℝ => d ⌊X ^ alpha r⌋₊
  let g := fun X : ℝ => G X / li X
  have hlim : Tendsto f atTop (𝓝 D) :=
    hd.comp (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop ha))
  have hs : ∀ᶠ X : ℝ in atTop,
      |g X - f X| ≤ (2*A/e)*X^(-saving r+2*e) ∧
      |g X - f (2*X)| ≤ (2*A/e)*X^(-saving r+2*e) := by
    filter_upwards [hf,hg,eventually_ge_atTop 4] with X hF' hG' hX
    have hx : 1 ≤ X := by linarith
    have hx0 : 0 < X := by linarith
    have aux (Z : ℝ) (h1 : X^alpha r ≤ Z) (h2 : Z ≤ 2*X^alpha r) :
        |g X - d ⌊Z⌋₊| ≤ (2*A/e)*X^(-saving r+2*e) := by
      apply normalize hX he hA
      obtain ⟨hs',ht⟩ := powers hr hx h1 h2
      calc
        _ ≤ H*(X/Z)^(1+2/r) + C*X^e*(X/Z + X^((1:ℝ)/2)*Z^2) :=
          (abs_sub_le _ (F X Z) _).trans (add_le_add (hG' Z h1 h2) (hF' Z h1 h2))
        _ ≤ H*X^(1-saving r) + C*X^e*(5*X^(1-saving r)) := by gcongr
        _ ≤ H*X^(1-saving r)*X^e + C*X^e*(5*X^(1-saving r)) :=
          (add_le_add) (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx he.le)) le_rfl
        _ = _ := by unfold A; rw [Real.rpow_add hx0]; ring
    constructor
    · exact aux _ le_rfl (le_mul_of_one_le_left (by positivity) (by norm_num))
    · apply aux
      · exact Real.rpow_le_rpow hx0.le (by linarith) ha.le
      · rw [Real.mul_rpow (by norm_num) hx0.le]
        have hh2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha1
        rw [Real.rpow_one] at hh2
        exact mul_le_mul_of_nonneg_right hh2 (by positivity)
  obtain ⟨B,hB,hclose⟩ := doubling hlim hb (by positivity) hs
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨B/Real.log 2, ?_⟩
  suffices ∀ᶠ X : ℝ in atTop, |G X - D*li X| ≤ B/Real.log 2 * X^(1-saving r+ε) by
    obtain ⟨M,hM⟩ := eventually_atTop.1 this
    exact ⟨M,by positivity,hM⟩
  filter_upwards [hclose,eventually_ge_atTop 4] with X h hX
  have hx : 0 < X := by linarith
  have hlog := Real.log_pos (show 1 < X by linarith)
  have hli : 0 < li X := lt_of_lt_of_le (by positivity) (li_bounds hX).1
  calc
    _ = |g X - D| * li X := by
      unfold g
      rw [div_sub' hli.ne', mul_comm (li X), abs_div, abs_of_pos hli, div_mul_cancel₀ _ hli.ne']
    _ ≤ B*X^(-saving r+2*e) * (X/Real.log 2) := by
      exact mul_le_mul h (li_bounds hX).2 hli.le (by positivity)
    _ = B/Real.log 2 * X^(1+(-saving r+2*e)) := by rw [Real.rpow_add hx 1,Real.rpow_one]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      linarith [show e ≤ ε/4 from min_le_left _ _]

end SieveBalance
end
end

section
-- Index
open FiniteLevel Filter Topology
open scoped Classical
noncomputable section
namespace SieveIndex
variable {r : ℕ}

section Group
variable {G : Type} [AddCommGroup G]

def comb (Q : Fin r → G) : (Fin r → ℤ) →+ G where
  toFun a := ∑ i, a i • Q i
  map_zero' := by simp
  map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]

lemma large_index [Finite G] (Q : Fin r → G) (m : ℕ)
    (h : ∀ l : ℕ, l.Prime → l ≤ m → onto Q l)
    (hQ : ¬ ∀ z : G, ∃ a : Fin r → ℤ, ∑ i, a i • Q i = z) :
    m < (comb Q).range.index := by
  let H := (comb Q).range
  have h1 : H.index ≠ 1 := by
    intro e
    exact hQ ((H.eq_top_iff').mp (AddSubgroup.index_eq_one.mp e))
  have h0 : 0 < H.index := by rw [AddSubgroup.index_eq_card]; exact Nat.card_pos
  let l := H.index.minFac
  have hl : l.Prime := Nat.minFac_prime h1
  suffices m < l from this.trans_le (Nat.minFac_le h0)
  by_contra! hle
  have honto : Function.Surjective (fun u : G ⧸ H => l • u) := by
    intro z
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective H z
    obtain ⟨a,u,hu⟩ := h l hl hle y
    have ha : (QuotientAddGroup.mk' H) (∑ i, a i • Q i) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨a,rfl⟩
    refine ⟨QuotientAddGroup.mk' H u, ?_⟩
    rw [← hu, map_add, ha, zero_add, map_nsmul]
  let : Fact l.Prime := ⟨hl⟩
  have hd : l ∣ Nat.card (G ⧸ H) := by
    rw [← AddSubgroup.index_eq_card]
    exact Nat.minFac_dvd _
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' l hd
  have he : x = 0 := Finite.injective_iff_surjective.mpr honto (show l • x = l • (0 : G ⧸ H) by
    rw [smul_zero, ← hx, addOrderOf_nsmul_eq_zero])
  rw [he, addOrderOf_zero] at hx
  exact hl.ne_one hx.symm

lemma onto_of_gen (Q : Fin r → G)
    (hg : ∀ z : G, ∃ a : Fin r → ℤ, ∑ i, a i • Q i = z) (l : ℕ) : onto Q l := by
  intro z
  obtain ⟨a,ha⟩ := hg z
  exact ⟨a,0,by rw [smul_zero,add_zero,ha]⟩

end Group

variable {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)

def gen (p : ℕ) : Prop :=
  ∃ hp : Nat.Prime p,
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    (red W p).Δ ≠ 0 ∧ ∃ Q : Fin r → Pt W p,
    (∀ i, reduces (P i) (Q i)) ∧
    ∀ z : Pt W p, ∃ a : Fin r → ℤ, ∑ i, a i • Q i = z

def exceptional (Z : ℝ) (p : ℕ) : Prop :=
  ∃ hp : Nat.Prime p,
    letI : Fact (Nat.Prime p) := ⟨hp⟩
    (red W p).Δ ≠ 0 ∧ ∃ Q : Fin r → Pt W p,
    (∀ i, reduces (P i) (Q i)) ∧ Z < ((comb Q).range.index : ℝ)

lemma gen_pass {m p : ℕ} : gen P p → pass P m p := by
  rintro ⟨hp,hd,Q,hQ,hg⟩
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨hp,hd,Q,hQ,fun l _ _ => onto_of_gen Q hg l⟩

lemma excess {Z : ℝ} {p : ℕ} (h : pass P ⌊Z⌋₊ p) (hn : ¬gen P p) :
    exceptional P Z p := by
  obtain ⟨hp,hd,Q,hQ,h⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let := ptFinite W p
  refine ⟨hp,hd,Q,hQ,?_⟩
  exact (Nat.lt_floor_add_one Z).trans_le (by
    exact_mod_cast (large_index Q _ h fun hg => hn ⟨hp,hd,Q,hQ,hg⟩))

def count (U : ℕ → Prop) (X : ℝ) := (((primesTo ⌊X⌋₊).filter U).card : ℝ)
def finiteCount (X Z : ℝ) := count (pass P ⌊Z⌋₊) X

lemma bound (X Z : ℝ) :
    |count (gen P) X - finiteCount P X Z| ≤ count (exceptional P Z) X := by
  let S := primesTo ⌊X⌋₊
  let A := S.filter (gen P)
  let B := S.filter (pass P ⌊Z⌋₊)
  have hsub : A ⊆ B := Finset.monotone_filter_right _ (fun p _ => gen_pass P)
  have htail : B \ A ⊆ S.filter (exceptional P Z) := by
    intro p hp
    obtain ⟨hb,ha⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hs,hb⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨hs,excess P hb fun hg => ha (Finset.mem_filter.mpr ⟨hs,hg⟩)⟩
  change |(A.card : ℝ) - B.card| ≤ _
  have hc := Finset.card_le_card hsub
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hc)),
    ← Nat.cast_sub hc, ← Finset.card_sdiff_of_subset hsub]
  exact Nat.cast_le.mpr (Finset.card_le_card htail)

end SieveIndex
end
end
section
-- DegreeOne
open Filter Finset NumberField SieveBalance
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
namespace IdealCount

structure NF where
  K : Type
  [field : Field K]
  [nf : NumberField K]
instance (F : NF) : Field F.K := F.field
instance (F : NF) : NumberField F.K := F.nf

def deg (F : NF) : ℝ := Module.finrank ℚ F.K
def height (F : NF) := Real.log |(NumberField.discr F.K : ℝ)|
def wt (F : NF) := 1 + deg F + height F

lemma dnn (F : NF) : 0 ≤ deg F := Nat.cast_nonneg _
lemma hnn (F : NF) : 0 ≤ height F := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F.K)
lemma w1 (F : NF) : 1 ≤ wt F := by unfold wt; linarith [dnn F, hnn F]

def ones (F : NF) (p : ℕ) : ℝ :=
  if p.Prime then ((pPlaces F.K p).filter fun v => v.f = 1).card else 0
def cnt (a : ℕ → ℝ) (n : ℕ) := ∑ p ∈ Icc 2 n, a p

end IdealCount
end
end
section
-- Trace
open Filter Finset SieveBalance
open scoped Classical
noncomputable section
namespace IdealCount

def bit (P : ℕ → Prop) (p : ℕ) : ℝ := if p.Prime ∧ P p then 1 else 0

structure Data where
  n : ℕ
  fields : Fin n → NF
  coeff : Fin n → ℝ
  bad : Finset ℕ

namespace Data

variable (v : Data) (P : ℕ → Prop)

def traceAt (p : ℕ) : ℝ := ∑ i, v.coeff i * ones (v.fields i) p

def represents : Prop := ∀ p, p ∉ v.bad → bit P p = v.traceAt p

def mean := ∑ i, v.coeff i

def cost := (∑ p ∈ v.bad, |bit P p - v.traceAt p|) + ∑ i, |v.coeff i| * wt (v.fields i)

lemma count_bad (h : v.represents P) (m : ℕ) :
    |cnt (bit P) m - cnt v.traceAt m| ≤ ∑ p ∈ v.bad, |bit P p - v.traceAt p| := by
  unfold cnt
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  let b := (Icc 2 m) ∩ v.bad
  rw [← sum_subset (show b ⊆ Icc 2 m from inter_subset_left) (by
    intro i hi hi'
    have n : i ∉ v.bad := fun h => hi' (mem_inter.mpr ⟨hi,h⟩)
    rw [h i n, sub_self, abs_zero])]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _

lemma count (h : v.represents P) {B X : ℝ} (hb : 1 ≤ B)
    (uni : ∀ F : NF, |cnt (ones F) ⌊X⌋₊ - li X| ≤ B * wt F) :
    |cnt (bit P) ⌊X⌋₊ - v.mean * li X| ≤ B * v.cost P := by
  refine (abs_sub_le _ (cnt v.traceAt ⌊X⌋₊) _).trans ?_
  rw [cost, mul_add]
  refine add_le_add ((v.count_bad P h _).trans
    (le_mul_of_one_le_left (sum_nonneg fun _ _ => abs_nonneg _) hb)) ?_
  have eq : cnt v.traceAt ⌊X⌋₊ - v.mean * li X =
      ∑ i, v.coeff i * (cnt (ones (v.fields i)) ⌊X⌋₊ - li X) := by
    simp only [cnt, traceAt, mean, mul_sub, mul_sum, sum_sub_distrib, sum_mul]
    rw [sum_comm]
  rw [eq, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (uni _) (abs_nonneg _)

end Data
end IdealCount
end
end

section
-- Coefficient
open Finset Filter Topology FiniteLevel
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
noncomputable section
namespace IdealCount

lemma bit_count (P : ℕ → Prop) (n : ℕ) :
    cnt (bit P) n = (((primesTo n).filter P).card : ℝ) := by
  simp [cnt,bit,primesTo,filter_filter]

lemma nat_count (P : ℕ → Prop) (n : ℕ) :
    (∑ p ∈ Prime.PIT.primes n, if P p.val then (1:ℝ) else 0) =
      (((primesTo n).filter P).card : ℝ) := by
  rw [← count_agree, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [show {p : Nat.Primes | p.val ≤ n ∧ P p.val} =
      ↑((Prime.PIT.primes n).filter fun p => P p.val) by ext; simp [Prime.PIT.mem_primes],
      Set.ncard_coe_finset]

set_option maxHeartbeats 1000000 in
theorem Data.coefficient (v : Data) (P : ℕ → Prop) (h : v.represents P) :
    Tendsto (ratio P) atTop (𝓝 v.mean) := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hi (i : Fin v.n) :
      Prime.PIT.HasMean (fun p => v.coeff i * ones (v.fields i) p.val) (v.coeff i) := by
    have ht := (Prime.PIT.hasMean_ones (v.fields i).K).const_mul (v.coeff i)
    rw [mul_one] at ht
    refine ht.congr (Eventually.of_forall fun p => ?_)
    simp [ones,p.property,Prime.PIT.ones]
  have hs : Prime.PIT.HasMean (fun p => if P p.val then 1 else 0) v.mean := by
    refine (Prime.PIT.HasMean.sum hi).congr ?_
    have fin := v.bad.finite_toSet.preimage
      (show Set.InjOn (fun p : Nat.Primes => p.val) ((fun p : Nat.Primes => p.val) ⁻¹' (↑v.bad : Set ℕ)) from
        fun _ _ _ _ hh => Subtype.ext hh)
    have ev : ∀ᶠ p : Nat.Primes in cofinite, p.val ∉ v.bad := by
      exact fin.compl_mem_cofinite
    filter_upwards [ev] with p hp
    simpa [Data.traceAt, bit, p.property] using (h p.val hp).symm
  have tot : Prime.PIT.HasMean (fun _ => 1) 1 := by
    simpa using Prime.PIT.Cyclic.total (1 : OAI.NumberTheory.Transcendence.GQ →* Unit)
      (fun _ => ⟨1, Subsingleton.elim ..⟩) (IsLocallyConstant.const 1)
  have t := Tendsto.div hs tot one_ne_zero
  rw [div_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log n / n ≠ 0 :=
    div_ne_zero (Real.log_pos hn').ne' (by linarith)
  have base : (∑ _p ∈ Prime.PIT.primes n, (1:ℝ)) = ((primesTo n).card : ℝ) := by
    simpa using nat_count (fun _ => True) n
  rw [Pi.div_apply, mul_div_mul_left _ _ hlog, base, nat_count]
  rfl
end IdealCount
end
end
