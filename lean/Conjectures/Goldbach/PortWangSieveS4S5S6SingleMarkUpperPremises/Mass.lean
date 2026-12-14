import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Sieve
import Mathlib
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Selection
import Conjectures.Goldbach.PortWangSieveS4S5S6SingleMarkUpperPremises.Integrals

section

/-!
An interval estimate uniform in its two endpoints. The logarithm of the
Mertens product controls the sum of the local weights without a Taylor
error, using log(1-x) ≤ -x.
-/

noncomputable section
namespace WangSieve
open Finset Filter Dyadic2k.RI
open scoped Topology

theorem oddPrime_mem {p Z : ℕ} :
    p ∈ oddPrimesUpTo Z ↔ p ≤ Z ∧ p.Prime ∧ 2 < p := by
  simp only [oddPrimesUpTo, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hle,hp,ho⟩
    refine ⟨hle,hp,lt_of_le_of_ne hp.two_le ?_⟩
    rintro rfl
    exact (by decide : ¬Odd (2:ℕ)) ho
  · rintro ⟨hle,hp,ht⟩
    exact ⟨hle,hp,hp.odd_of_ne_two (by omega)⟩

private theorem factor_pos {p : ℕ} (hp : 2 < p) : 0 < 1-phiWeight p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < p-1)).mpr (by linarith))

theorem full_density_pos (n : ℕ) : 0 < goldbachEulerProduct n :=
  prod_pos (fun _ hp => factor_pos (oddPrime_mem.mp hp).2.2)

private theorem log_product (n : ℕ) :
    Real.log (goldbachEulerProduct n) =
      ∑ p ∈ oddPrimesUpTo n, Real.log (1-phiWeight p) :=
  Real.log_prod (fun _ hp => (factor_pos (oddPrime_mem.mp hp).2.2).ne')

theorem sum_phiWeight_log {X Y : ℕ} (hXY : X ≤ Y) {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p) (hlo : ∀ p ∈ Q, X < p) (hhi : ∀ p ∈ Q, p ≤ Y) :
    (∑ p ∈ Q, phiWeight p) ≤
      Real.log (goldbachEulerProduct X) - Real.log (goldbachEulerProduct Y) := by
  have hsub : oddPrimesUpTo X ⊆ oddPrimesUpTo Y := by
    intro p hp
    obtain ⟨h1,h2⟩ := oddPrime_mem.mp hp
    exact oddPrime_mem.mpr ⟨h1.trans hXY,h2⟩
  have hs : Q ⊆ oddPrimesUpTo Y \ oddPrimesUpTo X := by
    intro p hp
    refine mem_sdiff.mpr ⟨oddPrime_mem.mpr ⟨hhi p hp,hQ p hp⟩,?_⟩
    exact fun h => (hlo p hp).not_ge (oddPrime_mem.mp h).1
  rw [log_product, log_product, ← sum_sdiff hsub]
  have he := sum_le_sum_of_subset_of_nonneg (f := phiWeight) hs
    (fun _ h _ => (phiWeight_bounds (oddPrime_mem.mp (mem_sdiff.mp h).1).2.2).1)
  refine he.trans ?_
  rw [show ∀ a b : ℝ, a-(b+a) = -b by intro a b; ring, ← sum_neg_distrib]
  apply sum_le_sum
  intro p hp
  have h := Real.log_le_sub_one_of_pos (factor_pos (oddPrime_mem.mp (mem_sdiff.mp hp).1).2.2)
  linarith only [h]

private def logMass (n : ℕ) := Real.log (Real.log n * goldbachEulerProduct n)

private theorem logMass_tendsto :
    Tendsto logMass atTop
      (𝓝 (Real.log (2 * Real.exp (-Real.eulerMascheroniConstant) * universal))) := by
  have hu : 0 < universal := by linarith [universal_half]
  exact goldbachEulerProduct_log_tendsto.log
    (by change 2 * Real.exp (-Real.eulerMascheroniConstant) * universal ≠ 0; positivity)

theorem phiWeight_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ X Y : ℕ, M ≤ X → X ≤ Y → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ 2 < p) → (∀ p ∈ Q, X < p) → (∀ p ∈ Q, p ≤ Y) →
      (∑ p ∈ Q, phiWeight p) ≤ Real.log (Real.log Y / Real.log X) + 2 * δ := by
  let C := Real.log (2 * Real.exp (-Real.eulerMascheroniConstant) * universal)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (((logMass_tendsto.eventually_const_le (sub_lt_self C hδ)).and
      (logMass_tendsto.eventually_le_const (lt_add_of_pos_right C hδ))).and
      (eventually_ge_atTop 2))
  refine ⟨M,(hM M le_rfl).2,?_⟩
  intro X Y hMX hXY Q hQ hlo hhi
  have hMY := hMX.trans hXY
  have hx : 0 < Real.log X := Real.log_pos (by exact_mod_cast (hM X hMX).2)
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (hM Y hMY).2)
  have h₁ := (hM X hMX).1.2
  have h₂ := (hM Y hMY).1.1
  rw [logMass, Real.log_mul hx.ne' (full_density_pos X).ne'] at h₁
  rw [logMass, Real.log_mul hy.ne' (full_density_pos Y).ne'] at h₂
  rw [Real.log_div hy.ne' hx.ne']
  linarith only [h₁, h₂, sum_phiWeight_log hXY hQ hlo hhi]

end WangSieve

end
end

section

/-!
A factorial upper bound on sums over unordered sets with nonnegative weights.
-/

noncomputable section
namespace WangSieve

open Finset

private theorem pow_linear_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ) :
    x^(j+1) + ((j:ℝ)+1) * y * x^j ≤ (x+y)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hn : 0 ≤ ((j:ℝ)+1)*y^2*x^j := by positivity
    refine le_trans ?_ (show (x^(j+1) + ((j:ℝ)+1)*y*x^j)*(x+y) ≤ (x+y)^(j+1+1)
      from (mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)).trans_eq (pow_succ _ _).symm)
    rw [Nat.cast_succ, pow_succ x (j+1), pow_succ x j]
    linarith only [hn]

theorem powersetCard_split {Q : Finset ℕ} {p : ℕ} (hp : p ∉ Q) (g : ℕ → ℝ) (j : ℕ) :
    (∑ s ∈ (insert p Q).powersetCard (j+1), ∏ r ∈ s, g r) =
      (∑ s ∈ Q.powersetCard (j+1), ∏ r ∈ s, g r) +
      g p * ∑ s ∈ Q.powersetCard j, ∏ r ∈ s, g r := by
  have hnot {s : Finset ℕ} {a : ℕ} (hs : s ∈ Q.powersetCard a) : p ∉ s :=
    fun h => hp ((mem_powersetCard.mp hs).1 h)
  have hd : Disjoint (Q.powersetCard (j+1)) ((Q.powersetCard j).image (insert p)) := by
    refine disjoint_left.mpr ?_
    intro s hs h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact hnot hs (mem_insert_self _ _)
  have hinj : Set.InjOn (fun s : Finset ℕ => insert p s) (Q.powersetCard j : Set (Finset ℕ)) := by
    intro s hs t ht h
    have h' := congrArg (fun u : Finset ℕ => u.erase p) h
    simpa only [erase_insert (hnot hs), erase_insert (hnot ht)] using h'
  rw [powersetCard_succ_insert hp, sum_union hd, sum_image hinj, mul_sum]
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [prod_insert (hnot hs)]

private theorem powersetCard_mul_factorial (Q : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p) (j : ℕ) :
    (∑ s ∈ Q.powersetCard j, ∏ p ∈ s, g p) * (j.factorial:ℝ) ≤ (∑ p ∈ Q, g p)^j := by
  induction Q using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ j =>
      rw [powersetCard_eq_empty.mpr (by simp : (∅ : Finset ℕ).card < j+1)]
      simp
  | @insert p Q hp ih =>
    have hp0 := hg p (mem_insert_self _ _)
    have hg' : ∀ q ∈ Q, 0 ≤ g q := fun q h => hg q (mem_insert_of_mem h)
    cases j with
    | zero => simp
    | succ j =>
      rw [powersetCard_split hp, sum_insert hp, add_comm (g p)]
      refine le_trans ?_ (pow_linear_le (sum_nonneg hg') hp0 j)
      rw [add_mul]
      refine add_le_add (ih hg' (j+1)) ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (ih hg' j) (by positivity : 0 ≤ ((j:ℝ)+1)*g p))
      ring

theorem powersetCard_weight_le (Q : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ Q, 0 ≤ g p) (j : ℕ) :
    (∑ s ∈ Q.powersetCard j, ∏ p ∈ s, g p) ≤ (∑ p ∈ Q, g p)^j / (j.factorial:ℝ) := by
  rw [le_div_iff₀ (by positivity)]
  exact powersetCard_mul_factorial Q g hg j

end WangSieve

end
end

section

/-!
Uniform harmonic bounds on dyadic bins, including singleton intervals
and the endpoint at 9/100 where the bin label has been truncated.
-/

noncomputable section
namespace WangSieve
open Finset Filter
open WangS1 (bin)

private theorem bin_lower_log {k p : ℕ} {a : ℝ} (hk : 0 < k) (hp : 2 < p)
    (ha : a ≤ bin k p) :
    a * ((k:ℝ) * Real.log 2) ≤ Real.log ((p-1:ℕ):ℝ) + 2 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : p ≠ 0 := by omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have he := ha.trans (min_le_right _ _)
  rw [le_div_iff₀ hk', Nat.cast_add, Nat.cast_one] at he
  have h₁ : (Nat.log 2 p : ℝ) * Real.log 2 ≤ Real.log p := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hp0)
  have h₀ : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
  have h₂ : Real.log p ≤ Real.log 2 + Real.log ((p-1:ℕ):ℝ) := by
    rw [← Real.log_mul (by norm_num) h₀.ne']
    exact Real.log_le_log (by positivity) (by exact_mod_cast (show p ≤ 2*(p-1) by omega))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right he h2.le]

private theorem bin_upper_log {k p : ℕ} {b : ℝ} (hk : 0 < k) (hp : 2 < p)
    (hb : bin k p ≤ b) (hc : (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) :
    Real.log p ≤ b * ((k:ℝ) * Real.log 2) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h := Real.log_le_log hp0 (cast_le_pow_bin hk hc)
  rw [Real.log_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))

private theorem harmonic_ratio {X Y : ℕ} {a b δ t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hx : 0 < Real.log X) (hy : 0 < Real.log Y)
    (hl : a*t ≤ Real.log X + 2 * Real.log 2) (hu : Real.log Y ≤ b*t)
    (he : 2 * Real.log 2 * (1+δ) ≤ δ * (a*t)) :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (b/a) + δ := by
  have hb := ha.trans_le hab
  have hx' : a*t ≤ (1+δ)*Real.log X := by
    linarith only [he, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+δ)]
  have hratio : Real.log Y / Real.log X ≤ b / a * (1+δ) := by
    rw [div_le_iff₀ hx, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hx' hb.le, mul_le_mul_of_nonneg_right hu ha.le]
  have h := Real.log_le_log (div_pos hy hx) hratio
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]

theorem prime_harmonic (ε a₀ : ℝ) (he : 0 < ε) (ha₀ : 0 < a₀) :
    ∀ᶠ k : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ p ∈ Q, p.Prime ∧ 2 < p) → ∀ a b : ℝ, a₀ ≤ a → a ≤ b → b ≤ 1 →
    (∀ p ∈ Q, a ≤ bin k p ∧ bin k p ≤ b ∧ (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) →
    (∑ p ∈ Q, phiWeight p) ≤ Real.log (b/a) + ε := by
  let δ := ε/3
  have hδ : 0 < δ := by unfold δ; positivity
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M,hM,hgap⟩ := phiWeight_gap hδ
  let C := max (Real.log M + 2 * Real.log 2) (2 * Real.log 2 * (1+δ) / δ)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (C / (a₀*Real.log 2)), eventually_gt_atTop 0] with k hbig hk Q hp a b h₀ hab _ hb
  have ha := ha₀.trans_le h₀
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · rw [sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab)) he.le
  let p := Q.min' hne
  let Y := Q.max' hne
  let X := p-1
  have hmin : p ∈ Q := Q.min'_mem hne
  have hmax : Y ∈ Q := Q.max'_mem hne
  have hpx := (hp p hmin).2
  have hpy := (hp Y hmax).2
  have hx : 0 < Real.log X := Real.log_pos
    (by exact_mod_cast (show 1 < X by unfold X; omega))
  have hy : 0 < Real.log Y := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  let t := (k:ℝ) * Real.log 2
  have hc : C ≤ a*t := by
    have h₁ := (div_le_iff₀ (by positivity : 0 < a₀ * Real.log 2)).mp hbig
    calc
      _ ≤ a₀ * t := h₁.trans_eq (by unfold t; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₀ (by unfold t; positivity)
  have hlo := bin_lower_log hk hpx (hb p hmin).1
  have hhi := bin_upper_log hk hpy (hb Y hmax).2.1 (hb Y hmax).2.2
  have hMX : M ≤ X := by
    have h₁ : Real.log M + 2 * Real.log 2 ≤ a*t := (le_max_left _ _).trans hc
    have hM0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hX0 : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by unfold X; omega)
    refine (Nat.cast_le (α := ℝ)).mp ((Real.log_le_log_iff hM0 hX0).mp ?_)
    exact le_of_add_le_add_right (h₁.trans hlo)
  have hXY : X ≤ Y := (Nat.sub_le _ _).trans (Q.le_max' p hmin)
  have hlow (r) (hr : r ∈ Q) : X < r :=
    lt_of_lt_of_le (Nat.sub_lt (by omega : 0 < p) (by decide : 0 < 1)) (Q.min'_le r hr)
  have hratio : 2 * Real.log 2 * (1+δ) ≤ δ * (a*t) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hc)
  have h₁ := harmonic_ratio ha hab hδ hx hy hlo hhi hratio
  have h₂ := hgap X Y hMX hXY Q hp hlow (fun r hr => Q.le_max' r hr)
  unfold δ at *
  linarith only [h₁,h₂]

end WangSieve

end
end

section

/-! A rational upper test for a real logarithm. -/
namespace WangSieve

theorem log_le_pow_upper {x y : ℝ} {n : ℕ} (hn : 0 < n) (hx : 0 < x) (hy : 0 ≤ y)
    (h : x ≤ (1+y/(n:ℝ))^n) : Real.log x ≤ y := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_le_log hx h
  rw [Real.log_pow] at hl
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+y/(n:ℝ))
  refine hl.trans ((mul_le_mul_of_nonneg_left he hn'.le).trans_eq ?_)
  rw [add_sub_cancel_left, mul_div_cancel₀ _ hn'.ne']

theorem left_log_sum :
    Real.log ((466/10000 : ℝ)/(425/10000)) + Real.log ((9/100:ℝ)/(81/1000)) ≤
      1979/10000 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  exact log_le_pow_upper (n := 64) (by decide) (by norm_num) (by norm_num) (by norm_num)

theorem right_log_sum :
    Real.log ((351/10000 : ℝ)/(27/1000)) + Real.log ((9/100:ℝ)/(581/10000)) ≤
      7040/10000 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]
  exact log_le_pow_upper (n := 64) (by decide) (by norm_num) (by norm_num) (by norm_num)

end WangSieve

end

section

/-! Harmonic measure of the possible marks in a fixed exponent cell. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve

private theorem mark_ratio {X Y : ℕ} {a b δ t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hx : 0 < Real.log X) (hy : 0 < Real.log Y)
    (hl : a*t ≤ Real.log X + Real.log 2) (hu : Real.log Y ≤ b*t)
    (he : Real.log 2 * (1+δ) ≤ δ * (a*t)) :
    Real.log (Real.log Y / Real.log X) ≤ Real.log (b/a) + δ := by
  have hb := ha.trans_le hab
  have hx' : a*t ≤ (1+δ)*Real.log X := by
    linarith only [he, mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+δ)]
  have hratio : Real.log Y / Real.log X ≤ b / a * (1+δ) := by
    rw [div_le_iff₀ hx, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left hx' hb.le, mul_le_mul_of_nonneg_right hu ha.le]
  have h := Real.log_le_log (div_pos hy hx) hratio
  rw [Real.log_mul (by positivity) (by positivity)] at h
  linarith only [h, Real.log_le_sub_one_of_pos (show 0 < 1+δ by positivity)]

theorem mark_mass_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, (∑ q ∈ marks N a b, phiWeight q) ≤ Real.log (b/a) + e := by
  let δ := e/3
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM,hgap⟩ := phiWeight_gap hδ
  have hlim := (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlim.eventually_gt_atTop (M:ℝ),
    hlog.eventually_ge_atTop (Real.log 2 * (1+δ) / (δ * a)), eventually_gt_atTop 1]
      with N hM' hbig hN
  change (M:ℝ) < (N:ℝ)^a at hM'
  change Real.log 2 * (1+δ) / (δ*a) ≤ Real.log N at hbig
  have h0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let Q := marks N a b
  change (∑ q ∈ Q, phiWeight q) ≤ _
  have hlo (q : ℕ) (hq : q ∈ Q) : M < q := by
    exact_mod_cast hM'.trans_le (mem_marks.mp hq).2.2.2.2.1
  rcases Q.eq_empty_or_nonempty with h | h
  · rw [h,sum_empty]
    exact add_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab)) he.le
  let p := Q.min' h
  let X := p-1
  let Y := Q.max' h
  have hp : p ∈ Q := Q.min'_mem h
  have hy : Y ∈ Q := Q.max'_mem h
  have hMX : M ≤ X := by unfold X; have := hlo _ hp; omega
  have hXY : X ≤ Y := (Nat.sub_le _ _).trans (Q.le_max' p hp)
  have hx0 : 0 < Real.log X := Real.log_pos
    (by exact_mod_cast (show 1 < X by omega))
  have hy0 : 0 < Real.log Y := Real.log_pos
    (by exact_mod_cast (show 1 < Y by omega))
  have hl : a * Real.log N ≤ Real.log X + Real.log 2 := by
    rw [← Real.log_rpow h0, ← Real.log_mul (by exact_mod_cast (show X ≠ 0 by omega)) (by norm_num)]
    exact Real.log_le_log (by positivity) ((mem_marks.mp hp).2.2.2.2.1.trans
      (by exact_mod_cast (show p ≤ X*2 by unfold X at *; omega)))
  have hu : Real.log Y ≤ b * Real.log N := by
    rw [← Real.log_rpow h0]
    exact Real.log_le_log (by exact_mod_cast (show 0 < Y by omega))
      (mem_marks.mp hy).2.2.2.2.2.le
  have ht : Real.log 2 * (1+δ) ≤ δ*(a * Real.log N) := by
    rw [← mul_assoc, mul_comm (δ * a)]
    exact (div_le_iff₀ (by positivity : 0 < δ*a)).mp hbig
  have hr := mark_ratio ha hab hδ hx0 hy0 hl hu ht
  have hsum := hgap X Y hMX hXY Q
    (fun q hq => ⟨(mem_marks.mp hq).2.1,hM.trans_lt (hlo q hq)⟩)
    (fun q hq => lt_of_lt_of_le (Nat.sub_lt (by have := hlo p hp; omega : 0 < p)
      (by decide : 0 < 1)) (Q.min'_le q hq))
    (fun q hq => Q.le_max' q hq)
  unfold δ at *
  linarith only [hr,hsum]

end WangS4

end
end

section

/-! A finite upper sum for the two innermost variables. -/
noncomputable section
namespace WangS4.Four
open Finset

def low : ℝ := 607/10000
def height : ℝ := 15493/1000000
def unitMass : ℝ := 16001/10000000
def width (B : ℝ) (i : ℕ) : ℝ := height - B/2 - (i:ℝ)*(3*B/128)
def row (B : ℝ) (i : ℕ) : ℝ :=
  (3200 * width B i * unitMass) * (B/(64 * low) + 1/1000000000)

theorem triangle (B : ℝ) (hB : 0 ≤ B) :
    (∑ i ∈ range 64, row B i) ≤ 41/10000 := by
  have hsum : (∑ i ∈ range 64, (i:ℝ)) = 2016 := by
    rw [← Nat.cast_sum]
    norm_num [sum_range_id]
  unfold row width
  rw [← sum_mul,← sum_mul,← mul_sum,sum_sub_distrib,sum_const,← sum_mul,hsum,
    card_range,nsmul_eq_mul]
  unfold height low unitMass
  norm_num
  linarith only [sq_nonneg (B - 128/317*(15493/1000000)),hB]

theorem width_nn {B : ℝ} (hB : 0 ≤ B) (hmax : B ≤ height/2)
    {i : ℕ} (hi : i ∈ range 64) : 0 ≤ width B i := by
  have h : (i:ℝ) ≤ 64 := by exact_mod_cast (mem_range.mp hi).le
  unfold width
  linarith only [mul_le_mul_of_nonneg_right h hB,hmax]

private theorem step_cover (n : ℕ) {v w : ℝ} (hn : 0 < n)
    (hv : 0 ≤ v) (hb : v ≤ n*w) :
    ∃ i ∈ range n, (i:ℝ)*w ≤ v ∧ v ≤ (i+1:ℝ)*w := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_succ] at hb
    rcases le_total ((n:ℝ)*w) v with h | h
    · exact ⟨n,mem_range.mpr (by omega),h,hb⟩
    by_cases hz : n = 0
    · subst n
      exact ⟨0,mem_range.mpr (by decide),by simpa,hb⟩
    obtain ⟨i,hi,hl,hu⟩ := ih (by omega) h
    exact ⟨i,mem_range.mpr ((mem_range.mp hi).trans (by omega)),hl,hu⟩

theorem cover {v B : ℝ} (hv : 0 ≤ v) (hb : v ≤ B) :
    ∃ i ∈ range 64, (i:ℝ)*(B/64) ≤ v ∧ v ≤ (i+1:ℝ)*(B/64) :=
  step_cover 64 (by decide) hv (by push_cast; linarith only [hb])

theorem mark_count {J : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ i ∈ J, ∀ j ∈ J, b j - b i + 1/3200 ≤ x) :
    (J.card:ℝ) ≤ 3200*x := by
  rcases J.eq_empty_or_nonempty with rfl | hj
  · simp [hx]
  let p := J.min' hj
  let q := J.max' hj
  have hp : p ∈ J := J.min'_mem hj
  have hq : q ∈ J := J.max'_mem hj
  have hpq : p ≤ q := J.min'_le _ hq
  have hsub : J ⊆ Icc p q := fun r hr => mem_Icc.mpr ⟨J.min'_le _ hr,J.le_max' _ hr⟩
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (card_le_card hsub)
  rw [Nat.card_Icc, Nat.cast_sub (by omega),Nat.cast_succ] at hcard
  have hab := h p hp q hq
  unfold b at hab
  linarith only [hcard,hab]

end WangS4.Four

end
end

section

/-! Remove the smallest of the four exceptional primes. For a fixed
unordered triple the remaining two variables are the last prime and the
grid index of the mark. -/
noncomputable section
namespace WangS4.Four
open Finset WangSieve
open WangS1 (bin)
open scoped Classical

def pool (k : ℕ) (Q : Finset ℕ) := Q.filter fun p => low ≤ bin k p
def bottom (k : ℕ) (T : Finset ℕ) : ℝ :=
  if h : T.Nonempty then bin k (T.min' h) else 0

def active (k : ℕ) (T : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (range 175).filter fun j =>
    bin k p ≤ bottom k T ∧
    9994/10000 ≤ 2*(b j + (∑ z ∈ T, bin k z) + bin k p) + bin k p ∧
    b j + (∑ z ∈ T, bin k z) + 2*bottom k T ≤ 54523/100000

def pairs (k : ℕ) (Q : Finset ℕ) := (pool k Q).powersetCard 3 ×ˢ pool k Q

def term (k j : ℕ) (z : Finset ℕ × ℕ) : ℝ :=
  (∏ p ∈ z.1, phiWeight p) * (if j ∈ active k z.1 z.2 then phiWeight z.2 else 0)

variable {k j : ℕ} {Q T : Finset ℕ}

theorem bottom_eq {q : ℕ} (hq : q ∈ T) (hm : ∀ r ∈ T, q ≤ r) :
    bottom k T = bin k q := by
  have h : T.Nonempty := ⟨q,hq⟩
  rw [bottom,dite_eq_left h,le_antisymm (T.min'_le q hq) (hm _ (T.min'_mem h))]

theorem bottom_bounds (hT : T ∈ (pool k Q).powersetCard 3) :
    low ≤ bottom k T ∧ bottom k T ≤ 9/100 := by
  have hn : T.Nonempty := card_pos.mp (by rw [(mem_powersetCard.mp hT).2]; decide)
  rw [bottom,dite_eq_left hn]
  exact ⟨(mem_filter.mp ((mem_powersetCard.mp hT).1 (T.min'_mem hn))).2,min_le_left _ _⟩

variable (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p)
include hQ

theorem pool_nn {p : ℕ} (hp : p ∈ pool k Q) : 0 ≤ phiWeight p :=
  (phiWeight_bounds (hQ p (mem_filter.mp hp).1).2).1

theorem term_nn {z : Finset ℕ × ℕ} (hz : z ∈ pairs k Q) : 0 ≤ term k j z := by
  obtain ⟨hT,hp⟩ := mem_product.mp hz
  unfold term
  apply mul_nonneg (prod_nonneg fun _ ha => pool_nn hQ ((mem_powersetCard.mp hT).1 ha))
  split
  · exact pool_nn hQ hp
  · exact le_rfl

theorem fiber (hj : j ∈ range 175) {s : Finset ℕ} (hs : s ∈ badSets (fun _ => bad k (b j)) 0 Q) :
    (∏ p ∈ s, phiWeight p) ≤
      ∑ z ∈ (pairs k Q).filter (fun z => insert z.2 z.1 = s), term k j z := by
  obtain ⟨hsub,hb⟩ := mem_badSets.mp hs
  obtain ⟨hc,hlo,p,q,hpq,hm,hcut⟩ := (show bad k (b j) s from hb)
  have hin : s ⊆ pool k Q := fun z hz => mem_filter.mpr ⟨hsub hz,hlo z hz⟩
  have hp := hpq.1
  have hT : s.erase p ∈ (pool k Q).powersetCard 3 := by
    exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans hin, by rw [card_erase_of_mem hp,hc]⟩
  have ht : bottom k (s.erase p) = bin k q := bottom_eq hpq.2.1 hpq.2.2.2
  have he : j ∈ active k (s.erase p) p := by
    rw [active,mem_filter,ht]
    refine ⟨?_,WangSieve.bin_mono k (hpq.2.2.1 q (mem_erase.mp hpq.2.1).2),?_,hcut⟩
    · exact hj
    rw [← add_sum_erase _ _ hp] at hm
    linarith only [hm]
  have hz : (s.erase p,p) ∈ (pairs k Q).filter (fun z => insert z.2 z.1 = s) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hT,hin hp⟩,insert_erase hp⟩
  refine le_trans ?_ (single_le_sum (f := term k j) (fun z hz => term_nn (j := j) hQ (mem_filter.mp hz).1) hz)
  rw [← mul_prod_erase _ _ hp,mul_comm]
  change _ ≤ (∏ a ∈ s.erase p, phiWeight a) *
    (if j ∈ active k (s.erase p) p then phiWeight p else 0)
  rw [ite_eq_left he]

theorem at_index (hj : j ∈ range 175) :
    (∑ s ∈ badSets (fun _ => bad k (b j)) 0 Q, ∏ p ∈ s, phiWeight p) ≤
      ∑ z ∈ pairs k Q, term k j z := by
  refine (sum_le_sum fun _ hs => fiber hQ hj hs).trans ?_
  exact sum_fiberwise_le_sum_of_sum_fiber_nonneg
    (fun _ _ => sum_nonneg fun _ hz => term_nn hQ (mem_filter.mp hz).1)

def radius (k : ℕ) (T : Finset ℕ) := min (bottom k T - low) (height/2)

def strip (k : ℕ) (Q T : Finset ℕ) (i : ℕ) : Finset ℕ :=
  (pool k Q).filter fun p =>
    (i:ℝ) * (radius k T/64) ≤ bottom k T - bin k p ∧
    bottom k T - bin k p ≤ (i+1:ℝ) * (radius k T/64)

def price (k : ℕ) (T : Finset ℕ) (i : ℕ) := 3200 * width (radius k T) i * unitMass

variable {i p : ℕ}
omit hQ

theorem radius_nn (hT : T ∈ (pool k Q).powersetCard 3) : 0 ≤ radius k T :=
  le_min (sub_nonneg.mpr (bottom_bounds hT).1) (by norm_num [height])

theorem price_nn (hT : T ∈ (pool k Q).powersetCard 3) (hi : i ∈ range 64) :
    0 ≤ price k T i := by
  have hw := width_nn (radius_nn hT) (min_le_right _ _) hi
  unfold price unitMass
  positivity

theorem strip_exists (hp : p ∈ pool k Q) (ha : (active k T p).Nonempty) :
    ∃ i ∈ range 64, p ∈ strip k Q T i := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨_,hv,hl,hu⟩ := mem_filter.mp hj
  have h : bottom k T - bin k p ≤ radius k T := by
    refine le_min (sub_le_sub_left (mem_filter.mp hp).2 _) ?_
    have hx : low ≤ bin k p := (mem_filter.mp hp).2
    unfold low at hx
    unfold height
    linarith only [hl,hu,hx]
  obtain ⟨i,hi,hv'⟩ := cover (sub_nonneg.mpr hv) h
  exact ⟨i,hi,mem_filter.mpr ⟨hp,hv'⟩⟩

theorem strip_count (hT : T ∈ (pool k Q).powersetCard 3) (hi : i ∈ range 64)
    (hp : p ∈ strip k Q T i) :
    ((active k T p).card:ℝ) ≤ 3200 * width (radius k T) i := by
  apply mark_count (width_nn (radius_nn hT) (min_le_right _ _) hi)
  intro l hl r hr
  have ha := (mem_filter.mp hl).2.2.1
  have hb := (mem_filter.mp hr).2.2.2
  have hc : radius k T ≤ bottom k T - low := min_le_left _ _
  have hd := (mem_filter.mp hp).2.1
  unfold low at hc
  unfold width height
  linarith only [ha,hb,hc,hd]

theorem sum_active {w : ℕ → ℝ} (hw : ∀ j ∈ range 175, w j ≤ unitMass)
    (hT : T ∈ (pool k Q).powersetCard 3) (hi : i ∈ range 64)
    (hp : p ∈ strip k Q T i) :
    ∑ j ∈ active k T p, w j ≤ price k T i := by
  refine (sum_le_sum fun j hj => hw j (mem_filter.mp hj).1).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (strip_count hT hi hp) (by norm_num [unitMass])


def Regular (k : ℕ) (Q : Finset ℕ) :=
  ∀ P : Finset ℕ, P ⊆ Q → ∀ a b : ℝ, low ≤ a → a ≤ b → b ≤ 9/100 →
    (∀ p ∈ P, a ≤ bin k p ∧ bin k p ≤ b) →
    (∑ p ∈ P, phiWeight p) ≤ Real.log (b/a) + 1/1000000000

theorem regular_eventually :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ 2 < p) →
      (∀ p ∈ Q, (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ)) → Regular k Q := by
  filter_upwards [prime_harmonic (1/1000000000) low (by norm_num) (by norm_num [low])]
    with k hk Q hQ hcap P hP a b ha hab hb hp
  exact hk P (fun p h => hQ p (hP h)) a b ha hab (by linarith) (fun p h =>
    ⟨(hp p h).1,(hp p h).2,hcap p (hP h)⟩)

variable {w : ℕ → ℝ}

theorem pool_bound (h : Regular k Q) :
    (∑ p ∈ pool k Q, phiWeight p) ≤ 395/1000 := by
  refine (h _ (filter_subset _ _) low (9/100) le_rfl (by norm_num [low]) le_rfl
    (fun p hp => ⟨(mem_filter.mp hp).2,min_le_left _ _⟩)).trans ?_
  have hl : Real.log ((9/100:ℝ)/low) ≤ 3949/10000 :=
    log_le_pow_upper (n := 128) (by decide) (by norm_num [low]) (by norm_num) (by norm_num [low])
  linarith only [hl]

theorem strip_bound (h : Regular k Q) (hT : T ∈ (pool k Q).powersetCard 3)
    (hi : i ∈ range 64) :
    (∑ p ∈ strip k Q T i, phiWeight p) ≤ radius k T/(64 * low) + 1/1000000000 := by
  let B := radius k T
  let x := bottom k T - (i+1:ℝ)*(B/64)
  let y := bottom k T - (i:ℝ)*(B/64)
  have hB : 0 ≤ B := radius_nn hT
  have hB' : B ≤ bottom k T - low := min_le_left _ _
  have hix : (i:ℝ) + 1 ≤ 64 := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hi))
  have hx : low ≤ x := by
    unfold x
    linarith only [hB',mul_le_mul_of_nonneg_right hix hB]
  have hxy : x ≤ y := by unfold x y; linarith only [hB]
  have hy : y ≤ 9/100 := (sub_le_self _ (by positivity)).trans (bottom_bounds hT).2
  have hsub : strip k Q T i ⊆ Q :=
    fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1
  refine (h _ hsub x y hx hxy hy ?_).trans (add_le_add ?_ le_rfl)
  · intro p hp
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hp
    change (i:ℝ)*(B/64) ≤ _ at h₁
    change _ ≤ (i+1:ℝ)*(B/64) at h₂
    unfold x y
    constructor <;> linarith only [h₁,h₂]
  · have h0 : 0 < low := by norm_num [low]
    have hx0 := h0.trans_le hx
    have hy0 := hx0.trans_le hxy
    refine (Real.log_le_sub_one_of_pos (div_pos hy0 hx0)).trans ?_
    have he : y/x - 1 = B/(64*x) := by field_simp; unfold y x; ring
    rw [he]
    exact div_le_div_of_nonneg_left hB (by positivity)
      (mul_le_mul_of_nonneg_left hx (by norm_num))

def sliceMass (k : ℕ) (Q T : Finset ℕ) (i p : ℕ) : ℝ :=
  if p ∈ strip k Q T i then price k T i * phiWeight p else 0

include hQ

theorem single_cover (hw : ∀ j ∈ range 175, w j ≤ unitMass)
    (hT : T ∈ (pool k Q).powersetCard 3) (hp : p ∈ pool k Q) :
    (∑ j ∈ active k T p, w j)*phiWeight p ≤ ∑ i ∈ range 64, sliceMass k Q T i p := by
  have hpos (i) (hi : i ∈ range 64) : 0 ≤ sliceMass k Q T i p := by
    unfold sliceMass
    split
    · exact mul_nonneg (price_nn hT hi) (pool_nn hQ hp)
    · exact le_rfl
  rcases (active k T p).eq_empty_or_nonempty with h | h
  · rw [h,sum_empty,zero_mul]; exact sum_nonneg hpos
  obtain ⟨i,hi,hp'⟩ := strip_exists hp h
  refine le_trans ?_ (single_le_sum hpos hi)
  rw [sliceMass,ite_eq_left hp']
  exact mul_le_mul_of_nonneg_right (sum_active hw hT hi hp') (pool_nn hQ hp)

theorem kernel (h : Regular k Q) (hw : ∀ j ∈ range 175, w j ≤ unitMass)
    (hT : T ∈ (pool k Q).powersetCard 3) :
    (∑ p ∈ pool k Q, (∑ j ∈ active k T p, w j)*phiWeight p) ≤ 41/10000 := by
  refine (sum_le_sum fun p hp => single_cover hQ hw hT hp).trans ?_
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (triangle _ (radius_nn hT))
  intro i hi
  have hsub : strip k Q T i ⊆ pool k Q := filter_subset _ _
  simp only [sliceMass,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub,← mul_sum]
  exact mul_le_mul_of_nonneg_left (strip_bound h hT hi) (price_nn hT hi)

end WangS4.Four

end
end

section

/-! Total contribution of the exceptional four-prime prefixes over all
175 mark cells. Each unordered triple is counted once. -/
noncomputable section
namespace WangS4
open Finset Filter WangSieve

namespace Four

theorem cell_bound :
    ∀ᶠ N : ℕ in atTop, ∀ j ∈ range 175,
      (∑ q ∈ marks N (a j) (b j), phiWeight q) ≤ unitMass := by
  rw [eventually_all_finset]
  intro j hj
  obtain ⟨ha,hb,_⟩ := interval_bounds (mem_range.mp hj)
  have h0 : 0 < a j := by linarith
  filter_upwards [mark_mass_le h0 hb.le (show (0:ℝ) < 1/10000000 by norm_num)] with N h
  refine h.trans (le_trans (add_le_add (Real.log_le_sub_one_of_pos
    (div_pos (h0.trans hb) h0)) le_rfl) ?_)
  have hr : b j / a j ≤ 626/625 := by
    rw [div_le_iff₀ h0]
    linarith only [ha,a_step j]
  unfold unitMass
  linarith only [hr]

theorem one_pair (k : ℕ) (w : ℕ → ℝ) (T : Finset ℕ) (p : ℕ) :
    (∑ j ∈ range 175, w j * term k j (T,p)) =
      (∏ r ∈ T, phiWeight r) * ((∑ j ∈ active k T p, w j) * phiWeight p) := by
  unfold term active
  rw [sum_filter,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [mem_filter,hj,true_and]
  split <;> ring

theorem triple_sum {k : ℕ} {Q : Finset ℕ} {w : ℕ → ℝ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p) (h : Regular k Q)
    (hw : ∀ j ∈ range 175, w j ≤ unitMass) :
    (∑ j ∈ range 175, ∑ z ∈ pairs k Q, w j * term k j z) ≤
      (∑ T ∈ (pool k Q).powersetCard 3, ∏ p ∈ T, phiWeight p) * (41/10000) := by
  rw [sum_comm,pairs,sum_product,sum_mul]
  apply sum_le_sum
  intro T hT
  simp only [one_pair,← mul_sum]
  exact mul_le_mul_of_nonneg_left (kernel hQ h hw hT)
    (prod_nonneg fun _ hp => pool_nn hQ ((mem_powersetCard.mp hT).1 hp))

theorem all_cells {k : ℕ} {Q : Finset ℕ} {w : ℕ → ℝ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 2 < p) (h : Regular k Q)
    (hw : ∀ j ∈ range 175, w j ≤ unitMass) (hw0 : ∀ j ∈ range 175, 0 ≤ w j) :
    (∑ j ∈ range 175, w j *
      (∑ s ∈ badSets (fun _ => bad k (b j)) 0 Q, ∏ p ∈ s, phiWeight p)) ≤
      422/10000000 := by
  have h' : ∀ p ∈ pool k Q, 0 ≤ phiWeight p := fun p hp => pool_nn hQ hp
  calc
    _ ≤ ∑ j ∈ range 175, ∑ z ∈ pairs k Q, w j * term k j z := by
      refine sum_le_sum fun j hj => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (at_index hQ hj) (hw0 j hj)
    _ ≤ _ := (triple_sum hQ h hw).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (powersetCard_weight_le _ _ h' 3) (by norm_num : (0:ℝ) ≤ 41/10000)).trans ?_
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (sum_nonneg h') (pool_bound h) 3) (by positivity))
      (by norm_num : (0:ℝ) ≤ 41/10000)).trans ?_
  norm_num [Nat.factorial]

end Four

theorem bad_mass :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k → ∀ Q : Finset ℕ,
      (∀ p ∈ Q, p.Prime ∧ Odd p) →
      (∀ p ∈ Q, (p:ℝ) ≤ (N:ℝ)^(9/100:ℝ)) →
      (∑ j ∈ range 175, (∑ q ∈ marks N (a j) (b j), phiWeight q) *
        (∑ s ∈ badSets (fun _ => bad k (b j)) 0 Q, ∏ p ∈ s, phiWeight p)) ≤
          422/10000000 := by
  filter_upwards [Four.regular_eventually,eventually_on_block Four.cell_bound]
    with k hk hn N hN hNk Q hQ hcap
  have hpr (p : ℕ) (hp : p.Prime) (ho : Odd p) : p.Prime ∧ 2 < p := by
    have := hp.two_le
    rw [Nat.odd_iff] at ho
    exact ⟨hp, by omega⟩
  have hp (p : ℕ) (hq : p ∈ Q) := hpr p (hQ p hq).1 (hQ p hq).2
  have hc (p : ℕ) (hq : p ∈ Q) : (p:ℝ) ≤ (2^k:ℝ)^(9/100:ℝ) :=
    (hcap p hq).trans (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast hNk) (by norm_num))
  refine Four.all_cells hp (hk Q hp hc) (hn N hN) ?_
  intro j _
  apply sum_nonneg
  intro q hq
  obtain ⟨_,hp',ho,_⟩ := mem_marks.mp hq
  exact (phiWeight_bounds (hpr q hp' ho).2).1

end WangS4

end
end

section

/-! The ordinary marked mass majorizes the retained upper boxes. -/
noncomputable section
namespace WangS4
open Finset WangSieve Dyadic2k.RI Ordinary

variable {N k q r : ℕ} {x y z η e : ℝ} {aL seed w : ArithmeticFunction ℝ}

theorem mark_prime : HasPrimeSupport (marks N x y) (markWeight N x y) := by
  intro q hq
  have h := markWeight_mem hq
  rw [(mem_marks.mp h).2.1.primeFactors]
  exact singleton_subset_iff.mpr h

theorem seeded_prime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N)
    (hw : HasPrimeSupport (largeQ η N) w) :
    HasPrimeSupport (primeSet (9/100) N) (seed*w) := by
  rw [← band_union hN hη]
  exact prime_support_mul (prime_support_le hs.prime subset_union_left)
    (prime_support_le hw subset_union_right)

theorem selected_support (hs : Seed η N seed) (hu : N ≤ 2^k)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (h : y+z ≤ 54522/100000) :
    Supported (WangS4.totalLevel k) (selectedWeight η x y z k N seed) :=
  oddSupport_convolution (upper_budget hu hy hz h) mark_support
    (oddSupport_convolution le_rfl hs.support pruned_support)

theorem selected_prime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N) :
    HasPrimeSupport (marks N x y ∪ primeSet (9/100) N) (selectedWeight η x y z k N seed) :=
  prime_support_mul (prime_support_le mark_prime subset_union_left)
    (prime_support_le (seeded_prime hs hη hN pruned_prime) subset_union_right)

theorem upper_prime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N) :
    HasPrimeSupport (marks N x y ∪ primeSet (9/100) N) (upperWeight η x y z N seed) :=
  prime_support_mul (prime_support_le mark_prime subset_union_left)
    (prime_support_le (upper_inner_prime hs hη hN _) subset_union_right)

theorem marked_avoids (p : ℕ) (hp : p ∈ marks N x y ∪ primeSet (9/100) N) : ¬p ∣ N :=
  (mem_union.mp hp).elim (fun h => (mem_marks.mp h).2.2.2.1)
    (fun h => (primeSet_mem.mp h).2.2.1)

theorem selected_coprime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N)
    (hr : selectedWeight η x y z k N seed r ≠ 0) : Nat.Coprime N r :=
  prime_support_coprime marked_avoids (selected_prime hs hη hN) hr

theorem upper_coprime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N)
    (hr : upperWeight η x y z N seed r ≠ 0) : Nat.Coprime N r :=
  prime_support_coprime marked_avoids (upper_prime hs hη hN) hr

theorem selected_mass_eq (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : 9/100 < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 54522/100000) :
    oddTotientMass (WangS4.totalLevel k) (selectedWeight η x y z k N seed) =
      (∑ q ∈ marks N x y, phiWeight q) *
        (oddTotientMass (smallLevel N) seed *
          oddTotientMass ⌊(N:ℝ)^z⌋₊ (pruned η y z k N)) := by
  rw [selectedWeight, oddTotientMass_convolution (upper_budget hu hy hz h) mark_support
    (oddSupport_convolution le_rfl hs.support (pruned_support (k := k) (y := y) (z := z) (η := η)))
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq)
      (seeded_prime hs hη hN.le pruned_prime) hr),
    mark_mass, oddTotientMass_convolution le_rfl hs.support pruned_support
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η (9/100) N)
        hs.prime pruned_prime)]

theorem masked_upper_le (hs : SeedPair η e N aL seed) (hη : η ≤ 9/100) (hN : 1 < N)
    (hu : N ≤ 2^k) (hx : 9/100 < x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : y+z ≤ 54522/100000) (hD : ∀ p ∈ largeQ η N, p < ⌊(N:ℝ)^z⌋₊) :
    oddTotientMass (WangS4.totalLevel k) (selectedWeight η x y z k N seed) ≤
      oddTotientMass (WangS4.totalLevel k) (upperWeight η x y z N seed) := by
  rw [selected_mass_eq hs.upper hη hN hu hx hy hz h,
    mass_identity hs.upper hη hN hu hx hy hz h]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
    ((density_nonneg η N).trans hs.massV)) (mark_sum_nonneg N x y)
  apply upper_mass (B := fun _ => bad k y) (fun _ hp => band_info hp) hD
  intro i S hS
  rw [hS.1]
  decide

end WangS4

end
end

section

/-!
The deleted four-prime initial segment, the small auxiliary sieve, the seed,
and the marked prime have disjoint supports. Their masses factor exactly.
-/
noncomputable section
namespace WangS4
open Finset WangSieve Dyadic2k.RI Ordinary

variable {N k q r : ℕ} {x y η : ℝ} {seed : ArithmeticFunction ℝ}

theorem restore_budget (hu : N ≤ 2^k) (hy : 0 ≤ y) :
    ⌊(N:ℝ)^y⌋₊ * (smallLevel N * (errorD k y * auxD N)) ≤ WangS4.totalLevel k := by
  have h1 := dyadic_one k
  have h0 := zero_lt_one.trans_le h1
  have hn : (N:ℝ) ≤ ((2^k:ℕ):ℝ) := by exact_mod_cast hu
  have hg (r : ℝ) (hr : 0 ≤ r) : (⌊(N:ℝ)^r⌋₊ : ℝ) ≤ ((2^k:ℕ):ℝ)^r :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity) hn hr)
  have hd : (errorD k y : ℝ) ≤ ((2^k:ℕ):ℝ)^(48453/100000-y) :=
    Nat.floor_le (by positivity)
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  refine le_trans (mul_le_mul (hg _ hy)
    (mul_le_mul (hg _ (by norm_num : (0:ℝ) ≤ 1/100000))
      (mul_le_mul hd (hg upperExp (by norm_num [upperExp])) (by positivity) (by positivity))
      (by positivity) (by positivity)) (by positivity) (by positivity)) ?_
  rw [← Real.rpow_add h0, ← Real.rpow_add h0, ← Real.rpow_add h0]
  exact Real.rpow_le_rpow_of_exponent_le h1 (by unfold upperExp; linarith)

theorem auxiliary_support : Supported (auxD N) (auxW η N) :=
  rosser_support (fun _ hp => band_info hp) le_rfl

theorem restored_support (hk : 0 < k) (hu : N ≤ 2^k) :
    Supported (errorD k y * auxD N) (restore η y k N) :=
  oddSupport_convolution le_rfl (error_support hk hu) auxiliary_support

theorem restore_support (hs : Seed η N seed) (hk : 0 < k) (hu : N ≤ 2^k) (hy : 0 ≤ y) :
    Supported (WangS4.totalLevel k) (restoreWeight η x y k N seed) :=
  oddSupport_convolution (restore_budget hu hy) mark_support
    (oddSupport_convolution le_rfl hs.support (restored_support hk hu))

theorem restore_coprime (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 ≤ N)
    (hr : restoreWeight η x y k N seed r ≠ 0) : Nat.Coprime N r :=
  prime_support_coprime marked_avoids
    (prime_support_mul (prime_support_le mark_prime subset_union_left)
      (prime_support_le (seeded_prime hs hη hN (restore_prime hN)) subset_union_right)) hr

def defect (η : ℝ) (k N : ℕ) (x y : ℝ) : ℝ :=
  (∑ q ∈ marks N x y, phiWeight q) *
    (∑ S ∈ badSets (fun _ => bad k y) 0 (largeQ η N), ∏ p ∈ S, phiWeight p)

theorem defect_nonneg (η : ℝ) (k N : ℕ) (x y : ℝ) : 0 ≤ defect η k N x y := by
  refine mul_nonneg (mark_sum_nonneg N x y) (sum_nonneg fun S hS => ?_)
  apply prod_nonneg
  intro p hp
  exact (phiWeight_bounds (band_gt ((mem_badSets.mp hS).1 hp)).2).1

theorem restore_mass_eq (hs : Seed η N seed) (hη : η ≤ 9/100) (hN : 1 < N)
    (hk : 1000 ≤ k) (hu : N ≤ 2^k) (hx : 9/100 < x) (hy : 0 ≤ y) :
    oddTotientMass (WangS4.totalLevel k) (restoreWeight η x y k N seed) =
      defect η k N x y *
        (oddTotientMass (smallLevel N) seed * oddTotientMass (auxD N) (auxW η N)) := by
  have hk' : 0 < k := by omega
  have hrest := restored_support (η := η) (y := y) hk' hu
  rw [restoreWeight, oddTotientMass_convolution (restore_budget hu hy) mark_support
    (oddSupport_convolution le_rfl hs.support hrest)
    (fun _ _ hq hr => mark_prime_coprime hN hx (markWeight_mem hq)
      (seeded_prime hs hη hN.le (restore_prime hN.le)) hr),
    mark_mass, oddTotientMass_convolution le_rfl hs.support hrest
      (fun _ _ => coprime_of_disjoint_prime_support (band_disjoint η (9/100) N)
        hs.prime (restore_prime hN.le)), restore,
    oddTotientMass_convolution le_rfl (error_support (η := η) (y := y) hk' hu)
      (auxiliary_support (η := η) (N := N)) (fun _ _ => error_aux_coprime hk hu),
    error_mass hk' hu,defect]
  ring

end WangS4

end
end

section

/-!
Main term of the exceptional cover. Summing the marked cells first
keeps the common auxiliary sieve factor outside the exceptional mass.
-/
noncomputable section
namespace WangS4
open Finset Filter WangSieve Dyadic2k.RI
open scoped Topology

namespace RestoreMass

def cost (e : ℝ) : ℝ :=
  (densityLimit upperCut + e) * (422/10000000 * (Real.exp e * (upperThree + e)))

theorem cost_zero : cost 0 < 38/10000 := by
  have he := Real.exp_pos Real.eulerMascheroniConstant
  rw [cost,densityLimit,upperThree,Real.exp_zero,Real.exp_neg,upperCut]
  field_simp
  linarith only [he]

theorem eventually_cost : ∀ᶠ e : ℝ in 𝓝 (0:ℝ), cost e ≤ 38/10000 := by
  have hc : Continuous cost := by unfold cost; fun_prop
  exact (hc.continuousAt.eventually (gt_mem_nhds cost_zero)).mono fun _ h => h.le

def defects (η : ℝ) (k N : ℕ) : ℝ := ∑ j ∈ range 175, defect η k N (a j) (b j)

theorem defects_nonneg (η : ℝ) (k N : ℕ) : 0 ≤ defects η k N :=
  sum_nonneg fun _ _ => defect_nonneg _ _ _ _ _

theorem defects_le :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k → ∀ η : ℝ,
      defects η k N ≤ 422/10000000 := by
  filter_upwards [bad_mass] with k h N hl hu η
  exact h N hl hu (largeQ η N) (fun _ hp => band_info hp) (fun _ hp => (band_mem.mp hp).2.2.2.2)

variable {N k : ℕ} {e η : ℝ} {aL aU : ArithmeticFunction ℝ}

theorem sum_eq (hs : Seed η N aU) (hη : η ≤ 9/100) (hN : 1 < N)
    (hk : 1000 ≤ k) (hu : N ≤ 2^k) :
    (∑ j ∈ range 175, oddTotientMass (WangS4.totalLevel k)
        (restoreWeight η (a j) (b j) k N aU)) =
      defects η k N *
        (oddTotientMass (smallLevel N) aU * oddTotientMass (auxD N) (auxW η N)) := by
  rw [defects,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨ha,hb,_⟩ := interval_bounds (mem_range.mp hj)
  exact restore_mass_eq hs hη hN hk hu (by linarith only [ha]) (by linarith only [ha,hb])

theorem estimate (hs : SeedPair η e N aL aU) (he : 0 < e) (hη : η < 1/100000)
    (hN : 1 < N) (hk : 1000 ≤ k) (hu : N ≤ 2^k)
    (hm : defects η k N ≤ 422/10000000)
    (hr : oddTotientMass (auxD N) (auxW η N) ≤
      rosserDensityProduct (band η upperCut N) * (upperThree+e))
    (hd : densityRatio upperCut N ≤ densityLimit upperCut + e) :
    (∑ j ∈ range 175, (N:ℝ) * oddTotientMass (WangS4.totalLevel k)
      (restoreWeight η (a j) (b j) k N aU)) ≤ cost e * base N := by
  have hη' : η ≤ upperCut := by unfold upperCut; linarith only [hη]
  have hU := (density_nonneg η N).trans hs.massV
  have hQ := density_band_nonneg η upperCut N
  have h3 := (add_pos upperThree_pos he).le
  have h₁ := (mul_le_mul_of_nonneg_left hr hU).trans
    (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg hQ h3))
  have h₂ := (mul_le_mul_of_nonneg_left h₁ (defects_nonneg η k N)).trans
    (mul_le_mul_of_nonneg_right hm (mul_nonneg (hU.trans hs.massU) (mul_nonneg hQ h3)))
  have hmass : defects η k N *
      (oddTotientMass (smallLevel N) aU * oddTotientMass (auxD N) (auxW η N)) ≤
        rosserDensityProduct (primeSet upperCut N) *
          (422/10000000 * (Real.exp e * (upperThree+e))) := by
    rw [← density_split hN.le hη']
    exact h₂.trans_eq (by ring)
  rw [← mul_sum, sum_eq hs.upper (by linarith only [hη]) hN hk hu]
  refine (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg N)).trans ?_
  rw [← mul_assoc (N:ℝ), ← densityRatio_eq hN, mul_right_comm (densityRatio _ _),cost]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos e).le h3)))
    (base_pos universal_half hN).le

end RestoreMass

open RestoreMass

theorem restore_bound :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ → ∀ η : ℝ, 0 < η → η < 1/100000 →
      ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k → ∀ aL aU, SeedPair η e N aL aU →
        (∑ j ∈ range 175, (N:ℝ) * oddTotientMass (WangS4.totalLevel k)
          (restoreWeight η (a j) (b j) k N aU)) ≤ 38/10000 * base N := by
  obtain ⟨r,hr,hc⟩ := Metric.eventually_nhds_iff.mp eventually_cost
  refine ⟨r/2,half_pos hr,?_⟩
  intro e he he' η _ hη
  have hdist : dist e 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_pos he]
    linarith only [hr,he']
  have hcut : 0 < upperCut := by norm_num [upperCut]
  have hgap : upperCut*3 < upperExp := by norm_num [upperCut,upperExp]
  filter_upwards [defects_le, eventually_on_block (band_upper_mass hcut hgap he),
    eventually_on_block (densityRatio_bounds hcut (by norm_num [upperCut]) he),
    eventually_on_block (eventually_gt_atTop (1:ℕ)),eventually_ge_atTop 1000]
      with k hm haux hd hn hk N hl hu aL aU hs
  exact (estimate hs he hη (hn N hl) hk hu (hm N hl hu η) (haux N hl η) (hd N hl).2).trans
    (mul_le_mul_of_nonneg_right (hc hdist) (base_pos universal_half (hn N hl)).le)

end WangS4

end
end
