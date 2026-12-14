import Mathlib
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveCostShape
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveResidual

section PartSieveCostDiscrete

open Finset

namespace TwinSwitch.Sieve.Cost

noncomputable section

/-- Cumulative mass through the endpoint, suitable for right Riemann sums. -/
def through (S : Finset ℕ) (g : ℕ → ℝ) (p : ℕ) :=
  ∑ q ∈ S.filter (· ≤ p), g q

private theorem step_aux {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    ((k:ℝ)+1)*(y-x)*x^k ≤ y^(k+1) - x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih hx
    have h' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx hxy (k+1)) (sub_nonneg.mpr hxy)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h h' ⊢
    linarith only [h,h']

private theorem step {t d : ℝ} (hd : 0 ≤ d) {k : ℕ} (hk : 0 < k) :
    ((k:ℝ)+1) * d * (max 0 (t-d))^k ≤
      (max 0 t)^(k+1) - (max 0 (t-d))^(k+1) := by
  rcases le_total (t-d) 0 with h | h
  · rw [max_eq_left h, zero_pow hk.ne', zero_pow (Nat.succ_ne_zero _)]
    simp only [mul_zero, sub_zero]
    exact pow_nonneg (le_max_left _ _) _
  rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ t)]
  simpa only [sub_sub_cancel] using step_aux h (show t-d ≤ t by linarith) k

private theorem prefix_bound (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p)
    (A c : ℝ) (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    ((k:ℝ)+1)*c * (∑ p ∈ S, g p * (max 0 (A - c * through S g p))^k) ≤
      (max 0 A)^(k+1) - (max 0 (A - c * ∑ p ∈ S, g p))^(k+1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a S hmax ih =>
    have hmem : a ∉ S := fun h => (hmax a h).false
    have h₁ : through (insert a S) g a = g a + ∑ p ∈ S, g p := by
      have h₀ : (insert a S).filter (· ≤ a) = insert a S :=
        filter_true_of_mem (by
          intro p hp
          rcases mem_insert.mp hp with rfl | hp
          · exact le_rfl
          · exact (hmax _ hp).le)
      rw [through, h₀, sum_insert hmem]
    have h₂ : ∀ p ∈ S, through (insert a S) g p = through S g p := by
      intro p hp
      simp only [through, filter_insert, ite_eq_right (hmax p hp).not_ge]
    have hsum : (∑ p ∈ S, g p * (max 0 (A - c * through (insert a S) g p))^k) =
        (∑ p ∈ S, g p * (max 0 (A - c * through S g p))^k) :=
      sum_congr rfl fun p hp => by rw [h₂ p hp]
    rw [sum_insert hmem, sum_insert hmem, h₁, hsum]
    have h := step (t := A - c * ∑ p ∈ S, g p)
      (mul_nonneg hc.le (hg a (mem_insert_self ..))) hk
    rw [show A - c * (∑ p ∈ S, g p) - c * g a = A - c * (g a + ∑ p ∈ S, g p) by ring] at h
    linarith only [h, ih (fun p hp => hg p (mem_insert_of_mem hp))]

theorem row_bound (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p)
    (A c : ℝ) (hc : 0 < c) (m : ℕ) {k : ℕ} (hk : 0 < k) :
    ((k:ℝ)+1)*c * (∑ p ∈ S.filter (m < ·), g p * (max 0 (A - c * through S g p))^k) ≤
      (max 0 (A - c * through S g m))^(k+1) := by
  let T := S.filter (m < ·)
  have ht := prefix_bound T g (fun p hp => hg p (filter_subset _ _ hp))
    (A - c * through S g m) c hc hk
  have he p (hp : p ∈ T) : through S g p = through S g m + through T g p := by
    have hm := (mem_filter.mp hp).2
    have hu : S.filter (· ≤ p) = S.filter (· ≤ m) ∪ T.filter (· ≤ p) := by
      ext q
      simp only [T, mem_filter, mem_union]
      grind
    have hd : Disjoint (S.filter (· ≤ m)) (T.filter (· ≤ p)) := by
      apply disjoint_left.mpr
      intro x hx hx'
      exact (not_lt_of_ge (mem_filter.mp hx).2) (mem_filter.mp (mem_filter.mp hx').1).2
    unfold through
    rw [hu, sum_union hd]
  refine le_trans (le_of_eq ?_) (ht.trans (sub_le_self _ (pow_nonneg (le_max_left _ _) _)))
  congr 1
  exact sum_congr rfl fun p hp => by rw [he p hp, mul_add, ← sub_sub]

theorem all_bound (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p)
    (A c : ℝ) (hc : 0 < c) {k : ℕ} (hk : 0 < k) :
    ((k:ℝ)+1)*c * (∑ p ∈ S, g p * (max 0 (A - c * through S g p))^k) ≤
      (max 0 A)^(k+1) :=
  (prefix_bound S g hg A c hc hk).trans (sub_le_self _ (pow_nonneg (le_max_left _ _) _))

end
end TwinSwitch.Sieve.Cost

end PartSieveCostDiscrete

section PartSieveCostMertens

open Finset Real Filter ChenCore BuchstabSwitching

namespace TwinSwitch.Sieve.Cost

theorem chenG_range (p : ℕ) : 0 ≤ chenG p ∧ chenG p < 1 := by
  unfold chenG
  split
  · rename_i hp
    have hp' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    exact ⟨div_nonneg zero_le_one (by linarith),
      (div_lt_one (show 0 < (p : ℝ) - 1 by linarith)).mpr (by linarith)⟩
  · simp

theorem large_spec {X p : ℕ} {u z : ℝ} (hp : p ∈ largePrimes X u z) :
    p.Prime ∧ 2 < p ∧ (p : ℝ) < z := by
  have h := mem_filter.mp (mem_filter.mp hp).1
  exact ⟨h.2.1, h.2.2.1, Nat.lt_ceil.mp (mem_range.mp h.1)⟩

theorem large_filter {X r : ℕ} {u z : ℝ} (hr : (r : ℝ) ≤ z) :
    (largePrimes X u z).filter (· < r) = largePrimes X u (r : ℝ) := by
  ext p
  simp only [largePrimes, siftPrimes, mem_filter, mem_range, Nat.lt_ceil, Nat.cast_lt]
  exact ⟨fun ⟨⟨⟨_, h⟩, h'⟩, hp⟩ => ⟨⟨hp, h⟩, h'⟩,
    fun ⟨⟨hp, h⟩, h'⟩ => ⟨⟨⟨lt_of_lt_of_le (Nat.cast_lt.mpr hp) hr, h⟩, h'⟩, hp⟩⟩

theorem V_pos (P : Finset ℕ) : 0 < sieveV chenG P :=
  sieveV_pos fun p _ => (chenG_range p).2

private theorem sum_prod (S : Finset ℕ) :
    1 + ∑ p ∈ S, chenG p ≤ ∏ p ∈ S, (1 - chenG p)⁻¹ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, prod_insert hp, ← one_div, div_mul_eq_mul_div, one_mul,
      le_div_iff₀ (sub_pos.mpr (chenG_range p).2)]
    have hs : 0 ≤ ∑ q ∈ S, chenG q := sum_nonneg fun q _ => (chenG_range q).1
    nlinarith only [ih, mul_nonneg (chenG_range p).1 hs, sq_nonneg (chenG p)]

private theorem prod_mono {S P : Finset ℕ} (h : S ⊆ P) :
    ∏ p ∈ S, (1 - chenG p)⁻¹ ≤ ∏ p ∈ P, (1 - chenG p)⁻¹ := by
  have h1 (s : Finset ℕ) : 1 ≤ ∏ p ∈ s, (1 - chenG p)⁻¹ :=
    (le_add_of_nonneg_right (sum_nonneg fun p _ => (chenG_range p).1)).trans (sum_prod s)
  rw [← Finset.prod_sdiff h]
  exact le_mul_of_one_le_left (zero_le_one.trans (h1 _)) (h1 _)

private theorem prod_bound {P S : Finset ℕ} {K w z : ℝ}
    (hP : AllLevelsMertensCond chenG P K) (hw : 1 < w) (hwz : w ≤ z)
    (hS : ∀ p ∈ S, p ∈ P ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) :
    ∏ p ∈ S, (1 - chenG p)⁻¹ ≤ K * (log z / log w) := by
  have h := hP hw hwz
  rw [sieveV_filter_lt_eq_prod_mul (fun p _ => (chenG_range p).2) hwz] at h
  exact (prod_mono fun p hp => mem_filter.mpr (hS p hp)).trans
    (le_of_mul_le_mul_right h (V_pos _))

theorem sum_bound {P S : Finset ℕ} {K w z : ℝ}
    (hP : AllLevelsMertensCond chenG P K) (hw : 1 < w) (hwz : w ≤ z)
    (hS : ∀ p ∈ S, p ∈ P ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) :
    1 + ∑ p ∈ S, chenG p ≤ K * (log z / log w) :=
  (sum_prod S).trans (prod_bound hP hw hwz hS)

theorem large_condition {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ z, AllLevelsMertensCond chenG (largePrimes X u z) (1+δ) := by
  obtain ⟨v, _, hv⟩ := ChenMertens.chen_allLevelsMertensCond hδ
  filter_upwards [((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop v)] with X hX
  change v ≤ (X : ℝ)^u at hX
  intro z w y hw hwy
  rw [sieveV_filter_lt_eq_prod_mul (fun p _ => (chenG_range p).2) hwy]
  refine mul_le_mul_of_nonneg_right (prod_bound (hv 2 1 z) hw hwy ?_) (V_pos _).le
  intro p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact ⟨mem_filter.mpr ⟨hp, hX.trans hp'⟩,h⟩

open Topology

/-- Include the endpoint prime by approaching its logarithm from above. -/
theorem through_bound {P : Finset ℕ} {K w : ℝ} {p : ℕ}
    (hP : AllLevelsMertensCond chenG P K) (hw : 1 < w) (hp : w ≤ (p : ℝ)) :
    (1 + through (P.filter (fun q : ℕ => w ≤ (q : ℝ))) chenG p) * log w ≤ K * log p := by
  have hpc : 0 < (p : ℝ) := by linarith
  have hc : ContinuousAt (fun y : ℝ => K * log y) (p : ℝ) :=
    continuousAt_const.mul (continuousAt_log hpc.ne')
  refine ge_of_tendsto (hc.continuousWithinAt (s := Set.Ioi (p : ℝ))).tendsto ?_
  filter_upwards [eventually_mem_nhdsWithin] with y hy
  change (p : ℝ) < y at hy
  rw [← le_div_iff₀ (log_pos hw), mul_div_assoc]
  refine sum_bound hP hw (hp.trans hy.le) ?_
  intro q hq
  obtain ⟨hq,hqp⟩ := mem_filter.mp hq
  exact ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2,
    lt_of_le_of_lt (Nat.cast_le.mpr hqp) hy⟩

theorem total_bound {P : Finset ℕ} {K w z : ℝ}
    (hP : AllLevelsMertensCond chenG P K) (hw : 1 < w) (hwz : w ≤ z)
    (hz : ∀ p ∈ P, (p : ℝ) < z) :
    (∑ p ∈ P.filter (fun q : ℕ => w ≤ (q : ℝ)), chenG p) ≤ K * (log z / log w) := by
  refine (le_add_of_nonneg_left zero_le_one).trans (sum_bound hP hw hwz ?_)
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact ⟨hp, hp', hz p hp⟩

theorem V_bound {P : Finset ℕ} {K w z : ℝ} {r : ℕ}
    (hP : AllLevelsMertensCond chenG P K) (hK : 0 ≤ K) (hw : 1 < w)
    (hz : ∀ p ∈ P, (p : ℝ) < z) (hr : r ∈ P) (hwr : w ≤ (r : ℝ)) :
    sieveV chenG (P.filter (· < r)) ≤ K * (log z / log w) * sieveV chenG P := by
  have hrz := hz r hr
  have h := hP (hw.trans_le hwr) hrz.le
  rw [filter_true_of_mem hz] at h
  simp only [Nat.cast_lt] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ hK) (V_pos _).le)
  exact div_le_div_of_nonneg_left (log_pos ((hw.trans_le hwr).trans hrz)).le (log_pos hw)
    (log_le_log (by linarith) hwr)

end TwinSwitch.Sieve.Cost

end PartSieveCostMertens

section PartSieveCostResidual

open Finset Real Filter ChenCore BuchstabSwitching

namespace TwinSwitch.Sieve.Cost

noncomputable section

structure Window (X : ℕ) (D w z : ℝ) : Prop where
  level : 0 < D
  cut : 1 < w
  cut_le : w ≤ z
  large : (X : ℝ) ^ (1/20 : ℝ) ≤ w
  small : z ≤ X
  depth : log D ≤ 2 * log z
  gap : 2 * log z ≤ 7 * log w

def ResidualAt (X : ℕ) (u δ : ℝ) : Prop :=
  ∀ (D r : ℝ), 0 < D → 1 < r → (X : ℝ)^(1/20 : ℝ) ≤ r →
    r ≤ X → 2 ≤ log D / log r → log D / log r ≤ 4 →
    WMinus chenG D (largePrimes X u r) ≤
      (cBuchstab * log (log D / log r - 1) / (log D / log r) + δ) *
        sieveV chenG (largePrimes X u r)

private theorem indices {X p q r : ℕ} {D w z : ℝ} (h : Window X D w z)
    (hwr : w ≤ (r : ℝ)) (hrq : r < q) (hqp : q < p)
    (hsel : DPlus D ({p,q,r} : Finset ℕ)) :
    let s := log (D / ((p : ℝ)*q*r)) / log r
    2 ≤ s ∧ s ≤ 4 ∧ s * log r + log p + log q + log r ≤ 2 * log z := by
  intro s
  have hr1 := h.cut.trans_le hwr
  have hr : 0 < (r : ℝ) := zero_lt_one.trans hr1
  have hrq' : (r : ℝ) < q := Nat.cast_lt.mpr hrq
  have hqp' : (q : ℝ) < p := Nat.cast_lt.mpr hqp
  have hq := hr.trans hrq'
  have hp := hq.trans hqp'
  have hr0 : 0 < r := by exact_mod_cast hr
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hpmax : ∀ x ∈ ({q,r} : Finset ℕ), x < p := by
    simp only [mem_insert, mem_singleton]
    omega
  have hqmax : ∀ x ∈ ({r} : Finset ℕ), x < q := by simpa using hrq
  have hrmax : ∀ x ∈ (∅ : Finset ℕ), x < r := by simp
  have h3 : (r : ℝ)^3 < D / p / q :=
    ((DPlus_insert hr0 hrmax).mp ((DMinus_insert hq0 hqmax).mp
      ((DPlus_insert hp0 hpmax).mp hsel).2)).1
  have hD := h.level
  have hlogs := log_lt_log (by positivity) h3
  rw [log_pow, log_div (by positivity) hq.ne', log_div hD.ne' hp.ne'] at hlogs
  norm_num only [Nat.cast_ofNat] at hlogs
  have hlogr := log_pos hr1
  have he : s * log r + log p + log q + log r = log D := by
    unfold s
    rw [div_mul_cancel₀ _ hlogr.ne', log_div hD.ne' (by positivity),
      log_mul (by positivity) hr.ne', log_mul hp.ne' hq.ne']
    ring
  refine ⟨(le_of_mul_le_mul_right ?_ hlogr), (le_of_mul_le_mul_right ?_ hlogr),
    he.le.trans h.depth⟩
  · linarith only [hlogs,he]
  · linarith only [he, h.depth, h.gap, log_le_log (zero_lt_one.trans h.cut) hwr,
      log_lt_log hr hrq', log_lt_log hq hqp']

private theorem excess {P : Finset ℕ} {p q r : ℕ} {s w z δ : ℝ}
    (hP : AllLevelsMertensCond chenG P (1+δ)) (hδ : 0 < δ)
    (hw : 1 < w) (hwr : w ≤ (r : ℝ)) (hwq : w ≤ (q : ℝ)) (hwp : w ≤ (p : ℝ))
    (hs : 2 ≤ s) (h : s * log r + log p + log q + log r ≤ 2 * log z) :
    let S := P.filter (fun n : ℕ => w ≤ (n : ℝ))
    let B := (1+δ) * (log z / log w)
    s - 2 ≤ max 0 (2*B - 5 - through S chenG p - through S chenG q - 3*through S chenG r) := by
  intro S B
  have hw' := log_pos hw
  have hrl := log_le_log (zero_lt_one.trans hw) hwr
  have hrδ : log w ≤ (1+δ) * log r := hrl.trans
    (le_mul_of_one_le_left (hw'.le.trans hrl) (by linarith))
  have hB : B * log w = (1+δ) * log z := by
    unfold B
    rw [mul_assoc, div_mul_cancel₀ _ hw'.ne']
  refine le_trans ?_ (le_max_right _ _)
  apply le_of_mul_le_mul_right _ hw'
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+δ by positivity)
  have hsr := mul_le_mul_of_nonneg_left hrδ (sub_nonneg.mpr hs)
  have hp := through_bound hP hw hwp
  have hq := through_bound hP hw hwq
  have hr := through_bound hP hw hwr
  unfold S
  linarith only [hB,h',hsr,hp,hq,hr]

private theorem small_log {s y : ℝ} (hs : 2 ≤ s) (hy : s-2 ≤ y) :
    cBuchstab * log (s-1) / s ≤ cBuchstab/2 * y := by
  have h : log (s-1) ≤ y :=
    (log_le_sub_one_of_pos (show 0 < s - 1 by linarith)).trans (by linarith)
  have hc := cBuchstab_pos
  have hy0 : 0 ≤ y := by linarith
  calc cBuchstab * log (s-1) / s
    _ ≤ cBuchstab * y / s :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hc.le) (by linarith)
    _ ≤ cBuchstab * y / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
    _ = _ := by ring

theorem residual_bound {X p q r : ℕ} {D w z u δ : ℝ}
    (h : Window X D w z) (hδ : 0 < δ) (hR : ResidualAt X u δ)
    (hP : AllLevelsMertensCond chenG (largePrimes X u z) (1+δ))
    (hr : r ∈ largePrimes X u z) (hwr : w ≤ (r : ℝ)) (hrq : r < q) (hqp : q < p)
    (hsel : DPlus D ({p,q,r} : Finset ℕ)) :
    let P := largePrimes X u z
    let S := P.filter (fun n : ℕ => w ≤ (n : ℝ))
    let B := (1+δ) * (log z / log w)
    WMinus chenG (D / ((p : ℝ)*q*r)) (P.filter (· < r)) ≤
      B * (cBuchstab/2 * max 0
        (2*B-5-through S chenG p-through S chenG q-3*through S chenG r) + δ) *
        sieveV chenG P := by
  intro P S B
  have hrz := (large_spec hr).2.2
  have hwr' := h.cut.trans_le hwr
  have hwq : w ≤ (q : ℝ) := hwr.trans (Nat.cast_le.mpr hrq.le)
  have hwp : w ≤ (p : ℝ) := hwq.trans (Nat.cast_le.mpr hqp.le)
  have hpos := zero_lt_one.trans h.cut
  have hr0 := hpos.trans_le hwr
  have hq0 := hpos.trans_le hwq
  have hp0 := hpos.trans_le hwp
  have hD := h.level
  obtain ⟨hs, hs', hd⟩ := indices h hwr hrq hqp hsel
  have hres := hR _ _ (by positivity) hwr' (h.large.trans hwr) (hrz.le.trans h.small) hs hs'
  have hcost := small_log hs (excess hP hδ h.cut hwr hwq hwp hs hd)
  have hV := V_bound hP (by positivity) h.cut (fun _ hy => (large_spec hy).2.2) hr hwr
  rw [← large_filter hrz.le] at hres
  refine hres.trans ((mul_le_mul_of_nonneg_right
    (add_le_add_left hcost _) (V_pos _).le).trans ?_)
  rw [mul_comm B, mul_assoc]
  refine mul_le_mul_of_nonneg_left hV ?_
  have hc := cBuchstab_pos
  positivity

end
end TwinSwitch.Sieve.Cost

end PartSieveCostResidual

section PartSieveCostTriple

open Finset

namespace TwinSwitch.Sieve.Cost

private theorem two_bound (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p)
    (A : ℝ) (r : ℕ) :
    12 * (∑ q ∈ S.filter (r < ·), g q *
      ∑ p ∈ S.filter (q < ·), g p *
        max 0 (A - through S g p - through S g q - 3 * through S g r)) ≤
          (max 0 (A - 5 * through S g r))^3 := by
  have hq := row_bound S g hg (A-3*through S g r) 2 (by norm_num) r (k := 2) (by norm_num)
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at hq
  rw [show A-3*through S g r-2*through S g r = A-5*through S g r by ring] at hq
  refine le_trans ?_ hq
  rw [mul_sum, mul_sum]
  refine sum_le_sum ?_
  intro q hqr
  have h := row_bound S g hg (A - through S g q - 3 * through S g r)
    1 (by norm_num) q (k := 1) (by norm_num)
  simp only [Nat.cast_one, one_mul, pow_one, Nat.reduceAdd] at h
  rw [show A - through S g q - 3 * through S g r - through S g q =
      A - 3*through S g r - 2*through S g q by ring] at h
  have he (p : ℕ) : A - through S g q - 3*through S g r - through S g p =
      A - through S g p - through S g q - 3 * through S g r := by ring
  simp_rw [he] at h
  linarith only [mul_le_mul_of_nonneg_left h (hg q (mem_filter.mp hqr).1)]

theorem triple_bound (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p)
    (A : ℝ) :
    240 * (∑ r ∈ S, g r * ∑ q ∈ S.filter (r < ·), g q *
      ∑ p ∈ S.filter (q < ·), g p *
        max 0 (A - through S g p - through S g q - 3 * through S g r)) ≤
          (max 0 A)^4 := by
  have h := all_bound S g hg A 5 (by norm_num) (k := 3) (by norm_num)
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd] at h
  refine le_trans ?_ h
  rw [mul_sum, mul_sum]
  exact sum_le_sum fun r hr => by
    linarith only [mul_le_mul_of_nonneg_left (two_bound S g hg A r) (hg r hr)]

theorem triple_const (S : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ S, 0 ≤ g p) :
    (∑ r ∈ S, g r * ∑ q ∈ S.filter (r < ·), g q *
      ∑ p ∈ S.filter (q < ·), g p) ≤ (∑ r ∈ S, g r)^3 := by
  let w := ∑ r ∈ S, g r
  have hw : 0 ≤ w := sum_nonneg hg
  have h₁ (x : ℕ) : (∑ p ∈ S.filter (x < ·), g p) ≤ w :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => hg p hp)
  change _ ≤ w^3
  rw [pow_succ, show w^2 * w = (∑ r ∈ S, g r) * w^2 by rw [mul_comm], sum_mul]
  refine sum_le_sum ?_
  intro r hr
  apply mul_le_mul_of_nonneg_left _ (hg r hr)
  rw [sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h₁ r) hw)
  rw [sum_mul]
  exact sum_le_sum fun q hq =>
    mul_le_mul_of_nonneg_left (h₁ q) (hg q (mem_filter.mp hq).1)

theorem triple_sum_comm (P : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ P, ∑ q ∈ P.filter (· < p), ∑ r ∈ P.filter (· < q), f p q r) =
    ∑ r ∈ P, ∑ q ∈ P.filter (r < ·), ∑ p ∈ P.filter (q < ·), f p q r := by
  have hswap (F : ℕ → ℕ → ℝ) :
      (∑ p ∈ P, ∑ q ∈ P.filter (· < p), F p q) =
        ∑ q ∈ P, ∑ p ∈ P.filter (q < ·), F p q := by
    simp_rw [sum_filter]
    rw [sum_comm]
  rw [hswap (fun p q => ∑ r ∈ P.filter (· < q), f p q r),
    ← hswap (fun q r => ∑ p ∈ P.filter (q < ·), f p q r)]
  exact sum_congr rfl fun q _ => sum_comm

end TwinSwitch.Sieve.Cost

end PartSieveCostTriple

section PartSieveCostSurcharge

open Finset Real Filter ChenCore BuchstabSwitching

namespace TwinSwitch.Sieve.Cost

noncomputable section

def surcharge (B δ : ℝ) : ℝ :=
  B * (cBuchstab/2 * (max 0 (2*B-5))^4/240 + δ*B^3)

private theorem sum_cost (S : Finset ℕ) {B δ V : ℝ} (hδ : 0 < δ) (hV : 0 ≤ V)
    (hB : (∑ p ∈ S, chenG p) ≤ B) :
    (∑ r ∈ S, ∑ q ∈ S.filter (r < ·), ∑ p ∈ S.filter (q < ·),
      chenG p * chenG q * chenG r * (B * (cBuchstab/2 * max 0
        (2*B-5-through S chenG p-through S chenG q-3*through S chenG r) + δ) * V))
      ≤ surcharge B δ * V := by
  have hg : ∀ p ∈ S, 0 ≤ chenG p := fun p _ => (chenG_range p).1
  have hB0 := (sum_nonneg hg).trans hB
  have hc := cBuchstab_pos
  have h1 := triple_bound S chenG hg (2*B-5)
  have h2 := (triple_const S chenG hg).trans (pow_le_pow_left₀ (sum_nonneg hg) hB 3)
  calc
    _ = (∑ r ∈ S, chenG r * ∑ q ∈ S.filter (r < ·), chenG q *
        ∑ p ∈ S.filter (q < ·), chenG p *
          max 0 (2*B-5-through S chenG p-through S chenG q-3*through S chenG r)) *
          (B * (cBuchstab/2) * V) +
        (∑ r ∈ S, chenG r * ∑ q ∈ S.filter (r < ·), chenG q *
          ∑ p ∈ S.filter (q < ·), chenG p) * (B * δ * V) := by
        simp only [sum_mul, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun r _ => sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
        ring
    _ ≤ (max 0 (2*B-5))^4/240 * (B * (cBuchstab/2) * V) +
          B^3 * (B * δ * V) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (mul_le_mul_of_nonneg_right h2 (by positivity))
        linarith only [h1]
    _ = _ := by unfold surcharge; ring

private theorem cut_sum (P : Finset ℕ) (w : ℝ) (f : ℕ → ℕ → ℕ → ℝ) :
    let S := P.filter (fun n : ℕ => w ≤ (n : ℝ))
    (∑ r ∈ P, ∑ q ∈ P.filter (r < ·), ∑ p ∈ P.filter (q < ·),
      if w ≤ (r : ℝ) then f p q r else 0) =
    ∑ r ∈ S, ∑ q ∈ S.filter (r < ·), ∑ p ∈ S.filter (q < ·), f p q r := by
  intro S
  have hcut {r : ℕ} (hr : w ≤ (r : ℝ)) :
      P.filter (r < ·) = S.filter (r < ·) := by
    ext p
    simp only [S, mem_filter]
    exact ⟨fun h => ⟨⟨h.1, hr.trans (Nat.cast_le.mpr h.2.le)⟩, h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  have hSP : S ⊆ P := filter_subset _ _
  rw [← sum_subset hSP]
  · refine sum_congr rfl ?_
    intro r hr
    have hwr := (mem_filter.mp hr).2
    rw [hcut hwr]
    refine sum_congr rfl ?_
    intro q hq
    rw [hcut (mem_filter.mp (mem_filter.mp hq).1).2]
    simp only [ite_eq_left hwr]
  · intro r hr h
    have hwr : ¬ w ≤ (r : ℝ) := fun h' => h (mem_filter.mpr ⟨hr,h'⟩)
    simp [hwr]

theorem surcharge_bound {X : ℕ} {D w z u δ : ℝ}
    (h : Window X D w z) (hδ : 0 < δ) (hR : ResidualAt X u δ)
    (hP : AllLevelsMertensCond chenG (largePrimes X u z) (1+δ)) :
    let P := largePrimes X u z
    let B := (1+δ) * (log z / log w)
    trimmedWPlus chenG D w P - WPlus chenG D P ≤ surcharge B δ * sieveV chenG P := by
  intro P B
  let S := P.filter (fun n : ℕ => w ≤ (n : ℝ))
  have hB : (∑ p ∈ S, chenG p) ≤ B :=
    total_bound hP h.cut h.cut_le (fun _ hp => (large_spec hp).2.2)
  have hB0 := (sum_nonneg (fun p _ => (chenG_range p).1)).trans hB
  have hpos : ∀ p ∈ P, 0 < p := fun _ hp => (large_spec hp).1.pos
  rw [trimmedWPlus_sub_WPlus chenG D w P hpos (zero_lt_one.trans h.cut), triple_sum_comm]
  simp only [ite_and]
  rw [cut_sum]
  refine le_trans ?_ (sum_cost S hδ (V_pos _).le hB)
  refine sum_le_sum ?_
  intro r hr
  refine sum_le_sum ?_
  intro q hq
  refine sum_le_sum ?_
  intro p hp
  have hg := mul_nonneg (mul_nonneg (chenG_range p).1 (chenG_range q).1) (chenG_range r).1
  obtain ⟨hr,hwr⟩ := mem_filter.mp hr
  split
  · rename_i hd
    exact mul_le_mul_of_nonneg_left
      (residual_bound h hδ hR hP hr hwr (mem_filter.mp hq).2 (mem_filter.mp hp).2 hd) hg
  · refine mul_nonneg hg (mul_nonneg ?_ (V_pos _).le)
    have hc := cBuchstab_pos
    positivity

end
end TwinSwitch.Sieve.Cost

end PartSieveCostSurcharge

section PartSieveCostScale

open Real Filter Topology ChenCore BuchstabSwitching

namespace TwinSwitch.Sieve.Cost

noncomputable section

def ordinary (δ : ℝ) := cBuchstab / (2 - δ) + δ * WeakChen17693.bjsLyapBound

def mass (i : Fin 160) (δ : ℝ) := (1+δ) * ((theta i/2) / stop i)

def price (i : Fin 160) (δ : ℝ) := ordinary δ +
  if i.val < 80 then surcharge (mass i δ) δ else 0

private theorem price_zero (i : Fin 160) :
    price i 0 = buchstabF cBuchstab 2 * (1 + charge i) := by
  unfold price ordinary charge
  rw [buchstabF_on_zero_three cBuchstab (by norm_num : (0:ℝ) < 2) (by norm_num)]
  by_cases hi : i.val < 80
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hs := (bin_geometry i).stop_pos hi
    have he : max 0 (2*mass i 0 - 5) = max 0 (theta i - 5*stop i)/stop i := by
      rw [← max_div_div_right hs.le, zero_div]
      congr 1
      unfold mass
      field_simp
      ring
    unfold surcharge
    rw [he]
    unfold mass
    field_simp
    ring
  · rw [ite_eq_right hi, ite_eq_right hi]
    ring

private theorem price_continuous (i : Fin 160) : ContinuousAt (price i) 0 := by
  have ho : ContinuousAt ordinary 0 :=
    (continuousAt_const.div (continuousAt_const.sub (continuousAt_id' (0:ℝ)))
      (by norm_num : (2:ℝ) - 0 ≠ 0)).add ((continuousAt_id' (0:ℝ)).mul continuousAt_const)
  refine ho.add ?_
  by_cases hi : i.val < 80
  · simp only [ite_eq_left hi]
    have hm : ContinuousAt (mass i) 0 :=
      (continuousAt_const.add (continuousAt_id' (0:ℝ))).mul continuousAt_const
    have hg : ContinuousAt (fun δ : ℝ => max 0 (2*mass i δ-5)) 0 :=
      continuousAt_const.max ((continuousAt_const.mul hm).sub continuousAt_const)
    exact hm.mul (((continuousAt_const.mul (hg.pow 4)).div_const _).add
      ((continuousAt_id' (0:ℝ)).mul (hm.pow 3)))
  · simp only [ite_eq_right hi]
    exact continuousAt_const

theorem select_delta (i : Fin 160) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/74 ∧
      price i δ ≤ buchstabF cBuchstab 2 * (1 + charge i) + η := by
  rw [← price_zero i]
  have hc := ((price_continuous i).continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1/74 ∧ price i δ ≤ price i 0 + η := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1/74 by norm_num)).filter_mono nhdsWithin_le_nhds,
      hc.eventually (eventually_lt_nhds (lt_add_of_pos_right (price i 0) hη))]
      with δ h h' h''
    exact ⟨h, h'.le, h''.le⟩
  exact hev.exists

private theorem floor_level (i : Fin 160) {X : ℕ} (hX : 1 < (X : ℝ)) :
    let D := (sieveLevel i X : ℝ)
    let z := (X : ℝ) ^ (theta i / 2)
    0 < D ∧ log D ≤ 2*log z ∧ 2*log z ≤ log 2 + log D := by
  intro D z
  have hX0 := zero_lt_one.trans hX
  have h1 := one_lt_rpow hX (bin_geometry i).theta_pos
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ sieveLevel i X from Nat.floor_pos.mpr h1.le)
  have hD0 := zero_lt_one.trans_le hD
  have hlog : 2*log z = log ((X : ℝ)^theta i) := by
    unfold z
    rw [log_rpow hX0, log_rpow hX0]
    ring
  rw [hlog, ← log_mul (by norm_num : (2:ℝ) ≠ 0) hD0.ne']
  refine ⟨hD0, log_le_log hD0 (Nat.floor_le (zero_le_one.trans h1.le)),
    log_le_log (zero_lt_one.trans h1) ?_⟩
  have hf : (X : ℝ)^theta i < D + 1 := Nat.lt_floor_add_one _
  linarith

theorem window {i : Fin 160} (hi : i.val < 80) {X : ℕ} (hX : 1 < (X : ℝ)) :
    Window X (sieveLevel i X) ((X : ℝ)^stop i) ((X : ℝ)^(theta i/2)) := by
  have hX0 := zero_lt_one.trans hX
  have hs := (bin_geometry i).stop_pos hi
  have hg := (bin_geometry i).gap_lt_twice_stop hi
  have hg' : theta i ≤ 7 * stop i := by
    have h : theta i - 5 * stop i ≤ binGap i := le_max_right _ _
    linarith
  have h0 := Nat.cast_nonneg (α := ℝ) i.val
  have h1 : (i.val : ℝ) ≤ 79 := by exact_mod_cast Nat.le_of_lt_succ hi
  have hscales : 1/20 ≤ stop i ∧ stop i ≤ theta i/2 ∧ theta i/2 ≤ 1 := by
    simp only [stop, theta, base, binHi, upgrade, ite_eq_left hi, binLo]
    constructor
    · linarith
    constructor <;> linarith
  obtain ⟨hD, hd, _⟩ := floor_level i hX
  refine ⟨hD, one_lt_rpow hX hs, rpow_le_rpow_of_exponent_le hX.le hscales.2.1,
    rpow_le_rpow_of_exponent_le hX.le hscales.1, ?_, hd, ?_⟩
  · exact (rpow_le_rpow_of_exponent_le hX.le hscales.2.2).trans (rpow_one _).le
  · rw [log_rpow hX0, log_rpow hX0]
    linarith only [mul_le_mul_of_nonneg_right hg' (log_pos hX).le]

theorem mass_eq {i : Fin 160} {X : ℕ} (hX : 1 < (X : ℝ))
    (δ : ℝ) :
    (1+δ) * (log ((X : ℝ)^(theta i/2)) / log ((X : ℝ)^stop i)) = mass i δ := by
  have hX0 := zero_lt_one.trans hX
  have hlog := log_pos hX
  rw [log_rpow hX0, log_rpow hX0, mul_div_mul_right _ _ hlog.ne']
  rfl

theorem basic_bound (i : Fin 160) {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hδ' : δ ≤ 1/74) :
    ∀ᶠ X : ℕ in atTop, WPlus chenG (sieveLevel i X) (sieveLarge i X u) ≤
      ordinary δ * sieveV chenG (sieveLarge i X u) := by
  have ht : 0 < theta i / 2 := half_pos (bin_geometry i).theta_pos
  have hlim := tendsto_log_atTop.comp
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (eventually_ge_atTop (log 2 / δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)), large_condition hu hδ]
    with X hlow hX hP
  let z := (X : ℝ)^(theta i/2)
  let D := (sieveLevel i X : ℝ)
  change 1 < (X : ℝ) at hX
  change log 2 / δ ≤ log z at hlow
  have hz : 1 < z := one_lt_rpow hX ht
  have hl := log_pos hz
  obtain ⟨hD, hD2, hD1⟩ := floor_level i hX
  have hbase : (2-δ)*log z ≤ log D := by
    linarith only [(div_le_iff₀ hδ).mp hlow, hD1]
  have hDz : z ≤ D := (log_le_log_iff (zero_lt_one.trans hz) hD).mp
    ((le_mul_of_one_le_left hl.le (by linarith : 1 ≤ 2-δ)).trans hbase)
  have h := WeakChen17693.WPlus_le_buchstabF hz hDz hδ hδ'
    (fun _ hp => large_spec hp) (hP z)
  have hs : 2-δ ≤ log D / log z := (le_div_iff₀ hl).mpr hbase
  have hs' : log D / log z ≤ 3 := (div_le_iff₀ hl).mpr (by linarith only [hD2,hl])
  have hδ0 : 0 < 2-δ := by linarith
  refine h.trans ?_
  rw [buchstabF_on_zero_three cBuchstab (hδ0.trans_le hs) hs', mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (V_pos _).le
  exact add_le_add_left (div_le_div_of_nonneg_left cBuchstab_pos.le hδ0 hs) _

end
end TwinSwitch.Sieve.Cost

end PartSieveCostScale

section PartSieveMainCost

open Real Filter ChenCore BuchstabSwitching

namespace TwinSwitch.Sieve

open Cost

/-- Bound the original upper sieve and the cost of stopping its long triples. -/
theorem mainCost_of_residual (h : ResidualUpper) : MainCost := by
  intro i η hη
  obtain ⟨δ, hδ, hδ', hprice⟩ := select_delta i hη
  obtain ⟨u₀, hu₀, hu⟩ := h δ hδ
  refine ⟨u₀, hu₀, ?_⟩
  intro u hu'
  filter_upwards [hu u hu', basic_bound i hu'.1 hδ hδ', large_condition hu'.1 hδ,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with X hR hW hM hX
  change 1 < (X : ℝ) at hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hprice (V_pos _).le)
  unfold mainWeight price
  by_cases hi : i.val < 80
  · rw [ite_eq_left hi, ite_eq_left hi, add_mul]
    have hc := surcharge_bound (window hi hX) hδ hR (hM _)
    dsimp only at hc
    rw [mass_eq hX δ] at hc
    exact (sub_le_iff_le_add'.mp hc).trans (add_le_add_left hW _)
  · rw [ite_eq_right hi, ite_eq_right hi, add_zero]
    exact hW

theorem mainCost : MainCost := mainCost_of_residual residualUpper

end TwinSwitch.Sieve

end PartSieveMainCost
