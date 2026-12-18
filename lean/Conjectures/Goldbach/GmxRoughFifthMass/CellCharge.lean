import Conjectures.Goldbach.GmxRoughFifthMass.CellPenalty
import Conjectures.Goldbach.GmxRoughFifthMass.LogSupport
import Conjectures.Goldbach.GmxRoughFifthMass.PrimeCells

/-!
Accumulate costs on the original primes. Two disjoint pieces of a prime
interval may have different certified dual bounds. Use the larger H and
its associated support on the entire interval, at no increase in cost.
The sum of the overlaps is bounded by one directed mass division.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium
open Finset hiding val
open Real Products Atoms Rows Sieve
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

def Admissible (L q : ℕ) (K H : ℝ) : Prop :=
  0 < H ∧ (∀ s ∈ truncated q K, log ((q : ℝ) * (d s : ℝ)^2) ≤ budget (val L)) ∧
    ∀ a : ℝ, 0 ≤ a → H ≤ V q * dual (truncated q K) c
      (Tail.principal (val L) * budget (val L) * ((q : ℝ)-1)) a

def Charged (L q : ℕ) (m cst : ℝ) : Prop :=
  0 ≤ m ∧ 0 ≤ cst ∧ (0 < m → ∃ K H, Admissible L q K H ∧ m/H ≤ cst)

def Paid (n L : ℕ) (mass : ℕ → ℝ) (total : ℕ) : Prop :=
  ∃ cost : ℕ → ℝ, (∀ q ∈ moduli n, Charged L q (mass q) (cost q)) ∧
    (∑ q ∈ moduli n, cost q) ≤ val total

variable {n L q r a b z B B' d N H v β Gs : ℕ} {m m' cst cst' : ℝ}
  {mass mass' : ℕ → ℝ}

lemma passes_pos (hp : passes d N (pen d N) (ones (N+1)) L v β Gs H = true) :
    0 < H := by
  rw [passes, forceNat_eq, forceNat_eq, forceNat_eq] at hp
  simp only [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hp
  exact hp.1.1

theorem admissible_of_passes (hN : 0 < N) (hq : 3 ≤ q) (hg : Under d Gs q)
    (hb : log (q : ℝ) ≤ val β) (hv : val v ≤ V q)
    (hp : passes d N (pen d N) (ones (N+1)) L v β Gs H = true) :
    Admissible L q (val (window L β d*d)) (val H) := by
  obtain ⟨hh, hk, hd⟩ := passes_dual hN hq hg hb hv hp
  refine ⟨val_pos hh, fun s hs => ?_, hd⟩
  obtain ⟨hs, hl⟩ := mem_truncated.mp hs
  exact log_qd_budget (L := val L) ((by decide : 0 < 3).trans_le hq) hs (hl.trans hk)

lemma Charged.add (h : Charged L q m cst) (h' : Charged L q m' cst') :
    Charged L q (m+m') (cst+cst') := by
  refine ⟨add_nonneg h.1 h'.1, add_nonneg h.2.1 h'.2.1, fun hm => ?_⟩
  rcases h.1.eq_or_lt with e|hm₁
  · rw [← e, zero_add] at hm ⊢
    obtain ⟨K,H,hv,hc⟩ := h'.2.2 hm
    exact ⟨K,H,hv,hc.trans (le_add_of_nonneg_left h.2.1)⟩
  rcases h'.1.eq_or_lt with e|hm₂
  · rw [← e, add_zero] at hm ⊢
    obtain ⟨K,H,hv,hc⟩ := h.2.2 hm
    exact ⟨K,H,hv,hc.trans (le_add_of_nonneg_right h'.2.1)⟩
  obtain ⟨K,H,hv,hc⟩ := h.2.2 hm₁
  obtain ⟨K',H',hv',hc'⟩ := h'.2.2 hm₂
  rcases le_total H H' with he|he
  · refine ⟨K',H',hv',?_⟩
    rw [add_div]
    exact add_le_add ((div_le_div_of_nonneg_left h.1 hv.1 he).trans hc) hc'
  · refine ⟨K,H,hv,?_⟩
    rw [add_div]
    exact add_le_add hc ((div_le_div_of_nonneg_left h'.1 hv'.1 he).trans hc')

lemma Paid.add (h : Paid n L mass B) (h' : Paid n L mass' B') :
    Paid n L (mass + mass') (B+B') := by
  obtain ⟨c,hc,ht⟩ := h
  obtain ⟨c',hc',ht'⟩ := h'
  refine ⟨fun q => c q + c' q, fun q hq => (hc q hq).add (hc' q hq), ?_⟩
  rw [sum_add_distrib, val_add]
  exact add_le_add ht ht'

lemma Paid.congr (h : Paid n L mass B) (he : ∀ q ∈ moduli n, mass q = mass' q) :
    Paid n L mass' B := by
  obtain ⟨c,hc,ht⟩ := h
  exact ⟨c, fun q hq => he q hq ▸ hc q hq, ht⟩

lemma paid_zero (n L : ℕ) : Paid n L 0 0 := by
  refine ⟨fun _ => 0, fun q _ => ⟨le_rfl, le_rfl, fun h => (lt_irrefl _ h).elim⟩, ?_⟩
  simp

def portion (a z q : ℕ) : ℝ :=
  if 101 ≤ q then cellMass (clip (val a) (val z) (t q)) (clip (val a) (val z) (t (q+1)))
  else 0

lemma portion_empty (h : z ≤ a) : portion a z = 0 := by
  have he (x : ℝ) : clip (val a) (val z) x = val a :=
    max_eq_left ((min_le_left _ _).trans (val_le_val.mpr h))
  funext q
  simp [portion, he, cellMass]

private lemma clip_sum {a b z : ℝ} (hab : a ≤ b) (hbz : b ≤ z) (x : ℝ) :
    C / clip a b x + C / clip b z x = C / clip a z x + C/b := by
  unfold clip
  rcases le_total x b with h|h
  · rw [min_eq_right h, min_eq_right (h.trans hbz), max_eq_left h]
  · rw [min_eq_left h, max_eq_right hab, max_eq_right (le_min hbz h),
      max_eq_right (hab.trans (le_min hbz h)), add_comm]

lemma portion_split (ha : 0 < a) (hab : a ≤ b) (z : ℕ) :
    portion a z = portion a (min b z) + portion b z := by
  rcases le_total z b with h|h
  · rw [min_eq_right h, portion_empty h, add_zero]
  rw [min_eq_left h]
  funext q
  simp only [Pi.add_apply, portion]
  split
  · have hp := val_pos ha
    have hpb := val_pos (ha.trans_le hab)
    rw [cellMass_sub (clip_pos hp _ _) (clip_pos hp _ _),
      cellMass_sub (clip_pos hp _ _) (clip_pos hp _ _),
      cellMass_sub (clip_pos hpb _ _) (clip_pos hpb _ _)]
    linarith only [clip_sum (val_le_val.mpr hab) (val_le_val.mpr h) (t q),
      clip_sum (val_le_val.mpr hab) (val_le_val.mpr h) (t (q+1))]
  · rw [add_zero]

lemma portion_nonneg (ha : 0 < a) (z q : ℕ) : 0 ≤ portion a z q := by
  unfold portion
  split
  · exact cellMass_nonneg (clip_pos (val_pos ha) _ _)
      (clip_mono _ _ (t_mono (Nat.le_succ _)))
  · exact le_rfl

lemma portion_pos (h : 0 < portion a z q) : 101 ≤ q ∧ t q < val z := by
  unfold portion at h
  split at h
  · next he =>
    refine ⟨he, lt_of_not_ge ?_⟩
    intro hz
    have hz' := hz.trans (t_mono (Nat.le_succ q))
    simp [clip, min_eq_left hz, min_eq_left hz', cellMass] at h
  · exact (lt_irrefl _ h).elim

theorem portion_sum (hn : 0 < n) (ha : 0 < a) (haz : a ≤ z) :
    (∑ q ∈ moduli n, portion a z q) ≤ cellMass (val a) (val z) := by
  have hp := val_pos ha
  have he := sum_clipped_mass hn hp (val z)
  apply le_trans _ (he.le.trans (cellMass_mono hp (le_max_left _ _)
    (clip_mono _ _ (show C ≤ endT n by rw [endT_eq hn]; exact C_le_t _))
    (max_le (val_le_val.mpr haz) (min_le_left _ _))))
  apply sum_le_sum
  intro q _
  unfold portion
  split
  · exact le_rfl
  · exact cellMass_nonneg (clip_pos hp _ _) (clip_mono _ _ (t_mono (Nat.le_succ _)))

/-- One geometric cell, with a possibly shorter last integration interval. -/
theorem charge_cell (hn : 0 < n) (hN : 0 < N) (ha : 0 < a)
    (haz : a ≤ z) (hzb : z ≤ b) (hg : Along d Gs (val b))
    (hp : passes d N (pen d N) (ones (N+1)) L (Endpoint.vLower b) (Endpoint.beta b) Gs H = true) :
    Paid n L (portion a z) (Endpoint.massUpper a z H) := by
  have hh := passes_pos hp
  refine ⟨fun q => portion a z q / val H, ?_, ?_⟩
  · intro q hq
    have hpos := portion_nonneg ha z q
    refine ⟨hpos, div_nonneg hpos (val_nonneg H), fun hm => ?_⟩
    obtain ⟨h101, ht⟩ := portion_pos hm
    obtain ⟨h3, hpr, _⟩ := mem_moduli_iff.mp hq
    have ht' := ht.le.trans (val_le_val.mpr hzb)
    have hu : Under d Gs q := fun i => (hg i).prime h101 hpr ht'
    exact ⟨_, _, admissible_of_passes hN h3 hu (Endpoint.beta_spec h3 hpr ht')
      (Endpoint.vLower_spec ht') hp, le_rfl⟩
  · rw [← sum_div]
    exact (div_le_div_of_nonneg_right (portion_sum hn ha haz) (val_nonneg _)).trans
      (Endpoint.massUpper_spec ha haz hh)


/-- A prime below 101 is charged at its own left distribution. -/
def singleMass (p q : ℕ) := if p = q then g q * V q else 0

def front (ps : List ℕ) (q : ℕ) := if q ∈ ps then g q * V q else 0

lemma front_nil : front [] = 0 := by funext q; simp [front]

lemma front_cons {ps : List ℕ} (h : q ∉ ps) :
    front (q :: ps) = singleMass q + front ps := by
  funext p
  by_cases e : p = q
  · subst p
    simp [front, singleMass, h]
  · simp [front, singleMass, e, Ne.symm e]

lemma prime_fee {u : ℕ} (hq : 3 ≤ q) (hv : V q ≤ val u) (hh : 0 < H) :
    g q * V q / val H ≤ val (up (u*Q) ((q-1)*H)) := by
  have h1 : 0 < q-1 := by omega
  refine le_trans ?_ (div_upper u (Nat.mul_pos h1 hh))
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q:ℝ) - 1 := by linarith
  rw [val_mul_left, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, ← div_div, g,
    one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hv hp.le) (val_nonneg _)

theorem charge_prime (n : ℕ) (hN : 0 < N) (hq : 3 ≤ q) (hg : Under d Gs q)
    (hp : passes d N (pen d N) (ones (N+1)) L (prefixBounds q).lo (ln q).hi Gs H = true) :
    Paid n L (singleMass q) (up ((prefixBounds q).hi*Q) ((q-1)*H)) := by
  let k := up ((prefixBounds q).hi*Q) ((q-1)*H)
  refine ⟨fun r => if q = r then val k else 0, ?_, ?_⟩
  · intro r _
    rw [singleMass]
    by_cases e : q = r
    · subst r
      simp only
      have hl := (log_enclosed ((by decide : 0 < 3).trans_le hq)).2
      have hv := prefix_enclosed q
      exact ⟨mul_nonneg (g_pos hq).le (V_pos _).le, val_nonneg _, fun _ =>
        ⟨_, _, admissible_of_passes hN hq hg hl hv.1 hp, prime_fee hq hv.2 (passes_pos hp)⟩⟩
    · simp only [ite_eq_right e]
      exact ⟨le_rfl, le_rfl, fun h => (lt_irrefl _ h).elim⟩
  · rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact val_nonneg _

theorem full_mass {U : ℕ} (hn : 0 < n) (hu : log (n : ℝ) ≤ val U)
    (h : Paid n L (front (PrimePrefix.through 100) + portion Endpoint.origin (Endpoint.upper U)) B) :
    Paid n L (fun q => g q * V q) B := by
  apply h.congr
  intro q hq
  obtain ⟨h3,hp,_⟩ := mem_moduli_iff.mp hq
  rw [Pi.add_apply, front, portion]
  by_cases hl : 101 ≤ q
  · have hm : q ∉ PrimePrefix.through 100 := fun he =>
      (show ¬ q ≤ 100 by omega) (PrimePrefix.mem_through.mp he).2.1
    obtain ⟨hlo,hhi⟩ := Endpoint.covers_cell hn hu hq hl
    have hm' := t_mono (Nat.le_succ q)
    rw [ite_eq_right hm, ite_eq_left hl, zero_add, clip, clip,
      min_eq_right (hm'.trans hhi), min_eq_right hhi, max_eq_right hlo,
      max_eq_right (hlo.trans hm'), gV_mass h3 hp]
  · have hm : q ∈ PrimePrefix.through 100 := PrimePrefix.mem_through.mpr ⟨h3, by omega, hp⟩
    rw [ite_eq_left hm, ite_eq_right hl, add_zero]

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
