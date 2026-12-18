import Conjectures.Goldbach.GmxRoughFifthMass.CellCharge
import Conjectures.Goldbach.GmxRoughFifthMass.LogEnclosure
import Conjectures.Goldbach.GmxRoughFifthMass.ExpEnclosure
import Conjectures.Goldbach.GmxRoughFifthMass.SieveGrid

/-!
The distribution and prime endpoints are shared by all rows in a block.
For each row the certificate supplies one 36-bit lower bound per active
cell in units of 10^(-10). Only these bounds are stored. The kernel
recomputes the distributions, tests the dual envelope, checks that the
last endpoint covers the row, and sums the upward rounded charges.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium
open Real Products Atoms Rows Sieve
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

/-- A nonzero p denotes an individual prime, in which case a = 0 and u
is the upper bound on V p. For a geometric interval p = 0 and u is its
right endpoint. In both cases b bounds log p and v bounds V from below. -/
structure Cell where
  p : ℕ
  a : ℕ
  b : ℕ
  v : ℕ
  u : ℕ
  g : ℕ

def large (d w M : ℕ) : ℕ → ℕ → ℕ → List Cell
  | 0,_,_ => []
  | j+1,a,g =>
    forceNat (a+w) fun b =>
    forceNat (repeatMix M a b (up b d) g 12) fun new =>
    forceNat (Endpoint.beta b) fun β =>
    forceNat (Endpoint.vLower b) fun v =>
      ⟨0,a,β,v,b,new⟩ :: large d w M j b new

def early (d w M m : ℕ) : List ℕ → ℕ → List Cell
  | [],g => large d w M m Endpoint.origin g
  | p::ps,g =>
    forceNat (ln p).hi fun β =>
    forceNat (prefixBounds p).lo fun v =>
    forceNat (prefixBounds p).hi fun u =>
      ⟨p,0,β,v,u,g⟩ ::
        (forceNat (mix M (p-2) (p-1) (up (ln (p-2)).hi d) g g) fun new =>
          early d w M m ps new)

def bank (d w n m : ℕ) := early d w (mask n) m (PrimePrefix.through 100) (start d n)

def witness (h : ℕ) := (h % 2^36)*10^14

def Cell.fee (c : Cell) (z H : ℕ) :=
  if c.p = 0 then Endpoint.massUpper c.a (min c.u z) H
  else up (c.u*Q) ((c.p-1)*H)

def fees (d N E O L z : ℕ) : List Cell → ℕ → ℕ
  | [], _ => 0
  | t::ts, h =>
    if z ≤ t.a then 0 else
    forceNat (witness h) fun H =>
    if passes d N E O L t.v t.b t.g H then
      t.fee z H + (forceNat (h >>> 36) fun j => fees d N E O L z ts j)
    else Q+1

def principalFee (L : ℕ) := up (31*(expNeg (L/2)).hi) 10

def rowChecks (d N E O zmax : ℕ) (cs : List Cell) : List Grid.Row → List ℕ → List ℕ → Bool
  | [],[],[] => true
  | x::xs,z::zs,h::hs =>
    (forceNat z fun Z => forceNat x.a fun L =>
      decide (Z ≤ zmax ∧ x.r + principalFee L + fees d N E O L Z cs h ≤ Q)) &&
    rowChecks d N E O zmax cs xs zs hs
  | _,_,_ => false

def check (d w n m N : ℕ) (xs : List Grid.Row) (hs : List ℕ) : Bool :=
  decide (0 < d ∧ 0 < N) &&
    (forceNat (pen d N) fun E => forceNat (ones (N+1)) fun O =>
      rowChecks d N E O (Endpoint.origin+m*w) (bank d w n m)
        xs (Endpoint.upperMany (xs.map Grid.Row.b)) hs)

variable {d N w m a n L z M h Gs q u : ℕ}

private lemma fees_cons {E O : ℕ} {c : Cell} {cs : List Cell} (ha : c.a < z)
    (hf : fees d N E O L z (c::cs) h ≤ Q) :
    passes d N E O L c.v c.b c.g (witness h) = true ∧
    fees d N E O L z cs (h >>> 36) ≤ Q ∧
    fees d N E O L z (c::cs) h =
      c.fee z (witness h) + fees d N E O L z cs (h >>> 36) := by
  rw [fees, ite_eq_right ha.not_ge, forceNat_eq, forceNat_eq] at hf ⊢
  split at hf
  · next hp =>
    rw [ite_eq_left hp]
    exact ⟨hp, (Nat.le_add_left _ _).trans hf, rfl⟩
  · exact (Nat.not_succ_le_self _ hf).elim

private theorem large_sound (hn : 0 < n) (hd : 0 < d) (hN : 0 < N)
    (ha : 0 < a) (hz : z ≤ a+m*w) (hg : Along d Gs (val a))
    (hf : fees d N (pen d N) (ones (N+1)) L z (large d w (mask M) m a Gs) h ≤ Q) :
    Paid n L (portion a z)
      (fees d N (pen d N) (ones (N+1)) L z (large d w (mask M) m a Gs) h) := by
  induction m generalizing a h Gs with
  | zero =>
    rw [zero_mul, add_zero] at hz
    rw [large, fees, portion_empty hz]
    exact paid_zero n L
  | succ m ih =>
    rw [Nat.succ_mul, Nat.add_comm (m*w), ← Nat.add_assoc] at hz
    rw [large, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq] at hf ⊢
    rcases le_or_gt z a with hza|haz
    · rw [portion_empty hza, fees, ite_eq_left hza]
      exact paid_zero n L
    obtain ⟨hp,ht,he⟩ := fees_cons (show _ from haz) hf
    have hab := Nat.le_add_right a w
    have hnw := rounded_G_lower M 12 ha hab (le_up_mul (a+w) hd) hg
    have hc := charge_cell hn hN ha (le_min hab haz.le : a ≤ min (a+w) z)
      (min_le_left _ _) hnw hp
    have hr := ih (ha.trans_le hab) hz hnw ht
    rw [portion_split ha hab z, he]
    simp only [Cell.fee, ite_true]
    exact hc.add hr


private lemma Under.gap {r : ℕ} (hg : Under d Gs q) (hqr : q ≤ r)
    (h : ∀ p : ℕ, 3 ≤ p → p.Prime → q ≤ p → p < r → False) : Under d Gs r := by
  intro i
  rw [← G_gap hqr h]
  exact hg i

private lemma small_shift {p : ℕ} (hd : 0 < d) (hp : 3 ≤ p) :
    log ((p:ℝ)-2) ≤ val (up (ln (p-2)).hi d*d) := by
  have h := (log_enclosed (show 0 < p-2 by omega)).2
  rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat] at h
  exact h.trans (val_le_val.mpr (le_up_mul _ hd))

private theorem early_sound {ps : List ℕ} (hn : 0 < n) (hd : 0 < d) (hN : 0 < N)
    (hz : 0 < z) (hend : z ≤ Endpoint.origin + m*w)
    (hq : 3 ≤ q) (hl : q ≤ 101) (hg : Under d Gs q)
    (hps : ps.Pairwise (· < ·)) (hmem : ∀ r, r ∈ ps ↔ q ≤ r ∧ r < 101 ∧ r.Prime)
    (hf : fees d N (pen d N) (ones (N+1)) L z (early d w (mask M) m ps Gs) h ≤ Q) :
    Paid n L (front ps + portion Endpoint.origin z)
      (fees d N (pen d N) (ones (N+1)) L z (early d w (mask M) m ps Gs) h) := by
  induction ps generalizing q Gs h with
  | nil =>
    rw [early] at hf ⊢
    rw [front_nil, zero_add]
    have ha : 0 < Endpoint.origin := val_lt_val.mp (by
      rw [val_zero]
      exact Endpoint.origin_spec.1)
    have hbase := hg.gap hl (fun p _ hp hq' hlt =>
      List.not_mem_nil ((hmem p).mpr ⟨hq',hlt,hp⟩))
    exact large_sound hn hd hN ha hend
      (fun i => covers_initial Endpoint.origin_spec.2 (hbase i)) hf
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hps
    obtain ⟨hqp, hp101, hp⟩ := (hmem p).mp List.mem_cons_self
    have h3 := hq.trans hqp
    have hpg := hg.gap hqp (by
      intro r _ hr hqr hrp
      rcases List.mem_cons.mp ((hmem r).mpr ⟨hqr,hrp.trans hp101,hr⟩) with he|hs
      · exact hrp.ne he
      · exact (hhead _ hs).not_ge hrp.le)
    have hrest (r : ℕ) : r ∈ ps ↔ p+1 ≤ r ∧ r < 101 ∧ r.Prime := by
      constructor
      · intro h
        exact ⟨hhead r h, ((hmem r).mp (List.mem_cons_of_mem _ h)).2⟩
      · rintro ⟨hr,hr',hpr⟩
        exact (List.mem_cons.mp ((hmem r).mpr ⟨hqp.trans (Nat.le_of_succ_le hr),hr',hpr⟩)).resolve_left
          (by omega)
    rw [early, forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq] at hf ⊢
    obtain ⟨hp',ht,he⟩ := fees_cons (by exact hz) hf
    have hc := charge_prime n hN h3 hpg hp'
    have hnew := hpg.insert M h3 hp (small_shift hd h3)
    have hr := ih (h3.trans (Nat.le_succ _)) hp101 hnew htail hrest ht
    have hp0 := hp.ne_zero
    rw [front_cons (show p ∉ ps from fun hm => (hhead _ hm).false), add_assoc, he]
    simp only [Cell.fee, ite_eq_right hp0]
    exact hc.add hr

/-- A complete row pays for every active prime. The final cell is closed
at the actual sieve cutoff even when the input is a fifth power. -/
theorem fees_sound (hn : 0 < n) (hd : 0 < d) (hN : 0 < N) (hu : log (n:ℝ) ≤ val u)
    (hend : Endpoint.upper u ≤ Endpoint.origin + m*w)
    (hf : fees d N (pen d N) (ones (N+1)) L (Endpoint.upper u) (bank d w M m) h ≤ Q) :
    Paid n L (fun p => g p * V p)
      (fees d N (pen d N) (ones (N+1)) L (Endpoint.upper u) (bank d w M m) h) := by
  have hz : 0 < Endpoint.upper u := val_lt_val.mp (by
    rw [val_zero]
    exact (endT_pos n).trans_le (Endpoint.upper_spec hn hu))
  refine full_mass hn hu (early_sound hn hd hN hz hend (q := 3) le_rfl (by decide)
    (start_under d M) (PrimePrefix.through_sorted 100) ?_ hf)
  intro p
  rw [PrimePrefix.mem_through, Nat.lt_succ_iff]

theorem principalFee_spec (L : ℕ) :
    Tail.principal (val L) ≤ val (principalFee L) := by
  have hh := (scaled_arithmetic L (by decide : 0 < 2)).1
  rw [Nat.cast_ofNat] at hh
  have he := (exp_le_exp.mpr (neg_le_neg hh)).trans (expNeg_enclosed _).2
  have hc := (scaled_arithmetic (31*(expNeg (L/2)).hi) (by decide : 0 < 10)).2
  rw [val_mul_left, Nat.cast_ofNat, Nat.cast_ofNat] at hc
  unfold Tail.principal principalFee
  linarith


/-- A bound that can be used with any n in the grid row. The left endpoint
is used for all costs, and only the upper endpoint is needed for coverage. -/
def Certified (xs : List Grid.Row) : Prop :=
  ∀ x ∈ xs, ∀ n : ℕ, 0 < n → log (n:ℝ) < Grid.val x.b →
    ∃ cost : ℕ → ℝ, (∀ q ∈ moduli n, Charged x.a q (g q * V q) (cost q)) ∧
      Grid.val x.r ≤ 1 - Tail.principal (Grid.val x.a) - ∑ q ∈ moduli n, cost q

private lemma paid_residual {r B : ℕ} (ht : r + principalFee L + B ≤ Q)
    (hp : Paid n L (fun q => g q * V q) B) :
    ∃ cost : ℕ → ℝ, (∀ q ∈ moduli n, Charged L q (g q * V q) (cost q)) ∧
      Grid.val r ≤ 1 - Tail.principal (Grid.val L) - ∑ q ∈ moduli n, cost q := by
  obtain ⟨cost,hc,hb⟩ := hp
  refine ⟨cost,hc,?_⟩
  change val r ≤ 1 - Tail.principal (val L) - ∑ q ∈ moduli n, cost q
  have hv := val_le_val.mpr ht
  rw [val_add, val_add, val_Q] at hv
  linarith only [hv,hb,principalFee_spec L]

private theorem rows_sound {xs : List Grid.Row} {hs : List ℕ}
    (hd : 0 < d) (hN : 0 < N)
    (hc : rowChecks d N (pen d N) (ones (N+1)) (Endpoint.origin+m*w) (bank d w M m)
      xs (xs.map fun x => Endpoint.upper x.b) hs = true) : Certified xs := by
  induction xs generalizing hs with
  | nil => intro x hx; exact (List.not_mem_nil hx).elim
  | cons x xs ih =>
    cases hs with
    | nil => contradiction
    | cons h hs =>
      rw [List.map_cons, rowChecks, forceNat_eq, forceNat_eq, Bool.and_eq_true,
        decide_eq_true_iff] at hc
      intro y hy n hn hu
      rcases List.mem_cons.mp hy with rfl|h'
      · exact paid_residual hc.1.2 (fees_sound hn hd hN hu.le hc.1.1
          ((Nat.le_add_left _ _).trans hc.1.2))
      · exact ih hc.2 y h' n hn hu

theorem medium_check_sound {xs : List Grid.Row} {hs : List ℕ}
    (hc : check d w M m N xs hs = true) : Certified xs := by
  rw [check, Bool.and_eq_true, decide_eq_true_iff, forceNat_eq, forceNat_eq,
    Endpoint.upperMany_eq, List.map_map] at hc
  exact rows_sound hc.1.1 hc.1.2 hc.2

theorem Certified.append {xs ys : List Grid.Row} (hx : Certified xs) (hy : Certified ys) :
    Certified (xs ++ ys) := by
  intro x h
  rcases List.mem_append.mp h with h|h
  · exact hx x h
  · exact hy x h

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
