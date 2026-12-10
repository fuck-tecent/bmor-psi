import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.FactorAlgebra
import Conjectures.Cuts.Task1e6f865cb896baafce502f88.GroupC2Cm

namespace CompositeAP.Cyclo2
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer
open PrimePowerAP.HistTile PrimePowerAP.ComponentCyclo PrimePowerAP.RamanujanWeights
open CompositeAP.Group2 CompositeAP.PackedPower2

abbrev Supported2 (d : ℕ) := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 8 ∨ d = 10 ∨ d = 12 ∨ d = 16
abbrev HalfAllowed (m : ℕ) := m = 4 ∨ m = 6 ∨ m = 10 ∨ m = 12 ∨ m = 16

def coordinateWord2 : ℕ → ℕ
  | 1 => 0x1
  | 2 => 0x9
  | 3 => 0x921
  | 4 => 0x8421
  | 5 => 0x9021081201
  | 6 => 0xa144a1
  | 8 => 0x8040201008040201
  | 10 => 0xa0140482108210440a01
  | 12 => 0x880440220110408804102201
  | 16 => 0x8000400020001000080004000200010000800040002000100008000400020001
  | _ => 0

def baseCoord (d r e : ℕ) : ℤ := digit (coordinateWord2 d) (r * d + Nat.mod e d)
def signBit (p : Bool) (s : ℕ) : ℤ := if p && decide (Nat.mod s 2 = 1) then -1 else 1
def coord2 (q : ℕ) (p : Bool) (d r c : ℕ) : ℤ :=
  let m := halfSize q
  signBit p (c / m) * baseCoord d r (Nat.mod c m)

def entry2 (m : ℕ) (p : Bool) (d c b : ℕ) : ℤ :=
  signBit p (c / m + b / m) * RamanujanWeights.entry m d (Nat.mod c m) (Nat.mod b m)

theorem supported_half_dvd {m d : ℕ} (hm : HalfAllowed m) (hd : d ∣ m) : Supported2 d := by
  have hmem : d ∈ m.divisors := Nat.mem_divisors.mpr ⟨hd, by rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide⟩
  have hall : ∀ e ∈ m.divisors, Supported2 e := by
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> unfold Supported2 <;> decide +kernel
  exact hall d hmem

theorem good_half {q : ℕ} (hq : CompositeAP.Good q) : HalfAllowed (halfSize q) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold HalfAllowed <;> decide

private theorem nmod_mod (a n : ℕ) : Nat.mod (Nat.mod a n) n = Nat.mod a n := Nat.mod_mod a n
private theorem nmod_dvd {m d : ℕ} (a : ℕ) (hd : d ∣ m) : Nat.mod (Nat.mod a m) d = Nat.mod a d := Nat.mod_mod_of_dvd a hd
private theorem nadd_mod (a b n : ℕ) : Nat.mod (a + b) n = Nat.mod (Nat.mod a n + Nat.mod b n) n := Nat.add_mod a b n
private theorem nadd_mod_left (a b n : ℕ) : Nat.mod (Nat.mod a n + b) n = Nat.mod (a + b) n := Nat.mod_add_mod a n b
private theorem nadd_self_mod (a n : ℕ) : Nat.mod (a + n) n = Nat.mod a n := Nat.add_mod_right a n
private theorem nadd_mul_mod_self_left (a b c : ℕ) : Nat.mod (a + b * c) b = Nat.mod a b := Nat.add_mul_mod_self_left a b c
private theorem nmul_add_mod (a b c : ℕ) : Nat.mod (a * b + c) b = Nat.mod c b := by
  rw [Nat.add_comm]; exact Nat.add_mul_mod_self_right c a b
private theorem nmod_lt_eq {a n : ℕ} (h : a < n) : Nat.mod a n = a := Nat.mod_eq_of_lt h
private theorem nmod_lt (a : ℕ) {n : ℕ} (hn : 0 < n) : Nat.mod a n < n := Nat.mod_lt a hn

private theorem baseCoord_mod {m d : ℕ} (hd : d ∣ m) (r e : ℕ) :
    baseCoord d r (Nat.mod e m) = baseCoord d r e := by
  unfold baseCoord; rw [nmod_dvd _ hd]

private theorem signBit_add (p : Bool) (a b : ℕ) :
    signBit p (Nat.mod (a + b) 2) = signBit p a * signBit p b := by
  have ha : Nat.mod a 2 < 2 := nmod_lt a (by decide)
  have hb : Nat.mod b 2 < 2 := nmod_lt b (by decide)
  have hab : Nat.mod (Nat.mod (a + b) 2) 2 = Nat.mod (Nat.mod a 2 + Nat.mod b 2) 2 := by
    rw [nmod_mod, nadd_mod]
  unfold signBit
  rw [hab]
  cases p <;> interval_cases (Nat.mod a 2) <;> interval_cases (Nat.mod b 2) <;> decide

private theorem signBit_plain (p : Bool) (a b : ℕ) :
    signBit p (a + b) = signBit p a * signBit p b := by
  have h : signBit p (a + b) = signBit p (Nat.mod (a + b) 2) := by unfold signBit; rw [nmod_mod]
  exact h.trans (signBit_add p a b)

private theorem baseMult_table {d : ℕ} (hd : Supported2 d) :
    0 < d ∧
    (∀ r : Fin d.totient, ∀ a b : Fin d,
      baseCoord d r.val (a.val + b.val) =
        ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
          baseCoord d r.val (i + j) * baseCoord d i a.val * baseCoord d j b.val) ∧
    (∀ c b : Fin d,
      RamanujanWeights.coefficient d (Nat.mod (c.val + d - b.val) d) =
        ∑ j ∈ range d.totient,
          RamanujanWeights.coefficient d (Nat.mod (c.val + d - j) d) * baseCoord d j b.val) := by
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxHeartbeats 0 in
theorem halfDiag {m : ℕ} (hm : HalfAllowed m) :
    ∀ c b : Fin m, (∑ d ∈ m.divisors, RamanujanWeights.entry m d c.val b.val) = if c.val = b.val then (m : ℤ) else 0 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem ramanujan_mod_dvd (d x : ℕ) :
    RamanujanWeights.coefficient d x = RamanujanWeights.coefficient d (Nat.mod x d) := by
  unfold RamanujanWeights.coefficient
  have hg : Nat.gcd d x = Nat.gcd d (Nat.mod x d) := (Nat.gcd_rec d x).trans (Nat.gcd_comm _ d)
  rw [hg]

private theorem entry_mod_dvd {m d c b : ℕ} (hd : d ∣ m) (hc : c < m) (hb : b < m) :
    RamanujanWeights.entry m d c b = RamanujanWeights.coefficient d (Nat.mod (Nat.mod c d + d - Nat.mod b d) d) := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  unfold RamanujanWeights.entry RamanujanWeights.diff
  rw [ramanujan_mod_dvd, nmod_dvd _ hd]
  apply congrArg (RamanujanWeights.coefficient d)
  obtain ⟨k, rfl⟩ := hd
  have hb_le : b ≤ c + d * k := by omega
  have hmod_b : Nat.mod b d < d := nmod_lt b hd0
  have hadd : (c + d * k - b) + b = c + d * k := Nat.sub_add_cancel hb_le
  have hadd2 : (Nat.mod c d + d - Nat.mod b d) + Nat.mod b d = Nat.mod c d + d := by omega
  have eq1 : Nat.mod ((c + d * k - b) + b) d = Nat.mod c d := by
    rw [hadd, nadd_mul_mod_self_left]
  have eq2 : Nat.mod ((Nat.mod c d + d - Nat.mod b d) + Nat.mod b d) d = Nat.mod c d := by
    rw [hadd2, nadd_self_mod, nmod_mod]
  have l1 := nmod_lt (c + d * k - b) hd0
  have l2 := nmod_lt (Nat.mod c d + d - Nat.mod b d) hd0
  set u := Nat.mod (c + d * k - b) d
  set v := Nat.mod (Nat.mod c d + d - Nat.mod b d) d
  set r := Nat.mod b d
  have h_ur : Nat.mod (u + r) d = Nat.mod c d := by
    dsimp [u, r]; rw [← nadd_mod, eq1]
  have h_vr : Nat.mod (v + r) d = Nat.mod c d := by
    dsimp [v, r]; rw [nadd_mod_left, eq2]
  have fold (x : ℕ) (hx : x < d + d) : Nat.mod x d = if x < d then x else x - d := by
    split_ifs with h
    · exact nmod_lt_eq h
    · have e : x = (x - d) + d := by omega
      rw [show Nat.mod x d = Nat.mod ((x - d) + d) d by rw [← e], nadd_self_mod, nmod_lt_eq (by omega)]
  have hu' := fold (u + r) (by omega)
  have hv' := fold (v + r) (by omega)
  rw [h_ur] at hu'; rw [h_vr] at hv'
  split_ifs at hu' hv' <;> omega

structure Table2 (q : ℕ) (p : Bool) (d : ℕ) where
  coord : ℕ → ℕ → ℤ
  mult : ∀ r < d.totient, ∀ a < size q, ∀ b < size q,
    coord r (op q a b) =
      ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
        baseCoord d r (i + j) * coord i a * coord j b
  trace : ∀ c < size q, ∀ b < size q,
    entry2 (halfSize q) p d c b =
      ∑ j ∈ range d.totient, entry2 (halfSize q) p d c j * coord j b

def table2 {q d : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q) : Table2 q p d where
  coord := coord2 q p d
  mult := by
    have hsup := supported_half_dvd (good_half hq) hd
    have hm0 : 0 < halfSize q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hd0, hbm, _⟩ := baseMult_table hsup
    intro r hr a ha b hb
    let m := halfSize q
    have hdiv : op q a b / m = Nat.mod (a / m + b / m) 2 := by
      unfold op
      have h2 : Nat.mod (Nat.mod a m + Nat.mod b m) m < m := Nat.mod_lt _ hm0
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt h2, Nat.zero_add]
    have hmod : Nat.mod (op q a b) m = Nat.mod (Nat.mod a m + Nat.mod b m) m := by
      unfold op; dsimp only; rw [nmul_add_mod, nmod_mod]
    have hbc : baseCoord d r (Nat.mod a m + Nat.mod b m) = baseCoord d r (Nat.mod (Nat.mod a m) d + Nat.mod (Nat.mod b m) d) := by
      unfold baseCoord; rw [nadd_mod]
    have hbm_ab := hbm ⟨r, hr⟩ ⟨Nat.mod (Nat.mod a m) d, nmod_lt _ hd0⟩ ⟨Nat.mod (Nat.mod b m) d, nmod_lt _ hd0⟩
    dsimp only at hbm_ab
    have hbc_a (i : ℕ) : baseCoord d i (Nat.mod (Nat.mod a m) d) = baseCoord d i (Nat.mod a m) := by
      unfold baseCoord; rw [nmod_mod]
    have hbc_b (j : ℕ) : baseCoord d j (Nat.mod (Nat.mod b m) d) = baseCoord d j (Nat.mod b m) := by
      unfold baseCoord; rw [nmod_mod]
    simp_rw [hbc_a, hbc_b] at hbm_ab
    unfold coord2
    change signBit p (op q a b / m) * baseCoord d r (Nat.mod (op q a b) m) = _
    rw [hdiv, hmod, signBit_add, baseCoord_mod hd, hbc, hbm_ab]
    simp only [Finset.mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  trace := by
    have hsup := supported_half_dvd (good_half hq) hd
    have hm0 : 0 < halfSize q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨hd0, _, hbt⟩ := baseMult_table hsup
    intro c hc b hb
    let m := halfSize q
    have hdm : d ≤ m := Nat.le_of_dvd hm0 hd
    have hphim : d.totient ≤ m := (Nat.totient_le d).trans hdm
    have hbt_cb := hbt ⟨Nat.mod (Nat.mod c m) d, nmod_lt _ hd0⟩ ⟨Nat.mod (Nat.mod b m) d, nmod_lt _ hd0⟩
    dsimp only at hbt_cb
    have hbc_b (j : ℕ) : baseCoord d j (Nat.mod (Nat.mod b m) d) = baseCoord d j (Nat.mod b m) := by
      unfold baseCoord; rw [nmod_mod]
    simp_rw [hbc_b] at hbt_cb
    unfold entry2 coord2
    dsimp only
    rw [signBit_plain, entry_mod_dvd hd (nmod_lt c hm0) (nmod_lt b hm0), hbt_cb, mul_assoc, Finset.mul_sum, Finset.mul_sum]
    apply sum_congr rfl; intro j hj
    have hj_lt : j < m := (mem_range.mp hj).trans_le hphim
    have hj_d : j < d := (mem_range.mp hj).trans_le (Nat.totient_le d)
    have hj_div : j / m = 0 := Nat.div_eq_of_lt hj_lt
    have hj_mod : Nat.mod j m = j := nmod_lt_eq hj_lt
    have hj_mod_d : Nat.mod j d = j := nmod_lt_eq hj_d
    rw [hj_div, Nat.add_zero, hj_mod, entry_mod_dvd hd (nmod_lt c hm0) hj_lt, hj_mod_d]
    ring

noncomputable def signedPoly2 {q d : ℕ} {p : Bool} (A : Table2 q p d) (j k : ℕ) : ℤ[X] :=
  ∑ v : Tuple HistTile.bound k, C (A.coord j (cls q (product v))) * X ^ index (bin2 q) v

private theorem interchange2 {α β γ δ : Type*} {R : Type*} [AddCommMonoid R]
    (I : Finset α) (J : Finset β) (U : Finset γ) (V : Finset δ) (f : α → β → γ → δ → R) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ u ∈ U, ∑ v ∈ V, f i j u v) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ I, ∑ j ∈ J, f i j u v := by
  calc
    _ = ∑ i ∈ I, ∑ u ∈ U, ∑ v ∈ V, ∑ j ∈ J, f i j u v := by
      apply sum_congr rfl; intro i _; rw [sum_comm]; apply sum_congr rfl; intro u _; exact sum_comm
    _ = ∑ u ∈ U, ∑ i ∈ I, ∑ v ∈ V, ∑ j ∈ J, f i j u v := sum_comm
    _ = _ := sum_congr rfl (fun _ _ => sum_comm)

theorem signedPoly2_add {q d r : ℕ} {p : Bool} (hm : CompositeAP.Good q) (A : Table2 q p d)
    (hr : r < d.totient) (a b : ℕ) :
    signedPoly2 A r (a + b) = ∑ i ∈ range d.totient, ∑ j ∈ range d.totient,
      C (baseCoord d r (i + j)) * (signedPoly2 A i a * signedPoly2 A j b) := by
  classical
  unfold signedPoly2
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom HistTile.bound) a b)
    (fun t : Tuple HistTile.bound (a + b) => (C (A.coord r (cls q (product t))) * X ^ index (bin2 q) t : ℤ[X])),
    Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [interchange2 (range d.totient) (range d.totient) (univ : Finset (Tuple HistTile.bound a))
    (univ : Finset (Tuple HistTile.bound b)) (fun i j u v =>
      C (baseCoord d r (i + j)) * ((C (A.coord i (cls q (product u))) * X ^ index (bin2 q) u) *
        (C (A.coord j (cls q (product v))) * X ^ index (bin2 q) v) : ℤ[X]))]
  apply sum_congr rfl; intro u _
  apply sum_congr rfl; intro v _
  have hp : product (Fin.append u v) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  have hl : index (bin2 q) (Fin.append u v) = index (bin2 q) u + index (bin2 q) v := by
    simp only [index, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have hu := (cls_spec hm (product_unit hm u)).1
  have hv := (cls_spec hm (product_unit hm v)).1
  change C (A.coord r (cls q (product (Fin.append u v)))) * X ^ index (bin2 q) (Fin.append u v) = _
  rw [hp, hl, cls_mul hm (product_unit hm u) (product_unit hm v), A.mult r hr _ hu _ hv, pow_add]
  simp only [map_sum, map_mul, Finset.sum_mul]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

theorem signedPoly2_forward {q d : ℕ} {p : Bool} (hm : CompositeAP.Good q) (A : Table2 q p d) (j k : ℕ) :
    signedPoly2 A j k = ∑ c ∈ range (size q), C (A.coord j c) * (CP2 q k c).map (Nat.castRingHom ℤ) := by
  classical
  unfold signedPoly2 CP2 tuplePoly2
  simp only [Polynomial.map_sum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  rw [sum_eq_single (cls q (product v))]
  · simp
  · intro c _ unequal; simp [Ne.symm unequal]
  · intro h; exact (h (mem_range.mpr (cls_spec hm (product_unit hm v)).1)).elim

theorem trace_poly2 {q d c : ℕ} {p : Bool} (hm : CompositeAP.Good q) (A : Table2 q p d) (hc : c < size q) (k : ℕ) :
    (∑ j ∈ range d.totient, C (entry2 (halfSize q) p d c j) * signedPoly2 A j k) =
      ∑ b ∈ range (size q), C (entry2 (halfSize q) p d c b) * (CP2 q k b).map (Nat.castRingHom ℤ) := by
  simp only [signedPoly2_forward hm, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro b hb
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, A.trace c hc b (mem_range.mp hb)]

theorem diagonal2 {m c b : ℕ} (hm : HalfAllowed m) (hc : c < 2 * m) (hb : b < 2 * m) :
    (∑ d ∈ m.divisors, (entry2 m false d c b + entry2 m true d c b)) = if c = b then (2 * m : ℤ) else 0 := by
  have hm0 : 0 < m := by rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have hcm : c / m < 2 := Nat.div_lt_of_lt_mul (by omega : c < m * 2)
  have hbm : b / m < 2 := Nat.div_lt_of_lt_mul (by omega : b < m * 2)
  have hsign : signBit false (c / m + b / m) + signBit true (c / m + b / m) = if c / m = b / m then 2 else 0 := by
    unfold signBit
    interval_cases (c / m) <;> interval_cases (b / m) <;> decide
  have hfact : ∀ d ∈ m.divisors, entry2 m false d c b + entry2 m true d c b =
      (signBit false (c / m + b / m) + signBit true (c / m + b / m)) *
        RamanujanWeights.entry m d (Nat.mod c m) (Nat.mod b m) := by
    intro d _; unfold entry2; ring
  rw [sum_congr rfl hfact, ← Finset.mul_sum, hsign, halfDiag hm ⟨Nat.mod c m, nmod_lt c hm0⟩ ⟨Nat.mod b m, nmod_lt b hm0⟩]
  have ec : m * (c / m) + Nat.mod c m = c := Nat.div_add_mod c m
  have eb : m * (b / m) + Nat.mod b m = b := Nat.div_add_mod b m
  by_cases h1 : c / m = b / m
  · by_cases h2 : Nat.mod c m = Nat.mod b m
    · have heq : c = b := by rw [← ec, ← eb, h1, h2]
      simp only [h1, h2, heq, ite_true]
    · have hne : c ≠ b := fun h => h2 (by rw [h])
      simp only [h1, h2, hne, ite_true, ite_false, mul_zero]
  · have hne : c ≠ b := fun h => h1 (by rw [h])
    simp only [h1, hne, ite_false, zero_mul]

end CompositeAP.Cyclo2

-- ============================================================================
-- New IntegerMixer plans for d in {8, 12, 16} + choosePlan2 reusing plan1..6,10
-- ============================================================================
namespace CompositeAP.Plans2
open Finset PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.IntegerMixer PrimePowerAP.IntegerPlans
open CompositeAP.Cyclo2

private def readWeight (width data i : ℕ) := Nat.land (Nat.shiftRight data (width * i)) ((1 <<< width) - 1)

private def positive8 : ℕ → ℕ
  | 0 => 0x8e800025d00000e88221
  | 1 => 0xc00000456000041a0000
  | 2 => 0x111000172500029130000657
  | 3 => 0x186000074400003660000
  | _ => 0
private def negative8 : ℕ → ℕ
  | 0 => 0x55000064500008070000000
  | 1 => 0x69000098d00013fb00006cf
  | 2 => 0x1e480009e7000061c8000
  | 3 => 0xe100011fd0001b0300002df
  | _ => 0
private def up8 (r t : ℕ) := readWeight 14 (positive8 r) t
private def down8 (r t : ℕ) := readWeight 14 (negative8 r) t
set_option maxHeartbeats 0 in
private theorem basis8r0 : ∀ e : Fin 7,
    (weighted 7 (up8 0) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 0) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r1 : ∀ e : Fin 7,
    (weighted 7 (up8 1) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 1) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r2 : ∀ e : Fin 7,
    (weighted 7 (up8 2) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 2) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis8r3 : ∀ e : Fin 7,
    (weighted 7 (up8 3) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down8 3) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 8 3 e.val := by decide +kernel
def plan8 : IntegerMixer.Mixer (Nat.totient 8) where
  samples := 7
  den := 720
  positive := by decide
  H := baseCoord 8
  up := up8
  down := down8
  basis r hr e he := by
    change r < 4 at hr
    change e < 7 at he
    interval_cases r
    · exact basis8r0 ⟨e, he⟩
    · exact basis8r1 ⟨e, he⟩
    · exact basis8r2 ⟨e, he⟩
    · exact basis8r3 ⟨e, he⟩

private def positive12 : ℕ → ℕ
  | 0 => 0x90000026200000ea0220
  | 1 => 0xc00000456000041a0000
  | 2 => 0x1670001d7900031290000707
  | 3 => 0x19e000079e00003840000
  | _ => 0
private def negative12 : ℕ → ℕ
  | 0 => 0x56000065400008160000000
  | 1 => 0x69000098d00013fb00006cf
  | 2 => 0x2748000c4900007068000
  | 3 => 0xf000012fc0001c2000002f4
  | _ => 0
private def up12 (r t : ℕ) := readWeight 14 (positive12 r) t
private def down12 (r t : ℕ) := readWeight 14 (negative12 r) t
set_option maxHeartbeats 0 in
private theorem basis12r0 : ∀ e : Fin 7,
    (weighted 7 (up12 0) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 0) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r1 : ∀ e : Fin 7,
    (weighted 7 (up12 1) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 1) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r2 : ∀ e : Fin 7,
    (weighted 7 (up12 2) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 2) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis12r3 : ∀ e : Fin 7,
    (weighted 7 (up12 3) (fun t => t ^ e.val) : ℤ) - (weighted 7 (down12 3) (fun t => t ^ e.val) : ℤ) =
      (720 : ℤ) * baseCoord 12 3 e.val := by decide +kernel
def plan12 : IntegerMixer.Mixer (Nat.totient 12) where
  samples := 7
  den := 720
  positive := by decide
  H := baseCoord 12
  up := up12
  down := down12
  basis r hr e he := by
    change r < 4 at hr
    change e < 7 at he
    interval_cases r
    · exact basis12r0 ⟨e, he⟩
    · exact basis12r1 ⟨e, he⟩
    · exact basis12r2 ⟨e, he⟩
    · exact basis12r3 ⟨e, he⟩

private def positive16 : ℕ → ℕ
  | 0 => 0x7676976a000000000000000d657f3b5c0000000000000052fa5c65ce00000000000000a259a73968000000000000006dc522a726000000000000001789ba64fc0000000000000001167849e200143645a421
  | 1 => 0x15cd67d018000000000000029e0d2353d800000000000011994454a8e000000000000026ccd90a39b00000000000001fb2d6c009d8000000000000099c3c3febf8000000000000011c0e4743b0000000000000
  | 2 => 0x49c3f9fd700000000000001e7a2a7c9230000000000001902f77e6d2b0000000000005d0cd69ae0770000000000007a6a23957c550000000000003b8df7d0fad900000000000009ed26540be9000000000000005b4e33e64d
  | 3 => 0x5cfdc554e00000000000000b0c66b1c0b0000000000000492efc3d5df00000000000009d9a6f0ac0600000000000007b6ec39d334000000000000021eacbdcfff0000000000000027e761558f0000000000000
  | 4 => 0x4bacb377500000000000001eec760d94500000000000018fe150ce6a90000000000005ae40d87032900000000000073363508d75f00000000000034309ffdf8af000000000000073ca47b2ec30000000000000025302636a3
  | 5 => 0x2299c585f8000000000000040c241187d80000000000001a39f1a554c000000000000036a0ae6b75300000000000002873a4886bf800000000000009f46a87e278000000000000009162a199d0000000000000
  | 6 => 0xc6d92201000000000000004ffb59a34900000000000003f4581ed3150000000000000df2f06c356d00000000000010e0421622a30000000000000711fff8935b00000000000000d9696aca8700000000000000035adcd1af
  | 7 => 0x2b98ea2f0000000000000004fe498e96000000000000001f7189af69000000000000003ee3b08a54000000000000002bd0c2d4710000000000000009ca3e147600000000000000007a71c0970000000000000
  | _ => 0
private def negative16 : ℕ → ℕ
  | 0 => 0x80c7e3900000000000000032b756b89000000000000002709145b3d0000000000000084bb696c1d00000000000000989fd897ab000000000000003b7823dc3b00000000000000066f5d1f1f000000000000000000000000
  | 1 => 0x1722a702b000000000000009989d9e59b00000000000007eb1ff050070000000000001db3abcab767000000000000279d8b20d12100000000000013d0eb9ca851000000000000039add0f3b6d0000000000000041fda52ded
  | 2 => 0x4563d148d6000000000000084ac8282dec0000000000003762b3b6b8ba00000000000078d75e7c35a800000000000060dfbfcd05ea0000000000001c12ce3475ac000000000000027fd0c13f46000000000000
  | 3 => 0x631484e2d000000000000028bc37b9705000000000000213361be82310000000000007a40308675190000000000009e1b5e8982270000000000004a5db447a20f0000000000000b43d30f68bb000000000000004868655693
  | 4 => 0x46d30f2f52000000000000085ae994d97c00000000000036c90c074bf60000000000007428bb5c44e80000000000005890542d2ade000000000000170336be085c00000000000001773f75631a000000000000
  | 5 => 0x251867ff100000000000000f0c72f0c390000000000000c0ab80979450000000000002b2af8577cdd0000000000003580ef345873000000000000174e295b6aab00000000000002fdbc8d1e97000000000000000d31665bff
  | 6 => 0xb8bd5316200000000000001565f681db4000000000000088cb56d1f7e0000000000001176831e8d580000000000000c8b55fd673e00000000000002ef46564eb4000000000000002750f76e22000000000000
  | 7 => 0x2f24d5b10000000000000012c6c3132900000000000000ea9821b505000000000000032cfd7c6f4d00000000000003bf19b442330000000000000183125dd47b000000000000002bf189df5700000000000000009fd3bccf
  | _ => 0
private def up16 (r t : ℕ) := readWeight 48 (positive16 r) t
private def down16 (r t : ℕ) := readWeight 48 (negative16 r) t
set_option maxHeartbeats 0 in
private theorem basis16r0 : ∀ e : Fin 15,
    (weighted 15 (up16 0) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 0) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 0 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r1 : ∀ e : Fin 15,
    (weighted 15 (up16 1) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 1) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 1 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r2 : ∀ e : Fin 15,
    (weighted 15 (up16 2) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 2) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 2 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r3 : ∀ e : Fin 15,
    (weighted 15 (up16 3) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 3) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 3 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r4 : ∀ e : Fin 15,
    (weighted 15 (up16 4) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 4) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 4 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r5 : ∀ e : Fin 15,
    (weighted 15 (up16 5) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 5) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 5 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r6 : ∀ e : Fin 15,
    (weighted 15 (up16 6) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 6) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 6 e.val := by decide +kernel
set_option maxHeartbeats 0 in
private theorem basis16r7 : ∀ e : Fin 15,
    (weighted 15 (up16 7) (fun t => t ^ e.val) : ℤ) - (weighted 15 (down16 7) (fun t => t ^ e.val) : ℤ) =
      (87178291200 : ℤ) * baseCoord 16 7 e.val := by decide +kernel
def plan16 : IntegerMixer.Mixer (Nat.totient 16) where
  samples := 15
  den := 87178291200
  positive := by decide
  H := baseCoord 16
  up := up16
  down := down16
  basis r hr e he := by
    change r < 8 at hr
    change e < 15 at he
    interval_cases r
    · exact basis16r0 ⟨e, he⟩
    · exact basis16r1 ⟨e, he⟩
    · exact basis16r2 ⟨e, he⟩
    · exact basis16r3 ⟨e, he⟩
    · exact basis16r4 ⟨e, he⟩
    · exact basis16r5 ⟨e, he⟩
    · exact basis16r6 ⟨e, he⟩
    · exact basis16r7 ⟨e, he⟩

def choosePlan2 (d : ℕ) (hd : Supported2 d) : {M : IntegerMixer.Mixer d.totient // M.H = baseCoord d} := by
  by_cases h1 : d = 1; · subst h1; exact ⟨plan1, rfl⟩
  by_cases h2 : d = 2; · subst h2; exact ⟨plan2, rfl⟩
  by_cases h3 : d = 3; · subst h3; exact ⟨plan3, rfl⟩
  by_cases h4 : d = 4; · subst h4; exact ⟨plan4, rfl⟩
  by_cases h5 : d = 5; · subst h5; exact ⟨plan5, rfl⟩
  by_cases h6 : d = 6; · subst h6; exact ⟨plan6, rfl⟩
  by_cases h8 : d = 8; · subst h8; exact ⟨plan8, rfl⟩
  by_cases h10 : d = 10; · subst h10; exact ⟨plan10, rfl⟩
  by_cases h12 : d = 12; · subst h12; exact ⟨plan12, rfl⟩
  by_cases h16 : d = 16; · subst h16; exact ⟨plan16, rfl⟩
  exact False.elim (by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction)

noncomputable def planOf {q d : ℕ} (hq : CompositeAP.Good q) (hd : d ∣ Group2.halfSize q) :
    IntegerMixer.Mixer d.totient :=
  (choosePlan2 d (supported_half_dvd (good_half hq) hd)).val

theorem planOf_H {q d : ℕ} (hq : CompositeAP.Good q) (hd : d ∣ Group2.halfSize q) :
    (planOf hq hd).H = baseCoord d :=
  (choosePlan2 d (supported_half_dvd (good_half hq) hd)).property

end CompositeAP.Plans2

-- ============================================================================
-- FactorCyclo2: Cyclotomic factor layers + full C2 x Cm reconstruction
-- ============================================================================
namespace CompositeAP.FactorCyclo2
open Finset Polynomial PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.Packing
open PrimePowerAP.FactorBasis PrimePowerAP.FactorMachine PrimePowerAP.FactorMixer
open CompositeAP.Group2 CompositeAP.PackedPower2 CompositeAP.ScalarLayers2 CompositeAP.ClassProduct2
open CompositeAP.Cyclo2 CompositeAP.Plans2

def bits2 (q k : ℕ) := CompositeAP.width q * CompositeAP.span q k
def period2 (q k : ℕ) := FactorMixer.modulus (Group2.size q) (bits2 q k)
noncomputable def evaluation2 {q d : ℕ} {p : Bool} (A : Table2 q p d) (k r : ℕ) : ℤ :=
  (signedPoly2 A r k).eval ((2 ^ (CompositeAP.width q) : ℕ) : ℤ)

structure Layer2 {q d : ℕ} {p : Bool} (A : Table2 q p d) (k : ℕ) where
  data : Fin d.totient → ℕ
  valid : ∀ r, (data r : ℤ) ≡ evaluation2 A k r.val [ZMOD (period2 q k : ℤ)]

theorem size_pos {q : ℕ} (hq : CompositeAP.Good q) : 0 < Group2.size q := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem period2_pos {q : ℕ} (hq : CompositeAP.Good q) (k : ℕ) : 0 < period2 q k :=
  Nat.mul_pos (size_pos hq) (Nat.two_pow_pos _)

noncomputable def initialWord2 {q d : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) (r : ℕ) :=
  let A := table2 hq p hd
  let pos := IntegerMixer.sumWords (fun c => (A.coord r c).toNat) first.data (Group2.size q) 0
  let neg := IntegerMixer.sumWords (fun c => (-(A.coord r c)).toNat) first.data (Group2.size q) 0
  FactorMixer.normalized (FactorMachine.period (Group2.size q) (bits2 q 1)) ((pos : ℤ) - (neg : ℤ))

theorem initialWord2_eq {q d : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) (r : ℕ) :
    initialWord2 hq p hd first r = FactorMixer.normalized (period2 q 1) (evaluation2 (table2 hq p hd) 1 r) := by
  let z := (2 ^ (CompositeAP.width q) : ℕ)
  have base (c : ℕ) (hc : c < Group2.size q) :
      (first.data c : ℤ) = ((CP2 q 1 c).map (Nat.castRingHom ℤ)).eval (z : ℤ) := by
    rw [first_exact2 hq first hc]
    change (Nat.castRingHom ℤ) ((CP2 q 1 c).eval z) = ((CP2 q 1 c).map (Nat.castRingHom ℤ)).eval ((Nat.castRingHom ℤ) z)
    exact (Polynomial.eval_map_apply (p := CP2 q 1 c) (f := Nat.castRingHom ℤ) z).symm
  unfold initialWord2
  rw [show FactorMachine.period (Group2.size q) (bits2 q 1) = period2 q 1 by
    simp only [FactorMachine.period, Nat.one_shiftLeft, period2, FactorMixer.modulus]]
  apply congrArg (FactorMixer.normalized (period2 q 1))
  rw [IntegerMixer.sumWords_eq, IntegerMixer.sumWords_eq, Nat.add_zero, Nat.add_zero, evaluation2, signedPoly2_forward hq]
  simp only [ClassProduct.weighted, Nat.cast_sum, Nat.cast_mul, ← sum_sub_distrib, eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply sum_congr rfl; intro c hc
  rw [← sub_mul, base c (mem_range.mp hc)]
  have signed (x : ℤ) : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by omega
  rw [signed]

noncomputable def initialCached2 {q d : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) (x : Fin d.totient → ℕ) (hx : ∀ r, x r = initialWord2 hq p hd first r.val) :
    Layer2 (table2 hq p hd) 1 where
  data := x
  valid r := by
    rw [hx, initialWord2_eq]
    exact FactorMixer.normalized_congr (period2_pos hq 1) _

noncomputable def point2 {q d a b : ℕ} {p : Bool} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q)
    (u : Layer2 (table2 hq p hd) a) (v : Layer2 (table2 hq p hd) b) (sq : Bool) (t : ℕ) :=
  FactorMachine.point (IntegerMachineProof.erase (planOf hq hd)) (Group2.size q) (bits2 q (a + b)) sq
    (FactorBasis.extend u.data) (FactorBasis.extend v.data) t

noncomputable def output2 {q d : ℕ} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q) (k r : ℕ) (samples : ℕ → ℕ) :=
  FactorMachine.output (IntegerMachineProof.erase (planOf hq hd)) (Group2.size q) (bits2 q k) r samples

private theorem reduced_valid2 {q d a k : ℕ} {p : Bool} {A : Table2 q p d} (x : Layer2 A a) (ha : a ≤ k)
    (j : ℕ) (hj : j < d.totient) :
    (FactorBasis.extend x.data j : ℤ) ≡ evaluation2 A a j [ZMOD (period2 q k : ℤ)] := by
  have small : bits2 q k ≤ bits2 q a := Nat.mul_le_mul_left (CompositeAP.width q) (span2_le ha)
  have div : period2 q k ∣ period2 q a := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  rw [FactorBasis.extend, dite_eq_left hj]
  exact (x.valid ⟨j, hj⟩).of_dvd (by exact_mod_cast div)

theorem eval2_add {q d r : ℕ} {p : Bool} (hq : CompositeAP.Good q) (A : Table2 q p d) (hr : r < d.totient) (a b : ℕ) :
    IntegerMixer.coordinate d.totient (baseCoord d) r (evaluation2 A a) (evaluation2 A b) = evaluation2 A (a + b) r := by
  unfold IntegerMixer.coordinate evaluation2
  rw [signedPoly2_add hq A hr a b]
  simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

noncomputable def fromSamples2 {q d a b : ℕ} {p : Bool} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q)
    (u : Layer2 (table2 hq p hd) a) (v : Layer2 (table2 hq p hd) b) (sq : Bool)
    (same : sq = true → u.data = v.data) (samples : ℕ → ℕ)
    (hs : ∀ t < (planOf hq hd).samples, samples t = point2 hq hd u v sq t)
    (out : Fin d.totient → ℕ) (ho : ∀ r, out r = output2 hq hd (a + b) r.val samples) :
    Layer2 (table2 hq p hd) (a + b) where
  data := out
  valid r := by
    let A := table2 hq p hd
    let M := planOf hq hd
    have e := FactorMixer.output_eq M (size_pos hq) (bits2 q (a + b)) r.isLt
      (FactorBasis.extend u.data) (FactorBasis.extend v.data) (sq := sq)
      (fun h => congrArg FactorBasis.extend (same h)) samples hs
    rw [ho]
    change (FactorMachine.output (IntegerMachineProof.erase M) (Group2.size q) (bits2 q (a + b)) r.val samples : ℤ) ≡ _ [ZMOD _]
    rw [e]
    apply (FactorMixer.normalized_congr (period2_pos hq (a + b)) _).trans
    rw [← eval2_add hq A r.isLt a b, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (reduced_valid2 u (by omega)) (reduced_valid2 v (by omega))

private theorem im_residue_eq (bits d x : ℕ) :
    IntegerMachine.residue bits d x = Nat.mod x (d * 2 ^ bits) :=
  ClassProduct.residueWord_eq bits d x

private theorem point2_bound {h : ℕ} (P : IntegerMachine.Program h) (m bits : ℕ) (hm : 0 < m) (hd : 0 < P.den)
    (sq : Bool) (f g : ℕ → ℕ) (t : ℕ) :
    FactorMachine.point P m bits sq f g t < (P.den * m) * 2 ^ bits := by
  rw [FactorMachine.point_spec]
  change IntegerMachine.residue bits (P.den * m) _ < _
  rw [im_residue_eq]
  exact Nat.mod_lt _ (Nat.mul_pos (Nat.mul_pos hd hm) (Nat.two_pow_pos _))

private theorem unit_output2 {h : ℕ} (P : IntegerMachine.Program h) (r m bits : ℕ) (data : ℕ → ℕ)
    (hs : P.samples = 1) (hd : P.den = 1) (up : P.up r 0 = 1) (down : P.down r 0 = 0)
    (small : data 0 < m * 2 ^ bits) : FactorMachine.output P m bits r data = data 0 := by
  have mone (x : ℕ) : Nat.mul 1 x = x := Nat.one_mul x
  have mzero (x : ℕ) : Nat.mul 0 x = 0 := Nat.zero_mul x
  have azero (x : ℕ) : Nat.add 0 x = x := Nat.zero_add x
  have szero (x : ℕ) : Nat.sub x 0 = x := Nat.sub_zero x
  have rzero (x : ℕ) : Nat.mod 0 x = 0 := Nat.zero_mod x
  have rsmall : Nat.mod (data 0) (m * 2 ^ bits) = data 0 := Nat.mod_eq_of_lt small
  simp only [FactorMachine.output, IntegerMachine.force_eq, hs, hd, IntegerMachine.dot,
    up, down, mone, mzero, azero, im_residue_eq, rsmall, rzero, Nat.zero_le, ite_true, szero, Nat.div_one]

private theorem unit_plan2 {q d : ℕ} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q) (low : d = 1 ∨ d = 2) :
    let M := IntegerMachineProof.erase (planOf hq hd)
    M.samples = 1 ∧ M.den = 1 ∧ ∀ r : Fin d.totient, M.up r.val 0 = 1 ∧ M.down r.val 0 = 0 := by
  rcases low with rfl | rfl
  · have hp : planOf hq hd = IntegerPlans.plan1 := by unfold planOf choosePlan2; simp; rfl
    dsimp only; rw [hp]
    refine ⟨by decide, by decide, fun r => ?_⟩
    have h0 : r.val = 0 := by have := r.isLt; change r.val < 1 at this; omega
    rw [h0]; exact ⟨by decide, by decide⟩
  · have hp : planOf hq hd = IntegerPlans.plan2 := by unfold planOf choosePlan2; simp
    dsimp only; rw [hp]
    refine ⟨by decide, by decide, fun r => ?_⟩
    have h0 : r.val = 0 := by have := r.isLt; change r.val < 1 at this; omega
    rw [h0]; exact ⟨by decide, by decide⟩

noncomputable def fromUnitSample2 {q d a b : ℕ} {p : Bool} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q)
    (low : d = 1 ∨ d = 2) (u : Layer2 (table2 hq p hd) a) (v : Layer2 (table2 hq p hd) b) (sq : Bool)
    (same : sq = true → u.data = v.data) (val : ℕ) (checked : val = point2 hq hd u v sq 0) :
    Layer2 (table2 hq p hd) (a + b) := by
  let M := IntegerMachineProof.erase (planOf hq hd)
  obtain ⟨hs, hden, weights⟩ := unit_plan2 hq hd low
  have hm := size_pos hq
  have small : val < Group2.size q * 2 ^ (bits2 q (a + b)) := by
    rw [checked]; unfold point2
    have e := point2_bound M (Group2.size q) (bits2 q (a + b)) hm (by rw [show M.den = 1 from hden]; decide) sq
      (FactorBasis.extend u.data) (FactorBasis.extend v.data) 0
    rw [show M.den = 1 from hden, Nat.one_mul] at e; exact e
  refine fromSamples2 hq hd u v sq same (fun _ => val) ?_ (fun _ => val) ?_
  · intro t ht; have bound : t < 1 := ht.trans_le hs.le; rw [show t = 0 by omega]; exact checked
  · intro r; exact (unit_output2 M r.val (Group2.size q) (bits2 q (a + b)) (fun _ => val) hs hden
      (weights r).1 (weights r).2 small).symm

def packFinAux (s : ℕ) {h : ℕ} (f : Fin h → ℕ) : (k : ℕ) → k ≤ h → ℕ
  | 0, _ => 0
  | k + 1, hk => packFinAux s f k (by omega) + (f ⟨k, hk⟩ <<< (s * k))

def packFin (s : ℕ) {h : ℕ} (f : Fin h → ℕ) : ℕ := packFinAux s f h (le_refl h)
def unpackFin (s r w : ℕ) : ℕ := (w >>> (s * r)) &&& ((1 <<< s) - 1)

theorem packFinAux_eq (s : ℕ) {h : ℕ} (f : Fin h → ℕ) (k : ℕ) (hk : k ≤ h) :
    packFinAux s f k hk = packed s k (fun i => if hi : i < h then f ⟨i, hi⟩ else 0) := by
  induction k with
  | zero => simp [packFinAux, packed, word]
  | succ k ih =>
    rw [packFinAux, ih (by omega)]
    simp only [packed, word, Finset.sum_range_succ, dite_eq_left (by omega : k < h), Nat.shiftLeft_eq, pow_mul]

theorem unpackFin_packFin {s h : ℕ} (f : Fin h → ℕ)
    (hfit : ∀ r : Fin h, f r < 2 ^ s) (r : Fin h) :
    unpackFin s r.val (packFin s f) = f r := by
  rw [packFin, packFinAux_eq]
  have hf : ∀ i < h, (if hi : i < h then f ⟨i, hi⟩ else 0) < 2 ^ s := by
    intro i hi; simp only [dite_eq_left hi]; exact hfit ⟨i, hi⟩
  have h1 := Packing.lane_word s h _ hf r.isLt
  simp only [dite_eq_left r.isLt] at h1
  unfold unpackFin
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  exact h1

noncomputable def packedInitial2 {q d : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) : ℕ :=
  packFin (bits2 q 1 + 6) (fun r : Fin d.totient => initialWord2 hq p hd first r.val)

noncomputable def fromPackedInitial2 {q d : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) (val : ℕ) (checked : val = packedInitial2 hq p hd first) :
    Layer2 (table2 hq p hd) 1 where
  data r := unpackFin (bits2 q 1 + 6) r.val val
  valid r := by
    have hsz6 : Group2.size q < 2 ^ 6 := by
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period2 q 1 < 2 ^ (bits2 q 1 + 6) := by
      unfold period2 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits2 q 1)]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hfit (j : Fin d.totient) : initialWord2 hq p hd first j.val < 2 ^ (bits2 q 1 + 6) := by
      rw [initialWord2_eq]
      exact (FactorMixer.normalized_lt (period2_pos hq 1) _).trans hper
    rw [checked, packedInitial2, unpackFin_packFin _ hfit r, initialWord2_eq]
    exact FactorMixer.normalized_congr (period2_pos hq 1) _

noncomputable def packedOutputs2 {q d a b : ℕ} {p : Bool} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q)
    (u : Layer2 (table2 hq p hd) a) (v : Layer2 (table2 hq p hd) b) (sq : Bool) : ℕ :=
  FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group2.size q) (bits2 q (a + b)) sq
    (FactorBasis.extend u.data) (FactorBasis.extend v.data) (packFin (bits2 q (a + b) + 6))

noncomputable def fromPacked2 {q d a b : ℕ} {p : Bool} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q)
    (u : Layer2 (table2 hq p hd) a) (v : Layer2 (table2 hq p hd) b) (sq : Bool)
    (same : sq = true → u.data = v.data)
    (val : ℕ) (checked : val = packedOutputs2 hq hd u v sq) :
    Layer2 (table2 hq p hd) (a + b) where
  data r := unpackFin (bits2 q (a + b) + 6) r.val val
  valid r := by
    let A := table2 hq p hd
    let M := planOf hq hd
    have hsz6 : Group2.size q < 2 ^ 6 := by
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period2 q (a + b) < 2 ^ (bits2 q (a + b) + 6) := by
      unfold period2 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits2 q (a + b))]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits2 q (a + b))
      (FactorBasis.extend u.data) (FactorBasis.extend v.data) (sq := sq)
      (fun h => congrArg FactorBasis.extend (same h)) (packFin (bits2 q (a + b) + 6))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group2.size q) (bits2 q (a + b)))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (FactorBasis.extend u.data i : ℤ))
            (fun i => (FactorBasis.extend v.data i : ℤ))) < 2 ^ (bits2 q (a + b) + 6) :=
      (FactorMixer.normalized_lt (period2_pos hq (a + b)) _).trans hper
    rw [checked, packedOutputs2, hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period2_pos hq (a + b)) _).trans
    rw [← eval2_add hq A r.isLt a b, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (reduced_valid2 u (by omega)) (reduced_valid2 v (by omega))

private theorem collect_read {f : ℕ → ℕ} {h : ℕ} {α : Type} (next : (ℕ → ℕ) → α) :
    IntegerMachine.collect f (fun xs => next (IntegerMachine.read xs)) h [] =
      next (fun i => if i < h then f i else 0) := by
  have hcoll (k : ℕ) (acc : List ℕ) :
      IntegerMachine.collect f (fun xs => next (IntegerMachine.read xs)) k acc =
        next (IntegerMachine.read ((List.range k).map f ++ acc)) := by
    induction k generalizing acc with
    | zero => rfl
    | succ k ih =>
      rw [IntegerMachine.collect, IntegerMachine.force_eq, ih]
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append]
  rw [hcoll, List.append_nil]
  congr 1; funext i
  unfold IntegerMachine.read
  by_cases hi : i < h
  · simp [hi]
  · rw [List.getElem?_eq_none (by simp; omega)]; simp [hi]

private theorem init_valid2 {q d k : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) (hk : 1 ≤ k) (j : ℕ) (hj : j < d.totient) :
    ((if j < d.totient then initialWord2 hq p hd first j else 0 : ℕ) : ℤ) ≡
      evaluation2 (table2 hq p hd) 1 j [ZMOD (period2 q k : ℤ)] := by
  have small : bits2 q k ≤ bits2 q 1 := Nat.mul_le_mul_left (CompositeAP.width q) (span2_le hk)
  have div : period2 q k ∣ period2 q 1 := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  rw [ite_eq_left hj, initialWord2_eq]
  exact (FactorMixer.normalized_congr (period2_pos hq 1) _).of_dvd (by exact_mod_cast div)

noncomputable def packedOutputsFrom1 {q d : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) : ℕ :=
  IntegerMachine.collect (initialWord2 hq p hd first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group2.size q) (bits2 q 2) true
      (IntegerMachine.read xs) (IntegerMachine.read xs) (packFin (bits2 q 2 + 6))) d.totient []

noncomputable def fromPackedFrom1 {q d : ℕ} (hq : CompositeAP.Good q) (p : Bool) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) (val : ℕ) (checked : val = packedOutputsFrom1 hq p hd first) :
    Layer2 (table2 hq p hd) 2 where
  data r := unpackFin (bits2 q 2 + 6) r.val val
  valid r := by
    let A := table2 hq p hd
    let M := planOf hq hd
    let g : ℕ → ℕ := fun i => if i < d.totient then initialWord2 hq p hd first i else 0
    have hsz6 : Group2.size q < 2 ^ 6 := by
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period2 q 2 < 2 ^ (bits2 q 2 + 6) := by
      unfold period2 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits2 q 2)]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits2 q 2) g g (sq := true)
      (fun _ => rfl) (packFin (bits2 q 2 + 6))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group2.size q) (bits2 q 2))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (g i : ℤ)) (fun i => (g i : ℤ))) <
            2 ^ (bits2 q 2 + 6) :=
      (FactorMixer.normalized_lt (period2_pos hq 2) _).trans hper
    rw [checked, packedOutputsFrom1,
      collect_read (next := fun f => FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group2.size q) (bits2 q 2) true f f (packFin (bits2 q 2 + 6))),
      hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period2_pos hq 2) _).trans
    rw [show (2 : ℕ) = 1 + 1 by rfl, ← eval2_add hq A r.isLt 1 1, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (init_valid2 hq p hd first (by decide)) (init_valid2 hq p hd first (by decide))

noncomputable def packedOutputs1With {q d b : ℕ} {p : Bool} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) (v : Layer2 (table2 hq p hd) b) : ℕ :=
  IntegerMachine.collect (initialWord2 hq p hd first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group2.size q) (bits2 q (1 + b)) false
      (IntegerMachine.read xs) (FactorBasis.extend v.data) (packFin (bits2 q (1 + b) + 6))) d.totient []

noncomputable def fromPacked1With {q d b : ℕ} {p : Bool} (hq : CompositeAP.Good q) (hd : d ∣ halfSize q)
    (first : Rows2 q 1) (v : Layer2 (table2 hq p hd) b)
    (val : ℕ) (checked : val = packedOutputs1With hq hd first v) :
    Layer2 (table2 hq p hd) (1 + b) where
  data r := unpackFin (bits2 q (1 + b) + 6) r.val val
  valid r := by
    let A := table2 hq p hd
    let M := planOf hq hd
    let g : ℕ → ℕ := fun i => if i < d.totient then initialWord2 hq p hd first i else 0
    have hsz6 : Group2.size q < 2 ^ 6 := by
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period2 q (1 + b) < 2 ^ (bits2 q (1 + b) + 6) := by
      unfold period2 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits2 q (1 + b))]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (size_pos hq) (bits2 q (1 + b)) g (FactorBasis.extend v.data) (sq := false)
      (fun h => Bool.noConfusion h) (packFin (bits2 q (1 + b) + 6))
    have hfit (j : Fin d.totient) :
        FactorMixer.normalized (FactorMixer.modulus (Group2.size q) (bits2 q (1 + b)))
          (IntegerMixer.coordinate d.totient M.H j.val (fun i => (g i : ℤ))
            (fun i => (FactorBasis.extend v.data i : ℤ))) < 2 ^ (bits2 q (1 + b) + 6) :=
      (FactorMixer.normalized_lt (period2_pos hq (1 + b)) _).trans hper
    rw [checked, packedOutputs1With,
      collect_read (next := fun f => FactorMachine.run (IntegerMachineProof.erase (planOf hq hd)) (Group2.size q) (bits2 q (1 + b)) false f (FactorBasis.extend v.data) (packFin (bits2 q (1 + b) + 6))),
      hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period2_pos hq (1 + b)) _).trans
    rw [← eval2_add hq A r.isLt 1 b, planOf_H hq hd]
    exact IntegerMixer.coordinate_congr _ _ (init_valid2 hq p hd first (by omega)) (reduced_valid2 v (by omega))

def tagOf (p : Bool) (d : ℕ) : ℕ := 2 * d + if p then 1 else 0

noncomputable def combinedData2 {q k : ℕ} (hq : CompositeAP.Good q)
    (layers : ∀ (p : Bool) (d : ℕ), (hd : d ∣ halfSize q) → Layer2 (table2 hq p hd) k)
    (tag j : ℕ) :=
  let d := tag / 2
  let p := decide (Nat.mod tag 2 = 1)
  if hd : d ∣ halfSize q then FactorBasis.extend (layers p d hd).data j else 0

end CompositeAP.FactorCyclo2

-- ============================================================================
-- TraceTables2 & TraceIdentities2 (C2 x Cm reconstruction)
-- ============================================================================
namespace CompositeAP.TraceTables2

def positive2 : ℕ → ℕ → List ℕ
  | 4, 0 => [513,769,1025,1281,2050,2306]
  | 4, 1 => [513,769,2066,2322]
  | 4, 2 => [513,769,1025,1281]
  | 4, 3 => [513,769]
  | 4, 4 => [513,1025,2050]
  | 4, 5 => [513,1281,2066]
  | 4, 6 => [513,1025,2306]
  | 4, 7 => [513,1281,2322]
  | 6, 0 => [513,769,1025,1281,1538,1794,3074,3089,3330,3345]
  | 6, 1 => [513,769,1554,1810,3073,3090,3329,3346]
  | 6, 2 => [513,769,1025,1281,3089,3345]
  | 6, 3 => [513,769,1538,1794]
  | 6, 4 => [513,769,1025,1281,1554,1810]
  | 6, 5 => [513,769,3073,3329]
  | 6, 6 => [513,1025,1538,1809,3074,3089]
  | 6, 7 => [513,1281,1554,1793,3073,3090]
  | 6, 8 => [513,1025,1793,1809,3089,3329]
  | 6, 9 => [513,1281,1538,1809,3330,3345]
  | 6, 10 => [513,1025,1554,1793,3329,3346]
  | 6, 11 => [513,1281,1793,1809,3073,3345]
  | 10, 0 => [513,769,1025,1281,2564,2820,5124,5137,5169,5380,5393,5425]
  | 10, 1 => [513,769,2580,2836,5121,5140,5153,5377,5396,5409]
  | 10, 2 => [513,769,1025,1281,2596,2852,5137,5156,5169,5393,5412,5425]
  | 10, 3 => [513,769,2612,2868,5121,5153,5172,5377,5409,5428]
  | 10, 4 => [513,769,1025,1281,5137,5169,5393,5425]
  | 10, 5 => [513,769,2564,2820,5153,5409]
  | 10, 6 => [513,769,1025,1281,2580,2836,5169,5425]
  | 10, 7 => [513,769,2596,2852,5121,5377]
  | 10, 8 => [513,769,1025,1281,2612,2868,5137,5393]
  | 10, 9 => [513,769,5121,5153,5377,5409]
  | 10, 10 => [513,1025,2564,2833,2849,2865,5124,5137,5169,5409]
  | 10, 11 => [513,1281,2580,2817,2849,2865,5121,5140,5153,5425]
  | 10, 12 => [513,1025,2596,2817,2833,2865,5137,5156,5169,5377]
  | 10, 13 => [513,1281,2612,2817,2833,2849,5121,5153,5172,5393]
  | 10, 14 => [513,1025,2817,2833,2849,2865,5137,5169,5377,5409]
  | 10, 15 => [513,1281,2564,2833,2849,2865,5153,5380,5393,5425]
  | 10, 16 => [513,1025,2580,2817,2849,2865,5169,5377,5396,5409]
  | 10, 17 => [513,1281,2596,2817,2833,2865,5121,5393,5412,5425]
  | 10, 18 => [513,1025,2612,2817,2833,2849,5137,5377,5409,5428]
  | 10, 19 => [513,1281,2817,2833,2849,2865,5121,5153,5393,5425]
  | 12, 0 => [513,769,1025,1281,1538,1794,2050,2306,3074,3089,3330,3345,6148,6178,6404,6434]
  | 12, 1 => [513,769,1554,1810,2066,2322,3073,3090,3329,3346,6164,6194,6420,6450]
  | 12, 2 => [513,769,1025,1281,3089,3345,6146,6180,6402,6436]
  | 12, 3 => [513,769,1538,1794,6162,6196,6418,6452]
  | 12, 4 => [513,769,1025,1281,1554,1810,2050,2306,6178,6434]
  | 12, 5 => [513,769,2066,2322,3073,3329,6194,6450]
  | 12, 6 => [513,769,1025,1281,1538,1794,3074,3089,3330,3345]
  | 12, 7 => [513,769,1554,1810,3073,3090,3329,3346]
  | 12, 8 => [513,769,1025,1281,2050,2306,3089,3345]
  | 12, 9 => [513,769,1538,1794,2066,2322]
  | 12, 10 => [513,769,1025,1281,1554,1810,6146,6402]
  | 12, 11 => [513,769,3073,3329,6162,6418]
  | 12, 12 => [513,1025,1538,1809,2050,3074,3089,6148,6178]
  | 12, 13 => [513,1281,1554,1793,2066,3073,3090,6164,6194]
  | 12, 14 => [513,1025,1793,1809,2306,3089,3329,6146,6180]
  | 12, 15 => [513,1281,1538,1809,2322,3330,3345,6162,6196]
  | 12, 16 => [513,1025,1554,1793,2050,3329,3346,6178,6402]
  | 12, 17 => [513,1281,1793,1809,2066,3073,3345,6194,6418]
  | 12, 18 => [513,1025,1538,1809,2306,3074,3089,6404,6434]
  | 12, 19 => [513,1281,1554,1793,2322,3073,3090,6420,6450]
  | 12, 20 => [513,1025,1793,1809,2050,3089,3329,6402,6436]
  | 12, 21 => [513,1281,1538,1809,2066,3330,3345,6418,6452]
  | 12, 22 => [513,1025,1554,1793,2306,3329,3346,6146,6434]
  | 12, 23 => [513,1281,1793,1809,2322,3073,3345,6162,6450]
  | 16, 0 => [513,769,1025,1281,2050,2306,4100,4356,8200,8456]
  | 16, 1 => [513,769,2066,2322,4116,4372,8216,8472]
  | 16, 2 => [513,769,1025,1281,4132,4388,8232,8488]
  | 16, 3 => [513,769,4148,4404,8248,8504]
  | 16, 4 => [513,769,1025,1281,2050,2306,8264,8520]
  | 16, 5 => [513,769,2066,2322,8280,8536]
  | 16, 6 => [513,769,1025,1281,8296,8552]
  | 16, 7 => [513,769,8312,8568]
  | 16, 8 => [513,769,1025,1281,2050,2306,4100,4356]
  | 16, 9 => [513,769,2066,2322,4116,4372]
  | 16, 10 => [513,769,1025,1281,4132,4388]
  | 16, 11 => [513,769,4148,4404]
  | 16, 12 => [513,769,1025,1281,2050,2306]
  | 16, 13 => [513,769,2066,2322]
  | 16, 14 => [513,769,1025,1281]
  | 16, 15 => [513,769]
  | 16, 16 => [513,1025,2050,4100,8200]
  | 16, 17 => [513,1281,2066,4116,8216]
  | 16, 18 => [513,1025,2306,4132,8232]
  | 16, 19 => [513,1281,2322,4148,8248]
  | 16, 20 => [513,1025,2050,4356,8264]
  | 16, 21 => [513,1281,2066,4372,8280]
  | 16, 22 => [513,1025,2306,4388,8296]
  | 16, 23 => [513,1281,2322,4404,8312]
  | 16, 24 => [513,1025,2050,4100,8456]
  | 16, 25 => [513,1281,2066,4116,8472]
  | 16, 26 => [513,1025,2306,4132,8488]
  | 16, 27 => [513,1281,2322,4148,8504]
  | 16, 28 => [513,1025,2050,4356,8520]
  | 16, 29 => [513,1281,2066,4372,8536]
  | 16, 30 => [513,1025,2306,4388,8552]
  | 16, 31 => [513,1281,2322,4404,8568]
  | _, _ => []

def negative2 : ℕ → ℕ → List ℕ
  | 4, 0 => []
  | 4, 1 => [1025,1281]
  | 4, 2 => [2050,2306]
  | 4, 3 => [1025,1281,2066,2322]
  | 4, 4 => [769,1281,2306]
  | 4, 5 => [769,1025,2322]
  | 4, 6 => [769,1281,2050]
  | 4, 7 => [769,1025,2066]
  | 6, 0 => [1553,1809]
  | 6, 1 => [1025,1281,1537,1793]
  | 6, 2 => [1537,1553,1793,1809,3073,3329]
  | 6, 3 => [1025,1281,1553,1809,3074,3089,3330,3345]
  | 6, 4 => [1537,1793,3073,3090,3329,3346]
  | 6, 5 => [1025,1281,1537,1553,1793,1809,3089,3345]
  | 6, 6 => [769,1281,1553,1794,3330,3345]
  | 6, 7 => [769,1025,1537,1810,3329,3346]
  | 6, 8 => [769,1281,1537,1553,3073,3345]
  | 6, 9 => [769,1025,1553,1794,3074,3089]
  | 6, 10 => [769,1281,1537,1810,3073,3090]
  | 6, 11 => [769,1025,1537,1553,3089,3329]
  | 10, 0 => [2577,2593,2609,2833,2849,2865,5153,5409]
  | 10, 1 => [1025,1281,2561,2593,2609,2817,2849,2865,5169,5425]
  | 10, 2 => [2561,2577,2609,2817,2833,2865,5121,5377]
  | 10, 3 => [1025,1281,2561,2577,2593,2817,2833,2849,5137,5393]
  | 10, 4 => [2561,2577,2593,2609,2817,2833,2849,2865,5121,5153,5377,5409]
  | 10, 5 => [1025,1281,2577,2593,2609,2833,2849,2865,5124,5137,5169,5380,5393,5425]
  | 10, 6 => [2561,2593,2609,2817,2849,2865,5121,5140,5153,5377,5396,5409]
  | 10, 7 => [1025,1281,2561,2577,2609,2817,2833,2865,5137,5156,5169,5393,5412,5425]
  | 10, 8 => [2561,2577,2593,2817,2833,2849,5121,5153,5172,5377,5409,5428]
  | 10, 9 => [1025,1281,2561,2577,2593,2609,2817,2833,2849,2865,5137,5169,5393,5425]
  | 10, 10 => [769,1281,2577,2593,2609,2820,5153,5380,5393,5425]
  | 10, 11 => [769,1025,2561,2593,2609,2836,5169,5377,5396,5409]
  | 10, 12 => [769,1281,2561,2577,2609,2852,5121,5393,5412,5425]
  | 10, 13 => [769,1025,2561,2577,2593,2868,5137,5377,5409,5428]
  | 10, 14 => [769,1281,2561,2577,2593,2609,5121,5153,5393,5425]
  | 10, 15 => [769,1025,2577,2593,2609,2820,5124,5137,5169,5409]
  | 10, 16 => [769,1281,2561,2593,2609,2836,5121,5140,5153,5425]
  | 10, 17 => [769,1025,2561,2577,2609,2852,5137,5156,5169,5377]
  | 10, 18 => [769,1281,2561,2577,2593,2868,5121,5153,5172,5393]
  | 10, 19 => [769,1025,2561,2577,2593,2609,5137,5169,5377,5409]
  | 12, 0 => [1553,1809]
  | 12, 1 => [1025,1281,1537,1793]
  | 12, 2 => [1537,1553,1793,1809,2050,2306,3073,3329]
  | 12, 3 => [1025,1281,1553,1809,2066,2322,3074,3089,3330,3345]
  | 12, 4 => [1537,1793,3073,3090,3329,3346,6146,6402]
  | 12, 5 => [1025,1281,1537,1553,1793,1809,3089,3345,6162,6418]
  | 12, 6 => [1553,1809,2050,2306,6148,6178,6404,6434]
  | 12, 7 => [1025,1281,1537,1793,2066,2322,6164,6194,6420,6450]
  | 12, 8 => [1537,1553,1793,1809,3073,3329,6146,6180,6402,6436]
  | 12, 9 => [1025,1281,1553,1809,3074,3089,3330,3345,6162,6196,6418,6452]
  | 12, 10 => [1537,1793,2050,2306,3073,3090,3329,3346,6178,6434]
  | 12, 11 => [1025,1281,1537,1553,1793,1809,2066,2322,3089,3345,6194,6450]
  | 12, 12 => [769,1281,1553,1794,2306,3330,3345,6404,6434]
  | 12, 13 => [769,1025,1537,1810,2322,3329,3346,6420,6450]
  | 12, 14 => [769,1281,1537,1553,2050,3073,3345,6402,6436]
  | 12, 15 => [769,1025,1553,1794,2066,3074,3089,6418,6452]
  | 12, 16 => [769,1281,1537,1810,2306,3073,3090,6146,6434]
  | 12, 17 => [769,1025,1537,1553,2322,3089,3329,6162,6450]
  | 12, 18 => [769,1281,1553,1794,2050,3330,3345,6148,6178]
  | 12, 19 => [769,1025,1537,1810,2066,3329,3346,6164,6194]
  | 12, 20 => [769,1281,1537,1553,2306,3073,3345,6146,6180]
  | 12, 21 => [769,1025,1553,1794,2322,3074,3089,6162,6196]
  | 12, 22 => [769,1281,1537,1810,2050,3073,3090,6178,6402]
  | 12, 23 => [769,1025,1537,1553,2066,3089,3329,6194,6418]
  | 16, 0 => []
  | 16, 1 => [1025,1281]
  | 16, 2 => [2050,2306]
  | 16, 3 => [1025,1281,2066,2322]
  | 16, 4 => [4100,4356]
  | 16, 5 => [1025,1281,4116,4372]
  | 16, 6 => [2050,2306,4132,4388]
  | 16, 7 => [1025,1281,2066,2322,4148,4404]
  | 16, 8 => [8200,8456]
  | 16, 9 => [1025,1281,8216,8472]
  | 16, 10 => [2050,2306,8232,8488]
  | 16, 11 => [1025,1281,2066,2322,8248,8504]
  | 16, 12 => [4100,4356,8264,8520]
  | 16, 13 => [1025,1281,4116,4372,8280,8536]
  | 16, 14 => [2050,2306,4132,4388,8296,8552]
  | 16, 15 => [1025,1281,2066,2322,4148,4404,8312,8568]
  | 16, 16 => [769,1281,2306,4356,8456]
  | 16, 17 => [769,1025,2322,4372,8472]
  | 16, 18 => [769,1281,2050,4388,8488]
  | 16, 19 => [769,1025,2066,4404,8504]
  | 16, 20 => [769,1281,2306,4100,8520]
  | 16, 21 => [769,1025,2322,4116,8536]
  | 16, 22 => [769,1281,2050,4132,8552]
  | 16, 23 => [769,1025,2066,4148,8568]
  | 16, 24 => [769,1281,2306,4356,8200]
  | 16, 25 => [769,1025,2322,4372,8216]
  | 16, 26 => [769,1281,2050,4388,8232]
  | 16, 27 => [769,1025,2066,4404,8248]
  | 16, 28 => [769,1281,2306,4100,8264]
  | 16, 29 => [769,1025,2322,4116,8280]
  | 16, 30 => [769,1281,2050,4132,8296]
  | 16, 31 => [769,1025,2066,4148,8312]
  | _, _ => []

end CompositeAP.TraceTables2

namespace CompositeAP.TraceIdentities2
open Finset Polynomial PrimePowerAP PrimePowerAP.TraceMachine PrimePowerAP.FullCyclicReconstruction
open CompositeAP.Group2 CompositeAP.PackedPower2 CompositeAP.ClassProduct2
open CompositeAP.Cyclo2 CompositeAP.FactorCyclo2 CompositeAP.TraceTables2

def run2 (m bits c : ℕ) (x : ℕ → ℕ → ℕ) :=
  IntegerMachine.force (dot x (positive2 m c)) fun a =>
  IntegerMachine.force (dot x (negative2 m c)) fun b =>
    Nat.div (difference (2 * m) bits a b) (2 * m)

def combined2 (m c : ℕ) (x : ℕ → ℕ → ℕ) : ℤ :=
  ∑ d ∈ m.divisors, ∑ j ∈ range d.totient,
    (entry2 m false d c j * (x (tagOf false d) j : ℤ) +
     entry2 m true d c j * (x (tagOf true d) j : ℤ))

private def coeff2 : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t :: ts, tag, j => (if tag = divisor t ∧ j = index t then weight t else 0) + coeff2 ts tag j

private abbrev Inside2 (m : ℕ) (ts : List ℕ) :=
  ∀ t ∈ ts, (divisor t / 2) ∈ m.divisors ∧ index t < (divisor t / 2).totient

private def ValidTable2 (m c : ℕ) : Prop :=
  Inside2 m (positive2 m c) ∧ Inside2 m (negative2 m c) ∧
  ∀ d ∈ m.divisors, ∀ j : Fin d.totient,
    (coeff2 (positive2 m c) (tagOf false d) j.val : ℤ) - (coeff2 (negative2 m c) (tagOf false d) j.val : ℤ) =
      entry2 m false d c j.val ∧
    (coeff2 (positive2 m c) (tagOf true d) j.val : ℤ) - (coeff2 (negative2 m c) (tagOf true d) j.val : ℤ) =
      entry2 m true d c j.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem tables2 {m : ℕ} (hm : HalfAllowed m) : ∀ c : Fin (2 * m), ValidTable2 m c.val := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> unfold ValidTable2 Inside2 <;> decide +kernel

private theorem scaled_eq2 (w v : ℕ) : scaled w v = w * v := by
  unfold scaled
  split_ifs with h1 h2 h4 h8
  · rw [h1, one_mul]
  · rw [h2, Nat.shiftLeft_eq]; omega
  · rw [h4, Nat.shiftLeft_eq]; omega
  · rw [h8, Nat.shiftLeft_eq]; omega
  · rfl

private theorem ntwo_mul_mod (d : ℕ) : Nat.mod (2 * d) 2 = 0 := Nat.mul_mod_right 2 d
private theorem ntwo_mul_add_one_mod (d : ℕ) : Nat.mod (2 * d + 1) 2 = 1 := Nat.mul_add_mod 2 d 1
private theorem nmod_lt_eq2 {a n : ℕ} (h : a < n) : Nat.mod a n = a := Nat.mod_eq_of_lt h

private theorem tag_split (tag : ℕ) :
    tag = tagOf false (tag / 2) ∨ tag = tagOf true (tag / 2) := by
  unfold tagOf; simp only [ite_true, ite_false, Bool.false_eq_true]
  have h := Nat.div_add_mod tag 2; have hm := Nat.mod_lt tag (by decide : 0 < 2); omega

private theorem indicator2 {m t : ℕ} (hm : (divisor t / 2) ∈ m.divisors)
    (hj : index t < (divisor t / 2).totient) (x : ℕ → ℕ → ℕ) :
    (∑ d ∈ m.divisors, ∑ j ∈ range d.totient,
      ((if tagOf false d = divisor t ∧ j = index t then weight t else 0) * x (tagOf false d) j +
       (if tagOf true d = divisor t ∧ j = index t then weight t else 0) * x (tagOf true d) j)) =
    weight t * x (divisor t) (index t) := by
  rw [sum_eq_single_of_mem (divisor t / 2) hm]
  · rw [sum_eq_single_of_mem (index t) (mem_range.mpr hj)]
    · rcases tag_split (divisor t) with h | h
      · have hne : tagOf true (divisor t / 2) ≠ divisor t := by
          unfold tagOf at h ⊢; simp only [ite_true, ite_false, Bool.false_eq_true] at h ⊢; omega
        rw [ite_eq_left ⟨h.symm, rfl⟩, ite_eq_right (fun p => hne p.1), zero_mul, Nat.add_zero, ← h]
      · have hne : tagOf false (divisor t / 2) ≠ divisor t := by
          unfold tagOf at h ⊢; simp only [ite_true, ite_false, Bool.false_eq_true] at h ⊢; omega
        rw [ite_eq_right (fun p => hne p.1), ite_eq_left ⟨h.symm, rfl⟩, zero_mul, Nat.zero_add, ← h]
    · intro j _ ne; simp [ne]
  · intro d _ ne
    apply sum_eq_zero; intro j _
    have h1 : tagOf false d ≠ divisor t := by unfold tagOf; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; omega
    have h2 : tagOf true d ≠ divisor t := by unfold tagOf; simp only [ite_true]; omega
    simp [h1, h2]

private theorem expand2 {m : ℕ} (ts : List ℕ) (ok : Inside2 m ts) (x : ℕ → ℕ → ℕ) :
    dot x ts = ∑ d ∈ m.divisors, ∑ j ∈ range d.totient,
      (coeff2 ts (tagOf false d) j * x (tagOf false d) j +
       coeff2 ts (tagOf true d) j * x (tagOf true d) j) := by
  induction ts with
  | nil => simp [dot, coeff2]
  | cons t ts ih =>
    have ht := ok t List.mem_cons_self
    rw [dot, scaled_eq2, ih (fun s hs => ok s (List.mem_cons_of_mem t hs))]
    simp only [coeff2, add_mul]
    have splitSum :
        (∑ d ∈ m.divisors, ∑ j ∈ range d.totient,
          (((if tagOf false d = divisor t ∧ j = index t then weight t else 0) * x (tagOf false d) j +
            coeff2 ts (tagOf false d) j * x (tagOf false d) j) +
           ((if tagOf true d = divisor t ∧ j = index t then weight t else 0) * x (tagOf true d) j +
            coeff2 ts (tagOf true d) j * x (tagOf true d) j))) =
        (∑ d ∈ m.divisors, ∑ j ∈ range d.totient,
          ((if tagOf false d = divisor t ∧ j = index t then weight t else 0) * x (tagOf false d) j +
           (if tagOf true d = divisor t ∧ j = index t then weight t else 0) * x (tagOf true d) j)) +
        (∑ d ∈ m.divisors, ∑ j ∈ range d.totient,
          (coeff2 ts (tagOf false d) j * x (tagOf false d) j +
           coeff2 ts (tagOf true d) j * x (tagOf true d) j)) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro d _
      rw [← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
    rw [splitSum, indicator2 ht.1 ht.2]; rfl

theorem combined2_eq {m c : ℕ} (hm : HalfAllowed m) (hc : c < 2 * m) (x : ℕ → ℕ → ℕ) :
    (dot x (positive2 m c) : ℤ) - (dot x (negative2 m c) : ℤ) = combined2 m c x := by
  obtain ⟨hp, hn, hw⟩ := tables2 hm ⟨c, hc⟩
  rw [expand2 _ hp, expand2 _ hn, combined2]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, ← sum_sub_distrib]
  apply sum_congr rfl; intro d hd
  apply sum_congr rfl; intro j hj
  have h := hw d hd ⟨j, mem_range.mp hj⟩
  dsimp only at h
  rw [← h.1, ← h.2]; ring

abbrev Valid2 {q k : ℕ} (hq : CompositeAP.Good q) (x : ℕ → ℕ → ℕ) :=
  ∀ (p : Bool) (d : ℕ) (hd : d ∣ halfSize q), ∀ j < d.totient,
    (x (tagOf p d) j : ℤ) ≡ evaluation2 (table2 hq p hd) k j [ZMOD (period2 q k : ℤ)]

theorem asValid2 {q k : ℕ} (hq : CompositeAP.Good q)
    (layers : ∀ (p : Bool) (d : ℕ), (hd : d ∣ halfSize q) → Layer2 (table2 hq p hd) k) :
    Valid2 (k := k) hq (combinedData2 hq layers) := by
  intro p d hd j hj
  have hd_eq : tagOf p d / 2 = d := by
    cases p <;> simp only [tagOf, ite_true, ite_false, Bool.false_eq_true, Nat.add_zero] <;> omega
  have hp_eq : decide (Nat.mod (tagOf p d) 2 = 1) = p := by
    cases p
    · simp only [tagOf, Bool.false_eq_true, ite_false, Nat.add_zero, ntwo_mul_mod]; decide
    · simp only [tagOf, ite_true, ntwo_mul_add_one_mod]; decide
  have hval : combinedData2 hq layers (tagOf p d) j = (layers p d hd).data ⟨j, hj⟩ := by
    unfold combinedData2; dsimp only
    generalize h1 : tagOf p d / 2 = d'
    generalize h2 : decide (Nat.mod (tagOf p d) 2 = 1) = p'
    have ed : d' = d := h1.symm.trans hd_eq
    have ep : p' = p := h2.symm.trans hp_eq
    subst ed; subst ep
    simp only [dite_eq_left hd, FactorBasis.extend, dite_eq_left hj]
  rw [hval]
  exact (layers p d hd).valid ⟨j, hj⟩

theorem output2_eq {q k c : ℕ} (hq : CompositeAP.Good q) (hc : c < Group2.size q) (x : ℕ → ℕ → ℕ)
    (ok : Valid2 (k := k) hq x) :
    ScalarLayers.Exact (CompositeAP.width q) (CompositeAP.span q k) (CP2 q k c)
      (run2 (halfSize q) (bits2 q k) c x) := by
  have hha := good_half hq
  have hsz := size_pos hq
  have hrun : run2 (halfSize q) (bits2 q k) c x =
      FullCyclicReconstruction.read (Group2.size q) (1 <<< bits2 q k) (combined2 (halfSize q) c x) := by
    unfold run2
    rw [IntegerMachine.force_eq, IntegerMachine.force_eq]
    change Nat.div (difference (Group2.size q) (bits2 q k) _ _) (Group2.size q) = _
    rw [TraceIdentities.difference_eq hsz, combined2_eq hha hc, Nat.one_shiftLeft]
    rfl
  rw [hrun, Nat.one_shiftLeft, bits2, pow_mul]
  apply FullCyclicReconstruction.read_eq hsz
  let b : ℕ := 2 ^ (CompositeAP.width q)
  have hmod_eq : ((Group2.size q * (2 ^ CompositeAP.width q) ^ CompositeAP.span q k : ℕ) : ℤ) = (period2 q k : ℤ) := by
    unfold period2 FactorMixer.modulus bits2; rw [pow_mul]
  rw [hmod_eq]
  have hlaw : combined2 (halfSize q) c x ≡
      ∑ d ∈ (halfSize q).divisors, ∑ b' ∈ range (Group2.size q),
        (entry2 (halfSize q) false d c b' + entry2 (halfSize q) true d c b') *
          ((CP2 q k b').map (Nat.castRingHom ℤ)).eval (b : ℤ) [ZMOD (period2 q k : ℤ)] := by
    unfold combined2
    refine Int.ModEq.sum fun d hd => ?_
    have hdvd : d ∣ halfSize q := Nat.dvd_of_mem_divisors hd
    have hstep : (∑ j ∈ range d.totient,
        (entry2 (halfSize q) false d c j * (x (tagOf false d) j : ℤ) +
         entry2 (halfSize q) true d c j * (x (tagOf true d) j : ℤ))) ≡
        (∑ j ∈ range d.totient,
          (entry2 (halfSize q) false d c j * evaluation2 (table2 hq false hdvd) k j +
           entry2 (halfSize q) true d c j * evaluation2 (table2 hq true hdvd) k j)) [ZMOD (period2 q k : ℤ)] := by
      refine Int.ModEq.sum fun j hj => ?_
      exact ((ok false d hdvd j (mem_range.mp hj)).mul_left _).add ((ok true d hdvd j (mem_range.mp hj)).mul_left _)
    have htr : (∑ j ∈ range d.totient,
        (entry2 (halfSize q) false d c j * evaluation2 (table2 hq false hdvd) k j +
         entry2 (halfSize q) true d c j * evaluation2 (table2 hq true hdvd) k j)) =
        ∑ b' ∈ range (Group2.size q),
          (entry2 (halfSize q) false d c b' + entry2 (halfSize q) true d c b') *
            ((CP2 q k b').map (Nat.castRingHom ℤ)).eval (b : ℤ) := by
      rw [sum_add_distrib]
      have hf := congrArg (fun P : ℤ[X] => P.eval (b : ℤ)) (trace_poly2 hq (table2 hq false hdvd) hc k)
      have ht := congrArg (fun P : ℤ[X] => P.eval (b : ℤ)) (trace_poly2 hq (table2 hq true hdvd) hc k)
      simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hf ht
      change (∑ j ∈ range d.totient, entry2 (halfSize q) false d c j * (signedPoly2 (table2 hq false hdvd) j k).eval (b : ℤ)) +
        (∑ j ∈ range d.totient, entry2 (halfSize q) true d c j * (signedPoly2 (table2 hq true hdvd) j k).eval (b : ℤ)) = _
      rw [hf, ht, ← sum_add_distrib]
      apply sum_congr rfl; intro b' _; ring
    exact htr ▸ hstep
  have hdiag : (∑ d ∈ (halfSize q).divisors, ∑ b' ∈ range (Group2.size q),
      (entry2 (halfSize q) false d c b' + entry2 (halfSize q) true d c b') *
        ((CP2 q k b').map (Nat.castRingHom ℤ)).eval (b : ℤ)) =
      ((Group2.size q * (CP2 q k c).eval b : ℕ) : ℤ) := by
    rw [sum_comm]
    calc
      _ = ∑ b' ∈ range (Group2.size q), (if c = b' then (Group2.size q : ℤ) else 0) *
            ((CP2 q k b').map (Nat.castRingHom ℤ)).eval (b : ℤ) := by
        apply sum_congr rfl; intro b' hb'
        rw [← sum_mul, diagonal2 hha hc (mem_range.mp hb')]
        simp [Group2.size]
      _ = (Group2.size q : ℤ) * ((CP2 q k c).map (Nat.castRingHom ℤ)).eval (b : ℤ) := by
        rw [sum_eq_single_of_mem c (mem_range.mpr hc)]
        · simp
        · intro b' _ hne; simp [Ne.symm hne]
      _ = ((Group2.size q * (CP2 q k c).eval b : ℕ) : ℤ) := by
        rw [Nat.cast_mul]; congr 1
        exact Polynomial.eval_map_apply (p := CP2 q k c) (f := Nat.castRingHom ℤ) b
  exact hdiag ▸ hlaw

noncomputable def rows2 {q k : ℕ} (hq : CompositeAP.Good q) (x : ℕ → ℕ → ℕ) (ok : Valid2 (k := k) hq x) :
    Rows2 q k where
  data c := run2 (halfSize q) (bits2 q k) (Nat.mod c (Group2.size q)) x
  correct c hc := by
    rw [nmod_lt_eq2 hc]
    exact output2_eq hq hc x ok

end CompositeAP.TraceIdentities2
