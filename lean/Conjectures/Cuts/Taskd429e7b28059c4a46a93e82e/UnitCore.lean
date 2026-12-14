import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.ShortDefs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K08
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K07
import Conjectures.Cuts.Task6e0f1bf5168b5b9e6f14218d.K10
import Conjectures.Cuts.Taskd429e7b28059c4a46a93e82e.WordBase

section
/-! The cyclic class and tuple polynomial formulas are adapted from wanyank,
Task6e0f1bf5168b5b9e6f14218d, K00 GroupCyclic (Apache-2.0).
Nonunits are kept outside the list of residue classes. -/

noncomputable section
namespace PrimeAP.Cyclic
open Finset Polynomial

abbrev Allowed (q : ℕ) := q.Prime ∧ 3 ≤ q ∧ q ≤ 105

def locate (q a : ℕ) := ((List.range (size q)).map (res q)).idxOf a
def cls (q n : ℕ) := locate q (Nat.mod n q)
def op (q i j : ℕ) := Nat.mod (i+j) (size q)
def subClass (q c i : ℕ) := Nat.mod (c+size q-i) (size q)

theorem q_pos {q : ℕ} (hm : Allowed q) : 0 < q := hm.1.pos
theorem size_pos {q : ℕ} (hm : Allowed q) : 0 < size q :=
  Nat.sub_pos_of_lt hm.1.one_lt
theorem size_eq_totient {q : ℕ} (hm : Allowed q) : size q = q.totient :=
  (Nat.totient_prime hm.1).symm

private theorem cert :
    ∀ z : Fin 106, 3 ≤ z.val → z.val.Prime →
      let q := z.val
      (generator q).Coprime q ∧
        ∀ i : Fin (size q), i.val ≠ 0 → res q i.val ≠ Nat.mod 1 q := by
  decide +kernel

variable {q : ℕ}
theorem generator_unit (hm : Allowed q) : (generator q).Coprime q :=
  (cert ⟨q, Nat.lt_succ_of_le hm.2.2⟩ hm.2.1 hm.1).1

def root (hm : Allowed q) := ZMod.unitOfCoprime (generator q) (generator_unit hm)

theorem root_pow (hm : Allowed q) (i : ℕ) :
    ((root hm ^ i : (ZMod q)ˣ) : ZMod q) = ((generator q ^ i : ℕ) : ZMod q) := by
  rw [Units.val_pow_eq_pow_val, root, ZMod.coe_unitOfCoprime, Nat.cast_pow]

theorem root_order (hm : Allowed q) : orderOf (root hm) = size q := by
  let : NeZero q := ⟨(q_pos hm).ne'⟩
  have hx : root hm ^ size q = 1 := by
    rw [size_eq_totient hm]
    exact ZMod.pow_totient _
  apply le_antisymm (Nat.le_of_dvd (size_pos hm) (orderOf_dvd_of_pow_eq_one hx))
  by_contra! he
  have ho := cert ⟨q, Nat.lt_succ_of_le hm.2.2⟩ hm.2.1 hm.1
  apply ho.2 ⟨_,he⟩ (orderOf_pos (root hm)).ne'
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  change ((generator q ^ orderOf (root hm) : ℕ) : ZMod q) = ((1:ℕ):ZMod q)
  rw [← root_pow hm, pow_orderOf_eq_one, Units.val_one, Nat.cast_one]

theorem primitive (hm : Allowed q) : IsPrimitiveRoot (root hm) (size q) := by
  rw [← root_order hm]
  exact IsPrimitiveRoot.orderOf _

theorem root_bijective (hm : Allowed q) :
    Function.Bijective (fun i : Fin (size q) => root hm ^ i.val) := by
  let : NeZero q := ⟨(q_pos hm).ne'⟩
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · exact fun a b he => Fin.ext ((primitive hm).pow_inj a.isLt b.isLt he)
  · rw [Fintype.card_fin, ZMod.card_units_eq_totient, size_eq_totient hm]

theorem res_inj (hm : Allowed q) {i j : ℕ} (hi : i < size q) (hj : j < size q) :
    res q i = res q j ↔ i = j := by
  constructor
  · intro h
    apply (primitive hm).pow_inj hi hj
    apply Units.ext
    rw [root_pow, root_pow]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  · rintro rfl
    rfl

theorem res_op (hm : Allowed q) (i j : ℕ) :
    res q (op q i j) = Nat.mod (res q i * res q j) q := by
  change generator q ^ ((i+j) % size q) % q =
    ((generator q ^ i % q) * (generator q ^ j % q)) % q
  rw [← Nat.mul_mod, ← pow_add, ← ZMod.natCast_eq_natCast_iff', ← root_pow hm,
    ← root_pow hm, ← root_order hm, pow_mod_orderOf]

theorem res_unit (hm : Allowed q) (i : ℕ) : (res q i).Coprime q := by
  change (generator q ^ i % q).Coprime q
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_mod, ZMod.isUnit_iff_coprime]
  exact (generator_unit hm).pow_left _

theorem res_lt (hm : Allowed q) (i : ℕ) : res q i < q := Nat.mod_lt _ (q_pos hm)

theorem exists_res (hm : Allowed q) {n : ℕ} (hn : n.Coprime q) :
    ∃ i < size q, res q i = Nat.mod n q := by
  obtain ⟨i,hi⟩ := (root_bijective hm).2 (ZMod.unitOfCoprime n hn)
  refine ⟨i.val, i.isLt, ?_⟩
  have h := congrArg Units.val hi
  dsimp only at h
  rw [root_pow, ZMod.coe_unitOfCoprime] at h
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp h

theorem cls_lt_iff (hm : Allowed q) {n : ℕ} : cls q n < size q ↔ n.Coprime q := by
  let L := (List.range (size q)).map (res q)
  have hl : L.length = size q := by simp [L]
  change L.idxOf (n % q) < size q ↔ _
  rw [← hl, List.idxOf_lt_length_iff]
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    have hc : (n % q).Coprime q := hi ▸ res_unit hm _
    rwa [← ZMod.isUnit_iff_coprime, ZMod.natCast_mod, ZMod.isUnit_iff_coprime] at hc
  · intro hn
    obtain ⟨i,hi,he⟩ := exists_res hm hn
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,he⟩

theorem cls_spec (hm : Allowed q) {n : ℕ} (hn : n.Coprime q) :
    cls q n < size q ∧ res q (cls q n) = Nat.mod n q := by
  have hl := (cls_lt_iff hm).mpr hn
  refine ⟨hl,?_⟩
  let L := (List.range (size q)).map (res q)
  have he : L.length = size q := by simp [L]
  have h : L.idxOf (n % q) < L.length := by rw [he]; exact hl
  have h' := List.idxOf_get h
  simp only [L, List.get_eq_getElem, List.getElem_map, List.getElem_range] at h'
  exact h'

theorem cls_eq_iff (hm : Allowed q) {n c : ℕ} (hc : c < size q) :
    cls q n = c ↔ Nat.mod n q = Nat.mod (res q c) q := by
  rw [show Nat.mod (res q c) q = res q c from Nat.mod_eq_of_lt (res_lt hm c)]
  constructor
  · intro h
    have hn := (cls_lt_iff hm).mp (show cls q n < size q by rwa [h])
    rw [← h, (cls_spec hm hn).2]
  · intro h
    change n % q = res q c at h
    have hn : (n % q).Coprime q := h.symm ▸ res_unit hm c
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_mod, ZMod.isUnit_iff_coprime] at hn
    obtain ⟨hi,he⟩ := cls_spec hm hn
    exact (res_inj hm hi hc).mp (he.trans h)

theorem cls_mul (hm : Allowed q) {a b : ℕ} (ha : a.Coprime q) (hb : b.Coprime q) :
    cls q (a*b) = op q (cls q a) (cls q b) := by
  apply (cls_eq_iff hm (c := op q (cls q a) (cls q b)) (Nat.mod_lt _ (size_pos hm))).mpr
  rw [show Nat.mod (res q (op q (cls q a) (cls q b))) q = res q (op q (cls q a) (cls q b))
    from Nat.mod_eq_of_lt (res_lt hm _)]
  rw [res_op hm, (cls_spec hm ha).2, (cls_spec hm hb).2]
  exact Nat.mul_mod _ _ _

theorem op_iff {q i j c : ℕ} (hi : i < size q) (hj : j < size q) (hc : c < size q) :
    op q i j = c ↔ j = subClass q c i := by
  let m := size q
  change i < m at hi
  change j < m at hj
  change c < m at hc
  change Nat.mod (i+j) m = c ↔ j = Nat.mod (c+m-i) m
  have fold (x : ℕ) (hx : x < m+m) :
      Nat.mod x m = if x < m then x else x-m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have eqn : x = (x-m)+m := by omega
      calc
        Nat.mod x m = Nat.mod ((x-m)+m) m := congrArg (fun a => Nat.mod a m) eqn
        _ = Nat.mod (x-m) m := Nat.add_mod_right _ _
        _ = x-m := Nat.mod_eq_of_lt (by omega)
  rw [fold (i+j) (by omega), fold (c+m-i) (by omega)]
  split_ifs <;> omega

section Tuples
variable {α : Type*} (val : α → ℕ)
def tprod {k : ℕ} (t : Fin k → α) : ℕ := ∏ i, val (t i)
theorem tprod_append {k₁ k₂ : ℕ} (u : Fin k₁ → α) (v : Fin k₂ → α) :
    tprod val (Fin.append u v) = tprod val u * tprod val v := by
  simp only [tprod, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
variable [Fintype α]
noncomputable def tpoly (q : ℕ) {k : ℕ} (I : (Fin k → α) → ℕ) (c : ℕ) : ℕ[X] :=
  ∑ t : Fin k → α, if cls q (tprod val t) = c then X ^ I t else 0
theorem poly_add {q : ℕ} (hm : Allowed q) {k₁ k₂ : ℕ}
    (I₁ : (Fin k₁ → α) → ℕ) (I₂ : (Fin k₂ → α) → ℕ) (I : (Fin (k₁ + k₂) → α) → ℕ)
    (hI : ∀ u v, I (Fin.append u v) = I₁ u + I₂ v) (c : ℕ) (hc : c < size q) :
    tpoly val q I c =
      ∑ d ∈ range (size q), tpoly val q I₁ d * tpoly val q I₂ (subClass q c d) := by
  unfold tpoly
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := α) k₁ k₂)
    (fun t : Fin (k₁ + k₂) → α => (if cls q (tprod val t) = c then X ^ I t else 0 : ℕ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  change (if cls q (tprod val (Fin.append u v)) = c then X ^ I (Fin.append u v) else 0) = _
  rw [tprod_append, hI]
  by_cases hu : (tprod val u).Coprime q
  · by_cases hv : (tprod val v).Coprime q
    · rw [cls_mul hm hu hv, pow_add]
      have hu' := (cls_spec hm hu).1
      have hv' := (cls_spec hm hv).1
      have key := op_iff hu' hv' hc
      rw [Finset.sum_eq_single (cls q (tprod val u))]
      · rw [ite_eq_left rfl]
        by_cases h : op q (cls q (tprod val u)) (cls q (tprod val v)) = c
        · rw [ite_eq_left h, ite_eq_left (key.mp h)]
        · rw [ite_eq_right h, ite_eq_right (fun e => h (key.mpr e)), mul_zero]
      · intro d _ hd
        rw [ite_eq_right (Ne.symm hd), zero_mul]
      · intro h
        exact (h (mem_range.mpr hu')).elim
    · have hh : cls q (tprod val u * tprod val v) ≠ c := by
        intro he
        exact hv (Nat.coprime_mul_iff_left.mp ((cls_lt_iff hm).mp (he.symm ▸ hc))).2
      rw [ite_eq_right hh]
      symm
      apply sum_eq_zero
      intro d _
      have hd : cls q (tprod val v) ≠ subClass q c d := by
        intro he
        exact hv ((cls_lt_iff hm).mp (he.symm ▸
          (show subClass q c d < size q from Nat.mod_lt _ (size_pos hm))))
      rw [ite_eq_right hd, mul_zero]
  · have hh : cls q (tprod val u * tprod val v) ≠ c := by
      intro he
      exact hu (Nat.coprime_mul_iff_left.mp ((cls_lt_iff hm).mp (he.symm ▸ hc))).1
    rw [ite_eq_right hh]
    symm
    apply sum_eq_zero
    intro d hd
    have hne : cls q (tprod val u) ≠ d := by
      intro he
      exact hu ((cls_lt_iff hm).mp (he.symm ▸ mem_range.mp hd))
    rw [ite_eq_right hne, zero_mul]
theorem poly_coeff (q : ℕ) {k : ℕ} (I : (Fin k → α) → ℕ) (c i : ℕ) :
    (tpoly val q I c).coeff i =
      ∑ t : Fin k → α, if I t = i ∧ cls q (tprod val t) = c then 1 else 0 := by
  unfold tpoly
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases h : cls q (tprod val t) = c
  · rw [ite_eq_left h, coeff_X_pow]
    by_cases h2 : I t = i
    · rw [ite_eq_left h2.symm, ite_eq_left ⟨h2, h⟩]
    · rw [ite_eq_right (Ne.symm h2), ite_eq_right (fun e => h2 e.1)]
  · rw [ite_eq_right h, coeff_zero, ite_eq_right (fun e => h e.2)]
theorem count_coeff {q : ℕ} (hm : Allowed q) {k : ℕ} (I : (Fin k → α) → ℕ) {c : ℕ}
    (hc : c < size q) (i : ℕ) :
    (tpoly val q I c).coeff i =
      ∑ t : Fin k → α, if I t = i ∧ Nat.mod (tprod val t) q = Nat.mod (res q c) q
        then 1 else 0 := by
  rw [poly_coeff]
  simp only [cls_eq_iff hm hc]

end Tuples
end PrimeAP.Cyclic
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K03 and K06–K08 (Apache-2.0). -/
noncomputable section
open CutSound
namespace PrimeAP.Cyclic
open CutSound Finset
variable {q : ℕ}
theorem size_eq (hm : Allowed q) : size q = half q + half q := by
  have hq := hm.2.1
  obtain ⟨k,hk⟩ := hm.1.odd_of_ne_two (by omega)
  unfold half size
  omega

theorem half_pos (hm : Allowed q) : 0 < half q := by
  have hu := size_pos hm
  rw [size_eq hm] at hu
  omega

theorem nc_eq (q : ℕ) : (tab q).nc = size q := by
  simp [tab,Pilot.NodesL.Tab.nc]

private theorem pos_eq (l : List ℕ) (x : ℕ) : ClassQ.posOf l x = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases hx : a = x <;> simp [ClassQ.posOf,hx,ih]

private theorem mapped {α : Type*} {n i : ℕ} (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD,hi]

theorem tab_res {x : ℕ} (hx : x < size q) : (tab q).res.getD x 0 = res q x :=
  mapped _ _ hx

theorem tab_sl {x : ℕ} (hx : x < size q) : (tab q).slA x = Nat.mod x (half q) :=
  mapped _ _ hx

theorem tab_ch {x : ℕ} (hx : x < size q) :
    (tab q).ch.getD x [] = [1,sgn (half q) x] :=
  mapped _ _ hx

theorem tab_ch0 {x : ℕ} (hx : x < size q) : (tab q).chA 0 x = 1 := by
  rw [Pilot.NodesL.Tab.chA,tab_ch hx]
  rfl

theorem tab_ch1 {x : ℕ} (hx : x < size q) : (tab q).chA 1 x = sgn (half q) x := by
  rw [Pilot.NodesL.Tab.chA,tab_ch hx]
  rfl

theorem tab_pos (hm : Allowed q) {x : ℕ} (hx : x < size q) :
    ClassQ.posOf (tab q).res (res q x) = x := by
  rw [pos_eq]
  change locate q (res q x) = x
  have he : cls q (res q x) = x := (cls_eq_iff hm hx).mpr rfl
  rw [cls, show Nat.mod (res q x) q = res q x from Nat.mod_eq_of_lt (res_lt hm x)] at he
  exact he

theorem tab_resB (hm : Allowed q) : ClassQ.resB (tab q) q = true := by
  simp only [ClassQ.resB, Bool.and_eq_true, ClassQ.allBelow_iff, decide_eq_true_eq, nc_eq]
  constructor
  · intro r hr
    by_cases hc : Nat.gcd r q = 1
    · right
      obtain ⟨i,hi,he⟩ := exists_res hm hc
      rw [show Nat.mod r q = r from Nat.mod_eq_of_lt hr] at he
      rw [← he,tab_pos hm hi,tab_res hi]
      exact ⟨hi,rfl⟩
    · exact Or.inl hc
  · intro x hx
    rw [tab_res hx]
    exact ⟨res_lt hm x,res_unit hm x,tab_pos hm hx⟩

theorem tab_mulIx (hm : Allowed q) {a b : ℕ} (ha : a < size q) (hb : b < size q) :
    ClassQ.mulIx (tab q) q a b = op q a b := by
  rw [ClassQ.mulIx,tab_res ha,tab_res hb,← res_op hm]
  exact tab_pos hm (Nat.mod_lt _ (size_pos hm))

private theorem rem_two {h a : ℕ} (ha : a < h + h) :
    Nat.mod a h = if a < h then a else a - h := by
  split_ifs with hh
  · exact Nat.mod_eq_of_lt hh
  · exact (Nat.mod_eq_sub_mod (Nat.le_of_not_gt hh)).trans (Nat.mod_eq_of_lt (by omega))

set_option maxHeartbeats 1000000 in
private theorem carry_sign {h a b : ℕ} (ha : a < h+h) (hb : b < h+h) :
    sgn h (Nat.mod (a+b) (h+h)) =
      (if h ≤ Nat.mod a h + Nat.mod b h then -1 else 1) * (sgn h a * sgn h b) := by
  rw [rem_two ha,rem_two hb,rem_two (show a+b < h+h+(h+h) by omega)]
  unfold sgn
  split_ifs <;> omega

theorem tab_mulBT (hm : Allowed q) :
    LaneQT.mulBT (tab q) q (half q) kd tr ti = true := by
  simp only [LaneQT.mulBT, Bool.and_eq_true, ClassQ.allBelow_iff, decide_eq_true_eq, nc_eq]
  intro a ha
  rw [tab_sl ha]
  refine ⟨Nat.mod_lt _ (half_pos hm),fun b hb => ?_⟩
  have hc : op q a b < size q := Nat.mod_lt _ (size_pos hm)
  rw [tab_mulIx hm ha hb,tab_sl hb,tab_sl hc]
  constructor
  · change (a+b) % size q % half q = (a % half q+b % half q) % half q
    rw [Nat.mod_mod_of_dvd _ (show half q ∣ size q by rw [size_eq hm]; exact dvd_add dvd_rfl dvd_rfl)]
    exact Nat.add_mod a b (half q)
  · intro j hj
    change j < 2 at hj
    interval_cases j
    · rw [tab_ch0 ha,tab_ch0 hb,tab_ch0 hc]
      exact ⟨Or.inr rfl,Or.inl (by decide),Or.inl (by decide),Or.inl (by decide)⟩
    · rw [tab_ch1 ha,tab_ch1 hb,tab_ch1 hc]
      refine ⟨Or.inl (by decide),Or.inr ?_,Or.inl (by decide),Or.inl (by decide)⟩
      unfold op
      rw [size_eq hm] at ha hb ⊢
      exact carry_sign ha hb

theorem tab_chk (q : ℕ) : DomQ.chB (tab q) kd = true := by
  simp only [DomQ.chB,ClassQ.allBelow_iff, Bool.and_eq_true, decide_eq_true_eq,nc_eq]
  intro a ha
  refine ⟨tab_ch0 ha,fun j hj => ?_⟩
  change j < 2 at hj
  interval_cases j
  · rw [tab_ch0 ha]
    exact ⟨by decide,Or.inl (by decide),Or.inl (by decide)⟩
  · rw [tab_ch1 ha]
    exact ⟨by unfold sgn; split_ifs <;> decide,Or.inl (by decide),Or.inl (by decide)⟩

private theorem orth_sgn {h a b : ℕ} (ha : a < h+h) (hb : b < h+h)
    (hs : Nat.mod b h = Nat.mod a h) :
    1 + sgn h a * sgn h b = if b = a then 2 else 0 := by
  rw [rem_two ha,rem_two hb] at hs
  unfold sgn
  split_ifs at hs ⊢ <;> omega

theorem tab_orth (hm : Allowed q) :
    LaneG.Orth (G := Fin (tab q).nc) (fun x => (tab q).slA x.val) (tab q).J (tab q).N
      (fun j x => (tab q).chA j x.val) (fun j x => (tab q).kA j x.val) := by
  intro x y hs
  have hx : x.val < size q := x.isLt.trans_eq (nc_eq q)
  have hy : y.val < size q := y.isLt.trans_eq (nc_eq q)
  dsimp only at hs
  rw [tab_sl hy,tab_sl hx] at hs
  change ∑ j ∈ range 2, (tab q).chA j x.val * (tab q).chA j y.val =
    if y = x then ((2:ℕ):ℤ) else 0
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,tab_ch0 hx,tab_ch0 hy,
    one_mul,tab_ch1 hx,tab_ch1 hy]
  rw [size_eq hm] at hx hy
  simpa only [Fin.val_inj, Nat.cast_ofNat] using orth_sgn hx hy hs


theorem tab_kds (q : ℕ) : ∀ j < (tab q).J,
    kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)) := by
  intro j hj
  change j < 2 at hj
  interval_cases j <;> decide

end PrimeAP.Cyclic
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K04, K06, K07 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP.UnitTree
open Finset PairTree LinkG ChainLinkG ChainLinkCG ChainLinkTA ClassQ LaneQ LaneQT

/- A product that is a unit has two unit factors. This keeps exactly the
   requested coefficients, including when the modulus does not divide the wheel. -/
section Units
variable {G : Type*} [CommMonoid G] [Fintype G] [DecidableEq G]
theorem cconv_units (F H : G → ℕ → ℕ) (x : Gˣ) (i : ℕ) :
    cconv F H (x : G) i =
      cconv (fun u : Gˣ => F (u : G)) (fun u : Gˣ => H (u : G)) x i := by
  unfold cconv
  refine Finset.sum_congr rfl fun p _ => ?_
  symm
  refine Finset.sum_bij (fun y _ => ((y.1 : G), (y.2 : G))) ?_ ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,congrArg Units.val (mem_filter.mp hy).2⟩
  · intro y _ z _ hyz
    exact Prod.ext (Units.ext (congrArg Prod.fst hyz)) (Units.ext (congrArg Prod.snd hyz))
  · rintro ⟨y,z⟩ hyz
    have he : y * z = (x : G) := (mem_filter.mp hyz).2
    have hu : IsUnit (y * z) := he.symm ▸ x.isUnit
    obtain ⟨⟨u,rfl⟩, ⟨v,rfl⟩⟩ := IsUnit.mul_iff.mp hu
    exact ⟨(u,v),mem_filter.mpr ⟨mem_univ _,Units.ext he⟩,rfl⟩
  · intro y _
    rfl


end Units

def Pa (q R B r : ℕ) (x : (ZMod q)ˣ) : ℕ → ℕ := PairTree.Pa (zc q) R B r (x : ZMod q)
def P0c (q R B : ℕ) := Pa q R B 0
def Wc (q R B : ℕ) (x : (ZMod q)ˣ) (j : ℕ) :=
  Pa q R B 0 x j + 2 * Pa q R B 1 x j + 2 * lshift (Pa q R B 2) x j
def R1c (q R B : ℕ) (x : (ZMod q)ˣ) (j : ℕ) := Pa q R B 1 x j + Pa q R B 2 x j
def Fk (q R M B k : ℕ) (x : (ZMod q)ˣ) : ℕ → ℕ :=
  arr (tupPoly (zc q) (Refined.idx (B := B) R M k)) (x : ZMod q)
def Amc (q R M B : ℕ) (x : (ZMod q)ˣ) : ℕ → ℕ :=
  arr (tupPoly (zc q) (Refined.mixT (B := B) R M)) (x : ZMod q)

theorem treeQ (q : ℕ) [NeZero q] (R M B : ℕ) :
    Tree (P0c q R B) (Wc q R B) (R1c q R B) (Fk q R M B 1) (Amc q R M B)
      (Fk q R M B 2) (Fk q R M B 3) (Fk q R M B 4) (Fk q R M B 5)
      (Fk q R M B 6) (Fk q R M B 7) := by
  refine ⟨fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x i => ?_, fun x i => ?_⟩
  · show arr (tupPoly (zc q) (Refined.pairT (B := B) R)) (x : ZMod q) i = _
    rw [pair_arr _ (mulAt_zc q), cconv_units, cconv_units]
    rfl
  · show arr (tupPoly (zc q) (Refined.idx (B := B) R M 3)) (x : ZMod q) i = _
    rw [tree3 _ (mulAt_zc q), arr_mul, cconv_units]
    rfl
  · show arr (tupPoly (zc q) (Refined.idx (B := B) R M 4)) (x : ZMod q) i = _
    rw [tree4 _ (mulAt_zc q), arr_mul, cconv_units]
    rfl
  · show arr (tupPoly (zc q) (Refined.idx (B := B) R M 5)) (x : ZMod q) i = _
    rw [tree5 _ (mulAt_zc q), arr_mul, cconv_units]
    rfl
  · show arr (tupPoly (zc q) (Refined.idx (B := B) R M 6)) (x : ZMod q) i = _
    rw [tree6 _ (mulAt_zc q), arr_mul, cconv_units]
    rfl
  · show arr (tupPoly (zc q) (Refined.idx (B := B) R M 7)) (x : ZMod q) i = _
    rw [tree7 _ (mulAt_zc q), arr_mul, cconv_units]
    rfl

theorem cnt_kq {q : ℕ} {B k : ℕ} (ix : AtomTuples.Tuple B k → ℕ) {a : ℕ}
    (ha : a.Coprime q) (i : ℕ) :
    Refined.cnt q ix a i = arr (tupPoly (zc q) ix) (ClassQ.kq q a : ZMod q) i := by
  rw [kq_val ha, tupPoly_coeff]

section Tab
variable {q : ℕ} [NeZero q]
theorem laneTabT {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ}
    (hR : resB t q = true) (hM : mulBT t q h kd tr ti = true)
    (hK : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)))
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n0 nw nr na nm : ℕ} {m : ChainG.Len} {IR : ℕ → ChainR.SIn} {IP : ℕ → PIn}
    (O : OrdQT (slotQT t q h kd tr ti hR hM) (chq t) kd tr ti t.J a0 n0 nw nr na nm m (UnitTree.P0c q R B)
      (UnitTree.Wc q R B) (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B) IR IP)
    (Wn : OWin a0 (UnitTree.P0c q R B) (UnitTree.Wc q R B) (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B)
      n0 nw nr na nm)
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk na m k)
      (fun j => compX h kd IR IP m j k) := by
  have hx := x.isLt
  have hix := ix_res hR hx
  have hco := ((resB_spec hR).2 x hx).2.1
  have L := lane_allQ (S := slotQT t q h kd tr ti hR hM) (orthQF hR hF)
    (plan_repT (F := UnitTree.Fk q R M B) (rulesQT_of hR hM hK) O (treeQ q R M B) Wn ha0 o3 o4
      o5 o6 o75)
    (cf := fun k i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ))
    (x0 := kq q (t.res.getD x 0))
    (fun k i => congrArg (fun v : ℕ => (v : ℤ)) (cnt_kq (Refined.idx (B := B) R M k) hco i)) hk1 hk7
  have e2 : ∀ j, kkq t j (kq q (t.res.getD x 0)) = t.kA j x := by
    intro j
    show t.kA j (ixq t (kq q (t.res.getD x 0))) = _
    rw [hix]
  have e3 : (slotQT t q h kd tr ti hR hM).sl (kq q (t.res.getD x 0)) = t.slA x := by
    show t.slA (ixq t (kq q (t.res.getD x 0))) = _
    rw [hix]
  intro l hl
  have e := L l hl
  simp only [e2, e3] at e
  exact e
end Tab

open OrdQD
theorem pa_out {q : ℕ} {R B a0 n : ℕ} (hC : Cov R B a0 n) (r : ℕ) {j : ℕ} (hj : j < a0 ∨ a0 + n ≤ j)
    (x : (ZMod q)ˣ) : Pa q R B r x j = 0 := by
  rw [Pa,ph_count, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro m - ⟨-, hc, -⟩
  have := hC m
  omega
theorem fa_out {q : ℕ} {R M B a0 n : ℕ} (hC : Cov R B a0 n) {j : ℕ} (hj : j < a0 ∨ a0 + n ≤ j) (x : (ZMod q)ˣ) :
    Fk q R M B 1 x j = 0 := by
  unfold Fk
  rw [gcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro t - ⟨ht, -⟩
  have e : Refined.idx (B := B) R M 1 t = Refined.coarse R (AtomTuples.value (t 0)) := rfl
  have := hC (t 0)
  omega
theorem am_out {q : ℕ} {R M B a0 n : ℕ} (hC : Cov R B a0 n) {j : ℕ} (hj : j < a0 ∨ a0 + n + 1 ≤ j)
    (x : (ZMod q)ˣ) : Amc q R M B x j = 0 := by
  unfold Amc
  rw [gcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro t - ⟨ht, -⟩
  have e : Refined.mixT (B := B) R M t = Refined.coarse R (AtomTuples.value (t 0)) +
      (if Nat.mod (Refined.fineBin R (AtomTuples.value (t 0))) 3 = 2 ∧ M ≤ AtomTuples.value (t 0) then 1 else 0) :=
    rfl
  have := hC (t 0)
  split_ifs at e <;> omega
theorem lsh_out {q : ℕ} {R B a0 n : ℕ} (hC : Cov R B a0 n) {j : ℕ} (hj : j < a0 ∨ a0 + n + 1 ≤ j) (x : (ZMod q)ˣ) :
    lshift (Pa q R B 2) x j = 0 := by
  unfold lshift
  split_ifs with h1
  · exact pa_out hC 2 (by omega) x
  · rfl
theorem owin_cov {q : ℕ} {R M B a0 n : ℕ} (hC : Cov R B a0 n) :
    OWin a0 (P0c q R B) (Wc q R B) (R1c q R B) (Fk q R M B 1) (Amc q R M B) n (n + 1) n n (n + 1) where
  l0 := fun j hj x => pa_out hC 0 (Or.inl hj) x
  lw := fun j hj x => by
    have e0 := pa_out (q := q) hC 0 (Or.inl hj) x
    have e1 := pa_out (q := q) hC 1 (Or.inl hj) x
    have e2 := lsh_out (q := q) hC (Or.inl hj) x
    show Pa q R B 0 x j + 2 * Pa q R B 1 x j + 2 * lshift (Pa q R B 2) x j = 0
    omega
  lr := fun j hj x => by
    have e1 := pa_out (q := q) hC 1 (Or.inl hj) x
    have e2 := pa_out (q := q) hC 2 (Or.inl hj) x
    show Pa q R B 1 x j + Pa q R B 2 x j = 0
    omega
  la := fun j hj x => fa_out hC (Or.inl hj) x
  lm := fun j hj x => am_out hC (Or.inl hj) x
  h0 := fun l hl x => pa_out hC 0 (Or.inr (by omega)) x
  hw := fun l hl x => by
    have e0 := pa_out (q := q) hC 0 (j := a0 + l) (Or.inr (by omega)) x
    have e1 := pa_out (q := q) hC 1 (j := a0 + l) (Or.inr (by omega)) x
    have e2 := lsh_out (q := q) hC (j := a0 + l) (Or.inr (by omega)) x
    show Pa q R B 0 x (a0 + l) + 2 * Pa q R B 1 x (a0 + l) + 2 * lshift (Pa q R B 2) x (a0 + l) = 0
    omega
  hr := fun l hl x => by
    have e1 := pa_out (q := q) hC 1 (j := a0 + l) (Or.inr (by omega)) x
    have e2 := pa_out (q := q) hC 2 (j := a0 + l) (Or.inr (by omega)) x
    show Pa q R B 1 x (a0 + l) + Pa q R B 2 x (a0 + l) = 0
    omega
  ha := fun l hl x => fa_out hC (Or.inr (by omega)) x
  hm := fun l hl x => am_out hC (Or.inr (by omega)) x

open S1CntQ

theorem row_iff {q m : ℕ} [NeZero q] (hq2 : Nat.mod q 2 = 1) (hm2 : Nat.mod m 2 = 1)
    (x : (ZMod q)ˣ) : Nat.mod m (2 * q) = 2 * rowQ q x + 1 ↔ (m : ZMod q) = (x : ZMod q) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hv : (x : ZMod q).val < q := ZMod.val_lt _
  have hk : (m : ZMod q) = (x : ZMod q) ↔ Nat.mod m q = (x : ZMod q).val := by
    rw [← ZMod.val_injective q |>.eq_iff, ZMod.val_natCast]
    rfl
  rw [hk]
  have f1 : Nat.mod (Nat.mod m (2 * q)) q = Nat.mod m q := Nat.mod_mod_of_dvd m (dvd_mul_left q 2)
  have f2 : Nat.mod (Nat.mod m (2 * q)) 2 = Nat.mod m 2 := Nat.mod_mod_of_dvd m (dvd_mul_right 2 q)
  have f3 : Nat.mod m (2 * q) < 2 * q := Nat.mod_lt m (by omega)
  have f5 : Nat.mod m q < q := Nat.mod_lt m hq0
  have f4 : Nat.mod m (2 * q) = Nat.mod m q ∨ Nat.mod m (2 * q) = Nat.mod m q + q := by
    by_cases hr : Nat.mod m (2 * q) < q
    · left
      rw [← f1]
      exact (Nat.mod_eq_of_lt hr).symm
    · right
      have g1 : Nat.mod (Nat.mod m (2 * q)) q = Nat.mod (Nat.mod m (2 * q) - q) q :=
        Nat.mod_eq_sub_mod (by omega)
      have g2 : Nat.mod (Nat.mod m (2 * q) - q) q = Nat.mod m (2 * q) - q :=
        Nat.mod_eq_of_lt (show Nat.mod m (2 * q) - q < q by omega)
      omega
  have p1 := mod2_facts (Nat.mod m (2 * q))
  have p2 := mod2_facts (x : ZMod q).val
  have p3 := mod2_facts q
  have p4 := mod2_facts ((x : ZMod q).val + q)
  unfold rowQ
  split_ifs with hp <;> constructor <;> intro hh <;> omega
def cntQ (q R B j : ℕ) (x : (ZMod q)ˣ) : ℕ :=
  (univ.filter (fun m : AtomTuples.Atom B => Refined.fineBin R (AtomTuples.value m) = j ∧
    (AtomTuples.value m : ZMod q) = (x : ZMod q))).card
theorem pa_cntQ (q R B : ℕ) {r : ℕ} (hr : r < 3) (x : (ZMod q)ˣ) (i : ℕ) :
    UnitTree.Pa q R B r x i = cntQ q R B (3 * i + r) x := by
  rw [Pa, PairTree.ph_count]
  unfold cntQ
  congr 1
  apply Finset.filter_congr
  intro m _
  have e1 : Nat.mod (Refined.fineBin R (AtomTuples.value m)) 3 + 3 * (Refined.fineBin R (AtomTuples.value m) / 3) =
      Refined.fineBin R (AtomTuples.value m) := Nat.mod_add_div _ 3
  have e2 : Nat.mod (Refined.fineBin R (AtomTuples.value m)) 3 < 3 := Nat.mod_lt _ (by norm_num)
  show (Nat.mod (Refined.fineBin R (AtomTuples.value m)) 3 = r ∧
      Refined.fineBin R (AtomTuples.value m) / 3 = i ∧ (AtomTuples.value m : ZMod q) = (x : ZMod q)) ↔
    (Refined.fineBin R (AtomTuples.value m) = 3 * i + r ∧ (AtomTuples.value m : ZMod q) = (x : ZMod q))
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨by omega, by omega, h3⟩

theorem cntQ_fcnt {q R B j : ℕ} [NeZero q] (hq2 : Nat.mod q 2 = 1) (hR : 0 < R)
    (hB : 1 ≤ B) (hj : 1 ≤ j) (x : (ZMod q)ˣ) :
    cntQ q R B j x = SegQ.fcntQ q (3 * R) (B + 1) (rowQ q x) j := by
  unfold cntQ SegQ.fcntQ HistCount.cntI SegQ.edgeQ
  rw [← Finset.card_map (⟨fun m : AtomTuples.Atom B => AtomTuples.value m, value_inj⟩ :
    AtomTuples.Atom B ↪ ℕ)]
  refine congrArg Finset.card ?_
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨m, ⟨hb, hc⟩, rfl⟩
    have hv1 : 1 < AtomTuples.value m := m.prop.1
    have hvB : AtomTuples.value m < B + 1 := m.val.isLt
    have hcw : (AtomTuples.value m).Coprime SwarSieve.wheelProd := (cop_wheel _).mp m.prop.2
    have hlo : Edge.ideal (3 * R) j ≤ AtomTuples.value m := (ideal_le_iff hR j (by omega)).mpr (le_of_eq hb.symm)
    have hhi : AtomTuples.value m < Edge.ideal (3 * R) (j + 1) := by
      by_contra hc'
      have := (ideal_le_iff hR (j + 1) (by omega)).mp (Nat.le_of_not_lt hc')
      omega
    refine ⟨⟨le_trans (min_le_left _ _) hlo, lt_min hhi hvB⟩, hcw, ?_⟩
    exact (row_iff hq2 (odd_of_cop hcw) x).mpr hc
  · rintro ⟨⟨hlo, hhi⟩, hcw, hres⟩
    have hcap : y < B + 1 := lt_of_lt_of_le hhi (min_le_right _ _)
    have h2 := ideal_ge_two (show 0 < 3 * R by omega) hj
    have hy1 : 1 < y := by
      have : 2 ≤ min (Edge.ideal (3 * R) j) (B + 1) := le_min h2 (by omega)
      omega
    have hlo' : Edge.ideal (3 * R) j ≤ y := by
      rcases (min_le_iff.mp hlo) with h | h
      · exact h
      · omega
    have hhi' : y < Edge.ideal (3 * R) (j + 1) := lt_of_lt_of_le hhi (min_le_left _ _)
    have hfb1 : j ≤ Refined.fineBin R y := (ideal_le_iff hR j (by omega)).mp hlo'
    have hfb2 : Refined.fineBin R y < j + 1 := by
      by_contra hc'
      have := (ideal_le_iff hR (j + 1) (by omega)).mpr (Nat.le_of_not_lt hc')
      omega
    have hcwh : y.Coprime LogShort.wheel := (cop_wheel y).mpr hcw
    refine ⟨⟨⟨y, hcap⟩, hy1, hcwh⟩, ⟨?_, ?_⟩, rfl⟩
    · show Refined.fineBin R y = j
      omega
    · exact (row_iff hq2 (odd_of_cop hcw) x).mp hres
theorem pa_fcnt {q R B : ℕ} [NeZero q] (hq2 : Nat.mod q 2 = 1) (hR : 0 < R)
    (hB : 1 ≤ B) {r : ℕ} (hr : r < 3) (x : (ZMod q)ˣ) {i : ℕ} (hi : 1 ≤ 3 * i + r) :
    UnitTree.Pa q R B r x i = SegQ.fcntQ q (3 * R) (B + 1) (rowQ q x) (3 * i + r) := by
  rw [pa_cntQ q R B hr x i]
  exact cntQ_fcnt hq2 hR hB hi x

end PrimeAP.UnitTree
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K08 and K10 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP.UnitTree
open Finset PairTree S1DigQ
theorem dig_prjc {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))}
    {cfg : CfgT} {h : ℕ} (S : LinkG.Slot (ZMod q)ˣ h) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    (hR : ClassQ.resB t q = true) (hT : tabB t q ck = true) (hC : cfgB t pm ck cfg = true) {j : ℕ} (hj : j < t.J)
    (hq2 : Nat.mod q 2 = 1) {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B)
    {hb j0 rho p r i : ℕ} (hp : rho ≤ p) (hp2 : p - rho < 2^hb - 1) (hr : r < 3) (hfb : j0 + (p - rho) = 3 * i + r)
    (hi : 1 ≤ 3 * i + r) (b : ℕ) :
    sgnP cfg hb (SegQ.bcnt q (3 * R) (B + 1) hb j0) rho b p (pm.getD j []) =
      LinkG.prjc S (ClassQ.chq t j) (UnitTree.Pa q R B r) i b := by
  rw [sgn_units hR hT hC hj]
  unfold LinkG.prjc LaneG.prj
  have hf : univ.filter (fun u : (ZMod q)ˣ => S.sl u = b) = univ.filter (fun u => ClassQ.slq t u = b) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS u]
  rw [hf]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hc : rho ≤ p ∧ p - rho < 2^hb := ⟨hp, by omega⟩
  have e1 : SegQ.gB hb (SegQ.bcnt q (3 * R) (B + 1) hb j0) rho (S1CntQ.rowQ q u) p =
      SegQ.fcntQ q (3 * R) (B + 1) (S1CntQ.rowQ q u) (3 * i + r) := by
    unfold SegQ.gB
    rw [ite_eq_left hc, S1CntQ.bcnt_lane hp2, hfb]
  rw [e1, pa_fcnt hq2 hR0 hB hr u hi]

section Mono
variable {G : Type*} [CommMonoid G] [DecidableEq G]
theorem arr_atoms (κ : ℕ → G) (R B : ℕ) (P : AtomTuples.Atom B → Prop) [DecidablePred P] (x : G) (j : ℕ) :
    arr (∑ a : AtomTuples.Atom B, if P a then coarseW κ R a else 0) x j =
      (univ.filter (fun a : AtomTuples.Atom B => P a ∧ Refined.coarse R (AtomTuples.value a) = j ∧
        κ (AtomTuples.value a) = x)).card := by
  rw [Finset.card_filter, arr_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hr : P a
  · rw [ite_eq_left hr]
    unfold coarseW
    rw [mono_arr]
    exact if_congr ⟨fun e => ⟨hr, e.1, e.2⟩, fun e => ⟨e.2.1, e.2.2⟩⟩ rfl rfl
  · rw [ite_eq_right hr, ite_eq_right (fun e : P a ∧ Refined.coarse R (AtomTuples.value a) = j ∧
      κ (AtomTuples.value a) = x => hr e.1)]
    exact arr_zero _ _
theorem lo_count (κ : ℕ → G) (R M B : ℕ) (x : G) (j : ℕ) :
    arr (phLo κ R M B) x j = (univ.filter (fun a : AtomTuples.Atom B =>
      (phs R a = 2 ∧ ¬ M ≤ AtomTuples.value a) ∧ Refined.coarse R (AtomTuples.value a) = j ∧
        κ (AtomTuples.value a) = x)).card :=
  arr_atoms κ R B (fun a => phs R a = 2 ∧ ¬ M ≤ AtomTuples.value a) x j
theorem hi_count (κ : ℕ → G) (R M B : ℕ) (x : G) (j : ℕ) :
    arr (phHi κ R M B) x j = (univ.filter (fun a : AtomTuples.Atom B =>
      (phs R a = 2 ∧ M ≤ AtomTuples.value a) ∧ Refined.coarse R (AtomTuples.value a) = j ∧
        κ (AtomTuples.value a) = x)).card :=
  arr_atoms κ R B (fun a => phs R a = 2 ∧ M ≤ AtomTuples.value a) x j
theorem lo_eq (κ : ℕ → G) {R M B L : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * L) ≤ M)
    (hhi : M ≤ Edge.ideal (3 * R) (3 * L + 2)) (x : G) (j : ℕ) :
    arr (phLo κ R M B) x j = if j < L then PairTree.Pa κ R B 2 x j else 0 := by
  rw [lo_count, ph_count]
  by_cases hj : j < L
  · rw [ite_eq_left hj]
    congr 1
    apply Finset.filter_congr
    intro a _
    constructor
    · rintro ⟨⟨h2, _⟩, h3, h4⟩
      exact ⟨h2, h3, h4⟩
    · rintro ⟨h2, h3, h4⟩
      refine ⟨⟨h2, fun hM => ?_⟩, h3, h4⟩
      have hv : 0 < AtomTuples.value a := by
        have h1v : 1 < AtomTuples.value a := a.prop.1
        omega
      have hf := (S1CntQ.ideal_le_iff hR (3 * L) hv).mp (le_trans hlo hM)
      have hb := PArr.fb_two h2 h3
      omega
  · rw [ite_eq_right hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - ⟨⟨h2, hM⟩, h3, -⟩
    apply hM
    have hv : 0 < AtomTuples.value a := by
      have h1v : 1 < AtomTuples.value a := a.prop.1
      omega
    have hb := PArr.fb_two h2 h3
    exact le_trans hhi ((S1CntQ.ideal_le_iff hR (3 * L + 2) hv).mpr (by omega))
theorem hi_eq (κ : ℕ → G) {R M B L : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * L) ≤ M)
    (hhi : M ≤ Edge.ideal (3 * R) (3 * L + 2)) (x : G) (j : ℕ) :
    arr (phHi κ R M B) x j = if L ≤ j then PairTree.Pa κ R B 2 x j else 0 := by
  rw [hi_count, ph_count]
  by_cases hj : L ≤ j
  · rw [ite_eq_left hj]
    congr 1
    apply Finset.filter_congr
    intro a _
    constructor
    · rintro ⟨⟨h2, _⟩, h3, h4⟩
      exact ⟨h2, h3, h4⟩
    · rintro ⟨h2, h3, h4⟩
      refine ⟨⟨h2, ?_⟩, h3, h4⟩
      have hv : 0 < AtomTuples.value a := by
        have h1v : 1 < AtomTuples.value a := a.prop.1
        omega
      have hb := PArr.fb_two h2 h3
      exact le_trans hhi ((S1CntQ.ideal_le_iff hR (3 * L + 2) hv).mpr (by omega))
  · rw [ite_eq_right hj, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro a - ⟨⟨h2, hM⟩, h3, -⟩
    have hv : 0 < AtomTuples.value a := by
      have h1v : 1 < AtomTuples.value a := a.prop.1
      omega
    have hf := (S1CntQ.ideal_le_iff hR (3 * L) hv).mp (le_trans hlo hM)
    have hb := PArr.fb_two h2 h3
    omega
end Mono

theorem fk1_pa (q : ℕ) (R M B : ℕ) (x : (ZMod q)ˣ) (i : ℕ) :
    Fk q R M B 1 x i = Pa q R B 0 x i + Pa q R B 1 x i + Pa q R B 2 x i :=
  coarse_arr (zc q) R M B (x : ZMod q) i
theorem amc_pa (q : ℕ) {R M B L : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * L) ≤ M)
    (hhi : M ≤ Edge.ideal (3 * R) (3 * L + 2)) (x : (ZMod q)ˣ) (i : ℕ) :
    Amc q R M B x i = Pa q R B 0 x i + Pa q R B 1 x i + (if i < L then Pa q R B 2 x i else 0) +
      (if L + 1 ≤ i then Pa q R B 2 x (i - 1) else 0) := by
  show arr (tupPoly (zc q) (Refined.mixT (B := B) R M)) (x : ZMod q) i = _
  rw [mix_arr, lo_eq (zc q) hR hlo hhi (x : ZMod q) i]
  unfold PairTree.lshift Pa
  by_cases h1 : 1 ≤ i
  · rw [ite_eq_left h1, hi_eq (zc q) hR hlo hhi (x : ZMod q) (i - 1)]
    by_cases h2 : L ≤ i - 1
    · rw [ite_eq_left h2, ite_eq_left (show L + 1 ≤ i by omega)]
    · rw [ite_eq_right h2, ite_eq_right (show ¬ (L + 1 ≤ i) by omega)]
  · rw [ite_eq_right h1, ite_eq_right (show ¬ (L + 1 ≤ i) by omega)]
def TPa (q : ℕ) [NeZero q] (R B r i : ℕ) : ℕ := ∑ x : (ZMod q)ˣ, Pa q R B r x i
theorem tot_p0 (q : ℕ) [NeZero q] (R B i : ℕ) : ∑ x : (ZMod q)ˣ, P0c q R B x i = TPa q R B 0 i := rfl
theorem tot_wc (q : ℕ) [NeZero q] (R B i : ℕ) :
    ∑ x : (ZMod q)ˣ, Wc q R B x i =
      TPa q R B 0 i + 2 * TPa q R B 1 i + 2 * (if 1 ≤ i then TPa q R B 2 (i - 1) else 0) := by
  have e : ∀ x : (ZMod q)ˣ, Wc q R B x i = Pa q R B 0 x i + 2 * Pa q R B 1 x i +
      2 * (if 1 ≤ i then Pa q R B 2 x (i - 1) else 0) := fun x => rfl
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, PArr.sum_ite]
  rfl
theorem tot_r1 (q : ℕ) [NeZero q] (R B i : ℕ) :
    ∑ x : (ZMod q)ˣ, R1c q R B x i = TPa q R B 1 i + TPa q R B 2 i := by
  have e : ∀ x : (ZMod q)ˣ, R1c q R B x i = Pa q R B 1 x i + Pa q R B 2 x i := fun x => rfl
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib]
  rfl
theorem tot_fk1 (q : ℕ) [NeZero q] (R M B i : ℕ) :
    ∑ x : (ZMod q)ˣ, Fk q R M B 1 x i = TPa q R B 0 i + TPa q R B 1 i + TPa q R B 2 i := by
  rw [Finset.sum_congr rfl (fun x _ => fk1_pa q R M B x i), Finset.sum_add_distrib, Finset.sum_add_distrib]
  rfl
theorem tot_amc (q : ℕ) [NeZero q] {R M B L : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * L) ≤ M)
    (hhi : M ≤ Edge.ideal (3 * R) (3 * L + 2)) (i : ℕ) :
    ∑ x : (ZMod q)ˣ, Amc q R M B x i = TPa q R B 0 i + TPa q R B 1 i +
      (if i < L then TPa q R B 2 i else 0) + (if L + 1 ≤ i then TPa q R B 2 (i - 1) else 0) := by
  rw [Finset.sum_congr rfl (fun x _ => amc_pa q hR hlo hhi x i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, PArr.sum_ite, PArr.sum_ite]
  rfl
theorem tpa_out {q : ℕ} [NeZero q] {R B a0 n : ℕ} (hC : OrdQD.Cov R B a0 n) (r : ℕ) {i : ℕ}
    (hi : i < a0 ∨ a0 + n ≤ i) : TPa q R B r i = 0 :=
  Finset.sum_eq_zero (fun x _ => pa_out hC r hi x)

open PArr
theorem pa_zero_win {q : ℕ} {R B lo hi : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) lo ≤ 43)
    (hhi : B + 1 ≤ Edge.ideal (3 * R) hi) {r i : ℕ} (hr : r < 3) (hj : 3 * i + r < lo ∨ hi ≤ 3 * i + r)
    (x : (ZMod q)ˣ) : UnitTree.Pa q R B r x i = 0 := by
  rw [pa_cntQ q R B hr x i]
  unfold cntQ
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro m - ⟨hb, -⟩
  have h43 := S1CntQ.atom_ge m
  have hvB : AtomTuples.value m < B + 1 := m.val.isLt
  have f1 : lo ≤ Refined.fineBin R (AtomTuples.value m) :=
    (S1CntQ.ideal_le_iff hR lo (by omega)).mp (le_trans hlo h43)
  have f2 : Refined.fineBin R (AtomTuples.value m) < hi := by
    by_contra hc
    have := (S1CntQ.ideal_le_iff hR hi (by omega)).mpr (Nat.le_of_not_lt hc)
    omega
  omega

theorem tpa_win {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} (hres : ClassQ.resB t q = true) {us : List ℕ}
    (hp : ((List.range t.nc).map (fun x => S1DigQ.rowI q (t.res.getD x 0))).Perm us)
    (hq2 : Nat.mod q 2 = 1) {R B Rf capf lo hi a0 : ℕ} (hR : 0 < R) (hB : 1 ≤ B)
    (hRf : 3 * R = Rf) (hcap : B + 1 = capf) (hlo1 : 1 ≤ lo) (hlo : Edge.ideal (3 * R) lo ≤ 43)
    (hhi : B + 1 ≤ Edge.ideal (3 * R) hi) {r : ℕ} (hr : r < 3) (l : ℕ) :
    UnitTree.TPa q R B r (a0 + l) = winF (dT q Rf capf us) lo hi a0 (3 * l + r) := by
  subst hRf hcap
  unfold TPa winF
  by_cases hw : lo ≤ 3 * a0 + (3 * l + r) ∧ 3 * a0 + (3 * l + r) < hi
  · rw [ite_eq_left hw]
    have e1 : ∀ x : (ZMod q)ˣ, UnitTree.Pa q R B r x (a0 + l) =
        SegQ.fcntQ q (3 * R) (B + 1) (S1CntQ.rowQ q x) (3 * a0 + (3 * l + r)) := fun x => by
      have hi1 : 1 ≤ 3 * (a0 + l) + r := by omega
      rw [pa_fcnt hq2 hR hB hr x hi1, show 3 * (a0 + l) + r = 3 * a0 + (3 * l + r) by omega]
    rw [Finset.sum_congr rfl (fun x _ => e1 x)]
    exact sum_units_us hres hp (fun a => SegQ.fcntQ q (3 * R) (B + 1) a (3 * a0 + (3 * l + r)))
  · rw [ite_eq_right hw]
    apply Finset.sum_eq_zero
    intro x _
    exact pa_zero_win hR hlo hhi hr (by omega) x

open LinkG ChainLinkG ChainLinkCG ChainLinkTA ClassQ LaneQ LaneQT OrdQD
theorem laneTabTD {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ}
    (hR : resB t q = true) (hM : mulBT t q h kd tr ti = true)
    (hK : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)))
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n : ℕ} {m : ChainG.Len} {IP : ℕ → PIn} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)))
    (hT : ∀ j < t.J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
      (IP j).T = ctQ (slotQT t q h kd tr ti hR hM) (chq t j) (chi kd (chq t) j) a0 (UnitTree.P0c q R B)
        (UnitTree.Wc q R B) (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B))
    (ac : ∀ j < t.J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 →
      ATChain h (cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) (cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
        n (n + 1) n n (n + 1) m (IP j).T (IP j).X)
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk n m k)
      (fun j => compX h kd (fun j => irQ (slotQT t q h kd tr ti hR hM) (chq t j) a0 n (UnitTree.P0c q R B)
        (UnitTree.Wc q R B) (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B)) IP m j k) :=
  laneTabT hR hM hK hF (ordQT_of hT ac) (owin_cov (S1CntQ.cov_of_edges hR0 hlo hhi)) ha0 o3 o4 o5 o6 o75 x
    hk1 hk7

end PrimeAP.UnitTree
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K06, K10 and K11 (Apache-2.0). -/
noncomputable section
open CutSound

namespace PrimeAP.UnitTree
open LinkG ChainLinkG ChainLinkCG ChainLinkTA ClassQ LaneQ LaneQT OrdQD
variable {q : ℕ} [NeZero q]
theorem laneTab {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ}
    (hR : resB t q = true) (hM : mulB t q h kd = true) (hK : kdB kd t.J = true)
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n0 nw nr na nm : ℕ} {m : ChainG.Len} {IR : ℕ → ChainR.SIn} {IP : ℕ → PIn}
    (O : OrdQ (slotQ t q h kd hR hM) (chq t) kd t.J a0 n0 nw nr na nm m (UnitTree.P0c q R B) (UnitTree.Wc q R B)
      (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B) IR IP)
    (Wn : OWin a0 (UnitTree.P0c q R B) (UnitTree.Wc q R B) (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B)
      n0 nw nr na nm)
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk na m k)
      (fun j => compX h kd IR IP m j k) := by
  have hx := x.isLt
  have hix := ix_res hR hx
  have hco := ((resB_spec hR).2 x hx).2.1
  have L := lane_allQ (S := slotQ t q h kd hR hM) (orthQF hR hF)
    (plan_rep (F := UnitTree.Fk q R M B) (rulesQ_of hR hM hK) O (treeQ q R M B) Wn ha0 o3 o4 o5
      o6 o75)
    (cf := fun k i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ))
    (x0 := kq q (t.res.getD x 0))
    (fun k i => congrArg (fun v : ℕ => (v : ℤ)) (cnt_kq (Refined.idx (B := B) R M k) hco i)) hk1 hk7
  have e2 : ∀ j, kkq t j (kq q (t.res.getD x 0)) = t.kA j x := by
    intro j
    show t.kA j (ixq t (kq q (t.res.getD x 0))) = _
    rw [hix]
  have e3 : (slotQ t q h kd hR hM).sl (kq q (t.res.getD x 0)) = t.slA x := by
    show t.slA (ixq t (kq q (t.res.getD x 0))) = _
    rw [hix]
  intro l hl
  have e := L l hl
  simp only [e2, e3] at e
  exact e

theorem laneTabD {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ}
    (hR : resB t q = true) (hM : mulB t q h kd = true) (hK : kdB kd t.J = true)
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n : ℕ} {m : ChainG.Len} {IP : ℕ → PIn} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)))
    (hT : ∀ j < t.J, kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 →
      (IP j).T = ctQ (slotQ t q h kd hR hM) (chq t j) (chq t (j + 1)) a0 (UnitTree.P0c q R B) (UnitTree.Wc q R B)
        (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B))
    (ag : ∀ j < t.J, kd.getD j 0 = 1 → AChain h (-1) 0 n (n + 1) n n (n + 1) m (IP j).T (IP j).X)
    (ae : ∀ j < t.J, kd.getD j 0 = 3 → AChain h (-1) (-1) n (n + 1) n n (n + 1) m (IP j).T (IP j).X)
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk n m k)
      (fun j => compX h kd (fun j => irQ (slotQ t q h kd hR hM) (chq t j) a0 n (UnitTree.P0c q R B) (UnitTree.Wc q R B)
        (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B)) IP m j k) :=
  laneTab hR hM hK hF (ordQ_of hT ag ae) (owin_cov (S1CntQ.cov_of_edges hR0 hlo hhi)) ha0 o3 o4 o5 o6 o75 x
    hk1 hk7
end PrimeAP.UnitTree

namespace PrimeAP.LanePlan
open CutSound.Layout LinkG ChainLinkG ChainLinkCG ChainLinkTA ClassQ LaneQ LaneQT OrdQD
def aLev (h : ℕ) (p q : ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) : PLev :=
  let r2 : ℕ → ℕ → ℤ := fun l s => rmul h n0 nw 1 0 p T.P0re T.P0im T.Wre T.Wim l s +
    rmul h nr (1 + nr) 1 0 p T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
  let i2 : ℕ → ℕ → ℤ := fun l s => rmul h n0 nw 0 1 q T.P0re T.P0im T.Wre T.Wim l s +
    rmul h nr (1 + nr) 0 1 q T.R1re T.R1im (lsh T.R1re) (lsh T.R1im) l s
  let r4 : ℕ → ℕ → ℤ := fun l s => rmul h m.m4 m.m4 1 0 p r2 i2 r2 i2 l s
  let i4 : ℕ → ℕ → ℤ := fun l s => rmul h m.m4 m.m4 0 1 q r2 i2 r2 i2 l s
  let r5 : ℕ → ℕ → ℤ := fun l s => rmul h m.m4 (1 + na) 1 0 p r4 i4 (lsh T.Are) (lsh T.Aim) l s
  let i5 : ℕ → ℕ → ℤ := fun l s => rmul h m.m4 (1 + na) 0 1 q r4 i4 (lsh T.Are) (lsh T.Aim) l s
  { r2 := r2
    r3 := fun l s => rmul h m.m2 nm 1 0 p r2 i2 T.Amre T.Amim l s
    r4 := r4
    r5 := r5
    r6 := fun l s => rmul h m.m6 m.m6 1 0 p r4 i4 r2 i2 l s
    r7 := fun l s => rmul h m.m7 m.m7 1 0 p r5 i5 r2 i2 l s
    i2 := i2
    i3 := fun l s => rmul h m.m2 nm 0 1 q r2 i2 T.Amre T.Amim l s
    i4 := i4
    i5 := i5
    i6 := fun l s => rmul h m.m6 m.m6 0 1 q r4 i4 r2 i2 l s
    i7 := fun l s => rmul h m.m7 m.m7 0 1 q r5 i5 r2 i2 l s }
theorem aLev_achain (h : ℕ) (p q : ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) :
    AChain h p q n0 nw nr na nm m T (aLev h p q n0 nw nr na nm m T) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
def qOf (k : ℕ) : ℤ := if k = 3 then -1 else 0
theorem qOf_of_one {k : ℕ} (hk : k = 1) : qOf k = 0 := by
  subst hk
  rfl
theorem qOf_of_three {k : ℕ} (hk : k = 3) : qOf k = -1 := by
  subst hk
  rfl
def pPlan (h : ℕ) (kd : List ℕ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT) (j : ℕ) : PIn :=
  ⟨T j, aLev h (-1) (qOf (kd.getD j 0)) n0 nw nr na nm m (T j)⟩
theorem pPlan_T (h : ℕ) (kd : List ℕ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT) (j : ℕ) :
    (pPlan h kd n0 nw nr na nm m T j).T = T j := rfl
theorem pPlan_ag (h : ℕ) (kd : List ℕ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT) {j : ℕ}
    (hk : kd.getD j 0 = 1) :
    AChain h (-1) 0 n0 nw nr na nm m (pPlan h kd n0 nw nr na nm m T j).T (pPlan h kd n0 nw nr na nm m T j).X := by
  have e : pPlan h kd n0 nw nr na nm m T j = ⟨T j, aLev h (-1) 0 n0 nw nr na nm m (T j)⟩ := by
    unfold pPlan
    rw [qOf_of_one hk]
  rw [e]
  exact aLev_achain h (-1) 0 n0 nw nr na nm m (T j)
theorem pPlan_ae (h : ℕ) (kd : List ℕ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT) {j : ℕ}
    (hk : kd.getD j 0 = 3) :
    AChain h (-1) (-1) n0 nw nr na nm m (pPlan h kd n0 nw nr na nm m T j).T
      (pPlan h kd n0 nw nr na nm m T j).X := by
  have e : pPlan h kd n0 nw nr na nm m T j = ⟨T j, aLev h (-1) (-1) n0 nw nr na nm m (T j)⟩ := by
    unfold pPlan
    rw [qOf_of_three hk]
  rw [e]
  exact aLev_achain h (-1) (-1) n0 nw nr na nm m (T j)
def pPlanQ (t : Pilot.NodesL.Tab) (q h : ℕ) [NeZero q] (kd : List ℕ) (hR : resB t q = true)
    (hM : mulB t q h kd = true) (R M B a0 n : ℕ) (m : ChainG.Len) : ℕ → PIn :=
  pPlan h kd n (n + 1) n n (n + 1) m (fun j => ctQ (slotQ t q h kd hR hM) (chq t j) (chq t (j + 1)) a0
    (UnitTree.P0c q R B) (UnitTree.Wc q R B) (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B))
section Tab
variable {q : ℕ} [NeZero q]
theorem laneTabC {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ}
    (hR : resB t q = true) (hM : mulB t q h kd = true) (hK : kdB kd t.J = true)
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n : ℕ} {m : ChainG.Len} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)))
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (bsk a0 k) (mlk n m k)
      (fun j => compX h kd (fun j => irQ (slotQ t q h kd hR hM) (chq t j) a0 n (UnitTree.P0c q R B) (UnitTree.Wc q R B)
        (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B)) (pPlanQ t q h kd hR hM R M B a0 n m) m j k) :=
  UnitTree.laneTabD (IP := pPlanQ t q h kd hR hM R M B a0 n m) hR hM hK hF hR0 hlo hhi (fun _ _ _ => rfl)
    (fun _ _ hk => pPlan_ag h kd n (n + 1) n n (n + 1) m _ hk)
    (fun _ _ hk => pPlan_ae h kd n (n + 1) n n (n + 1) m _ hk) ha0 o3 o4 o5 o6 o75 x hk1 hk7
end Tab
end PrimeAP.LanePlan
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K11 (Apache-2.0). -/
noncomputable section
open CutSound
namespace PrimeAP.PWordW5
open Finset CutSound.Word CutSound.SegQ CutSound.PWordSeg CutSound.PArr PrimeAP.PWordKind
theorem sumF_sumB (F : ℕ → ℕ → ℕ) (b J : ℕ) (ng : Bool) : ∀ es : List (ℕ × ℕ × Bool),
    sumF F b J ng es = sumB 1 (fun a _ => F a J) 0 b 0 ng es
  | [] => rfl
  | (a, c, g) :: r => by
    have e : gB 1 (fun a _ => F a J) 0 a 0 = F a J := by
      unfold gB
      rw [ite_eq_left (show (0:ℕ) ≤ 0 ∧ 0 - 0 < 2 ^ 1 by norm_num)]
    simp only [sumF, sumB]
    rw [e, sumF_sumB F b J ng r]
theorem sgn_glob {q : ℕ} [NeZero q] {t : Pilot.NodesL.Tab} {pm : List (List ℕ)} {ck : List (List (ℕ × ℕ × ℤ))}
    {cfg : S1DigQ.CfgT} {h : ℕ} (S : LinkG.Slot (ZMod q)ˣ h) (hS : ∀ u, S.sl u = ClassQ.slq t u)
    (hR : ClassQ.resB t q = true) (hT : S1DigQ.tabB t q ck = true) (hC : S1DigQ.cfgB t pm ck cfg = true)
    {j i : ℕ} (hj : j < t.J) (hpm : pm.getD j [] = [i]) (hq2 : Nat.mod q 2 = 1)
    {R B : ℕ} (hR0 : 0 < R) (hB : 1 ≤ B) {r L : ℕ} (hr : r < 3) (hJ : 1 ≤ 3 * L + r) (b : ℕ) :
    ((sumF (fcntQ q (3 * R) (B + 1)) b (3 * L + r) false (S1DigQ.ent cfg i) : ℕ) : ℤ) -
      ((sumF (fcntQ q (3 * R) (B + 1)) b (3 * L + r) true (S1DigQ.ent cfg i) : ℕ) : ℤ) =
      LinkG.prjc S (ClassQ.chq t j) (UnitTree.Pa q R B r) L b := by
  have h1 := S1DigQ.sgn_units hR hT hC hj 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0
  rw [hpm] at h1
  have e0 : S1DigQ.sgnP cfg 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 [i] =
      ((sumB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 false (S1DigQ.ent cfg i) : ℕ) : ℤ) -
        ((sumB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 b 0 true (S1DigQ.ent cfg i) : ℕ) : ℤ) := by
    simp only [S1DigQ.sgnP, add_zero]
  rw [sumF_sumB, sumF_sumB, ← e0, h1]
  unfold LinkG.prjc LaneG.prj
  have hf : univ.filter (fun u : (ZMod q)ˣ => S.sl u = b) = univ.filter (fun u => ClassQ.slq t u = b) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS u]
  rw [hf]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have e1 : gB 1 (fun a _ => fcntQ q (3 * R) (B + 1) a (3 * L + r)) 0 (S1CntQ.rowQ q u) 0 =
      fcntQ q (3 * R) (B + 1) (S1CntQ.rowQ q u) (3 * L + r) := by
    unfold gB
    rw [ite_eq_left (show (0:ℕ) ≤ 0 ∧ 0 - 0 < 2 ^ 1 by norm_num)]
  rw [e1, UnitTree.pa_fcnt hq2 hR0 hB hr u hJ]
theorem sumF_le (F : ℕ → ℕ → ℕ) {q b J : ℕ} (hF : ∀ a < q, F a J < 64) (ng : Bool) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.1 < q) → sumF F b J ng es ≤ 63 * SegPSem.cntS b ng es
  | [], _ => Nat.zero_le _
  | (a, c, g) :: r, he => by
    have h1 := @sumF_le F q b J hF ng r (fun e he' => he e (List.mem_cons_of_mem _ he'))
    have h2 := hF a (he (a, c, g) List.mem_cons_self)
    show (if c = b ∧ g = ng then F a J else 0) + sumF F b J ng r ≤
      63 * ((if c = b ∧ g = ng then 1 else 0) + SegPSem.cntS b ng r)
    split_ifs <;> omega
theorem cntS_zero {hs b : ℕ} (ng : Bool) (hb : hs ≤ b) :
    ∀ es : List (ℕ × ℕ × Bool), (∀ e ∈ es, e.2.1 < hs) → SegPSem.cntS b ng es = 0
  | [], _ => rfl
  | (a, c, g) :: r, he => by
    have h1 := cntS_zero ng hb r (fun e he' => he e (List.mem_cons_of_mem _ he'))
    have h2 : c < hs := he (a, c, g) List.mem_cons_self
    show (if c = b ∧ g = ng then 1 else 0) + SegPSem.cntS b ng r = 0
    rw [ite_eq_right (fun hh : c = b ∧ g = ng => absurd hh.1 (by omega)), h1, Nat.add_zero]
theorem digF_lt {q hs w fs mode : ℕ} {es : List (ℕ × ℕ × Bool)}
    (hX : SegPSem.partOk q (hs, w, fs, mode, 1, es) = true) {F : ℕ → ℕ → ℕ} {J : ℕ}
    (hF : ∀ a < q, F a J < 64) (b : ℕ) :
    digF fs 1 F es b J < 2 ^ fs ∧ sumF F b J true es ≤ 2 ^ (fs - 1) := by
  obtain ⟨hfs8, _, _, _, hes, hslot⟩ := SegPSem.partOk_iff hX
  have hrows : ∀ e ∈ es, e.1 < q := fun e he => (hes e he).1
  have hP := sumF_le F hF false es hrows (b := b)
  have hN := sumF_le F hF true es hrows (b := b)
  have hpow : 2 ^ fs = 2 ^ (fs - 1) + 2 ^ (fs - 1) := by
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  unfold digF
  rw [ite_eq_right (show ¬ ((1:ℕ) = 0) by norm_num)]
  by_cases hb : b < hs
  · have hsb := (SegPSem.slot_bounds (hslot b hb)).2 (by norm_num)
    constructor <;> omega
  · have z0 := cntS_zero false (Nat.le_of_not_lt hb) es (fun e he => (hes e he).2)
    have z1 := cntS_zero true (Nat.le_of_not_lt hb) es (fun e he => (hes e he).2)
    have hp1 : 0 < 2 ^ (fs - 1) := Nat.two_pow_pos (fs - 1)
    constructor <;> omega
theorem digF_int {fs : ℕ} {F : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} {b J : ℕ}
    (hle : sumF F b J true es ≤ 2 ^ (fs - 1)) :
    ((digF fs 1 F es b J : ℕ) : ℤ) =
      ((sumF F b J false es : ℕ) : ℤ) - ((sumF F b J true es : ℕ) : ℤ) + 2 ^ (fs - 1) := by
  unfold digF
  rw [ite_eq_right (show ¬ ((1:ℕ) = 0) by norm_num)]
  have h2 : sumF F b J true es ≤ sumF F b J false es + 2 ^ (fs - 1) := by omega
  rw [Nat.cast_sub h2, Nat.cast_add]
  push_cast
  ring
section Segs
variable {α : Type*}
theorem win64 (hh jj vv : α → ℕ) {q R cap a0 pre hs w fs bia : ℕ} {es : List (ℕ × ℕ × Bool)} :
    ∀ (sl : List α) (j : ℕ), contig hh jj j sl = true →
      (∀ x ∈ sl, SegOK q R cap a0 pre hs w fs bia es (hh x) (jj x) (vv x)) →
      ∀ J, j ≤ J → J < endJ hh j sl → ∀ a < q, fcntQ q R cap a J < 64
  | [], j, _, _, J, h1, h2 => by
    have e : endJ hh j ([] : List α) = j := rfl
    omega
  | x :: r, j, hc, hP, J, h1, h2 => by
    simp only [contig, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨hjx, hc'⟩ := hc
    have hPx := hP x List.mem_cons_self
    rw [hjx] at hPx
    have e2 : j + (1 <<< hh x) - 1 = j + (2 ^ hh x - 1) := by
      have hp := Nat.two_pow_pos (hh x)
      rw [Nat.one_shiftLeft]
      omega
    rw [endJ_cons, e2] at h2
    rw [e2] at hc'
    by_cases hj : J < j + (2 ^ hh x - 1)
    · intro a ha
      have hi : J - j < 2 ^ hh x - 1 := by omega
      have e : fcntQ q R cap a J = bcnt q R cap (hh x) j a (J - j) := by
        unfold bcnt
        rw [ite_eq_left hi, show j + (J - j) = J by omega]
      rw [e]
      exact hPx.c64 a ha (J - j) (by omega)
    · exact win64 hh jj vv r (j + (2 ^ hh x - 1)) hc' (fun y hy => hP y (List.mem_cons_of_mem _ hy)) J
        (by omega) h2
end Segs
theorem phi_eq {fs lo hi a0 : ℕ} {F : ℕ → ℕ → ℕ} {es : List (ℕ × ℕ × Bool)} {Ψ : ℕ → ℕ → ℕ → ℤ} {r b : ℕ}
    (hN : ∀ J, lo ≤ J → J < hi → sumF F b J true es ≤ 2 ^ (fs - 1))
    (hP : ∀ L, lo ≤ 3 * L + r → 3 * L + r < hi →
      ((sumF F b (3 * L + r) false es : ℕ) : ℤ) - ((sumF F b (3 * L + r) true es : ℕ) : ℤ) = Ψ r L b)
    (hZ : ∀ L, (3 * L + r < lo ∨ hi ≤ 3 * L + r) → Ψ r L b = 0) (l : ℕ) :
    pZ (digF fs 1 F es) lo hi a0 r l b - pZ (fun _ _ => 1 <<< (fs - 1)) lo hi a0 r l b = Ψ r (a0 + l) b := by
  unfold pZ pW winD
  have e : 3 * a0 + (3 * l + r) = 3 * (a0 + l) + r := by ring
  rw [e]
  by_cases hw : lo ≤ 3 * (a0 + l) + r ∧ 3 * (a0 + l) + r < hi
  · rw [ite_eq_left hw, ite_eq_left hw, digF_int (hN _ hw.1 hw.2), Nat.one_shiftLeft, ← hP (a0 + l) hw.1 hw.2]
    push_cast
    ring
  · rw [ite_eq_right hw, ite_eq_right hw, hZ (a0 + l) (by omega)]
    simp
theorem enc_congr (B : ℤ) (h n : ℕ) {a c : ℕ → ℕ → ℤ} (e : ∀ l s, s < h → a l s = c l s) :
    Layout.enc B h n a = Layout.enc B h n c := by
  unfold Layout.enc
  apply Layout.gword_congr
  intro l _
  rw [Layout.gword_congr B h (fun s hs => e l s hs)]
theorem winD_lt' {D : ℕ → ℕ → ℕ} {fs lo hi : ℕ} (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (j b : ℕ) :
    winD D lo hi j b < 2 ^ fs := by
  unfold winD
  split_ifs with h
  · exact hD b j h.1 h.2
  · exact Nat.two_pow_pos fs
theorem wrepW' {hs w fs S lm p0 rt k n a0 lo hi : ℕ} {s : Bool} {D : ℕ → ℕ → ℕ}
    (X : (ℕ → ℕ → ℕ → ℤ) → ℕ → ℕ → ℤ) (hhs : 0 < hs) (hw : 0 < w) (hfs : 0 < fs) (hS : 2 ≤ S)
    (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hK : ∀ φ : ℕ → ℕ → ℕ → ℕ, (∀ r l b, φ r l b < 2 ^ fs) → (∀ r l b, S ≤ l → φ r l b = 0) →
      ((Pilot.WordsP.kindS (2 * hs * w) S (Pilot.WordsP.dmask hs w fs) fs lm k [fw w hs fs S φ] : ℕ) : ℤ) =
        Layout.enc ((2:ℤ) ^ w) hs n (X (fun r l b => (φ r l b : ℤ))))
    (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt k 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs n (fun l b => X (pZ D lo hi a0) l b -
          X (pZ (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0) l b)) := by
  have hB := bias_fw (c := 1 <<< (fs - 1)) a0 hhs hw hfs hS hp0 hrt
  have hF := hK (pW D lo hi a0) (fun r l b => winD_lt' hD _ _) (fun r l b hl => winD_hi (by omega))
  have hBk := hK (pW (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0)
    (fun r l b => winD_lt (fun _ _ => c_lt hfs) _ _ _ _) (fun r l b hl => winD_hi (by omega))
  exact wrep_of hF (by rw [hB]; exact hBk)
section Prj
variable {G : Type*}
theorem sum_iteZ (s : Finset G) (c : Prop) [Decidable c] (f : G → ℤ) :
    ∑ x ∈ s, (if c then f x else 0) = if c then ∑ x ∈ s, f x else 0 := by
  by_cases hc : c
  · simp only [ite_eq_left hc]
  · simp only [ite_eq_right hc, Finset.sum_const_zero]
variable {q : ℕ} [NeZero q] {h : ℕ}
theorem prjc_wc (S : LinkG.Slot (ZMod q)ˣ h) (c : (ZMod q)ˣ → ℤ) (R B L b : ℕ) :
    LinkG.prjc S c (UnitTree.Wc q R B) L b = LinkG.prjc S c (UnitTree.Pa q R B 0) L b +
      2 * LinkG.prjc S c (UnitTree.Pa q R B 1) L b +
      2 * (if 1 ≤ L then LinkG.prjc S c (UnitTree.Pa q R B 2) (L - 1) b else 0) := by
  unfold LinkG.prjc LaneG.prj
  have e : ∀ x : (ZMod q)ˣ, c x * ((UnitTree.Wc q R B x L : ℕ) : ℤ) = c x * ((UnitTree.Pa q R B 0 x L : ℕ) : ℤ) +
      2 * (c x * ((UnitTree.Pa q R B 1 x L : ℕ) : ℤ)) +
      2 * (if 1 ≤ L then c x * ((UnitTree.Pa q R B 2 x (L - 1) : ℕ) : ℤ) else 0) := fun x => by
    show c x * ((UnitTree.Pa q R B 0 x L + 2 * UnitTree.Pa q R B 1 x L +
      2 * (if 1 ≤ L then UnitTree.Pa q R B 2 x (L - 1) else 0) : ℕ) : ℤ) = _
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun x _ => e x)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_iteZ]
theorem prjc_r1 (S : LinkG.Slot (ZMod q)ˣ h) (c : (ZMod q)ˣ → ℤ) (R B L b : ℕ) :
    LinkG.prjc S c (UnitTree.R1c q R B) L b =
      LinkG.prjc S c (UnitTree.Pa q R B 1) L b + LinkG.prjc S c (UnitTree.Pa q R B 2) L b := by
  unfold LinkG.prjc LaneG.prj
  have e : ∀ x : (ZMod q)ˣ, c x * ((UnitTree.R1c q R B x L : ℕ) : ℤ) =
      c x * ((UnitTree.Pa q R B 1 x L : ℕ) : ℤ) + c x * ((UnitTree.Pa q R B 2 x L : ℕ) : ℤ) := fun x => by
    show c x * ((UnitTree.Pa q R B 1 x L + UnitTree.Pa q R B 2 x L : ℕ) : ℤ) = _
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib]
theorem prjc_fk1 (S : LinkG.Slot (ZMod q)ˣ h) (c : (ZMod q)ˣ → ℤ) (R M B L b : ℕ) :
    LinkG.prjc S c (UnitTree.Fk q R M B 1) L b = LinkG.prjc S c (UnitTree.Pa q R B 0) L b +
      LinkG.prjc S c (UnitTree.Pa q R B 1) L b + LinkG.prjc S c (UnitTree.Pa q R B 2) L b := by
  unfold LinkG.prjc LaneG.prj
  have e : ∀ x : (ZMod q)ˣ, c x * ((UnitTree.Fk q R M B 1 x L : ℕ) : ℤ) =
      c x * ((UnitTree.Pa q R B 0 x L : ℕ) : ℤ) + c x * ((UnitTree.Pa q R B 1 x L : ℕ) : ℤ) +
        c x * ((UnitTree.Pa q R B 2 x L : ℕ) : ℤ) := fun x => by
    rw [UnitTree.fk1_pa q R M B x L]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_add_distrib, Finset.sum_add_distrib]
theorem prjc_amc (S : LinkG.Slot (ZMod q)ˣ h) (c : (ZMod q)ˣ → ℤ) {R M B Lm : ℕ} (hR : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * Lm) ≤ M) (hhi : M ≤ Edge.ideal (3 * R) (3 * Lm + 2)) (L b : ℕ) :
    LinkG.prjc S c (UnitTree.Amc q R M B) L b = LinkG.prjc S c (UnitTree.Pa q R B 0) L b +
      LinkG.prjc S c (UnitTree.Pa q R B 1) L b +
      (if L < Lm then LinkG.prjc S c (UnitTree.Pa q R B 2) L b else 0) +
      (if Lm + 1 ≤ L then LinkG.prjc S c (UnitTree.Pa q R B 2) (L - 1) b else 0) := by
  unfold LinkG.prjc LaneG.prj
  have e : ∀ x : (ZMod q)ˣ, c x * ((UnitTree.Amc q R M B x L : ℕ) : ℤ) =
      c x * ((UnitTree.Pa q R B 0 x L : ℕ) : ℤ) + c x * ((UnitTree.Pa q R B 1 x L : ℕ) : ℤ) +
        (if L < Lm then c x * ((UnitTree.Pa q R B 2 x L : ℕ) : ℤ) else 0) +
        (if Lm + 1 ≤ L then c x * ((UnitTree.Pa q R B 2 x (L - 1) : ℕ) : ℤ) else 0) := fun x => by
    rw [UnitTree.amc_pa q hR hlo hhi x L]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl (fun x _ => e x)]
  simp only [Finset.sum_add_distrib, sum_iteZ]
end Prj
section Lanes
variable {Ψp Ψb Ψ : ℕ → ℕ → ℕ → ℤ} {a0 hs : ℕ}
theorem lane_kA0 (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b) (l b : ℕ) (hb : b < hs) :
    kA0 Ψp l b - kA0 Ψb l b = Ψ 0 (a0 + l) b := by
  unfold kA0
  exact hΦ 0 (by norm_num) l b hb
theorem lane_kA1 (ha0 : 1 ≤ a0) (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b)
    (hZ : ∀ b, Ψ 2 (a0 - 1) b = 0) (l b : ℕ) (hb : b < hs) :
    kA1 Ψp l b - kA1 Ψb l b = Ψ 0 (a0 + l) b + 2 * Ψ 1 (a0 + l) b +
      2 * (if 1 ≤ a0 + l then Ψ 2 (a0 + l - 1) b else 0) := by
  have e0 := hΦ 0 (by norm_num) l b hb
  have e1 := hΦ 1 (by norm_num) l b hb
  unfold kA1
  rw [ite_eq_left (show 1 ≤ a0 + l by omega)]
  by_cases h1 : 1 ≤ l
  · have e2 := hΦ 2 (by norm_num) (l - 1) b hb
    rw [ite_eq_left h1, ite_eq_left h1, show a0 + l - 1 = a0 + (l - 1) by omega]
    linarith
  · rw [ite_eq_right h1, ite_eq_right h1, show a0 + l - 1 = a0 - 1 by omega, hZ b]
    linarith
theorem lane_kA2 (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b) (l b : ℕ) (hb : b < hs) :
    kA2 Ψp l b - kA2 Ψb l b = Ψ 1 (a0 + l) b + Ψ 2 (a0 + l) b := by
  have e1 := hΦ 1 (by norm_num) l b hb
  have e2 := hΦ 2 (by norm_num) l b hb
  unfold kA2
  linarith
theorem lane_kA3 (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b) (l b : ℕ) (hb : b < hs) :
    kA3 Ψp l b - kA3 Ψb l b = Ψ 0 (a0 + l) b + Ψ 1 (a0 + l) b + Ψ 2 (a0 + l) b := by
  have e0 := hΦ 0 (by norm_num) l b hb
  have e1 := hΦ 1 (by norm_num) l b hb
  have e2 := hΦ 2 (by norm_num) l b hb
  unfold kA3
  linarith
theorem lane_kA4 {lm : ℕ} (hΦ : ∀ r < 3, ∀ l b, b < hs → Ψp r l b - Ψb r l b = Ψ r (a0 + l) b) (l b : ℕ)
    (hb : b < hs) :
    kA4 lm Ψp l b - kA4 lm Ψb l b = Ψ 0 (a0 + l) b + Ψ 1 (a0 + l) b +
      (if a0 + l < a0 + lm then Ψ 2 (a0 + l) b else 0) +
      (if a0 + lm + 1 ≤ a0 + l then Ψ 2 (a0 + l - 1) b else 0) := by
  have e0 := hΦ 0 (by norm_num) l b hb
  have e1 := hΦ 1 (by norm_num) l b hb
  unfold kA4
  by_cases h1 : l < lm
  · have e2 := hΦ 2 (by norm_num) l b hb
    rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (show a0 + l < a0 + lm by omega), ite_eq_right (show ¬ (lm + 1 ≤ l) by omega),
      ite_eq_right (show ¬ (lm + 1 ≤ l) by omega), ite_eq_right (show ¬ (a0 + lm + 1 ≤ a0 + l) by omega)]
    linarith
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (show ¬ (a0 + l < a0 + lm) by omega)]
    by_cases h2 : lm + 1 ≤ l
    · have e2 := hΦ 2 (by norm_num) (l - 1) b hb
      rw [ite_eq_left h2, ite_eq_left h2, ite_eq_left (show a0 + lm + 1 ≤ a0 + l by omega),
        show a0 + l - 1 = a0 + (l - 1) by omega]
      linarith
    · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (show ¬ (a0 + lm + 1 ≤ a0 + l) by omega)]
      linarith
end Lanes
section Rep
variable {q : ℕ} [NeZero q] {h' : ℕ} (S' : LinkG.Slot (ZMod q)ˣ h') (c : (ZMod q)ˣ → ℤ)
  {R B : ℕ} {hs w fs S lm p0 rt a0 lo hi : ℕ} {s : Bool} {D : ℕ → ℕ → ℕ}
abbrev PhiOK (S' : LinkG.Slot (ZMod q)ˣ h') (c : (ZMod q)ˣ → ℤ) (R B hs fs S p0 rt a0 lo hi : ℕ)
    (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ r < 3, ∀ l b, b < hs → pZ D lo hi a0 r l b -
    pZ (fun _ _ => 1 <<< (fs - 1)) (3 * a0 + p0) (3 * a0 + 3 * (S - 1) + rt + 1) a0 r l b =
      LinkG.prjc S' c (UnitTree.Pa q R B r) (a0 + l) b
theorem rep0 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK S' c R B hs fs S p0 rt a0 lo hi D) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 0 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 0 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (UnitTree.P0c q R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW' kA0 hhs (by omega) hfs hS hp0 hrt (fun φ hφ _ => kind0_enc φ hhs hw3 hfs hφ) hD hhi hV]
  congr 1
  apply enc_congr
  intro l b hb
  exact lane_kA0 (Ψ := fun r L b => LinkG.prjc S' c (UnitTree.Pa q R B r) L b) hΦ l b hb
theorem rep1 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (ha0 : 1 ≤ a0) (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK S' c R B hs fs S p0 rt a0 lo hi D)
    (hZ : ∀ b, LinkG.prjc S' c (UnitTree.Pa q R B 2) (a0 - 1) b = 0) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 1 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 1 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs (S + 1)
          (fun l b => LinkG.prjc S' c (UnitTree.Wc q R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW' kA1 hhs (by omega) hfs hS hp0 hrt (fun φ hφ hz => kind1_enc φ hhs hw3 hfs hφ hz) hD hhi hV]
  congr 1
  apply enc_congr
  intro l b hb
  rw [prjc_wc]
  exact lane_kA1 (Ψ := fun r L b => LinkG.prjc S' c (UnitTree.Pa q R B r) L b) ha0 hΦ hZ l b hb
theorem rep2 (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2)
    (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK S' c R B hs fs S p0 rt a0 lo hi D) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 2 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 2 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (UnitTree.R1c q R B) (a0 + l) b)) := by
  intro hV
  rw [wrepW' kA2 hhs (by omega) hfs hS hp0 hrt (fun φ hφ _ => kind2_enc φ hhs hw3 hfs hφ) hD hhi hV]
  congr 1
  apply enc_congr
  intro l b hb
  rw [prjc_r1]
  exact lane_kA2 (Ψ := fun r L b => LinkG.prjc S' c (UnitTree.Pa q R B r) L b) hΦ l b hb
theorem rep3 {M : ℕ} (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs) (hS : 2 ≤ S) (hp0 : p0 ≤ 2)
    (hrt : rt ≤ 2) (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs) (hhi : hi ≤ 3 * a0 + 3 * S)
    (hΦ : PhiOK S' c R B hs fs S p0 rt a0 lo hi D) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 3 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 3 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs S
          (fun l b => LinkG.prjc S' c (UnitTree.Fk q R M B 1) (a0 + l) b)) := by
  intro hV
  rw [wrepW' kA3 hhs (by omega) hfs hS hp0 hrt (fun φ hφ _ => kind3_enc φ hhs hw3 hfs hφ) hD hhi hV]
  congr 1
  apply enc_congr
  intro l b hb
  rw [prjc_fk1]
  exact lane_kA3 (Ψ := fun r L b => LinkG.prjc S' c (UnitTree.Pa q R B r) L b) hΦ l b hb
theorem rep4 {M : ℕ} (hR : 0 < R) (hlo : Edge.ideal (3 * R) (3 * (a0 + lm)) ≤ M)
    (hhiM : M ≤ Edge.ideal (3 * R) (3 * (a0 + lm) + 2)) (hhs : 0 < hs) (hw3 : 3 * fs ≤ w) (hfs : 0 < fs)
    (hS : 2 ≤ S) (hlm : lm ≤ S) (hp0 : p0 ≤ 2) (hrt : rt ≤ 2) (hD : ∀ b j, lo ≤ j → j < hi → D b j < 2 ^ fs)
    (hhi : hi ≤ 3 * a0 + 3 * S) (hΦ : PhiOK S' c R B hs fs S p0 rt a0 lo hi D) :
    1 ≤ Pilot.WordsP.wordB hs w fs S lm p0 rt 4 1 s [fw w hs fs S (pW D lo hi a0)] →
      ((Pilot.WordsP.wordB hs w fs S lm p0 rt 4 1 s [fw w hs fs S (pW D lo hi a0)] : ℕ) : ℤ) =
        ChainC.sgv s (Layout.enc ((2:ℤ) ^ w) hs (S + 1)
          (fun l b => LinkG.prjc S' c (UnitTree.Amc q R M B) (a0 + l) b)) := by
  intro hV
  rw [wrepW' (kA4 lm) hhs (by omega) hfs hS hp0 hrt (fun φ hφ hz => kind4_enc φ hhs hw3 hfs hφ hz hlm) hD hhi
    hV]
  congr 1
  apply enc_congr
  intro l b hb
  rw [prjc_amc S' c hR hlo hhiM]
  exact lane_kA4 (Ψ := fun r L b => LinkG.prjc S' c (UnitTree.Pa q R B r) L b) hΦ l b hb
end Rep
end PrimeAP.PWordW5
end
end

section
/-! Adapted from wanyank, Task6e0f1bf5168b5b9e6f14218d, K20 (Apache-2.0). -/
noncomputable section
open CutSound
namespace PrimeAP.CompT
open Finset CutSound.PDesc
def tLev (h : ℕ) (kr ki : ChainLinkTA.Cf) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) :
    ChainLinkCG.PLev :=
  let r2 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h n0 nw kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 T.P0re T.P0im T.Wre T.Wim l s +
    ChainLinkT.rmulT h nr (1 + nr) kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 T.R1re T.R1im (Layout.lsh T.R1re)
      (Layout.lsh T.R1im) l s
  let i2 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h n0 nw ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 T.P0re T.P0im T.Wre T.Wim l s +
    ChainLinkT.rmulT h nr (1 + nr) ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 T.R1re T.R1im (Layout.lsh T.R1re)
      (Layout.lsh T.R1im) l s
  let r4 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h m.m4 m.m4 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r2 i2 r2 i2 l s
  let i4 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h m.m4 m.m4 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r2 i2 r2 i2 l s
  let r5 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h m.m4 (1 + na) kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r4 i4 (Layout.lsh T.Are)
      (Layout.lsh T.Aim) l s
  let i5 : ℕ → ℕ → ℤ := fun l s =>
    ChainLinkT.rmulT h m.m4 (1 + na) ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r4 i4 (Layout.lsh T.Are)
      (Layout.lsh T.Aim) l s
  { r2 := r2
    r3 := fun l s => ChainLinkT.rmulT h m.m2 nm kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r2 i2 T.Amre T.Amim l s
    r4 := r4
    r5 := r5
    r6 := fun l s => ChainLinkT.rmulT h m.m6 m.m6 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r4 i4 r2 i2 l s
    r7 := fun l s => ChainLinkT.rmulT h m.m7 m.m7 kr.a1 kr.a2 kr.a3 kr.b1 kr.b2 kr.b3 r5 i5 r2 i2 l s
    i2 := i2
    i3 := fun l s => ChainLinkT.rmulT h m.m2 nm ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r2 i2 T.Amre T.Amim l s
    i4 := i4
    i5 := i5
    i6 := fun l s => ChainLinkT.rmulT h m.m6 m.m6 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r4 i4 r2 i2 l s
    i7 := fun l s => ChainLinkT.rmulT h m.m7 m.m7 ki.a1 ki.a2 ki.a3 ki.b1 ki.b2 ki.b3 r5 i5 r2 i2 l s }
theorem tLev_atchain (h : ℕ) (kr ki : ChainLinkTA.Cf) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : SokC.CT) :
    ChainLinkTA.ATChain h kr ki n0 nw nr na nm m T (tLev h kr ki n0 nw nr na nm m T) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem atchain_unique {h : ℕ} {kr ki : ChainLinkTA.Cf} {n0 nw nr na nm : ℕ} {m : ChainG.Len} {T : SokC.CT}
    {X Y : ChainLinkCG.PLev} (C1 : ChainLinkTA.ATChain h kr ki n0 nw nr na nm m T X)
    (C2 : ChainLinkTA.ATChain h kr ki n0 nw nr na nm m T Y) : X = Y := by
  have e2r : X.r2 = Y.r2 := funext fun l => funext fun s => (C1.r2 l s).trans (C2.r2 l s).symm
  have e2i : X.i2 = Y.i2 := funext fun l => funext fun s => (C1.i2 l s).trans (C2.i2 l s).symm
  have e3r : X.r3 = Y.r3 := funext fun l => funext fun s => by rw [C1.r3 l s, C2.r3 l s, e2r, e2i]
  have e3i : X.i3 = Y.i3 := funext fun l => funext fun s => by rw [C1.i3 l s, C2.i3 l s, e2r, e2i]
  have e4r : X.r4 = Y.r4 := funext fun l => funext fun s => by rw [C1.r4 l s, C2.r4 l s, e2r, e2i]
  have e4i : X.i4 = Y.i4 := funext fun l => funext fun s => by rw [C1.i4 l s, C2.i4 l s, e2r, e2i]
  have e5r : X.r5 = Y.r5 := funext fun l => funext fun s => by rw [C1.r5 l s, C2.r5 l s, e4r, e4i]
  have e5i : X.i5 = Y.i5 := funext fun l => funext fun s => by rw [C1.i5 l s, C2.i5 l s, e4r, e4i]
  have e6r : X.r6 = Y.r6 := funext fun l => funext fun s => by rw [C1.r6 l s, C2.r6 l s, e4r, e4i, e2r, e2i]
  have e6i : X.i6 = Y.i6 := funext fun l => funext fun s => by rw [C1.i6 l s, C2.i6 l s, e4r, e4i, e2r, e2i]
  have e7r : X.r7 = Y.r7 := funext fun l => funext fun s => by rw [C1.r7 l s, C2.r7 l s, e5r, e5i, e2r, e2i]
  have e7i : X.i7 = Y.i7 := funext fun l => funext fun s => by rw [C1.i7 l s, C2.i7 l s, e5r, e5i, e2r, e2i]
  cases X
  cases Y
  simp only [ChainLinkCG.PLev.mk.injEq]
  exact ⟨e2r, e3r, e4r, e5r, e6r, e7r, e2i, e3i, e4i, e5i, e6i, e7i⟩
def tPlan (h : ℕ) (kd : List ℕ) (tr ti : List ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len) (T : ℕ → SokC.CT)
    (j : ℕ) : LaneQ.PIn :=
  ⟨T j, tLev h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
    (LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) n0 nw nr na nm m (T j)⟩
theorem tPlan_ac (h : ℕ) (kd : List ℕ) (tr ti : List ℤ) (n0 nw nr na nm : ℕ) (m : ChainG.Len)
    (T : ℕ → SokC.CT) (j : ℕ) :
    ChainLinkTA.ATChain h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
      (LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) n0 nw nr na nm m
      (tPlan h kd tr ti n0 nw nr na nm m T j).T (tPlan h kd tr ti n0 nw nr na nm m T j).X :=
  tLev_atchain h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
    (LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) n0 nw nr na nm m (T j)
def pPlanQT (t : Pilot.NodesL.Tab) (q h : ℕ) [NeZero q] (kd : List ℕ) (tr ti : List ℤ)
    (hR : ClassQ.resB t q = true) (hM : LaneQT.mulBT t q h kd tr ti = true) (R M B a0 n : ℕ) (m : ChainG.Len) :
    ℕ → LaneQ.PIn :=
  tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ (LaneQT.slotQT t q h kd tr ti hR hM)
    (ClassQ.chq t j) (LaneQT.chi kd (ClassQ.chq (q := q) t) j) a0 (UnitTree.P0c q R B)
    (UnitTree.Wc q R B) (UnitTree.R1c q R B) (UnitTree.Fk q R M B 1)
    (UnitTree.Amc q R M B))
theorem pPlanQT_ac (t : Pilot.NodesL.Tab) (q h : ℕ) [NeZero q] (kd : List ℕ) (tr ti : List ℤ)
    (hR : ClassQ.resB t q = true) (hM : LaneQT.mulBT t q h kd tr ti = true) (R M B a0 n : ℕ) (m : ChainG.Len)
    (j : ℕ) :
    ChainLinkTA.ATChain h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0))
      (LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) n (n + 1) n n (n + 1) m
      (pPlanQT t q h kd tr ti hR hM R M B a0 n m j).T (pPlanQT t q h kd tr ti hR hM R M B a0 n m j).X := by
  unfold pPlanQT
  exact tPlan_ac h kd tr ti n (n + 1) n n (n + 1) m _ j
section Tab
variable {q : ℕ} [NeZero q]
theorem laneTabCT {t : Pilot.NodesL.Tab} {h : ℕ} {kd : List ℕ} {tr ti : List ℤ}
    (hR : ClassQ.resB t q = true) (hM : LaneQT.mulBT t q h kd tr ti = true)
    (hK : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3)))
    (hF : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
      (fun j x => t.kA j x.val))
    {R M B a0 n : ℕ} {m : ChainG.Len} (hR0 : 0 < R)
    (hlo : Edge.ideal (3 * R) (3 * a0) ≤ 43) (hhi : B + 1 ≤ Edge.ideal (3 * R) (3 * (a0 + n)))
    (ha0 : 1 ≤ a0) (o3 : m.m3 ≤ m.m2) (o4 : m.m4 ≤ m.m2) (o5 : m.m5 ≤ m.m4) (o6 : m.m6 ≤ m.m4)
    (o75 : m.m7 ≤ m.m5) (x : Fin t.nc) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    LaneG.LaneF (fun y : Fin t.nc => t.slA y) t.J t.N (fun j y => t.kA j y)
      (fun i => (Refined.cnt q (Refined.idx (B := B) R M k) (t.res.getD x 0) i : ℤ)) x (LaneQ.bsk a0 k)
      (LaneQ.mlk n m k)
      (fun j => LaneQ.compX h kd (fun j => OrdQD.irQ (LaneQT.slotQT t q h kd tr ti hR hM) (ClassQ.chq t j) a0 n
        (UnitTree.P0c q R B) (UnitTree.Wc q R B) (UnitTree.R1c q R B)
        (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B))
        (pPlanQT t q h kd tr ti hR hM R M B a0 n m) m j k) :=
  UnitTree.laneTabTD (IP := pPlanQT t q h kd tr ti hR hM R M B a0 n m) hR hM hK hF hR0 hlo hhi
    (fun _ _ _ => rfl) (fun j _ _ => pPlanQT_ac t q h kd tr ti hR hM R M B a0 n m j) ha0 o3 o4 o5 o6 o75 x hk1 hk7
end Tab
section Plan
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {h : ℕ}
omit [DecidableEq G] in
theorem compX_rT (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (a0 n : ℕ) (P0 W R1 A Am : G → ℕ → ℕ)
    (IP : ℕ → LaneQ.PIn) (m : ChainG.Len) {j : ℕ} (hk : kd.getD j 0 = 0) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am) IP m j =
      LaneQ.levR h (OrdQD.irQ S (ch j) a0 n P0 W R1 A Am) m := by
  unfold LaneQ.compX
  rw [ite_eq_left hk]
theorem compX_oneT (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (m : ChainG.Len) {j : ℕ}
    (hk : kd.getD j 0 = 0 ∨ (¬ kd.getD j 0 = 0 ∧ ¬ kd.getD j 0 = 2) ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ ¬ kd.getD (j - 1) 0 = 5)) (l b : ℕ) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am))
      m j 1 l b = LinkG.prjc S (ch j) A (a0 + l) b := by
  unfold LaneQ.compX
  rcases hk with h0 | ⟨h0, h2⟩ | ⟨h2, hj, h5⟩
  · rw [ite_eq_left h0]
    rfl
  · rw [ite_eq_right h0, ite_eq_right h2]
    rfl
  · rw [ite_eq_right (show ¬ (kd.getD j 0 = 0) by omega), ite_eq_left h2]
    show LinkG.prjc S (LaneQT.chi kd ch (j - 1)) A (a0 + l) b = _
    rw [LaneQT.chi_ne5 h5, Nat.sub_add_cancel hj]
theorem compX_reT (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (m : ChainG.Len) {j : ℕ} {kr ki : ChainLinkTA.Cf} (h0 : ¬ kd.getD j 0 = 0)
    (h2 : ¬ kd.getD j 0 = 2) (h5 : ¬ kd.getD j 0 = 5)
    (hkr : LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = kr)
    (hki : LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = ki) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am))
      m j =
      LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am,
        tLev h kr ki n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch j) (ch (j + 1)) a0 P0 W R1 A Am)⟩ := by
  unfold LaneQ.compX
  rw [ite_eq_right h0, ite_eq_right h2]
  show LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am,
    tLev h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) (LaneQT.cfi (kd.getD j 0) (tr.getD j 1)
      (ti.getD j 0)) n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am)⟩ = _
  rw [hkr, hki, LaneQT.chi_ne5 h5]
theorem compX_imT (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (m : ChainG.Len) {i j : ℕ} {kr ki : ChainLinkTA.Cf} (hij : j = i + 1)
    (hk : kd.getD j 0 = 2) (h5 : ¬ kd.getD i 0 = 5)
    (hkr : LaneQT.cfr (kd.getD i 0) (tr.getD i 1) (ti.getD i 0) = kr)
    (hki : LaneQT.cfi (kd.getD i 0) (tr.getD i 1) (ti.getD i 0) = ki) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am))
      m j =
      LaneQ.levPi ⟨OrdQD.ctQ S (ch i) (ch (i + 1)) a0 P0 W R1 A Am,
        tLev h kr ki n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch i) (ch (i + 1)) a0 P0 W R1 A Am)⟩ := by
  subst hij
  unfold LaneQ.compX
  rw [ite_eq_right (show ¬ (kd.getD (i + 1) 0 = 0) by omega), ite_eq_left hk, Nat.add_sub_cancel]
  show LaneQ.levPi ⟨OrdQD.ctQ S (ch i) (LaneQT.chi kd ch i) a0 P0 W R1 A Am,
    tLev h (LaneQT.cfr (kd.getD i 0) (tr.getD i 1) (ti.getD i 0)) (LaneQT.cfi (kd.getD i 0) (tr.getD i 1)
      (ti.getD i 0)) n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch i) (LaneQT.chi kd ch i) a0 P0 W R1 A Am)⟩ = _
  rw [hkr, hki, LaneQT.chi_ne5 h5]
theorem compX_r5T (S : LinkG.Slot G h) (ch : ℕ → G → ℤ) (kd : List ℕ) (tr ti : List ℤ) (a0 n : ℕ)
    (P0 W R1 A Am : G → ℕ → ℕ) (m : ChainG.Len) {j : ℕ} {t0 : ℤ} (hk : kd.getD j 0 = 5)
    (ht : tr.getD j 1 = t0) :
    LaneQ.compX h kd (fun j => OrdQD.irQ S (ch j) a0 n P0 W R1 A Am)
      (tPlan h kd tr ti n (n + 1) n n (n + 1) m (fun j => OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am))
      m j =
      LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (fun _ => 0) a0 P0 W R1 A Am,
        tLev h ⟨1, 0, 0, t0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ n (n + 1) n n (n + 1) m
          (OrdQD.ctQ S (ch j) (fun _ => 0) a0 P0 W R1 A Am)⟩ := by
  unfold LaneQ.compX
  rw [ite_eq_right (show ¬ (kd.getD j 0 = 0) by omega), ite_eq_right (show ¬ (kd.getD j 0 = 2) by omega)]
  show LaneQ.levPr ⟨OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am,
    tLev h (LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0)) (LaneQT.cfi (kd.getD j 0) (tr.getD j 1)
      (ti.getD j 0)) n (n + 1) n n (n + 1) m (OrdQD.ctQ S (ch j) (LaneQT.chi kd ch j) a0 P0 W R1 A Am)⟩ = _
  rw [LaneQT.chi_5 hk, hk, LaneQT.cfr_5, LaneQT.cfi_5, ht]
end Plan
structure TabFactsT (q h : ℕ) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ) : Prop where
  res : ClassQ.resB t q = true
  mul : LaneQT.mulBT t q h kd tr ti = true
  kds : ∀ j < t.J, kd.getD j 0 = 0 ∨ kd.getD j 0 = 1 ∨ kd.getD j 0 = 3 ∨ kd.getD j 0 = 5 ∨
    (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ (kd.getD (j - 1) 0 = 1 ∨ kd.getD (j - 1) 0 = 3))
  chk : DomQ.chB t kd = true
  orth : LaneG.Orth (G := Fin t.nc) (fun x => t.slA x.val) t.J t.N (fun j x => t.chA j x.val)
    (fun j x => t.kA j x.val)
def dQT (q : ℕ) [NeZero q] (h : ℕ) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (hR : ClassQ.resB t q = true) (hM : LaneQT.mulBT t q h kd tr ti = true) (R M B a0 n : ℕ) (m : ChainG.Len) :
    ℕ → ℕ → ℕ → ℕ → ℤ :=
  LaneQ.compX h kd (fun j => OrdQD.irQ (LaneQT.slotQT t q h kd tr ti hR hM) (ClassQ.chq t j) a0 n
    (UnitTree.P0c q R B) (UnitTree.Wc q R B) (UnitTree.R1c q R B)
    (UnitTree.Fk q R M B 1) (UnitTree.Amc q R M B))
    (pPlanQT t q h kd tr ti hR hM R M B a0 n m) m
def dTT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (TF : TabFactsT q D.hs t kd tr ti) : ℕ → ℕ → ℕ → ℕ → ℤ :=
  dQT q D.hs t kd tr ti TF.res TF.mul D.R D.M Node.cap D.a0 D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
abbrev gQDT (q : ℕ) [NeZero q] (D : PDesc) (t : Pilot.NodesL.Tab) (kd : List ℕ) (tr ti : List ℤ)
    (TF : TabFactsT q D.hs t kd tr ti) : ChainG.GIn :=
  DomQ.gQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) D.a0 D.n (UnitTree.P0c q D.R Node.cap)
    (UnitTree.Wc q D.R Node.cap) (UnitTree.R1c q D.R Node.cap)
    (UnitTree.Fk q D.R D.M Node.cap 1) (UnitTree.Amc q D.R D.M Node.cap)
section Dig
variable {q : ℕ} [NeZero q] {D : PDesc} {t : Pilot.NodesL.Tab} {kd : List ℕ} {tr ti : List ℤ}
theorem d_rT (TF : TabFactsT q D.hs t kd tr ti) {j : ℕ} (hk : kd.getD j 0 = 0) (k l b : ℕ) :
    dTT q D t kd tr ti TF j k l b = LaneQ.levR D.hs (OrdQD.irQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul)
      (ClassQ.chq t j) D.a0 D.n (UnitTree.P0c q D.R Node.cap)
      (UnitTree.Wc q D.R Node.cap) (UnitTree.R1c q D.R Node.cap)
      (UnitTree.Fk q D.R D.M Node.cap 1) (UnitTree.Amc q D.R D.M Node.cap))
      ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ k l b := by
  unfold dTT dQT
  exact congrFun (congrFun (congrFun (compX_rT (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t) kd
    D.a0 D.n (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
    (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
    (UnitTree.Amc q D.R D.M Node.cap)
    (pPlanQT t q D.hs kd tr ti TF.res TF.mul D.R D.M Node.cap D.a0 D.n ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩)
    ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk) k) l) b
theorem d_oneT (TF : TabFactsT q D.hs t kd tr ti) {j : ℕ}
    (hk : kd.getD j 0 = 0 ∨ (¬ kd.getD j 0 = 0 ∧ ¬ kd.getD j 0 = 2) ∨
      (kd.getD j 0 = 2 ∧ 1 ≤ j ∧ ¬ kd.getD (j - 1) 0 = 5)) (l b : ℕ) :
    dTT q D t kd tr ti TF j 1 l b = LinkG.prjc (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t j)
      (UnitTree.Fk q D.R D.M Node.cap 1) (D.a0 + l) b := by
  unfold dTT dQT pPlanQT
  exact compX_oneT (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t) kd tr ti D.a0 D.n
    (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
    (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
    (UnitTree.Amc q D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk l b
theorem d_reT (TF : TabFactsT q D.hs t kd tr ti) {j : ℕ} {kr ki : ChainLinkTA.Cf} (h0 : ¬ kd.getD j 0 = 0)
    (h2 : ¬ kd.getD j 0 = 2) (h5 : ¬ kd.getD j 0 = 5)
    (hkr : LaneQT.cfr (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = kr)
    (hki : LaneQT.cfi (kd.getD j 0) (tr.getD j 1) (ti.getD j 0) = ki) (k l b : ℕ) :
    dTT q D t kd tr ti TF j k l b = LaneQ.levPr ⟨OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul)
      (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0 (UnitTree.P0c q D.R Node.cap)
      (UnitTree.Wc q D.R Node.cap) (UnitTree.R1c q D.R Node.cap)
      (UnitTree.Fk q D.R D.M Node.cap 1) (UnitTree.Amc q D.R D.M Node.cap),
      tLev D.hs kr ki D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t j) (ClassQ.chq t (j + 1)) D.a0
          (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
          (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
          (UnitTree.Amc q D.R D.M Node.cap))⟩ k l b := by
  unfold dTT dQT pPlanQT
  exact congrFun (congrFun (congrFun (compX_reT (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t)
    kd tr ti D.a0 D.n (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
    (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
    (UnitTree.Amc q D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ h0 h2 h5 hkr hki) k) l) b
theorem d_imT (TF : TabFactsT q D.hs t kd tr ti) {i : ℕ} {kr ki : ChainLinkTA.Cf} (hk : kd.getD (i + 1) 0 = 2)
    (h5 : ¬ kd.getD i 0 = 5) (hkr : LaneQT.cfr (kd.getD i 0) (tr.getD i 1) (ti.getD i 0) = kr)
    (hki : LaneQT.cfi (kd.getD i 0) (tr.getD i 1) (ti.getD i 0) = ki) (k l b : ℕ) :
    dTT q D t kd tr ti TF (i + 1) k l b = LaneQ.levPi ⟨OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul)
      (ClassQ.chq t i) (ClassQ.chq t (i + 1)) D.a0 (UnitTree.P0c q D.R Node.cap)
      (UnitTree.Wc q D.R Node.cap) (UnitTree.R1c q D.R Node.cap)
      (UnitTree.Fk q D.R D.M Node.cap 1) (UnitTree.Amc q D.R D.M Node.cap),
      tLev D.hs kr ki D.n (D.n + 1) D.n D.n (D.n + 1) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t i) (ClassQ.chq t (i + 1)) D.a0
          (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
          (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
          (UnitTree.Amc q D.R D.M Node.cap))⟩ k l b := by
  unfold dTT dQT pPlanQT
  exact congrFun (congrFun (congrFun (compX_imT (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t)
    kd tr ti D.a0 D.n (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
    (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
    (UnitTree.Amc q D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ rfl hk h5 hkr hki) k)
    l) b
theorem d_r5T (TF : TabFactsT q D.hs t kd tr ti) {j : ℕ} {t0 : ℤ} (hk : kd.getD j 0 = 5)
    (ht : tr.getD j 1 = t0) (k l b : ℕ) :
    dTT q D t kd tr ti TF j k l b = LaneQ.levPr ⟨OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul)
      (ClassQ.chq t j) (fun _ => 0) D.a0 (UnitTree.P0c q D.R Node.cap)
      (UnitTree.Wc q D.R Node.cap) (UnitTree.R1c q D.R Node.cap)
      (UnitTree.Fk q D.R D.M Node.cap 1) (UnitTree.Amc q D.R D.M Node.cap),
      tLev D.hs ⟨1, 0, 0, t0, 0, 0⟩ ⟨0, 0, 0, 0, 0, 0⟩ D.n (D.n + 1) D.n D.n (D.n + 1)
        ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩
        (OrdQD.ctQ (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t j) (fun _ => 0) D.a0
          (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
          (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
          (UnitTree.Amc q D.R D.M Node.cap))⟩ k l b := by
  unfold dTT dQT pPlanQT
  exact congrFun (congrFun (congrFun (compX_r5T (LaneQT.slotQT t q D.hs kd tr ti TF.res TF.mul) (ClassQ.chq t)
    kd tr ti D.a0 D.n (UnitTree.P0c q D.R Node.cap) (UnitTree.Wc q D.R Node.cap)
    (UnitTree.R1c q D.R Node.cap) (UnitTree.Fk q D.R D.M Node.cap 1)
    (UnitTree.Amc q D.R D.M Node.cap) ⟨D.m2, D.m3, D.m4, D.m5, D.m6, D.m7⟩ hk ht) k) l) b

end Dig
end PrimeAP.CompT

namespace PrimeAP.Cyclic
theorem tab_facts {q : ℕ} (hm : Allowed q) :
    CompT.TabFactsT q (half q) (tab q) kd tr ti :=
  ⟨tab_resB hm, tab_mulBT hm, tab_kds q, tab_chk q, tab_orth hm⟩
end PrimeAP.Cyclic
end
end
