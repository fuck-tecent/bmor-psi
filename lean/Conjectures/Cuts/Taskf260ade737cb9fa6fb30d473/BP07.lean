import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Bitwise
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.DefEqTransformations
import Conjectures.Cuts.Taskf260ade737cb9fa6fb30d473.BP06

open scoped BigOperators
noncomputable section

namespace F260
namespace PowerEngine
open Finset PackedWord HistSieve RowSieve ZModEngine UBound FastUnpack
noncomputable section
theorem runChainFam_sound {α ι β : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    {fam : GRFam α ι} (fs : GRFamSpec dom M fam)
    {sp : ModSpec} {sh w : ℕ} {toIdx : ι → ℕ} {ofIdx : ℕ → ι} {elOf : ι → ℕ}
    (hsh : sh ≤ 4)
    (hdom : ∀ c < sp.phi, dom (ofIdx c))
    (hto : ∀ i, dom i → toIdx i < sp.phi ∧ elemIdx sp (toIdx i) = elOf i)
    (hof : ∀ c < sp.phi, elOf (ofIdx c) = elemIdx sp c)
    (hconv : ∀ N k1 k2 i,
      M N (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) i =
      powRep sp sh w (k1 + k2) N elOf i)
    {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    {ks : List ℕ}
    (hks_bd : ∀ k ∈ ks, ∀ c < sp.phi, ∀ s < lenK sh k,
      countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ w)
    (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    ∀ p ∈ runChainFam fam toIdx ofIdx sp.phi sh w ks h1s onClass,
      p.1 ∈ ks ∧ p.2.length = sp.phi ∧ ∀ c < sp.phi,
        p.2.getD c (onClass p.1 sh w 0) =
          onClass p.1 sh w (word (2 ^ w) (lenK sh p.1)
            (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp c) (p.1 * origQ sh + s))) := by
  let R := fun k N => powRep sp sh w k N elOf
  let nOf := fun k => w * lenK sh k + fam.s2
  let mOf := fun k => ((1 : ℕ) <<< nOf k) - 1
  have hmOf_eq : ∀ k, mOf k = 2 ^ nOf k - 1 := fun k => by dsimp [mOf]; rw [Nat.one_shiftLeft]
  have hN_le : ∀ {k1 k2}, 2 ≤ k1 → k1 ≤ k2 → nOf k2 ≤ nOf k1 := fun {k1 k2} h1 h12 => by
    dsimp [nOf]; have h := lenK_anti (sh := sh) h1 h12; nlinarith only [h]
  have hfwd : ∀ k,
      let x := (fam.mkG (nOf k)).fwd (fun i => (h1s.getD (toIdx i) 0) &&& mOf k)
      (fs.spec (nOf k)).valid x ∧ (fs.spec (nOf k)).rep x (R 1 (nOf k)) := fun k => by
    apply (fs.spec (nOf k)).fwd_ok
    intro i hi
    rw [hmOf_eq k, Nat.and_two_pow_sub_one_eq_mod]
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_⟩
    rw [ZMod.natCast_mod, hh1 (toIdx i) (hto i hi).1, genNat_one_eq hsh, (hto i hi).2]; rfl
  have hmk : ∀ {k1 k2} (h1 : 2 ≤ k1) (h12 : k1 ≤ k2) {t : ℕ} {x : α},
      (fs.spec (nOf k1)).valid x → (fs.spec (nOf k1)).rep x (R t (nOf k1)) →
      (fs.spec (nOf k2)).valid (fam.maskFn (mOf k2) x) ∧
      (fs.spec (nOf k2)).rep (fam.maskFn (mOf k2) x) (R t (nOf k2)) := fun {k1 k2} h1 h12 {t x} hv hr => by
    rw [hmOf_eq]
    have h := fs.mask_ok (hN_le h1 h12) hv hr
    exact ⟨h.1, (fs.spec _).rep_congr (fun i => by dsimp [R, powRep]; exact map_natCast (cast2 _) _) h.2⟩
  have hmul : ∀ {N t1 t2 : ℕ} {x y : α},
      (fs.spec N).valid x → (fs.spec N).valid y →
      (fs.spec N).rep x (R t1 N) → (fs.spec N).rep y (R t2 N) →
      (fs.spec N).valid ((fam.mkG N).ops.mul x y) ∧
      (fs.spec N).rep ((fam.mkG N).ops.mul x y) (R (t1 + t2) N) := fun {N t1 t2 x y} hvx hvy hrx hry => by
    have h := (fs.spec N).okMul hvx hvy hrx hry
    exact ⟨h.1, (fs.spec N).rep_congr (hconv N t1 t2) h.2⟩
  have hext : ∀ {k : ℕ} (hk : k ∈ ks) {x : α},
      (fs.spec (nOf k)).valid x → (fs.spec (nOf k)).rep x (R k (nOf k)) →
      let out := extractLvl fam ofIdx sp.phi sh w k onClass x
      k ∈ ks ∧ out.length = sp.phi ∧ ∀ c < sp.phi,
        out.getD c (onClass k sh w 0) =
          onClass k sh w (word (2 ^ w) (lenK sh k)
            (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s))) := by
    intro k hk x hv hr
    refine ⟨hk, by simp [extractLvl], fun c hc => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [extractLvl]; exact hc)]
    unfold extractLvl; simp only [List.getElem_map, List.getElem_range, Nat.one_shiftLeft]
    congr 1
    have hi := (fs.spec (nOf k)).inv_ok hv hr (hdom c hc)
    rw [fs.hs2, fs.hsO] at hi
    have hsp := (fs.spec (nOf k)).scaleO_pos; rw [fs.hsO] at hsp
    have hso := (fs.spec (nOf k)).scaleO_odd; rw [fs.hsO] at hso
    exact genNat_unscale_eq hsp hso (hks_bd k hk c hc) hi.1 (by simpa [R, powRep, hof c hc] using hi.2)
  have hsq : ∀ {N t : ℕ} {x : α},
      (fs.spec N).valid x → (fs.spec N).rep x (R t N) →
      (fs.spec N).valid ((fam.mkG N).ops.sq x) ∧
      (fs.spec N).rep ((fam.mkG N).ops.sq x) (R (t + t) N) := fun {N t x} hvx hrx => by
    have h := (fs.spec N).okSq hvx hrx
    exact ⟨h.1, (fs.spec N).rep_congr (hconv N t t) h.2⟩
  unfold runChainFam
  split <;> intro p hp
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b1_3 := hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b3 := hmul b2_3.1 b1_3.1 b2_3.2 b1_3.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
    have b4 := hsq b2_4.1 b2_4.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b1_5 := hmk (by decide) (by decide : 3 ≤ 5) b1_3.1 b1_3.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4_5.1 b4_5.2
    have b2_6 := hmk (by decide) (by decide : 4 ≤ 6) b2_4.1 b2_4.2
    have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
    have b4_7 := hmk (by decide) (by decide : 5 ≤ 7) b4_5.1 b4_5.2
    have b3_7 := hmk (by decide) (by decide : 3 ≤ 7) b3.1 b3.2
    have b7 := hmul b4_7.1 b3_7.1 b4_7.2 b3_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b1_3 := hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2
    have b3 := hmul b2_3.1 b1_3.1 b2_3.2 b1_3.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
    have b4 := hsq b2_4.1 b2_4.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b1_3 := hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2
    have b3 := hmul b2_3.1 b1_3.1 b2_3.2 b1_3.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
  · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
    have b4 := hsq b2_4.1 b2_4.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b1_5 := hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    have b2_6 := hmk (by decide) (by decide : 4 ≤ 6) b2.1 b2.2
    have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4_5.1 b4_5.2
    have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
    have b2_7 := hmk (by decide) (by decide : 6 ≤ 7) b2_6.1 b2_6.2
    have b1_7 := hmk (by decide) (by decide : 5 ≤ 7) b1_5.1 b1_5.2
    have b3_7 := hmul b2_7.1 b1_7.1 b2_7.2 b1_7.2
    have b4_7 := hmk (by decide) (by decide : 5 ≤ 7) b4_5.1 b4_5.2
    have b7 := hmul b4_7.1 b3_7.1 b4_7.2 b3_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b1_5 := hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
  · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b5 := hmul b4.1 b1.1 b4.2 b1.2
    have b2_6 := hmk (by decide) (by decide : 5 ≤ 6) b2.1 b2.2
    have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4.1 b4.2
    have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
    have b2_7 := hmk (by decide) (by decide : 6 ≤ 7) b2_6.1 b2_6.2
    have b1_7 := hmk (by decide) (by decide : 5 ≤ 7) b1.1 b1.2
    have b3_7 := hmul b2_7.1 b1_7.1 b2_7.2 b1_7.2
    have b4_7 := hmk (by decide) (by decide : 5 ≤ 7) b4.1 b4.2
    have b7 := hmul b4_7.1 b3_7.1 b4_7.2 b3_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hext (by simp) b5.1 b5.2
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b5 := hmul b4.1 b1.1 b4.2 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hext (by simp) b5.1 b5.2
  · have b1 := hfwd 6; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    have b6 := hsq b3.1 b3.2
    have b6_7 := hmk (by decide) (by decide : 6 ≤ 7) b6.1 b6.2
    have b1_7 := hmk (by decide) (by decide : 6 ≤ 7) b1.1 b1.2
    have b7 := hmul b6_7.1 b1_7.1 b6_7.2 b1_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hext (by simp) b2.1 b2.2
  · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2
    have b3 := hmul b2.1 b1.1 b2.2 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact hext (by simp) b3.1 b3.2
  · simp at hp


theorem conv_2u {sp : ModSpec} (hsv : SpecValid sp)
    {m2 m3 : ℕ} (hm1 : sp.m1 = 1) (hm2 : sp.m2 = m2) (hm3 : sp.m3 = m3)
    (sh w N k1 k2 : ℕ) (i : ℕ × ℕ × Unit) :
    prodCyc m2 (prodCyc m3 mulUnit)
      (powRep sp sh w k1 N (fun (v, r, _) => elem sp 0 v r))
      (powRep sp sh w k2 N (fun (v, r, _) => elem sp 0 v r)) i =
    powRep sp sh w (k1 + k2) N (fun (v, r, _) => elem sp 0 v r) i := by
  rcases i with ⟨v, r, ⟨⟩⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv sh w k1 k2 0 v r)
  simp only [hm1, hm2, hm3, range_one, sum_singleton, Nat.mod_one, Nat.cast_sum, Nat.cast_mul] at h
  exact h


theorem conv_2c {sp : ModSpec} (hsv : SpecValid sp)
    {m2 m3 : ℕ} (hm1 : sp.m1 = 1) (hm2 : sp.m2 = m2) (hm3 : sp.m3 = m3)
    (sh w N k1 k2 : ℕ) (i : ℕ × ℕ) :
    prodCyc m2 (cyc1 m3)
      (powRep sp sh w k1 N (fun (v, r) => elem sp 0 v r))
      (powRep sp sh w k2 N (fun (v, r) => elem sp 0 v r)) i =
    powRep sp sh w (k1 + k2) N (fun (v, r) => elem sp 0 v r) i := by
  rcases i with ⟨v, r⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv sh w k1 k2 0 v r)
  simp only [hm1, hm2, hm3, range_one, sum_singleton, Nat.mod_one, Nat.cast_sum, Nat.cast_mul] at h
  exact h


theorem conv_3u {sp : ModSpec} (hsv : SpecValid sp)
    {m1 m2 m3 : ℕ} (hm1 : sp.m1 = m1) (hm2 : sp.m2 = m2) (hm3 : sp.m3 = m3)
    (sh w N k1 k2 : ℕ) (i : ℕ × ℕ × ℕ × Unit) :
    prodCyc m1 (prodCyc m2 (prodCyc m3 mulUnit))
      (powRep sp sh w k1 N (fun (u, v, r, _) => elem sp u v r))
      (powRep sp sh w k2 N (fun (u, v, r, _) => elem sp u v r)) i =
    powRep sp sh w (k1 + k2) N (fun (u, v, r, _) => elem sp u v r) i := by
  rcases i with ⟨u, v, r, ⟨⟩⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv sh w k1 k2 u v r)
  simp only [hm1, hm2, hm3, Nat.cast_sum, Nat.cast_mul] at h
  exact h


theorem conv_3c {sp : ModSpec} (hsv : SpecValid sp)
    {m1 m2 m3 : ℕ} (hm1 : sp.m1 = m1) (hm2 : sp.m2 = m2) (hm3 : sp.m3 = m3)
    (sh w N k1 k2 : ℕ) (i : ℕ × ℕ × ℕ) :
    prodCyc m1 (prodCyc m2 (cyc1 m3))
      (powRep sp sh w k1 N (fun (u, v, r) => elem sp u v r))
      (powRep sp sh w k2 N (fun (u, v, r) => elem sp u v r)) i =
    powRep sp sh w (k1 + k2) N (fun (u, v, r) => elem sp u v r) i := by
  rcases i with ⟨u, v, r⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv sh w k1 k2 u v r)
  simp only [hm1, hm2, hm3, Nat.cast_sum, Nat.cast_mul] at h
  exact h


theorem conv_1c {sp : ModSpec} (hsv : SpecValid sp) {m3 : ℕ} (hm1 : sp.m1 = 1) (hm2 : sp.m2 = 1)
    (hm3 : sp.m3 = m3) (sh w N k1 k2 : ℕ) (i : ℕ) :
    cyc1 m3 (powRep sp sh w k1 N (fun r => elem sp 0 0 r)) (powRep sp sh w k2 N (fun r => elem sp 0 0 r)) i =
      powRep sp sh w (k1 + k2) N (fun r => elem sp 0 0 r) i := by
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv sh w k1 k2 0 0 i)
  simp only [hm1, hm2, hm3, range_one, sum_singleton, Nat.mod_one, Nat.cast_sum, Nat.cast_mul] at h
  exact h


theorem conv_1u {sp : ModSpec} (hsv : SpecValid sp) {m2 : ℕ} (hm1 : sp.m1 = 1) (hm2 : sp.m2 = m2)
    (hm3 : sp.m3 = 1) (sh w N k1 k2 : ℕ) (i : ℕ × Unit) :
    prodCyc m2 mulUnit (powRep sp sh w k1 N (fun (v, _) => elem sp 0 v 0))
      (powRep sp sh w k2 N (fun (v, _) => elem sp 0 v 0)) i =
      powRep sp sh w (k1 + k2) N (fun (v, _) => elem sp 0 v 0) i := by
  rcases i with ⟨v, ⟨⟩⟩
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv sh w k1 k2 0 v 0)
  simp only [hm1, hm2, hm3, range_one, sum_singleton, Nat.mod_one, Nat.cast_sum, Nat.cast_mul] at h
  exact h


theorem conv_c2u {sp : ModSpec} (hsv : SpecValid sp) (hm1 : sp.m1 = 2) (hm2 : sp.m2 = 1) (hm3 : sp.m3 = 1)
    (sh w N k1 k2 b : ℕ) :
    prodCyc 2 mulUnit (powRep sp sh w k1 N (fun (u, _) => elem sp u 0 0))
      (powRep sp sh w k2 N (fun (u, _) => elem sp u 0 0)) (b, ()) =
      powRep sp sh w (k1 + k2) N (fun (u, _) => elem sp u 0 0) (b, ()) := by
  have h := congrArg (fun n : ℕ => (n : ZMod (2 ^ N))) (genNat_mul_group_all hsv sh w k1 k2 b 0 0)
  simp only [hm1, hm2, hm3, range_one, sum_singleton, Nat.mod_one, Nat.cast_sum, Nat.cast_mul] at h
  exact h


theorem runModChain_sound {β : Type} {sp : ModSpec} (hsv : SpecValid sp)
    {sh w : ℕ} (hsh : sh ≤ 4) {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    {ks : List ℕ}
    (hks_bd : ∀ k ∈ ks, ∀ c < sp.phi, ∀ s < lenK sh k,
      countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ w)
    (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    ∀ p ∈ runModChain sp sh w ks h1s onClass,
      p.1 ∈ ks ∧ p.2.length = sp.phi ∧ ∀ c < sp.phi,
        p.2.getD c (onClass p.1 sh w 0) =
          onClass p.1 sh w (word (2 ^ w) (lenK sh p.1)
            (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp c) (p.1 * origQ sh + s))) := by
  have hphi := hsv.2.2.2.2.2.2.2.2.2.2.1
  unfold runModChain
  split
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec))
      (elOf := fun (v, r, _) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide), trivial⟩)
      (fun ⟨v, r, _⟩ ⟨hv, hr, _⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 3) = 0 by omega, show (c / 3) % 2 = c / 3 by omega])
      (fun N k1 k2 i => conv_2u hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc bilin_unit) (famC4Spec (fun _ => bilin_unit) famUnitSpec))
      (elOf := fun (v, r, _) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide), trivial⟩)
      (fun ⟨v, r, _⟩ ⟨hv, hr, _⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 4) = 0 by omega, show (c / 4) % 2 = c / 4 by omega])
      (fun N k1 k2 i => conv_2u hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_prodCyc bilin_unit))
        (famC2Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec)))
      (elOf := fun (u, v, r, _) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide), trivial⟩)
      (fun ⟨u, v, r, _⟩ ⟨hu, hv, hr, _⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3u hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC4Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide)))
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (4 * 5) = 0 by omega, show (c / 5) % 4 = c / 5 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_cyc1 9) famC9Spec)
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 9) = 0 by omega, show (c / 9) % 2 = c / 9 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_cyc1 5))
        (famC2Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide))))
      (elOf := fun (u, v, r) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide)⟩)
      (fun ⟨u, v, r⟩ ⟨hu, hv, hr⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_prodCyc bilin_unit))
        (famC4Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec)))
      (elOf := fun (u, v, r, _) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide), trivial⟩)
      (fun ⟨u, v, r, _⟩ ⟨hu, hv, hr, _⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3u hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_cyc1 7))
        (famC3Spec (fun _ => bilin_cyc1 7) (famPrimeCycSpec (by decide) (by decide) (by decide))))
      (elOf := fun (u, v, r) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide)⟩)
      (fun ⟨u, v, r⟩ ⟨hu, hv, hr⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_cyc1 16) famC16Spec)
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 16) = 0 by omega, show (c / 16) % 2 = c / 16 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC4Spec (fun _ => bilin_unit) famUnitSpec)
      (elOf := fun (v, _) => elem sp 0 v 0) hsh
      (fun c hc => ⟨by omega, trivial⟩)
      (fun ⟨v, _⟩ ⟨hv, _⟩ => by dsimp only at hv; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := 0) (by omega) (by omega) (by omega))
      (fun c hc => by dsimp only; simpa [hm1, hm2, hm3] using (elemIdx_triple hsv (u := 0) (v := c) (w := 0) (by omega) (by omega) (by omega)).2.symm)
      (fun N k1 k2 i => conv_1u hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC4Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec))
      (elOf := fun (v, r, _) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide), trivial⟩)
      (fun ⟨v, r, _⟩ ⟨hv, hr, _⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (4 * 3) = 0 by omega, show (c / 3) % 4 = c / 3 by omega])
      (fun N k1 k2 i => conv_2u hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC4Spec (fun _ => bilin_cyc1 7) (famPrimeCycSpec (by decide) (by decide) (by decide)))
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (4 * 7) = 0 by omega, show (c / 7) % 4 = c / 7 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC4Spec (fun _ => bilin_cyc1 9) famC9Spec)
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (4 * 9) = 0 by omega, show (c / 9) % 4 = c / 9 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC16Spec)
      (elOf := fun r => elem sp 0 0 r) hsh
      (fun c hc => by rw [← hphi] at hc; simpa using hc)
      (fun r hr => by simpa [hm1, hm2, hm3, Nat.one_mul, Nat.div_one, Nat.mod_one] using elemIdx_triple hsv (u := 0) (v := 0) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, Nat.one_mul, Nat.div_eq_of_lt (by omega), Nat.mod_one, Nat.mod_eq_of_lt (by omega)]; rfl)
      (fun N k1 k2 i => conv_1c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC8Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide)))
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (8 * 5) = 0 by omega, show (c / 5) % 8 = c / 5 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_unit) famUnitSpec)
      (elOf := fun (u, _) => elem sp u 0 0) hsh
      (fun c hc => ⟨by omega, trivial⟩)
      (fun ⟨u, _⟩ ⟨hu, _⟩ => by dsimp only at hu; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := 0) (w := 0) (by omega) (by omega) (by omega))
      (fun c hc => by dsimp only; simpa [hm1, hm2, hm3] using (elemIdx_triple hsv (u := c) (v := 0) (w := 0) (by omega) (by omega) (by omega)).2.symm)
      (fun N k1 k2 i => conv_c2u hsv hm1 hm2 hm3 sh w N k1 k2 i.1) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide)))
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 5) = 0 by omega, show (c / 5) % 2 = c / 5 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_cyc1 11) (famPrimeCycSpec (by decide) (by decide) (by decide)))
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 11) = 0 by omega, show (c / 11) % 2 = c / 11 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_cyc1 23) (famPrimeCycSpec (by decide) (by decide) (by decide)))
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 23) = 0 by omega, show (c / 23) % 2 = c / 23 by omega])
      (fun N k1 k2 i => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_cyc1 5))
        (famC3Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide))))
      (elOf := fun (u, v, r) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide)⟩)
      (fun ⟨u, v, r⟩ ⟨hu, hv, hr⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3c hsv hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · intro p hp; simp at hp


theorem evalModBatch_sound {β : Type} {sp : ModSpec} (hsv : SpecValid sp)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBitsOf sp r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w : ℕ} {ks : List ℕ} {inc1 : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 4) (hw16 : 16 ≤ w) (hw20 : w ≤ 20)
    (hks_ok : ∀ t ∈ ks, 2 ≤ t ∧ t ≤ (if sh = 0 then 4 else 7) ∧ shOf sp t = sh ∧ ub sh t ≤ w)
    (hinc1 : inc1 = true → sh = sp.shMin)
    (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    ∀ k v, (k, v) ∈ evalModBatch sp rows sh w ks inc1 onClass →
      1 ≤ k ∧ k ≤ 7 ∧ shOf sp k = sh ∧ v.length = sp.phi ∧ 16 ≤ w ∧ w ≤ 20 ∧
      ∀ c < sp.phi,
        v.getD c (onClass k sh w 0) =
          onClass k sh w (word (2 ^ w) (lenK sh k)
            (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s))) ∧
        ∀ s < lenK sh k, countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ w := by
  intro k v hmem
  unfold evalModBatch at hmem; dsimp only at hmem
  have hh1 := buildAllH1Fast_sound hsv hmono hlen hrows hsh_ge hsh3 hw16
  have hks_bd : ∀ t ∈ ks, ∀ c < sp.phi, ∀ s < lenK sh t,
      countQ sp.q BCUT (MicroGrid.binQ sh) t (elemIdx sp c) (t * origQ sh + s) < 2 ^ w := fun t ht c _ s hs => by
    obtain ⟨ht2, htm, _, htu⟩ := hks_ok t ht
    exact (hub sp.q (elemIdx sp c) sh t hsh3 (by omega) htm s hs).trans_le (Nat.pow_le_pow_right (by decide) htu)
  have hrest : (k, v) ∈ runModChain sp sh w ks (buildAllH1Fast sp rows sh w) onClass →
      1 ≤ k ∧ k ≤ 7 ∧ shOf sp k = sh ∧ v.length = sp.phi ∧ 16 ≤ w ∧ w ≤ 20 ∧
      ∀ c < sp.phi,
        v.getD c (onClass k sh w 0) =
          onClass k sh w (word (2 ^ w) (lenK sh k)
            (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s))) ∧
        ∀ s < lenK sh k, countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ w := fun hrm => by
    obtain ⟨hk_in, hvlen, hvget⟩ := runModChain_sound hsv hsh3 (fun c hc => (hh1.2 c hc).1) hks_bd onClass (k, v) hrm
    obtain ⟨hk2, hkm, hksh, _⟩ := hks_ok k hk_in
    refine ⟨by omega, by split_ifs at hkm <;> omega, hksh, hvlen, hw16, hw20, fun c hc => ⟨hvget c hc, hks_bd k hk_in c hc⟩⟩
  cases inc1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmem; exact hrest hmem
  · simp only [↓reduceIte, List.mem_cons] at hmem
    rcases hmem with heq | hrm
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hsheq : shOf sp 1 = sh := by simp [shOf, (hinc1 rfl).symm]
      refine ⟨le_rfl, by decide, hsheq, by simp [hh1.1], hw16, hw20, fun c hc => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hh1.1]; exact hc), List.getElem_map]
      have hgc := hh1.2 c hc
      rw [List.getD_eq_getElem _ _ (hh1.1.symm ▸ hc)] at hgc
      refine ⟨?_, fun s hs => by simpa [lenK] using hgc.2 s (by simpa [lenK] using hs)⟩
      congr 1; simpa [lenK] using hgc.1
    · exact hrest hrm


theorem runHalfFam_spec {α ι : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {fam : GRFam α ι} (fs : GRFamSpec dom M fam)
    {sp : ModSpec} {sh w half : ℕ} {toSub : ι → ℕ} {ofSub : ℕ → ι} {elOf : ℕ × ι → ℕ}
    (hsh : sh ≤ 4) (hphi : sp.phi = 2 * half)
    (hdom : ∀ j < half, dom (ofSub j))
    (hto : ∀ b < 2, ∀ j, dom j → b * half + toSub j < sp.phi ∧ elemIdx sp (b * half + toSub j) = elOf (b, j))
    (hconv : ∀ N k1 k2 p,
      prodCyc 2 (M N) (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) p =
      powRep sp sh w (k1 + k2) N elOf p)
    {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    (ks : List ℕ) (isOdd : Bool) :
    let out := runHalfFam fam toSub ofSub half sh w ks isOdd h1s
    out.map Prod.fst = (if ks = [2, 3, 4, 5] ∨ ks = [3, 4, 5] ∨ ks = [2, 3] ∨ ks = [2, 3, 4] ∨ ks = [3, 4] ∨ ks = [4, 5] ∨ ks = [2] ∨ ks = [3] ∨ ks = [4] ∨ ks = [5] ∨ ks = [5, 6, 7] then ks else []) ∧
    ∀ k xs, (k, xs) ∈ out →
      k ∈ ks ∧ xs.length = half ∧
      let N := w * lenK sh k + (fam.s2 + 1)
      let R := powRep sp sh w k N elOf
      ∀ j < half, xs.getD j 0 < 2 ^ N ∧
        (xs.getD j 0 : ZMod (2 ^ N)) = ((2 ^ fam.s2 * fam.sO : ℕ) : ZMod (2 ^ N)) *
          (if isOdd then R (0, ofSub j) - R (1, ofSub j) else R (0, ofSub j) + R (1, ofSub j)) := by
  let nOf := fun k => w * lenK sh k + (fam.s2 + 1)
  let capOf := fun k => (1 : ℕ) <<< nOf k
  let mOf := fun k => capOf k - 1
  let sgnR := fun k N j =>
    let R := powRep sp sh w k N elOf
    if isOdd then R (0, j) - R (1, j) else R (0, j) + R (1, j)
  have hcap_eq : ∀ k, capOf k = 2 ^ nOf k := fun k => Nat.one_shiftLeft _
  have hm_eq : ∀ k, mOf k = 2 ^ nOf k - 1 := fun k => by dsimp [mOf]; rw [hcap_eq]
  have hN_le : ∀ {k1 k2}, 2 ≤ k1 → k1 ≤ k2 → nOf k2 ≤ nOf k1 := fun {k1 k2} h1 h12 => by
    dsimp [nOf]; have h := lenK_anti (sh := sh) h1 h12; nlinarith only [h]
  have hBmul : ∀ N k1 k2 j, M N (sgnR k1 N) (sgnR k2 N) j = sgnR (k1 + k2) N j := fun N k1 k2 j => by
    have h0 := hconv N k1 k2 (0, j)
    have h1 := hconv N k1 k2 (1, j)
    unfold prodCyc at h0 h1
    dsimp only [sgnR]
    cases isOdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [(hB N).blAddL, (hB N).blAddR, (hB N).blAddR, ← h0, ← h1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
    · rw [(hB N).blSubL, (hB N).blSubR, (hB N).blSubR, ← h0, ← h1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; ring
  have hfwd : ∀ k,
      let N := nOf k; let c := capOf k; let m := c - 1
      let x := (fam.mkG N).fwd fun j =>
        let idx := toSub j
        let a := (h1s.getD idx 0) &&& m
        let b := (h1s.getD (half + idx) 0) &&& m
        if isOdd then subN c a b else addN c a b
      (fs.spec N).valid x ∧ (fs.spec N).rep x (sgnR 1 N) := fun k => by
    apply (fs.spec (nOf k)).fwd_ok; intro j hj
    have h0 := hto 0 (by decide) j hj; simp only [zero_mul, zero_add] at h0
    have h1 := hto 1 (by decide) j hj; simp only [one_mul] at h1
    have hme : capOf k - 1 = 2 ^ nOf k - 1 := by rw [hcap_eq]
    rw [hcap_eq, show 2 ^ nOf k - 1 = 2 ^ nOf k - 1 from rfl]
    have ha_lt : (h1s.getD (toSub j) 0) &&& (2 ^ nOf k - 1) < 2 ^ nOf k := by
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hb_lt : (h1s.getD (half + toSub j) 0) &&& (2 ^ nOf k - 1) < 2 ^ nOf k := by
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have ha_c : (((h1s.getD (toSub j) 0) &&& (2 ^ nOf k - 1) : ℕ) : ZMod (2 ^ nOf k)) = powRep sp sh w 1 (nOf k) elOf (0, j) := by
      rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h0.1, genNat_one_eq hsh, h0.2]; rfl
    have hb_c : (((h1s.getD (half + toSub j) 0) &&& (2 ^ nOf k - 1) : ℕ) : ZMod (2 ^ nOf k)) = powRep sp sh w 1 (nOf k) elOf (1, j) := by
      rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h1.1, genNat_one_eq hsh, h1.2]; rfl
    dsimp only [sgnR]; cases isOdd <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨addN_lt ha_lt hb_lt, by rw [addN_cast ha_lt hb_lt, ha_c, hb_c]⟩
    · exact ⟨subN_lt ha_lt hb_lt, by rw [subN_cast ha_lt hb_lt, ha_c, hb_c]⟩
  have hmk : ∀ {k1 k2} (h1 : 2 ≤ k1) (h12 : k1 ≤ k2) {t : ℕ} {x : α},
      (fs.spec (nOf k1)).valid x → (fs.spec (nOf k1)).rep x (sgnR t (nOf k1)) →
      (fs.spec (nOf k2)).valid (fam.maskFn (mOf k2) x) ∧
      (fs.spec (nOf k2)).rep (fam.maskFn (mOf k2) x) (sgnR t (nOf k2)) := fun {k1 k2} h1 h12 {t x} hv hr => by
    rw [hm_eq]
    have h := fs.mask_ok (hN_le h1 h12) hv hr
    refine ⟨h.1, (fs.spec _).rep_congr (fun j => ?_) h.2⟩
    dsimp only [sgnR, powRep]; cases isOdd <;> simp only [Bool.false_eq_true, ↓reduceIte, map_add, map_sub, map_natCast]
  have hmul : ∀ {N t1 t2 : ℕ} {x y : α},
      (fs.spec N).valid x → (fs.spec N).valid y →
      (fs.spec N).rep x (sgnR t1 N) → (fs.spec N).rep y (sgnR t2 N) →
      (fs.spec N).valid ((fam.mkG N).ops.mul x y) ∧
      (fs.spec N).rep ((fam.mkG N).ops.mul x y) (sgnR (t1 + t2) N) := fun hx hy hrx hry =>
    let h := (fs.spec _).okMul hx hy hrx hry
    ⟨h.1, (fs.spec _).rep_congr (hBmul _ _ _) h.2⟩
  have hsq : ∀ {N t : ℕ} {x : α},
      (fs.spec N).valid x → (fs.spec N).rep x (sgnR t N) →
      (fs.spec N).valid ((fam.mkG N).ops.sq x) ∧
      (fs.spec N).rep ((fam.mkG N).ops.sq x) (sgnR (t + t) N) := fun hx hrx =>
    let h := (fs.spec _).okSq hx hrx
    ⟨h.1, (fs.spec _).rep_congr (hBmul _ _ _) h.2⟩
  have hext : ∀ {k : ℕ} {x : α}, k ∈ ks →
      (fs.spec (nOf k)).valid x → (fs.spec (nOf k)).rep x (sgnR k (nOf k)) →
      k ∈ ks ∧ ((List.range half).map fun j => (fam.mkG (nOf k)).inv x (ofSub j)).length = half ∧
      ∀ j < half, ((List.range half).map fun j => (fam.mkG (nOf k)).inv x (ofSub j)).getD j 0 < 2 ^ nOf k ∧
        ((((List.range half).map fun j => (fam.mkG (nOf k)).inv x (ofSub j)).getD j 0 : ℕ) : ZMod (2 ^ nOf k)) =
          ((2 ^ fam.s2 * fam.sO : ℕ) : ZMod (2 ^ nOf k)) * sgnR k (nOf k) (ofSub j) := fun {k x} hk hv hr => by
    refine ⟨hk, by simp, fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    have hi := (fs.spec (nOf k)).inv_ok hv hr (hdom j hj)
    rw [fs.hs2, fs.hsO] at hi; exact hi
  dsimp only [runHalfFam]
  split
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b3 := hmul b2_3.1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1 b2_3.2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
    have b4 := hsq b2_4.1 b2_4.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b1_5 := hmk (by decide) (by decide : 2 ≤ 5) b1.1 b1.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
    have b4 := hsq b2_4.1 b2_4.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b1_5 := hmk (by decide) (by decide : 3 ≤ 5) b1.1 b1.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b3 := hmul (hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2).1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1
      (hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2).2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b3 := hmul b2_3.1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1 b2_3.2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
    have b4 := hsq b2_4.1 b2_4.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
    have b4 := hsq b2_4.1 b2_4.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b5 := hmul (hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2).1 (hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2).1
      (hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2).2 (hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b2.1 b2.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b3.1 b3.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b4.1 b4.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2; have b5 := hmul b4.1 b1.1 b4.2 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b5.1 b5.2
  · refine ⟨by simp, fun k xs hmem => ?_⟩
    have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2; have b5 := hmul b4.1 b1.1 b4.2 b1.2
    have b2_6 := hmk (by decide) (by decide : 5 ≤ 6) b2.1 b2.2
    have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4.1 b4.2
    have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
    have b6_7 := hmk (by decide) (by decide : 6 ≤ 7) b6.1 b6.2
    have b1_7 := hmk (by decide) (by decide : 5 ≤ 7) b1.1 b1.2
    have b7 := hmul b6_7.1 b1_7.1 b6_7.2 b1_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b5.1 b5.2
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · refine ⟨by split_ifs with h <;> first | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction) | rfl, fun _ _ h => by simp at h⟩


theorem genNat_dvd_sub_word {q sh w k a L : ℕ}
    (hcnt : ∀ s < L, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ w) :
    ∃ Q, genNat q sh w k a =
      word (2 ^ w) L (fun s => countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s)) + 2 ^ (w * L) * Q := by
  have heq := genNat_unscale_eq (q := q) (sh := sh) (w := w) (k := k) (a := a) (L := L)
    (s2 := 0) (sO := 1) (y := genNat q sh w k a % 2 ^ (w * L)) (by decide) (by decide) hcnt
    (by simpa using Nat.mod_lt (genNat q sh w k a) (Nat.two_pow_pos (w * L)))
    (by simp [ZMod.natCast_mod])
  have hun : unscaleN (2 ^ (w * L + 0)) 0 1 (genNat q sh w k a % 2 ^ (w * L)) =
      genNat q sh w k a % 2 ^ (w * L) := by
    have hlt := Nat.mod_lt (genNat q sh w k a) (Nat.two_pow_pos (w * L))
    exact unscaleN_eq (a := 0) (m := 1) (by decide) (by decide) (by simp) (by simpa using hlt) (by simpa using hlt)
  rw [hun] at heq
  exact ⟨genNat q sh w k a / 2 ^ (w * L), by rw [← heq, Nat.mod_add_div]⟩


theorem unscaleHalf_eq {q sh w k a b L s2 sO y : ℕ}
    (hw1 : 1 ≤ w) (hsO_pos : 0 < sO) (hsO_odd : sO.Coprime 2) (isOdd : Bool)
    (ha : ∀ s < L, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ (w - 1))
    (hb : ∀ s < L, countQ q BCUT (MicroGrid.binQ sh) k b (k * origQ sh + s) < 2 ^ (w - 1))
    (hy : (y : ZMod (2 ^ (w * L + (s2 + 1)))) =
      ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ (w * L + (s2 + 1)))) *
        (if isOdd then (genNat q sh w k a : ZMod _) - (genNat q sh w k b : ZMod _)
         else (genNat q sh w k a : ZMod _) + (genNat q sh w k b : ZMod _))) :
    unscaleHalf s2 sO w L isOdd y =
      word (2 ^ w) L (fun s =>
        if isOdd then 2 ^ (w - 1) + countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) -
                      countQ q BCUT (MicroGrid.binQ sh) k b (k * origQ sh + s)
        else countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) +
             countQ q BCUT (MicroGrid.binQ sh) k b (k * origQ sh + s)) := by
  set M := w * L + s2
  have hle : M ≤ w * L + (s2 + 1) := by dsimp [M]; omega
  have h2w : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
    have : 2 ^ w = 2 ^ (w - 1 + 1) := by congr 1; omega
    rw [this, pow_succ]; ring
  have hyM : (y : ZMod (2 ^ M)) = ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ M)) *
      (if isOdd then (genNat q sh w k a : ZMod (2 ^ M)) - (genNat q sh w k b : ZMod (2 ^ M))
       else (genNat q sh w k a : ZMod (2 ^ M)) + (genNat q sh w k b : ZMod (2 ^ M))) := by
    have hc := congrArg (cast2 hle) hy
    cases isOdd <;> (
      simp only [Bool.false_eq_true, ↓reduceIte, map_mul, map_add, map_sub, map_natCast] at hc ⊢
      exact hc)
  obtain ⟨Qa, hQa⟩ := genNat_dvd_sub_word (w := w) (fun s hs =>
    (ha s hs).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  obtain ⟨Qb, hQb⟩ := genNat_dvd_sub_word (w := w) (fun s hs =>
    (hb s hs).trans (Nat.pow_lt_pow_right (by decide) (by omega)))
  set fa := fun s => countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s)
  set fb := fun s => countQ q BCUT (MicroGrid.binQ sh) k b (k * origQ sh + s)
  have hkill : ∀ Q : ℕ, ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ M)) * ((2 ^ (w * L) * Q : ℕ) : ZMod (2 ^ M)) = 0 := fun Q => by
    rw [← Nat.cast_mul, show 2 ^ s2 * sO * (2 ^ (w * L) * Q) = 2 ^ M * (sO * Q) by dsimp [M]; rw [pow_add]; ring,
        Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hga : ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ M)) * (genNat q sh w k a : ZMod (2 ^ M)) =
      ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ M)) * (word (2 ^ w) L fa : ZMod (2 ^ M)) := by
    rw [hQa, Nat.cast_add, mul_add, hkill Qa, add_zero]
  have hgb : ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ M)) * (genNat q sh w k b : ZMod (2 ^ M)) =
      ((2 ^ s2 * sO : ℕ) : ZMod (2 ^ M)) * (word (2 ^ w) L fb : ZMod (2 ^ M)) := by
    rw [hQb, Nat.cast_add, mul_add, hkill Qb, add_zero]
  unfold unscaleHalf; dsimp only
  rw [Nat.one_shiftLeft]
  cases isOdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hyM ⊢
  · set T := word (2 ^ w) L (fun s => fa s + fb s)
    have hT_lt : 2 ^ s2 * T < 2 ^ M := by
      have h1 : T < (2 ^ w) ^ L := word_bound (2 ^ w) L _ (Nat.two_pow_pos w) (fun s hs => by
        have := ha s hs; have := hb s hs; dsimp [fa, fb]; omega)
      rw [← pow_mul] at h1; dsimp [M]; rw [pow_add, mul_comm (2 ^ (w * L))]
      exact Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos s2)
    apply unscaleN_eq hsO_pos hsO_odd ?_ (by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) hT_lt
    rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hyM, mul_add, hga, hgb, ← mul_add,
        ← Nat.cast_add, word_add, ← Nat.cast_mul]
  · set B := 2 ^ (w - 1)
    set T := word (2 ^ w) L (fun s => B + fa s - fb s)
    have hT_lt : 2 ^ s2 * T < 2 ^ M := by
      have h1 : T < (2 ^ w) ^ L := word_bound (2 ^ w) L _ (Nat.two_pow_pos w) (fun s hs => by
        have := ha s hs; have := hb s hs; dsimp [B, fa, fb]; omega)
      rw [← pow_mul] at h1; dsimp [M]; rw [pow_add, mul_comm (2 ^ (w * L))]
      exact Nat.mul_lt_mul_of_pos_left h1 (Nat.two_pow_pos s2)
    have hT_add : T + word (2 ^ w) L fb = word (2 ^ w) L (fun _ => B) + word (2 ^ w) L fa := by
      dsimp only [T]; rw [word_add, word_add]
      exact word_congr fun s hs => by have := hb s hs; dsimp [B, fa, fb]; omega
    have hbias : repW w L ((1 : ℕ) <<< (w - 1)) = word (2 ^ w) L (fun _ => B) := by
      rw [Nat.one_shiftLeft]; exact repW_eq w L B (by omega)
    apply unscaleN_eq hsO_pos hsO_odd ?_ (by rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)) hT_lt
    rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, Nat.cast_add, hyM, mul_sub, hga, hgb,
        hbias, Nat.shiftLeft_eq, show sO * word (2 ^ w) L (fun _ => B) * 2 ^ s2 =
          (2 ^ s2 * sO) * word (2 ^ w) L (fun _ => B) by ring, Nat.cast_mul]
    have hcast : (T : ZMod (2 ^ M)) = (word (2 ^ w) L (fun _ => B) : ZMod (2 ^ M)) +
        (word (2 ^ w) L fa : ZMod (2 ^ M)) - (word (2 ^ w) L fb : ZMod (2 ^ M)) := by
      have hc := congrArg (fun n : ℕ => (n : ZMod (2 ^ M))) hT_add
      push_cast at hc; linear_combination hc
    rw [Nat.cast_mul (2 ^ s2 * sO) T, hcast]; push_cast; ring


theorem runHalfFamOn_sound {α ι β : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {fam : GRFam α ι} (fs : GRFamSpec dom M fam)
    {sp : ModSpec} {sh w half : ℕ} {toSub : ι → ℕ} {ofSub : ℕ → ι} {elOf : ℕ × ι → ℕ}
    (hw1 : 1 ≤ w) (hsh : sh ≤ 4) (hphi : sp.phi = 2 * half)
    (hdom : ∀ j < half, dom (ofSub j))
    (hto : ∀ b < 2, ∀ j, dom j → b * half + toSub j < sp.phi ∧ elemIdx sp (b * half + toSub j) = elOf (b, j))
    (hof : ∀ c < sp.phi, elOf (if c < half then 0 else 1, ofSub (if c < half then c else c - half)) = elemIdx sp c)
    (hconv : ∀ N k1 k2 p,
      prodCyc 2 (M N) (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) p =
      powRep sp sh w (k1 + k2) N elOf p)
    {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    {ks : List ℕ}
    (hks_bd : ∀ k ∈ ks, ∀ c < sp.phi, ∀ s < lenK sh k,
      countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ (w - 1))
    (isOdd : Bool) (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    ∀ p ∈ runHalfFamOn fam toSub ofSub half sh w ks isOdd h1s onClass,
      p.1 ∈ ks ∧ p.2.length = half ∧ 2 * half = sp.phi ∧ ∀ j < half,
        p.2.getD j (onClass p.1 sh w 0) =
          onClass p.1 sh w (word (2 ^ w) (lenK sh p.1) (fun s =>
            if isOdd then 2 ^ (w - 1) +
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp j) (p.1 * origQ sh + s) -
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp (half + j)) (p.1 * origQ sh + s)
            else
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp j) (p.1 * origQ sh + s) +
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp (half + j)) (p.1 * origQ sh + s))) := by
  have hall := runHalfFam_spec hB fs hsh hphi hdom hto hconv hh1 ks isOdd
  intro p hp
  unfold runHalfFamOn at hp; rw [List.mem_map] at hp
  obtain ⟨⟨k, xs⟩, hmem, rfl⟩ := hp
  obtain ⟨hk_in, hxl, hxg⟩ := hall.2 k xs hmem
  refine ⟨hk_in, by simp [hxl], hphi.symm, fun j hj => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [hxl]; exact hj), List.getElem_map]
  have hgj := hxg j hj
  rw [List.getD_eq_getElem _ _ (hxl.symm ▸ hj)] at hgj
  congr 1
  set N := w * lenK sh k + (fam.s2 + 1)
  have hsO_pos : 0 < fam.sO := by rw [← fs.hsO N]; exact (fs.spec N).scaleO_pos
  have hsO_odd : fam.sO.Coprime 2 := by rw [← fs.hsO N]; exact (fs.spec N).scaleO_odd
  have he0 : elOf (0, ofSub j) = elemIdx sp j := by
    have := hof j (by omega); simp only [hj, ↓reduceIte] at this; exact this
  have he1 : elOf (1, ofSub j) = elemIdx sp (half + j) := by
    have := hof (half + j) (by omega)
    simp only [show ¬(half + j < half) by omega, ↓reduceIte, Nat.add_sub_cancel_left] at this; exact this
  exact unscaleHalf_eq hw1 hsO_pos hsO_odd isOdd
    (hks_bd k hk_in j (by omega)) (hks_bd k hk_in (half + j) (by omega))
    (by simpa [powRep, he0, he1] using hgj.2)


set_option maxHeartbeats 800000 in
theorem runHalfFam_c4_spec {α ι : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {fam : GRFam α ι} (fs : GRFamSpec dom M fam)
    {sp : ModSpec} {sh w half : ℕ} {toSub : ℕ × ι → ℕ} {ofSub : ℕ → ℕ × ι} {elOf : ℕ × ι → ℕ}
    (hsh : sh ≤ 4) (hphi : sp.phi = 2 * half)
    (hdom : ∀ j < half, (ofSub j).1 < 2 ∧ dom (ofSub j).2)
    (hto : ∀ b < 2, ∀ v < 2, ∀ r, dom r →
      b * half + toSub (v, r) < sp.phi ∧ elemIdx sp (b * half + toSub (v, r)) = elOf (2 * b + v, r))
    (hconv : ∀ N k1 k2 p,
      prodCyc 4 (M N) (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) p =
      powRep sp sh w (k1 + k2) N elOf p)
    {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    (ks : List ℕ) (isOdd : Bool) :
    let famH := if isOdd then famI fam else famC2 fam
    let out := runHalfFam famH toSub ofSub half sh w ks isOdd h1s
    ∀ k xs, (k, xs) ∈ out →
      k ∈ ks ∧ xs.length = half ∧
      let N := w * lenK sh k + (famH.s2 + 1)
      let R := powRep sp sh w k N elOf
      ∀ j < half, xs.getD j 0 < 2 ^ N ∧
        (xs.getD j 0 : ZMod (2 ^ N)) = ((2 ^ famH.s2 * famH.sO : ℕ) : ZMod (2 ^ N)) *
          (if isOdd then R ((ofSub j).1, (ofSub j).2) - R ((ofSub j).1 + 2, (ofSub j).2)
           else R ((ofSub j).1, (ofSub j).2) + R ((ofSub j).1 + 2, (ofSub j).2)) := by
  cases isOdd <;> dsimp only [Bool.false_eq_true, ↓reduceIte]
  · -- isOdd = false: famC2 fam (prodCyc 2 M)
    let famH := famC2 fam
    let fsH := famC2Spec hB fs
    let nOf := fun k => w * lenK sh k + (famH.s2 + 1)
    let capOf := fun k => (1 : ℕ) <<< nOf k
    let mOf := fun k => capOf k - 1
    let sgnR := fun k N (p : ℕ × ι) =>
      let R := powRep sp sh w k N elOf
      R (p.1 % 2, p.2) + R (p.1 % 2 + 2, p.2)
    have hcap_eq : ∀ k, capOf k = 2 ^ nOf k := fun k => Nat.one_shiftLeft _
    have hm_eq : ∀ k, mOf k = 2 ^ nOf k - 1 := fun k => by dsimp [mOf]; rw [hcap_eq]
    have hN_le : ∀ {k1 k2}, 2 ≤ k1 → k1 ≤ k2 → nOf k2 ≤ nOf k1 := fun {k1 k2} h1 h12 => by
      dsimp [nOf]; have h := lenK_anti (sh := sh) h1 h12; nlinarith only [h]
    have hBmul : ∀ N k1 k2 p, prodCyc 2 (M N) (sgnR k1 N) (sgnR k2 N) p = sgnR (k1 + k2) N p := fun N k1 k2 ⟨v, r⟩ => by
      have h0 := hconv N k1 k2 (0, r); have h1 := hconv N k1 k2 (1, r)
      have h2 := hconv N k1 k2 (2, r); have h3 := hconv N k1 k2 (3, r)
      unfold prodCyc at h0 h1 h2 h3 ⊢
      dsimp only [sgnR]
      rcases Nat.mod_two_eq_zero_or_one v with hv | hv
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0 h2 ⊢
        rw [show (v + 2 - 0) % 2 % 2 = 0 by omega, show (v + 2 - 1) % 2 % 2 = 1 by omega, hv]
        simp only [Nat.reduceMod, Nat.zero_add, Nat.reduceAdd, (hB N).blAddL, (hB N).blAddR]
        rw [← h0, ← h2]; ring
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1 h3 ⊢
        rw [show (v + 2 - 0) % 2 % 2 = 1 by omega, show (v + 2 - 1) % 2 % 2 = 0 by omega, hv]
        simp only [Nat.reduceMod, Nat.zero_add, Nat.reduceAdd, (hB N).blAddL, (hB N).blAddR]
        rw [← h1, ← h3]; ring
    have hfwd : ∀ k,
        let N := nOf k; let c := capOf k; let m := c - 1
        let x := (famH.mkG N).fwd fun j =>
          let idx := toSub j
          let a := (h1s.getD idx 0) &&& m
          let b := (h1s.getD (half + idx) 0) &&& m
          addN c a b
        (fsH.spec N).valid x ∧ (fsH.spec N).rep x (sgnR 1 N) := fun k => by
      apply (fsH.spec (nOf k)).fwd_ok; rintro ⟨v, r⟩ ⟨hv, hr⟩
      have h0 := hto 0 (by decide) v hv r hr; simp only [zero_mul, mul_zero, zero_add] at h0
      have h1 := hto 1 (by decide) v hv r hr; simp only [one_mul, mul_one] at h1
      rw [hcap_eq]
      have ha_lt : (h1s.getD (toSub (v, r)) 0) &&& (2 ^ nOf k - 1) < 2 ^ nOf k := by
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hb_lt : (h1s.getD (half + toSub (v, r)) 0) &&& (2 ^ nOf k - 1) < 2 ^ nOf k := by
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have ha_c : (((h1s.getD (toSub (v, r)) 0) &&& (2 ^ nOf k - 1) : ℕ) : ZMod (2 ^ nOf k)) = powRep sp sh w 1 (nOf k) elOf (v, r) := by
        rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h0.1, genNat_one_eq hsh, h0.2]; rfl
      have hb_c : (((h1s.getD (half + toSub (v, r)) 0) &&& (2 ^ nOf k - 1) : ℕ) : ZMod (2 ^ nOf k)) = powRep sp sh w 1 (nOf k) elOf (v + 2, r) := by
        rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h1.1, genNat_one_eq hsh, h1.2, show 2 + v = v + 2 by omega]; rfl
      dsimp only [sgnR]; rw [Nat.mod_eq_of_lt hv]
      exact ⟨addN_lt ha_lt hb_lt, by rw [addN_cast ha_lt hb_lt, ha_c, hb_c]⟩
    have hmk : ∀ {k1 k2} (h1 : 2 ≤ k1) (h12 : k1 ≤ k2) {t : ℕ} {x},
        (fsH.spec (nOf k1)).valid x → (fsH.spec (nOf k1)).rep x (sgnR t (nOf k1)) →
        (fsH.spec (nOf k2)).valid (famH.maskFn (mOf k2) x) ∧
        (fsH.spec (nOf k2)).rep (famH.maskFn (mOf k2) x) (sgnR t (nOf k2)) := fun {k1 k2} h1 h12 {t x} hv hr => by
      rw [hm_eq]; have h := fsH.mask_ok (hN_le h1 h12) hv hr
      exact ⟨h.1, (fsH.spec _).rep_congr (fun j => by dsimp only [sgnR, powRep]; simp only [map_add, map_natCast]) h.2⟩
    have hmul : ∀ {N t1 t2 : ℕ} {x y},
        (fsH.spec N).valid x → (fsH.spec N).valid y →
        (fsH.spec N).rep x (sgnR t1 N) → (fsH.spec N).rep y (sgnR t2 N) →
        (fsH.spec N).valid ((famH.mkG N).ops.mul x y) ∧
        (fsH.spec N).rep ((famH.mkG N).ops.mul x y) (sgnR (t1 + t2) N) := fun hx hy hrx hry =>
      let h := (fsH.spec _).okMul hx hy hrx hry; ⟨h.1, (fsH.spec _).rep_congr (hBmul _ _ _) h.2⟩
    have hsq : ∀ {N t : ℕ} {x},
        (fsH.spec N).valid x → (fsH.spec N).rep x (sgnR t N) →
        (fsH.spec N).valid ((famH.mkG N).ops.sq x) ∧
        (fsH.spec N).rep ((famH.mkG N).ops.sq x) (sgnR (t + t) N) := fun hx hrx =>
      let h := (fsH.spec _).okSq hx hrx; ⟨h.1, (fsH.spec _).rep_congr (hBmul _ _ _) h.2⟩
    have hext : ∀ {k : ℕ} {x}, k ∈ ks →
        (fsH.spec (nOf k)).valid x → (fsH.spec (nOf k)).rep x (sgnR k (nOf k)) →
        k ∈ ks ∧ ((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).length = half ∧
        ∀ j < half, ((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).getD j 0 < 2 ^ nOf k ∧
          ((((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).getD j 0 : ℕ) : ZMod (2 ^ nOf k)) =
            ((2 ^ famH.s2 * famH.sO : ℕ) : ZMod (2 ^ nOf k)) *
              (powRep sp sh w k (nOf k) elOf ((ofSub j).1, (ofSub j).2) + powRep sp sh w k (nOf k) elOf ((ofSub j).1 + 2, (ofSub j).2)) := fun {k x} hk hv hr => by
      refine ⟨hk, by simp, fun j hj => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
      have hi := (fsH.spec (nOf k)).inv_ok hv hr (hdom j hj)
      rw [fsH.hs2, fsH.hsO] at hi
      dsimp only [sgnR] at hi
      rw [Nat.mod_eq_of_lt (hdom j hj).1] at hi; exact hi
    dsimp only [runHalfFam]; split <;> intro k xs hmem
    · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
      have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
      have b3 := hmul b2_3.1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1 b2_3.2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
      have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
      have b4 := hsq b2_4.1 b2_4.2
      have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
      have b1_5 := hmk (by decide) (by decide : 2 ≤ 5) b1.1 b1.2
      have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b2.1 b2.2
      · exact hext (by simp) b3.1 b3.2
      · exact hext (by simp) b4.1 b4.2
      · exact hext (by simp) b5.1 b5.2
    · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
      have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
      have b4 := hsq b2_4.1 b2_4.2
      have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
      have b1_5 := hmk (by decide) (by decide : 3 ≤ 5) b1.1 b1.2
      have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b3.1 b3.2
      · exact hext (by simp) b4.1 b4.2
      · exact hext (by simp) b5.1 b5.2
    · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
      have b3 := hmul (hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2).1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1
        (hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2).2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b2.1 b2.2
      · exact hext (by simp) b3.1 b3.2
    · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
      have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
      have b3 := hmul b2_3.1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1 b2_3.2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
      have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
      have b4 := hsq b2_4.1 b2_4.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b2.1 b2.2
      · exact hext (by simp) b3.1 b3.2
      · exact hext (by simp) b4.1 b4.2
    · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
      have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
      have b4 := hsq b2_4.1 b2_4.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b3.1 b3.2
      · exact hext (by simp) b4.1 b4.2
    · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
      have b5 := hmul (hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2).1 (hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2).1
        (hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2).2 (hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b4.1 b4.2
      · exact hext (by simp) b5.1 b5.2
    · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b2.1 b2.2
    · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b3.1 b3.2
    · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b4.1 b4.2
    · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2; have b5 := hmul b4.1 b1.1 b4.2 b1.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b5.1 b5.2
    · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2; have b5 := hmul b4.1 b1.1 b4.2 b1.2
      have b2_6 := hmk (by decide) (by decide : 5 ≤ 6) b2.1 b2.2
      have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4.1 b4.2
      have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
      have b6_7 := hmk (by decide) (by decide : 6 ≤ 7) b6.1 b6.2
      have b1_7 := hmk (by decide) (by decide : 5 ≤ 7) b1.1 b1.2
      have b7 := hmul b6_7.1 b1_7.1 b6_7.2 b1_7.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b5.1 b5.2
      · exact hext (by simp) b6.1 b6.2
      · exact hext (by simp) b7.1 b7.2
    · simp at hmem
  · -- isOdd = true: famI fam (mulI M)
    let famH := famI fam
    let fsH := famISpec hB fs
    let nOf := fun k => w * lenK sh k + (famH.s2 + 1)
    let capOf := fun k => (1 : ℕ) <<< nOf k
    let mOf := fun k => capOf k - 1
    let sgnR := fun k N (p : ℕ × ι) =>
      let R := powRep sp sh w k N elOf
      if p.1 = 0 then R (0, p.2) - R (2, p.2) else R (1, p.2) - R (3, p.2)
    have hcap_eq : ∀ k, capOf k = 2 ^ nOf k := fun k => Nat.one_shiftLeft _
    have hm_eq : ∀ k, mOf k = 2 ^ nOf k - 1 := fun k => by dsimp [mOf]; rw [hcap_eq]
    have hN_le : ∀ {k1 k2}, 2 ≤ k1 → k1 ≤ k2 → nOf k2 ≤ nOf k1 := fun {k1 k2} h1 h12 => by
      dsimp [nOf]; have h := lenK_anti (sh := sh) h1 h12; nlinarith only [h]
    have hBmul : ∀ N k1 k2 p, mulI (M N) (sgnR k1 N) (sgnR k2 N) p = sgnR (k1 + k2) N p := fun N k1 k2 ⟨v, r⟩ => by
      have h0 := hconv N k1 k2 (0, r); have h1 := hconv N k1 k2 (1, r)
      have h2 := hconv N k1 k2 (2, r); have h3 := hconv N k1 k2 (3, r)
      unfold prodCyc at h0 h1 h2 h3
      unfold mulI; dsimp only [sgnR]
      by_cases hv : v = 0
      · simp only [hv, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, (hB N).blSubL, (hB N).blSubR]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h0 h2
        rw [← h0, ← h2]; ring
      · simp only [hv, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, (hB N).blSubL, (hB N).blSubR]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h1 h3
        rw [← h1, ← h3]; ring
    have hfwd : ∀ k,
        let N := nOf k; let c := capOf k; let m := c - 1
        let x := (famH.mkG N).fwd fun j =>
          let idx := toSub j
          let a := (h1s.getD idx 0) &&& m
          let b := (h1s.getD (half + idx) 0) &&& m
          subN c a b
        (fsH.spec N).valid x ∧ (fsH.spec N).rep x (sgnR 1 N) := fun k => by
      apply (fsH.spec (nOf k)).fwd_ok; rintro ⟨v, r⟩ ⟨hv, hr⟩
      have h0 := hto 0 (by decide) v hv r hr; simp only [zero_mul, mul_zero, zero_add] at h0
      have h1 := hto 1 (by decide) v hv r hr; simp only [one_mul, mul_one] at h1
      rw [hcap_eq]
      have ha_lt : (h1s.getD (toSub (v, r)) 0) &&& (2 ^ nOf k - 1) < 2 ^ nOf k := by
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have hb_lt : (h1s.getD (half + toSub (v, r)) 0) &&& (2 ^ nOf k - 1) < 2 ^ nOf k := by
        rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have ha_c : (((h1s.getD (toSub (v, r)) 0) &&& (2 ^ nOf k - 1) : ℕ) : ZMod (2 ^ nOf k)) = powRep sp sh w 1 (nOf k) elOf (v, r) := by
        rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h0.1, genNat_one_eq hsh, h0.2]; rfl
      have hb_c : (((h1s.getD (half + toSub (v, r)) 0) &&& (2 ^ nOf k - 1) : ℕ) : ZMod (2 ^ nOf k)) = powRep sp sh w 1 (nOf k) elOf (v + 2, r) := by
        rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h1.1, genNat_one_eq hsh, h1.2, show 2 + v = v + 2 by omega]; rfl
      dsimp only [sgnR]
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simp only [↓reduceIte]; exact ⟨subN_lt ha_lt hb_lt, by rw [subN_cast ha_lt hb_lt, ha_c, hb_c]⟩
      · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact ⟨subN_lt ha_lt hb_lt, by rw [subN_cast ha_lt hb_lt, ha_c, hb_c]⟩
    have hmk : ∀ {k1 k2} (h1 : 2 ≤ k1) (h12 : k1 ≤ k2) {t : ℕ} {x},
        (fsH.spec (nOf k1)).valid x → (fsH.spec (nOf k1)).rep x (sgnR t (nOf k1)) →
        (fsH.spec (nOf k2)).valid (famH.maskFn (mOf k2) x) ∧
        (fsH.spec (nOf k2)).rep (famH.maskFn (mOf k2) x) (sgnR t (nOf k2)) := fun {k1 k2} h1 h12 {t x} hv hr => by
      rw [hm_eq]; have h := fsH.mask_ok (hN_le h1 h12) hv hr
      exact ⟨h.1, (fsH.spec _).rep_congr (fun j => by dsimp only [sgnR, powRep]; split_ifs <;> simp only [map_sub, map_natCast]) h.2⟩
    have hmul : ∀ {N t1 t2 : ℕ} {x y},
        (fsH.spec N).valid x → (fsH.spec N).valid y →
        (fsH.spec N).rep x (sgnR t1 N) → (fsH.spec N).rep y (sgnR t2 N) →
        (fsH.spec N).valid ((famH.mkG N).ops.mul x y) ∧
        (fsH.spec N).rep ((famH.mkG N).ops.mul x y) (sgnR (t1 + t2) N) := fun hx hy hrx hry =>
      let h := (fsH.spec _).okMul hx hy hrx hry; ⟨h.1, (fsH.spec _).rep_congr (hBmul _ _ _) h.2⟩
    have hsq : ∀ {N t : ℕ} {x},
        (fsH.spec N).valid x → (fsH.spec N).rep x (sgnR t N) →
        (fsH.spec N).valid ((famH.mkG N).ops.sq x) ∧
        (fsH.spec N).rep ((famH.mkG N).ops.sq x) (sgnR (t + t) N) := fun hx hrx =>
      let h := (fsH.spec _).okSq hx hrx; ⟨h.1, (fsH.spec _).rep_congr (hBmul _ _ _) h.2⟩
    have hext : ∀ {k : ℕ} {x}, k ∈ ks →
        (fsH.spec (nOf k)).valid x → (fsH.spec (nOf k)).rep x (sgnR k (nOf k)) →
        k ∈ ks ∧ ((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).length = half ∧
        ∀ j < half, ((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).getD j 0 < 2 ^ nOf k ∧
          ((((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).getD j 0 : ℕ) : ZMod (2 ^ nOf k)) =
            ((2 ^ famH.s2 * famH.sO : ℕ) : ZMod (2 ^ nOf k)) *
              (powRep sp sh w k (nOf k) elOf ((ofSub j).1, (ofSub j).2) - powRep sp sh w k (nOf k) elOf ((ofSub j).1 + 2, (ofSub j).2)) := fun {k x} hk hv hr => by
      refine ⟨hk, by simp, fun j hj => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
      have hi := (fsH.spec (nOf k)).inv_ok hv hr (hdom j hj)
      rw [fsH.hs2, fsH.hsO] at hi
      dsimp only [sgnR] at hi
      rcases (by have := (hdom j hj).1; omega : (ofSub j).1 = 0 ∨ (ofSub j).1 = 1) with hv0 | hv1
      · simp only [hv0, ↓reduceIte] at hi ⊢; exact hi
      · simp only [hv1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hi ⊢; exact hi
    dsimp only [runHalfFam]; split <;> intro k xs hmem
    · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
      have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
      have b3 := hmul b2_3.1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1 b2_3.2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
      have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
      have b4 := hsq b2_4.1 b2_4.2
      have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
      have b1_5 := hmk (by decide) (by decide : 2 ≤ 5) b1.1 b1.2
      have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b2.1 b2.2
      · exact hext (by simp) b3.1 b3.2
      · exact hext (by simp) b4.1 b4.2
      · exact hext (by simp) b5.1 b5.2
    · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
      have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
      have b4 := hsq b2_4.1 b2_4.2
      have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
      have b1_5 := hmk (by decide) (by decide : 3 ≤ 5) b1.1 b1.2
      have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b3.1 b3.2
      · exact hext (by simp) b4.1 b4.2
      · exact hext (by simp) b5.1 b5.2
    · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
      have b3 := hmul (hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2).1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1
        (hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2).2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b2.1 b2.2
      · exact hext (by simp) b3.1 b3.2
    · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
      have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
      have b3 := hmul b2_3.1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1 b2_3.2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
      have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
      have b4 := hsq b2_4.1 b2_4.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b2.1 b2.2
      · exact hext (by simp) b3.1 b3.2
      · exact hext (by simp) b4.1 b4.2
    · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
      have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
      have b4 := hsq b2_4.1 b2_4.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b3.1 b3.2
      · exact hext (by simp) b4.1 b4.2
    · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
      have b5 := hmul (hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2).1 (hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2).1
        (hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2).2 (hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b4.1 b4.2
      · exact hext (by simp) b5.1 b5.2
    · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b2.1 b2.2
    · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b3.1 b3.2
    · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b4.1 b4.2
    · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2; have b5 := hmul b4.1 b1.1 b4.2 b1.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b5.1 b5.2
    · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2; have b5 := hmul b4.1 b1.1 b4.2 b1.2
      have b2_6 := hmk (by decide) (by decide : 5 ≤ 6) b2.1 b2.2
      have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4.1 b4.2
      have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
      have b6_7 := hmk (by decide) (by decide : 6 ≤ 7) b6.1 b6.2
      have b1_7 := hmk (by decide) (by decide : 5 ≤ 7) b1.1 b1.2
      have b7 := hmul b6_7.1 b1_7.1 b6_7.2 b1_7.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      · exact hext (by simp) b5.1 b5.2
      · exact hext (by simp) b6.1 b6.2
      · exact hext (by simp) b7.1 b7.2
    · simp at hmem


theorem runHalfFamOn_c4_sound {α ι β : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {fam : GRFam α ι} (fs : GRFamSpec dom M fam)
    {sp : ModSpec} {sh w half : ℕ} {toSub : ℕ × ι → ℕ} {ofSub : ℕ → ℕ × ι} {elOf : ℕ × ι → ℕ}
    (hw1 : 1 ≤ w) (hsh : sh ≤ 4) (hphi : sp.phi = 2 * half)
    (hdom : ∀ j < half, (ofSub j).1 < 2 ∧ dom (ofSub j).2)
    (hto : ∀ b < 2, ∀ v < 2, ∀ r, dom r →
      b * half + toSub (v, r) < sp.phi ∧ elemIdx sp (b * half + toSub (v, r)) = elOf (2 * b + v, r))
    (hof : ∀ j < half, elOf ((ofSub j).1, (ofSub j).2) = elemIdx sp j ∧
      elOf ((ofSub j).1 + 2, (ofSub j).2) = elemIdx sp (half + j))
    (hconv : ∀ N k1 k2 p,
      prodCyc 4 (M N) (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) p =
      powRep sp sh w (k1 + k2) N elOf p)
    {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    {ks : List ℕ}
    (hks_bd : ∀ k ∈ ks, ∀ c < sp.phi, ∀ s < lenK sh k,
      countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ (w - 1))
    (isOdd : Bool) (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    ∀ p ∈ (if isOdd then runHalfFamOn (famI fam) toSub ofSub half sh w ks true h1s onClass
           else runHalfFamOn (famC2 fam) toSub ofSub half sh w ks false h1s onClass),
      p.1 ∈ ks ∧ p.2.length = half ∧ 2 * half = sp.phi ∧ ∀ j < half,
        p.2.getD j (onClass p.1 sh w 0) =
          onClass p.1 sh w (word (2 ^ w) (lenK sh p.1) (fun s =>
            if isOdd then 2 ^ (w - 1) +
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp j) (p.1 * origQ sh + s) -
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp (half + j)) (p.1 * origQ sh + s)
            else
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp j) (p.1 * origQ sh + s) +
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp (half + j)) (p.1 * origQ sh + s))) := by
  have hall := runHalfFam_c4_spec hB fs hsh hphi hdom hto hconv hh1 ks isOdd
  intro p hp
  cases isOdd <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hall hp ⊢
    unfold runHalfFamOn at hp; rw [List.mem_map] at hp
    obtain ⟨⟨k, xs⟩, hmem, rfl⟩ := hp
    obtain ⟨hk_in, hxl, hxg⟩ := hall k xs hmem
    refine ⟨hk_in, by simp [hxl], hphi.symm, fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hxl]; exact hj), List.getElem_map]
    have hgj := hxg j hj
    rw [List.getD_eq_getElem _ _ (hxl.symm ▸ hj)] at hgj
    congr 1
    have hsO_pos : 0 < fam.sO := by rw [← fs.hsO 0]; exact (fs.spec 0).scaleO_pos
    have hsO_odd : fam.sO.Coprime 2 := by rw [← fs.hsO 0]; exact (fs.spec 0).scaleO_odd
    obtain ⟨he0, he1⟩ := hof j hj
    exact unscaleHalf_eq hw1 hsO_pos hsO_odd _ (hks_bd k hk_in j (by omega)) (hks_bd k hk_in (half + j) (by omega))
      (by simpa [famC2, famI, powRep, he0, he1] using hgj.2))


theorem runHalfFam_generic_spec {α ι : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    {famH : GRFam α ι} (fsH : GRFamSpec dom M famH)
    {sh w half : ℕ} {toSub : ι → ℕ} {ofSub : ℕ → ι} {h1s : List ℕ} {ks : List ℕ} {isOdd : Bool}
    (sgnR : ∀ k N, ι → ZMod (2 ^ N))
    (hdom : ∀ j < half, dom (ofSub j))
    (hBmul : ∀ N k1 k2 p, M N (sgnR k1 N) (sgnR k2 N) p = sgnR (k1 + k2) N p)
    (hmask : ∀ {N' N : ℕ} (h : N' ≤ N) (t : ℕ) (p : ι), cast2 h (sgnR t N p) = sgnR t N' p)
    (hfwd : ∀ k,
      let N := w * lenK sh k + (famH.s2 + 1); let c := (1 : ℕ) <<< N; let m := c - 1
      let x := (famH.mkG N).fwd fun j =>
        let idx := toSub j; let a := (h1s.getD idx 0) &&& m; let b := (h1s.getD (half + idx) 0) &&& m
        if isOdd then subN c a b else addN c a b
      (fsH.spec N).valid x ∧ (fsH.spec N).rep x (sgnR 1 N)) :
    ∀ k xs, (k, xs) ∈ runHalfFam famH toSub ofSub half sh w ks isOdd h1s →
      k ∈ ks ∧ xs.length = half ∧
      let N := w * lenK sh k + (famH.s2 + 1)
      ∀ j < half, xs.getD j 0 < 2 ^ N ∧
        (xs.getD j 0 : ZMod (2 ^ N)) = ((2 ^ famH.s2 * famH.sO : ℕ) : ZMod (2 ^ N)) * sgnR k N (ofSub j) := by
  let nOf := fun k => w * lenK sh k + (famH.s2 + 1)
  let capOf := fun k => (1 : ℕ) <<< nOf k
  let mOf := fun k => capOf k - 1
  have hm_eq : ∀ k, mOf k = 2 ^ nOf k - 1 := fun k => by dsimp [mOf, capOf]; rw [Nat.one_shiftLeft]
  have hN_le : ∀ {k1 k2}, 2 ≤ k1 → k1 ≤ k2 → nOf k2 ≤ nOf k1 := fun {k1 k2} h1 h12 => by
    dsimp [nOf]; have h := lenK_anti (sh := sh) h1 h12; nlinarith only [h]
  have hmk : ∀ {k1 k2} (h1 : 2 ≤ k1) (h12 : k1 ≤ k2) {t : ℕ} {x},
      (fsH.spec (nOf k1)).valid x → (fsH.spec (nOf k1)).rep x (sgnR t (nOf k1)) →
      (fsH.spec (nOf k2)).valid (famH.maskFn (mOf k2) x) ∧
      (fsH.spec (nOf k2)).rep (famH.maskFn (mOf k2) x) (sgnR t (nOf k2)) := fun {k1 k2} h1 h12 {t x} hv hr => by
    rw [hm_eq]; have h := fsH.mask_ok (hN_le h1 h12) hv hr
    exact ⟨h.1, (fsH.spec _).rep_congr (fun j => hmask _ t j) h.2⟩
  have hmul : ∀ {N t1 t2 : ℕ} {x y},
      (fsH.spec N).valid x → (fsH.spec N).valid y →
      (fsH.spec N).rep x (sgnR t1 N) → (fsH.spec N).rep y (sgnR t2 N) →
      (fsH.spec N).valid ((famH.mkG N).ops.mul x y) ∧
      (fsH.spec N).rep ((famH.mkG N).ops.mul x y) (sgnR (t1 + t2) N) := fun hx hy hrx hry =>
    let h := (fsH.spec _).okMul hx hy hrx hry; ⟨h.1, (fsH.spec _).rep_congr (hBmul _ _ _) h.2⟩
  have hsq : ∀ {N t : ℕ} {x},
      (fsH.spec N).valid x → (fsH.spec N).rep x (sgnR t N) →
      (fsH.spec N).valid ((famH.mkG N).ops.sq x) ∧
      (fsH.spec N).rep ((famH.mkG N).ops.sq x) (sgnR (t + t) N) := fun hx hrx =>
    let h := (fsH.spec _).okSq hx hrx; ⟨h.1, (fsH.spec _).rep_congr (hBmul _ _ _) h.2⟩
  have hext : ∀ {k : ℕ} {x}, k ∈ ks →
      (fsH.spec (nOf k)).valid x → (fsH.spec (nOf k)).rep x (sgnR k (nOf k)) →
      k ∈ ks ∧ ((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).length = half ∧
      ∀ j < half, ((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).getD j 0 < 2 ^ nOf k ∧
        ((((List.range half).map fun j => (famH.mkG (nOf k)).inv x (ofSub j)).getD j 0 : ℕ) : ZMod (2 ^ nOf k)) =
          ((2 ^ famH.s2 * famH.sO : ℕ) : ZMod (2 ^ nOf k)) * sgnR k (nOf k) (ofSub j) := fun {k x} hk hv hr => by
    refine ⟨hk, by simp, fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_map, List.getElem_range]
    have hi := (fsH.spec (nOf k)).inv_ok hv hr (hdom j hj)
    rwa [fsH.hs2, fsH.hsO] at hi
  unfold runHalfFam; dsimp only; split <;> intro k xs hmem
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b3 := hmul b2_3.1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1 b2_3.2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
    have b4 := hsq b2_4.1 b2_4.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b1_5 := hmk (by decide) (by decide : 2 ≤ 5) b1.1 b1.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
  · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
    have b4 := hsq b2_4.1 b2_4.2
    have b4_5 := hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2
    have b1_5 := hmk (by decide) (by decide : 3 ≤ 5) b1.1 b1.2
    have b5 := hmul b4_5.1 b1_5.1 b4_5.2 b1_5.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b3 := hmul (hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2).1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1
      (hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2).2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    have b2_3 := hmk (by decide) (by decide : 2 ≤ 3) b2.1 b2.2
    have b3 := hmul b2_3.1 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).1 b2_3.2 (hmk (by decide) (by decide : 2 ≤ 3) b1.1 b1.2).2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2_3.1 b2_3.2
    have b4 := hsq b2_4.1 b2_4.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b2.1 b2.2
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    have b2_4 := hmk (by decide) (by decide : 3 ≤ 4) b2.1 b2.2
    have b4 := hsq b2_4.1 b2_4.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b3.1 b3.2
    · exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    have b5 := hmul (hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2).1 (hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2).1
      (hmk (by decide) (by decide : 4 ≤ 5) b4.1 b4.2).2 (hmk (by decide) (by decide : 4 ≤ 5) b1.1 b1.2).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b4.1 b4.2
    · exact hext (by simp) b5.1 b5.2
  · have b1 := hfwd 2; have b2 := hsq b1.1 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b2.1 b2.2
  · have b1 := hfwd 3; have b2 := hsq b1.1 b1.2; have b3 := hmul b2.1 b1.1 b2.2 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b3.1 b3.2
  · have b1 := hfwd 4; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b4.1 b4.2
  · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2; have b5 := hmul b4.1 b1.1 b4.2 b1.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases Prod.mk.inj hmem with ⟨rfl, rfl⟩; exact hext (by simp) b5.1 b5.2
  · have b1 := hfwd 5; have b2 := hsq b1.1 b1.2; have b4 := hsq b2.1 b2.2; have b5 := hmul b4.1 b1.1 b4.2 b1.2
    have b2_6 := hmk (by decide) (by decide : 5 ≤ 6) b2.1 b2.2
    have b4_6 := hmk (by decide) (by decide : 5 ≤ 6) b4.1 b4.2
    have b6 := hmul b4_6.1 b2_6.1 b4_6.2 b2_6.2
    have b6_7 := hmk (by decide) (by decide : 6 ≤ 7) b6.1 b6.2
    have b1_7 := hmk (by decide) (by decide : 5 ≤ 7) b1.1 b1.2
    have b7 := hmul b6_7.1 b1_7.1 b6_7.2 b1_7.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact hext (by simp) b5.1 b5.2
    · exact hext (by simp) b6.1 b6.2
    · exact hext (by simp) b7.1 b7.2
  · simp at hmem


theorem runHalfFam_c8_spec {α ι : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {fam : GRFam α ι} (fs : GRFamSpec dom M fam)
    {sp : ModSpec} {sh w half : ℕ} {toSub : ℕ × ι → ℕ} {ofSub : ℕ → ℕ × ι} {elOf : ℕ × ι → ℕ}
    (hsh : sh ≤ 4) (hphi : sp.phi = 2 * half)
    (hdom : ∀ j < half, (ofSub j).1 < 4 ∧ dom (ofSub j).2)
    (hto : ∀ b < 2, ∀ v < 4, ∀ r, dom r →
      b * half + toSub (v, r) < sp.phi ∧ elemIdx sp (b * half + toSub (v, r)) = elOf (4 * b + v, r))
    (hconv : ∀ N k1 k2 p,
      prodCyc 8 (M N) (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) p =
      powRep sp sh w (k1 + k2) N elOf p)
    {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    (ks : List ℕ) (isOdd : Bool) :
    let famH := if isOdd then famNeg4 fam else famC4 fam
    let out := runHalfFam famH toSub ofSub half sh w ks isOdd h1s
    ∀ k xs, (k, xs) ∈ out →
      k ∈ ks ∧ xs.length = half ∧
      let N := w * lenK sh k + (famH.s2 + 1)
      let R := powRep sp sh w k N elOf
      ∀ j < half, xs.getD j 0 < 2 ^ N ∧
        (xs.getD j 0 : ZMod (2 ^ N)) = ((2 ^ famH.s2 * famH.sO : ℕ) : ZMod (2 ^ N)) *
          (if isOdd then R ((ofSub j).1, (ofSub j).2) - R ((ofSub j).1 + 4, (ofSub j).2)
           else R ((ofSub j).1, (ofSub j).2) + R ((ofSub j).1 + 4, (ofSub j).2)) := by
  cases isOdd <;> dsimp only [Bool.false_eq_true, ↓reduceIte]
  · let sgnR : ∀ k N, ℕ × ι → ZMod (2 ^ N) := fun k N p =>
      powRep sp sh w k N elOf (p.1 % 4, p.2) + powRep sp sh w k N elOf (p.1 % 4 + 4, p.2)
    have hgen := runHalfFam_generic_spec (famC4Spec hB fs) (sh := sh) (w := w) (half := half)
      (toSub := toSub) (ofSub := ofSub) (h1s := h1s) (ks := ks) (isOdd := false) sgnR hdom
      (fun N k1 k2 ⟨v, r⟩ => by
        have hm4 : v % 4 < 4 := Nat.mod_lt v (by decide)
        have h0 := hconv N k1 k2 (v % 4, r); have h4 := hconv N k1 k2 (v % 4 + 4, r)
        have hev := prodCyc8_even_eq (hB N) (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) (v % 4) hm4 r
        rw [h0, h4] at hev
        dsimp only [sgnR]; rw [← hev]; unfold prodCyc
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd4 := mem_range.mp hd
        have hmod1 : d % 4 = d := Nat.mod_eq_of_lt hd4
        have hmod2 : (v + 4 - d) % 4 = (v % 4 + 4 - d) % 4 := by
          have hv4 := Nat.div_add_mod v 4
          have h1 : v + 4 - d = 4 * (v / 4) + (v % 4 + 4 - d) := by omega
          rw [h1, Nat.mul_add_mod]
        have hmod3 : ((v + 4 - d) % 4) % 4 = (v % 4 + 4 - d) % 4 := by rw [Nat.mod_mod, hmod2]
        have hf : (fun j => powRep sp sh w k1 N elOf (d % 4, j) + powRep sp sh w k1 N elOf (d % 4 + 4, j)) =
            (fun j => powRep sp sh w k1 N elOf (d, j) + powRep sp sh w k1 N elOf (d + 4, j)) := funext fun j => by rw [hmod1]
        have hg : (fun j => powRep sp sh w k2 N elOf (((v + 4 - d) % 4) % 4, j) + powRep sp sh w k2 N elOf (((v + 4 - d) % 4) % 4 + 4, j)) =
            (fun j => powRep sp sh w k2 N elOf ((v % 4 + 4 - d) % 4, j) + powRep sp sh w k2 N elOf ((v % 4 + 4 - d) % 4 + 4, j)) := funext fun j => by rw [hmod3]
        rw [hf, hg])
      (fun h t p => by dsimp only [sgnR, powRep]; simp only [map_add, map_natCast])
      (fun k => by
        dsimp only [Bool.false_eq_true, ↓reduceIte]
        apply ((famC4Spec hB fs).spec _).fwd_ok; rintro ⟨v, r⟩ ⟨hv, hr⟩
        have h0 := hto 0 (by decide) v hv r hr; simp only [zero_mul, mul_zero, zero_add] at h0
        have h1 := hto 1 (by decide) v hv r hr; simp only [one_mul, mul_one] at h1
        dsimp only [sgnR]; simp only [Nat.one_shiftLeft, Bool.false_eq_true, ↓reduceIte]
        have ha_lt : (h1s.getD (toSub (v, r)) 0) &&& (2 ^ (w * lenK sh k + ((famC4 fam).s2 + 1)) - 1) < 2 ^ (w * lenK sh k + ((famC4 fam).s2 + 1)) := by
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hb_lt : (h1s.getD (half + toSub (v, r)) 0) &&& (2 ^ (w * lenK sh k + ((famC4 fam).s2 + 1)) - 1) < 2 ^ (w * lenK sh k + ((famC4 fam).s2 + 1)) := by
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have ha_c : (((h1s.getD (toSub (v, r)) 0) &&& (2 ^ (w * lenK sh k + ((famC4 fam).s2 + 1)) - 1) : ℕ) : ZMod (2 ^ (w * lenK sh k + ((famC4 fam).s2 + 1)))) = powRep sp sh w 1 _ elOf (v, r) := by
          rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h0.1, genNat_one_eq hsh, h0.2]; rfl
        have hb_c : (((h1s.getD (half + toSub (v, r)) 0) &&& (2 ^ (w * lenK sh k + ((famC4 fam).s2 + 1)) - 1) : ℕ) : ZMod (2 ^ (w * lenK sh k + ((famC4 fam).s2 + 1)))) = powRep sp sh w 1 _ elOf (v + 4, r) := by
          rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h1.1, genNat_one_eq hsh, h1.2, show 4 + v = v + 4 by omega]; rfl
        rw [Nat.mod_eq_of_lt hv]
        exact ⟨addN_lt ha_lt hb_lt, by rw [addN_cast ha_lt hb_lt, ha_c, hb_c]⟩)
    intro k xs hmem
    obtain ⟨hk, hl, hg⟩ := hgen k xs hmem
    exact ⟨hk, hl, fun j hj => by have h := hg j hj; dsimp only [sgnR] at h; rw [Nat.mod_eq_of_lt (hdom j hj).1] at h; exact h⟩
  · let sgnR : ∀ k N, ℕ × ι → ZMod (2 ^ N) := fun k N p =>
      powRep sp sh w k N elOf (if p.1 < 4 then p.1 else 3, p.2) -
      powRep sp sh w k N elOf ((if p.1 < 4 then p.1 else 3) + 4, p.2)
    have hgen := runHalfFam_generic_spec (famNeg4Spec hB fs) (sh := sh) (w := w) (half := half)
      (toSub := toSub) (ofSub := ofSub) (h1s := h1s) (ks := ks) (isOdd := true) sgnR hdom
      (fun N k1 k2 ⟨v, r⟩ => by
        set u := if v < 4 then v else 3
        have hu : u < 4 := by dsimp only [u]; split_ifs <;> omega
        have h0 := hconv N k1 k2 (u, r); have h4 := hconv N k1 k2 (u + 4, r)
        have hod := prodCyc8_odd_eq (hB N) (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) u hu r
        rw [h0, h4] at hod
        dsimp only [sgnR]; rw [← hod]
        have hu_eq : ∀ a < 4, (if a < 4 then a else 3) = a := fun a ha => if_pos ha
        unfold mulNeg4
        have h0_lt : (0 : ℕ) < 4 := by decide
        have h1_lt : (1 : ℕ) < 4 := by decide
        have h2_lt : (2 : ℕ) < 4 := by decide
        have h3_lt : (3 : ℕ) < 4 := by decide
        simp only [hu_eq 0 h0_lt, hu_eq 1 h1_lt, hu_eq 2 h2_lt, hu_eq 3 h3_lt]
        by_cases hv4 : v < 4
        · have huv : u = v := if_pos hv4
          rw [huv]
        · have huv : u = 3 := if_neg hv4
          rw [huv]
          have hv0 : v ≠ 0 := by omega
          have hv1 : v ≠ 1 := by omega
          have hv2 : v ≠ 2 := by omega
          simp only [hv0, hv1, hv2, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte])
      (fun h t p => by dsimp only [sgnR, powRep]; simp only [map_sub, map_natCast])
      (fun k => by
        dsimp only [↓reduceIte]
        apply ((famNeg4Spec hB fs).spec _).fwd_ok; rintro ⟨v, r⟩ ⟨hv, hr⟩
        have h0 := hto 0 (by decide) v hv r hr; simp only [zero_mul, mul_zero, zero_add] at h0
        have h1 := hto 1 (by decide) v hv r hr; simp only [one_mul, mul_one] at h1
        dsimp only [sgnR]; simp only [Nat.one_shiftLeft, hv, ↓reduceIte]
        have ha_lt : (h1s.getD (toSub (v, r)) 0) &&& (2 ^ (w * lenK sh k + ((famNeg4 fam).s2 + 1)) - 1) < 2 ^ (w * lenK sh k + ((famNeg4 fam).s2 + 1)) := by
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have hb_lt : (h1s.getD (half + toSub (v, r)) 0) &&& (2 ^ (w * lenK sh k + ((famNeg4 fam).s2 + 1)) - 1) < 2 ^ (w * lenK sh k + ((famNeg4 fam).s2 + 1)) := by
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
        have ha_c : (((h1s.getD (toSub (v, r)) 0) &&& (2 ^ (w * lenK sh k + ((famNeg4 fam).s2 + 1)) - 1) : ℕ) : ZMod (2 ^ (w * lenK sh k + ((famNeg4 fam).s2 + 1)))) = powRep sp sh w 1 _ elOf (v, r) := by
          rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h0.1, genNat_one_eq hsh, h0.2]; rfl
        have hb_c : (((h1s.getD (half + toSub (v, r)) 0) &&& (2 ^ (w * lenK sh k + ((famNeg4 fam).s2 + 1)) - 1) : ℕ) : ZMod (2 ^ (w * lenK sh k + ((famNeg4 fam).s2 + 1)))) = powRep sp sh w 1 _ elOf (v + 4, r) := by
          rw [Nat.and_two_pow_sub_one_eq_mod, ZMod.natCast_mod, hh1 _ h1.1, genNat_one_eq hsh, h1.2, show 4 + v = v + 4 by omega]; rfl
        exact ⟨subN_lt ha_lt hb_lt, by rw [subN_cast ha_lt hb_lt, ha_c, hb_c]⟩)
    intro k xs hmem
    obtain ⟨hk, hl, hg⟩ := hgen k xs hmem
    exact ⟨hk, hl, fun j hj => by have h := hg j hj; dsimp only [sgnR] at h; rw [if_pos (hdom j hj).1] at h; exact h⟩


theorem runHalfFamOn_c8_sound {α ι β : Type} {dom : ι → Prop}
    {M : ∀ N, (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N)) → (ι → ZMod (2 ^ N))}
    (hB : ∀ N, Bilin (M N)) {fam : GRFam α ι} (fs : GRFamSpec dom M fam)
    {sp : ModSpec} {sh w half : ℕ} {toSub : ℕ × ι → ℕ} {ofSub : ℕ → ℕ × ι} {elOf : ℕ × ι → ℕ}
    (hw1 : 1 ≤ w) (hsh : sh ≤ 4) (hphi : sp.phi = 2 * half)
    (hdom : ∀ j < half, (ofSub j).1 < 4 ∧ dom (ofSub j).2)
    (hto : ∀ b < 2, ∀ v < 4, ∀ r, dom r →
      b * half + toSub (v, r) < sp.phi ∧ elemIdx sp (b * half + toSub (v, r)) = elOf (4 * b + v, r))
    (hof : ∀ j < half, elOf ((ofSub j).1, (ofSub j).2) = elemIdx sp j ∧
      elOf ((ofSub j).1 + 4, (ofSub j).2) = elemIdx sp (half + j))
    (hconv : ∀ N k1 k2 p,
      prodCyc 8 (M N) (powRep sp sh w k1 N elOf) (powRep sp sh w k2 N elOf) p =
      powRep sp sh w (k1 + k2) N elOf p)
    {h1s : List ℕ}
    (hh1 : ∀ c < sp.phi, h1s.getD c 0 = word (2 ^ w) (totalLenQ sh)
      (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s)))
    {ks : List ℕ}
    (hks_bd : ∀ k ∈ ks, ∀ c < sp.phi, ∀ s < lenK sh k,
      countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ (w - 1))
    (isOdd : Bool) (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    ∀ p ∈ (if isOdd then runHalfFamOn (famNeg4 fam) toSub ofSub half sh w ks true h1s onClass
           else runHalfFamOn (famC4 fam) toSub ofSub half sh w ks false h1s onClass),
      p.1 ∈ ks ∧ p.2.length = half ∧ 2 * half = sp.phi ∧ ∀ j < half,
        p.2.getD j (onClass p.1 sh w 0) =
          onClass p.1 sh w (word (2 ^ w) (lenK sh p.1) (fun s =>
            if isOdd then 2 ^ (w - 1) +
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp j) (p.1 * origQ sh + s) -
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp (half + j)) (p.1 * origQ sh + s)
            else
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp j) (p.1 * origQ sh + s) +
              countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp (half + j)) (p.1 * origQ sh + s))) := by
  have hall := runHalfFam_c8_spec hB fs hsh hphi hdom hto hconv hh1 ks isOdd
  intro p hp
  cases isOdd <;> (
    simp only [Bool.false_eq_true, ↓reduceIte] at hall hp ⊢
    unfold runHalfFamOn at hp; rw [List.mem_map] at hp
    obtain ⟨⟨k, xs⟩, hmem, rfl⟩ := hp
    obtain ⟨hk_in, hxl, hxg⟩ := hall k xs hmem
    refine ⟨hk_in, by simp [hxl], hphi.symm, fun j hj => ?_⟩
    rw [List.getD_eq_getElem _ _ (by simp [hxl]; exact hj), List.getElem_map]
    have hgj := hxg j hj
    rw [List.getD_eq_getElem _ _ (hxl.symm ▸ hj)] at hgj
    congr 1
    have hsO_pos : 0 < fam.sO := by rw [← fs.hsO 0]; exact (fs.spec 0).scaleO_pos
    have hsO_odd : fam.sO.Coprime 2 := by rw [← fs.hsO 0]; exact (fs.spec 0).scaleO_odd
    obtain ⟨he0, he1⟩ := hof j hj
    exact unscaleHalf_eq hw1 hsO_pos hsO_odd _ (hks_bd k hk_in j (by omega)) (hks_bd k hk_in (half + j) (by omega))
      (by simpa [famC4, famNeg4, powRep, he0, he1] using hgj.2))


theorem evalModC2HalfOn_sound {β : Type} {sp : ModSpec} (hsv : SpecValid sp)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBitsOf sp r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 4 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w : ℕ} {ks : List ℕ} {isOdd inc1 : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 4) (hw16 : 16 ≤ w)
    (hks_ok : ∀ t ∈ ks, 2 ≤ t ∧ t ≤ (if sh = 0 then 4 else 7) ∧ shOf sp t = sh ∧ ub sh t + 1 ≤ w)
    (hinc1 : inc1 = true → sh = sp.shMin)
    (onClass : ℕ → ℕ → ℕ → ℕ → β) :
    (∀ v, (1, v) ∈ evalModC2HalfOn sp rows sh w ks isOdd inc1 onClass →
      shOf sp 1 = sh ∧ v.length = sp.phi ∧ ∀ c < sp.phi,
        v.getD c (onClass 1 sh w 0) = onClass 1 sh w (word (2 ^ w) (totalLenQ sh)
          (fun s => countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s))) ∧
        ∀ s < totalLenQ sh, countQ sp.q BCUT (MicroGrid.binQ sh) 1 (elemIdx sp c) (origQ sh + s) < 2 ^ w) ∧
    (∀ k v, 2 ≤ k → (k, v) ∈ evalModC2HalfOn sp rows sh w ks isOdd inc1 onClass →
      k ∈ ks ∧ k ≤ 7 ∧ shOf sp k = sh ∧ 2 * v.length = sp.phi ∧
      (∀ c < sp.phi, ∀ s < lenK sh k,
        countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp c) (k * origQ sh + s) < 2 ^ (w - 1)) ∧
      ∀ j < v.length,
        v.getD j (onClass k sh w 0) = onClass k sh w (word (2 ^ w) (lenK sh k) (fun s =>
          if isOdd then 2 ^ (w - 1) +
            countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp j) (k * origQ sh + s) -
            countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp (v.length + j)) (k * origQ sh + s)
          else
            countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp j) (k * origQ sh + s) +
            countQ sp.q BCUT (MicroGrid.binQ sh) k (elemIdx sp (v.length + j)) (k * origQ sh + s)))) := by
  have hh1 := buildAllH1Fast_sound hsv hmono hlen hrows hsh_ge hsh3 hw16
  have hphi := hsv.2.2.2.2.2.2.2.2.2.2.1
  have hw1 : 1 ≤ w := by omega
  have hks_bd : ∀ t ∈ ks, ∀ c < sp.phi, ∀ s < lenK sh t,
      countQ sp.q BCUT (MicroGrid.binQ sh) t (elemIdx sp c) (t * origQ sh + s) < 2 ^ (w - 1) := fun t ht c _ s hs => by
    obtain ⟨ht2, htm, _, htu⟩ := hks_ok t ht
    exact (hub sp.q (elemIdx sp c) sh t hsh3 (by omega) htm s hs).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  set h1s := buildAllH1Fast sp rows sh w
  have hdisp : ∀ p ∈ (match sp.m1, sp.m2, sp.m3 with
      | 2, 3, 7  => runHalfFamOn (famC3 (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 21 sh w ks isOdd h1s onClass
      | 1, 2, 9  => runHalfFamOn famC9 id id 9 sh w ks isOdd h1s onClass
      | 1, 2, 16 => runHalfFamOn famC16 id id 16 sh w ks isOdd h1s onClass
      | 2, 4, 3  => runHalfFamOn (famC4 (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun j => (j / 3, j % 3, ())) 12 sh w ks isOdd h1s onClass
      | 2, 2, 5  => runHalfFamOn (famC2 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 10 sh w ks isOdd h1s onClass
      | 2, 2, 3  => runHalfFamOn (famC2 (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun j => (j / 3, j % 3, ())) 6 sh w ks isOdd h1s onClass
      | 1, 2, 4  => runHalfFamOn (famC4 famUnit) (fun (r, _) => r) (fun j => (j, ())) 4 sh w ks isOdd h1s onClass
      | 1, 2, 3  => runHalfFamOn (famC3 famUnit) (fun (r, _) => r) (fun j => (j, ())) 3 sh w ks isOdd h1s onClass
      | 1, 2, 5 => runHalfFamOn (famPrimeCyc 5) id id 5 sh w ks isOdd h1s onClass
      | 1, 2, 11 => runHalfFamOn (famPrimeCyc 11) id id 11 sh w ks isOdd h1s onClass
      | 1, 2, 23 => runHalfFamOn (famPrimeCyc 23) id id 23 sh w ks isOdd h1s onClass
      | 2, 3, 5 => runHalfFamOn (famC3 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 15 sh w ks isOdd h1s onClass
      | 2, 1, 1 => runHalfFamOn famUnit (fun _ => 0) (fun _ => ()) 1 sh w ks isOdd h1s onClass
      | 1, 4, 9 => if isOdd then runHalfFamOn (famI famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 sh w ks true h1s onClass
                   else runHalfFamOn (famC2 famC9) (fun (v, r) => v * 9 + r) (fun j => (j / 9, j % 9)) 18 sh w ks false h1s onClass
      | 1, 4, 7 => if isOdd then runHalfFamOn (famI (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 sh w ks true h1s onClass
                   else runHalfFamOn (famC2 (famPrimeCyc 7)) (fun (v, r) => v * 7 + r) (fun j => (j / 7, j % 7)) 14 sh w ks false h1s onClass
      | 1, 4, 5 => if isOdd then runHalfFamOn (famI (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 10 sh w ks true h1s onClass
                   else runHalfFamOn (famC2 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 10 sh w ks false h1s onClass
      | 1, 4, 3 => if isOdd then runHalfFamOn (famI (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun j => (j / 3, j % 3, ())) 6 sh w ks true h1s onClass
                   else runHalfFamOn (famC2 (famC3 famUnit)) (fun (v, r, _) => v * 3 + r) (fun j => (j / 3, j % 3, ())) 6 sh w ks false h1s onClass
      | 1, 8, 5 => if isOdd then runHalfFamOn (famNeg4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 20 sh w ks true h1s onClass
                   else runHalfFamOn (famC4 (famPrimeCyc 5)) (fun (v, r) => v * 5 + r) (fun j => (j / 5, j % 5)) 20 sh w ks false h1s onClass
      | _, _, _  => []),
      p.1 ∈ ks ∧ 2 * p.2.length = sp.phi ∧ ∀ j < p.2.length,
        p.2.getD j (onClass p.1 sh w 0) = onClass p.1 sh w (word (2 ^ w) (lenK sh p.1) (fun s =>
          if isOdd then 2 ^ (w - 1) +
            countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp j) (p.1 * origQ sh + s) -
            countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp (p.2.length + j)) (p.1 * origQ sh + s)
          else
            countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp j) (p.1 * origQ sh + s) +
            countQ sp.q BCUT (MicroGrid.binQ sh) p.1 (elemIdx sp (p.2.length + j)) (p.1 * origQ sh + s))) := by
    split
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc (bilin_cyc1 7))
        (famC3Spec (fun _ => bilin_cyc1 7) (famPrimeCycSpec (by decide) (by decide) (by decide)))
        (elOf := fun (u, v, r) => elem sp u v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide)⟩)
        (fun b hb ⟨v, r⟩ ⟨hv, hr⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3, mul_add, add_mul, mul_assoc, add_assoc] using elemIdx_triple hsv (u := b) (v := v) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_3c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_cyc1 9) famC9Spec
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => hj)
        (fun b hb r hr => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_cyc1 16) famC16Spec
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => hj)
        (fun b hb r hr => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc (bilin_prodCyc bilin_unit))
        (famC4Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec))
        (elOf := fun (u, v, r, _) => elem sp u v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide), trivial⟩)
        (fun b hb ⟨v, r, _⟩ ⟨hv, hr, _⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3, mul_add, add_mul, mul_assoc, add_assoc] using elemIdx_triple hsv (u := b) (v := v) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_3u hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc (bilin_cyc1 5))
        (famC2Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide)))
        (elOf := fun (u, v, r) => elem sp u v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide)⟩)
        (fun b hb ⟨v, r⟩ ⟨hv, hr⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3, mul_add, add_mul, mul_assoc, add_assoc] using elemIdx_triple hsv (u := b) (v := v) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_3c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc (bilin_prodCyc bilin_unit))
        (famC2Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec))
        (elOf := fun (u, v, r, _) => elem sp u v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide), trivial⟩)
        (fun b hb ⟨v, r, _⟩ ⟨hv, hr, _⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3, mul_add, add_mul, mul_assoc, add_assoc] using elemIdx_triple hsv (u := b) (v := v) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_3u hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc bilin_unit)
        (famC4Spec (fun _ => bilin_unit) famUnitSpec)
        (elOf := fun (v, r, _) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨hj, trivial⟩)
        (fun b hb ⟨r, _⟩ ⟨hr, _⟩ => by dsimp only at hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2u hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc bilin_unit)
        (famC3Spec (fun _ => bilin_unit) famUnitSpec)
        (elOf := fun (v, r, _) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨hj, trivial⟩)
        (fun b hb ⟨r, _⟩ ⟨hr, _⟩ => by dsimp only at hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2u hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide))
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => hj)
        (fun b hb r hr => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_cyc1 11) (famPrimeCycSpec (by decide) (by decide) (by decide))
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => hj)
        (fun b hb r hr => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_cyc1 23) (famPrimeCycSpec (by decide) (by decide) (by decide))
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => hj)
        (fun b hb r hr => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc (bilin_cyc1 5))
        (famC3Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide)))
        (elOf := fun (u, v, r) => elem sp u v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide)⟩)
        (fun b hb ⟨v, r⟩ ⟨hv, hr⟩ => by
          dsimp only at hv hr
          simpa [hm1, hm2, hm3, mul_add, add_mul, mul_assoc, add_assoc] using elemIdx_triple hsv (u := b) (v := v) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_3c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_unit) famUnitSpec
        (elOf := fun (b, _) => elem sp b 0 0) hw1 hsh3 (by omega)
        (fun j _ => trivial)
        (fun b hb j _ => by dsimp only; simpa [hm1, hm2, hm3, mul_one, add_zero] using elemIdx_triple hsv (u := b) (v := 0) (w := 0) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_c2u hsv hm1 hm2 hm3 sh w N k1 k2 p.1)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_c4_sound (fun _ => bilin_cyc1 9) famC9Spec
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide)⟩)
        (fun b hb v hv r hr => by
          have h := elemIdx_triple hsv (u := 0) (v := 2 * b + v) (w := r) (by omega) (by omega) (by omega)
          rw [hm2, hm3] at h; rwa [show (0 * 4 + (2 * b + v)) * 9 + r = b * 18 + (v * 9 + r) by ring] at h)
        (fun j hj => ⟨by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega, by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega⟩)
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_c4_sound (fun _ => bilin_cyc1 7) (famPrimeCycSpec (by decide) (by decide) (by decide))
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide)⟩)
        (fun b hb v hv r hr => by
          have h := elemIdx_triple hsv (u := 0) (v := 2 * b + v) (w := r) (by omega) (by omega) (by omega)
          rw [hm2, hm3] at h; rwa [show (0 * 4 + (2 * b + v)) * 7 + r = b * 14 + (v * 7 + r) by ring] at h)
        (fun j hj => ⟨by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega, by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega⟩)
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_c4_sound (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide))
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide)⟩)
        (fun b hb v hv r hr => by
          have h := elemIdx_triple hsv (u := 0) (v := 2 * b + v) (w := r) (by omega) (by omega) (by omega)
          rw [hm2, hm3] at h; rwa [show (0 * 4 + (2 * b + v)) * 5 + r = b * 10 + (v * 5 + r) by ring] at h)
        (fun j hj => ⟨by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega, by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega⟩)
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_c4_sound (fun _ => bilin_prodCyc bilin_unit)
        (famC3Spec (fun _ => bilin_unit) famUnitSpec)
        (elOf := fun (v, r, _) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide), trivial⟩)
        (fun b hb v hv ⟨r, _⟩ ⟨hr, _⟩ => by
          dsimp only at hr ⊢
          have h := elemIdx_triple hsv (u := 0) (v := 2 * b + v) (w := r) (by omega) (by omega) (by omega)
          rw [hm2, hm3] at h; rwa [show (0 * 4 + (2 * b + v)) * 3 + r = b * 6 + (v * 3 + r) by ring] at h)
        (fun j hj => ⟨by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega, by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega⟩)
        (fun N k1 k2 p => conv_2u hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_c8_sound (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide))
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide)⟩)
        (fun b hb v hv r hr => by
          have h := elemIdx_triple hsv (u := 0) (v := 4 * b + v) (w := r) (by omega) (by omega) (by omega)
          rw [hm2, hm3] at h; rwa [show (0 * 8 + (4 * b + v)) * 5 + r = b * 20 + (v * 5 + r) by ring] at h)
        (fun j hj => ⟨by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega, by dsimp only; unfold elemIdx; rw [hm2, hm3]; congr 1 <;> omega⟩)
        (fun N k1 k2 p => conv_2c hsv hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · intro p hp; simp at hp
  refine ⟨fun v hm => ?_, fun k v hk2 hm => ?_⟩
  · unfold evalModC2HalfOn evalModC2HalfOnH1 at hm; dsimp only at hm
    cases inc1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have h1in := (hdisp (1, v) hm).1; have := (hks_ok 1 h1in).1; omega
    · simp only [↓reduceIte, List.mem_cons] at hm
      rcases hm with heq | hrm
      · rcases Prod.mk.inj heq with ⟨_, rfl⟩
        refine ⟨by simp [shOf, (hinc1 rfl).symm], by simp [h1s, hh1.1], fun c hc => ?_⟩
        rw [List.getD_eq_getElem _ _ (by simp [h1s, hh1.1]; exact hc), List.getElem_map]
        have hgc := hh1.2 c hc; rw [List.getD_eq_getElem _ _ (hh1.1.symm ▸ hc)] at hgc
        exact ⟨congrArg _ hgc.1, hgc.2⟩
      · have h1in := (hdisp (1, v) hrm).1; have := (hks_ok 1 h1in).1; omega
  · unfold evalModC2HalfOn evalModC2HalfOnH1 at hm; dsimp only at hm
    cases inc1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨hk_in, hlen2, hget⟩ := hdisp (k, v) hm
      obtain ⟨_, hkm, hksh, _⟩ := hks_ok k hk_in
      exact ⟨hk_in, by split_ifs at hkm <;> omega, hksh, hlen2, hks_bd k hk_in, hget⟩
    · simp only [↓reduceIte, List.mem_cons] at hm
      have hrm := hm.resolve_left fun heq => by have := congrArg Prod.fst heq; dsimp at this; omega
      obtain ⟨hk_in, hlen2, hget⟩ := hdisp (k, v) hrm
      obtain ⟨_, hkm, hksh, _⟩ := hks_ok k hk_in
      exact ⟨hk_in, by split_ifs at hkm <;> omega, hksh, hlen2, hks_bd k hk_in, hget⟩


theorem c23CombMul_eq_mul (N : ℕ) (x y : ℕ × List ℕ) :
    c23CombMul N x y (c23MulPart N 0 x y) (c23MulPart N 1 x y) (c23MulPart N 2 x y) =
      ((famPrimeCyc 23).mkG N).ops.mul x y := by
  have hcap : ((1 : ℕ) <<< N) - 1 + 1 = (1 : ℕ) <<< N := by
    rw [Nat.one_shiftLeft]; exact Nat.sub_add_cancel (Nat.two_pow_pos N)
  dsimp only [c23CombMul, c23MulPart, comb22, famPrimeCyc, grPrimeCyc, polyMulKron, listAddN]
  simp only [↓reduceIte, OfNat.one_ne_ofNat, OfNat.zero_ne_ofNat, Nat.reduceEqDiff, hcap]
  rfl

theorem runC2TailHalfH1_eq (sp : ModSpec) (rows : List (List ℕ)) (sh w : ℕ) (ks : List ℕ) (isOdd inc1 : Bool) :
    Stream.runC2TailHalfH1 sp (buildAllH1Fast sp rows sh w) sh w ks isOdd inc1 =
      Stream.runC2TailHalf sp rows sh w ks isOdd inc1 := rfl


theorem c23Chain234_eq (sp : ModSpec) (hm1 : sp.m1 = 1) (hm2 : sp.m2 = 2) (hm3 : sp.m3 = 23)
    (rows : List (List ℕ)) (sh w : ℕ) (isOdd : Bool)
    {b1 b2 : ℕ × List ℕ} {s2 s3 s4 : List (List ℕ)}
    (hb1 : b1 = c23Fwd sp rows sh w 2 isOdd)
    (hb2 : b2 = c23SqOp (w * lenK sh 2 + 1) b1)
    (hs2 : s2 = c23Finish sh w 2 isOdd (Stream.summarizeTail sp.st0) b2)
    (hs3 : s3 = c23Finish sh w 3 isOdd (Stream.summarizeTail sp.st0)
      (c23MulOp (w * lenK sh 3 + 1) (c23Mask (w * lenK sh 3 + 1) b2) (c23Mask (w * lenK sh 3 + 1) b1)))
    (hs4 : s4 = c23Finish sh w 4 isOdd (Stream.summarizeTail sp.st0)
      (c23SqOp (w * lenK sh 4 + 1) (c23Mask (w * lenK sh 4 + 1) (c23Mask (w * lenK sh 3 + 1) b2)))) :
    [[2] :: s2, [3] :: s3, [4] :: s4] = Stream.runC2TailHalf sp rows sh w [2, 3, 4] isOdd false := by
  unfold Stream.runC2TailHalf evalModC2HalfOn evalModC2HalfOnH1
  rw [hm1, hm2, hm3]
  change _ =
    (let x1 := c23Fwd sp rows sh w 2 isOdd
     let x2 := c23SqOp (w * lenK sh 2 + 1) x1
     let x2_3 := c23Mask (w * lenK sh 3 + 1) x2
     [[2] :: c23Finish sh w 2 isOdd (Stream.summarizeTail sp.st0) x2,
      [3] :: c23Finish sh w 3 isOdd (Stream.summarizeTail sp.st0) (c23MulOp (w * lenK sh 3 + 1) x2_3 (c23Mask (w * lenK sh 3 + 1) x1)),
      [4] :: c23Finish sh w 4 isOdd (Stream.summarizeTail sp.st0) (c23SqOp (w * lenK sh 4 + 1) (c23Mask (w * lenK sh 4 + 1) x2_3))])
  dsimp only
  rw [← hb1, ← hb2, hs2, hs3, hs4]


theorem c11Chain234_eq (sp : ModSpec) (hm1 : sp.m1 = 1) (hm2 : sp.m2 = 2) (hm3 : sp.m3 = 11)
    (rows : List (List ℕ)) (sh w : ℕ) (isOdd : Bool)
    {b1 b2 : ℕ × List ℕ} {s2 s3 s4 : List (List ℕ)}
    (hb1 : b1 = c11Fwd sp rows sh w 2 isOdd)
    (hb2 : b2 = c11SqOp (w * lenK sh 2 + 1) b1)
    (hs2 : s2 = c11Finish sh w 2 isOdd (Stream.summarizeTail sp.st0) b2)
    (hs3 : s3 = c11Finish sh w 3 isOdd (Stream.summarizeTail sp.st0)
      (c11MulOp (w * lenK sh 3 + 1) (c11Mask (w * lenK sh 3 + 1) b2) (c11Mask (w * lenK sh 3 + 1) b1)))
    (hs4 : s4 = c11Finish sh w 4 isOdd (Stream.summarizeTail sp.st0)
      (c11SqOp (w * lenK sh 4 + 1) (c11Mask (w * lenK sh 4 + 1) (c11Mask (w * lenK sh 3 + 1) b2)))) :
    [[2] :: s2, [3] :: s3, [4] :: s4] = Stream.runC2TailHalf sp rows sh w [2, 3, 4] isOdd false := by
  unfold Stream.runC2TailHalf evalModC2HalfOn evalModC2HalfOnH1
  rw [hm1, hm2, hm3]
  change _ =
    (let x1 := c11Fwd sp rows sh w 2 isOdd
     let x2 := c11SqOp (w * lenK sh 2 + 1) x1
     let x2_3 := c11Mask (w * lenK sh 3 + 1) x2
     [[2] :: c11Finish sh w 2 isOdd (Stream.summarizeTail sp.st0) x2,
      [3] :: c11Finish sh w 3 isOdd (Stream.summarizeTail sp.st0) (c11MulOp (w * lenK sh 3 + 1) x2_3 (c11Mask (w * lenK sh 3 + 1) x1)),
      [4] :: c11Finish sh w 4 isOdd (Stream.summarizeTail sp.st0) (c11SqOp (w * lenK sh 4 + 1) (c11Mask (w * lenK sh 4 + 1) x2_3))])
  dsimp only
  rw [← hb1, ← hb2, hs2, hs3, hs4]


end
end PowerEngine
end F260
