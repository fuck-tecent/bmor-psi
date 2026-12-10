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
import Conjectures.Cuts.Task8a134f5e610b68feac708f69.OddComposite.BP06

/- Adapted from Conjectures.Cuts.Taska524b481c147274b52d61807.BP07 at b186280b594b8ecd8cf3f6fef9c0bc8f083f3490, Apache-2.0. Relocated module and names. -/

open scoped BigOperators
noncomputable section

namespace EvenEightA524
namespace PowerEngine
open Finset PackedWord HistSieve RowSieve ZModEngine UBound FastUnpack
noncomputable section
theorem runModChain_sound {β : Type} {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    {sh w : ℕ} (hsh : sh ≤ 3) {h1s : List ℕ}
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
      (fun N k1 k2 i => conv_2u hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc bilin_unit) (famC4Spec (fun _ => bilin_unit) famUnitSpec))
      (elOf := fun (v, r, _) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide), trivial⟩)
      (fun ⟨v, r, _⟩ ⟨hv, hr, _⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 4) = 0 by omega, show (c / 4) % 2 = c / 4 by omega])
      (fun N k1 k2 i => conv_2u hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_prodCyc bilin_unit))
        (famC2Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec)))
      (elOf := fun (u, v, r, _) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide), trivial⟩)
      (fun ⟨u, v, r, _⟩ ⟨hu, hv, hr, _⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3u hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC4Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide)))
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (4 * 5) = 0 by omega, show (c / 5) % 4 = c / 5 by omega])
      (fun N k1 k2 i => conv_2c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_cyc1 9) famC9Spec)
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 9) = 0 by omega, show (c / 9) % 2 = c / 9 by omega])
      (fun N k1 k2 i => conv_2c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_cyc1 5))
        (famC2Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide))))
      (elOf := fun (u, v, r) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide)⟩)
      (fun ⟨u, v, r⟩ ⟨hu, hv, hr⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_prodCyc bilin_unit))
        (famC4Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec)))
      (elOf := fun (u, v, r, _) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide), trivial⟩)
      (fun ⟨u, v, r, _⟩ ⟨hu, hv, hr, _⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3u hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_prodCyc (bilin_cyc1 7))
        (famC3Spec (fun _ => bilin_cyc1 7) (famPrimeCycSpec (by decide) (by decide) (by decide))))
      (elOf := fun (u, v, r) => elem sp u v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt _ (by decide), Nat.mod_lt c (by decide)⟩)
      (fun ⟨u, v, r⟩ ⟨hu, hv, hr⟩ => by dsimp only at hu hv hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := u) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3])
      (fun N k1 k2 i => conv_3c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi
    exact runChainFam_sound (famC2Spec (fun _ => bilin_cyc1 16) famC16Spec)
      (elOf := fun (v, r) => elem sp 0 v r) hsh
      (fun c hc => ⟨by omega, Nat.mod_lt c (by decide)⟩)
      (fun ⟨v, r⟩ ⟨hv, hr⟩ => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := v) (w := r) (by omega) (by omega) (by omega))
      (fun c hc => by unfold elemIdx; rw [hm2, hm3, show c / (2 * 16) = 0 by omega, show (c / 16) % 2 = c / 16 by omega])
      (fun N k1 k2 i => conv_2c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 i) hh1 hks_bd onClass
  · intro p hp; simp at hp

theorem evalModBatch_sound {β : Type} {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBits r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 3 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w : ℕ} {ks : List ℕ} {inc1 : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 3) (hw16 : 16 ≤ w) (hw20 : w ≤ 20)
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
    obtain ⟨hk_in, hvlen, hvget⟩ := runModChain_sound hsv hqW9 hsh3 (fun c hc => (hh1.2 c hc).1) hks_bd onClass (k, v) hrm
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
    (hsh : sh ≤ 3) (hphi : sp.phi = 2 * half)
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
    out.map Prod.fst = (if ks = [2, 3, 4, 5] ∨ ks = [3, 4, 5] ∨ ks = [2, 3] ∨ ks = [2, 3, 4] ∨ ks = [3, 4] ∨ ks = [4, 5] ∨ ks = [2] ∨ ks = [3] ∨ ks = [4] ∨ ks = [5] then ks else []) ∧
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
  · refine ⟨by split_ifs with h <;> first | (rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction) | rfl, fun _ _ h => by simp at h⟩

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
    (hw1 : 1 ≤ w) (hsh : sh ≤ 3) (hphi : sp.phi = 2 * half)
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


end
end PowerEngine
end EvenEightA524

namespace EvenEightA524
namespace PowerEngine
open Finset PackedWord HistSieve RowSieve ZModEngine UBound FastUnpack
noncomputable section
theorem evalModC2HalfOn_sound {β : Type} {sp : ModSpec} (hsv : SpecValid sp) (hqW9 : sp.q ∣ W9 ^ 3)
    (hmono : ∀ k, baseOrigin - 1 ≤ k → k + 1 < baseOrigin + 234 * NROW →
      MicroGrid.endpoint0 k ≤ MicroGrid.endpoint0 (k + 1))
    {rows : List (List ℕ)} (hlen : rows.length = 234)
    (hrows : ∀ r < 234, RowModValid sp r (rowBits r) (rows.getD r []))
    (hub : ∀ q a sh k, sh ≤ 3 → 1 ≤ k → k ≤ (if sh = 0 then 4 else 7) →
      ∀ s < lenK sh k, countQ q BCUT (MicroGrid.binQ sh) k a (k * origQ sh + s) < 2 ^ ub sh k)
    {sh w : ℕ} {ks : List ℕ} {isOdd inc1 : Bool}
    (hsh_ge : sp.shMin ≤ sh) (hsh3 : sh ≤ 3) (hw16 : 16 ≤ w)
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
        (fun N k1 k2 p => conv_3c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_cyc1 9) famC9Spec
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => hj)
        (fun b hb r hr => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_cyc1 16) famC16Spec
        (elOf := fun (v, r) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => hj)
        (fun b hb r hr => by simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc (bilin_prodCyc bilin_unit))
        (famC4Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec))
        (elOf := fun (u, v, r, _) => elem sp u v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide), trivial⟩)
        (fun b hb ⟨v, r, _⟩ ⟨hv, hr, _⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3, mul_add, add_mul, mul_assoc, add_assoc] using elemIdx_triple hsv (u := b) (v := v) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_3u hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc (bilin_cyc1 5))
        (famC2Spec (fun _ => bilin_cyc1 5) (famPrimeCycSpec (by decide) (by decide) (by decide)))
        (elOf := fun (u, v, r) => elem sp u v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide)⟩)
        (fun b hb ⟨v, r⟩ ⟨hv, hr⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3, mul_add, add_mul, mul_assoc, add_assoc] using elemIdx_triple hsv (u := b) (v := v) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_3c hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc (bilin_prodCyc bilin_unit))
        (famC2Spec (fun _ => bilin_prodCyc bilin_unit) (famC3Spec (fun _ => bilin_unit) famUnitSpec))
        (elOf := fun (u, v, r, _) => elem sp u v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨by omega, Nat.mod_lt j (by decide), trivial⟩)
        (fun b hb ⟨v, r, _⟩ ⟨hv, hr, _⟩ => by dsimp only at hv hr; simpa [hm1, hm2, hm3, mul_add, add_mul, mul_assoc, add_assoc] using elemIdx_triple hsv (u := b) (v := v) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_3u hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc bilin_unit)
        (famC4Spec (fun _ => bilin_unit) famUnitSpec)
        (elOf := fun (v, r, _) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨hj, trivial⟩)
        (fun b hb ⟨r, _⟩ ⟨hr, _⟩ => by dsimp only at hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2u hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · rename_i hm1 hm2 hm3; rw [hm1, hm2, hm3] at hphi; intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := runHalfFamOn_sound (fun _ => bilin_prodCyc bilin_unit)
        (famC3Spec (fun _ => bilin_unit) famUnitSpec)
        (elOf := fun (v, r, _) => elem sp 0 v r) hw1 hsh3 (by omega)
        (fun j hj => ⟨hj, trivial⟩)
        (fun b hb ⟨r, _⟩ ⟨hr, _⟩ => by dsimp only at hr; simpa [hm1, hm2, hm3] using elemIdx_triple hsv (u := 0) (v := b) (w := r) (by omega) (by omega) (by omega))
        (fun c hc => by dsimp only; unfold elemIdx; rw [hm2, hm3]; split_ifs <;> (congr 1 <;> omega))
        (fun N k1 k2 p => conv_2u hsv hqW9 hm1 hm2 hm3 sh w N k1 k2 p)
        (fun c hc => (hh1.2 c hc).1) hks_bd isOdd onClass p hp
      exact ⟨h1, by omega, fun j hj => by rw [h2]; exact h4 j (by omega)⟩
    · intro p hp; simp at hp
  refine ⟨fun v hm => ?_, fun k v hk2 hm => ?_⟩
  · unfold evalModC2HalfOn at hm; dsimp only at hm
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
  · unfold evalModC2HalfOn at hm; dsimp only at hm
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

end
end PowerEngine
end EvenEightA524

namespace EvenEightA524
namespace Stream
noncomputable section
open Finset PackedWord HistSieve RowSieve UBound PowerEngine
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
noncomputable def kKnotAnchor :
    PLift (MicroGrid.anchor knotBlock = knotAnchorVal ∧
      MicroGrid.node0 jlo0Const ≤ XLO ∧
      xPrevInit ≤ MicroGrid.node0 jlo0Const ∧
      7000000000 ≤ MicroGrid.node0 jlo0Const) := ⟨by decide +kernel⟩

noncomputable def kLogBCUT : PLift (MicroGrid.rawEdge (MicroGrid.last0 - 1) < BCUT) := ⟨by
  have hb := (MicroGrid.edgeVal_bounds 36811 142 (by decide) (by decide)).2
  have hr := (MicroGrid.edge_range 36811 142).1
  have he1 : Real.exp 1 ≤ (2.7182818286 : ℝ) := Real.exp_one_lt_d9.le
  have hq : Real.exp (255431 / 1048576 : ℝ) ≤ (1.2758315 : ℝ) := by
    refine (Real.exp_bound' (n := 7) (by norm_num) (by norm_num) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hp1 : Real.exp 17 ≤ (2.7182818286 : ℝ) ^ 17 := by
    rw [show (17 : ℝ) = (17 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le he1 17
  have hp2 : Real.exp (4 * (255431 / 1048576 : ℝ)) ≤ (1.2758315 : ℝ) ^ 4 := by
    rw [show (4 : ℝ) * (255431 / 1048576 : ℝ) = (4 : ℕ) * (255431 / 1048576 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hq 4
  have hexp : Real.exp (((36811 : ℝ) * 256 + 142) / 524288) < (BCUT : ℝ) := by
    rw [show ((36811 : ℝ) * 256 + 142) / 524288 = (17 : ℝ) + 4 * (255431 / 1048576) by norm_num, Real.exp_add]
    change Real.exp 17 * Real.exp (4 * (255431 / 1048576 : ℝ)) < (64000000 : ℝ)
    exact (mul_le_mul hp1 hp2 (Real.exp_pos _).le (by positivity)).trans_lt (by norm_num)
  have hreal : (MicroGrid.edge 36811 142 : ℝ) < (BCUT : ℝ) := lt_of_le_of_lt (hr.trans hb) hexp
  change MicroGrid.edge 36811 142 < BCUT
  exact_mod_cast hreal⟩

theorem sv_phi_pos {sp : ModSpec} (hsv : SpecValid sp) : 0 < sp.phi := by
  obtain ⟨hq9, _, _, hphi, _⟩ := hsv
  rw [← hphi]
  exact Nat.totient_pos.mpr (by omega)

theorem sv_sh_ok {sp : ModSpec} (hsv : SpecValid sp) {k : ℕ} (hk1 : 1 ≤ k) (hk7 : k ≤ 7) :
    sp.shMin ≤ shOf sp k ∧ shOf sp k ≤ 3 ∧ 2 ^ shOf sp k ∣ sp.st0 := by
  obtain ⟨_, _, _, _, _, hsh, _⟩ := hsv
  exact hsh k hk1 hk7

theorem sv_st0 {sp : ModSpec} (hsv : SpecValid sp) :
    sp.st0 = 4 ∨ sp.st0 = 8 ∨ sp.st0 = 16 ∨ sp.st0 = 32 := by
  obtain ⟨_, _, _, _, _, _, hst, _⟩ := hsv
  exact hst

theorem sv_elem_prop {sp : ModSpec} (hsv : SpecValid sp) (c : ℕ) (hc : c < sp.phi) :
    1 ≤ elemIdx sp c ∧ elemIdx sp c < sp.q ∧ (elemIdx sp c).Coprime sp.q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hep, _⟩ := hsv
  exact hep c hc

theorem sv_elem_surj {sp : ModSpec} (hsv : SpecValid sp) (a : ℕ) (ha : a < sp.q) (hcop : a.Coprime sp.q) :
    ∃ c < sp.phi, elemIdx sp c = a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsurj, _⟩ := hsv
  exact hsurj a ha hcop

theorem logB_bounds :
    (logBLo : ℝ) ≤ (LDEN : ℝ) * Real.log (BCUT : ℝ) ∧
      (LDEN : ℝ) * Real.log (BCUT : ℝ) ≤ (logBHi : ℝ) := by
  have h1 := MicroGrid.endpoint0_lower (j := MicroGrid.last0 - 1) (by decide) (m := BCUT)
    (by decide) le_rfl (by unfold MicroGrid.endpoint0; exact lt_of_le_of_lt (min_le_right ..) kLogBCUT.down)
  have h2 := MicroGrid.endpoint0_upper (j := MicroGrid.last0) (by decide) (m := BCUT)
    (by decide) (by unfold MicroGrid.endpoint0; exact le_min le_rfl MicroGrid.kEdgeLast.down)
  have hL : (LDEN : ℝ) = 512 * 524288 := by norm_num [LDEN]
  have hlast : ((MicroGrid.last0 - 1 : ℕ) : ℝ) + 1 = (MicroGrid.last0 : ℝ) := by norm_num [MicroGrid.last0]
  rw [hlast] at h1
  constructor
  · have h1m := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
    have hsimp : (LDEN : ℝ) * (((MicroGrid.last0 : ℝ) - 1 / 4096) / 524288) = 512 * (MicroGrid.last0 : ℝ) - 1 / 8 := by
      rw [hL]; ring
    rw [hsimp] at h1m
    have hcast : (logBLo : ℝ) = 512 * (MicroGrid.last0 : ℝ) - 1 := by norm_num [logBLo, MicroGrid.last0]
    rw [hcast]
    exact le_trans (by linarith only) h1m
  · have h2m := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
    have hsimp : (LDEN : ℝ) * (((MicroGrid.last0 : ℝ) + 1) / 524288) = 512 * ((MicroGrid.last0 : ℝ) + 1) := by
      rw [hL]; ring
    rw [hsimp] at h2m
    have hcast : (logBHi : ℝ) = 512 * ((MicroGrid.last0 : ℝ) + 1) := by norm_num [logBHi, MicroGrid.last0]
    rw [hcast]; exact h2m

theorem edgeOf_anchor (b s : ℕ) : edgeOf (MicroGrid.anchor b) s = MicroGrid.edge b s := rfl

theorem advAnchor_sound {d fuel b a b' a' : ℕ} (ha : a = MicroGrid.anchor b)
    (h : advAnchor d fuel b a = some (b', a')) : a' = MicroGrid.anchor b' := by
  induction fuel generalizing b a with
  | zero => simp [advAnchor] at h
  | succ fuel ih =>
    unfold advAnchor at h
    split_ifs at h
    · exact ih (by rw [ha]; rfl) h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ha

noncomputable def LogDEntryOk (e : ℕ × ℤ × ℕ × ℕ) : Prop :=
  let (d, mu, lo, hi) := e
  1 ≤ d ∧ d ≤ DMAX ∧ mu = muW9 d ∧ (mu = 1 ∨ mu = -1) ∧
  (lo : ℝ) ≤ (LDEN : ℝ) * Real.log (d : ℝ) ∧ (LDEN : ℝ) * Real.log (d : ℝ) ≤ (hi : ℝ)

theorem muW9_vals (d : ℕ) : muW9 d = 0 ∨ muW9 d = 1 ∨ muW9 d = -1 := by
  unfold muW9; dsimp only; split_ifs <;> simp

theorem buildLogDAux_sound {fuel b a : ℕ} {ds : List ℕ} {acc out : List (ℕ × ℤ × ℕ × ℕ)}
    (ha : a = MicroGrid.anchor b) (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ DMAX)
    (hacc : ∀ e ∈ acc, LogDEntryOk e)
    (hrun : buildLogDAux fuel b a ds acc = some out) :
    (∀ e ∈ out, LogDEntryOk e) ∧
    out.map Prod.fst = acc.reverse.map Prod.fst ++ ds.filter (fun d => muW9 d != 0) := by
  induction ds generalizing b a acc with
  | nil =>
    simp only [buildLogDAux, Option.some.injEq] at hrun; subst hrun
    exact ⟨fun e he => hacc e (List.mem_reverse.mp he), by simp⟩
  | cons d rest ih =>
    have hd_bd := hds d (by simp)
    have hrest_bd : ∀ x ∈ rest, 1 ≤ x ∧ x ≤ DMAX := fun x hx => hds x (by simp [hx])
    unfold buildLogDAux at hrun
    dsimp only at hrun
    by_cases hmu0 : muW9 d = 0
    · have hbeq : (muW9 d == 0) = true := beq_iff_eq.mpr hmu0
      simp only [hbeq, ↓reduceIte] at hrun
      obtain ⟨hok, hmap⟩ := ih ha hrest_bd hacc hrun
      refine ⟨hok, ?_⟩
      rw [hmap]; simp [hmu0]
    · have hbeq : (muW9 d == 0) = false := beq_false_of_ne hmu0
      have hne_b : (muW9 d != 0) = true := by simp [bne_iff_ne, hmu0]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hrun
      have hmu_pm : muW9 d = 1 ∨ muW9 d = -1 := by
        rcases muW9_vals d with h | h | h; exact (hmu0 h).elim; exact Or.inl h; exact Or.inr h
      by_cases hd1 : d = 1
      · have hd1b : (d == 1) = true := beq_iff_eq.mpr hd1
        simp only [hd1b, ↓reduceIte] at hrun
        have hok1 : LogDEntryOk (1, 1, 0, 0) := by
          subst hd1
          refine ⟨le_rfl, by decide, by decide, Or.inl rfl, by simp, by simp⟩
        obtain ⟨hok, hmap⟩ := ih ha hrest_bd (fun e he => by
          rcases List.mem_cons.mp he with rfl | hmem; exact hok1; exact hacc e hmem) hrun
        refine ⟨hok, ?_⟩
        rw [hmap]; subst hd1; simp [hne_b]
      · have hd1b : (d == 1) = false := beq_false_of_ne hd1
        simp only [hd1b, Bool.false_eq_true, ↓reduceIte] at hrun
        cases hadv : advAnchor d fuel b a with
        | none => simp [hadv] at hrun
        | some ba =>
          rcases ba with ⟨b', a'⟩
          simp only [hadv] at hrun
          set s := bsearchS a' d 9 0 256
          split_ifs at hrun with hchk
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
            obtain ⟨⟨⟨⟨hb59, hs256⟩, hd29⟩, hlo⟩, hhi⟩ := hchk
            have ha' : a' = MicroGrid.anchor b' := advAnchor_sound ha hadv
            rw [ha', edgeOf_anchor] at hlo hhi
            have hL : (LDEN : ℝ) = 512 * 524288 := by norm_num [LDEN]
            have hlog_lo := MicroGrid.log_above_edge b' s d hb59 (by omega) hd29 hlo
            have hlog_hi := MicroGrid.log_below_edge b' (s + 1) d hb59 (by omega) (by omega) hhi
            have hokd : LogDEntryOk (d, muW9 d, 512 * (256 * b' + s) - 1, 512 * (256 * b' + s + 1)) := by
              refine ⟨hd_bd.1, hd_bd.2, rfl, hmu_pm, ?_, ?_⟩
              · have hm := mul_le_mul_of_nonneg_left hlog_lo (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
                rw [hL] at hm ⊢
                have hpos : 1 ≤ 512 * (256 * b' + s) := by
                  by_contra! h0
                  have hb0 : b' = 0 := by omega
                  have hs0 : s = 0 := by omega
                  rw [hb0, hs0] at hhi
                  have : MicroGrid.edge 0 (0 + 1) = 1 := by decide
                  omega
                have hcast : ((512 * (256 * b' + s) - 1 : ℕ) : ℝ) = 512 * (256 * (b' : ℝ) + (s : ℝ)) - 1 := by
                  rw [Nat.cast_sub hpos]; push_cast; ring
                have hsimp : (512 : ℝ) * 524288 * (((b' : ℝ) * 256 + (s : ℝ) - 1 / 4096) / 524288) =
                    512 * (256 * (b' : ℝ) + (s : ℝ)) - 1 / 8 := by ring
                rw [hsimp] at hm
                rw [hcast]; linarith only [hm]
              · have hm := mul_le_mul_of_nonneg_left hlog_hi (by norm_num : (0 : ℝ) ≤ (LDEN : ℝ))
                rw [hL] at hm ⊢
                have hsimp : (512 : ℝ) * 524288 * (((b' : ℝ) * 256 + ((s + 1 : ℕ) : ℝ)) / 524288) =
                    512 * ((b' : ℝ) * 256 + ((s + 1 : ℕ) : ℝ)) := by ring
                rw [hsimp] at hm
                have hcast : ((512 * (256 * b' + s + 1) : ℕ) : ℝ) = 512 * ((b' : ℝ) * 256 + ((s + 1 : ℕ) : ℝ)) := by
                  push_cast; ring
                rw [hcast]; linarith only [hm]
            obtain ⟨hok, hmap⟩ := ih ha' hrest_bd (fun e he => by
              rcases List.mem_cons.mp he with rfl | hmem; exact hokd; exact hacc e hmem) hrun
            refine ⟨hok, ?_⟩
            rw [hmap]; simp [hne_b]

theorem buildLogD_sound {out : List (ℕ × ℤ × ℕ × ℕ)} (h : buildLogD = some out) :
    (∀ e ∈ out, LogDEntryOk e) ∧
    out.map Prod.fst = ((List.range DMAX).map (· + 1)).filter (fun d => muW9 d != 0) := by
  unfold buildLogD at h
  have hba : anchor6896 = MicroGrid.anchor baseBlock := anchor6896_eq
  have hbd : ∀ d ∈ (List.range DMAX).map (· + 1), 1 ≤ d ∧ d ≤ DMAX := by
    intro d hd; simp only [List.mem_map, List.mem_range] at hd
    obtain ⟨k, hk, rfl⟩ := hd; omega
  have hres := buildLogDAux_sound hba hbd (by simp) h
  exact ⟨hres.1, by simpa only [List.reverse_nil, List.map_nil, List.nil_append] using hres.2⟩

theorem ite_some_eq {α : Type} {c : Bool} {a : Option α} {x : α}
    (h : (if c = true then a else none) = some x) : c = true ∧ a = some x := by
  cases c <;> simp at h ⊢; exact h

theorem ite_true_false_eq {c b : Bool}
    (h : (if c = true then b else false) = true) : c = true ∧ b = true := by
  cases c <;> simp at h ⊢; exact h

theorem ite_branch_true {c a b : Bool}
    (h : (if c = true then a else b) = true) : (c = true ∧ a = true) ∨ (c = false ∧ b = true) := by
  cases c <;> simpa using h

theorem ite_branch_some {α : Type} {c : Bool} {a b : Option α} {v : α}
    (h : (if c = true then a else b) = some v) : (c = true ∧ a = some v) ∨ (c = false ∧ b = some v) := by
  cases c <;> simpa using h

theorem list_get_eq {α : Type} (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : i = j) : l[i] = l[j] := by
  subst h; rfl

theorem findFirst_some {n r : ℕ} {p : ℕ → Bool} (h : findFirst n p = some r) :
    r < n ∧ p r = true := by
  induction n with
  | zero => simp [findFirst] at h
  | succ n ih =>
    unfold findFirst at h
    cases hf : findFirst n p with
    | some k =>
      simp only [hf, Option.some.injEq] at h; subst h
      have := ih hf; exact ⟨by omega, this.2⟩
    | none =>
      simp only [hf] at h
      split_ifs at h with hp
      simp only [Option.some.injEq] at h; subst h; exact ⟨by omega, hp⟩

theorem S0_0_div_10 : 10 ∣ S0_0 := by decide

theorem S0_div_phi {sp : ModSpec} (hsv : SpecValid sp) (hnp : ¬sp.q.Prime) (hqW9 : sp.q ∣ W9 ^ 3) :
    sp.phi ∣ S0_0 := by
  have hphi_eq := hsv.2.2.2.1
  have hq9 := hsv.1; have hq51 := hsv.2.1; have hodd := hsv.2.2.1
  have htot_div : sp.q.totient ∣ S0_0 := by
    have : ∀ q : Fin 52, 9 ≤ q.val → Odd q.val → ¬q.val.Prime → q.val ∣ W9 ^ 3 → q.val.totient ∣ S0_0 := by
      decide +kernel
    exact this ⟨sp.q, by omega⟩ hq9 hodd hnp hqW9
  rwa [← hphi_eq]

theorem epHi_ge {sp : ModSpec} (hsv : SpecValid sp) :
    (S0_0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) ≤ (epHi sp : ℝ) := by
  have hphi_eq := hsv.2.2.2.1
  have hphi_pos : 0 < sp.phi := sv_phi_pos hsv
  have h10 : ((S0_0 / 10 : ℕ) : ℝ) * 10 = (S0_0 : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (S0_0_div_10)
  have hrho : (S0_0 : ℝ) * WheelCert.rhoQ sp.q =
      ((S0_0 * 110592 : ℕ) : ℝ) / ((676039 * sp.phi : ℕ) : ℝ) := by
    unfold WheelCert.rhoQ; rw [hphi_eq]; push_cast; ring
  have hdiv : ((S0_0 * 110592 : ℕ) : ℝ) / ((676039 * sp.phi : ℕ) : ℝ) ≤
      (((S0_0 * 110592) / (676039 * sp.phi) : ℕ) : ℝ) + 1 := by
    have hden_pos : (0 : ℝ) < ((676039 * sp.phi : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 676039 * sp.phi)
    rw [div_le_iff₀ hden_pos]
    have hlt := Nat.lt_mul_div_succ (S0_0 * 110592) (by omega : 0 < 676039 * sp.phi)
    have hle : ((S0_0 * 110592 : ℕ) : ℝ) ≤ ((676039 * sp.phi : ℕ) : ℝ) *
        ((((S0_0 * 110592) / (676039 * sp.phi) : ℕ) : ℝ) + 1) := by exact_mod_cast hlt.le
    linarith only [hle]
  unfold epHi; push_cast
  rw [mul_add, hrho]
  have hterm1 : (S0_0 : ℝ) * ((sp.eNum : ℝ) / 10) = ((S0_0 / 10 : ℕ) : ℝ) * (sp.eNum : ℝ) := by
    rw [← h10]; ring
  linarith only [hterm1, hdiv]

theorem floor_mul_log_diff {x d : ℕ} (hd : 1 ≤ d) (hBY : BCUT < x / d) :
    let Y := x / d
    0 ≤ ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) - (Y : ℝ) * (Real.log ((d * Y : ℕ) : ℝ) - 1) ∧
    ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) - (Y : ℝ) * (Real.log ((d * Y : ℕ) : ℝ) - 1) ≤ Real.log (x : ℝ) := by
  intro Y
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hY_posN : 0 < Y := by dsimp [Y]; unfold BCUT at hBY; omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_posN
  have hdY_le : d * Y ≤ x := Nat.mul_div_le x d
  have hx_lt : x < d * (Y + 1) := by
    have := Nat.lt_mul_div_succ x (by omega : 0 < d); dsimp [Y]; omega
  have hdY_pos : (0 : ℝ) < ((d * Y : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hY_posN
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le hdY_pos (by exact_mod_cast hdY_le)
  have hdY_ge4 : (4 : ℝ) ≤ ((d * Y : ℕ) : ℝ) := by
    have : 4 ≤ d * Y := by have : BCUT < Y := hBY; unfold BCUT at this; nlinarith
    exact_mod_cast this
  have hlogdY_ge1 : 1 ≤ Real.log ((d * Y : ℕ) : ℝ) := by
    have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) (h4.trans hdY_ge4)
    rwa [Real.log_exp] at h1
  have hlog_mono : Real.log ((d * Y : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log hdY_pos (by exact_mod_cast hdY_le)
  have hY_le_xd : (Y : ℝ) ≤ (x : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]; exact_mod_cast (by rw [mul_comm]; exact hdY_le)
  have hxd_lt_Y1 : (x : ℝ) / (d : ℝ) - (Y : ℝ) < 1 := by
    have h1 : (x : ℝ) < (d : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hx_lt
    have h2 : (x : ℝ) / (d : ℝ) < (Y : ℝ) + 1 := (div_lt_iff₀ hd_pos).2 (by linarith only [h1])
    linarith only [h2]
  constructor
  · have h1 := mul_le_mul hY_le_xd (by linarith only [hlog_mono] : Real.log ((d * Y : ℕ) : ℝ) - 1 ≤ Real.log (x : ℝ) - 1)
      (by linarith only [hlogdY_ge1]) (div_nonneg hx_pos.le hd_pos.le)
    linarith only [h1]
  · have hlog_diff : Real.log (x : ℝ) - Real.log ((d * Y : ℕ) : ℝ) ≤ (x : ℝ) / ((d * Y : ℕ) : ℝ) - 1 := by
      rw [← Real.log_div hx_pos.ne' hdY_pos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hx_pos hdY_pos)
    have hY_log : (Y : ℝ) * (Real.log (x : ℝ) - Real.log ((d * Y : ℕ) : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_diff hY_pos.le
      have h2 : (Y : ℝ) * ((x : ℝ) / ((d * Y : ℕ) : ℝ) - 1) = (x : ℝ) / (d : ℝ) - (Y : ℝ) := by
        push_cast; field_simp [hd_pos.ne', hY_pos.ne']
      linarith only [h1, h2, hxd_lt_Y1]
    have h3 : ((x : ℝ) / (d : ℝ) - (Y : ℝ)) * (Real.log (x : ℝ) - 1) ≤ Real.log (x : ℝ) - 1 := by
      have h4 := mul_le_mul_of_nonneg_right hxd_lt_Y1.le (by linarith only [hlogdY_ge1, hlog_mono] : 0 ≤ Real.log (x : ℝ) - 1)
      linarith only [h4]
    have hsplit : ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) - (Y : ℝ) * (Real.log ((d * Y : ℕ) : ℝ) - 1) =
        ((x : ℝ) / (d : ℝ) - (Y : ℝ)) * (Real.log (x : ℝ) - 1) +
        (Y : ℝ) * (Real.log (x : ℝ) - Real.log ((d * Y : ℕ) : ℝ)) := by ring
    linarith only [hsplit, hY_log, h3]

theorem longSum_eq_sum_d (x q a : ℕ) :
    (∑ n ∈ residueRange x q a, EvenEightA524.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n) =
      ∑ d ∈ Icc 1 (x / (BCUT + 1)),
        if d.Coprime W9 then
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % q = a % q),
              Real.log ((d * m : ℕ) : ℝ)
        else 0 := by
  have hLHS : (∑ n ∈ residueRange x q a, EvenEightA524.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n) =
      ∑ p ∈ (residueRange x q a).sigma (fun n => n.divisorsAntidiagonal),
        rough W9 μ p.2.1 * largeFactors (rough W9 ζ) BCUT p.2.2 * Real.log (p.1 : ℝ) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [EvenEightA524.D, ArithmeticFunction.pmul_apply, ArithmeticFunction.log_apply,
      ArithmeticFunction.mul_apply, Finset.sum_mul]
  have hRHS : (∑ d ∈ Icc 1 (x / (BCUT + 1)),
        if d.Coprime W9 then
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
            ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % q = a % q),
              Real.log ((d * m : ℕ) : ℝ)
        else 0) =
      ∑ p ∈ ((Icc 1 (x / (BCUT + 1))).filter (fun d => d.Coprime W9)).sigma
          (fun d => (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % q = a % q)),
        ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * Real.log ((p.1 * p.2 : ℕ) : ℝ) := by
    rw [Finset.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · rfl
  rw [hLHS, hRHS]
  let S1 := ((residueRange x q a).sigma (fun n => n.divisorsAntidiagonal)).filter
    (fun p => p.2.1.Coprime W9 ∧ p.2.2.Coprime W9 ∧ BCUT < p.2.2)
  have hS1 : (∑ p ∈ (residueRange x q a).sigma (fun n => n.divisorsAntidiagonal),
      rough W9 μ p.2.1 * largeFactors (rough W9 ζ) BCUT p.2.2 * Real.log (p.1 : ℝ)) =
      ∑ p ∈ S1, rough W9 μ p.2.1 * largeFactors (rough W9 ζ) BCUT p.2.2 * Real.log (p.1 : ℝ) := by
    symm; apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    simp only [S1, mem_filter, hp, true_and, not_and, not_lt] at hnot
    by_cases h1 : p.2.1.Coprime W9
    · by_cases h2 : p.2.2.Coprime W9
      · have hle : p.2.2 ≤ BCUT := hnot h1 h2
        have hl : largeFactors (rough W9 ζ) BCUT p.2.2 = 0 := by
          change rough W9 ζ p.2.2 - (if p.2.2 ≤ BCUT then rough W9 ζ p.2.2 else 0) = 0
          simp [hle]
        rw [hl, mul_zero, zero_mul]
      · have hl : largeFactors (rough W9 ζ) BCUT p.2.2 = 0 := by
          change (if p.2.2.Coprime W9 then (ζ : AF) p.2.2 else 0) -
            (if p.2.2 ≤ BCUT then (if p.2.2.Coprime W9 then (ζ : AF) p.2.2 else 0) else 0) = 0
          simp [h2]
        rw [hl, mul_zero, zero_mul]
    · have hm : rough W9 μ p.2.1 = 0 := by change (if p.2.1.Coprime W9 then _ else 0) = 0; simp [h1]
      rw [hm, zero_mul, zero_mul]
  rw [hS1]
  apply Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩)
  · rintro ⟨n, ⟨d, m⟩⟩ hp
    simp only [S1, mem_filter, mem_sigma, residueRange, mem_range, Nat.mem_divisorsAntidiagonal,
      mem_Icc, mem_Ioc] at hp ⊢
    obtain ⟨⟨⟨hnx, hnmod⟩, ⟨hdm, hn0⟩⟩, hd_cop, hm_cop, hmB⟩ := hp
    have hd1 : 1 ≤ d := by
      by_contra! h0
      have hd0 : d = 0 := by omega
      subst hd0; simp at hdm; exact hn0 hdm.symm
    have hdx : d * (BCUT + 1) ≤ x := by nlinarith
    have hd_le : d ≤ x / (BCUT + 1) := (Nat.le_div_iff_mul_le (by decide : 0 < BCUT + 1)).mpr hdx
    have hm_le : m ≤ x / d := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; omega)
    exact ⟨⟨⟨hd1, hd_le⟩, hd_cop⟩, ⟨hmB, hm_le⟩, hm_cop, hdm ▸ hnmod⟩
  · rintro ⟨n1, ⟨d1, m1⟩⟩ hp1 ⟨n2, ⟨d2, m2⟩⟩ hp2 heq
    simp only [S1, mem_filter, mem_sigma, Nat.mem_divisorsAntidiagonal] at hp1 hp2
    have h1 : d1 = d2 := congrArg Sigma.fst heq
    have h2 : m1 = m2 := congrArg Sigma.snd heq
    have hn : n1 = n2 := by rw [← hp1.1.2.1, ← hp2.1.2.1, h1, h2]
    subst hn h1 h2; rfl
  · rintro ⟨d, m⟩ hp
    simp only [mem_sigma, mem_filter, mem_Icc, mem_Ioc] at hp
    obtain ⟨⟨⟨hd1, hd_le⟩, hd_cop⟩, ⟨hmB, hm_le⟩, hm_cop, hmod⟩ := hp
    have hdm_le : d * m ≤ x := (Nat.mul_le_mul_left d hm_le).trans (Nat.mul_div_le x d)
    have hdm_ne : d * m ≠ 0 := Nat.mul_ne_zero (by omega) (by unfold BCUT at hmB; omega)
    refine ⟨⟨d * m, (d, m)⟩, ?_, rfl⟩
    simp only [S1, mem_filter, mem_sigma, residueRange, mem_range, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨⟨by omega, hmod⟩, ⟨trivial, hdm_ne⟩⟩, hd_cop, hm_cop, hmB⟩
  · rintro ⟨n, ⟨d, m⟩⟩ hp
    simp only [S1, mem_filter, mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    obtain ⟨⟨_, ⟨hdm, _⟩⟩, hd_cop, hm_cop, hmB⟩ := hp
    have hm_ne : m ≠ 0 := by unfold BCUT at hmB; omega
    have hmu : rough W9 μ d = ((ArithmeticFunction.moebius d : ℤ) : ℝ) := by
      change (if d.Coprime W9 then _ else 0) = _
      rw [if_pos hd_cop]; rfl
    have hlg : largeFactors (rough W9 ζ) BCUT m = 1 := by
      change (if m.Coprime W9 then (ζ : AF) m else 0) -
        (if m ≤ BCUT then (if m.Coprime W9 then (ζ : AF) m else 0) else 0) = 1
      rw [if_pos hm_cop, if_neg (by omega : ¬(m ≤ BCUT)), sub_zero]
      simp [hm_ne]
    rw [hmu, hlg, mul_one, ← hdm]

noncomputable def LongEntryValid (sp : ModSpec) (c dCap : ℕ) (e : LongEntry) : Prop :=
  e.aHi < 2 ^ 45 ∧ e.bPosHi < 2 ^ 115 ∧ e.bNegHi < 2 ^ 115 ∧
  ∀ x, BCUT + 1 ≤ x → x ≤ XMAX → x / (BCUT + 1) = dCap →
    let S := ∑ n ∈ residueRange x sp.q (elemIdx sp c), EvenEightA524.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n
    (e.aLo : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (e.bPosLo : ℝ) - (e.bNegHi : ℝ) -
      (epHi sp : ℝ) * (2 * (e.nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (e.sLogLo : ℝ))
      ≤ (S0_0 : ℝ) * (LDEN : ℝ) * S ∧
    (S0_0 : ℝ) * (LDEN : ℝ) * S ≤
      (e.aHi : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (e.bPosHi : ℝ) - (e.bNegLo : ℝ) +
      (epHi sp : ℝ) * (2 * (e.nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (e.sLogLo : ℝ))

theorem longTerm_bound {sp : ModSpec} (hsv : SpecValid sp)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    {c d dInv c' lLo lHi x : ℕ} (hc : c < sp.phi)
    (hd1 : 1 ≤ d) (hdM : d ≤ DMAX) (hd_cop : d.Coprime W9)
    (hinv : (d * dInv) % sp.q = 1) (hc' : c' < sp.phi)
    (had : elemIdx sp c' = (elemIdx sp c * dInv) % sp.q)
    (hlogd : (lLo : ℝ) ≤ (LDEN : ℝ) * Real.log (d : ℝ) ∧ (LDEN : ℝ) * Real.log (d : ℝ) ≤ (lHi : ℝ))
    (hBY : BCUT < x / d) :
    let a := elemIdx sp c
    let ad := elemIdx sp c'
    let fB := wheelCountQ W9 sp.q ad BCUT
    let s0 := S0_0
    let den := 676039 * sp.phi * d
    let qLo := (s0 * 110592) / den
    let qHi := (s0 * 110592 + den - 1) / den
    let rBLo := (s0 * LDEN * 110592 * BCUT) / (676039 * sp.phi)
    let rBHi := rBLo + 1
    let fLo := s0 * fB * (lLo + logBLo)
    let fHi := s0 * fB * (lHi + logBHi)
    let T := ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = a % sp.q),
        Real.log ((d * m : ℕ) : ℝ)
    (qLo : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (rBLo : ℝ) - (fHi : ℝ) -
      (epHi sp : ℝ) * (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - ((lLo + logBLo : ℕ) : ℝ))
      ≤ (s0 : ℝ) * (LDEN : ℝ) * T ∧
    (s0 : ℝ) * (LDEN : ℝ) * T ≤
      (qHi : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (rBHi : ℝ) - (fLo : ℝ) +
      (epHi sp : ℝ) * (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - ((lLo + logBLo : ℕ) : ℝ)) := by
  intro a ad fB s0 den qLo qHi rBLo rBHi fLo fHi T
  have hq9 := hsv.1; have hphi_eq := hsv.2.2.2.1
  have ha_prop := sv_elem_prop hsv c hc
  have had_prop := sv_elem_prop hsv c' hc'
  have ha_lt : a < sp.q := ha_prop.2.1
  have had_lt : ad < sp.q := had_prop.2.1
  have had_cop : ad.Coprime sp.q := had_prop.2.2
  have hmul_iff : ∀ m : ℕ, (d * m) % sp.q = a % sp.q ↔ m % sp.q = ad % sp.q := by
    intro m; rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt had_lt]
    constructor
    · intro h
      have h1 : (dInv * (d * m)) % sp.q = (dInv * a) % sp.q := by
        rw [Nat.mul_mod, h]; conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt ha_lt]
      have h2 : (dInv * (d * m)) % sp.q = m % sp.q := by
        rw [show dInv * (d * m) = (d * dInv) * m by ring, Nat.mul_mod, hinv, one_mul, Nat.mod_mod]
      rw [← h2, h1, mul_comm]; dsimp only [ad]; rw [had]
    · intro h
      have h1 : (d * m) % sp.q = (d * ad) % sp.q := by
        rw [Nat.mul_mod, h]; conv_rhs => rw [Nat.mul_mod, Nat.mod_eq_of_lt had_lt]
      have h2 : (d * ad) % sp.q = a := by
        dsimp only [ad]; rw [had, Nat.mul_mod_mod, show d * (a * dInv) = (d * dInv) * a by ring,
          Nat.mul_mod, hinv, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt ha_lt]
      rw [h1, h2]
  have hT_eq : T = ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ Nat.mod m sp.q = Nat.mod ad sp.q),
      Real.log ((d * m : ℕ) : ℝ) := by
    dsimp only [T]
    exact Finset.sum_congr (Finset.filter_congr fun m _ => and_congr_right fun _ => hmul_iff m) fun _ _ => rfl
  have hρ_nn : 0 ≤ WheelCert.rhoQ sp.q := by unfold WheelCert.rhoQ; positivity
  have hE_nn : 0 ≤ (sp.eNum : ℝ) / 10 := by positivity
  have hcnt : ∀ m : ℕ, |(wheelCountQ W9 sp.q ad m : ℝ) - WheelCert.rhoQ sp.q * (m : ℝ)| ≤ (sp.eNum : ℝ) / 10 := by
    intro m
    have h := hwheel ad had_lt had_cop (m : ℝ) (Nat.cast_nonneg m)
    rwa [Nat.floor_natCast] at h
  have habel := discrete_abel_log_mul (w := W9) (q := sp.q) (a := ad) (d := d) (B := BCUT) (Y := x / d)
    (by decide) hBY hd1 hρ_nn hE_nn hcnt
  rw [← hT_eq] at habel
  have hfl := floor_mul_log_diff hd1 hBY
  have hY_pos : 0 < x / d := by unfold BCUT at hBY; omega
  have hdY_le : d * (x / d) ≤ x := Nat.mul_div_le x d
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.mul_pos hd1 hY_pos) hdY_le)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hY_posR : (0 : ℝ) < ((x / d : ℕ) : ℝ) := by exact_mod_cast hY_pos
  have hlogdY_le : Real.log ((d * (x / d) : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos hd1 hY_pos) (by exact_mod_cast hdY_le)
  have hlogY_eq : Real.log ((x / d : ℕ) : ℝ) = Real.log ((d * (x / d) : ℕ) : ℝ) - Real.log (d : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hd_pos.ne' hY_posR.ne']; ring
  have hlogdB : Real.log ((d * BCUT : ℕ) : ℝ) = Real.log (d : ℝ) + Real.log (BCUT : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul hd_pos.ne' (by norm_num [BCUT])]
  have hfl_mul : |WheelCert.rhoQ sp.q * ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1) -
      WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1)| ≤ WheelCert.rhoQ sp.q * Real.log (x : ℝ) := by
    rw [show WheelCert.rhoQ sp.q * ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1) -
        WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) =
        -(WheelCert.rhoQ sp.q * (((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) -
          ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1))) by ring,
      abs_neg, abs_mul, abs_of_nonneg hρ_nn, abs_of_nonneg hfl.1]
    exact mul_le_mul_of_nonneg_left hfl.2 hρ_nn
  obtain ⟨ha1, ha2⟩ := abs_le.mp habel
  obtain ⟨hf1, hf2⟩ := abs_le.mp hfl_mul
  have herr_le : ((sp.eNum : ℝ) / 10) * (Real.log ((d * (x / d) : ℕ) : ℝ) + Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ)) +
      WheelCert.rhoQ sp.q * (Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ)) + WheelCert.rhoQ sp.q * Real.log (x : ℝ) ≤
      ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ)) := by
    rw [hlogY_eq]; nlinarith only [hlogdY_le, hE_nn, hρ_nn]
  have hs0_nn : (0 : ℝ) ≤ (s0 : ℝ) := Nat.cast_nonneg _
  have hLD_pos : (0 : ℝ) < (LDEN : ℝ) := by norm_num [LDEN]
  have hcomb_lo : (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) +
      (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) -
      (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) -
      (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
        (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) ≤
      (s0 : ℝ) * (LDEN : ℝ) * T := by
    have hcore : WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) +
        WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) -
        ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ)) ≤ T := by
      have ha1' : WheelCert.rhoQ sp.q * ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1) +
          WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) -
          ((sp.eNum : ℝ) / 10 * (Real.log ((d * (x / d) : ℕ) : ℝ) + Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ)) +
            WheelCert.rhoQ sp.q * (Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ))) ≤ T := by
        rw [← hlogdB]; linarith only [ha1]
      linarith only [ha1', hf1, herr_le]
    have hm := mul_le_mul_of_nonneg_left hcore (mul_nonneg hs0_nn hLD_pos.le)
    have hre : (s0 : ℝ) * (LDEN : ℝ) * (WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) +
        WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) -
        ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ))) =
        (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) +
        (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) -
        (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) -
        (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
          (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) := by ring
    linarith only [hm, hre]
  have hcomb_hi : (s0 : ℝ) * (LDEN : ℝ) * T ≤
      (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) +
      (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) -
      (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) +
      (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
        (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) := by
    have hcore : T ≤ WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) +
        WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) +
        ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ)) := by
      have ha2' : T ≤ WheelCert.rhoQ sp.q * ((x / d : ℕ) : ℝ) * (Real.log ((d * (x / d) : ℕ) : ℝ) - 1) +
          WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) +
          ((sp.eNum : ℝ) / 10 * (Real.log ((d * (x / d) : ℕ) : ℝ) + Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ)) +
            WheelCert.rhoQ sp.q * (Real.log ((x / d : ℕ) : ℝ) - Real.log (BCUT : ℝ))) := by
        rw [← hlogdB]; linarith only [ha2]
      linarith only [ha2', hf2, herr_le]
    have hm := mul_le_mul_of_nonneg_left hcore (mul_nonneg hs0_nn hLD_pos.le)
    have hre : (s0 : ℝ) * (LDEN : ℝ) * (WheelCert.rhoQ sp.q * ((x : ℝ) / (d : ℝ)) * (Real.log (x : ℝ) - 1) +
        WheelCert.rhoQ sp.q * (BCUT : ℝ) - (fB : ℝ) * (Real.log (d : ℝ) + Real.log (BCUT : ℝ)) +
        ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) * (2 * Real.log (x : ℝ) - Real.log (d : ℝ) - Real.log (BCUT : ℝ))) =
        (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) +
        (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) -
        (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) +
        (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
          (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) := by ring
    linarith only [hm, hre]
  -- Bound integer approximations qLo <= s0*rho/d <= qHi, rBLo <= s0*LDEN*rho*BCUT <= rBHi, fLo/fHi, err
  have hphi_pos : 0 < sp.phi := sv_phi_pos hsv
  have hden_posN : 0 < den := by dsimp [den]; exact Nat.mul_pos (Nat.mul_pos (by decide) hphi_pos) hd1
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_posN
  have hq_eq : (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) = ((s0 * 110592 : ℕ) : ℝ) / (den : ℝ) := by
    unfold WheelCert.rhoQ; rw [hphi_eq]; dsimp [den]; push_cast; ring
  have hqLo : (qLo : ℝ) ≤ (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) := by
    rw [hq_eq, le_div_iff₀ hden_pos]; exact_mod_cast Nat.div_mul_le_self (s0 * 110592) den
  have hqHi : (s0 : ℝ) * (WheelCert.rhoQ sp.q / (d : ℝ)) ≤ (qHi : ℝ) := by
    rw [hq_eq, div_le_iff₀ hden_pos]
    have h1 : s0 * 110592 ≤ ((s0 * 110592 + den - 1) / den) * den := by
      have hlt := Nat.lt_mul_div_succ (s0 * 110592 + den - 1) hden_posN
      have h2 : den * ((s0 * 110592 + den - 1) / den + 1) = ((s0 * 110592 + den - 1) / den) * den + den := by ring
      omega
    exact_mod_cast h1
  have hdenB_posN : 0 < 676039 * sp.phi := by omega
  have hdenB_pos : (0 : ℝ) < ((676039 * sp.phi : ℕ) : ℝ) := by exact_mod_cast hdenB_posN
  have hrB_eq : (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) =
      ((s0 * LDEN * 110592 * BCUT : ℕ) : ℝ) / ((676039 * sp.phi : ℕ) : ℝ) := by
    unfold WheelCert.rhoQ; rw [hphi_eq]; push_cast; ring
  have hrBLo : (rBLo : ℝ) ≤ (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) := by
    rw [hrB_eq, le_div_iff₀ hdenB_pos]; exact_mod_cast Nat.div_mul_le_self _ _
  have hrBHi : (s0 : ℝ) * (LDEN : ℝ) * WheelCert.rhoQ sp.q * (BCUT : ℝ) ≤ (rBHi : ℝ) := by
    rw [hrB_eq, div_le_iff₀ hdenB_pos]
    have hlt := Nat.lt_mul_div_succ (s0 * LDEN * 110592 * BCUT) hdenB_posN
    have hle : ((s0 * LDEN * 110592 * BCUT : ℕ) : ℝ) ≤
        ((676039 * sp.phi : ℕ) : ℝ) * ((rBLo : ℝ) + 1) := by exact_mod_cast hlt.le
    have hrB_cast : (rBHi : ℝ) = (rBLo : ℝ) + 1 := by dsimp [rBHi]; push_cast; ring
    rw [hrB_cast]; linarith only [hle]
  have hlogB := logB_bounds
  have hfLo : (fLo : ℝ) ≤ (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) := by
    have hfc : (fLo : ℝ) = (s0 : ℝ) * (fB : ℝ) * ((lLo : ℝ) + (logBLo : ℝ)) := by dsimp [fLo]; push_cast; ring
    rw [hfc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlogd.1, hlogB.1]) (mul_nonneg hs0_nn (Nat.cast_nonneg _))
  have hfHi : (s0 : ℝ) * (fB : ℝ) * ((LDEN : ℝ) * Real.log (d : ℝ) + (LDEN : ℝ) * Real.log (BCUT : ℝ)) ≤ (fHi : ℝ) := by
    have hfc : (fHi : ℝ) = (s0 : ℝ) * (fB : ℝ) * ((lHi : ℝ) + (logBHi : ℝ)) := by dsimp [fHi]; push_cast; ring
    rw [hfc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hlogd.2, hlogB.2]) (mul_nonneg hs0_nn (Nat.cast_nonneg _))
  have hlogx_ge1 : 1 ≤ Real.log (x : ℝ) := by
    have hx4 : (4 : ℝ) ≤ (x : ℝ) := by
      have hBY4 : 4 ≤ x / d := by unfold BCUT at hBY; omega
      have h4 : 4 ≤ d * (x / d) := hBY4.trans (Nat.le_mul_of_pos_left _ hd1)
      exact_mod_cast h4.trans hdY_le
    have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have h1 := Real.log_le_log (Real.exp_pos 1) (h4.trans hx4)
    rwa [Real.log_exp] at h1
  have hxL_nn : 0 ≤ (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) :=
    mul_nonneg hx_pos.le (mul_nonneg hLD_pos.le (by linarith only [hlogx_ge1]))
  have hlogdB_le_x : Real.log (d : ℝ) + Real.log (BCUT : ℝ) ≤ Real.log (x : ℝ) := by
    rw [← hlogdB]
    have hBpos : 0 < BCUT := by unfold BCUT; omega
    exact Real.log_le_log (by exact_mod_cast Nat.mul_pos hd1 hBpos)
      (by exact_mod_cast (Nat.mul_le_mul_left d hBY.le).trans hdY_le)
  have herr_arg_nn : 0 ≤ 2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ) := by
    have : 0 ≤ Real.log (x : ℝ) := by linarith only [hlogx_ge1]
    nlinarith only [hlogdB_le_x, this, hLD_pos]
  have herr_arg_le : 2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ) ≤
      2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - ((lLo + logBLo : ℕ) : ℝ) := by
    have hlc : ((lLo + logBLo : ℕ) : ℝ) = (lLo : ℝ) + (logBLo : ℝ) := by push_cast; ring
    rw [hlc]; linarith only [hlogd.1, hlogB.1]
  have hep := epHi_ge hsv
  have hep_nn : 0 ≤ (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) :=
    mul_nonneg hs0_nn (add_nonneg hE_nn hρ_nn)
  have herr_tot : (s0 : ℝ) * ((sp.eNum : ℝ) / 10 + WheelCert.rhoQ sp.q) *
      (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - (LDEN : ℝ) * Real.log (d : ℝ) - (LDEN : ℝ) * Real.log (BCUT : ℝ)) ≤
      (epHi sp : ℝ) * (2 * ((LDEN : ℝ) * Real.log (x : ℝ)) - ((lLo + logBLo : ℕ) : ℝ)) :=
    mul_le_mul hep herr_arg_le herr_arg_nn (hep_nn.trans hep)
  have hq_lo_mul := mul_le_mul_of_nonneg_right hqLo hxL_nn
  have hq_hi_mul := mul_le_mul_of_nonneg_right hqHi hxL_nn
  have ha1_eq : (qLo : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
      (qLo : ℝ) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := by ring
  have ha2_eq : (qHi : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
      (qHi : ℝ) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := by ring
  constructor
  · rw [ha1_eq]
    exact (sub_le_sub (sub_le_sub (add_le_add hq_lo_mul hrBLo) hfHi) herr_tot).trans hcomb_lo
  · rw [ha2_eq]
    exact hcomb_hi.trans (add_le_add (sub_le_sub (add_le_add hq_hi_mul hrBHi) hfLo) herr_tot)

theorem long_step_pos {aPL aPH aNL aNH bPL bPH bNL bNH nD sLL qLo qHi rBLo rBHi fLo fHi xL ep lx lB sPrev sTerm : ℝ}
    (hp1 : (aPL - aNH) * xL + bPL - bNH - ep * (2 * nD * lx - sLL) ≤ sPrev)
    (hp2 : sPrev ≤ (aPH - aNL) * xL + bPH - bNL + ep * (2 * nD * lx - sLL))
    (ht1 : qLo * xL + rBLo - fHi - ep * (2 * lx - lB) ≤ sTerm)
    (ht2 : sTerm ≤ qHi * xL + rBHi - fLo + ep * (2 * lx - lB)) :
    (aPL + qLo - aNH) * xL + (bPL + rBLo) - (bNH + fHi) - ep * (2 * (nD + 1) * lx - (sLL + lB)) ≤ sPrev + sTerm ∧
    sPrev + sTerm ≤ (aPH + qHi - aNL) * xL + (bPH + rBHi) - (bNL + fLo) + ep * (2 * (nD + 1) * lx - (sLL + lB)) := by
  constructor
  · have h : (aPL + qLo - aNH) * xL + (bPL + rBLo) - (bNH + fHi) - ep * (2 * (nD + 1) * lx - (sLL + lB)) =
        ((aPL - aNH) * xL + bPL - bNH - ep * (2 * nD * lx - sLL)) + (qLo * xL + rBLo - fHi - ep * (2 * lx - lB)) := by ring
    linarith only [h, hp1, ht1]
  · have h : (aPH + qHi - aNL) * xL + (bPH + rBHi) - (bNL + fLo) + ep * (2 * (nD + 1) * lx - (sLL + lB)) =
        ((aPH - aNL) * xL + bPH - bNL + ep * (2 * nD * lx - sLL)) + (qHi * xL + rBHi - fLo + ep * (2 * lx - lB)) := by ring
    linarith only [h, hp2, ht2]

theorem long_step_neg {aPL aPH aNL aNH bPL bPH bNL bNH nD sLL qLo qHi rBLo rBHi fLo fHi xL ep lx lB sPrev sTerm : ℝ}
    (hp1 : (aPL - aNH) * xL + bPL - bNH - ep * (2 * nD * lx - sLL) ≤ sPrev)
    (hp2 : sPrev ≤ (aPH - aNL) * xL + bPH - bNL + ep * (2 * nD * lx - sLL))
    (ht1 : qLo * xL + rBLo - fHi - ep * (2 * lx - lB) ≤ sTerm)
    (ht2 : sTerm ≤ qHi * xL + rBHi - fLo + ep * (2 * lx - lB)) :
    (aPL - (aNH + qHi)) * xL + (bPL + fLo) - (bNH + rBHi) - ep * (2 * (nD + 1) * lx - (sLL + lB)) ≤ sPrev + -sTerm ∧
    sPrev + -sTerm ≤ (aPH - (aNL + qLo)) * xL + (bPH + fHi) - (bNL + rBLo) + ep * (2 * (nD + 1) * lx - (sLL + lB)) := by
  constructor
  · have h : (aPL - (aNH + qHi)) * xL + (bPL + fLo) - (bNH + rBHi) - ep * (2 * (nD + 1) * lx - (sLL + lB)) =
        ((aPL - aNH) * xL + bPL - bNH - ep * (2 * nD * lx - sLL)) - (qHi * xL + rBHi - fLo + ep * (2 * lx - lB)) := by ring
    linarith only [h, hp1, ht2]
  · have h : (aPH - (aNL + qLo)) * xL + (bPH + fHi) - (bNL + rBLo) + ep * (2 * (nD + 1) * lx - (sLL + lB)) =
        ((aPH - aNL) * xL + bPH - bNL + ep * (2 * nD * lx - sLL)) - (qLo * xL + rBLo - fHi - ep * (2 * lx - lB)) := by ring
    linarith only [h, hp2, ht1]

noncomputable def JumpTableValid (sp : ModSpec) (c : ℕ) : List (ℕ × LongEntry) → Prop
  | [] => False
  | [(d, ent)] => ∀ D, d ≤ D → D ≤ DMAX → LongEntryValid sp c D ent
  | (d, ent) :: (d2, ent2) :: rest =>
    (∀ D, d ≤ D → D < d2 → LongEntryValid sp c D ent) ∧ JumpTableValid sp c ((d2, ent2) :: rest)


end
end Stream
end EvenEightA524

namespace EvenEightA524
namespace Stream
noncomputable section
open Finset PackedWord HistSieve RowSieve UBound PowerEngine
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius
theorem buildLongTable_sound {sp : ModSpec} (hsv : SpecValid sp)
    (hwheel : WheelCert.ErrorBound W9 sp.q (WheelCert.rhoQ sp.q) ((sp.eNum : ℝ) / 10))
    {logDs : List (ℕ × ℤ × ℕ × ℕ)} {h1Totals : List ℕ} {c : ℕ} {tab : List (ℕ × LongEntry)}
    (hc : c < sp.phi) (hlogD : buildLogD = some logDs)
    (h1len : h1Totals.length = sp.phi)
    (h1get : ∀ c' (hc' : c' < sp.phi), h1Totals[c']'(h1len ▸ hc') = wheelCountQ W9 sp.q (elemIdx sp c') BCUT)
    (hrun : buildLongTable sp logDs h1Totals c = some tab) :
    ∃ e0 rest, tab = (1, e0) :: rest ∧ JumpTableValid sp c tab := by
  obtain ⟨hlog_ok, hlog_map⟩ := buildLogD_sound hlogD
  -- Clean Finset-parameterized accumulator invariant over ∑ d ∈ Icc 1 dMax:
  let SPart (x dMax : ℕ) : ℝ :=
    ∑ d ∈ Icc 1 dMax,
      if d.Coprime W9 then
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = (elemIdx sp c) % sp.q),
            Real.log ((d * m : ℕ) : ℝ)
      else 0
  let AccOk (dMax aPL aPH aNL aNH bPL bPH bNL bNH nD sLL : ℕ) : Prop :=
    ∀ x, BCUT + 1 ≤ x → x ≤ XMAX → dMax ≤ x / (BCUT + 1) →
      ((aPL : ℝ) - (aNH : ℝ)) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (bPL : ℝ) - (bNH : ℝ) -
        (epHi sp : ℝ) * (2 * (nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (sLL : ℝ))
        ≤ (S0_0 : ℝ) * (LDEN : ℝ) * SPart x dMax ∧
      (S0_0 : ℝ) * (LDEN : ℝ) * SPart x dMax ≤
        ((aPH : ℝ) - (aNL : ℝ)) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) + (bPH : ℝ) - (bNL : ℝ) +
        (epHi sp : ℝ) * (2 * (nD : ℝ) * ((LDEN : ℝ) * Real.log (x : ℝ)) - (sLL : ℝ))
  have hSPart_gap : ∀ x d0 d1, d0 ≤ d1 → d1 ≤ DMAX → (∀ d, d0 < d → d ≤ d1 → muW9 d = 0) →
      SPart x d1 = SPart x d0 := by
    intro x d0 d1 hle hd1 hzero
    dsimp only [SPart]
    symm; apply Finset.sum_subset (Finset.Icc_subset_Icc_right hle)
    intro d hd hnot
    simp only [mem_Icc] at hd hnot
    have hgt : d0 < d := by omega
    have hmz := hzero d hgt hd.2
    rw [muW9_eq hd.1 (hd.2.trans hd1)] at hmz
    split_ifs with hcop
    · rw [if_pos hcop] at hmz
      rw [hmz]; simp
    · rfl
  have hSPart_succ : ∀ x d, 1 ≤ d → SPart x d = SPart x (d - 1) +
      if d.Coprime W9 then
        ((ArithmeticFunction.moebius d : ℤ) : ℝ) *
          ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = (elemIdx sp c) % sp.q),
            Real.log ((d * m : ℕ) : ℝ)
      else 0 := by
    intro x d hd1
    dsimp only [SPart]
    have hI : Icc 1 d = insert d (Icc 1 (d - 1)) := by ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp only [mem_Icc]; omega), add_comm]
  have hent_of_acc : ∀ {dMax dCap aPL aPH aNL aNH bPL bPH bNL bNH nD sLL},
      dMax ≤ dCap → dCap ≤ DMAX → (∀ d, dMax < d → d ≤ dCap → muW9 d = 0) →
      aNH ≤ aPL → aPH - aNL < 2 ^ 45 → bPH < 2 ^ 115 → bNH < 2 ^ 115 →
      AccOk dMax aPL aPH aNL aNH bPL bPH bNL bNH nD sLL →
      LongEntryValid sp c dCap ⟨aPL - aNH, aPH - aNL, bPL, bPH, bNL, bNH, nD, sLL⟩ := by
    intro dMax dCap aPL aPH aNL aNH bPL bPH bNL bNH nD sLL hle hDM hzero hsub ha45 hb1 hb2 hacc
    refine ⟨ha45, hb1, hb2, fun x hx1 hxM hxD => ?_⟩
    have hS : (∑ n ∈ residueRange x sp.q (elemIdx sp c), EvenEightA524.D (rough W9 μ * largeFactors (rough W9 ζ) BCUT) n) =
        SPart x dMax := by
      rw [longSum_eq_sum_d, hxD]
      exact hSPart_gap x dMax dCap hle hDM hzero
    have h := hacc x hx1 hxM (hxD ▸ hle)
    have h1 : ((aPL - aNH : ℕ) : ℝ) = (aPL : ℝ) - (aNH : ℝ) := Nat.cast_sub hsub
    have h2 : (aPH : ℝ) - (aNL : ℝ) ≤ ((aPH - aNL : ℕ) : ℝ) := by
      by_cases hnl : aNL ≤ aPH
      · rw [Nat.cast_sub hnl]
      · have h0 : aPH - aNL = 0 := by omega
        rw [h0, Nat.cast_zero]
        have hlt : (aPH : ℝ) < (aNL : ℝ) := by exact_mod_cast (by omega : aPH < aNL)
        linarith only [hlt]
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by unfold BCUT at hx1; omega : 0 < x)
    have hlogx_ge1 : 1 ≤ Real.log (x : ℝ) := by
      have hx4 : (4 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by unfold BCUT at hx1; omega : 4 ≤ x)
      have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have hl := Real.log_le_log (Real.exp_pos 1) (h4.trans hx4); rwa [Real.log_exp] at hl
    have hxL_nn : 0 ≤ (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) :=
      mul_nonneg hx_pos.le (mul_nonneg (by positivity) (by linarith only [hlogx_ge1]))
    have h2m := mul_le_mul_of_nonneg_right h2 hxL_nn
    have hre1 : ((aPH : ℝ) - (aNL : ℝ)) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
        ((aPH : ℝ) - (aNL : ℝ)) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := by ring
    have hre2 : ((aPH - aNL : ℕ) : ℝ) * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
        ((aPH - aNL : ℕ) : ℝ) * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := by ring
    dsimp only; rw [hS, h1]
    exact ⟨h.1, h.2.trans (by linarith only [h2m, hre1, hre2])⟩
  -- Prove inductive step on buildLongTableAux for any suffix of logDs
  have haux : ∀ (rem : List (ℕ × ℤ × ℕ × ℕ)) (dPrev aPL aPH aNL aNH bPL bPH bNL bNH nD sLL : ℕ)
      (acc out : List (ℕ × LongEntry)),
      (∀ e ∈ rem, LogDEntryOk e) →
      rem.map Prod.fst = ((List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k)).filter (fun d => muW9 d != 0) →
      dPrev ≤ DMAX →
      AccOk dPrev aPL aPH aNL aNH bPL bPH bNL bNH nD sLL →
      (match acc with
       | [] => True
       | (d0, e0) :: _ => d0 = dPrev ∧ aNH ≤ aPL ∧ aPH - aNL < 2 ^ 45 ∧ bPH < 2 ^ 115 ∧ bNH < 2 ^ 115 ∧
           e0 = ⟨aPL - aNH, aPH - aNL, bPL, bPH, bNL, bNH, nD, sLL⟩) →
      (∀ k (hk : k + 1 < acc.length),
        let (dHi, _) := acc[k]'(by omega)
        let (dLo, eLo) := acc[k + 1]'(by omega)
        ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo) →
      buildLongTableAux sp h1Totals (elemIdx sp c) rem aPL aPH aNL aNH bPL bPH bNL bNH nD sLL acc = some out →
      (∀ k (hk : k + 1 < out.length),
        let (dLo, eLo) := out[k]'(by omega)
        let (dHi, _) := out[k + 1]'(by omega)
        ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo) ∧
      (∀ (hne : out ≠ []),
        let last := out.getLast hne
        ∀ dCap, last.1 ≤ dCap → dCap ≤ DMAX → LongEntryValid sp c dCap last.2) ∧
      out.map Prod.fst = acc.reverse.map Prod.fst ++ rem.map Prod.fst := by
    intro rem
    induction rem with
    | nil =>
      intro dPrev aPL aPH aNL aNH bPL bPH bNL bNH nD sLL acc out _ hmap hdM hacc htop hchain hrun
      simp only [buildLongTableAux, Option.some.injEq] at hrun; subst hrun
      have hzero_tail : ∀ d, dPrev < d → d ≤ DMAX → muW9 d = 0 := by
        intro d hd1 hd2
        by_contra hne
        have hmem : d ∈ ((List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k)).filter (fun x => muW9 x != 0) := by
          rw [List.mem_filter]
          refine ⟨List.mem_map.mpr ⟨d - dPrev - 1, List.mem_range.mpr (by omega), by omega⟩, by simp [bne_iff_ne, hne]⟩
        rw [← hmap] at hmem; simp at hmem
      refine ⟨?_, ?_, by simp⟩
      · intro k hk
        have hk' : k + 1 < acc.length := by simpa using hk
        have h1 := hchain (acc.length - 2 - k) (by omega)
        dsimp only at h1 ⊢
        simp only [List.getElem_reverse]
        have heq1 : acc[acc.length - 1 - k]'(by omega) = acc[acc.length - 2 - k + 1]'(by omega) :=
          list_get_eq acc (by omega) (by omega) (by omega)
        have heq2 : acc[acc.length - 1 - (k + 1)]'(by omega) = acc[acc.length - 2 - k]'(by omega) :=
          list_get_eq acc (by omega) (by omega) (by omega)
        rw [heq1, heq2]; exact h1
      · intro hne
        cases acc with
        | nil => simp at hne
        | cons hd tl =>
          rcases hd with ⟨d0, e0⟩
          have hlast : ((d0, e0) :: tl).reverse.getLast hne = (d0, e0) := by simp
          rw [hlast]
          obtain ⟨rfl, hsub, ha45, hb1, hb2, rfl⟩ := htop
          exact fun dCap hD1 hD2 => hent_of_acc hD1 hD2 (fun d h1 h2 => hzero_tail d h1 (h2.trans hD2))
            hsub ha45 hb1 hb2 hacc
    | cons entry rest ih =>
      rcases entry with ⟨d, mu, lLo, lHi⟩
      intro dPrev aPL aPH aNL aNH bPL bPH bNL bNH nD sLL acc out hok hmap hdM hacc htop hchain hrun
      have hok0 := hok (d, mu, lLo, lHi) (by simp)
      obtain ⟨hd1, hdM', hmu_eq, hmu_pm, hlog_lo, hlog_hi⟩ := hok0
      have hd_gt : dPrev < d := by
        have hmem : d ∈ ((List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k)).filter (fun x => muW9 x != 0) := by
          rw [← hmap]; simp
        rw [List.mem_filter, List.mem_map] at hmem
        obtain ⟨⟨k, _, hk⟩, _⟩ := hmem; omega
      have hzero_mid : ∀ t, dPrev < t → t < d → muW9 t = 0 := by
        intro t ht1 ht2
        by_contra hne
        have hfilt_head : ∀ L : List ℕ, ∀ p : ℕ → Bool, ∀ x y tl, L.filter p = x :: tl →
            L.Pairwise (· < ·) → y ∈ L → p y = true → x ≤ y := by
          intro L p x y tl hfp hpw hy hpy
          have hpw' : (L.filter p).Pairwise (· < ·) := hpw.filter p
          have hyf : y ∈ L.filter p := List.mem_filter.mpr ⟨hy, hpy⟩
          rw [hfp] at hpw' hyf
          rcases List.mem_cons.mp hyf with rfl | htl
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hpw').1 y htl).le
        have hpw : ((List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k)).Pairwise (· < ·) := by
          rw [List.pairwise_map]
          exact (List.pairwise_lt_range).imp fun {a b} hab => by omega
        have ht_mem : t ∈ (List.range (DMAX - dPrev)).map (fun k => dPrev + 1 + k) :=
          List.mem_map.mpr ⟨t - dPrev - 1, List.mem_range.mpr (by omega), by omega⟩
        have hle := hfilt_head _ _ d t _ hmap.symm hpw ht_mem (by simp [bne_iff_ne, hne])
        omega
      have hrest_map : rest.map Prod.fst = ((List.range (DMAX - d)).map (fun k => d + 1 + k)).filter (fun x => muW9 x != 0) := by
        have hsplit_gen : ∀ M, dPrev < d → d ≤ M →
            (List.range (M - dPrev)).map (fun k => dPrev + 1 + k) =
            (List.range (d - dPrev - 1)).map (fun k => dPrev + 1 + k) ++ [d] ++
            (List.range (M - d)).map (fun k => d + 1 + k) := by
          intro M h1M h2M
          have h1 : M - dPrev = (d - dPrev - 1) + 1 + (M - d) := by omega
          rw [h1, List.range_add, List.range_add, List.map_append, List.map_append, List.map_map, List.map_map]
          refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_
          · simp only [List.range_one, List.map_cons, List.map_nil, Function.comp_apply]
            exact congrArg (· :: []) (by omega)
          · refine List.map_congr_left fun k _ => by dsimp only [Function.comp_apply]; omega
        have hsplit := hsplit_gen DMAX hd_gt hdM'
        rw [hsplit, List.filter_append, List.filter_append] at hmap
        have hmid0 : ((List.range (d - dPrev - 1)).map (fun k => dPrev + 1 + k)).filter (fun x => muW9 x != 0) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx; rw [List.mem_map] at hx; obtain ⟨k, hk, rfl⟩ := hx
          rw [List.mem_range] at hk; simp [hzero_mid (dPrev + 1 + k) (by omega) (by omega)]
        have hmu_ne : muW9 d ≠ 0 := by rw [← hmu_eq]; rcases hmu_pm with h | h <;> simp [h]
        have hd_filt : [d].filter (fun x => muW9 x != 0) = [d] := by simp [bne_iff_ne, hmu_ne]
        rw [hmid0, hd_filt, List.nil_append, List.singleton_append] at hmap
        exact List.cons.inj hmap |>.2
      unfold buildLongTableAux at hrun
      cases hinv : findFirst sp.q (fun r => (d * r) % sp.q == 1) with
      | none => simp [hinv] at hrun
      | some dInv =>
        simp only [hinv] at hrun
        cases hc' : findFirst sp.phi (fun cc => elemIdx sp cc == (elemIdx sp c * dInv) % sp.q) with
        | none => simp [hc'] at hrun
        | some c' =>
          simp only [hc'] at hrun
          obtain ⟨hdInv_lt, hdInv_eq⟩ := findFirst_some hinv
          obtain ⟨hc'_lt, hc'_eq⟩ := findFirst_some hc'
          rw [beq_iff_eq] at hdInv_eq hc'_eq
          have hfB_eq : h1Totals.getD c' 0 = wheelCountQ W9 sp.q (elemIdx sp c') BCUT := by
            rw [List.getD_eq_getElem _ _ (h1len ▸ hc'_lt)]
            exact h1get c' hc'_lt
          obtain ⟨hchk, hrun⟩ := ite_some_eq hrun
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
          obtain ⟨⟨⟨hsub', ha45'⟩, hb1'⟩, hb2'⟩ := hchk
          rw [Nat.one_shiftLeft] at ha45' hb1' hb2'
          have hd_cop : d.Coprime W9 := by
            by_contra hnc
            have : muW9 d = 0 := by rw [muW9_eq hd1 hdM']; simp [hnc]
            rw [← hmu_eq] at this; rcases hmu_pm with h | h <;> simp [h] at this
          have hmu_moeb : ((ArithmeticFunction.moebius d : ℤ) : ℝ) = (mu : ℝ) := by
            have h := muW9_eq hd1 hdM'
            rw [ite_eq_left hd_cop] at h
            exact_mod_cast (h.symm.trans hmu_eq.symm)
          let qLo := S0_0 * 110592 / (676039 * sp.phi * d)
          let qHi := (S0_0 * 110592 + 676039 * sp.phi * d - 1) / (676039 * sp.phi * d)
          let rBLo := S0_0 * LDEN * 110592 * BCUT / (676039 * sp.phi)
          let rBHi := rBLo + 1
          let fLo := S0_0 * h1Totals.getD c' 0 * (lLo + logBLo)
          let fHi := S0_0 * h1Totals.getD c' 0 * (lHi + logBHi)
          let aPL' := if mu == 1 then aPL + qLo else aPL
          let aPH' := if mu == 1 then aPH + qHi else aPH
          let aNL' := if mu == 1 then aNL else aNL + qLo
          let aNH' := if mu == 1 then aNH else aNH + qHi
          let bPL' := if mu == 1 then bPL + rBLo else bPL + fLo
          let bPH' := if mu == 1 then bPH + rBHi else bPH + fHi
          let bNL' := if mu == 1 then bNL + fLo else bNL + rBLo
          let bNH' := if mu == 1 then bNH + fHi else bNH + rBHi
          let ent : LongEntry := ⟨aPL' - aNH', aPH' - aNL', bPL', bPH', bNL', bNH', nD + 1, sLL + lLo + logBLo⟩
          have hacc' : AccOk d aPL' aPH' aNL' aNH' bPL' bPH' bNL' bNH' (nD + 1) (sLL + lLo + logBLo) := by
            intro x hx1 hxM hdx
            have hBY : BCUT < x / d := by
              have h1 : d * (BCUT + 1) ≤ x := (Nat.le_div_iff_mul_le (by decide : 0 < BCUT + 1)).mp hdx
              have h2 : BCUT + 1 ≤ x / d := (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact h1)
              omega
            have hprev := hacc x hx1 hxM (le_trans (by omega : dPrev ≤ d) hdx)
            have hsp_eq : SPart x d = SPart x dPrev + (mu : ℝ) *
                ∑ m ∈ (Ioc BCUT (x / d)).filter (fun m => m.Coprime W9 ∧ (d * m) % sp.q = (elemIdx sp c) % sp.q),
                  Real.log ((d * m : ℕ) : ℝ) := by
              rw [hSPart_succ x d hd1, hSPart_gap x dPrev (d - 1) (by omega) (by omega) (fun t h1 h2 => hzero_mid t h1 (by omega))]
              rw [ite_eq_left hd_cop, hmu_moeb]
            have hterm := longTerm_bound hsv hwheel hc hd1 hdM' hd_cop hdInv_eq hc'_lt hc'_eq ⟨hlog_lo, hlog_hi⟩ hBY
            dsimp only at hterm
            rw [hsp_eq, mul_add]
            dsimp only [aPL', aPH', aNL', aNH', bPL', bPH', bNL', bNH', qLo, qHi, rBLo, rBHi, fLo, fHi]
            rw [hfB_eq]
            have hmul_assoc : ∀ A : ℝ, A * (x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1)) =
                A * ((x : ℝ) * ((LDEN : ℝ) * (Real.log (x : ℝ) - 1))) := fun _ => by ring
            rw [hmul_assoc, hmul_assoc] at hprev
            rw [hmul_assoc, hmul_assoc] at hterm
            have hrBHi_cast : ((S0_0 * LDEN * 110592 * BCUT / (676039 * sp.phi) + 1 : ℕ) : ℝ) =
                ((S0_0 * LDEN * 110592 * BCUT / (676039 * sp.phi) : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_one]
            rw [hrBHi_cast] at hterm
            rcases hmu_pm with hmu1 | hmu1
            · rw [hmu1]
              simp only [beq_self_eq_true, ↓reduceIte, Int.cast_one, one_mul, Nat.cast_add, Nat.cast_one]
              rw [show (sLL : ℝ) + (lLo : ℝ) + (logBLo : ℝ) = (sLL : ℝ) + ((lLo + logBLo : ℕ) : ℝ) by rw [Nat.cast_add]; ring,
                hmul_assoc, hmul_assoc]
              exact long_step_pos hprev.1 hprev.2 hterm.1 hterm.2
            · rw [hmu1]
              simp only [show ((-1 : ℤ) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
                Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg, Nat.cast_add, Nat.cast_one]
              rw [show (sLL : ℝ) + (lLo : ℝ) + (logBLo : ℝ) = (sLL : ℝ) + ((lLo + logBLo : ℕ) : ℝ) by rw [Nat.cast_add]; ring,
                hmul_assoc, hmul_assoc]
              exact long_step_neg hprev.1 hprev.2 hterm.1 hterm.2
          have hchain' : ∀ k (hk : k + 1 < ((d, ent) :: acc).length),
              let (dHi, _) := ((d, ent) :: acc)[k]'(by omega)
              let (dLo, eLo) := ((d, ent) :: acc)[k + 1]'(by omega)
              ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo := by
            intro k hk
            cases k with
            | zero =>
              cases acc with
              | nil => simp at hk
              | cons hd tl =>
                rcases hd with ⟨d0, e0⟩
                obtain ⟨rfl, hsub, ha45, hb1, hb2, rfl⟩ := htop
                dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
                intro dCap hD1 hD2
                exact hent_of_acc hD1 (by omega) (fun t h1 h2 => hzero_mid t h1 (by omega))
                  hsub ha45 hb1 hb2 hacc
            | succ k' =>
              exact hchain k' (by simpa using hk)
          obtain ⟨h1, h2, h3⟩ := ih d aPL' aPH' aNL' aNH' bPL' bPH' bNL' bNH' (nD + 1) (sLL + lLo + logBLo) ((d, ent) :: acc) out
            (fun e he => hok e (by simp [he])) hrest_map hdM' hacc'
            ⟨rfl, hsub', ha45', hb1', hb2', rfl⟩ hchain' hrun
          refine ⟨h1, h2, ?_⟩
          rw [h3]; simp
  have hacc0 : AccOk 0 0 0 0 0 0 0 0 0 0 0 := fun x _ _ _ => by
    have h0 : SPart x 0 = 0 := by simp [SPart]
    rw [h0]; simp
  have hmap0 : logDs.map Prod.fst = ((List.range (DMAX - 0)).map (fun k => 0 + 1 + k)).filter (fun d => muW9 d != 0) := by
    rw [hlog_map, Nat.sub_zero]
    exact congrArg (List.filter _) (List.map_congr_left fun k _ => by omega)
  obtain ⟨hstep, hlast, hmap_out⟩ := haux logDs 0 0 0 0 0 0 0 0 0 0 0 [] tab hlog_ok hmap0 (Nat.zero_le _) hacc0 trivial
    (fun k hk => by simp at hk) hrun
  have hhead1 : ∃ e0 rest, tab = (1, e0) :: rest := by
    have hmu1 : (muW9 1 != 0) = true := by decide
    have hmap1 : tab.map Prod.fst = 1 :: ((List.range (DMAX - 1)).map (fun k => 2 + k)).filter (fun d => muW9 d != 0) := by
      rw [hmap_out, List.reverse_nil, List.map_nil, List.nil_append, hlog_map]
      have hr : List.range DMAX = 0 :: (List.range (DMAX - 1)).map Nat.succ := by
        conv_lhs => rw [show DMAX = (DMAX - 1) + 1 by decide]
        exact List.range_succ_eq_map
      rw [hr, List.map_cons, List.map_map, List.filter_cons, hmu1]
      simp only [↓reduceIte, Nat.zero_add]
      exact congrArg (1 :: ·) (congrArg (List.filter _) (List.map_congr_left fun k _ => by dsimp; omega))
    cases tab with
    | nil => simp at hmap1
    | cons hd tl =>
      rcases hd with ⟨d0, e0⟩
      have hd0 : d0 = 1 := (List.cons.inj hmap1).1
      exact ⟨e0, tl, by rw [hd0]⟩
  obtain ⟨e0, rest, htab_eq⟩ := hhead1
  refine ⟨e0, rest, htab_eq, ?_⟩
  have hto_jtv : ∀ L : List (ℕ × LongEntry), L ≠ [] →
      (∀ k (hk : k + 1 < L.length), let (dLo, eLo) := L[k]'(by omega); let (dHi, _) := L[k + 1]'(by omega);
        ∀ dCap, dLo ≤ dCap → dCap < dHi → LongEntryValid sp c dCap eLo) →
      (∀ (hne : L ≠ []), let last := L.getLast hne; ∀ dCap, last.1 ≤ dCap → dCap ≤ DMAX → LongEntryValid sp c dCap last.2) →
      JumpTableValid sp c L := by
    intro L
    induction L with
    | nil => intro h; exact (h rfl).elim
    | cons a tl ih =>
      cases tl with
      | nil =>
        intro _ _ hl; rcases a with ⟨d1, e1⟩
        exact hl (by simp)
      | cons b tl' =>
        intro _ hs hl; rcases a with ⟨d1, e1⟩; rcases b with ⟨d2, e2⟩
        refine ⟨hs 0 (by simp), ih (by simp) (fun k hk => hs (k + 1) (by simpa using hk)) (fun _ => ?_)⟩
        have hgl := hl (by simp)
        simpa [List.getLast_cons] using hgl
  exact hto_jtv tab (by rw [htab_eq]; simp) hstep hlast

theorem word_pad_zeros (b M M' : ℕ) (hMM : M ≤ M') (f : ℕ → ℕ) :
    word b M f = word b M' (fun t => if t < M then f t else 0) := by
  rw [word_split b M' M hMM]
  have hz : word b (M' - M) (fun j => if M + j < M then f (M + j) else 0) = 0 := by
    unfold word; apply Finset.sum_eq_zero; intro j _; simp
  rw [hz, mul_zero, add_zero]
  exact word_congr fun i hi => by simp [hi]

theorem word_group (w st M : ℕ) (a : ℕ → ℕ) :
    word (2 ^ w) (st * M) a =
      word (2 ^ (st * w)) M (fun u => ∑ v ∈ range st, a (st * u + v) * (2 ^ w) ^ v) := by
  induction M with
  | zero => simp [word]
  | succ m ih =>
    rw [show st * (m + 1) = st * m + st by ring]
    unfold word at ih ⊢
    rw [Finset.sum_range_add, Finset.sum_range_succ, ih]
    refine congrArg (_ + ·) ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul]
    have hexp : w * (st * m) = st * w * m := by ring
    rw [hexp]; ring

theorem group_sum_lt {w st : ℕ} (g : ℕ → ℕ) (hg : ∀ v < st, g v < 2 ^ w) :
    (∑ v ∈ range st, g v * (2 ^ w) ^ v) < 2 ^ (st * w) := by
  have h := word_bound (2 ^ w) st g (Nat.two_pow_pos w) hg
  unfold word at h
  rwa [← pow_mul, mul_comm w st] at h

theorem word_extract_sublane {w st M v : ℕ} (hw : 0 < w) (hv : v < st) (a : ℕ → ℕ)
    (ha : ∀ t < st * M, a t < 2 ^ w) :
    (word (2 ^ w) (st * M) a >>> (v * w)) &&& repW (st * w) M (((1 : ℕ) <<< w) - 1) =
      word (2 ^ (st * w)) M (fun u => a (st * u + v)) := by
  have hst_pos : 0 < st := by omega
  have hsw_pos : 0 < st * w := Nat.mul_pos hst_pos hw
  have hpow_le : w + v * w ≤ st * w := by
    have : v + 1 ≤ st := hv
    have := Nat.mul_le_mul_right w this; nlinarith
  rw [word_group w st M a, repW_eq (st * w) M _ hsw_pos, Nat.one_shiftLeft]
  have hglt : ∀ u < M, (∑ r ∈ range st, a (st * u + r) * (2 ^ w) ^ r) < 2 ^ (st * w) := fun u hu =>
    group_sum_lt (fun r => a (st * u + r)) (fun r hr => ha _ (by
      have h1 : (u + 1) * st ≤ M * st := Nat.mul_le_mul_right st (by omega)
      nlinarith))
  rw [word_shift_mask (w := st * w) (k := w) (s := v * w) _ hglt hpow_le]
  refine word_congr fun u hu => ?_
  have hau : ∀ r < st, a (st * u + r) < 2 ^ w := fun r hr => ha _ (by
    have h1 : (u + 1) * st ≤ M * st := Nat.mul_le_mul_right st (by omega)
    nlinarith)
  rw [Nat.shiftRight_eq_div_pow]
  change word (2 ^ w) st (fun r => a (st * u + r)) / 2 ^ (v * w) % 2 ^ w = a (st * u + v)
  rw [show 2 ^ (v * w) = (2 ^ w) ^ v by rw [← pow_mul, mul_comm]]
  rw [word_split (2 ^ w) st v hv.le]
  have hlow := word_bound (2 ^ w) v (fun r => a (st * u + r)) (Nat.two_pow_pos w) (fun r hr => hau r (by omega))
  rw [Nat.add_mul_div_left _ _ (pow_pos (Nat.two_pow_pos w) v), Nat.div_eq_of_lt hlow, Nat.zero_add]
  rw [word_split (2 ^ w) (st - v) 1 (by omega)]
  simp only [word, range_one, sum_singleton, pow_zero, mul_one, add_zero, pow_one]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hau v hv)]

theorem pow_succ_mod_sq (d i : ℕ) : (1 + d) ^ i % (d * d) = (1 + i * d) % (d * d) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have h : (1 + i * d) * (1 + d) = (1 + (i + 1) * d) + (d * d) * i := by ring
    rw [h, Nat.add_mul_mod_self_left]

theorem word_mod_d2 {w n : ℕ} (hw : 16 ≤ w) (hn : n ≤ 3017984) (h : ℕ → ℕ)
    (hh : ∀ k < n, h k < 2 ^ w) :
    let s := 4 * w
    let d := ((1 : ℕ) <<< s) - 1
    let q := word (2 ^ s) n h % (d * d)
    q % d = ∑ k ∈ range n, h k ∧ q / d = ∑ k ∈ range n, k * h k := by
  intro s d q
  have hd_eq : d = 2 ^ s - 1 := by dsimp [d]; rw [Nat.one_shiftLeft]
  have h2s_gt1 : 1 < 2 ^ s := by
    have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega)
    omega
  have hd_pos : 0 < d := by omega
  have h1d : 1 + d = 2 ^ s := by omega
  have hn2 : n * n < 2 ^ 44 := by
    calc n * n ≤ 3017984 * 3017984 := Nat.mul_le_mul hn hn
      _ < 2 ^ 44 := by decide
  have h3w : 2 ^ 48 ≤ 2 ^ (3 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_split : 2 ^ s = 2 ^ (3 * w) * 2 ^ w := by
    dsimp [s]; rw [← pow_add]; congr 1; omega
  have hnnw_lt : n * (n * 2 ^ w) < d := by
    have h1 : n * (n * 2 ^ w) = (n * n) * 2 ^ w := by ring
    have h2 : n * n + 1 ≤ 2 ^ 44 := hn2
    have h3 : 2 ^ 44 * 2 ^ w < 2 ^ 48 * 2 ^ w := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos w)
    have h4 : 2 ^ 48 * 2 ^ w ≤ 2 ^ s := by rw [hpow_split]; exact Nat.mul_le_mul_right _ h3w
    have h5 : (n * n) * 2 ^ w + 2 ^ w ≤ 2 ^ 44 * 2 ^ w := by
      rw [show n * n * 2 ^ w + 2 ^ w = (n * n + 1) * 2 ^ w by ring]; exact Nat.mul_le_mul_right _ h2
    have h6 : 1 ≤ 2 ^ w := Nat.two_pow_pos w
    omega
  have htot_le : (∑ k ∈ range n, h k) ≤ n * 2 ^ w := by
    calc (∑ k ∈ range n, h k) ≤ ∑ _k ∈ range n, 2 ^ w := Finset.sum_le_sum fun k hk => (hh k (mem_range.mp hk)).le
      _ = n * 2 ^ w := by simp
  have hC_lt : (∑ k ∈ range n, h k) < d := by
    by_cases hn0 : n = 0
    · subst hn0; simp; exact hd_pos
    · exact lt_of_le_of_lt (htot_le.trans (Nat.le_mul_of_pos_left _ (by omega))) hnnw_lt
  have hS_lt : (∑ k ∈ range n, k * h k) < d := by
    have hle : (∑ k ∈ range n, k * h k) ≤ ∑ _k ∈ range n, n * 2 ^ w :=
      Finset.sum_le_sum fun k hk => Nat.mul_le_mul (mem_range.mp hk).le (hh k (mem_range.mp hk)).le
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact lt_of_le_of_lt hle hnnw_lt
  have hcong : ∀ m, word (1 + d) m h % (d * d) =
      ((∑ k ∈ range m, h k) + d * (∑ k ∈ range m, k * h k)) % (d * d) := fun m => by
    induction m with
    | zero => simp [word]
    | succ m ih =>
      unfold word at ih ⊢
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hterm : (h m * (1 + d) ^ m) % (d * d) = (h m * (1 + m * d)) % (d * d) := by
        rw [Nat.mul_mod, pow_succ_mod_sq, ← Nat.mul_mod]
      rw [hterm, ← Nat.add_mod, Finset.sum_range_succ, Finset.sum_range_succ]
      congr 1; ring
  have hsum_lt : (∑ k ∈ range n, h k) + d * (∑ k ∈ range n, k * h k) < d * d := by
    have h1 : d * (∑ k ∈ range n, k * h k) + d ≤ d * d := by
      rw [show d * (∑ k ∈ range n, k * h k) + d = d * ((∑ k ∈ range n, k * h k) + 1) by ring]
      exact Nat.mul_le_mul_left d hS_lt
    omega
  have hq : q = (∑ k ∈ range n, h k) + d * (∑ k ∈ range n, k * h k) := by
    dsimp only [q]; rw [← h1d, hcong n, Nat.mod_eq_of_lt hsum_lt]
  rw [hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hC_lt,
      Nat.add_mul_div_left _ _ hd_pos, Nat.div_eq_of_lt hC_lt, zero_add]
  exact ⟨rfl, rfl⟩

theorem sumAndWeighted4W_word {w L : ℕ} (hw : 16 ≤ w) (hL : L ≤ 12071936) (f : ℕ → ℕ)
    (hf : ∀ i < L, f i < 2 ^ w) :
    (sumAndWeighted4W w L (word (2 ^ w) L f)).1 = ∑ i ∈ range L, f i ∧
    (sumAndWeighted4W w L (word (2 ^ w) L f)).2 = ∑ i ∈ range L, i * f i := by
  set n4 := (L + 3) / 4
  have hn4 : n4 ≤ 3017984 := by dsimp [n4]; omega
  have h4n : L ≤ 4 * n4 := by dsimp [n4]; omega
  let g := fun i => if i < L then f i else 0
  have hg : ∀ i < 4 * n4, g i < 2 ^ w := fun i _ => by
    dsimp [g]; split_ifs with h; exact hf i h; exact Nat.two_pow_pos w
  have hwg : word (2 ^ w) L f = word (2 ^ w) (4 * n4) g := word_pad_zeros (2 ^ w) L (4 * n4) h4n f
  have hgrp : ∀ (F : ℕ → ℕ), (∀ i ≥ L, F i = 0) →
      (∑ k ∈ range n4, (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3))) =
        ∑ i ∈ range L, F i := fun F hF0 => by
    have h4 : ∀ m, (∑ k ∈ range m, (F (4 * k) + F (4 * k + 1) + F (4 * k + 2) + F (4 * k + 3))) =
        ∑ i ∈ range (4 * m), F i := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, show 4 * (m + 1) = 4 * m + 4 by ring, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
    rw [h4 n4, show 4 * n4 = L + (4 * n4 - L) by omega, Finset.sum_range_add]
    have hz : ∑ j ∈ range (4 * n4 - L), F (L + j) = 0 :=
      Finset.sum_eq_zero fun j _ => hF0 (L + j) (by omega)
    rw [hz, add_zero]
  have e0 := word_extract_sublane (w := w) (st := 4) (M := n4) (v := 0) (by omega) (by decide) g hg
  have e1 := word_extract_sublane (w := w) (st := 4) (M := n4) (v := 1) (by omega) (by decide) g hg
  have e2 := word_extract_sublane (w := w) (st := 4) (M := n4) (v := 2) (by omega) (by decide) g hg
  have e3 := word_extract_sublane (w := w) (st := 4) (M := n4) (v := 3) (by omega) (by decide) g hg
  simp only [zero_mul, Nat.shiftRight_zero, one_mul, add_zero] at e0 e1
  have h0 := word_mod_d2 hw hn4 (fun k => g (4 * k)) (fun k hk => hg _ (by omega))
  have h1 := word_mod_d2 hw hn4 (fun k => g (4 * k + 1)) (fun k hk => hg _ (by omega))
  have h2 := word_mod_d2 hw hn4 (fun k => g (4 * k + 2)) (fun k hk => hg _ (by omega))
  have h3 := word_mod_d2 hw hn4 (fun k => g (4 * k + 3)) (fun k hk => hg _ (by omega))
  unfold sumAndWeighted4W; dsimp only
  rw [hwg, e0, e1, e2, e3]
  dsimp only at h0 h1 h2 h3
  constructor
  · rw [h0.1, h1.1, h2.1, h3.1]
    simp only [← Finset.sum_add_distrib]
    exact (hgrp g (fun i hi => by dsimp [g]; simp [show ¬(i < L) by omega])).trans
      (Finset.sum_congr rfl fun i hi => by dsimp [g]; simp [mem_range.mp hi])
  · rw [h0.2, h1.2, h2.2, h3.2, h1.1, h2.1, h3.1]
    have hlhs : 4 * ((∑ k ∈ range n4, k * g (4 * k)) + (∑ k ∈ range n4, k * g (4 * k + 1)) +
        (∑ k ∈ range n4, k * g (4 * k + 2)) + (∑ k ∈ range n4, k * g (4 * k + 3))) +
        (∑ k ∈ range n4, g (4 * k + 1)) + 2 * (∑ k ∈ range n4, g (4 * k + 2)) +
        3 * (∑ k ∈ range n4, g (4 * k + 3)) =
        ∑ k ∈ range n4, ((4 * k) * g (4 * k) + (4 * k + 1) * g (4 * k + 1) +
          (4 * k + 2) * g (4 * k + 2) + (4 * k + 3) * g (4 * k + 3)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs]
    exact (hgrp (fun i => i * g i) (fun i hi => by dsimp [g]; simp [show ¬(i < L) by omega])).trans
      (Finset.sum_congr rfl fun i hi => by dsimp [g]; simp [mem_range.mp hi])

theorem word_mod_lanes {w M k : ℕ} (hk : k ≤ M) (f : ℕ → ℕ) (hf : ∀ r < M, f r < 2 ^ w) :
    word (2 ^ w) M f &&& (((1 : ℕ) <<< (w * k)) - 1) = word (2 ^ w) k f := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pow_mul, word_split (2 ^ w) M k hk f,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (word_bound (2 ^ w) k f (Nat.two_pow_pos w) (fun r hr => hf r (by omega)))]

theorem word_div_lanes {w M k : ℕ} (hk : k ≤ M) (f : ℕ → ℕ) (hf : ∀ r < M, f r < 2 ^ w) :
    word (2 ^ w) M f >>> (w * k) = word (2 ^ w) (M - k) (fun r => f (k + r)) := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul, word_split (2 ^ w) M k hk f,
    Nat.add_mul_div_left _ _ (pow_pos (Nat.two_pow_pos w) k),
    Nat.div_eq_of_lt (word_bound (2 ^ w) k f (Nat.two_pow_pos w) (fun r hr => hf r (by omega))), Nat.zero_add]

theorem splitRaw_spec (w lc : ℕ) : ∀ (fuel n M : ℕ) (f : ℕ → ℕ),
    n ≤ 2 ^ fuel → lc * n ≤ M → (∀ r < M, f r < 2 ^ w) →
    ∃ (hlen : (splitRaw (w * lc) fuel n (word (2 ^ w) M f)).length = n),
      ∀ ch (hch : ch < n),
        (splitRaw (w * lc) fuel n (word (2 ^ w) M f))[ch]'(hlen.symm ▸ hch) =
          word (2 ^ w) lc (fun u => f (lc * ch + u)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n M f hn hM hf
    simp only [pow_zero] at hn
    by_cases h0 : n = 0
    · subst h0; exact ⟨by simp [splitRaw], fun ch hch => by omega⟩
    · have h1 : n = 1 := by omega
      subst h1
      refine ⟨by simp [splitRaw], fun ch hch => ?_⟩
      have hc0 : ch = 0 := by omega
      subst hc0
      simp only [splitRaw, OfNat.one_ne_ofNat, ↓reduceIte, List.getElem_cons_zero]
      exact (word_mod_lanes (k := lc) (by omega) f hf).trans (word_congr fun u _ => by simp)
  | succ fuel ih =>
    intro n M f hn hM hf
    by_cases h0 : n = 0
    · subst h0; exact ⟨by simp [splitRaw], fun ch hch => by omega⟩
    · by_cases h1 : n = 1
      · subst h1
        refine ⟨by simp [splitRaw], fun ch hch => ?_⟩
        have hc0 : ch = 0 := by omega
        subst hc0
        simp only [splitRaw, OfNat.one_ne_ofNat, ↓reduceIte, List.getElem_cons_zero]
        exact (word_mod_lanes (k := lc) (by omega) f hf).trans (word_congr fun u _ => by simp)
      · set h := n / 2
        have hh_le : h ≤ 2 ^ fuel := by rw [pow_succ] at hn; omega
        have hr_le : n - h ≤ 2 ^ fuel := by rw [pow_succ] at hn; omega
        have hcb : w * lc * h = w * (lc * h) := by ring
        have hlc_le : lc * h ≤ M := le_trans (Nat.mul_le_mul_left lc (Nat.div_le_self n 2)) hM
        have hL_eq : word (2 ^ w) M f &&& (((1 : ℕ) <<< (w * lc * h)) - 1) = word (2 ^ w) (lc * h) f := by
          rw [hcb]; exact word_mod_lanes hlc_le f hf
        have hR_eq : word (2 ^ w) M f >>> (w * lc * h) = word (2 ^ w) (M - lc * h) (fun r => f (lc * h + r)) := by
          rw [hcb]; exact word_div_lanes hlc_le f hf
        have hrem_le : lc * (n - h) ≤ M - lc * h := by
          have : lc * h + lc * (n - h) = lc * n := by rw [← mul_add, Nat.add_sub_cancel' (Nat.div_le_self n 2)]
          omega
        obtain ⟨hLl, hLg⟩ := ih h (lc * h) f hh_le le_rfl (fun r hr => hf r (by omega))
        obtain ⟨hRl, hRg⟩ := ih (n - h) (M - lc * h) (fun r => f (lc * h + r)) hr_le hrem_le
          (fun r hr => hf (lc * h + r) (by omega))
        have hsp : splitRaw (w * lc) (fuel + 1) n (word (2 ^ w) M f) =
            splitRaw (w * lc) fuel h (word (2 ^ w) (lc * h) f) ++
            splitRaw (w * lc) fuel (n - h) (word (2 ^ w) (M - lc * h) (fun r => f (lc * h + r))) := by
          conv_lhs => unfold splitRaw
          simp only [h0, h1, ↓reduceIte]; rw [hL_eq, hR_eq]
        have hlen : (splitRaw (w * lc) (fuel + 1) n (word (2 ^ w) M f)).length = n := by
          rw [hsp, List.length_append, hLl, hRl]; dsimp [h]; omega
        refine ⟨hlen, fun ch hch => ?_⟩
        simp only [hsp]
        by_cases hch_l : ch < h
        · rw [List.getElem_append_left (by rw [hLl]; exact hch_l)]
          exact hLg ch hch_l
        · rw [List.getElem_append_right (by rw [hLl]; omega)]
          have hsub : ch - (splitRaw (w * lc) fuel h (word (2 ^ w) (lc * h) f)).length = ch - h := by rw [hLl]
          simp only [hsub]
          rw [hRg (ch - h) (by dsimp [h]; omega)]
          exact word_congr fun u _ => by
            congr 1; have : lc * h + lc * (ch - h) = lc * ch := by rw [← mul_add, Nat.add_sub_cancel' (by omega)]
            omega

theorem sumSmallLanes_spec (w : ℕ) : ∀ (k sBase : ℕ) (f : ℕ → ℕ),
    (∀ t < k, f t < 2 ^ w) →
    (sumSmallLanes w sBase k (word (2 ^ w) k f)).1 = ∑ t ∈ range k, f t ∧
    (sumSmallLanes w sBase k (word (2 ^ w) k f)).2 = ∑ t ∈ range k, (sBase + t) * f t := by
  intro k; induction k with
  | zero => intro sBase f _; simp [sumSmallLanes]
  | succ k ih =>
    intro sBase f hf
    unfold sumSmallLanes; dsimp only
    have hv : word (2 ^ w) (k + 1) f &&& (((1 : ℕ) <<< w) - 1) = f 0 := by
      have h := word_mod_lanes (w := w) (M := k + 1) (k := 1) (by omega) f hf
      simp only [mul_one, word, range_one, sum_singleton, pow_zero, mul_one] at h; exact h
    have hr : word (2 ^ w) (k + 1) f >>> w = word (2 ^ w) k (fun t => f (1 + t)) := by
      have h := word_div_lanes (w := w) (M := k + 1) (k := 1) (by omega) f hf
      simpa only [mul_one, Nat.add_sub_cancel] using h
    rw [hv, hr]
    obtain ⟨h1, h2⟩ := ih (sBase + 1) (fun t => f (1 + t)) (fun t ht => hf _ (by omega))
    constructor
    · rw [h1, Finset.sum_range_succ']; simp [Nat.add_comm]
    · rw [h2, Finset.sum_range_succ']; simp only [add_zero]
      rw [Nat.add_comm]; congr 1
      refine Finset.sum_congr rfl fun t _ => by ring_nf

theorem countQ_zero_below {q sh k a i : ℕ} (hi : i < k * origQ sh) :
    countQ q BCUT (MicroGrid.binQ sh) k a i = 0 := by
  unfold countQ; apply Finset.sum_eq_zero; intro t _
  rw [ite_eq_right]; rintro ⟨hidx, _⟩
  have hge : k * origQ sh ≤ tindex (MicroGrid.binQ sh) t := by
    unfold tindex
    have h1 : ∀ idx : Fin k, origQ sh ≤ MicroGrid.binQ sh (aval (t idx)) := fun idx => by
      have hb := MicroGrid.bin0_ge_first0 (aval_ge29 (t idx)) (aval_le (t idx))
      unfold origQ MicroGrid.binQ
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (le_trans (by decide : baseOrigin ≤ MicroGrid.first0) hb)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun idx _ => h1 idx)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using hsum
  omega

theorem countQ1_zero_above {q sh a i : ℕ} (hsh : sh ≤ 3) (hi : origQ sh + totalLenQ sh ≤ i) :
    countQ q BCUT (MicroGrid.binQ sh) 1 a i = 0 := by
  unfold countQ; apply Finset.sum_eq_zero; intro t _
  rw [ite_eq_right]; rintro ⟨hidx, _⟩
  have hle : MicroGrid.bin0 (aval (t 0)) ≤ MicroGrid.last0 :=
    MicroGrid.bin0_le_last0 (aval_le (t 0))
  have hbq : MicroGrid.binQ sh (aval (t 0)) < origQ sh + totalLenQ sh := by
    unfold MicroGrid.binQ origQ totalLenQ rowLenQ baseOrigin NROW
    rw [Nat.shiftRight_eq_div_pow]
    have hlast : MicroGrid.last0 = 9423758 := rfl
    rw [hlast] at hle
    interval_cases sh <;> omega
  have ht : tindex (MicroGrid.binQ sh) t = MicroGrid.binQ sh (aval (t 0)) := by
    simp [tindex]
  omega

theorem summarizeLevel1_spec {q a sh w : ℕ} (hsh : sh ≤ 3) (hw : 16 ≤ w) (st0 : ℕ)
    (hbd : ∀ s < totalLenQ sh, countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s) < 2 ^ w) :
    let H1 := word (2 ^ w) (totalLenQ sh) (fun s => countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s))
    let ls := summarizeLevel st0 1 sh w H1
    ls.cbL = ∑ s ∈ range (totalLenQ sh), countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s) ∧
    ∀ m, jloQ sh - 1 ≤ m →
      (∑ i ∈ range (m + 1), countQ q BCUT (MicroGrid.binQ sh) 1 a i) = ls.cbL ∧
      (∑ i ∈ range (m + 1), i * countQ q BCUT (MicroGrid.binQ sh) 1 a i) = ls.w0L := by
  intro H1 ls
  have htl_le : totalLenQ sh ≤ 12071936 := by
    unfold totalLenQ rowLenQ NROW; interval_cases sh <;> decide
  have hsw := sumAndWeighted4W_word hw htl_le (fun s => countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + s)) hbd
  have hls_eq : ls.cbL = (sumAndWeighted4W w (totalLenQ sh) H1).1 ∧
      ls.w0L = origQ sh * (sumAndWeighted4W w (totalLenQ sh) H1).1 + (sumAndWeighted4W w (totalLenQ sh) H1).2 := by
    simp [ls, summarizeLevel]
  refine ⟨hls_eq.1.trans hsw.1, fun m hm => ?_⟩
  have hfit : origQ sh + totalLenQ sh ≤ m + 1 := by
    have : origQ sh + totalLenQ sh ≤ jloQ sh := by
      unfold origQ totalLenQ rowLenQ jloQ jlo0Const baseOrigin NROW; interval_cases sh <;> decide
    omega
  constructor
  · rw [show m + 1 = (origQ sh + totalLenQ sh) + (m + 1 - (origQ sh + totalLenQ sh)) by omega,
      Finset.sum_range_add, Finset.sum_range_add]
    have hz1 : ∑ i ∈ range (origQ sh), countQ q BCUT (MicroGrid.binQ sh) 1 a i = 0 :=
      Finset.sum_eq_zero fun i hi => countQ_zero_below (by simpa using mem_range.mp hi)
    have hz2 : ∑ j ∈ range (m + 1 - (origQ sh + totalLenQ sh)),
        countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + totalLenQ sh + j) = 0 :=
      Finset.sum_eq_zero fun j _ => countQ1_zero_above hsh (by omega)
    rw [hz1, hz2, zero_add, add_zero, hls_eq.1, hsw.1]
  · rw [show m + 1 = (origQ sh + totalLenQ sh) + (m + 1 - (origQ sh + totalLenQ sh)) by omega,
      Finset.sum_range_add, Finset.sum_range_add]
    have hz1 : ∑ i ∈ range (origQ sh), i * countQ q BCUT (MicroGrid.binQ sh) 1 a i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [countQ_zero_below (by simpa using mem_range.mp hi), mul_zero]
    have hz2 : ∑ j ∈ range (m + 1 - (origQ sh + totalLenQ sh)),
        (origQ sh + totalLenQ sh + j) * countQ q BCUT (MicroGrid.binQ sh) 1 a (origQ sh + totalLenQ sh + j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [countQ1_zero_above hsh (by omega), mul_zero]
    rw [hz1, hz2, zero_add, add_zero, hls_eq.2, hsw.1, hsw.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring


end
end Stream
end EvenEightA524
