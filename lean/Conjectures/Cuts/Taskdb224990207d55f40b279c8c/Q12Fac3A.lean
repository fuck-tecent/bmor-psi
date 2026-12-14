import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac0Inputs
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Grid

namespace Even4AP.Q12Fac3A
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.PackedPower PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.NodeMoments PrimePowerAP.AtomTuples PrimePowerAP.MomentWords PrimePowerAP.FastConvolution
open Even4AP.Q12Mesh Even4AP.Q12BlocksB Even4AP.Q12Fac0A

noncomputable def spPoly : ℕ[X] := hPoly 0 + hPoly 3
noncomputable def snPoly : ℕ[X] := hPoly 1 + hPoly 2

private theorem coeffPair (P Q : ℕ[X]) (i : ℕ) :
    (P+Q).coeff i = P.coeff i + Q.coeff i := by rw [coeff_add]

private theorem histCoeff (c i : ℕ) (hi : i < N12) : (hPoly c).coeff i = h12 c i := by
  rw [hPoly, coeff_sum_range_C_X, if_pos hi]

theorem spPoly_deg (j : ℕ) (hj : N12 ≤ j) : spPoly.coeff j = 0 :=
  (coeffPair (hPoly 0) (hPoly 3) j).trans (congrArg₂ Nat.add (hPoly_deg 0 j hj) (hPoly_deg 3 j hj))

private theorem spPoly_at (j : ℕ) (hj : j < N12) : spPoly.coeff j = h12 0 j + h12 3 j :=
  (coeffPair (hPoly 0) (hPoly 3) j).trans (congrArg₂ Nat.add (histCoeff 0 j hj) (histCoeff 3 j hj))

theorem spPoly_fits9 (j : ℕ) (hj : j < N12) : spPoly.coeff j < 512 := by
  have h := spPoly_at j hj
  have h1 := hist12_fits 0 (by decide) j hj
  have h2 := hist12_fits 3 (by decide) j hj
  omega

theorem snPoly_deg (j : ℕ) (hj : N12 ≤ j) : snPoly.coeff j = 0 :=
  (coeffPair (hPoly 1) (hPoly 2) j).trans (congrArg₂ Nat.add (hPoly_deg 1 j hj) (hPoly_deg 2 j hj))

private theorem snPoly_at (j : ℕ) (hj : j < N12) : snPoly.coeff j = h12 1 j + h12 2 j :=
  (coeffPair (hPoly 1) (hPoly 2) j).trans (congrArg₂ Nat.add (histCoeff 1 j hj) (histCoeff 2 j hj))

theorem snPoly_fits9 (j : ℕ) (hj : j < N12) : snPoly.coeff j < 512 := by
  have h := snPoly_at j hj
  have h1 := hist12_fits 1 (by decide) j hj
  have h2 := hist12_fits 2 (by decide) j hj
  omega

noncomputable def fZ (k : ℕ) : ℤ[X] :=
  (spPoly.map (Nat.castRingHom ℤ) - snPoly.map (Nat.castRingHom ℤ)) ^ k

private theorem signedCoeff (P Q : ℕ[X]) (i : ℕ) :
    ((P.map (Nat.castRingHom ℤ) - Q.map (Nat.castRingHom ℤ)) ^ 1).coeff i =
      (P.coeff i : ℤ) - (Q.coeff i : ℤ) := by
  simp only [pow_one, coeff_sub, coeff_map] <;> rfl

private theorem fZ_one_coeff (j : ℕ) : (fZ 1).coeff j = (spPoly.coeff j : ℤ) - (snPoly.coeff j : ℤ) :=
  signedCoeff spPoly snPoly j

private theorem signedSucc (P : ℤ[X]) (k : ℕ) : P^(k+1) = P^k * P^1 := by rw [pow_succ, pow_one]

private theorem fZB_eq (B k : ℕ) (hk : 1 ≤ k) :
    ((atomPolyB B 0 + atomPolyB B 3).map (Nat.castRingHom ℤ) - (atomPolyB B 1 + atomPolyB B 2).map (Nat.castRingHom ℤ)) ^ k =
      ∑ c ∈ range 4, C (sign12 3 c) * (convPolyB B k c).map (Nat.castRingHom ℤ) := by
  have hsgn_mul (a b : ℕ) (ha : a < 4) (hb : b < 4) :
      sign12 3 (a ^^^ b) = sign12 3 a * sign12 3 b := by
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl | rfl <;> decide
  have hbaseZ : (atomPolyB B 0 + atomPolyB B 3).map (Nat.castRingHom ℤ) - (atomPolyB B 1 + atomPolyB B 2).map (Nat.castRingHom ℤ) =
      ∑ c ∈ range 4, C (sign12 3 c) * (atomPolyB B c).map (Nat.castRingHom ℤ) := by
    have hs : ∑ c ∈ range 4, C (sign12 3 c) * (atomPolyB B c).map (Nat.castRingHom ℤ) =
        C (sign12 3 0) * (atomPolyB B 0).map (Nat.castRingHom ℤ) + C (sign12 3 1) * (atomPolyB B 1).map (Nat.castRingHom ℤ) +
        C (sign12 3 2) * (atomPolyB B 2).map (Nat.castRingHom ℤ) + C (sign12 3 3) * (atomPolyB B 3).map (Nat.castRingHom ℤ) := by
      simp [Finset.sum_range_succ]
    rw [hs, Polynomial.map_add, Polynomial.map_add]
    have h0 : sign12 3 0 = 1 := by decide
    have h1 : sign12 3 1 = -1 := by decide
    have h2 : sign12 3 2 = -1 := by decide
    have h3 : sign12 3 3 = 1 := by decide
    rw [h0, h1, h2, h3]; simp <;> ring
  have hwAtom : ∑ c ∈ range 4, C (sign12 3 c) * (atomPolyB B c).map (Nat.castRingHom ℤ) =
      ∑ a : Atom B, C (sign12 3 (cls12 (AtomTuples.value a))) * (X ^ bin12 (AtomTuples.value a) : ℤ[X]) := by
    trans ∑ c ∈ range 4, ∑ a : Atom B, if cls12 (AtomTuples.value a) = c then C (sign12 3 c) * (X ^ bin12 (AtomTuples.value a) : ℤ[X]) else 0
    · apply sum_congr rfl; intro c _
      rw [atomPolyB, Polynomial.map_sum, Finset.mul_sum]
      apply sum_congr rfl; intro a _
      by_cases h : cls12 (AtomTuples.value a) = c <;> simp [h]
    · rw [Finset.sum_comm]
      apply sum_congr rfl; intro a _
      rw [sum_ite_eq (range 4) (cls12 (AtomTuples.value a)) (fun c => C (sign12 3 c) * (X ^ bin12 (AtomTuples.value a) : ℤ[X])),
        if_pos (mem_range.mpr ((cls12_ok (m := AtomTuples.value a) a.prop.2).1))]
  have hprod (t : Tuple B k) :
      sign12 3 (cls12 (product t)) = ∏ i, sign12 3 (cls12 (AtomTuples.value (t i))) := by
    have aux (s : Finset (Fin k)) :
        (∏ i ∈ s, AtomTuples.value (t i)).Coprime LogShort.wheel ∧
        sign12 3 (cls12 (∏ i ∈ s, AtomTuples.value (t i))) = ∏ i ∈ s, sign12 3 (cls12 (AtomTuples.value (t i))) := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact ⟨by decide, by decide⟩
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        refine ⟨(t i).prop.2.mul_left ih.1, ?_⟩
        rw [cls12_mul (m1 := AtomTuples.value (t i)) (t i).prop.2 ih.1,
          hsgn_mul _ _ (cls12_ok (m := AtomTuples.value (t i)) (t i).prop.2).1 (cls12_ok ih.1).1, ih.2]
    exact (aux univ).2
  have hwTuple : ∑ c ∈ range 4, C (sign12 3 c) * (convPolyB B k c).map (Nat.castRingHom ℤ) =
      ∑ t : Tuple B k, C (sign12 3 (cls12 (product t))) * (X ^ index bin12 t : ℤ[X]) := by
    trans ∑ c ∈ range 4, ∑ t : Tuple B k, if cls12 (product t) = c then C (sign12 3 c) * (X ^ index bin12 t : ℤ[X]) else 0
    · apply sum_congr rfl; intro c hc
      rw [convPolyB, Polynomial.map_sum, Finset.mul_sum]
      apply sum_congr rfl; intro t _
      have hcop : (product t).Coprime LogShort.wheel := by
        unfold product
        exact Finset.prod_induction (fun i => AtomTuples.value (t i)) (fun n => n.Coprime LogShort.wheel)
          (fun _ _ ha hb => ha.mul_left hb) (by decide) (fun i _ => (t i).prop.2)
      obtain ⟨ht, hra⟩ := cls12_ok hcop
      have hiff : Nat.mod (product t) 12 = res12 c ↔ cls12 (product t) = c := by
        rw [← hra]; exact ⟨res12_inj ht (mem_range.mp hc), congrArg res12⟩
      by_cases h : cls12 (product t) = c <;> simp [hiff, h]
    · rw [Finset.sum_comm]
      apply sum_congr rfl; intro t _
      have hcop : (product t).Coprime LogShort.wheel := by
        unfold product
        exact Finset.prod_induction (fun i => AtomTuples.value (t i)) (fun n => n.Coprime LogShort.wheel)
          (fun _ _ ha hb => ha.mul_left hb) (by decide) (fun i _ => (t i).prop.2)
      rw [sum_ite_eq (range 4) (cls12 (product t)) (fun c => C (sign12 3 c) * (X ^ index bin12 t : ℤ[X])),
        if_pos (mem_range.mpr (cls12_ok hcop).1)]
  rw [hbaseZ, hwAtom, Fintype.sum_pow, hwTuple]
  apply sum_congr rfl; intro t _
  rw [Finset.prod_mul_distrib, ← map_prod, ← hprod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem fZ_eq (k : ℕ) (hk : 1 ≤ k) :
    fZ k = ∑ c ∈ range 4, C (sign12 3 c) * (convPoly12 k c).map (Nat.castRingHom ℤ) := by
  have p := congrArg₂ (fun u v : ℕ[X] => u + v) (hPoly_eq 0 (by decide)) (hPoly_eq 3 (by decide))
  have n := congrArg₂ (fun u v : ℕ[X] => u + v) (hPoly_eq 1 (by decide)) (hPoly_eq 2 (by decide))
  have eqn := congrArg₂ (fun u v : ℕ[X] => (u.map (Nat.castRingHom ℤ) - v.map (Nat.castRingHom ℤ)) ^ k) p n
  exact eqn.trans (fZB_eq HistTile.bound k hk)

private def signedBank (len st p0 p1 n0 n1 : ℕ) : ℕ :=
  strict (spread 21 8 10 (cut 8 len st p0) 21) fun a0 =>
  strict (spread 21 8 10 (cut 8 len st p1) 21) fun a1 =>
  strict (spread 21 8 10 (cut 8 len st n0) 21) fun b0 =>
  strict (spread 21 8 10 (cut 8 len st n1) 21) fun b1 =>
  strict (ones 10 len * 512) fun o => ((a0+a1)+o)-(b0+b1)

private theorem signedBank_eq {len st N : ℕ} (hl : len ≤ 2^21) (hN : st+len ≤ N)
    (p q u v : ℕ → ℕ) (p0 p1 n0 n1 : ℕ)
    (hp : Fits 8 N p) (hq : Fits 8 N q) (hu : Fits 8 N u) (hv : Fits 8 N v)
    (ep : p0 = packed 8 N p) (eqn : p1 = packed 8 N q)
    (eu : n0 = packed 8 N u) (ev : n1 = packed 8 N v) :
    signedBank len st p0 p1 n0 n1 = packed 10 len
      (fun j => p (st+j) + q (st+j) + 512 - (u (st+j) + v (st+j))) := by
  have one (f : ℕ → ℕ) (x : ℕ) (hf : Fits 8 N f) (ex : x = packed 8 N f) :
      spread 21 8 10 (cut 8 len st x) 21 = packed 10 len (fun j => f (st+j)) := by
    rw [ex, cut_eq f hf hN]
    exact spreadPad_eq (by decide) (by decide) hl _ (fun j hj => hf _ (by omega))
  rw [signedBank, strict_eq, strict_eq, strict_eq, strict_eq, strict_eq,
    one p p0 hp ep, one q p1 hq eqn, one u n0 hu eu, one v n1 hv ev,
    constant_eq 10 len 512 (by decide), pack_add, pack_add, pack_add]
  apply pack_sub
  intro j hj
  have h := hu (st+j) (by omega)
  have h' := hv (st+j) (by omega)
  omega

private noncomputable def b1_10_word (r : ℕ) : ℕ :=
  signedBank (chunkLen 1 r) (r*M21) c0.val c3.val c1.val c2.val

private noncomputable def b1_10_expr : ℕ :=
  packChunksM M21 10 ((List.range 9).map b1_10_word)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R0 : {v : ℕ // v = b1_10_word 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R1 : {v : ℕ // v = b1_10_word 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R2 : {v : ℕ // v = b1_10_word 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R3 : {v : ℕ // v = b1_10_word 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R4 : {v : ℕ // v = b1_10_word 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R5 : {v : ℕ // v = b1_10_word 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R6 : {v : ℕ // v = b1_10_word 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R7 : {v : ℕ // v = b1_10_word 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10R8 : {v : ℕ // v = b1_10_word 8} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedBase10 : {v : List ℕ // v = (List.range 9).map b1_10_word} :=
  ⟨[signedBase10R0.val, signedBase10R1.val, signedBase10R2.val, signedBase10R3.val, signedBase10R4.val, signedBase10R5.val, signedBase10R6.val, signedBase10R7.val, signedBase10R8.val], (congrArg₂ List.cons signedBase10R0.property (congrArg₂ List.cons signedBase10R1.property (congrArg₂ List.cons signedBase10R2.property (congrArg₂ List.cons signedBase10R3.property (congrArg₂ List.cons signedBase10R4.property (congrArg₂ List.cons signedBase10R5.property (congrArg₂ List.cons signedBase10R6.property (congrArg₂ List.cons signedBase10R7.property (congrArg₂ List.cons signedBase10R8.property ((rfl : ([] : List ℕ) = [])))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase10Joined : {v : ℕ // v = packChunksM M21 10 signedBase10.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def b1_10 : {v : ℕ // v = b1_10_expr} :=
  ⟨signedBase10Joined.val, signedBase10Joined.property.trans (congrArg (packChunksM M21 10) signedBase10.property)⟩

noncomputable def b1f (j : ℕ) : ℕ := if j < N12 then spPoly.coeff j + 512 - snPoly.coeff j else 0

theorem b1f_fits10 : Fits 10 N12 b1f := fun j hj => by
  have ha := spPoly_fits9 j hj; have hb := snPoly_fits9 j hj; dsimp [b1f]; rw [if_pos hj]; omega

theorem b1f_sub_eq (j : ℕ) (hj : j < N12) : (b1f j : ℤ) - 512 = (fZ 1).coeff j := by
  have hb := snPoly_fits9 j hj
  rw [fZ_one_coeff, b1f, if_pos hj]
  change ((spPoly.coeff j + 512 - snPoly.coeff j : ℕ) : ℤ) - 512 =
    (spPoly.coeff j : ℤ) - (snPoly.coeff j : ℤ)
  omega

theorem b1_10_eq : ∀ r < 9, getChunkM M21 10 r b1_10.val = packed 10 (chunkLen 1 r) (fun j => b1f (r * M21 + j)) := by
  intro r hr
  have hlen : ∀ r' < 9, r' * M21 + chunkLen 1 r' ≤ N12 := fun r' hr' => by
    have hs : r' * M21 ≤ N12 := by change r' * 2097152 ≤ 17786016; omega
    change r' * M21 + min M21 (N12 - r' * M21) ≤ N12
    omega
  have hch (s : ℕ) (hs : s < 9) : b1_10_word s =
      packed 10 (chunkLen 1 s) (fun j => b1f (s*M21+j)) := by
    refine (signedBank_eq (min_le_left _ _) (hlen s hs) (h12 0) (h12 3) (h12 1) (h12 2)
      c0.val c3.val c1.val c2.val (hist12_fits 0 (by decide)) (hist12_fits 3 (by decide))
      (hist12_fits 1 (by decide)) (hist12_fits 2 (by decide)) c0_eq c3_eq c1_eq c2_eq).trans ?_
    apply pack_congr
    intro j hj
    have h : s*M21+j < N12 :=
      (Nat.add_lt_add_left (show j < chunkLen 1 s from hj) _).trans_le (hlen s hs)
    exact ((congrArg₂ (fun x y : ℕ => x+512-y) (spPoly_at _ h) (snPoly_at _ h)).symm).trans (if_pos h).symm
  refine (congrArg (getChunkM M21 10 r) b1_10.property).trans ?_
  exact bank_get M21 10 9 b1_10_word (chunkLen 1) (fun s j => b1f (s*M21+j))
    (fun _ _ => min_le_left _ _) (fun s hs j hj => b1f_fits10 _ ((Nat.add_lt_add_left (show j < chunkLen 1 s from hj) _).trans_le (hlen s hs))) hch hr

structure SignedLayer (k : ℕ) where
  packed18 : ℕ
  fp : ℕ → ℕ
  fn : ℕ → ℕ
  hp : ∀ i < len12 k, fp i < 131072
  hn : ∀ i < len12 k, fn i ≤ 131072
  disj : ∀ i < len12 k, fp i = 0 ∨ fn i = 0
  diff : ∀ i < len12 k, (fp i : ℤ) - (fn i : ℤ) = (fZ k).coeff i
  eq : ∀ r < nC k, getChunkM M21 18 r packed18 = packed 18 (chunkLen k r) (fun j => fp (r * M21 + j) + 131072 - fn (r * M21 + j))
  fits24 : Fits 24 (len12 k) (fun i => fp i + 131072 - fn i)

private def widenSigned (len x : ℕ) : ℕ :=
  strict x fun ch => strict (spread 21 10 18 ch 21) fun s =>
    strict (ones 18 len * (131072 - 512)) fun o => s + o

private theorem widenSigned_eq {len x : ℕ} (hl : len ≤ 2^21) (f : ℕ → ℕ)
    (hf : Fits 10 len f) (he : x = packed 10 len f) :
    widenSigned len x = packed 18 len (fun i => f i + (131072-512)) := by
  rw [widenSigned, strict_eq, strict_eq, strict_eq, he,
    spreadPad_eq (by decide) (by decide) hl f hf,
    constant_eq 18 len _ (by decide), pack_add]

private noncomputable def b1_word (r : ℕ) : ℕ :=
  widenSigned (chunkLen 1 r) (getChunkM M21 10 r b1_10.val)

private noncomputable def b1_expr : ℕ :=
  packChunksM M21 18 ((List.range 9).map b1_word)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R0 : {v : ℕ // v = b1_word 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R1 : {v : ℕ // v = b1_word 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R2 : {v : ℕ // v = b1_word 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R3 : {v : ℕ // v = b1_word 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R4 : {v : ℕ // v = b1_word 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R5 : {v : ℕ // v = b1_word 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R6 : {v : ℕ // v = b1_word 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R7 : {v : ℕ // v = b1_word 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18R8 : {v : ℕ // v = b1_word 8} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedBase18 : {v : List ℕ // v = (List.range 9).map b1_word} :=
  ⟨[signedBase18R0.val, signedBase18R1.val, signedBase18R2.val, signedBase18R3.val, signedBase18R4.val, signedBase18R5.val, signedBase18R6.val, signedBase18R7.val, signedBase18R8.val], (congrArg₂ List.cons signedBase18R0.property (congrArg₂ List.cons signedBase18R1.property (congrArg₂ List.cons signedBase18R2.property (congrArg₂ List.cons signedBase18R3.property (congrArg₂ List.cons signedBase18R4.property (congrArg₂ List.cons signedBase18R5.property (congrArg₂ List.cons signedBase18R6.property (congrArg₂ List.cons signedBase18R7.property (congrArg₂ List.cons signedBase18R8.property ((rfl : ([] : List ℕ) = [])))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedBase18Joined : {v : ℕ // v = packChunksM M21 18 signedBase18.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def b1_pk : {v : ℕ // v = b1_expr} :=
  ⟨signedBase18Joined.val, signedBase18Joined.property.trans (congrArg (packChunksM M21 18) signedBase18.property)⟩

noncomputable def b1 : SignedLayer 1 := by
  let fp := fun i => if snPoly.coeff i ≤ spPoly.coeff i then spPoly.coeff i - snPoly.coeff i else 0
  let fn := fun i => if spPoly.coeff i < snPoly.coeff i then snPoly.coeff i - spPoly.coeff i else 0
  have hp_lt : ∀ i < len12 1, fp i < 131072 := fun i hi => by
    change i < N12 at hi; have h1 := spPoly_fits9 i hi; dsimp [fp]; split_ifs <;> omega
  have hn_le : ∀ i < len12 1, fn i ≤ 131072 := fun i hi => by
    change i < N12 at hi; have h1 := snPoly_fits9 i hi; dsimp [fn]; split_ifs <;> omega
  have hdisj : ∀ i < len12 1, fp i = 0 ∨ fn i = 0 := fun i _ => by dsimp [fp, fn]; split_ifs <;> omega
  have hdiff : ∀ i < len12 1, (fp i : ℤ) - (fn i : ℤ) = (fZ 1).coeff i := fun i _ => by
    rw [fZ_one_coeff]
    change (fp i : ℤ) - (fn i : ℤ) = (spPoly.coeff i : ℤ) - (snPoly.coeff i : ℤ)
    dsimp only [fp,fn]; split_ifs <;> omega
  have hf24 : Fits 24 (len12 1) (fun i => fp i + 131072 - fn i) := fun i hi => by
    change fp i + 131072 - fn i < 2^24
    have := hp_lt i hi; omega
  have hlen : ∀ r' < 9, r' * M21 + chunkLen 1 r' ≤ N12 := fun r' hr' => by
    have hs : r' * M21 ≤ N12 := by change r' * 2097152 ≤ 17786016; omega
    change r' * M21 + min M21 (N12 - r' * M21) ≤ N12
    omega
  have hch (s : ℕ) (hs : s < 9) : b1_word s =
      packed 18 (chunkLen 1 s) (fun j => fp (s*M21+j)+131072-fn (s*M21+j)) := by
    refine (widenSigned_eq (min_le_left _ _) (fun j => b1f (s*M21+j))
      (fun j hj => b1f_fits10 _ ((Nat.add_lt_add_left (show j < chunkLen 1 s from hj) _).trans_le (hlen s hs))) (b1_10_eq s hs)).trans ?_
    apply pack_congr; intro j hj
    have hjN : s*M21+j < N12 :=
      (Nat.add_lt_add_left (show j < chunkLen 1 s from hj) _).trans_le (hlen s hs)
    have hp := spPoly_fits9 _ hjN
    have hn := snPoly_fits9 _ hjN
    simp only [b1f, if_pos hjN, fp, fn]
    split_ifs <;> omega
  have heq : ∀ r < nC 1, getChunkM M21 18 r b1_pk.val =
      packed 18 (chunkLen 1 r) (fun j => fp (r*M21+j)+131072-fn (r*M21+j)) := by
    intro r hr
    refine (congrArg (getChunkM M21 18 r) b1_pk.property).trans ?_
    refine bank_get M21 18 9 b1_word (chunkLen 1) _ (fun _ _ => min_le_left _ _) ?_ hch hr
    intro s hs j hj
    have h : s*M21+j < N12 :=
      (Nat.add_lt_add_left (show j < chunkLen 1 s from hj) _).trans_le (hlen s hs)
    have hp := hp_lt (s*M21+j) h
    change fp (s*M21+j)+131072-fn (s*M21+j) < 2^18
    omega
  exact ⟨b1_pk.val, fp, fn, hp_lt, hn_le, hdisj, hdiff, heq, hf24⟩

def checkedBias18_56Chunk (len p64 n64 : ℕ) : ℕ :=
  strict (trim 64 len p64) fun p =>
  strict (trim 64 len n64) fun n =>
  strict (ones 64 len) fun o =>
  strict ((p + o * ((1 <<< 56) + 131072)) - n) fun z =>
  if (z &&& (o * ((1 <<< 64) - (1 <<< 18)))) == (o * (1 <<< 56)) then
    1 + compact 21 64 18 (z &&& (o * 262143))
  else 0

theorem checkedBias18_56Chunk_eq {len : ℕ} (hn : len ≤ M21) (fp fn : ℕ → ℕ)
    (hp : ∀ i < len, fp i < 2 ^ 56) (hn56 : ∀ i < len, fn i < 2 ^ 56)
    {p64 n64 : ℕ} (hp64 : p64 = packed 64 len fp) (hn64 : n64 = packed 64 len fn)
    (hok : checkedBias18_56Chunk len p64 n64 ≠ 0) :
    (∀ i < len, fn i ≤ fp i + 131072 ∧ fp i + 131072 - fn i < 2 ^ 18) ∧
    checkedBias18_56Chunk len p64 n64 - 1 = packed 18 len (fun i => fp i + 131072 - fn i) := by
  have hfp64 : Fits 64 len fp := fun i hi => (hp i hi).trans (by decide)
  have hfn64 : Fits 64 len fn := fun i hi => (hn56 i hi).trans (by decide)
  simp only [checkedBias18_56Chunk, strict_eq] at hok ⊢
  rw [hp64, hn64, trim_packed le_rfl fp hfp64, trim_packed le_rfl fn hfn64] at hok ⊢
  let shift := 2 ^ 56 + 131072
  let zf := fun i => fp i + shift - fn i
  have zf64 : Fits 64 len zf := fun i hi => by have := hp i hi; have := hn56 i hi; dsimp [zf, shift]; omega
  have o_eq := ones_eq 64 len (by decide)
  have sh_eq : ones 64 len * ((1 <<< 56) + 131072) = packed 64 len (fun _ => shift) := by
    rw [o_eq, pack_scale]; apply pack_congr; intro _ _; change 1 * ((1 <<< 56) + 131072) = shift; decide
  have z_sub : ∀ i < len, fn i ≤ fp i + shift := fun i hi => by have := hn56 i hi; dsimp [shift]; omega
  have hz_eq : (packed 64 len fp + ones 64 len * ((1 <<< 56) + 131072)) - packed 64 len fn = packed 64 len zf := by
    rw [sh_eq, pack_add, pack_sub _ _ _ _ z_sub]
  rw [hz_eq] at hok ⊢
  split_ifs at hok ⊢ with hmask
  · have h_hi : ∀ i < len, (zf i &&& ((1 <<< 64) - (1 <<< 18))) = 2 ^ 56 := by
      have hiF : Fits 64 len (fun _ => ((1 <<< 64) - (1 <<< 18))) := fun _ _ => (by decide : ((1 <<< 64) - (1 <<< 18)) < 2 ^ 64)
      have h0 := beq_iff_eq.mp hmask
      rw [o_eq, pack_scale, pack_scale] at h0; simp only [one_mul] at h0
      rw [word_and (by decide) _ _ zf64 hiF] at h0
      intro i hi; have e := congrArg (lane 64 i) h0
      rw [lane_word _ _ _ (fun j hj => Nat.and_le_left.trans_lt (zf64 j hj)) hi,
        lane_word _ _ (fun _ => 1 <<< 56) (fun _ _ => (by decide : (1 <<< 56) < 2 ^ 64)) hi] at e
      exact e
    have bound (i : ℕ) (hi : i < len) : fn i ≤ fp i + 131072 ∧ fp i + 131072 - fn i < 2 ^ 18 := by
      have hk := h_hi i hi; have zlt : zf i < 2 ^ 64 := zf64 i hi
      have hq := congrArg (fun n : ℕ => n / 2^18) hk
      change (zf i &&& ((1 <<< 64)-(1 <<< 18)))/2^18 = 2^56/2^18 at hq
      rw [Nat.and_div_two_pow, show ((1 <<< 64)-(1 <<< 18))/2^18 = 2^46-1 by decide,
        Nat.and_two_pow_sub_one_of_lt_two_pow (by omega : zf i / 2^18 < 2^46)] at hq
      have hlt2 : 2 ^ 56 ≤ zf i ∧ zf i < 2 ^ 56 + 2 ^ 18 := by omega
      dsimp [zf, shift] at hlt2; omega
    refine ⟨bound, ?_⟩
    rw [Nat.add_sub_cancel_left]
    have fmask : Fits 64 len (fun _ => 262143) := fun _ _ => (by decide : (262143 : ℕ) < 2 ^ 64)
    have hextr : packed 64 len zf &&& (ones 64 len * 262143) = packed 64 len (fun i => fp i + 131072 - fn i) := by
      rw [o_eq, pack_scale, word_and (by decide) _ _ zf64 fmask]; apply pack_congr; intro i hi
      obtain ⟨_, h2⟩ := bound i hi
      have hz : zf i = 2 ^ 56 + (fp i + 131072 - fn i) := by dsimp [zf, shift]; omega
      rw [hz, show (262143 : ℕ) = 2 ^ 18 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, show (2 ^ 56 : ℕ) = 2 ^ 18 * 2 ^ 38 by decide, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    rw [hextr]
    exact compactPad_eq (by decide) (by decide) hn _ (fun i hi => (bound i hi).2)
  · exact absurd rfl hok

private theorem ite_app {α β : Type} (c : Prop) [Decidable c] (f : α → β) (a b : α) :
    (if c then f a else f b) = f (if c then a else b) := by
  split_ifs <;> rfl

private noncomputable def stepSignedExprFor (xB : ℕ) (k wA xA : ℕ) : ℕ :=
  let nOut := nC (k + 1)
  let cA : ℕ := if wA = 10 then 512 else 131072
  let cAB : ℕ := cA * 512
  strict (mask64 M21) fun mask =>
  forceList (spreadChunks wA k xA) fun as =>
  forceList (if wA = 10 then as else spreadChunks 10 1 xB) fun bs =>
  forceList ((List.range (nC k)).map fun i => chunkLen k i) fun uAL =>
  forceList ((List.range 9).map fun j => chunkLen 1 j) fun uBL =>
  forceList ((List.range 9).map fun j => ones 64 (chunkLen 1 j)) fun uBR =>
  foldPairs64M M21 mask Nat.mul as bs (fun ab =>
    foldPairs64M M21 mask mulOnes64 uAL bs (fun ub =>
      let kTail := fun (au : List ℕ) =>
        foldPairs64M M21 mask mulOnes64 uAL uBR (fun uu =>
          collectChunksM M21 18 (fun m =>
            strict (ab.getD m 0 + cAB * uu.getD m 0) fun pos =>
            strict (cA * ub.getD m 0 + 512 * au.getD m 0) fun neg =>
            checkedBias18_56Chunk (chunkLen (k + 1) m) pos neg) nOut 0 [])
          (allPairs (nC k) 9 nOut) (List.replicate nOut 0)
      if wA = 10 then kTail ub
      else foldPairs64M M21 mask mulOnes64 uBL as kTail (allPairs 9 (nC k) nOut) (List.replicate nOut 0))
      (allPairs (nC k) 9 nOut) (List.replicate nOut 0))
    (if wA = 10 then symPairs (nC k) nOut else allPairs (nC k) 9 nOut) (List.replicate nOut 0)

noncomputable def stepSignedExpr (k wA xA : ℕ) : ℕ := stepSignedExprFor b1_10.val k wA xA

private noncomputable def coeffPoly (n : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ j ∈ range n, C (f j) * X ^ j

private theorem coeffPoly_coeff (n : ℕ) (f : ℕ → ℕ) (t : ℕ) :
    (coeffPoly n f).coeff t = if t < n then f t else 0 := by
  unfold coeffPoly
  rw [coeff_sum_range_C_X]

private theorem signedProductCoeff (P Q U V : ℕ[X]) (c d : ℕ) (S T : ℤ[X]) (t : ℕ)
    (hS : ∀ a ≤ t, (P.coeff a : ℤ) - c * (U.coeff a : ℤ) = S.coeff a)
    (hT : ∀ b, (Q.coeff b : ℤ) - d * (V.coeff b : ℤ) = T.coeff b) :
    (((P*Q).coeff t + (c*d)*(U*V).coeff t : ℕ) : ℤ) -
      ((c*(U*Q).coeff t + d*(P*V).coeff t : ℕ) : ℤ) = (S*T).coeff t := by
  simp only [coeff_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hab' : a+b=t := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  change (P.coeff a : ℤ) * Q.coeff b + _ - _ = S.coeff a * T.coeff b
  linear_combination ((Q.coeff b : ℤ) - d * (V.coeff b : ℤ)) * hS a (by omega) + S.coeff a * hT b

private theorem decodeSigned (M L n v : ℕ) (hM : 0 < M) (hm21 : M ≤ M21) (hLn : L ≤ n*M)
    (part rawPos rawNeg pos neg : ℕ → ℕ) (hp : ∀ m, part m = min M (L-m*M))
    (hpos : ∀ t, pos t < 2^56) (hneg : ∀ t, neg t < 2^56)
    (hbpos : ∀ m < n, rawPos m = packed 64 M (fun t => pos (m*M+t)))
    (hbneg : ∀ m < n, rawNeg m = packed 64 M (fun t => neg (m*M+t)))
    (hr : v = collectChunksM M 18 (fun m => checkedBias18_56Chunk (part m) (rawPos m) (rawNeg m)) n 0 [])
    (hn : v ≠ 0) :
    (∀ i < L, neg i ≤ pos i+131072 ∧ pos i+131072-neg i < 2^18) ∧
    ∀ r < n, getChunkM M 18 r (v-1) = packed 18 (part r) (fun t => pos (r*M+t)+131072-neg (r*M+t)) := by
  let cell m := checkedBias18_56Chunk (part m) (rawPos m) (rawNeg m)
  have hne : collectChunksM M 18 cell n 0 [] ≠ 0 := hr ▸ hn
  have hpart (m : ℕ) : part m ≤ M := (hp m).symm ▸ min_le_left _ _
  have hc (m : ℕ) (hm : m < n) :
      (∀ t < part m, neg (m*M+t) ≤ pos (m*M+t)+131072 ∧ pos (m*M+t)+131072-neg (m*M+t)<2^18) ∧
      cell m-1 = packed 18 (part m) (fun t => pos (m*M+t)+131072-neg (m*M+t)) := by
    have teq (f raw : ℕ → ℕ) (hf : ∀ i, f i < 2^56) (hb : raw m = packed 64 M (fun t => f (m*M+t))) :
        trim 64 (part m) (raw m) = trim 64 (part m) (packed 64 (part m) (fun t => f (m*M+t))) := by
      have hfit : Fits 64 (part m) (fun t => f (m*M+t)) := fun _ _ => (hf _).trans (by decide)
      rw [hb, trim_packed (hpart m) _ hfit, trim_packed le_rfl _ hfit]
    have hh (l a b c d : ℕ) (h1 : trim 64 l a = trim 64 l b) (h2 : trim 64 l c = trim 64 l d) :
        checkedBias18_56Chunk l a c = checkedBias18_56Chunk l b d := by
      unfold checkedBias18_56Chunk
      simp only [strict_eq, h1, h2]
    have he := hh _ _ _ _ _ (teq pos rawPos hpos (hbpos m hm)) (teq neg rawNeg hneg (hbneg m hm))
    change cell m = _ at he
    have hnon := collectChunksM_nz M 18 cell n 0 [] hne m (Nat.zero_le _) (by omega)
    rw [he] at hnon ⊢
    exact checkedBias18_56Chunk_eq ((hpart m).trans hm21) _ _ (fun _ _ => hpos _) (fun _ _ => hneg _) rfl rfl hnon
  constructor
  · intro i hi
    have hq := (Nat.div_lt_iff_lt_mul hM).mpr (hi.trans_le hLn)
    have hs : (i/M)*M + Nat.mod i M = i := Nat.div_add_mod' i M
    have hj : Nat.mod i M < part (i/M) := by
      rw [hp]
      exact lt_min (Nat.mod_lt i hM) (Nat.lt_sub_iff_add_lt'.mpr (hs.trans_lt hi))
    have h := (hc (i/M) hq).1 (Nat.mod i M) hj
    rwa [hs] at h
  · intro r hr'
    refine (congrArg (fun w => getChunkM M 18 r (w-1)) hr).trans ?_
    exact collect_get_packed M 18 n cell part _ hne (fun m hm => ⟨fun t ht => ((hc m hm).1 t ht).2, (hc m hm).2⟩)
      (fun m _ => hpart m) hr'

private theorem signedProductBucket (k wA xA xB : ℕ) (APoly BPoly UAPoly UBPoly : ℕ[X])
    (hsym : wA=10 → k=1) (hlenK : len12 k ≤ nC k * M21)
    (hAB : wA=10 → APoly=BPoly) (hUAB : wA=10 → UAPoly=UBPoly)
    (hAdeg : ∀ t, len12 k ≤ t → APoly.coeff t = 0) (hBdeg : ∀ t, N12 ≤ t → BPoly.coeff t = 0)
    (hUBdeg : ∀ t, N12 ≤ t → UBPoly.coeff t = 0)
    (hUAc : ∀ t, UAPoly.coeff t = if t<len12 k then 1 else 0)
    (hUBc : ∀ t, UBPoly.coeff t = if t<N12 then 1 else 0)
    (hAB53 : ∀ t, (APoly*BPoly).coeff t < 2^53) (hUB35 : ∀ t, (UAPoly*BPoly).coeff t < 2^35)
    (hAU43 : ∀ t, (UBPoly*APoly).coeff t < 2^43) (hUU25 : ∀ t, (UAPoly*UBPoly).coeff t < 2^25)
    (hA_eq : ∀ r<nC k, (spreadChunks wA k xA).getD r 0 = packed 64 M21 (truncPolyChunkM M21 APoly.coeff r (chunkLen k r)).coeff)
    (hB_eq : ∀ r<9, (spreadChunks 10 1 xB).getD r 0 = packed 64 M21 (truncPolyChunkM M21 BPoly.coeff r (chunkLen 1 r)).coeff) :
    ∀ m < nC (k + 1), (convPairs64M M21 (mask64 M21) (nC (k + 1)) (if wA = 10 then symPairs (nC k) (nC (k + 1)) else allPairs (nC k) 9 (nC (k + 1))) Nat.mul (spreadChunks wA k xA) (if wA = 10 then spreadChunks wA k xA else spreadChunks 10 1 xB)).getD m 0 =
      packed 64 M21 (fun t => (APoly * BPoly).coeff (m * M21 + t)) := by
  intro m hm; split_ifs with hw10
  · have hk1 := hsym hw10; subst hk1
    have hAB_eq := hAB hw10
    have hBB64 : ∀ t, (APoly * APoly).coeff t < 2 ^ 64 := fun t => by rw [← hAB_eq] at hAB53; exact (hAB53 t).trans (by decide)
    have hs := symPairs_conv_eq (nC 1) (nC 2) (len12 1) APoly hlenK hAdeg hBB64 (spreadChunks wA 1 xA) hA_eq m hm
    rw [hs]; apply pack_congr; intro t _; rw [← hAB_eq]
  · exact allPairs_conv_eq (nC k) 9 (nC (k + 1)) (len12 k) N12 APoly BPoly hlenK (by decide) hAdeg hBdeg (fun t => (hAB53 t).trans (by decide)) _ _ hA_eq hB_eq m hm

private theorem signedLeftBucket (k wA xA xB : ℕ) (APoly BPoly UAPoly UBPoly : ℕ[X])
    (hsym : wA=10 → k=1) (hlenK : len12 k ≤ nC k * M21)
    (hAB : wA=10 → APoly=BPoly) (hUAB : wA=10 → UAPoly=UBPoly)
    (hAdeg : ∀ t, len12 k ≤ t → APoly.coeff t = 0) (hBdeg : ∀ t, N12 ≤ t → BPoly.coeff t = 0)
    (hUBdeg : ∀ t, N12 ≤ t → UBPoly.coeff t = 0)
    (hUAc : ∀ t, UAPoly.coeff t = if t<len12 k then 1 else 0)
    (hUBc : ∀ t, UBPoly.coeff t = if t<N12 then 1 else 0)
    (hAB53 : ∀ t, (APoly*BPoly).coeff t < 2^53) (hUB35 : ∀ t, (UAPoly*BPoly).coeff t < 2^35)
    (hAU43 : ∀ t, (UBPoly*APoly).coeff t < 2^43) (hUU25 : ∀ t, (UAPoly*UBPoly).coeff t < 2^25)
    (hA_eq : ∀ r<nC k, (spreadChunks wA k xA).getD r 0 = packed 64 M21 (truncPolyChunkM M21 APoly.coeff r (chunkLen k r)).coeff)
    (hB_eq : ∀ r<9, (spreadChunks 10 1 xB).getD r 0 = packed 64 M21 (truncPolyChunkM M21 BPoly.coeff r (chunkLen 1 r)).coeff) :
    ∀ m < nC (k + 1), (convPairs64M M21 (mask64 M21) (nC (k + 1)) (allPairs (nC k) 9 (nC (k + 1))) mulOnes64 ((List.range (nC k)).map fun i => chunkLen k i) (if wA = 10 then spreadChunks wA k xA else spreadChunks 10 1 xB)).getD m 0 =
      packed 64 M21 (fun t => (UAPoly * BPoly).coeff (m * M21 + t)) := by
  intro m hm; split_ifs with hw10
  · have hk1 := hsym hw10; subst hk1
    have hAB_eq := hAB hw10
    rw [← hAB_eq]
    exact convOnesL_eq (nC 1) (nC 1) (nC 2) 1 (len12 1) APoly hlenK hlenK hAdeg UAPoly hUAc (fun t => by rw [hAB_eq]; exact (hUB35 t).trans (by decide)) _ hA_eq m hm
  · exact convOnesL_eq (nC k) 9 (nC (k + 1)) k N12 BPoly hlenK (by decide) hBdeg UAPoly hUAc (fun t => (hUB35 t).trans (by decide)) _ hB_eq m hm

private theorem signedRightBucket (k wA xA xB : ℕ) (APoly BPoly UAPoly UBPoly : ℕ[X])
    (hsym : wA=10 → k=1) (hlenK : len12 k ≤ nC k * M21)
    (hAB : wA=10 → APoly=BPoly) (hUAB : wA=10 → UAPoly=UBPoly)
    (hAdeg : ∀ t, len12 k ≤ t → APoly.coeff t = 0) (hBdeg : ∀ t, N12 ≤ t → BPoly.coeff t = 0)
    (hUBdeg : ∀ t, N12 ≤ t → UBPoly.coeff t = 0)
    (hUAc : ∀ t, UAPoly.coeff t = if t<len12 k then 1 else 0)
    (hUBc : ∀ t, UBPoly.coeff t = if t<N12 then 1 else 0)
    (hAB53 : ∀ t, (APoly*BPoly).coeff t < 2^53) (hUB35 : ∀ t, (UAPoly*BPoly).coeff t < 2^35)
    (hAU43 : ∀ t, (UBPoly*APoly).coeff t < 2^43) (hUU25 : ∀ t, (UAPoly*UBPoly).coeff t < 2^25)
    (hA_eq : ∀ r<nC k, (spreadChunks wA k xA).getD r 0 = packed 64 M21 (truncPolyChunkM M21 APoly.coeff r (chunkLen k r)).coeff)
    (hB_eq : ∀ r<9, (spreadChunks 10 1 xB).getD r 0 = packed 64 M21 (truncPolyChunkM M21 BPoly.coeff r (chunkLen 1 r)).coeff) :
    ∀ m < nC (k + 1), (if wA = 10 then convPairs64M M21 (mask64 M21) (nC (k + 1)) (allPairs (nC k) 9 (nC (k + 1))) mulOnes64 ((List.range (nC k)).map fun i => chunkLen k i) (spreadChunks wA k xA) else convPairs64M M21 (mask64 M21) (nC (k + 1)) (allPairs 9 (nC k) (nC (k + 1))) mulOnes64 ((List.range 9).map fun j => chunkLen 1 j) (spreadChunks wA k xA)).getD m 0 =
      packed 64 M21 (fun t => (UBPoly * APoly).coeff (m * M21 + t)) := by
  intro m hm; split_ifs with hw10
  · have hk1 := hsym hw10; subst hk1
    have hUA_eq := hUAB hw10
    have h1 := convOnesL_eq (nC 1) 9 (nC 2) 1 (len12 1) APoly hlenK hlenK hAdeg UAPoly hUAc (fun t => by rw [hUA_eq]; exact (hAU43 t).trans (by decide)) _ hA_eq m hm
    rwa [hUA_eq] at h1
  · exact convOnesL_eq 9 (nC k) (nC (k + 1)) 1 (len12 k) APoly (by decide) hlenK hAdeg UBPoly hUBc (fun t => (hAU43 t).trans (by decide)) _ hA_eq m hm

private theorem onesTruncated (M L n : ℕ) (part : ℕ → ℕ) (hp : ∀ j, part j = min M (L-j*M)) (U : ℕ[X])
    (hU : ∀ t, U.coeff t = if t<L then 1 else 0) (j : ℕ) (hj : j<n) :
    ((List.range n).map fun j => ones 64 (part j)).getD j 0 =
      packed 64 M (truncPolyChunkM M U.coeff j (min M (L-j*M))).coeff := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
  rw [ones_eq 64 _ (by decide)]
  have hlen : part j ≤ M := (hp j).symm ▸ min_le_left _ _
  refine (packed_eq_chunkM M hlen (fun _ => 1)).trans ?_
  apply pack_congr; intro t _
  rw [truncPolyChunkM_coeff, ← hp]
  by_cases ht : t < part j
  · have hlim : part j ≤ L-j*M := (hp j).symm ▸ min_le_right _ _
    rw [if_pos ht, if_pos ht, hU, if_pos (by omega)]
  · rw [if_neg ht, if_neg ht]

private theorem signedOnesBucket (k wA xA xB : ℕ) (APoly BPoly UAPoly UBPoly : ℕ[X])
    (hsym : wA=10 → k=1) (hlenK : len12 k ≤ nC k * M21)
    (hAB : wA=10 → APoly=BPoly) (hUAB : wA=10 → UAPoly=UBPoly)
    (hAdeg : ∀ t, len12 k ≤ t → APoly.coeff t = 0) (hBdeg : ∀ t, N12 ≤ t → BPoly.coeff t = 0)
    (hUBdeg : ∀ t, N12 ≤ t → UBPoly.coeff t = 0)
    (hUAc : ∀ t, UAPoly.coeff t = if t<len12 k then 1 else 0)
    (hUBc : ∀ t, UBPoly.coeff t = if t<N12 then 1 else 0)
    (hAB53 : ∀ t, (APoly*BPoly).coeff t < 2^53) (hUB35 : ∀ t, (UAPoly*BPoly).coeff t < 2^35)
    (hAU43 : ∀ t, (UBPoly*APoly).coeff t < 2^43) (hUU25 : ∀ t, (UAPoly*UBPoly).coeff t < 2^25)
    (hA_eq : ∀ r<nC k, (spreadChunks wA k xA).getD r 0 = packed 64 M21 (truncPolyChunkM M21 APoly.coeff r (chunkLen k r)).coeff)
    (hB_eq : ∀ r<9, (spreadChunks 10 1 xB).getD r 0 = packed 64 M21 (truncPolyChunkM M21 BPoly.coeff r (chunkLen 1 r)).coeff) :
    ∀ m < nC (k + 1), (convPairs64M M21 (mask64 M21) (nC (k + 1)) (allPairs (nC k) 9 (nC (k + 1))) mulOnes64 ((List.range (nC k)).map fun i => chunkLen k i) ((List.range 9).map fun j => ones 64 (chunkLen 1 j))).getD m 0 =
      packed 64 M21 (fun t => (UAPoly * UBPoly).coeff (m * M21 + t)) := by
  intro m hm
  refine convOnesL_eq (nC k) 9 (nC (k + 1)) k N12 UBPoly hlenK (by decide) hUBdeg UAPoly hUAc (fun t => (hUU25 t).trans (by decide)) _ ?_ m hm
  exact onesTruncated M21 N12 9 (chunkLen 1) (fun _ => rfl) UBPoly hUBc

private theorem signedArithmetic (k c : ℕ) (A B U V : ℕ[X]) (f g : ℕ → ℕ)
    (S T W : ℤ[X]) (hnext : W=S*T) (hfirst : k=1 → S=T)
    (hstep : len12 (k+1) ≤ len12 k ∨ k=1)
    (hA : ∀ i, A.coeff i = if i<len12 k then f i else 0)
    (hB : ∀ i, B.coeff i = if i<N12 then g i else 0)
    (hU : ∀ i, U.coeff i = if i<len12 k then 1 else 0)
    (hV : ∀ i, V.coeff i = if i<N12 then 1 else 0)
    (hS : ∀ i<len12 k, (f i : ℤ)-c = S.coeff i) (hT : ∀ i<N12, (g i : ℤ)-512 = T.coeff i)
    (hTdeg : ∀ i, N12 ≤ i → T.coeff i=0) (t : ℕ) (ht : t<len12 (k+1)) :
    (((A*B).coeff t + (c*512)*(U*V).coeff t : ℕ) : ℤ) - ((c*(U*B).coeff t+512*(V*A).coeff t : ℕ) : ℤ) =
      W.coeff t := by
  rw [hnext,mul_comm V A]
  apply signedProductCoeff
  · intro a ha
    rw [hA,hU]
    by_cases hx : a<len12 k
    · simpa only [if_pos hx,Nat.cast_one,mul_one] using hS a hx
    · rcases hstep with hle | hk
      · omega
      · rw [hfirst hk]
        have hn : N12 ≤ a := by subst k; change ¬ a<N12 at hx; omega
        simp only [if_neg hx, Nat.cast_zero, mul_zero, sub_zero, hTdeg a hn]
  · intro a
    rw [hB,hV]
    by_cases hx : a<N12
    · simpa only [if_pos hx,Nat.cast_one,mul_one,Nat.cast_ofNat] using hT a hx
    · simp only [if_neg hx,Nat.cast_zero,mul_zero,sub_zero,hTdeg a (Nat.le_of_not_gt hx)]

private noncomputable def signedLayerOf (k x : ℕ) (POSP NEGP : ℕ → ℕ)
    (hbd_all : ∀ i<len12 k, NEGP i ≤ POSP i+131072 ∧ POSP i+131072-NEGP i < 2^18)
    (hdiffZ : ∀ i<len12 k, (POSP i : ℤ) - (NEGP i : ℤ) = (fZ k).coeff i)
    (hpacked : ∀ r<nC k, getChunkM M21 18 r x =
      packed 18 (chunkLen k r) (fun t => POSP (r*M21+t)+131072-NEGP (r*M21+t))) : SignedLayer k := by
  let fp := fun i => if NEGP i ≤ POSP i then POSP i - NEGP i else 0
  let fn := fun i => if POSP i < NEGP i then NEGP i - POSP i else 0
  have hp_lt : ∀ i < len12 k, fp i < 131072 := fun i hi => by have := (hbd_all i hi).2; dsimp [fp]; split_ifs <;> omega
  have hn_le : ∀ i < len12 k, fn i ≤ 131072 := fun i hi => by have := (hbd_all i hi).1; dsimp [fn]; split_ifs <;> omega
  have hdisj : ∀ i < len12 k, fp i = 0 ∨ fn i = 0 := fun i _ => by dsimp [fp, fn]; split_ifs <;> omega
  have hdiff : ∀ i < len12 k, (fp i : ℤ) - (fn i : ℤ) = (fZ k).coeff i := fun i hi => by
    have hm := hdiffZ i hi; dsimp [fp, fn]; split_ifs <;> omega
  have hf24 : Fits 24 (len12 k) (fun i => fp i + 131072 - fn i) := fun i hi => by
    change fp i + 131072 - fn i < 2^24
    have := hp_lt i hi; omega
  have heq_out : ∀ r < nC k, getChunkM M21 18 r (x) = packed 18 (chunkLen k r) (fun j => fp (r * M21 + j) + 131072 - fn (r * M21 + j)) := fun r hr => by
    refine (hpacked r hr).trans ?_
    apply pack_congr; intro j hj; dsimp [fp, fn]; split_ifs <;> omega
  exact ⟨x, fp, fn, hp_lt, hn_le, hdisj, hdiff, heq_out, hf24⟩

private noncomputable def stepSignedCore (xB : ℕ) (g : ℕ → ℕ)
    (gfit : Fits 10 N12 g)
    (gp : ∀ r<9, getChunkM M21 10 r xB = packed 10 (chunkLen 1 r) (fun j => g (r*M21+j)))
    (gz : ∀ i<N12, (g i : ℤ) - 512 = (fZ 1).coeff i)
    (gdeg : ∀ i, N12 ≤ i → (fZ 1).coeff i=0)
    (k wA cA : ℕ) (hw : 0 < wA) (hw64 : wA ≤ 64) (hlenK : len12 k ≤ nC k * M21)
    (hlenK1 : len12 (k + 1) ≤ nC (k + 1) * M21)
    (fA : ℕ → ℕ) (hfA : Fits wA (len12 k) fA) (hfA18 : ∀ i < len12 k, fA i < 2 ^ 18)
    (APoly BPoly UAPoly UBPoly : ℕ[X])
    (hAc : ∀ j, APoly.coeff j = if j<len12 k then fA j else 0)
    (hBc : ∀ j, BPoly.coeff j = if j<N12 then g j else 0)
    (hUAc : ∀ j, UAPoly.coeff j = if j<len12 k then 1 else 0)
    (hUBc : ∀ j, UBPoly.coeff j = if j<N12 then 1 else 0)
    (hOne : k=1 → UAPoly=UBPoly)
    (hcA : cA = if wA = 10 then 512 else 131072) (hsym : wA = 10 → k = 1)
    (hfZ_A : ∀ i < len12 k, (fA i : ℤ) - cA = (fZ k).coeff i)
    (xA : ℕ) (heq : ∀ r < nC k, getChunkM M21 wA r xA = packed wA (chunkLen k r) (fun j => fA (r * M21 + j)))
    (hstep : len12 (k + 1) ≤ len12 k ∨ k = 1)
    (res : {v : ℕ // v = stepSignedExprFor xB k wA xA}) (ok : (res.val != 0) = true) : SignedLayer (k + 1) := by
  have hAdeg : ∀ t, len12 k ≤ t → APoly.coeff t = 0 := fun t ht => by rw [hAc, if_neg (by omega)]
  have hBdeg : ∀ t, N12 ≤ t → BPoly.coeff t = 0 := fun t ht => by rw [hBc, if_neg (by omega)]
  have hUAdeg : ∀ t, len12 k ≤ t → UAPoly.coeff t = 0 := fun t ht => by rw [hUAc, if_neg (by omega)]
  have hUBdeg : ∀ t, N12 ≤ t → UBPoly.coeff t = 0 := fun t ht => by rw [hUBc, if_neg (by omega)]
  have hB10 : ∀ j, BPoly.coeff j ≤ 2 ^ 10 := fun j => by rw [hBc]; split_ifs with hj; exact (gfit j hj).le; exact Nat.zero_le _
  have hUB1 : ∀ j, UBPoly.coeff j ≤ 1 := fun j => by rw [hUBc]; split_ifs <;> decide
  have hA18 : ∀ j, APoly.coeff j ≤ 2 ^ 18 := fun j => by rw [hAc]; split_ifs with hj; exact (hfA18 j hj).le; exact Nat.zero_le _
  have hUA1 : ∀ j, UAPoly.coeff j ≤ 1 := fun j => by rw [hUAc]; split_ifs <;> decide
  have hBe1 : BPoly.eval 1 ≤ 2 ^ 10 * N12 := eval_one_le_of_coeff_le N12 (2 ^ 10) BPoly hBdeg (fun j _ => hB10 j)
  have hUBe1 : UBPoly.eval 1 ≤ N12 := (eval_one_le_of_coeff_le N12 1 UBPoly hUBdeg (fun j _ => hUB1 j)).trans_eq (one_mul N12)
  have hcA_le : cA ≤ 131072 := by rw [hcA]; split_ifs <;> decide
  have hAB53 : ∀ t, (APoly * BPoly).coeff t < 2 ^ 53 := fun t =>
    ((product_coeff_global_le APoly BPoly hA18 t).trans (Nat.mul_le_mul_left _ hBe1)).trans_lt (by decide : 2 ^ 18 * (2 ^ 10 * N12) < 2 ^ 53)
  have hUB35 : ∀ t, (UAPoly * BPoly).coeff t < 2 ^ 35 := fun t =>
    ((product_coeff_global_le UAPoly BPoly hUA1 t).trans (Nat.mul_le_mul_left _ hBe1)).trans_lt (by decide : 1 * (2 ^ 10 * N12) < 2 ^ 35)
  have hAU43 : ∀ t, (UBPoly * APoly).coeff t < 2 ^ 43 := fun t => by
    rw [mul_comm]
    exact ((product_coeff_global_le APoly UBPoly hA18 t).trans (Nat.mul_le_mul_left _ hUBe1)).trans_lt (by decide : 2 ^ 18 * N12 < 2 ^ 43)
  have hUU25 : ∀ t, (UAPoly * UBPoly).coeff t < 2 ^ 25 := fun t =>
    ((product_coeff_global_le UAPoly UBPoly hUA1 t).trans (Nat.mul_le_mul_left _ hUBe1)).trans_lt (by decide : 1 * N12 < 2 ^ 25)
  have hA_eq : ∀ r < nC k, (spreadChunks wA k xA).getD r 0 = packed 64 M21 (truncPolyChunkM M21 APoly.coeff r (chunkLen k r)).coeff := by
    intro r hr; rw [spreadChunks_eq wA k hw hw64 _ hfA xA heq r hr]
    exact congrArg (fun c : ℕ → ℕ => packed 64 M21 (truncPolyChunkM M21 c r (chunkLen k r)).coeff)
      (funext hAc).symm
  have hB_eq : ∀ j < 9, (spreadChunks 10 1 xB).getD j 0 = packed 64 M21 (truncPolyChunkM M21 BPoly.coeff j (chunkLen 1 j)).coeff := by
    intro j hj; rw [spreadChunks_eq 10 1 (by decide) (by decide) _ gfit xB gp j hj]
    exact congrArg (fun c : ℕ → ℕ => packed 64 M21 (truncPolyChunkM M21 c j (chunkLen 1 j)).coeff)
      (funext hBc).symm
  have hAB (hw10 : wA=10) : APoly=BPoly := by
    have hk := hsym hw10
    subst k
    apply Polynomial.ext
    intro j
    rw [hAc,hBc]
    change (if j<N12 then fA j else 0) = (if j<N12 then g j else 0)
    split_ifs with hj
    · have hA := hfZ_A j hj
      have hB := gz j hj
      rw [hcA, if_pos hw10] at hA
      omega
    · rfl
  have hUAB (hw10 : wA=10) : UAPoly=UBPoly := hOne (hsym hw10)
  have hAB_buck := signedProductBucket k wA xA xB APoly BPoly UAPoly UBPoly
    hsym hlenK hAB hUAB hAdeg hBdeg hUBdeg hUAc hUBc hAB53 hUB35 hAU43 hUU25 hA_eq hB_eq
  have hUB_buck := signedLeftBucket k wA xA xB APoly BPoly UAPoly UBPoly
    hsym hlenK hAB hUAB hAdeg hBdeg hUBdeg hUAc hUBc hAB53 hUB35 hAU43 hUU25 hA_eq hB_eq
  have hAU_buck := signedRightBucket k wA xA xB APoly BPoly UAPoly UBPoly
    hsym hlenK hAB hUAB hAdeg hBdeg hUBdeg hUAc hUBc hAB53 hUB35 hAU43 hUU25 hA_eq hB_eq
  have hUU_buck := signedOnesBucket k wA xA xB APoly BPoly UAPoly UBPoly
    hsym hlenK hAB hUAB hAdeg hBdeg hUBdeg hUAc hUBc hAB53 hUB35 hAU43 hUU25 hA_eq hB_eq
  let POSP : ℕ → ℕ := fun t => (APoly * BPoly).coeff t + (cA * 512) * (UAPoly * UBPoly).coeff t
  let NEGP : ℕ → ℕ := fun t => cA * (UAPoly * BPoly).coeff t + 512 * (UBPoly * APoly).coeff t
  have hPOS56 : ∀ t, POSP t < 2 ^ 56 := fun t => by
    have h := Nat.add_le_add (hAB53 t).le (Nat.mul_le_mul (Nat.mul_le_mul_right 512 hcA_le) (hUU25 t).le)
    exact h.trans_lt (by decide)
  have hNEG56 : ∀ t, NEGP t < 2 ^ 56 := fun t => by
    have h := Nat.add_le_add (Nat.mul_le_mul hcA_le (hUB35 t).le) (Nat.mul_le_mul_left 512 (hAU43 t).le)
    exact h.trans_lt (by decide)
  have hdiffZ : ∀ t < len12 (k+1), (POSP t : ℤ) - (NEGP t : ℤ) = (fZ (k+1)).coeff t :=
    signedArithmetic k cA APoly BPoly UAPoly UBPoly fA g (fZ k) (fZ 1) (fZ (k+1))
      (signedSucc _ k) (fun h => congrArg fZ h) hstep hAc hBc hUAc hUBc hfZ_A gz gdeg
  let xs := spreadChunks wA k xA
  let ys := if wA = 10 then xs else spreadChunks 10 1 xB
  let count := nC (k+1)
  let us := (List.range (nC k)).map fun i => chunkLen k i
  let vs := (List.range 9).map fun j => chunkLen 1 j
  let os := (List.range 9).map fun j => ones 64 (chunkLen 1 j)
  let ab := convPairs64M M21 (mask64 M21) count (if wA=10 then symPairs (nC k) count else allPairs (nC k) 9 count) Nat.mul xs ys
  let ub := convPairs64M M21 (mask64 M21) count (allPairs (nC k) 9 count) mulOnes64 us ys
  let au := if wA=10 then convPairs64M M21 (mask64 M21) count (allPairs (nC k) 9 count) mulOnes64 us xs else convPairs64M M21 (mask64 M21) count (allPairs 9 (nC k) count) mulOnes64 vs xs
  let uu := convPairs64M M21 (mask64 M21) count (allPairs (nC k) 9 count) mulOnes64 us os
  let z := fun m => checkedBias18_56Chunk (chunkLen (k+1) m)
    (ab.getD m 0 + (cA*512) * uu.getD m 0) (cA * ub.getD m 0 + 512 * au.getD m 0)
  have hexpr : stepSignedExprFor xB k wA xA = collectChunksM M21 18 z count 0 [] := by
    dsimp only [stepSignedExprFor, z, ab, ub, au, uu, xs, ys, count, us, vs, os]
    simp only [strict_eq, forceList_eq, foldPairs64M_eq]
    rw [hcA]
    split_ifs <;> rfl
  have out := decodeSigned M21 (len12 (k+1)) count res.val (by decide) le_rfl hlenK1
    (chunkLen (k+1)) (fun m => ab.getD m 0 + cA*512*uu.getD m 0)
    (fun m => cA*ub.getD m 0+512*au.getD m 0) POSP NEGP (fun _ => rfl) hPOS56 hNEG56
    (fun m hm => by dsimp only [ab, uu, xs, ys, count, us, os]; rw [hAB_buck m hm, hUU_buck m hm, scale_pack, pack_add])
    (fun m hm => by dsimp only [ub, au, xs, ys, count, us, vs]; rw [hUB_buck m hm, hAU_buck m hm, scale_pack, scale_pack, pack_add])
    (res.property.trans hexpr) (bne_iff_ne.mp ok)
  exact signedLayerOf (k+1) (res.val-1) POSP NEGP out.1 hdiffZ out.2

noncomputable def stepSigned (k wA cA : ℕ) (hw : 0 < wA) (hw64 : wA ≤ 64) (hlenK : len12 k ≤ nC k * M21)
    (hlenK1 : len12 (k + 1) ≤ nC (k + 1) * M21)
    (fA : ℕ → ℕ) (hfA : Fits wA (len12 k) fA) (hfA18 : ∀ i < len12 k, fA i < 2 ^ 18)
    (hcA : cA = if wA = 10 then 512 else 131072) (hsym : wA = 10 → k = 1)
    (hfZ_A : ∀ i < len12 k, (fA i : ℤ) - cA = (fZ k).coeff i)
    (xA : ℕ) (heq : ∀ r < nC k, getChunkM M21 wA r xA = packed wA (chunkLen k r) (fun j => fA (r * M21 + j)))
    (hstep : len12 (k + 1) ≤ len12 k ∨ k = 1)
    (res : {v : ℕ // v = stepSignedExpr k wA xA}) (ok : (res.val != 0) = true) : SignedLayer (k + 1) :=
  stepSignedCore b1_10.val b1f b1f_fits10 b1_10_eq b1f_sub_eq (fun i hi => by
    rw [fZ_one_coeff, spPoly_deg i hi, snPoly_deg i hi]
    norm_num) k wA cA hw hw64 hlenK hlenK1 fA hfA hfA18
    (coeffPoly (len12 k) fA) (coeffPoly N12 b1f) (coeffPoly (len12 k) (fun _ => 1)) (coeffPoly N12 (fun _ => 1))
    (coeffPoly_coeff _ fA) (coeffPoly_coeff N12 b1f) (coeffPoly_coeff _ (fun _ => 1)) (coeffPoly_coeff N12 (fun _ => 1))
    (fun h => congrArg (fun n => coeffPoly n (fun _ => 1)) (congrArg len12 h))
    hcA hsym hfZ_A xA heq hstep res ok

private abbrev SignedGetter := List (ℕ × ℕ × Bool) → (ℕ → ℕ → ℕ) → List ℕ → List ℕ → ℕ

private def signedDiag (M mask m : ℕ) : SignedGetter := fun ps mulFn as bs =>
  (ps.map fun e => (if e.2.2 then 2 else 1) *
    ((if m=e.1+e.2.1 then (mulFn (as.getD e.1 0) (bs.getD e.2.1 0) &&& mask) else 0) +
      (if m=e.1+e.2.1+1 then (mulFn (as.getD e.1 0) (bs.getD e.2.1 0) >>> (64*M)) else 0))).sum

private theorem signedDiag_eq (M mask n m : ℕ) (hm : m<n) :
    signedDiag M mask m = (fun ps mulFn as bs => (convPairs64M M mask n ps mulFn as bs).getD m 0) := by
  funext ps f as bs
  rw [convPairs64M, foldl_stepPairM_getD M mask f as bs ps _ m (by simpa using hm)]
  have h : (List.replicate n 0).getD m 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, hm]
  rw [h, Nat.zero_add]
  rfl

private def signedCellWithUnit (k w m : ℕ) (as bs : List ℕ) (g : SignedGetter) (unit : ℕ) : ℕ :=
  let n := nC (k+1)
  let c := if w=10 then 512 else 131072
  let p := allPairs (nC k) 9 n
  let us := (List.range (nC k)).map fun i => chunkLen k i
  let vs := (List.range 9).map fun i => chunkLen 1 i
  strict (g (if w=10 then symPairs (nC k) n else p) Nat.mul as bs) fun ab =>
  strict (g p mulOnes64 us bs) fun ub =>
  strict (if w=10 then ub else g (allPairs 9 (nC k) n) mulOnes64 vs as) fun au =>
  strict unit fun uu =>
    checkedBias18_56Chunk (chunkLen (k+1) m) (ab+c*512*uu) (c*ub+512*au)

private def signedCell (k w m : ℕ) (as bs : List ℕ) (g : SignedGetter) : ℕ :=
  signedCellWithUnit k w m as bs g (g (allPairs (nC k) 9 (nC (k+1))) mulOnes64
    ((List.range (nC k)).map fun i => chunkLen k i) ((List.range 9).map fun i => ones 64 (chunkLen 1 i)))

noncomputable def signedCheckedBucket (k w m : ℕ) (as bs : List ℕ) : ℕ :=
  signedCellWithUnit k w m as bs (signedDiag M21 (mask64 M21) m) (Even4AP.Q12UnitWords.unitValue k m).val

def signedOldUB (k m : ℕ) (bs : List ℕ) : ℕ :=
  signedDiag M21 (mask64 M21) m (allPairs (nC k) 9 (nC (k+1))) mulOnes64
    ((List.range (nC k)).map fun i => chunkLen k i) bs

def signedOldAU (k m : ℕ) (as : List ℕ) : ℕ :=
  signedDiag M21 (mask64 M21) m (allPairs 9 (nC k) (nC (k+1))) mulOnes64
    ((List.range 9).map fun i => chunkLen 1 i) as

def originalNegative (k m : ℕ) (as bs : List ℕ) : ℕ :=
  131072 * signedOldUB k m bs + 512 * signedOldAU k m as

noncomputable def afterNegative (k m neg : ℕ) (as bs : List ℕ) : ℕ :=
  strict (signedDiag M21 (mask64 M21) m (allPairs (nC k) 9 (nC (k+1))) Nat.mul as bs) fun ab =>
  strict (Even4AP.Q12UnitWords.unitValue k m).val fun uu =>
    checkedBias18_56Chunk (chunkLen (k+1) m) (ab+131072*512*uu) neg

theorem afterNegative_eq (k m neg : ℕ) (as bs : List ℕ)
    (h : neg=originalNegative k m as bs) :
    afterNegative k m neg as bs = signedCheckedBucket k 18 m as bs := by
  subst neg
  simp only [afterNegative, signedCheckedBucket, signedCellWithUnit, originalNegative, signedOldUB,
    signedOldAU, strict_eq, show ¬ (18:ℕ)=10 by decide, ite_false]

private theorem signedCheckedBucket_eq (k w m : ℕ) (as bs : List ℕ) :
    signedCheckedBucket k w m as bs = signedCell k w m as bs (signedDiag M21 (mask64 M21) m) :=
  congrArg (signedCellWithUnit k w m as bs (signedDiag M21 (mask64 M21) m)) (Even4AP.Q12UnitWords.unitValue k m).property

theorem stepSignedCached (k w x : ℕ) (as bs vals : List ℕ) (ha : as = spreadChunks w k x)
    (hb : bs = if w=10 then as else spreadChunks 10 1 b1_10.val)
    (hv : vals = (List.range (nC (k+1))).map (fun m => signedCheckedBucket k w m as bs)) :
    collectChunksM M21 18 (fun m => vals.getD m 0) (nC (k+1)) 0 [] = stepSignedExpr k w x := by
  let raw m := signedCell k w m as bs
    (fun ps f a b => (convPairs64M M21 (mask64 M21) (nC (k+1)) ps f a b).getD m 0)
  have hstep : stepSignedExpr k w x = collectChunksM M21 18 raw (nC (k+1)) 0 [] := by
    subst bs
    subst as
    dsimp only [stepSignedExpr, stepSignedExprFor, raw, signedCell, signedCellWithUnit]
    simp only [strict_eq, forceList_eq, foldPairs64M_eq]
    split_ifs <;> rfl
  rw [hstep]
  apply collect_congr
  intro m _ hi
  have hm : m<nC (k+1) := by omega
  rw [hv, mapped_getD _ _ _ hm]
  exact (signedCheckedBucket_eq k w m as bs).trans
    (congrArg (signedCell k w m as bs) (signedDiag_eq M21 (mask64 M21) (nC (k+1)) m hm))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R0 : {v : ℕ // v = wideChunk 10 b1_10.val 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R1 : {v : ℕ // v = wideChunk 10 b1_10.val 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R2 : {v : ℕ // v = wideChunk 10 b1_10.val 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R3 : {v : ℕ // v = wideChunk 10 b1_10.val 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R4 : {v : ℕ // v = wideChunk 10 b1_10.val 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R5 : {v : ℕ // v = wideChunk 10 b1_10.val 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R6 : {v : ℕ // v = wideChunk 10 b1_10.val 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R7 : {v : ℕ // v = wideChunk 10 b1_10.val 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide1R8 : {v : ℕ // v = wideChunk 10 b1_10.val 8} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

noncomputable def signedWide1 : {v : List ℕ // v = spreadChunks 10 1 b1_10.val} :=
  ⟨[signedWide1R0.val, signedWide1R1.val, signedWide1R2.val, signedWide1R3.val, signedWide1R4.val, signedWide1R5.val, signedWide1R6.val, signedWide1R7.val, signedWide1R8.val], (congrArg₂ List.cons signedWide1R0.property (congrArg₂ List.cons signedWide1R1.property (congrArg₂ List.cons signedWide1R2.property (congrArg₂ List.cons signedWide1R3.property (congrArg₂ List.cons signedWide1R4.property (congrArg₂ List.cons signedWide1R5.property (congrArg₂ List.cons signedWide1R6.property (congrArg₂ List.cons signedWide1R7.property (congrArg₂ List.cons signedWide1R8.property ((rfl : ([] : List ℕ) = [])))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R0 : {v : ℕ // v = signedCheckedBucket 1 10 0 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R1 : {v : ℕ // v = signedCheckedBucket 1 10 1 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R2 : {v : ℕ // v = signedCheckedBucket 1 10 2 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R3 : {v : ℕ // v = signedCheckedBucket 1 10 3 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R4 : {v : ℕ // v = signedCheckedBucket 1 10 4 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R5 : {v : ℕ // v = signedCheckedBucket 1 10 5 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R6 : {v : ℕ // v = signedCheckedBucket 1 10 6 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R7 : {v : ℕ // v = signedCheckedBucket 1 10 7 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R8 : {v : ℕ // v = signedCheckedBucket 1 10 8 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R9 : {v : ℕ // v = signedCheckedBucket 1 10 9 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R10 : {v : ℕ // v = signedCheckedBucket 1 10 10 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells2R11 : {v : ℕ // v = signedCheckedBucket 1 10 11 signedWide1.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells2 : {v : List ℕ // v = (List.range (nC (1+1))).map (fun m => signedCheckedBucket 1 10 m signedWide1.val signedWide1.val)} :=
  ⟨[signedCells2R0.val, signedCells2R1.val, signedCells2R2.val, signedCells2R3.val, signedCells2R4.val, signedCells2R5.val, signedCells2R6.val, signedCells2R7.val, signedCells2R8.val, signedCells2R9.val, signedCells2R10.val, signedCells2R11.val], (congrArg₂ List.cons signedCells2R0.property (congrArg₂ List.cons signedCells2R1.property (congrArg₂ List.cons signedCells2R2.property (congrArg₂ List.cons signedCells2R3.property (congrArg₂ List.cons signedCells2R4.property (congrArg₂ List.cons signedCells2R5.property (congrArg₂ List.cons signedCells2R6.property (congrArg₂ List.cons signedCells2R7.property (congrArg₂ List.cons signedCells2R8.property (congrArg₂ List.cons signedCells2R9.property (congrArg₂ List.cons signedCells2R10.property (congrArg₂ List.cons signedCells2R11.property ((rfl : ([] : List ℕ) = []))))))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedJoin2 : {v : ℕ // v = collectChunksM M21 18 (fun m => signedCells2.val.getD m 0) (nC (1+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def b2_res : {v : ℕ // v = stepSignedExpr 1 10 b1_10.val} :=
  ⟨signedJoin2.val, signedJoin2.property.trans
    (stepSignedCached 1 10 b1_10.val signedWide1.val signedWide1.val signedCells2.val signedWide1.property (if_pos rfl).symm signedCells2.property)⟩

noncomputable def b2 : SignedLayer 2 :=
  stepSigned 1 10 512 (by decide) (by decide) (by decide) (by decide) b1f b1f_fits10 (fun i hi => (b1f_fits10 i hi).trans (by decide)) rfl (fun _ => rfl) b1f_sub_eq b1_10.val b1_10_eq (Or.inr rfl) b2_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R0 : {v : ℕ // v = wideChunk 18 b2.packed18 0} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R1 : {v : ℕ // v = wideChunk 18 b2.packed18 1} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R2 : {v : ℕ // v = wideChunk 18 b2.packed18 2} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R3 : {v : ℕ // v = wideChunk 18 b2.packed18 3} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R4 : {v : ℕ // v = wideChunk 18 b2.packed18 4} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R5 : {v : ℕ // v = wideChunk 18 b2.packed18 5} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R6 : {v : ℕ // v = wideChunk 18 b2.packed18 6} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R7 : {v : ℕ // v = wideChunk 18 b2.packed18 7} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R8 : {v : ℕ // v = wideChunk 18 b2.packed18 8} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R9 : {v : ℕ // v = wideChunk 18 b2.packed18 9} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R10 : {v : ℕ // v = wideChunk 18 b2.packed18 10} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedWide2R11 : {v : ℕ // v = wideChunk 18 b2.packed18 11} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedWide2 : {v : List ℕ // v = spreadChunks 18 2 b2.packed18} :=
  ⟨[signedWide2R0.val, signedWide2R1.val, signedWide2R2.val, signedWide2R3.val, signedWide2R4.val, signedWide2R5.val, signedWide2R6.val, signedWide2R7.val, signedWide2R8.val, signedWide2R9.val, signedWide2R10.val, signedWide2R11.val], (congrArg₂ List.cons signedWide2R0.property (congrArg₂ List.cons signedWide2R1.property (congrArg₂ List.cons signedWide2R2.property (congrArg₂ List.cons signedWide2R3.property (congrArg₂ List.cons signedWide2R4.property (congrArg₂ List.cons signedWide2R5.property (congrArg₂ List.cons signedWide2R6.property (congrArg₂ List.cons signedWide2R7.property (congrArg₂ List.cons signedWide2R8.property (congrArg₂ List.cons signedWide2R9.property (congrArg₂ List.cons signedWide2R10.property (congrArg₂ List.cons signedWide2R11.property ((rfl : ([] : List ℕ) = []))))))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R0 : {v : ℕ // v = signedCheckedBucket 2 18 0 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R1 : {v : ℕ // v = signedCheckedBucket 2 18 1 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R2 : {v : ℕ // v = signedCheckedBucket 2 18 2 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R3Neg : {v : ℕ // v = originalNegative 2 3 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R3Value : {v : ℕ // v = afterNegative 2 3 signedCells3R3Neg.val signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells3R3 : {v : ℕ // v = signedCheckedBucket 2 18 3 signedWide2.val signedWide1.val} :=
  ⟨signedCells3R3Value.val, signedCells3R3Value.property.trans (afterNegative_eq 2 3 signedCells3R3Neg.val signedWide2.val signedWide1.val
    signedCells3R3Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R4Neg : {v : ℕ // v = originalNegative 2 4 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R4Value : {v : ℕ // v = afterNegative 2 4 signedCells3R4Neg.val signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells3R4 : {v : ℕ // v = signedCheckedBucket 2 18 4 signedWide2.val signedWide1.val} :=
  ⟨signedCells3R4Value.val, signedCells3R4Value.property.trans (afterNegative_eq 2 4 signedCells3R4Neg.val signedWide2.val signedWide1.val
    signedCells3R4Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R5Neg : {v : ℕ // v = originalNegative 2 5 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R5Value : {v : ℕ // v = afterNegative 2 5 signedCells3R5Neg.val signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells3R5 : {v : ℕ // v = signedCheckedBucket 2 18 5 signedWide2.val signedWide1.val} :=
  ⟨signedCells3R5Value.val, signedCells3R5Value.property.trans (afterNegative_eq 2 5 signedCells3R5Neg.val signedWide2.val signedWide1.val
    signedCells3R5Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R6Neg : {v : ℕ // v = originalNegative 2 6 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R6Value : {v : ℕ // v = afterNegative 2 6 signedCells3R6Neg.val signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells3R6 : {v : ℕ // v = signedCheckedBucket 2 18 6 signedWide2.val signedWide1.val} :=
  ⟨signedCells3R6Value.val, signedCells3R6Value.property.trans (afterNegative_eq 2 6 signedCells3R6Neg.val signedWide2.val signedWide1.val
    signedCells3R6Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R7Neg : {v : ℕ // v = originalNegative 2 7 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R7Value : {v : ℕ // v = afterNegative 2 7 signedCells3R7Neg.val signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells3R7 : {v : ℕ // v = signedCheckedBucket 2 18 7 signedWide2.val signedWide1.val} :=
  ⟨signedCells3R7Value.val, signedCells3R7Value.property.trans (afterNegative_eq 2 7 signedCells3R7Neg.val signedWide2.val signedWide1.val
    signedCells3R7Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R8Neg : {v : ℕ // v = originalNegative 2 8 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R8Value : {v : ℕ // v = afterNegative 2 8 signedCells3R8Neg.val signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells3R8 : {v : ℕ // v = signedCheckedBucket 2 18 8 signedWide2.val signedWide1.val} :=
  ⟨signedCells3R8Value.val, signedCells3R8Value.property.trans (afterNegative_eq 2 8 signedCells3R8Neg.val signedWide2.val signedWide1.val
    signedCells3R8Neg.property)⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R9Neg : {v : ℕ // v = originalNegative 2 9 signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedCells3R9Value : {v : ℕ // v = afterNegative 2 9 signedCells3R9Neg.val signedWide2.val signedWide1.val} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def signedCells3R9 : {v : ℕ // v = signedCheckedBucket 2 18 9 signedWide2.val signedWide1.val} :=
  ⟨signedCells3R9Value.val, signedCells3R9Value.property.trans (afterNegative_eq 2 9 signedCells3R9Neg.val signedWide2.val signedWide1.val
    signedCells3R9Neg.property)⟩

private noncomputable def signedCells3 : {v : List ℕ // v = (List.range (nC (2+1))).map (fun m => signedCheckedBucket 2 18 m signedWide2.val signedWide1.val)} :=
  ⟨[signedCells3R0.val, signedCells3R1.val, signedCells3R2.val, signedCells3R3.val, signedCells3R4.val, signedCells3R5.val, signedCells3R6.val, signedCells3R7.val, signedCells3R8.val, signedCells3R9.val], (congrArg₂ List.cons signedCells3R0.property (congrArg₂ List.cons signedCells3R1.property (congrArg₂ List.cons signedCells3R2.property (congrArg₂ List.cons signedCells3R3.property (congrArg₂ List.cons signedCells3R4.property (congrArg₂ List.cons signedCells3R5.property (congrArg₂ List.cons signedCells3R6.property (congrArg₂ List.cons signedCells3R7.property (congrArg₂ List.cons signedCells3R8.property (congrArg₂ List.cons signedCells3R9.property ((rfl : ([] : List ℕ) = []))))))))))))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private noncomputable def signedJoin3 : {v : ℕ // v = collectChunksM M21 18 (fun m => signedCells3.val.getD m 0) (nC (2+1)) 0 []} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

private noncomputable def b3_res : {v : ℕ // v = stepSignedExpr 2 18 b2.packed18} :=
  ⟨signedJoin3.val, signedJoin3.property.trans
    (stepSignedCached 2 18 b2.packed18 signedWide2.val signedWide1.val signedCells3.val signedWide2.property (signedWide1.property.trans (if_neg (by decide : ¬ (18:ℕ) = 10)).symm) signedCells3.property)⟩

noncomputable def b3 : SignedLayer 3 :=
  stepSigned 2 18 131072 (by decide) (by decide) (by decide) (by decide) (fun j => b2.fp j + 131072 - b2.fn j) (fun j hj => by change b2.fp j + 131072 - b2.fn j < 2^18; have := b2.hp j hj; omega) (fun j hj => by change b2.fp j + 131072 - b2.fn j < 2^18; have := b2.hp j hj; omega) rfl (fun h => by cases h) (fun j hj => by have hn := b2.hn j hj; have hd := b2.diff j hj; omega) b2.packed18 b2.eq (Or.inl (by decide)) b3_res rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m3_1_lo : {v : ℕ // v = moment1FromChunks 18 (offset12 1 false) b1.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m3_1_lo_eq :
    m3_1_lo.val = moment (offset12 1 false) (fun i => b1.fp i + 131072 - b1.fn i) N12 := by
  rw [m3_1_lo.property]
  exact moment1FromChunks_eq 18 (offset12 1 false) (by decide) (by decide) _ (fun i hi => by change b1.fp i + 131072 - b1.fn i < 2^18; have := b1.hp i hi; omega) b1.packed18 b1.eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m3_1_hi : {v : ℕ // v = moment1FromChunks 18 (offset12 1 true) b1.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m3_1_hi_eq :
    m3_1_hi.val = moment (offset12 1 true) (fun i => b1.fp i + 131072 - b1.fn i) N12 := by
  rw [m3_1_hi.property]
  exact moment1FromChunks_eq 18 (offset12 1 true) (by decide) (by decide) _ (fun i hi => by change b1.fp i + 131072 - b1.fn i < 2^18; have := b1.hp i hi; omega) b1.packed18 b1.eq

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m3_2_lo : {v : ℕ // v = momentFromChunks 18 2 10 (cut0_12 2 false - 10 * M21) (offset12 2 false) b2.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m3_2_lo_eq :
    m3_2_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 2 false) (fun j => b2.fp j + 131072 - b2.fn j) (cut0_12 2 false + 4 * i)) := by
  rw [m3_2_lo.property]
  have hm := momentFromChunks_eq 18 2 10 (cut0_12 2 false - 10 * M21) (offset12 2 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b2.fp j + 131072 - b2.fn j) (fun j hj => by change b2.fp j + 131072 - b2.fn j < 2^18; have := b2.hp j hj; omega) b2.packed18 b2.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 10 * M21 + (cut0_12 2 false - 10 * M21 + 4 * i) = cut0_12 2 false + 4 * i := by
    have h0 : 10 * M21 ≤ cut0_12 2 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m3_2_hi : {v : ℕ // v = momentFromChunks 18 2 10 (cut0_12 2 true - 10 * M21) (offset12 2 true) b2.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m3_2_hi_eq :
    m3_2_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 2 true) (fun j => b2.fp j + 131072 - b2.fn j) (cut0_12 2 true + 4 * i)) := by
  rw [m3_2_hi.property]
  have hm := momentFromChunks_eq 18 2 10 (cut0_12 2 true - 10 * M21) (offset12 2 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b2.fp j + 131072 - b2.fn j) (fun j hj => by change b2.fp j + 131072 - b2.fn j < 2^18; have := b2.hp j hj; omega) b2.packed18 b2.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 10 * M21 + (cut0_12 2 true - 10 * M21 + 4 * i) = cut0_12 2 true + 4 * i := by
    have h0 : 10 * M21 ≤ cut0_12 2 true := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m3_3_lo : {v : ℕ // v = momentFromChunks 18 3 8 (cut0_12 3 false - 8 * M21) (offset12 3 false) b3.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m3_3_lo_eq :
    m3_3_lo.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 3 false) (fun j => b3.fp j + 131072 - b3.fn j) (cut0_12 3 false + 4 * i)) := by
  rw [m3_3_lo.property]
  have hm := momentFromChunks_eq 18 3 8 (cut0_12 3 false - 8 * M21) (offset12 3 false) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b3.fp j + 131072 - b3.fn j) (fun j hj => by change b3.fp j + 131072 - b3.fn j < 2^18; have := b3.hp j hj; omega) b3.packed18 b3.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 8 * M21 + (cut0_12 3 false - 8 * M21 + 4 * i) = cut0_12 3 false + 4 * i := by
    have h0 : 8 * M21 ≤ cut0_12 3 false := by decide
    omega
  rw [hadd]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def m3_3_hi : {v : ℕ // v = momentFromChunks 18 3 8 (cut0_12 3 true - 8 * M21) (offset12 3 true) b3.packed18} := by
  refine ⟨?v, ?c⟩
  case c => conv => rhs; whnf

theorem m3_3_hi_eq :
    m3_3_hi.val = packed 96 (CELLS12 + 1) (fun i => moment (offset12 3 true) (fun j => b3.fp j + 131072 - b3.fn j) (cut0_12 3 true + 4 * i)) := by
  rw [m3_3_hi.property]
  have hm := momentFromChunks_eq 18 3 8 (cut0_12 3 true - 8 * M21) (offset12 3 true) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun j => b3.fp j + 131072 - b3.fn j) (fun j hj => by change b3.fp j + 131072 - b3.fn j < 2^18; have := b3.hp j hj; omega) b3.packed18 b3.eq (by decide)
  rw [hm]; apply pack_congr; intro i _
  have hadd : 8 * M21 + (cut0_12 3 true - 8 * M21 + 4 * i) = cut0_12 3 true + 4 * i := by
    have h0 : 8 * M21 ≤ cut0_12 3 true := by decide
    omega
  rw [hadd]

end Even4AP.Q12Fac3A
