import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.PlansEven

-- ============================================================================
-- 1. FactorCycloEven: unified cyclic/product character rings & mixer layers
-- ============================================================================
namespace Even4AP.FactorCycloEven
open Finset Polynomial PrimePowerAP PrimePowerAP.AtomTuples PrimePowerAP.BinTransfer PrimePowerAP.PackedPower
open PrimePowerAP.ClassProduct PrimePowerAP.ScalarLayers PrimePowerAP.IntegerMixer PrimePowerAP.Mesh PrimePowerAP.HistTile
open Even4AP.GroupEven Even4AP.HistBankEven Even4AP.PackedPowerEven Even4AP.ScalarLayersEven Even4AP.ClassProductEven
open Even4AP.PlansEven

def bits20 (q k : ℕ) : ℕ := Even4AP.width q * Even4AP.span q k
def period20 (q k : ℕ) : ℕ := FactorMixer.modulus (size q) (bits20 q k)

theorem period20_pos {q : ℕ} (hm : Even4AP.Good20 q) (k : ℕ) : 0 < period20 q k :=
  Nat.mul_pos (GroupEven.size_pos hm) (Nat.two_pow_pos _)

theorem bits20_le {q a b : ℕ} (h : a ≤ b) : bits20 q b ≤ bits20 q a :=
  Nat.mul_le_mul_left _ (span20_le h)

def coord (q p mIdx j c : ℕ) : ℤ :=
  signChar p (c / cycm q) * baseCoordEven (modeDiv q mIdx) j (modeProj q mIdx (Nat.mod c (cycm q)))

theorem multEven {q p mIdx r a b : ℕ} (hm : Even4AP.Good20 q) (hp : p < signOrder q)
    (hmIdx : mIdx < modeCount q) (hr : r < (modeDiv q mIdx).totient) (ha : a < size q) (hb : b < size q) :
    coord q p mIdx r (op q a b) =
      ∑ i ∈ range (modeDiv q mIdx).totient, ∑ j ∈ range (modeDiv q mIdx).totient,
        baseCoordEven (modeDiv q mIdx) r (i + j) * coord q p mIdx i a * coord q p mIdx j b := by
  let m := cycm q
  have mp := cycm_pos hm
  have hs0 : signOrder q ≤ 4 := by rcases signOrder_le_4 hm with h | h <;> omega
  unfold size at ha hb
  have hpa : a / m < 4 := (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).trans_le hs0
  have hpb : b / m < 4 := (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).trans_le hs0
  have hp4 : p < 4 := hp.trans_le hs0
  have hop := opE_lt hm (a := Nat.mod a m) (b := Nat.mod b m)
  have hdiv : (op q a b) / m = (a / m) ^^^ (b / m) := by
    unfold op; dsimp only
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ mp, Nat.div_eq_of_lt hop, Nat.zero_add]
  have hmod : Nat.mod (op q a b) m = opE q (Nat.mod a m) (Nat.mod b m) := by
    unfold op; dsimp only
    rw [Nat.add_comm]
    exact (Nat.add_mul_mod_self_right (opE q (Nat.mod a m) (Nat.mod b m)) ((a / m) ^^^ (b / m)) m).trans
      (Nat.mod_eq_of_lt hop)
  have hmp : modeProj q mIdx (opE q (Nat.mod a m) (Nat.mod b m)) =
      Nat.mod (modeProj q mIdx (Nat.mod a m) + modeProj q mIdx (Nat.mod b m)) (modeDiv q mIdx) :=
    modeProj_opE hm hmIdx (Nat.mod_lt a mp) (Nat.mod_lt b mp)
  have hmul : baseCoordEven (modeDiv q mIdx) r
        (Nat.mod (modeProj q mIdx (Nat.mod a m) + modeProj q mIdx (Nat.mod b m)) (modeDiv q mIdx)) =
      ∑ i ∈ range (modeDiv q mIdx).totient, ∑ j ∈ range (modeDiv q mIdx).totient,
        baseCoordEven (modeDiv q mIdx) r (i + j) *
          baseCoordEven (modeDiv q mIdx) i (modeProj q mIdx (Nat.mod a m)) *
          baseCoordEven (modeDiv q mIdx) j (modeProj q mIdx (Nat.mod b m)) :=
    baseCoordEven_mul (modeDiv_supported hm hmIdx) hr
      (modeProj_lt hm hmIdx (Nat.mod_lt a mp)) (modeProj_lt hm hmIdx (Nat.mod_lt b mp))
  rw [coord, hdiv, hmod, signChar_mul hp4 hpa hpb, hmp, hmul, Finset.mul_sum]
  apply sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro j _
  unfold coord
  ring

noncomputable def signedPolyEven (q p mIdx j k : ℕ) : ℤ[X] :=
  ∑ t : Tuple bound k, C (coord q p mIdx j (cls q (product t))) * X ^ index (bin20 q) t

private theorem interchange4 {α β γ δ : Type*} {R : Type*} [AddCommMonoid R]
    (I : Finset α) (J : Finset β) (U : Finset γ) (V : Finset δ) (f : α → β → γ → δ → R) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ u ∈ U, ∑ v ∈ V, f i j u v) =
      ∑ u ∈ U, ∑ v ∈ V, ∑ i ∈ I, ∑ j ∈ J, f i j u v := by
  calc
    _ = ∑ i ∈ I, ∑ u ∈ U, ∑ v ∈ V, ∑ j ∈ J, f i j u v := by
      apply sum_congr rfl; intro i _
      rw [sum_comm]
      apply sum_congr rfl; intro u _; exact sum_comm
    _ = ∑ u ∈ U, ∑ i ∈ I, ∑ v ∈ V, ∑ j ∈ J, f i j u v := sum_comm
    _ = _ := sum_congr rfl (fun _ _ => sum_comm)

private theorem signedPolyEven_add_aux (B : ℕ) {q p mIdx r : ℕ} (hm : Even4AP.Good20 q)
    (hp : p < signOrder q) (hmIdx : mIdx < modeCount q) (hr : r < (modeDiv q mIdx).totient) (a b : ℕ)
    (hunit : ∀ (n : ℕ) (t : Tuple B n), cls q (product t) < size q)
    (hmul_cls : ∀ (u : Tuple B a) (v : Tuple B b),
      cls q (product (Fin.appendEquiv (α := Atom B) a b (u, v))) =
        op q (cls q (product u)) (cls q (product v))) :
    (∑ t : Tuple B (a + b), C (coord q p mIdx r (cls q (product t))) * X ^ index (bin20 q) t) =
      ∑ i ∈ range (modeDiv q mIdx).totient, ∑ j ∈ range (modeDiv q mIdx).totient,
        C (baseCoordEven (modeDiv q mIdx) r (i + j)) *
          ((∑ u : Tuple B a, C (coord q p mIdx i (cls q (product u))) * X ^ index (bin20 q) u) *
           (∑ v : Tuple B b, C (coord q p mIdx j (cls q (product v))) * X ^ index (bin20 q) v)) := by
  classical
  rw [← Equiv.sum_comp (Fin.appendEquiv (α := Atom B) a b)
    (fun t : Tuple B (a + b) => (C (coord q p mIdx r (cls q (product t))) * X ^ index (bin20 q) t : ℤ[X])),
    Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  rw [interchange4 (range (modeDiv q mIdx).totient) (range (modeDiv q mIdx).totient)
    (univ : Finset (Tuple B b)) (univ : Finset (Tuple B a))
    (fun i j v u => C (baseCoordEven (modeDiv q mIdx) r (i + j)) *
      (C (coord q p mIdx i (cls q (product u))) * X ^ index (bin20 q) u *
       (C (coord q p mIdx j (cls q (product v))) * X ^ index (bin20 q) v) : ℤ[X]))]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro u _
  have hu := hunit a u
  have hv := hunit b v
  have hi_eq : index (bin20 q) (Fin.appendEquiv (α := Atom B) a b (u, v)) = index (bin20 q) u + index (bin20 q) v := by
    simp only [index, Fin.sum_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
  change C (coord q p mIdx r (cls q (product (Fin.appendEquiv (α := Atom B) a b (u, v))))) *
      X ^ index (bin20 q) (Fin.appendEquiv (α := Atom B) a b (u, v)) = _
  rw [hmul_cls u v, hi_eq, multEven hm hp hmIdx hr hu hv, pow_add]
  simp only [map_sum, map_mul, Finset.sum_mul]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

theorem signedPolyEven_add {q p mIdx r : ℕ} (hm : Even4AP.Good20 q) (hp : p < signOrder q)
    (hmIdx : mIdx < modeCount q) (hr : r < (modeDiv q mIdx).totient) (a b : ℕ) :
    signedPolyEven q p mIdx r (a + b) =
      ∑ i ∈ range (modeDiv q mIdx).totient, ∑ j ∈ range (modeDiv q mIdx).totient,
        C (baseCoordEven (modeDiv q mIdx) r (i + j)) *
          (signedPolyEven q p mIdx i a * signedPolyEven q p mIdx j b) := by
  unfold signedPolyEven
  refine signedPolyEven_add_aux bound hm hp hmIdx hr a b (fun n t => (cls_spec hm (product_unit hm t)).1)
    (fun u v => ?_)
  have hp_eq : product (Fin.appendEquiv (α := Atom bound) a b (u, v)) = product u * product v := by
    simp only [product, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
  rw [hp_eq, cls_mul hm (product_unit hm u) (product_unit hm v)]

private theorem signedPolyEven_forward_aux (B : ℕ) {q p mIdx j k : ℕ} (_hm : Even4AP.Good20 q)
    (hunit : ∀ t : Tuple B k, cls q (product t) < size q) :
    (∑ t : Tuple B k, C (coord q p mIdx j (cls q (product t))) * X ^ index (bin20 q) t) =
      ∑ c ∈ range (size q), C (coord q p mIdx j c) * (tuplePolyEven q B (bin20 q) k c).map (Nat.castRingHom ℤ) := by
  classical
  unfold tuplePolyEven
  simp only [Polynomial.map_sum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro v _
  rw [sum_eq_single (cls q (product v))]
  · simp
  · intro c _ unequal; simp [Ne.symm unequal]
  · intro h; exact (h (mem_range.mpr (hunit v))).elim

theorem signedPolyEven_forward {q p mIdx j k : ℕ} (hm : Even4AP.Good20 q) :
    signedPolyEven q p mIdx j k =
      ∑ c ∈ range (size q), C (coord q p mIdx j c) * (CP20 q k c).map (Nat.castRingHom ℤ) :=
  signedPolyEven_forward_aux bound hm (fun v => (cls_spec hm (product_unit hm v)).1)

noncomputable def evaluationEven (q p mIdx k r : ℕ) : ℤ :=
  (signedPolyEven q p mIdx r k).eval ((2 ^ (Even4AP.width q) : ℕ) : ℤ)

theorem evalEven_add {q p mIdx r : ℕ} (hm : Even4AP.Good20 q) (hp : p < signOrder q)
    (hmIdx : mIdx < modeCount q) (hr : r < (modeDiv q mIdx).totient) (a b : ℕ) :
    IntegerMixer.coordinate (modeDiv q mIdx).totient (baseCoordEven (modeDiv q mIdx)) r
      (evaluationEven q p mIdx a) (evaluationEven q p mIdx b) = evaluationEven q p mIdx (a + b) r := by
  unfold IntegerMixer.coordinate evaluationEven
  rw [signedPolyEven_add hm hp hmIdx hr a b]
  simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  symm
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

structure LayerEven (q p mIdx k : ℕ) where
  data : Fin (modeDiv q mIdx).totient → ℕ
  valid : ∀ r : Fin (modeDiv q mIdx).totient,
    (data r : ℤ) ≡ evaluationEven q p mIdx k r.val [ZMOD (period20 q k : ℤ)]

private theorem reduced_validEven {q p mIdx a k : ℕ} (x : LayerEven q p mIdx a) (le : a ≤ k)
    (j : ℕ) (hj : j < (modeDiv q mIdx).totient) :
    ((FactorBasis.extend x.data j : ℕ) : ℤ) ≡ evaluationEven q p mIdx a j [ZMOD (period20 q k : ℤ)] := by
  have small : bits20 q k ≤ bits20 q a := bits20_le le
  have div : period20 q k ∣ period20 q a := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  rw [FactorBasis.extend, dite_eq_left hj]
  exact (x.valid ⟨j, hj⟩).of_dvd (by exact_mod_cast div)

noncomputable def initialWord20 {q : ℕ} (p mIdx : ℕ) (first : Rows20 q 1) (r : ℕ) : ℕ :=
  let pos := sumNz (fun c => (coord q p mIdx r c).toNat) first.data (size q) 0
  let neg := sumNz (fun c => (-(coord q p mIdx r c)).toNat) first.data (size q) 0
  FactorMixer.normalized (FactorMachine.period (size q) (bits20 q 1)) ((pos : ℤ) - (neg : ℤ))

theorem initialWord20_eq {q p mIdx r : ℕ} (hm : Even4AP.Good20 q) (first : Rows20 q 1) :
    initialWord20 p mIdx first r =
      FactorMixer.normalized (period20 q 1) (evaluationEven q p mIdx 1 r) := by
  let z := (2 ^ (Even4AP.width q) : ℕ)
  have base (c : ℕ) (hc : c < size q) :
      ((first.data c : ℕ) : ℤ) = ((CP20 q 1 c).map (Nat.castRingHom ℤ)).eval (z : ℤ) := by
    rw [first_exact20 hm first c hc]
    change (Nat.castRingHom ℤ) ((CP20 q 1 c).eval z) = ((CP20 q 1 c).map (Nat.castRingHom ℤ)).eval ((Nat.castRingHom ℤ) z)
    exact (Polynomial.eval_map_apply (p := CP20 q 1 c) (f := Nat.castRingHom ℤ) z).symm
  unfold initialWord20
  rw [show FactorMachine.period (size q) (bits20 q 1) = period20 q 1 by
    simp only [FactorMachine.period, Nat.one_shiftLeft, period20, FactorMixer.modulus]]
  apply congrArg (FactorMixer.normalized (period20 q 1))
  rw [sumNz_eq, sumNz_eq, Nat.add_zero, Nat.add_zero, evaluationEven, signedPolyEven_forward hm]
  simp only [ClassProduct.weighted, Nat.cast_sum, Nat.cast_mul, ← sum_sub_distrib, eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  apply sum_congr rfl; intro c hc
  rw [← sub_mul, base c (mem_range.mp hc)]
  have signed (x : ℤ) : (x.toNat : ℤ) - ((-x).toNat : ℤ) = x := by omega
  rw [signed]

private theorem collect_read20 {f : ℕ → ℕ} {h : ℕ} {α : Type} (next : (ℕ → ℕ) → α) :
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

private theorem init_valid20 {q p mIdx k : ℕ} (hm : Even4AP.Good20 q) (_hmIdx : mIdx < modeCount q)
    (first : Rows20 q 1) (hk : 1 ≤ k) (j : ℕ) (hj : j < (modeDiv q mIdx).totient) :
    ((if j < (modeDiv q mIdx).totient then initialWord20 p mIdx first j else 0 : ℕ) : ℤ) ≡
      evaluationEven q p mIdx 1 j [ZMOD (period20 q k : ℤ)] := by
  have small : bits20 q k ≤ bits20 q 1 := bits20_le hk
  have div : period20 q k ∣ period20 q 1 := Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 small)
  rw [ite_eq_left hj, initialWord20_eq hm]
  exact (FactorMixer.normalized_congr (period20_pos hm 1) _).of_dvd (by exact_mod_cast div)

noncomputable def packedInitial20 {q : ℕ} (_hm : Even4AP.Good20 q) (p mIdx : ℕ) (first : Rows20 q 1) : ℕ :=
  packFin (bits20 q 1 + 6) (fun r : Fin (modeDiv q mIdx).totient => initialWord20 p mIdx first r.val)

noncomputable def fromPackedInitial20 {q : ℕ} (hm : Even4AP.Good20 q) (p mIdx : ℕ) (first : Rows20 q 1)
    (val : ℕ) (checked : val = packedInitial20 hm p mIdx first) : LayerEven q p mIdx 1 where
  data r := unpackFin (bits20 q 1 + 6) r.val val
  valid r := by
    have hsz6 : size q < 2 ^ 6 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period20 q 1 < 2 ^ (bits20 q 1 + 6) := by
      unfold period20 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits20 q 1)]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hfit (j : Fin (modeDiv q mIdx).totient) : initialWord20 p mIdx first j.val < 2 ^ (bits20 q 1 + 6) := by
      rw [initialWord20_eq hm]
      exact (FactorMixer.normalized_lt (period20_pos hm 1) _).trans hper
    rw [checked, packedInitial20, unpackFin_packFin _ hfit r, initialWord20_eq hm]
    exact FactorMixer.normalized_congr (period20_pos hm 1) _

noncomputable def packedOutputs20 {q a b : ℕ} (hm : Even4AP.Good20 q) {p mIdx : ℕ}
    (hmIdx : mIdx < modeCount q) (u : LayerEven q p mIdx a) (v : LayerEven q p mIdx b) (sq : Bool) : ℕ :=
  let M := (choosePlanEven (modeDiv q mIdx) (modeDiv_supported hm hmIdx)).val
  FactorMachine.run (IntegerMachineProof.erase M) (size q) (bits20 q (a + b)) sq
    (FactorBasis.extend u.data) (FactorBasis.extend v.data) (packFin (bits20 q (a + b) + 6))

noncomputable def fromPacked20 {q a b : ℕ} (hm : Even4AP.Good20 q) {p mIdx : ℕ}
    (hp : p < signOrder q) (hmIdx : mIdx < modeCount q)
    (u : LayerEven q p mIdx a) (v : LayerEven q p mIdx b) (sq : Bool)
    (same : sq = true → u.data = v.data) (val : ℕ) (checked : val = packedOutputs20 hm hmIdx u v sq) :
    LayerEven q p mIdx (a + b) where
  data r := unpackFin (bits20 q (a + b) + 6) r.val val
  valid r := by
    let P := choosePlanEven (modeDiv q mIdx) (modeDiv_supported hm hmIdx)
    let M := P.val
    have hsz6 : size q < 2 ^ 6 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period20 q (a + b) < 2 ^ (bits20 q (a + b) + 6) := by
      unfold period20 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits20 q (a + b))]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (GroupEven.size_pos hm) (bits20 q (a + b))
      (FactorBasis.extend u.data) (FactorBasis.extend v.data) (sq := sq)
      (fun h => congrArg FactorBasis.extend (same h)) (packFin (bits20 q (a + b) + 6))
    have hfit (j : Fin (modeDiv q mIdx).totient) :
        FactorMixer.normalized (FactorMixer.modulus (size q) (bits20 q (a + b)))
          (IntegerMixer.coordinate (modeDiv q mIdx).totient M.H j.val
            (fun i => (FactorBasis.extend u.data i : ℤ))
            (fun i => (FactorBasis.extend v.data i : ℤ))) < 2 ^ (bits20 q (a + b) + 6) :=
      (FactorMixer.normalized_lt (period20_pos hm (a + b)) _).trans hper
    rw [checked, packedOutputs20, hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period20_pos hm (a + b)) _).trans
    rw [← evalEven_add hm hp hmIdx r.isLt a b]
    have hc_eq : IntegerMixer.coordinate (modeDiv q mIdx).totient M.H r.val
        (fun i => (FactorBasis.extend u.data i : ℤ)) (fun i => (FactorBasis.extend v.data i : ℤ)) =
        IntegerMixer.coordinate (modeDiv q mIdx).totient (baseCoordEven (modeDiv q mIdx)) r.val
          (fun i => (FactorBasis.extend u.data i : ℤ)) (fun i => (FactorBasis.extend v.data i : ℤ)) := by
      unfold IntegerMixer.coordinate
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro j hj
      rw [P.property r.val i j (mem_range.mp hi) (mem_range.mp hj)]
    rw [hc_eq]
    exact IntegerMixer.coordinate_congr _ _ (reduced_validEven u (by omega)) (reduced_validEven v (by omega))

noncomputable def packedOutputsFrom1 {q : ℕ} (hm : Even4AP.Good20 q) (p mIdx : ℕ)
    (hmIdx : mIdx < modeCount q) (first : Rows20 q 1) : ℕ :=
  let M := (choosePlanEven (modeDiv q mIdx) (modeDiv_supported hm hmIdx)).val
  IntegerMachine.collect (initialWord20 p mIdx first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase M) (size q) (bits20 q 2) true
      (IntegerMachine.read xs) (IntegerMachine.read xs) (packFin (bits20 q 2 + 6))) (modeDiv q mIdx).totient []

noncomputable def fromPackedFrom1 {q : ℕ} (hm : Even4AP.Good20 q) (p mIdx : ℕ)
    (hp : p < signOrder q) (hmIdx : mIdx < modeCount q) (first : Rows20 q 1)
    (val : ℕ) (checked : val = packedOutputsFrom1 hm p mIdx hmIdx first) : LayerEven q p mIdx 2 where
  data r := unpackFin (bits20 q 2 + 6) r.val val
  valid r := by
    let P := choosePlanEven (modeDiv q mIdx) (modeDiv_supported hm hmIdx)
    let M := P.val
    let g : ℕ → ℕ := fun i => if i < (modeDiv q mIdx).totient then initialWord20 p mIdx first i else 0
    have hsz6 : size q < 2 ^ 6 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period20 q 2 < 2 ^ (bits20 q 2 + 6) := by
      unfold period20 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits20 q 2)]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (GroupEven.size_pos hm) (bits20 q 2) g g (sq := true)
      (fun _ => rfl) (packFin (bits20 q 2 + 6))
    have hfit (j : Fin (modeDiv q mIdx).totient) :
        FactorMixer.normalized (FactorMixer.modulus (size q) (bits20 q 2))
          (IntegerMixer.coordinate (modeDiv q mIdx).totient M.H j.val (fun i => (g i : ℤ)) (fun i => (g i : ℤ))) <
            2 ^ (bits20 q 2 + 6) :=
      (FactorMixer.normalized_lt (period20_pos hm 2) _).trans hper
    rw [checked, packedOutputsFrom1,
      collect_read20 (next := fun f => FactorMachine.run (IntegerMachineProof.erase M) (size q) (bits20 q 2) true f f (packFin (bits20 q 2 + 6))),
      hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period20_pos hm 2) _).trans
    rw [show (2 : ℕ) = 1 + 1 by rfl, ← evalEven_add hm hp hmIdx r.isLt 1 1]
    have hc_eq : IntegerMixer.coordinate (modeDiv q mIdx).totient M.H r.val (fun i => (g i : ℤ)) (fun i => (g i : ℤ)) =
        IntegerMixer.coordinate (modeDiv q mIdx).totient (baseCoordEven (modeDiv q mIdx)) r.val (fun i => (g i : ℤ)) (fun i => (g i : ℤ)) := by
      unfold IntegerMixer.coordinate
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro j hj
      rw [P.property r.val i j (mem_range.mp hi) (mem_range.mp hj)]
    rw [hc_eq]
    exact IntegerMixer.coordinate_congr _ _ (init_valid20 hm hmIdx first (by decide)) (init_valid20 hm hmIdx first (by decide))

noncomputable def packedOutputs1With {q b : ℕ} (hm : Even4AP.Good20 q) {p mIdx : ℕ}
    (hmIdx : mIdx < modeCount q) (first : Rows20 q 1) (v : LayerEven q p mIdx b) : ℕ :=
  let M := (choosePlanEven (modeDiv q mIdx) (modeDiv_supported hm hmIdx)).val
  IntegerMachine.collect (initialWord20 p mIdx first) (fun xs =>
    FactorMachine.run (IntegerMachineProof.erase M) (size q) (bits20 q (1 + b)) false
      (IntegerMachine.read xs) (FactorBasis.extend v.data) (packFin (bits20 q (1 + b) + 6))) (modeDiv q mIdx).totient []

noncomputable def fromPacked1With {q b : ℕ} (hm : Even4AP.Good20 q) {p mIdx : ℕ}
    (hp : p < signOrder q) (hmIdx : mIdx < modeCount q) (first : Rows20 q 1)
    (v : LayerEven q p mIdx b) (val : ℕ) (checked : val = packedOutputs1With hm hmIdx first v) :
    LayerEven q p mIdx (1 + b) where
  data r := unpackFin (bits20 q (1 + b) + 6) r.val val
  valid r := by
    let P := choosePlanEven (modeDiv q mIdx) (modeDiv_supported hm hmIdx)
    let M := P.val
    let g : ℕ → ℕ := fun i => if i < (modeDiv q mIdx).totient then initialWord20 p mIdx first i else 0
    have hsz6 : size q < 2 ^ 6 := by rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hper : period20 q (1 + b) < 2 ^ (bits20 q (1 + b) + 6) := by
      unfold period20 FactorMixer.modulus
      rw [pow_add, Nat.mul_comm (2 ^ bits20 q (1 + b))]
      exact Nat.mul_lt_mul_of_pos_right hsz6 (Nat.two_pow_pos _)
    have hrun := FactorMixer.run_eq M (GroupEven.size_pos hm) (bits20 q (1 + b)) g (FactorBasis.extend v.data) (sq := false)
      (fun h => Bool.noConfusion h) (packFin (bits20 q (1 + b) + 6))
    have hfit (j : Fin (modeDiv q mIdx).totient) :
        FactorMixer.normalized (FactorMixer.modulus (size q) (bits20 q (1 + b)))
          (IntegerMixer.coordinate (modeDiv q mIdx).totient M.H j.val (fun i => (g i : ℤ))
            (fun i => (FactorBasis.extend v.data i : ℤ))) < 2 ^ (bits20 q (1 + b) + 6) :=
      (FactorMixer.normalized_lt (period20_pos hm (1 + b)) _).trans hper
    rw [checked, packedOutputs1With,
      collect_read20 (next := fun f => FactorMachine.run (IntegerMachineProof.erase M) (size q) (bits20 q (1 + b)) false f (FactorBasis.extend v.data) (packFin (bits20 q (1 + b) + 6))),
      hrun, unpackFin_packFin _ hfit r]
    apply (FactorMixer.normalized_congr (period20_pos hm (1 + b)) _).trans
    rw [← evalEven_add hm hp hmIdx r.isLt 1 b]
    have hc_eq : IntegerMixer.coordinate (modeDiv q mIdx).totient M.H r.val (fun i => (g i : ℤ))
        (fun i => (FactorBasis.extend v.data i : ℤ)) =
        IntegerMixer.coordinate (modeDiv q mIdx).totient (baseCoordEven (modeDiv q mIdx)) r.val (fun i => (g i : ℤ))
          (fun i => (FactorBasis.extend v.data i : ℤ)) := by
      unfold IntegerMixer.coordinate
      apply sum_congr rfl; intro i hi
      apply sum_congr rfl; intro j hj
      rw [P.property r.val i j (mem_range.mp hi) (mem_range.mp hj)]
    rw [hc_eq]
    exact IntegerMixer.coordinate_congr _ _ (init_valid20 hm hmIdx first (by omega)) (reduced_validEven v (by omega))

def tagOf (p mIdx : ℕ) : ℕ := 4 * mIdx + p

noncomputable def combinedData20 {q k : ℕ} (layers : (p mIdx : ℕ) → LayerEven q p mIdx k)
    (tag j : ℕ) : ℕ :=
  let mIdx := tag / 4
  let p := Nat.mod tag 4
  FactorBasis.extend (layers p mIdx).data j

end Even4AP.FactorCycloEven

-- ============================================================================
-- 2. TraceTablesEven & TraceIdentitiesEven
-- ============================================================================
namespace Even4AP.TraceTablesEven
open Finset PrimePowerAP
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.FactorCycloEven

def entryBasis (q p mIdx c j : ℕ) : ℤ :=
  signChar p (c / cycm q) *
    RamanujanWeights.coefficient (modeDiv q mIdx)
      (Nat.mod (modeProj q mIdx (Nat.mod c (cycm q)) + modeDiv q mIdx - j) (modeDiv q mIdx))

def entryBasisFast (q p mIdx c j : ℕ) : ℤ :=
  signChar p (c / cycm q) *
    ramFast (modeDiv q mIdx)
      (Nat.mod (modeProj q mIdx (Nat.mod c (cycm q)) + modeDiv q mIdx - j) (modeDiv q mIdx))

theorem entryBasisFast_eq {q p mIdx c j : ℕ} (hm : Even4AP.Good20 q) (hmIdx : mIdx < modeCount q) :
    entryBasisFast q p mIdx c j = entryBasis q p mIdx c j := by
  unfold entryBasisFast entryBasis
  have hlt : Nat.mod (modeProj q mIdx (Nat.mod c (cycm q)) + modeDiv q mIdx - j) (modeDiv q mIdx) < modeDiv q mIdx :=
    Nat.mod_lt _ (modeDiv_pos hm hmIdx)
  rw [ramFast_eq (modeDiv_supported hm hmIdx) hlt]

def entryFull (q p mIdx c b : ℕ) : ℤ :=
  signChar p ((c / cycm q) ^^^ (b / cycm q)) *
    RamanujanWeights.coefficient (modeDiv q mIdx)
      (Nat.mod (modeProj q mIdx (Nat.mod c (cycm q)) + modeDiv q mIdx -
        modeProj q mIdx (Nat.mod b (cycm q))) (modeDiv q mIdx))

def positive20 : ℕ → ℕ → List ℕ
  | 0, 0 => [1, 257, 1025, 1281, 2050, 2306]
  | 0, 1 => [1, 257, 2066, 2322]
  | 0, 2 => [1, 257, 1025, 1281]
  | 0, 3 => [1, 257]
  | 0, 4 => [1, 1025, 2050]
  | 0, 5 => [1, 1281, 2066]
  | 0, 6 => [1, 1025, 2306]
  | 0, 7 => [1, 1281, 2322]
  | 1, 0 => [1, 257, 1025, 1281, 2050, 2306, 3074, 3089, 3330, 3345]
  | 1, 1 => [1, 257, 2066, 2322, 3073, 3090, 3329, 3346]
  | 1, 2 => [1, 257, 1025, 1281, 3089, 3345]
  | 1, 3 => [1, 257, 2050, 2306]
  | 1, 4 => [1, 257, 1025, 1281, 2066, 2322]
  | 1, 5 => [1, 257, 3073, 3329]
  | 1, 6 => [1, 1025, 2050, 2321, 3074, 3089]
  | 1, 7 => [1, 1281, 2066, 2305, 3073, 3090]
  | 1, 8 => [1, 1025, 2305, 2321, 3089, 3329]
  | 1, 9 => [1, 1281, 2050, 2321, 3330, 3345]
  | 1, 10 => [1, 1025, 2066, 2305, 3329, 3346]
  | 1, 11 => [1, 1281, 2305, 2321, 3073, 3345]
  | 2, 0 => [1, 257, 1025, 1281, 2052, 2308, 3076, 3089, 3121, 3332, 3345, 3377]
  | 2, 1 => [1, 257, 2068, 2324, 3073, 3092, 3105, 3329, 3348, 3361]
  | 2, 2 => [1, 257, 1025, 1281, 2084, 2340, 3089, 3108, 3121, 3345, 3364, 3377]
  | 2, 3 => [1, 257, 2100, 2356, 3073, 3105, 3124, 3329, 3361, 3380]
  | 2, 4 => [1, 257, 1025, 1281, 3089, 3121, 3345, 3377]
  | 2, 5 => [1, 257, 2052, 2308, 3105, 3361]
  | 2, 6 => [1, 257, 1025, 1281, 2068, 2324, 3121, 3377]
  | 2, 7 => [1, 257, 2084, 2340, 3073, 3329]
  | 2, 8 => [1, 257, 1025, 1281, 2100, 2356, 3089, 3345]
  | 2, 9 => [1, 257, 3073, 3105, 3329, 3361]
  | 2, 10 => [1, 1025, 2052, 2321, 2337, 2353, 3076, 3089, 3121, 3361]
  | 2, 11 => [1, 1281, 2068, 2305, 2337, 2353, 3073, 3092, 3105, 3377]
  | 2, 12 => [1, 1025, 2084, 2305, 2321, 2353, 3089, 3108, 3121, 3329]
  | 2, 13 => [1, 1281, 2100, 2305, 2321, 2337, 3073, 3105, 3124, 3345]
  | 2, 14 => [1, 1025, 2305, 2321, 2337, 2353, 3089, 3121, 3329, 3361]
  | 2, 15 => [1, 1281, 2052, 2321, 2337, 2353, 3105, 3332, 3345, 3377]
  | 2, 16 => [1, 1025, 2068, 2305, 2337, 2353, 3121, 3329, 3348, 3361]
  | 2, 17 => [1, 1281, 2084, 2305, 2321, 2353, 3073, 3345, 3364, 3377]
  | 2, 18 => [1, 1025, 2100, 2305, 2321, 2337, 3089, 3329, 3361, 3380]
  | 2, 19 => [1, 1281, 2305, 2321, 2337, 2353, 3073, 3105, 3345, 3377]
  | 3, 0 => [1, 257, 1025, 1281, 2050, 2306, 3074, 3330, 4098, 4113, 4354, 4369, 5124, 5154, 5380, 5410]
  | 3, 1 => [1, 257, 2066, 2322, 3090, 3346, 4097, 4114, 4353, 4370, 5140, 5170, 5396, 5426]
  | 3, 2 => [1, 257, 1025, 1281, 4113, 4369, 5122, 5156, 5378, 5412]
  | 3, 3 => [1, 257, 2050, 2306, 5138, 5172, 5394, 5428]
  | 3, 4 => [1, 257, 1025, 1281, 2066, 2322, 3074, 3330, 5154, 5410]
  | 3, 5 => [1, 257, 3090, 3346, 4097, 4353, 5170, 5426]
  | 3, 6 => [1, 257, 1025, 1281, 2050, 2306, 4098, 4113, 4354, 4369]
  | 3, 7 => [1, 257, 2066, 2322, 4097, 4114, 4353, 4370]
  | 3, 8 => [1, 257, 1025, 1281, 3074, 3330, 4113, 4369]
  | 3, 9 => [1, 257, 2050, 2306, 3090, 3346]
  | 3, 10 => [1, 257, 1025, 1281, 2066, 2322, 5122, 5378]
  | 3, 11 => [1, 257, 4097, 4353, 5138, 5394]
  | 3, 12 => [1, 1025, 2050, 2321, 3074, 4098, 4113, 5124, 5154]
  | 3, 13 => [1, 1281, 2066, 2305, 3090, 4097, 4114, 5140, 5170]
  | 3, 14 => [1, 1025, 2305, 2321, 3330, 4113, 4353, 5122, 5156]
  | 3, 15 => [1, 1281, 2050, 2321, 3346, 4354, 4369, 5138, 5172]
  | 3, 16 => [1, 1025, 2066, 2305, 3074, 4353, 4370, 5154, 5378]
  | 3, 17 => [1, 1281, 2305, 2321, 3090, 4097, 4369, 5170, 5394]
  | 3, 18 => [1, 1025, 2050, 2321, 3330, 4098, 4113, 5380, 5410]
  | 3, 19 => [1, 1281, 2066, 2305, 3346, 4097, 4114, 5396, 5426]
  | 3, 20 => [1, 1025, 2305, 2321, 3074, 4113, 4353, 5378, 5412]
  | 3, 21 => [1, 1281, 2050, 2321, 3090, 4354, 4369, 5394, 5428]
  | 3, 22 => [1, 1025, 2066, 2305, 3330, 4353, 4370, 5122, 5410]
  | 3, 23 => [1, 1281, 2305, 2321, 3346, 4097, 4369, 5138, 5426]
  | 4, 0 => [1, 257, 1025, 1281, 2050, 2306, 3076, 3332, 4104, 4360]
  | 4, 1 => [1, 257, 2066, 2322, 3092, 3348, 4120, 4376]
  | 4, 2 => [1, 257, 1025, 1281, 3108, 3364, 4136, 4392]
  | 4, 3 => [1, 257, 3124, 3380, 4152, 4408]
  | 4, 4 => [1, 257, 1025, 1281, 2050, 2306, 4168, 4424]
  | 4, 5 => [1, 257, 2066, 2322, 4184, 4440]
  | 4, 6 => [1, 257, 1025, 1281, 4200, 4456]
  | 4, 7 => [1, 257, 4216, 4472]
  | 4, 8 => [1, 257, 1025, 1281, 2050, 2306, 3076, 3332]
  | 4, 9 => [1, 257, 2066, 2322, 3092, 3348]
  | 4, 10 => [1, 257, 1025, 1281, 3108, 3364]
  | 4, 11 => [1, 257, 3124, 3380]
  | 4, 12 => [1, 257, 1025, 1281, 2050, 2306]
  | 4, 13 => [1, 257, 2066, 2322]
  | 4, 14 => [1, 257, 1025, 1281]
  | 4, 15 => [1, 257]
  | 4, 16 => [1, 1025, 2050, 3076, 4104]
  | 4, 17 => [1, 1281, 2066, 3092, 4120]
  | 4, 18 => [1, 1025, 2306, 3108, 4136]
  | 4, 19 => [1, 1281, 2322, 3124, 4152]
  | 4, 20 => [1, 1025, 2050, 3332, 4168]
  | 4, 21 => [1, 1281, 2066, 3348, 4184]
  | 4, 22 => [1, 1025, 2306, 3364, 4200]
  | 4, 23 => [1, 1281, 2322, 3380, 4216]
  | 4, 24 => [1, 1025, 2050, 3076, 4360]
  | 4, 25 => [1, 1281, 2066, 3092, 4376]
  | 4, 26 => [1, 1025, 2306, 3108, 4392]
  | 4, 27 => [1, 1281, 2322, 3124, 4408]
  | 4, 28 => [1, 1025, 2050, 3332, 4424]
  | 4, 29 => [1, 1281, 2066, 3348, 4440]
  | 4, 30 => [1, 1025, 2306, 3364, 4456]
  | 4, 31 => [1, 1281, 2322, 3380, 4472]
  | 5, 0 => [1, 257, 1025, 1281, 2049, 2305, 3073, 3329, 4098, 4354, 5122, 5378, 6146, 6402, 7170, 7426, 8194, 8450, 9218, 9474]
  | 5, 1 => [1, 257, 1025, 1281, 4098, 4354, 5138, 5394, 6162, 6418, 8210, 8466]
  | 5, 2 => [1, 257, 1025, 1281, 2049, 2305, 3073, 3329, 4098, 4354, 7170, 7426]
  | 5, 3 => [1, 257, 1025, 1281, 4098, 4354, 9234, 9490]
  | 5, 4 => [1, 257, 2049, 2305, 4114, 4370, 5122, 5378, 6162, 6418, 7186, 7442, 9234, 9490]
  | 5, 5 => [1, 257, 3073, 3329, 4114, 4370, 5138, 5394, 9218, 9474]
  | 5, 6 => [1, 257, 2049, 2305, 4114, 4370, 7186, 7442, 8194, 8450]
  | 5, 7 => [1, 257, 3073, 3329, 4114, 4370, 6146, 6402, 8210, 8466]
  | 5, 8 => [1, 257, 1025, 1281, 2049, 2305, 3073, 3329, 5122, 5378, 8194, 8450]
  | 5, 9 => [1, 257, 1025, 1281, 5138, 5394, 7170, 7426, 8210, 8466, 9234, 9490]
  | 5, 10 => [1, 257, 1025, 1281, 2049, 2305, 3073, 3329, 6146, 6402, 9218, 9474]
  | 5, 11 => [1, 257, 1025, 1281, 6162, 6418, 7170, 7426]
  | 5, 12 => [1, 257, 2049, 2305, 5122, 5378]
  | 5, 13 => [1, 257, 3073, 3329, 5138, 5394, 6146, 6402, 7186, 7442]
  | 5, 14 => [1, 257, 2049, 2305, 6162, 6418, 8194, 8450, 9234, 9490]
  | 5, 15 => [1, 257, 3073, 3329, 7186, 7442, 8210, 8466, 9218, 9474]
  | 5, 16 => [1, 1025, 2049, 3073, 4098, 5122, 6146, 7170, 8194, 9218]
  | 5, 17 => [1, 1025, 2305, 3329, 4098, 5138, 6162, 7426, 8210, 9490]
  | 5, 18 => [1, 1025, 2049, 3073, 4098, 5378, 6402, 7170, 8450, 9474]
  | 5, 19 => [1, 1025, 2305, 3329, 4098, 5394, 6418, 7426, 8466, 9234]
  | 5, 20 => [1, 1281, 2049, 3329, 4114, 5122, 6162, 7186, 8450, 9234]
  | 5, 21 => [1, 1281, 2305, 3073, 4114, 5138, 6402, 7442, 8466, 9218]
  | 5, 22 => [1, 1281, 2049, 3329, 4114, 5378, 6418, 7186, 8194, 9490]
  | 5, 23 => [1, 1281, 2305, 3073, 4114, 5394, 6146, 7442, 8210, 9474]
  | 5, 24 => [1, 1025, 2049, 3073, 4354, 5122, 6402, 7426, 8194, 9474]
  | 5, 25 => [1, 1025, 2305, 3329, 4354, 5138, 6418, 7170, 8210, 9234]
  | 5, 26 => [1, 1025, 2049, 3073, 4354, 5378, 6146, 7426, 8450, 9218]
  | 5, 27 => [1, 1025, 2305, 3329, 4354, 5394, 6162, 7170, 8466, 9490]
  | 5, 28 => [1, 1281, 2049, 3329, 4370, 5122, 6418, 7442, 8450, 9490]
  | 5, 29 => [1, 1281, 2305, 3073, 4370, 5138, 6146, 7186, 8466, 9474]
  | 5, 30 => [1, 1281, 2049, 3329, 4370, 5378, 6162, 7442, 8194, 9234]
  | 5, 31 => [1, 1281, 2305, 3073, 4370, 5394, 6402, 7186, 8210, 9218]
  | 6, 0 => [1, 257, 1025, 1281, 2050, 2306, 3074, 3089, 3330, 3345, 4102, 4358, 5126, 5171, 5382, 5427]
  | 6, 1 => [1, 257, 2066, 2322, 3073, 3090, 3329, 3346, 4118, 4374, 5142, 5187, 5398, 5443]
  | 6, 2 => [1, 257, 1025, 1281, 3089, 3345, 4134, 4390, 5158, 5203, 5414, 5459]
  | 6, 3 => [1, 257, 2050, 2306, 4150, 4406, 5123, 5174, 5379, 5430]
  | 6, 4 => [1, 257, 1025, 1281, 2066, 2322, 4166, 4422, 5139, 5190, 5395, 5446]
  | 6, 5 => [1, 257, 3073, 3329, 4182, 4438, 5155, 5206, 5411, 5462]
  | 6, 6 => [1, 257, 1025, 1281, 2050, 2306, 3074, 3089, 3330, 3345, 5171, 5427]
  | 6, 7 => [1, 257, 2066, 2322, 3073, 3090, 3329, 3346, 5187, 5443]
  | 6, 8 => [1, 257, 1025, 1281, 3089, 3345, 5203, 5459]
  | 6, 9 => [1, 257, 2050, 2306, 4102, 4358]
  | 6, 10 => [1, 257, 1025, 1281, 2066, 2322, 4118, 4374]
  | 6, 11 => [1, 257, 3073, 3329, 4134, 4390]
  | 6, 12 => [1, 257, 1025, 1281, 2050, 2306, 3074, 3089, 3330, 3345, 4150, 4406]
  | 6, 13 => [1, 257, 2066, 2322, 3073, 3090, 3329, 3346, 4166, 4422]
  | 6, 14 => [1, 257, 1025, 1281, 3089, 3345, 4182, 4438]
  | 6, 15 => [1, 257, 2050, 2306, 5123, 5379]
  | 6, 16 => [1, 257, 1025, 1281, 2066, 2322, 5139, 5395]
  | 6, 17 => [1, 257, 3073, 3329, 5155, 5411]
  | 6, 18 => [1, 1025, 2050, 2321, 3074, 3089, 4102, 4403, 5126, 5171]
  | 6, 19 => [1, 1281, 2066, 2305, 3073, 3090, 4118, 4419, 5142, 5187]
  | 6, 20 => [1, 1025, 2305, 2321, 3089, 3329, 4134, 4435, 5158, 5203]
  | 6, 21 => [1, 1281, 2050, 2321, 3330, 3345, 4150, 4355, 5123, 5174]
  | 6, 22 => [1, 1025, 2066, 2305, 3329, 3346, 4166, 4371, 5139, 5190]
  | 6, 23 => [1, 1281, 2305, 2321, 3073, 3345, 4182, 4387, 5155, 5206]
  | 6, 24 => [1, 1025, 2050, 2321, 3074, 3089, 4355, 4403, 5171, 5379]
  | 6, 25 => [1, 1281, 2066, 2305, 3073, 3090, 4371, 4419, 5187, 5395]
  | 6, 26 => [1, 1025, 2305, 2321, 3089, 3329, 4387, 4435, 5203, 5411]
  | 6, 27 => [1, 1281, 2050, 2321, 3330, 3345, 4102, 4403, 5382, 5427]
  | 6, 28 => [1, 1025, 2066, 2305, 3329, 3346, 4118, 4419, 5398, 5443]
  | 6, 29 => [1, 1281, 2305, 2321, 3073, 3345, 4134, 4435, 5414, 5459]
  | 6, 30 => [1, 1025, 2050, 2321, 3074, 3089, 4150, 4355, 5379, 5430]
  | 6, 31 => [1, 1281, 2066, 2305, 3073, 3090, 4166, 4371, 5395, 5446]
  | 6, 32 => [1, 1025, 2305, 2321, 3089, 3329, 4182, 4387, 5411, 5462]
  | 6, 33 => [1, 1281, 2050, 2321, 3330, 3345, 4355, 4403, 5123, 5427]
  | 6, 34 => [1, 1025, 2066, 2305, 3329, 3346, 4371, 4419, 5139, 5443]
  | 6, 35 => [1, 1281, 2305, 2321, 3073, 3345, 4387, 4435, 5155, 5459]
  | 7, 0 => [1, 257, 1025, 1281, 2050, 2306, 3076, 3332, 4100, 4113, 4145, 4356, 4369, 4401, 5128, 5154, 5218, 5384, 5410, 5474]
  | 7, 1 => [1, 257, 2066, 2322, 3092, 3348, 4097, 4116, 4129, 4353, 4372, 4385, 5144, 5170, 5234, 5400, 5426, 5490]
  | 7, 2 => [1, 257, 1025, 1281, 3108, 3364, 4113, 4132, 4145, 4369, 4388, 4401, 5122, 5160, 5186, 5378, 5416, 5442]
  | 7, 3 => [1, 257, 3124, 3380, 4097, 4129, 4148, 4353, 4385, 4404, 5138, 5176, 5202, 5394, 5432, 5458]
  | 7, 4 => [1, 257, 1025, 1281, 2050, 2306, 4113, 4145, 4369, 4401, 5154, 5192, 5218, 5410, 5448, 5474]
  | 7, 5 => [1, 257, 2066, 2322, 3076, 3332, 4129, 4385, 5170, 5208, 5234, 5426, 5464, 5490]
  | 7, 6 => [1, 257, 1025, 1281, 3092, 3348, 4145, 4401, 5122, 5186, 5224, 5378, 5442, 5480]
  | 7, 7 => [1, 257, 3108, 3364, 4097, 4353, 5138, 5202, 5240, 5394, 5458, 5496]
  | 7, 8 => [1, 257, 1025, 1281, 2050, 2306, 3124, 3380, 4113, 4369, 5154, 5218, 5410, 5474]
  | 7, 9 => [1, 257, 2066, 2322, 4097, 4129, 4353, 4385, 5170, 5234, 5426, 5490]
  | 7, 10 => [1, 257, 1025, 1281, 3076, 3332, 4100, 4113, 4145, 4356, 4369, 4401, 5186, 5442]
  | 7, 11 => [1, 257, 3092, 3348, 4097, 4116, 4129, 4353, 4372, 4385, 5202, 5458]
  | 7, 12 => [1, 257, 1025, 1281, 2050, 2306, 3108, 3364, 4113, 4132, 4145, 4369, 4388, 4401, 5218, 5474]
  | 7, 13 => [1, 257, 2066, 2322, 3124, 3380, 4097, 4129, 4148, 4353, 4385, 4404, 5234, 5490]
  | 7, 14 => [1, 257, 1025, 1281, 4113, 4145, 4369, 4401, 5122, 5378]
  | 7, 15 => [1, 257, 3076, 3332, 4129, 4385, 5138, 5394]
  | 7, 16 => [1, 257, 1025, 1281, 2050, 2306, 3092, 3348, 4145, 4401, 5154, 5410]
  | 7, 17 => [1, 257, 2066, 2322, 3108, 3364, 4097, 4353, 5170, 5426]
  | 7, 18 => [1, 257, 1025, 1281, 3124, 3380, 4113, 4369, 5122, 5186, 5378, 5442]
  | 7, 19 => [1, 257, 4097, 4129, 4353, 4385, 5138, 5202, 5394, 5458]
  | 7, 20 => [1, 1025, 2050, 3076, 3345, 3361, 3377, 4100, 4113, 4145, 4385, 5128, 5154, 5218, 5442]
  | 7, 21 => [1, 1281, 2066, 3092, 3329, 3361, 3377, 4097, 4116, 4129, 4401, 5144, 5170, 5234, 5458]
  | 7, 22 => [1, 1025, 2306, 3108, 3329, 3345, 3377, 4113, 4132, 4145, 4353, 5122, 5160, 5186, 5474]
  | 7, 23 => [1, 1281, 2322, 3124, 3329, 3345, 3361, 4097, 4129, 4148, 4369, 5138, 5176, 5202, 5490]
  | 7, 24 => [1, 1025, 2050, 3329, 3345, 3361, 3377, 4113, 4145, 4353, 4385, 5154, 5192, 5218, 5378]
  | 7, 25 => [1, 1281, 2066, 3076, 3345, 3361, 3377, 4129, 4356, 4369, 4401, 5170, 5208, 5234, 5394]
  | 7, 26 => [1, 1025, 2306, 3092, 3329, 3361, 3377, 4145, 4353, 4372, 4385, 5122, 5186, 5224, 5410]
  | 7, 27 => [1, 1281, 2322, 3108, 3329, 3345, 3377, 4097, 4369, 4388, 4401, 5138, 5202, 5240, 5426]
  | 7, 28 => [1, 1025, 2050, 3124, 3329, 3345, 3361, 4113, 4353, 4385, 4404, 5154, 5218, 5378, 5442]
  | 7, 29 => [1, 1281, 2066, 3329, 3345, 3361, 3377, 4097, 4129, 4369, 4401, 5170, 5234, 5394, 5458]
  | 7, 30 => [1, 1025, 2306, 3076, 3345, 3361, 3377, 4100, 4113, 4145, 4385, 5186, 5384, 5410, 5474]
  | 7, 31 => [1, 1281, 2322, 3092, 3329, 3361, 3377, 4097, 4116, 4129, 4401, 5202, 5400, 5426, 5490]
  | 7, 32 => [1, 1025, 2050, 3108, 3329, 3345, 3377, 4113, 4132, 4145, 4353, 5218, 5378, 5416, 5442]
  | 7, 33 => [1, 1281, 2066, 3124, 3329, 3345, 3361, 4097, 4129, 4148, 4369, 5234, 5394, 5432, 5458]
  | 7, 34 => [1, 1025, 2306, 3329, 3345, 3361, 3377, 4113, 4145, 4353, 4385, 5122, 5410, 5448, 5474]
  | 7, 35 => [1, 1281, 2322, 3076, 3345, 3361, 3377, 4129, 4356, 4369, 4401, 5138, 5426, 5464, 5490]
  | 7, 36 => [1, 1025, 2050, 3092, 3329, 3361, 3377, 4145, 4353, 4372, 4385, 5154, 5378, 5442, 5480]
  | 7, 37 => [1, 1281, 2066, 3108, 3329, 3345, 3377, 4097, 4369, 4388, 4401, 5170, 5394, 5458, 5496]
  | 7, 38 => [1, 1025, 2306, 3124, 3329, 3345, 3361, 4113, 4353, 4385, 4404, 5122, 5186, 5410, 5474]
  | 7, 39 => [1, 1281, 2322, 3329, 3345, 3361, 3377, 4097, 4129, 4369, 4401, 5138, 5202, 5426, 5490]
  | 8, 0 => [1, 257, 1025, 1281, 2058, 2314, 3082, 3089, 3121, 3153, 3185, 3217, 3338, 3345, 3377, 3409, 3441, 3473]
  | 8, 1 => [1, 257, 2074, 2330, 3073, 3098, 3105, 3137, 3169, 3201, 3329, 3354, 3361, 3393, 3425, 3457]
  | 8, 2 => [1, 257, 1025, 1281, 2090, 2346, 3089, 3114, 3121, 3153, 3185, 3217, 3345, 3370, 3377, 3409, 3441, 3473]
  | 8, 3 => [1, 257, 2106, 2362, 3073, 3105, 3130, 3137, 3169, 3201, 3329, 3361, 3386, 3393, 3425, 3457]
  | 8, 4 => [1, 257, 1025, 1281, 2122, 2378, 3089, 3121, 3146, 3153, 3185, 3217, 3345, 3377, 3402, 3409, 3441, 3473]
  | 8, 5 => [1, 257, 2138, 2394, 3073, 3105, 3137, 3162, 3169, 3201, 3329, 3361, 3393, 3418, 3425, 3457]
  | 8, 6 => [1, 257, 1025, 1281, 2154, 2410, 3089, 3121, 3153, 3178, 3185, 3217, 3345, 3377, 3409, 3434, 3441, 3473]
  | 8, 7 => [1, 257, 2170, 2426, 3073, 3105, 3137, 3169, 3194, 3201, 3329, 3361, 3393, 3425, 3450, 3457]
  | 8, 8 => [1, 257, 1025, 1281, 2186, 2442, 3089, 3121, 3153, 3185, 3210, 3217, 3345, 3377, 3409, 3441, 3466, 3473]
  | 8, 9 => [1, 257, 2202, 2458, 3073, 3105, 3137, 3169, 3201, 3226, 3329, 3361, 3393, 3425, 3457, 3482]
  | 8, 10 => [1, 257, 1025, 1281, 3089, 3121, 3153, 3185, 3217, 3345, 3377, 3409, 3441, 3473]
  | 8, 11 => [1, 257, 2058, 2314, 3105, 3137, 3169, 3201, 3361, 3393, 3425, 3457]
  | 8, 12 => [1, 257, 1025, 1281, 2074, 2330, 3121, 3153, 3185, 3217, 3377, 3409, 3441, 3473]
  | 8, 13 => [1, 257, 2090, 2346, 3073, 3137, 3169, 3201, 3329, 3393, 3425, 3457]
  | 8, 14 => [1, 257, 1025, 1281, 2106, 2362, 3089, 3153, 3185, 3217, 3345, 3409, 3441, 3473]
  | 8, 15 => [1, 257, 2122, 2378, 3073, 3105, 3169, 3201, 3329, 3361, 3425, 3457]
  | 8, 16 => [1, 257, 1025, 1281, 2138, 2394, 3089, 3121, 3185, 3217, 3345, 3377, 3441, 3473]
  | 8, 17 => [1, 257, 2154, 2410, 3073, 3105, 3137, 3201, 3329, 3361, 3393, 3457]
  | 8, 18 => [1, 257, 1025, 1281, 2170, 2426, 3089, 3121, 3153, 3217, 3345, 3377, 3409, 3473]
  | 8, 19 => [1, 257, 2186, 2442, 3073, 3105, 3137, 3169, 3329, 3361, 3393, 3425]
  | 8, 20 => [1, 257, 1025, 1281, 2202, 2458, 3089, 3121, 3153, 3185, 3345, 3377, 3409, 3441]
  | 8, 21 => [1, 257, 3073, 3105, 3137, 3169, 3201, 3329, 3361, 3393, 3425, 3457]
  | 8, 22 => [1, 1025, 2058, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3082, 3089, 3121, 3153, 3185, 3217, 3361, 3393, 3425, 3457]
  | 8, 23 => [1, 1281, 2074, 2305, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3073, 3098, 3105, 3137, 3169, 3201, 3377, 3409, 3441, 3473]
  | 8, 24 => [1, 1025, 2090, 2305, 2321, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3089, 3114, 3121, 3153, 3185, 3217, 3329, 3393, 3425, 3457]
  | 8, 25 => [1, 1281, 2106, 2305, 2321, 2337, 2369, 2385, 2401, 2417, 2433, 2449, 3073, 3105, 3130, 3137, 3169, 3201, 3345, 3409, 3441, 3473]
  | 8, 26 => [1, 1025, 2122, 2305, 2321, 2337, 2353, 2385, 2401, 2417, 2433, 2449, 3089, 3121, 3146, 3153, 3185, 3217, 3329, 3361, 3425, 3457]
  | 8, 27 => [1, 1281, 2138, 2305, 2321, 2337, 2353, 2369, 2401, 2417, 2433, 2449, 3073, 3105, 3137, 3162, 3169, 3201, 3345, 3377, 3441, 3473]
  | 8, 28 => [1, 1025, 2154, 2305, 2321, 2337, 2353, 2369, 2385, 2417, 2433, 2449, 3089, 3121, 3153, 3178, 3185, 3217, 3329, 3361, 3393, 3457]
  | 8, 29 => [1, 1281, 2170, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2433, 2449, 3073, 3105, 3137, 3169, 3194, 3201, 3345, 3377, 3409, 3473]
  | 8, 30 => [1, 1025, 2186, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2449, 3089, 3121, 3153, 3185, 3210, 3217, 3329, 3361, 3393, 3425]
  | 8, 31 => [1, 1281, 2202, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 3073, 3105, 3137, 3169, 3201, 3226, 3345, 3377, 3409, 3441]
  | 8, 32 => [1, 1025, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3089, 3121, 3153, 3185, 3217, 3329, 3361, 3393, 3425, 3457]
  | 8, 33 => [1, 1281, 2058, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3105, 3137, 3169, 3201, 3338, 3345, 3377, 3409, 3441, 3473]
  | 8, 34 => [1, 1025, 2074, 2305, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3121, 3153, 3185, 3217, 3329, 3354, 3361, 3393, 3425, 3457]
  | 8, 35 => [1, 1281, 2090, 2305, 2321, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3073, 3137, 3169, 3201, 3345, 3370, 3377, 3409, 3441, 3473]
  | 8, 36 => [1, 1025, 2106, 2305, 2321, 2337, 2369, 2385, 2401, 2417, 2433, 2449, 3089, 3153, 3185, 3217, 3329, 3361, 3386, 3393, 3425, 3457]
  | 8, 37 => [1, 1281, 2122, 2305, 2321, 2337, 2353, 2385, 2401, 2417, 2433, 2449, 3073, 3105, 3169, 3201, 3345, 3377, 3402, 3409, 3441, 3473]
  | 8, 38 => [1, 1025, 2138, 2305, 2321, 2337, 2353, 2369, 2401, 2417, 2433, 2449, 3089, 3121, 3185, 3217, 3329, 3361, 3393, 3418, 3425, 3457]
  | 8, 39 => [1, 1281, 2154, 2305, 2321, 2337, 2353, 2369, 2385, 2417, 2433, 2449, 3073, 3105, 3137, 3201, 3345, 3377, 3409, 3434, 3441, 3473]
  | 8, 40 => [1, 1025, 2170, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2433, 2449, 3089, 3121, 3153, 3217, 3329, 3361, 3393, 3425, 3450, 3457]
  | 8, 41 => [1, 1281, 2186, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2449, 3073, 3105, 3137, 3169, 3345, 3377, 3409, 3441, 3466, 3473]
  | 8, 42 => [1, 1025, 2202, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 3089, 3121, 3153, 3185, 3329, 3361, 3393, 3425, 3457, 3482]
  | 8, 43 => [1, 1281, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3073, 3105, 3137, 3169, 3201, 3345, 3377, 3409, 3441, 3473]
  | 9, 0 => [1, 257, 513, 769, 1025, 1281, 1537, 1793]
  | 9, 1 => [1, 257, 513, 769]
  | 9, 2 => [1, 513, 1025, 1537]
  | 9, 3 => [1, 513, 1281, 1793]
  | 9, 4 => [1, 257, 1025, 1281]
  | 9, 5 => [1, 257, 1537, 1793]
  | 9, 6 => [1, 769, 1025, 1793]
  | 9, 7 => [1, 769, 1281, 1537]
  | 10, 0 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2050, 2306, 2562, 2818]
  | 10, 1 => [1, 257, 513, 769, 2066, 2322, 2578, 2834]
  | 10, 2 => [1, 257, 513, 769, 1025, 1281, 1537, 1793]
  | 10, 3 => [1, 257, 513, 769]
  | 10, 4 => [1, 513, 1025, 1537, 2050, 2562]
  | 10, 5 => [1, 513, 1281, 1793, 2066, 2578]
  | 10, 6 => [1, 513, 1025, 1537, 2306, 2818]
  | 10, 7 => [1, 513, 1281, 1793, 2322, 2834]
  | 10, 8 => [1, 257, 1025, 1281, 2050, 2306]
  | 10, 9 => [1, 257, 1537, 1793, 2066, 2322]
  | 10, 10 => [1, 257, 1025, 1281, 2562, 2818]
  | 10, 11 => [1, 257, 1537, 1793, 2578, 2834]
  | 10, 12 => [1, 769, 1025, 1793, 2050, 2818]
  | 10, 13 => [1, 769, 1281, 1537, 2066, 2834]
  | 10, 14 => [1, 769, 1025, 1793, 2306, 2562]
  | 10, 15 => [1, 769, 1281, 1537, 2322, 2578]
  | 11, 0 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2050, 2306, 2562, 2818, 3074, 3089, 3330, 3345, 3586, 3601, 3842, 3857]
  | 11, 1 => [1, 257, 513, 769, 2066, 2322, 2578, 2834, 3073, 3090, 3329, 3346, 3585, 3602, 3841, 3858]
  | 11, 2 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 3089, 3345, 3601, 3857]
  | 11, 3 => [1, 257, 513, 769, 2050, 2306, 2562, 2818]
  | 11, 4 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2066, 2322, 2578, 2834]
  | 11, 5 => [1, 257, 513, 769, 3073, 3329, 3585, 3841]
  | 11, 6 => [1, 513, 1025, 1537, 2050, 2321, 2562, 2833, 3074, 3089, 3586, 3601]
  | 11, 7 => [1, 513, 1281, 1793, 2066, 2305, 2578, 2817, 3073, 3090, 3585, 3602]
  | 11, 8 => [1, 513, 1025, 1537, 2305, 2321, 2817, 2833, 3089, 3329, 3601, 3841]
  | 11, 9 => [1, 513, 1281, 1793, 2050, 2321, 2562, 2833, 3330, 3345, 3842, 3857]
  | 11, 10 => [1, 513, 1025, 1537, 2066, 2305, 2578, 2817, 3329, 3346, 3841, 3858]
  | 11, 11 => [1, 513, 1281, 1793, 2305, 2321, 2817, 2833, 3073, 3345, 3585, 3857]
  | 11, 12 => [1, 257, 1025, 1281, 2050, 2306, 2577, 2833, 3074, 3089, 3330, 3345]
  | 11, 13 => [1, 257, 1537, 1793, 2066, 2322, 2561, 2817, 3073, 3090, 3329, 3346]
  | 11, 14 => [1, 257, 1025, 1281, 2561, 2577, 2817, 2833, 3089, 3345, 3585, 3841]
  | 11, 15 => [1, 257, 1537, 1793, 2050, 2306, 2577, 2833, 3586, 3601, 3842, 3857]
  | 11, 16 => [1, 257, 1025, 1281, 2066, 2322, 2561, 2817, 3585, 3602, 3841, 3858]
  | 11, 17 => [1, 257, 1537, 1793, 2561, 2577, 2817, 2833, 3073, 3329, 3601, 3857]
  | 11, 18 => [1, 769, 1025, 1793, 2050, 2321, 2577, 2818, 3074, 3089, 3842, 3857]
  | 11, 19 => [1, 769, 1281, 1537, 2066, 2305, 2561, 2834, 3073, 3090, 3841, 3858]
  | 11, 20 => [1, 769, 1025, 1793, 2305, 2321, 2561, 2577, 3089, 3329, 3585, 3857]
  | 11, 21 => [1, 769, 1281, 1537, 2050, 2321, 2577, 2818, 3330, 3345, 3586, 3601]
  | 11, 22 => [1, 769, 1025, 1793, 2066, 2305, 2561, 2834, 3329, 3346, 3585, 3602]
  | 11, 23 => [1, 769, 1281, 1537, 2305, 2321, 2561, 2577, 3073, 3345, 3601, 3841]
  | 12, 0 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2050, 2306, 2562, 2818, 3076, 3332, 3588, 3844]
  | 12, 1 => [1, 257, 513, 769, 2066, 2322, 2578, 2834, 3092, 3348, 3604, 3860]
  | 12, 2 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 3108, 3364, 3620, 3876]
  | 12, 3 => [1, 257, 513, 769, 3124, 3380, 3636, 3892]
  | 12, 4 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2050, 2306, 2562, 2818]
  | 12, 5 => [1, 257, 513, 769, 2066, 2322, 2578, 2834]
  | 12, 6 => [1, 257, 513, 769, 1025, 1281, 1537, 1793]
  | 12, 7 => [1, 257, 513, 769]
  | 12, 8 => [1, 513, 1025, 1537, 2050, 2562, 3076, 3588]
  | 12, 9 => [1, 513, 1281, 1793, 2066, 2578, 3092, 3604]
  | 12, 10 => [1, 513, 1025, 1537, 2306, 2818, 3108, 3620]
  | 12, 11 => [1, 513, 1281, 1793, 2322, 2834, 3124, 3636]
  | 12, 12 => [1, 513, 1025, 1537, 2050, 2562, 3332, 3844]
  | 12, 13 => [1, 513, 1281, 1793, 2066, 2578, 3348, 3860]
  | 12, 14 => [1, 513, 1025, 1537, 2306, 2818, 3364, 3876]
  | 12, 15 => [1, 513, 1281, 1793, 2322, 2834, 3380, 3892]
  | 12, 16 => [1, 257, 1025, 1281, 2050, 2306, 3076, 3332]
  | 12, 17 => [1, 257, 1537, 1793, 2066, 2322, 3092, 3348]
  | 12, 18 => [1, 257, 1025, 1281, 2562, 2818, 3108, 3364]
  | 12, 19 => [1, 257, 1537, 1793, 2578, 2834, 3124, 3380]
  | 12, 20 => [1, 257, 1025, 1281, 2050, 2306, 3588, 3844]
  | 12, 21 => [1, 257, 1537, 1793, 2066, 2322, 3604, 3860]
  | 12, 22 => [1, 257, 1025, 1281, 2562, 2818, 3620, 3876]
  | 12, 23 => [1, 257, 1537, 1793, 2578, 2834, 3636, 3892]
  | 12, 24 => [1, 769, 1025, 1793, 2050, 2818, 3076, 3844]
  | 12, 25 => [1, 769, 1281, 1537, 2066, 2834, 3092, 3860]
  | 12, 26 => [1, 769, 1025, 1793, 2306, 2562, 3108, 3876]
  | 12, 27 => [1, 769, 1281, 1537, 2322, 2578, 3124, 3892]
  | 12, 28 => [1, 769, 1025, 1793, 2050, 2818, 3332, 3588]
  | 12, 29 => [1, 769, 1281, 1537, 2066, 2834, 3348, 3604]
  | 12, 30 => [1, 769, 1025, 1793, 2306, 2562, 3364, 3620]
  | 12, 31 => [1, 769, 1281, 1537, 2322, 2578, 3380, 3636]
  | 13, 0 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2052, 2308, 2564, 2820, 3076, 3089, 3121, 3332, 3345, 3377, 3588, 3601, 3633, 3844, 3857, 3889]
  | 13, 1 => [1, 257, 513, 769, 2068, 2324, 2580, 2836, 3073, 3092, 3105, 3329, 3348, 3361, 3585, 3604, 3617, 3841, 3860, 3873]
  | 13, 2 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2084, 2340, 2596, 2852, 3089, 3108, 3121, 3345, 3364, 3377, 3601, 3620, 3633, 3857, 3876, 3889]
  | 13, 3 => [1, 257, 513, 769, 2100, 2356, 2612, 2868, 3073, 3105, 3124, 3329, 3361, 3380, 3585, 3617, 3636, 3841, 3873, 3892]
  | 13, 4 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 3089, 3121, 3345, 3377, 3601, 3633, 3857, 3889]
  | 13, 5 => [1, 257, 513, 769, 2052, 2308, 2564, 2820, 3105, 3361, 3617, 3873]
  | 13, 6 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2068, 2324, 2580, 2836, 3121, 3377, 3633, 3889]
  | 13, 7 => [1, 257, 513, 769, 2084, 2340, 2596, 2852, 3073, 3329, 3585, 3841]
  | 13, 8 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2100, 2356, 2612, 2868, 3089, 3345, 3601, 3857]
  | 13, 9 => [1, 257, 513, 769, 3073, 3105, 3329, 3361, 3585, 3617, 3841, 3873]
  | 13, 10 => [1, 513, 1025, 1537, 2052, 2321, 2337, 2353, 2564, 2833, 2849, 2865, 3076, 3089, 3121, 3361, 3588, 3601, 3633, 3873]
  | 13, 11 => [1, 513, 1281, 1793, 2068, 2305, 2337, 2353, 2580, 2817, 2849, 2865, 3073, 3092, 3105, 3377, 3585, 3604, 3617, 3889]
  | 13, 12 => [1, 513, 1025, 1537, 2084, 2305, 2321, 2353, 2596, 2817, 2833, 2865, 3089, 3108, 3121, 3329, 3601, 3620, 3633, 3841]
  | 13, 13 => [1, 513, 1281, 1793, 2100, 2305, 2321, 2337, 2612, 2817, 2833, 2849, 3073, 3105, 3124, 3345, 3585, 3617, 3636, 3857]
  | 13, 14 => [1, 513, 1025, 1537, 2305, 2321, 2337, 2353, 2817, 2833, 2849, 2865, 3089, 3121, 3329, 3361, 3601, 3633, 3841, 3873]
  | 13, 15 => [1, 513, 1281, 1793, 2052, 2321, 2337, 2353, 2564, 2833, 2849, 2865, 3105, 3332, 3345, 3377, 3617, 3844, 3857, 3889]
  | 13, 16 => [1, 513, 1025, 1537, 2068, 2305, 2337, 2353, 2580, 2817, 2849, 2865, 3121, 3329, 3348, 3361, 3633, 3841, 3860, 3873]
  | 13, 17 => [1, 513, 1281, 1793, 2084, 2305, 2321, 2353, 2596, 2817, 2833, 2865, 3073, 3345, 3364, 3377, 3585, 3857, 3876, 3889]
  | 13, 18 => [1, 513, 1025, 1537, 2100, 2305, 2321, 2337, 2612, 2817, 2833, 2849, 3089, 3329, 3361, 3380, 3601, 3841, 3873, 3892]
  | 13, 19 => [1, 513, 1281, 1793, 2305, 2321, 2337, 2353, 2817, 2833, 2849, 2865, 3073, 3105, 3345, 3377, 3585, 3617, 3857, 3889]
  | 13, 20 => [1, 257, 1025, 1281, 2052, 2308, 2577, 2593, 2609, 2833, 2849, 2865, 3076, 3089, 3121, 3332, 3345, 3377, 3617, 3873]
  | 13, 21 => [1, 257, 1537, 1793, 2068, 2324, 2561, 2593, 2609, 2817, 2849, 2865, 3073, 3092, 3105, 3329, 3348, 3361, 3633, 3889]
  | 13, 22 => [1, 257, 1025, 1281, 2084, 2340, 2561, 2577, 2609, 2817, 2833, 2865, 3089, 3108, 3121, 3345, 3364, 3377, 3585, 3841]
  | 13, 23 => [1, 257, 1537, 1793, 2100, 2356, 2561, 2577, 2593, 2817, 2833, 2849, 3073, 3105, 3124, 3329, 3361, 3380, 3601, 3857]
  | 13, 24 => [1, 257, 1025, 1281, 2561, 2577, 2593, 2609, 2817, 2833, 2849, 2865, 3089, 3121, 3345, 3377, 3585, 3617, 3841, 3873]
  | 13, 25 => [1, 257, 1537, 1793, 2052, 2308, 2577, 2593, 2609, 2833, 2849, 2865, 3105, 3361, 3588, 3601, 3633, 3844, 3857, 3889]
  | 13, 26 => [1, 257, 1025, 1281, 2068, 2324, 2561, 2593, 2609, 2817, 2849, 2865, 3121, 3377, 3585, 3604, 3617, 3841, 3860, 3873]
  | 13, 27 => [1, 257, 1537, 1793, 2084, 2340, 2561, 2577, 2609, 2817, 2833, 2865, 3073, 3329, 3601, 3620, 3633, 3857, 3876, 3889]
  | 13, 28 => [1, 257, 1025, 1281, 2100, 2356, 2561, 2577, 2593, 2817, 2833, 2849, 3089, 3345, 3585, 3617, 3636, 3841, 3873, 3892]
  | 13, 29 => [1, 257, 1537, 1793, 2561, 2577, 2593, 2609, 2817, 2833, 2849, 2865, 3073, 3105, 3329, 3361, 3601, 3633, 3857, 3889]
  | 13, 30 => [1, 769, 1025, 1793, 2052, 2321, 2337, 2353, 2577, 2593, 2609, 2820, 3076, 3089, 3121, 3361, 3617, 3844, 3857, 3889]
  | 13, 31 => [1, 769, 1281, 1537, 2068, 2305, 2337, 2353, 2561, 2593, 2609, 2836, 3073, 3092, 3105, 3377, 3633, 3841, 3860, 3873]
  | 13, 32 => [1, 769, 1025, 1793, 2084, 2305, 2321, 2353, 2561, 2577, 2609, 2852, 3089, 3108, 3121, 3329, 3585, 3857, 3876, 3889]
  | 13, 33 => [1, 769, 1281, 1537, 2100, 2305, 2321, 2337, 2561, 2577, 2593, 2868, 3073, 3105, 3124, 3345, 3601, 3841, 3873, 3892]
  | 13, 34 => [1, 769, 1025, 1793, 2305, 2321, 2337, 2353, 2561, 2577, 2593, 2609, 3089, 3121, 3329, 3361, 3585, 3617, 3857, 3889]
  | 13, 35 => [1, 769, 1281, 1537, 2052, 2321, 2337, 2353, 2577, 2593, 2609, 2820, 3105, 3332, 3345, 3377, 3588, 3601, 3633, 3873]
  | 13, 36 => [1, 769, 1025, 1793, 2068, 2305, 2337, 2353, 2561, 2593, 2609, 2836, 3121, 3329, 3348, 3361, 3585, 3604, 3617, 3889]
  | 13, 37 => [1, 769, 1281, 1537, 2084, 2305, 2321, 2353, 2561, 2577, 2609, 2852, 3073, 3345, 3364, 3377, 3601, 3620, 3633, 3841]
  | 13, 38 => [1, 769, 1025, 1793, 2100, 2305, 2321, 2337, 2561, 2577, 2593, 2868, 3089, 3329, 3361, 3380, 3585, 3617, 3636, 3857]
  | 13, 39 => [1, 769, 1281, 1537, 2305, 2321, 2337, 2353, 2561, 2577, 2593, 2609, 3073, 3105, 3345, 3377, 3601, 3633, 3841, 3873]
  | 14, 0 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2050, 2306, 2562, 2818, 3074, 3330, 3586, 3842, 4098, 4113, 4354, 4369, 4610, 4625, 4866, 4881, 5124, 5154, 5380, 5410, 5636, 5666, 5892, 5922]
  | 14, 1 => [1, 257, 513, 769, 2066, 2322, 2578, 2834, 3090, 3346, 3602, 3858, 4097, 4114, 4353, 4370, 4609, 4626, 4865, 4882, 5140, 5170, 5396, 5426, 5652, 5682, 5908, 5938]
  | 14, 2 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 4113, 4369, 4625, 4881, 5122, 5156, 5378, 5412, 5634, 5668, 5890, 5924]
  | 14, 3 => [1, 257, 513, 769, 2050, 2306, 2562, 2818, 5138, 5172, 5394, 5428, 5650, 5684, 5906, 5940]
  | 14, 4 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2066, 2322, 2578, 2834, 3074, 3330, 3586, 3842, 5154, 5410, 5666, 5922]
  | 14, 5 => [1, 257, 513, 769, 3090, 3346, 3602, 3858, 4097, 4353, 4609, 4865, 5170, 5426, 5682, 5938]
  | 14, 6 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2050, 2306, 2562, 2818, 4098, 4113, 4354, 4369, 4610, 4625, 4866, 4881]
  | 14, 7 => [1, 257, 513, 769, 2066, 2322, 2578, 2834, 4097, 4114, 4353, 4370, 4609, 4626, 4865, 4882]
  | 14, 8 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 3074, 3330, 3586, 3842, 4113, 4369, 4625, 4881]
  | 14, 9 => [1, 257, 513, 769, 2050, 2306, 2562, 2818, 3090, 3346, 3602, 3858]
  | 14, 10 => [1, 257, 513, 769, 1025, 1281, 1537, 1793, 2066, 2322, 2578, 2834, 5122, 5378, 5634, 5890]
  | 14, 11 => [1, 257, 513, 769, 4097, 4353, 4609, 4865, 5138, 5394, 5650, 5906]
  | 14, 12 => [1, 513, 1025, 1537, 2050, 2321, 2562, 2833, 3074, 3586, 4098, 4113, 4610, 4625, 5124, 5154, 5636, 5666]
  | 14, 13 => [1, 513, 1281, 1793, 2066, 2305, 2578, 2817, 3090, 3602, 4097, 4114, 4609, 4626, 5140, 5170, 5652, 5682]
  | 14, 14 => [1, 513, 1025, 1537, 2305, 2321, 2817, 2833, 3330, 3842, 4113, 4353, 4625, 4865, 5122, 5156, 5634, 5668]
  | 14, 15 => [1, 513, 1281, 1793, 2050, 2321, 2562, 2833, 3346, 3858, 4354, 4369, 4866, 4881, 5138, 5172, 5650, 5684]
  | 14, 16 => [1, 513, 1025, 1537, 2066, 2305, 2578, 2817, 3074, 3586, 4353, 4370, 4865, 4882, 5154, 5378, 5666, 5890]
  | 14, 17 => [1, 513, 1281, 1793, 2305, 2321, 2817, 2833, 3090, 3602, 4097, 4369, 4609, 4881, 5170, 5394, 5682, 5906]
  | 14, 18 => [1, 513, 1025, 1537, 2050, 2321, 2562, 2833, 3330, 3842, 4098, 4113, 4610, 4625, 5380, 5410, 5892, 5922]
  | 14, 19 => [1, 513, 1281, 1793, 2066, 2305, 2578, 2817, 3346, 3858, 4097, 4114, 4609, 4626, 5396, 5426, 5908, 5938]
  | 14, 20 => [1, 513, 1025, 1537, 2305, 2321, 2817, 2833, 3074, 3586, 4113, 4353, 4625, 4865, 5378, 5412, 5890, 5924]
  | 14, 21 => [1, 513, 1281, 1793, 2050, 2321, 2562, 2833, 3090, 3602, 4354, 4369, 4866, 4881, 5394, 5428, 5906, 5940]
  | 14, 22 => [1, 513, 1025, 1537, 2066, 2305, 2578, 2817, 3330, 3842, 4353, 4370, 4865, 4882, 5122, 5410, 5634, 5922]
  | 14, 23 => [1, 513, 1281, 1793, 2305, 2321, 2817, 2833, 3346, 3858, 4097, 4369, 4609, 4881, 5138, 5426, 5650, 5938]
  | 14, 24 => [1, 257, 1025, 1281, 2050, 2306, 2577, 2833, 3074, 3330, 4098, 4113, 4354, 4369, 5124, 5154, 5380, 5410]
  | 14, 25 => [1, 257, 1537, 1793, 2066, 2322, 2561, 2817, 3090, 3346, 4097, 4114, 4353, 4370, 5140, 5170, 5396, 5426]
  | 14, 26 => [1, 257, 1025, 1281, 2561, 2577, 2817, 2833, 3586, 3842, 4113, 4369, 4609, 4865, 5122, 5156, 5378, 5412]
  | 14, 27 => [1, 257, 1537, 1793, 2050, 2306, 2577, 2833, 3602, 3858, 4610, 4625, 4866, 4881, 5138, 5172, 5394, 5428]
  | 14, 28 => [1, 257, 1025, 1281, 2066, 2322, 2561, 2817, 3074, 3330, 4609, 4626, 4865, 4882, 5154, 5410, 5634, 5890]
  | 14, 29 => [1, 257, 1537, 1793, 2561, 2577, 2817, 2833, 3090, 3346, 4097, 4353, 4625, 4881, 5170, 5426, 5650, 5906]
  | 14, 30 => [1, 257, 1025, 1281, 2050, 2306, 2577, 2833, 3586, 3842, 4098, 4113, 4354, 4369, 5636, 5666, 5892, 5922]
  | 14, 31 => [1, 257, 1537, 1793, 2066, 2322, 2561, 2817, 3602, 3858, 4097, 4114, 4353, 4370, 5652, 5682, 5908, 5938]
  | 14, 32 => [1, 257, 1025, 1281, 2561, 2577, 2817, 2833, 3074, 3330, 4113, 4369, 4609, 4865, 5634, 5668, 5890, 5924]
  | 14, 33 => [1, 257, 1537, 1793, 2050, 2306, 2577, 2833, 3090, 3346, 4610, 4625, 4866, 4881, 5650, 5684, 5906, 5940]
  | 14, 34 => [1, 257, 1025, 1281, 2066, 2322, 2561, 2817, 3586, 3842, 4609, 4626, 4865, 4882, 5122, 5378, 5666, 5922]
  | 14, 35 => [1, 257, 1537, 1793, 2561, 2577, 2817, 2833, 3602, 3858, 4097, 4353, 4625, 4881, 5138, 5394, 5682, 5938]
  | 14, 36 => [1, 769, 1025, 1793, 2050, 2321, 2577, 2818, 3074, 3842, 4098, 4113, 4866, 4881, 5124, 5154, 5892, 5922]
  | 14, 37 => [1, 769, 1281, 1537, 2066, 2305, 2561, 2834, 3090, 3858, 4097, 4114, 4865, 4882, 5140, 5170, 5908, 5938]
  | 14, 38 => [1, 769, 1025, 1793, 2305, 2321, 2561, 2577, 3330, 3586, 4113, 4353, 4609, 4881, 5122, 5156, 5890, 5924]
  | 14, 39 => [1, 769, 1281, 1537, 2050, 2321, 2577, 2818, 3346, 3602, 4354, 4369, 4610, 4625, 5138, 5172, 5906, 5940]
  | 14, 40 => [1, 769, 1025, 1793, 2066, 2305, 2561, 2834, 3074, 3842, 4353, 4370, 4609, 4626, 5154, 5378, 5634, 5922]
  | 14, 41 => [1, 769, 1281, 1537, 2305, 2321, 2561, 2577, 3090, 3858, 4097, 4369, 4625, 4865, 5170, 5394, 5650, 5938]
  | 14, 42 => [1, 769, 1025, 1793, 2050, 2321, 2577, 2818, 3330, 3586, 4098, 4113, 4866, 4881, 5380, 5410, 5636, 5666]
  | 14, 43 => [1, 769, 1281, 1537, 2066, 2305, 2561, 2834, 3346, 3602, 4097, 4114, 4865, 4882, 5396, 5426, 5652, 5682]
  | 14, 44 => [1, 769, 1025, 1793, 2305, 2321, 2561, 2577, 3074, 3842, 4113, 4353, 4609, 4881, 5378, 5412, 5634, 5668]
  | 14, 45 => [1, 769, 1281, 1537, 2050, 2321, 2577, 2818, 3090, 3858, 4354, 4369, 4610, 4625, 5394, 5428, 5650, 5684]
  | 14, 46 => [1, 769, 1025, 1793, 2066, 2305, 2561, 2834, 3330, 3586, 4353, 4370, 4609, 4626, 5122, 5410, 5666, 5890]
  | 14, 47 => [1, 769, 1281, 1537, 2305, 2321, 2561, 2577, 3346, 3602, 4097, 4369, 4625, 4865, 5138, 5426, 5682, 5906]
  | _, _ => []

def negative20 : ℕ → ℕ → List ℕ
  | 0, 0 => []
  | 0, 1 => [1025, 1281]
  | 0, 2 => [2050, 2306]
  | 0, 3 => [1025, 1281, 2066, 2322]
  | 0, 4 => [257, 1281, 2306]
  | 0, 5 => [257, 1025, 2322]
  | 0, 6 => [257, 1281, 2050]
  | 0, 7 => [257, 1025, 2066]
  | 1, 0 => [2065, 2321]
  | 1, 1 => [1025, 1281, 2049, 2305]
  | 1, 2 => [2049, 2065, 2305, 2321, 3073, 3329]
  | 1, 3 => [1025, 1281, 2065, 2321, 3074, 3089, 3330, 3345]
  | 1, 4 => [2049, 2305, 3073, 3090, 3329, 3346]
  | 1, 5 => [1025, 1281, 2049, 2065, 2305, 2321, 3089, 3345]
  | 1, 6 => [257, 1281, 2065, 2306, 3330, 3345]
  | 1, 7 => [257, 1025, 2049, 2322, 3329, 3346]
  | 1, 8 => [257, 1281, 2049, 2065, 3073, 3345]
  | 1, 9 => [257, 1025, 2065, 2306, 3074, 3089]
  | 1, 10 => [257, 1281, 2049, 2322, 3073, 3090]
  | 1, 11 => [257, 1025, 2049, 2065, 3089, 3329]
  | 2, 0 => [2065, 2081, 2097, 2321, 2337, 2353, 3105, 3361]
  | 2, 1 => [1025, 1281, 2049, 2081, 2097, 2305, 2337, 2353, 3121, 3377]
  | 2, 2 => [2049, 2065, 2097, 2305, 2321, 2353, 3073, 3329]
  | 2, 3 => [1025, 1281, 2049, 2065, 2081, 2305, 2321, 2337, 3089, 3345]
  | 2, 4 => [2049, 2065, 2081, 2097, 2305, 2321, 2337, 2353, 3073, 3105, 3329, 3361]
  | 2, 5 => [1025, 1281, 2065, 2081, 2097, 2321, 2337, 2353, 3076, 3089, 3121, 3332, 3345, 3377]
  | 2, 6 => [2049, 2081, 2097, 2305, 2337, 2353, 3073, 3092, 3105, 3329, 3348, 3361]
  | 2, 7 => [1025, 1281, 2049, 2065, 2097, 2305, 2321, 2353, 3089, 3108, 3121, 3345, 3364, 3377]
  | 2, 8 => [2049, 2065, 2081, 2305, 2321, 2337, 3073, 3105, 3124, 3329, 3361, 3380]
  | 2, 9 => [1025, 1281, 2049, 2065, 2081, 2097, 2305, 2321, 2337, 2353, 3089, 3121, 3345, 3377]
  | 2, 10 => [257, 1281, 2065, 2081, 2097, 2308, 3105, 3332, 3345, 3377]
  | 2, 11 => [257, 1025, 2049, 2081, 2097, 2324, 3121, 3329, 3348, 3361]
  | 2, 12 => [257, 1281, 2049, 2065, 2097, 2340, 3073, 3345, 3364, 3377]
  | 2, 13 => [257, 1025, 2049, 2065, 2081, 2356, 3089, 3329, 3361, 3380]
  | 2, 14 => [257, 1281, 2049, 2065, 2081, 2097, 3073, 3105, 3345, 3377]
  | 2, 15 => [257, 1025, 2065, 2081, 2097, 2308, 3076, 3089, 3121, 3361]
  | 2, 16 => [257, 1281, 2049, 2081, 2097, 2324, 3073, 3092, 3105, 3377]
  | 2, 17 => [257, 1025, 2049, 2065, 2097, 2340, 3089, 3108, 3121, 3329]
  | 2, 18 => [257, 1281, 2049, 2065, 2081, 2356, 3073, 3105, 3124, 3345]
  | 2, 19 => [257, 1025, 2049, 2065, 2081, 2097, 3089, 3121, 3329, 3361]
  | 3, 0 => [2065, 2321]
  | 3, 1 => [1025, 1281, 2049, 2305]
  | 3, 2 => [2049, 2065, 2305, 2321, 3074, 3330, 4097, 4353]
  | 3, 3 => [1025, 1281, 2065, 2321, 3090, 3346, 4098, 4113, 4354, 4369]
  | 3, 4 => [2049, 2305, 4097, 4114, 4353, 4370, 5122, 5378]
  | 3, 5 => [1025, 1281, 2049, 2065, 2305, 2321, 4113, 4369, 5138, 5394]
  | 3, 6 => [2065, 2321, 3074, 3330, 5124, 5154, 5380, 5410]
  | 3, 7 => [1025, 1281, 2049, 2305, 3090, 3346, 5140, 5170, 5396, 5426]
  | 3, 8 => [2049, 2065, 2305, 2321, 4097, 4353, 5122, 5156, 5378, 5412]
  | 3, 9 => [1025, 1281, 2065, 2321, 4098, 4113, 4354, 4369, 5138, 5172, 5394, 5428]
  | 3, 10 => [2049, 2305, 3074, 3330, 4097, 4114, 4353, 4370, 5154, 5410]
  | 3, 11 => [1025, 1281, 2049, 2065, 2305, 2321, 3090, 3346, 4113, 4369, 5170, 5426]
  | 3, 12 => [257, 1281, 2065, 2306, 3330, 4354, 4369, 5380, 5410]
  | 3, 13 => [257, 1025, 2049, 2322, 3346, 4353, 4370, 5396, 5426]
  | 3, 14 => [257, 1281, 2049, 2065, 3074, 4097, 4369, 5378, 5412]
  | 3, 15 => [257, 1025, 2065, 2306, 3090, 4098, 4113, 5394, 5428]
  | 3, 16 => [257, 1281, 2049, 2322, 3330, 4097, 4114, 5122, 5410]
  | 3, 17 => [257, 1025, 2049, 2065, 3346, 4113, 4353, 5138, 5426]
  | 3, 18 => [257, 1281, 2065, 2306, 3074, 4354, 4369, 5124, 5154]
  | 3, 19 => [257, 1025, 2049, 2322, 3090, 4353, 4370, 5140, 5170]
  | 3, 20 => [257, 1281, 2049, 2065, 3330, 4097, 4369, 5122, 5156]
  | 3, 21 => [257, 1025, 2065, 2306, 3346, 4098, 4113, 5138, 5172]
  | 3, 22 => [257, 1281, 2049, 2322, 3074, 4097, 4114, 5154, 5378]
  | 3, 23 => [257, 1025, 2049, 2065, 3090, 4113, 4353, 5170, 5394]
  | 4, 0 => []
  | 4, 1 => [1025, 1281]
  | 4, 2 => [2050, 2306]
  | 4, 3 => [1025, 1281, 2066, 2322]
  | 4, 4 => [3076, 3332]
  | 4, 5 => [1025, 1281, 3092, 3348]
  | 4, 6 => [2050, 2306, 3108, 3364]
  | 4, 7 => [1025, 1281, 2066, 2322, 3124, 3380]
  | 4, 8 => [4104, 4360]
  | 4, 9 => [1025, 1281, 4120, 4376]
  | 4, 10 => [2050, 2306, 4136, 4392]
  | 4, 11 => [1025, 1281, 2066, 2322, 4152, 4408]
  | 4, 12 => [3076, 3332, 4168, 4424]
  | 4, 13 => [1025, 1281, 3092, 3348, 4184, 4440]
  | 4, 14 => [2050, 2306, 3108, 3364, 4200, 4456]
  | 4, 15 => [1025, 1281, 2066, 2322, 3124, 3380, 4216, 4472]
  | 4, 16 => [257, 1281, 2306, 3332, 4360]
  | 4, 17 => [257, 1025, 2322, 3348, 4376]
  | 4, 18 => [257, 1281, 2050, 3364, 4392]
  | 4, 19 => [257, 1025, 2066, 3380, 4408]
  | 4, 20 => [257, 1281, 2306, 3076, 4424]
  | 4, 21 => [257, 1025, 2322, 3092, 4440]
  | 4, 22 => [257, 1281, 2050, 3108, 4456]
  | 4, 23 => [257, 1025, 2066, 3124, 4472]
  | 4, 24 => [257, 1281, 2306, 3332, 4104]
  | 4, 25 => [257, 1025, 2322, 3348, 4120]
  | 4, 26 => [257, 1281, 2050, 3364, 4136]
  | 4, 27 => [257, 1025, 2066, 3380, 4152]
  | 4, 28 => [257, 1281, 2306, 3076, 4168]
  | 4, 29 => [257, 1025, 2322, 3092, 4184]
  | 4, 30 => [257, 1281, 2050, 3108, 4200]
  | 4, 31 => [257, 1025, 2066, 3124, 4216]
  | 5, 0 => []
  | 5, 1 => [2049, 2305, 3073, 3329, 7170, 7426, 9234, 9490]
  | 5, 2 => [5122, 5378, 6146, 6402, 8194, 8450, 9218, 9474]
  | 5, 3 => [2049, 2305, 3073, 3329, 5138, 5394, 6162, 6418, 7170, 7426, 8210, 8466]
  | 5, 4 => [1025, 1281, 3073, 3329, 8194, 8450]
  | 5, 5 => [1025, 1281, 2049, 2305, 6146, 6402, 7186, 7442, 8210, 8466]
  | 5, 6 => [1025, 1281, 3073, 3329, 5122, 5378, 6162, 6418, 9234, 9490]
  | 5, 7 => [1025, 1281, 2049, 2305, 5138, 5394, 7186, 7442, 9218, 9474]
  | 5, 8 => [4098, 4354, 6146, 6402, 7170, 7426, 9218, 9474]
  | 5, 9 => [2049, 2305, 3073, 3329, 4098, 4354, 6162, 6418]
  | 5, 10 => [4098, 4354, 5122, 5378, 7170, 7426, 8194, 8450]
  | 5, 11 => [2049, 2305, 3073, 3329, 4098, 4354, 5138, 5394, 8210, 8466, 9234, 9490]
  | 5, 12 => [1025, 1281, 3073, 3329, 4114, 4370, 6162, 6418, 7186, 7442, 8194, 8450, 9234, 9490]
  | 5, 13 => [1025, 1281, 2049, 2305, 4114, 4370, 8210, 8466, 9218, 9474]
  | 5, 14 => [1025, 1281, 3073, 3329, 4114, 4370, 5122, 5378, 7186, 7442]
  | 5, 15 => [1025, 1281, 2049, 2305, 4114, 4370, 5138, 5394, 6146, 6402]
  | 5, 16 => [257, 1281, 2305, 3329, 4354, 5378, 6402, 7426, 8450, 9474]
  | 5, 17 => [257, 1281, 2049, 3073, 4354, 5394, 6418, 7170, 8466, 9234]
  | 5, 18 => [257, 1281, 2305, 3329, 4354, 5122, 6146, 7426, 8194, 9218]
  | 5, 19 => [257, 1281, 2049, 3073, 4354, 5138, 6162, 7170, 8210, 9490]
  | 5, 20 => [257, 1025, 2305, 3073, 4370, 5378, 6418, 7442, 8194, 9490]
  | 5, 21 => [257, 1025, 2049, 3329, 4370, 5394, 6146, 7186, 8210, 9474]
  | 5, 22 => [257, 1025, 2305, 3073, 4370, 5122, 6162, 7442, 8450, 9234]
  | 5, 23 => [257, 1025, 2049, 3329, 4370, 5138, 6402, 7186, 8466, 9218]
  | 5, 24 => [257, 1281, 2305, 3329, 4098, 5378, 6146, 7170, 8450, 9218]
  | 5, 25 => [257, 1281, 2049, 3073, 4098, 5394, 6162, 7426, 8466, 9490]
  | 5, 26 => [257, 1281, 2305, 3329, 4098, 5122, 6402, 7170, 8194, 9474]
  | 5, 27 => [257, 1281, 2049, 3073, 4098, 5138, 6418, 7426, 8210, 9234]
  | 5, 28 => [257, 1025, 2305, 3073, 4114, 5378, 6162, 7186, 8194, 9234]
  | 5, 29 => [257, 1025, 2049, 3329, 4114, 5394, 6402, 7442, 8210, 9218]
  | 5, 30 => [257, 1025, 2305, 3073, 4114, 5122, 6418, 7186, 8450, 9490]
  | 5, 31 => [257, 1025, 2049, 3329, 4114, 5138, 6146, 7442, 8466, 9474]
  | 6, 0 => [2065, 2321, 4147, 4403]
  | 6, 1 => [1025, 1281, 2049, 2305, 4163, 4419]
  | 6, 2 => [2049, 2065, 2305, 2321, 3073, 3329, 4179, 4435]
  | 6, 3 => [1025, 1281, 2065, 2321, 3074, 3089, 3330, 3345, 4099, 4355]
  | 6, 4 => [2049, 2305, 3073, 3090, 3329, 3346, 4115, 4371]
  | 6, 5 => [1025, 1281, 2049, 2065, 2305, 2321, 3089, 3345, 4131, 4387]
  | 6, 6 => [2065, 2321, 4099, 4147, 4355, 4403, 5123, 5379]
  | 6, 7 => [1025, 1281, 2049, 2305, 4115, 4163, 4371, 4419, 5139, 5395]
  | 6, 8 => [2049, 2065, 2305, 2321, 3073, 3329, 4131, 4179, 4387, 4435, 5155, 5411]
  | 6, 9 => [1025, 1281, 2065, 2321, 3074, 3089, 3330, 3345, 4147, 4403, 5126, 5171, 5382, 5427]
  | 6, 10 => [2049, 2305, 3073, 3090, 3329, 3346, 4163, 4419, 5142, 5187, 5398, 5443]
  | 6, 11 => [1025, 1281, 2049, 2065, 2305, 2321, 3089, 3345, 4179, 4435, 5158, 5203, 5414, 5459]
  | 6, 12 => [2065, 2321, 4099, 4355, 5123, 5174, 5379, 5430]
  | 6, 13 => [1025, 1281, 2049, 2305, 4115, 4371, 5139, 5190, 5395, 5446]
  | 6, 14 => [2049, 2065, 2305, 2321, 3073, 3329, 4131, 4387, 5155, 5206, 5411, 5462]
  | 6, 15 => [1025, 1281, 2065, 2321, 3074, 3089, 3330, 3345, 4099, 4147, 4355, 4403, 5171, 5427]
  | 6, 16 => [2049, 2305, 3073, 3090, 3329, 3346, 4115, 4163, 4371, 4419, 5187, 5443]
  | 6, 17 => [1025, 1281, 2049, 2065, 2305, 2321, 3089, 3345, 4131, 4179, 4387, 4435, 5203, 5459]
  | 6, 18 => [257, 1281, 2065, 2306, 3330, 3345, 4147, 4358, 5382, 5427]
  | 6, 19 => [257, 1025, 2049, 2322, 3329, 3346, 4163, 4374, 5398, 5443]
  | 6, 20 => [257, 1281, 2049, 2065, 3073, 3345, 4179, 4390, 5414, 5459]
  | 6, 21 => [257, 1025, 2065, 2306, 3074, 3089, 4099, 4406, 5379, 5430]
  | 6, 22 => [257, 1281, 2049, 2322, 3073, 3090, 4115, 4422, 5395, 5446]
  | 6, 23 => [257, 1025, 2049, 2065, 3089, 3329, 4131, 4438, 5411, 5462]
  | 6, 24 => [257, 1281, 2065, 2306, 3330, 3345, 4099, 4147, 5123, 5427]
  | 6, 25 => [257, 1025, 2049, 2322, 3329, 3346, 4115, 4163, 5139, 5443]
  | 6, 26 => [257, 1281, 2049, 2065, 3073, 3345, 4131, 4179, 5155, 5459]
  | 6, 27 => [257, 1025, 2065, 2306, 3074, 3089, 4147, 4358, 5126, 5171]
  | 6, 28 => [257, 1281, 2049, 2322, 3073, 3090, 4163, 4374, 5142, 5187]
  | 6, 29 => [257, 1025, 2049, 2065, 3089, 3329, 4179, 4390, 5158, 5203]
  | 6, 30 => [257, 1281, 2065, 2306, 3330, 3345, 4099, 4406, 5123, 5174]
  | 6, 31 => [257, 1025, 2049, 2322, 3329, 3346, 4115, 4422, 5139, 5190]
  | 6, 32 => [257, 1281, 2049, 2065, 3073, 3345, 4131, 4438, 5155, 5206]
  | 6, 33 => [257, 1025, 2065, 2306, 3074, 3089, 4099, 4147, 5171, 5379]
  | 6, 34 => [257, 1281, 2049, 2322, 3073, 3090, 4115, 4163, 5187, 5395]
  | 6, 35 => [257, 1025, 2049, 2065, 3089, 3329, 4131, 4179, 5203, 5411]
  | 7, 0 => [3089, 3105, 3121, 3345, 3361, 3377, 4129, 4385, 5186, 5442]
  | 7, 1 => [1025, 1281, 3073, 3105, 3121, 3329, 3361, 3377, 4145, 4401, 5202, 5458]
  | 7, 2 => [2050, 2306, 3073, 3089, 3121, 3329, 3345, 3377, 4097, 4353, 5218, 5474]
  | 7, 3 => [1025, 1281, 2066, 2322, 3073, 3089, 3105, 3329, 3345, 3361, 4113, 4369, 5234, 5490]
  | 7, 4 => [3073, 3089, 3105, 3121, 3329, 3345, 3361, 3377, 4097, 4129, 4353, 4385, 5122, 5378]
  | 7, 5 => [1025, 1281, 3089, 3105, 3121, 3345, 3361, 3377, 4100, 4113, 4145, 4356, 4369, 4401, 5138, 5394]
  | 7, 6 => [2050, 2306, 3073, 3105, 3121, 3329, 3361, 3377, 4097, 4116, 4129, 4353, 4372, 4385, 5154, 5410]
  | 7, 7 => [1025, 1281, 2066, 2322, 3073, 3089, 3121, 3329, 3345, 3377, 4113, 4132, 4145, 4369, 4388, 4401, 5170, 5426]
  | 7, 8 => [3073, 3089, 3105, 3329, 3345, 3361, 4097, 4129, 4148, 4353, 4385, 4404, 5122, 5186, 5378, 5442]
  | 7, 9 => [1025, 1281, 3073, 3089, 3105, 3121, 3329, 3345, 3361, 3377, 4113, 4145, 4369, 4401, 5138, 5202, 5394, 5458]
  | 7, 10 => [2050, 2306, 3089, 3105, 3121, 3345, 3361, 3377, 4129, 4385, 5128, 5154, 5218, 5384, 5410, 5474]
  | 7, 11 => [1025, 1281, 2066, 2322, 3073, 3105, 3121, 3329, 3361, 3377, 4145, 4401, 5144, 5170, 5234, 5400, 5426, 5490]
  | 7, 12 => [3073, 3089, 3121, 3329, 3345, 3377, 4097, 4353, 5122, 5160, 5186, 5378, 5416, 5442]
  | 7, 13 => [1025, 1281, 3073, 3089, 3105, 3329, 3345, 3361, 4113, 4369, 5138, 5176, 5202, 5394, 5432, 5458]
  | 7, 14 => [2050, 2306, 3073, 3089, 3105, 3121, 3329, 3345, 3361, 3377, 4097, 4129, 4353, 4385, 5154, 5192, 5218, 5410, 5448, 5474]
  | 7, 15 => [1025, 1281, 2066, 2322, 3089, 3105, 3121, 3345, 3361, 3377, 4100, 4113, 4145, 4356, 4369, 4401, 5170, 5208, 5234, 5426, 5464, 5490]
  | 7, 16 => [3073, 3105, 3121, 3329, 3361, 3377, 4097, 4116, 4129, 4353, 4372, 4385, 5122, 5186, 5224, 5378, 5442, 5480]
  | 7, 17 => [1025, 1281, 3073, 3089, 3121, 3329, 3345, 3377, 4113, 4132, 4145, 4369, 4388, 4401, 5138, 5202, 5240, 5394, 5458, 5496]
  | 7, 18 => [2050, 2306, 3073, 3089, 3105, 3329, 3345, 3361, 4097, 4129, 4148, 4353, 4385, 4404, 5154, 5218, 5410, 5474]
  | 7, 19 => [1025, 1281, 2066, 2322, 3073, 3089, 3105, 3121, 3329, 3345, 3361, 3377, 4113, 4145, 4369, 4401, 5170, 5234, 5426, 5490]
  | 7, 20 => [257, 1281, 2306, 3089, 3105, 3121, 3332, 4129, 4356, 4369, 4401, 5186, 5384, 5410, 5474]
  | 7, 21 => [257, 1025, 2322, 3073, 3105, 3121, 3348, 4145, 4353, 4372, 4385, 5202, 5400, 5426, 5490]
  | 7, 22 => [257, 1281, 2050, 3073, 3089, 3121, 3364, 4097, 4369, 4388, 4401, 5218, 5378, 5416, 5442]
  | 7, 23 => [257, 1025, 2066, 3073, 3089, 3105, 3380, 4113, 4353, 4385, 4404, 5234, 5394, 5432, 5458]
  | 7, 24 => [257, 1281, 2306, 3073, 3089, 3105, 3121, 4097, 4129, 4369, 4401, 5122, 5410, 5448, 5474]
  | 7, 25 => [257, 1025, 2322, 3089, 3105, 3121, 3332, 4100, 4113, 4145, 4385, 5138, 5426, 5464, 5490]
  | 7, 26 => [257, 1281, 2050, 3073, 3105, 3121, 3348, 4097, 4116, 4129, 4401, 5154, 5378, 5442, 5480]
  | 7, 27 => [257, 1025, 2066, 3073, 3089, 3121, 3364, 4113, 4132, 4145, 4353, 5170, 5394, 5458, 5496]
  | 7, 28 => [257, 1281, 2306, 3073, 3089, 3105, 3380, 4097, 4129, 4148, 4369, 5122, 5186, 5410, 5474]
  | 7, 29 => [257, 1025, 2322, 3073, 3089, 3105, 3121, 4113, 4145, 4353, 4385, 5138, 5202, 5426, 5490]
  | 7, 30 => [257, 1281, 2050, 3089, 3105, 3121, 3332, 4129, 4356, 4369, 4401, 5128, 5154, 5218, 5442]
  | 7, 31 => [257, 1025, 2066, 3073, 3105, 3121, 3348, 4145, 4353, 4372, 4385, 5144, 5170, 5234, 5458]
  | 7, 32 => [257, 1281, 2306, 3073, 3089, 3121, 3364, 4097, 4369, 4388, 4401, 5122, 5160, 5186, 5474]
  | 7, 33 => [257, 1025, 2322, 3073, 3089, 3105, 3380, 4113, 4353, 4385, 4404, 5138, 5176, 5202, 5490]
  | 7, 34 => [257, 1281, 2050, 3073, 3089, 3105, 3121, 4097, 4129, 4369, 4401, 5154, 5192, 5218, 5378]
  | 7, 35 => [257, 1025, 2066, 3089, 3105, 3121, 3332, 4100, 4113, 4145, 4385, 5170, 5208, 5234, 5394]
  | 7, 36 => [257, 1281, 2306, 3073, 3105, 3121, 3348, 4097, 4116, 4129, 4401, 5122, 5186, 5224, 5410]
  | 7, 37 => [257, 1025, 2322, 3073, 3089, 3121, 3364, 4113, 4132, 4145, 4353, 5138, 5202, 5240, 5426]
  | 7, 38 => [257, 1281, 2050, 3073, 3089, 3105, 3380, 4097, 4129, 4148, 4369, 5154, 5218, 5378, 5442]
  | 7, 39 => [257, 1025, 2066, 3073, 3089, 3105, 3121, 4113, 4145, 4353, 4385, 5170, 5234, 5394, 5458]
  | 8, 0 => [2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3105, 3137, 3169, 3201, 3361, 3393, 3425, 3457]
  | 8, 1 => [1025, 1281, 2049, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2305, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3121, 3153, 3185, 3217, 3377, 3409, 3441, 3473]
  | 8, 2 => [2049, 2065, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2305, 2321, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3073, 3137, 3169, 3201, 3329, 3393, 3425, 3457]
  | 8, 3 => [1025, 1281, 2049, 2065, 2081, 2113, 2129, 2145, 2161, 2177, 2193, 2305, 2321, 2337, 2369, 2385, 2401, 2417, 2433, 2449, 3089, 3153, 3185, 3217, 3345, 3409, 3441, 3473]
  | 8, 4 => [2049, 2065, 2081, 2097, 2129, 2145, 2161, 2177, 2193, 2305, 2321, 2337, 2353, 2385, 2401, 2417, 2433, 2449, 3073, 3105, 3169, 3201, 3329, 3361, 3425, 3457]
  | 8, 5 => [1025, 1281, 2049, 2065, 2081, 2097, 2113, 2145, 2161, 2177, 2193, 2305, 2321, 2337, 2353, 2369, 2401, 2417, 2433, 2449, 3089, 3121, 3185, 3217, 3345, 3377, 3441, 3473]
  | 8, 6 => [2049, 2065, 2081, 2097, 2113, 2129, 2161, 2177, 2193, 2305, 2321, 2337, 2353, 2369, 2385, 2417, 2433, 2449, 3073, 3105, 3137, 3201, 3329, 3361, 3393, 3457]
  | 8, 7 => [1025, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2177, 2193, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2433, 2449, 3089, 3121, 3153, 3217, 3345, 3377, 3409, 3473]
  | 8, 8 => [2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2193, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2449, 3073, 3105, 3137, 3169, 3329, 3361, 3393, 3425]
  | 8, 9 => [1025, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 3089, 3121, 3153, 3185, 3345, 3377, 3409, 3441]
  | 8, 10 => [2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3073, 3105, 3137, 3169, 3201, 3329, 3361, 3393, 3425, 3457]
  | 8, 11 => [1025, 1281, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3082, 3089, 3121, 3153, 3185, 3217, 3338, 3345, 3377, 3409, 3441, 3473]
  | 8, 12 => [2049, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2305, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3073, 3098, 3105, 3137, 3169, 3201, 3329, 3354, 3361, 3393, 3425, 3457]
  | 8, 13 => [1025, 1281, 2049, 2065, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2305, 2321, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3089, 3114, 3121, 3153, 3185, 3217, 3345, 3370, 3377, 3409, 3441, 3473]
  | 8, 14 => [2049, 2065, 2081, 2113, 2129, 2145, 2161, 2177, 2193, 2305, 2321, 2337, 2369, 2385, 2401, 2417, 2433, 2449, 3073, 3105, 3130, 3137, 3169, 3201, 3329, 3361, 3386, 3393, 3425, 3457]
  | 8, 15 => [1025, 1281, 2049, 2065, 2081, 2097, 2129, 2145, 2161, 2177, 2193, 2305, 2321, 2337, 2353, 2385, 2401, 2417, 2433, 2449, 3089, 3121, 3146, 3153, 3185, 3217, 3345, 3377, 3402, 3409, 3441, 3473]
  | 8, 16 => [2049, 2065, 2081, 2097, 2113, 2145, 2161, 2177, 2193, 2305, 2321, 2337, 2353, 2369, 2401, 2417, 2433, 2449, 3073, 3105, 3137, 3162, 3169, 3201, 3329, 3361, 3393, 3418, 3425, 3457]
  | 8, 17 => [1025, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2161, 2177, 2193, 2305, 2321, 2337, 2353, 2369, 2385, 2417, 2433, 2449, 3089, 3121, 3153, 3178, 3185, 3217, 3345, 3377, 3409, 3434, 3441, 3473]
  | 8, 18 => [2049, 2065, 2081, 2097, 2113, 2129, 2145, 2177, 2193, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2433, 2449, 3073, 3105, 3137, 3169, 3194, 3201, 3329, 3361, 3393, 3425, 3450, 3457]
  | 8, 19 => [1025, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2193, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2449, 3089, 3121, 3153, 3185, 3210, 3217, 3345, 3377, 3409, 3441, 3466, 3473]
  | 8, 20 => [2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 3073, 3105, 3137, 3169, 3201, 3226, 3329, 3361, 3393, 3425, 3457, 3482]
  | 8, 21 => [1025, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2305, 2321, 2337, 2353, 2369, 2385, 2401, 2417, 2433, 2449, 3089, 3121, 3153, 3185, 3217, 3345, 3377, 3409, 3441, 3473]
  | 8, 22 => [257, 1281, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2314, 3105, 3137, 3169, 3201, 3338, 3345, 3377, 3409, 3441, 3473]
  | 8, 23 => [257, 1025, 2049, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2330, 3121, 3153, 3185, 3217, 3329, 3354, 3361, 3393, 3425, 3457]
  | 8, 24 => [257, 1281, 2049, 2065, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2346, 3073, 3137, 3169, 3201, 3345, 3370, 3377, 3409, 3441, 3473]
  | 8, 25 => [257, 1025, 2049, 2065, 2081, 2113, 2129, 2145, 2161, 2177, 2193, 2362, 3089, 3153, 3185, 3217, 3329, 3361, 3386, 3393, 3425, 3457]
  | 8, 26 => [257, 1281, 2049, 2065, 2081, 2097, 2129, 2145, 2161, 2177, 2193, 2378, 3073, 3105, 3169, 3201, 3345, 3377, 3402, 3409, 3441, 3473]
  | 8, 27 => [257, 1025, 2049, 2065, 2081, 2097, 2113, 2145, 2161, 2177, 2193, 2394, 3089, 3121, 3185, 3217, 3329, 3361, 3393, 3418, 3425, 3457]
  | 8, 28 => [257, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2161, 2177, 2193, 2410, 3073, 3105, 3137, 3201, 3345, 3377, 3409, 3434, 3441, 3473]
  | 8, 29 => [257, 1025, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2177, 2193, 2426, 3089, 3121, 3153, 3217, 3329, 3361, 3393, 3425, 3450, 3457]
  | 8, 30 => [257, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2193, 2442, 3073, 3105, 3137, 3169, 3345, 3377, 3409, 3441, 3466, 3473]
  | 8, 31 => [257, 1025, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2458, 3089, 3121, 3153, 3185, 3329, 3361, 3393, 3425, 3457, 3482]
  | 8, 32 => [257, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 3073, 3105, 3137, 3169, 3201, 3345, 3377, 3409, 3441, 3473]
  | 8, 33 => [257, 1025, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2314, 3082, 3089, 3121, 3153, 3185, 3217, 3361, 3393, 3425, 3457]
  | 8, 34 => [257, 1281, 2049, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2330, 3073, 3098, 3105, 3137, 3169, 3201, 3377, 3409, 3441, 3473]
  | 8, 35 => [257, 1025, 2049, 2065, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 2346, 3089, 3114, 3121, 3153, 3185, 3217, 3329, 3393, 3425, 3457]
  | 8, 36 => [257, 1281, 2049, 2065, 2081, 2113, 2129, 2145, 2161, 2177, 2193, 2362, 3073, 3105, 3130, 3137, 3169, 3201, 3345, 3409, 3441, 3473]
  | 8, 37 => [257, 1025, 2049, 2065, 2081, 2097, 2129, 2145, 2161, 2177, 2193, 2378, 3089, 3121, 3146, 3153, 3185, 3217, 3329, 3361, 3425, 3457]
  | 8, 38 => [257, 1281, 2049, 2065, 2081, 2097, 2113, 2145, 2161, 2177, 2193, 2394, 3073, 3105, 3137, 3162, 3169, 3201, 3345, 3377, 3441, 3473]
  | 8, 39 => [257, 1025, 2049, 2065, 2081, 2097, 2113, 2129, 2161, 2177, 2193, 2410, 3089, 3121, 3153, 3178, 3185, 3217, 3329, 3361, 3393, 3457]
  | 8, 40 => [257, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2177, 2193, 2426, 3073, 3105, 3137, 3169, 3194, 3201, 3345, 3377, 3409, 3473]
  | 8, 41 => [257, 1025, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2193, 2442, 3089, 3121, 3153, 3185, 3210, 3217, 3329, 3361, 3393, 3425]
  | 8, 42 => [257, 1281, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2458, 3073, 3105, 3137, 3169, 3201, 3226, 3345, 3377, 3409, 3441]
  | 8, 43 => [257, 1025, 2049, 2065, 2081, 2097, 2113, 2129, 2145, 2161, 2177, 2193, 3089, 3121, 3153, 3185, 3217, 3329, 3361, 3393, 3425, 3457]
  | 9, 0 => []
  | 9, 1 => [1025, 1281, 1537, 1793]
  | 9, 2 => [257, 769, 1281, 1793]
  | 9, 3 => [257, 769, 1025, 1537]
  | 9, 4 => [513, 769, 1537, 1793]
  | 9, 5 => [513, 769, 1025, 1281]
  | 9, 6 => [257, 513, 1281, 1537]
  | 9, 7 => [257, 513, 1025, 1793]
  | 10, 0 => []
  | 10, 1 => [1025, 1281, 1537, 1793]
  | 10, 2 => [2050, 2306, 2562, 2818]
  | 10, 3 => [1025, 1281, 1537, 1793, 2066, 2322, 2578, 2834]
  | 10, 4 => [257, 769, 1281, 1793, 2306, 2818]
  | 10, 5 => [257, 769, 1025, 1537, 2322, 2834]
  | 10, 6 => [257, 769, 1281, 1793, 2050, 2562]
  | 10, 7 => [257, 769, 1025, 1537, 2066, 2578]
  | 10, 8 => [513, 769, 1537, 1793, 2562, 2818]
  | 10, 9 => [513, 769, 1025, 1281, 2578, 2834]
  | 10, 10 => [513, 769, 1537, 1793, 2050, 2306]
  | 10, 11 => [513, 769, 1025, 1281, 2066, 2322]
  | 10, 12 => [257, 513, 1281, 1537, 2306, 2562]
  | 10, 13 => [257, 513, 1025, 1793, 2322, 2578]
  | 10, 14 => [257, 513, 1281, 1537, 2050, 2818]
  | 10, 15 => [257, 513, 1025, 1793, 2066, 2834]
  | 11, 0 => [2065, 2321, 2577, 2833]
  | 11, 1 => [1025, 1281, 1537, 1793, 2049, 2305, 2561, 2817]
  | 11, 2 => [2049, 2065, 2305, 2321, 2561, 2577, 2817, 2833, 3073, 3329, 3585, 3841]
  | 11, 3 => [1025, 1281, 1537, 1793, 2065, 2321, 2577, 2833, 3074, 3089, 3330, 3345, 3586, 3601, 3842, 3857]
  | 11, 4 => [2049, 2305, 2561, 2817, 3073, 3090, 3329, 3346, 3585, 3602, 3841, 3858]
  | 11, 5 => [1025, 1281, 1537, 1793, 2049, 2065, 2305, 2321, 2561, 2577, 2817, 2833, 3089, 3345, 3601, 3857]
  | 11, 6 => [257, 769, 1281, 1793, 2065, 2306, 2577, 2818, 3330, 3345, 3842, 3857]
  | 11, 7 => [257, 769, 1025, 1537, 2049, 2322, 2561, 2834, 3329, 3346, 3841, 3858]
  | 11, 8 => [257, 769, 1281, 1793, 2049, 2065, 2561, 2577, 3073, 3345, 3585, 3857]
  | 11, 9 => [257, 769, 1025, 1537, 2065, 2306, 2577, 2818, 3074, 3089, 3586, 3601]
  | 11, 10 => [257, 769, 1281, 1793, 2049, 2322, 2561, 2834, 3073, 3090, 3585, 3602]
  | 11, 11 => [257, 769, 1025, 1537, 2049, 2065, 2561, 2577, 3089, 3329, 3601, 3841]
  | 11, 12 => [513, 769, 1537, 1793, 2065, 2321, 2562, 2818, 3586, 3601, 3842, 3857]
  | 11, 13 => [513, 769, 1025, 1281, 2049, 2305, 2578, 2834, 3585, 3602, 3841, 3858]
  | 11, 14 => [513, 769, 1537, 1793, 2049, 2065, 2305, 2321, 3073, 3329, 3601, 3857]
  | 11, 15 => [513, 769, 1025, 1281, 2065, 2321, 2562, 2818, 3074, 3089, 3330, 3345]
  | 11, 16 => [513, 769, 1537, 1793, 2049, 2305, 2578, 2834, 3073, 3090, 3329, 3346]
  | 11, 17 => [513, 769, 1025, 1281, 2049, 2065, 2305, 2321, 3089, 3345, 3585, 3841]
  | 11, 18 => [257, 513, 1281, 1537, 2065, 2306, 2562, 2833, 3330, 3345, 3586, 3601]
  | 11, 19 => [257, 513, 1025, 1793, 2049, 2322, 2578, 2817, 3329, 3346, 3585, 3602]
  | 11, 20 => [257, 513, 1281, 1537, 2049, 2065, 2817, 2833, 3073, 3345, 3601, 3841]
  | 11, 21 => [257, 513, 1025, 1793, 2065, 2306, 2562, 2833, 3074, 3089, 3842, 3857]
  | 11, 22 => [257, 513, 1281, 1537, 2049, 2322, 2578, 2817, 3073, 3090, 3841, 3858]
  | 11, 23 => [257, 513, 1025, 1793, 2049, 2065, 2817, 2833, 3089, 3329, 3585, 3857]
  | 12, 0 => []
  | 12, 1 => [1025, 1281, 1537, 1793]
  | 12, 2 => [2050, 2306, 2562, 2818]
  | 12, 3 => [1025, 1281, 1537, 1793, 2066, 2322, 2578, 2834]
  | 12, 4 => [3076, 3332, 3588, 3844]
  | 12, 5 => [1025, 1281, 1537, 1793, 3092, 3348, 3604, 3860]
  | 12, 6 => [2050, 2306, 2562, 2818, 3108, 3364, 3620, 3876]
  | 12, 7 => [1025, 1281, 1537, 1793, 2066, 2322, 2578, 2834, 3124, 3380, 3636, 3892]
  | 12, 8 => [257, 769, 1281, 1793, 2306, 2818, 3332, 3844]
  | 12, 9 => [257, 769, 1025, 1537, 2322, 2834, 3348, 3860]
  | 12, 10 => [257, 769, 1281, 1793, 2050, 2562, 3364, 3876]
  | 12, 11 => [257, 769, 1025, 1537, 2066, 2578, 3380, 3892]
  | 12, 12 => [257, 769, 1281, 1793, 2306, 2818, 3076, 3588]
  | 12, 13 => [257, 769, 1025, 1537, 2322, 2834, 3092, 3604]
  | 12, 14 => [257, 769, 1281, 1793, 2050, 2562, 3108, 3620]
  | 12, 15 => [257, 769, 1025, 1537, 2066, 2578, 3124, 3636]
  | 12, 16 => [513, 769, 1537, 1793, 2562, 2818, 3588, 3844]
  | 12, 17 => [513, 769, 1025, 1281, 2578, 2834, 3604, 3860]
  | 12, 18 => [513, 769, 1537, 1793, 2050, 2306, 3620, 3876]
  | 12, 19 => [513, 769, 1025, 1281, 2066, 2322, 3636, 3892]
  | 12, 20 => [513, 769, 1537, 1793, 2562, 2818, 3076, 3332]
  | 12, 21 => [513, 769, 1025, 1281, 2578, 2834, 3092, 3348]
  | 12, 22 => [513, 769, 1537, 1793, 2050, 2306, 3108, 3364]
  | 12, 23 => [513, 769, 1025, 1281, 2066, 2322, 3124, 3380]
  | 12, 24 => [257, 513, 1281, 1537, 2306, 2562, 3332, 3588]
  | 12, 25 => [257, 513, 1025, 1793, 2322, 2578, 3348, 3604]
  | 12, 26 => [257, 513, 1281, 1537, 2050, 2818, 3364, 3620]
  | 12, 27 => [257, 513, 1025, 1793, 2066, 2834, 3380, 3636]
  | 12, 28 => [257, 513, 1281, 1537, 2306, 2562, 3076, 3844]
  | 12, 29 => [257, 513, 1025, 1793, 2322, 2578, 3092, 3860]
  | 12, 30 => [257, 513, 1281, 1537, 2050, 2818, 3108, 3876]
  | 12, 31 => [257, 513, 1025, 1793, 2066, 2834, 3124, 3892]
  | 13, 0 => [2065, 2081, 2097, 2321, 2337, 2353, 2577, 2593, 2609, 2833, 2849, 2865, 3105, 3361, 3617, 3873]
  | 13, 1 => [1025, 1281, 1537, 1793, 2049, 2081, 2097, 2305, 2337, 2353, 2561, 2593, 2609, 2817, 2849, 2865, 3121, 3377, 3633, 3889]
  | 13, 2 => [2049, 2065, 2097, 2305, 2321, 2353, 2561, 2577, 2609, 2817, 2833, 2865, 3073, 3329, 3585, 3841]
  | 13, 3 => [1025, 1281, 1537, 1793, 2049, 2065, 2081, 2305, 2321, 2337, 2561, 2577, 2593, 2817, 2833, 2849, 3089, 3345, 3601, 3857]
  | 13, 4 => [2049, 2065, 2081, 2097, 2305, 2321, 2337, 2353, 2561, 2577, 2593, 2609, 2817, 2833, 2849, 2865, 3073, 3105, 3329, 3361, 3585, 3617, 3841, 3873]
  | 13, 5 => [1025, 1281, 1537, 1793, 2065, 2081, 2097, 2321, 2337, 2353, 2577, 2593, 2609, 2833, 2849, 2865, 3076, 3089, 3121, 3332, 3345, 3377, 3588, 3601, 3633, 3844, 3857, 3889]
  | 13, 6 => [2049, 2081, 2097, 2305, 2337, 2353, 2561, 2593, 2609, 2817, 2849, 2865, 3073, 3092, 3105, 3329, 3348, 3361, 3585, 3604, 3617, 3841, 3860, 3873]
  | 13, 7 => [1025, 1281, 1537, 1793, 2049, 2065, 2097, 2305, 2321, 2353, 2561, 2577, 2609, 2817, 2833, 2865, 3089, 3108, 3121, 3345, 3364, 3377, 3601, 3620, 3633, 3857, 3876, 3889]
  | 13, 8 => [2049, 2065, 2081, 2305, 2321, 2337, 2561, 2577, 2593, 2817, 2833, 2849, 3073, 3105, 3124, 3329, 3361, 3380, 3585, 3617, 3636, 3841, 3873, 3892]
  | 13, 9 => [1025, 1281, 1537, 1793, 2049, 2065, 2081, 2097, 2305, 2321, 2337, 2353, 2561, 2577, 2593, 2609, 2817, 2833, 2849, 2865, 3089, 3121, 3345, 3377, 3601, 3633, 3857, 3889]
  | 13, 10 => [257, 769, 1281, 1793, 2065, 2081, 2097, 2308, 2577, 2593, 2609, 2820, 3105, 3332, 3345, 3377, 3617, 3844, 3857, 3889]
  | 13, 11 => [257, 769, 1025, 1537, 2049, 2081, 2097, 2324, 2561, 2593, 2609, 2836, 3121, 3329, 3348, 3361, 3633, 3841, 3860, 3873]
  | 13, 12 => [257, 769, 1281, 1793, 2049, 2065, 2097, 2340, 2561, 2577, 2609, 2852, 3073, 3345, 3364, 3377, 3585, 3857, 3876, 3889]
  | 13, 13 => [257, 769, 1025, 1537, 2049, 2065, 2081, 2356, 2561, 2577, 2593, 2868, 3089, 3329, 3361, 3380, 3601, 3841, 3873, 3892]
  | 13, 14 => [257, 769, 1281, 1793, 2049, 2065, 2081, 2097, 2561, 2577, 2593, 2609, 3073, 3105, 3345, 3377, 3585, 3617, 3857, 3889]
  | 13, 15 => [257, 769, 1025, 1537, 2065, 2081, 2097, 2308, 2577, 2593, 2609, 2820, 3076, 3089, 3121, 3361, 3588, 3601, 3633, 3873]
  | 13, 16 => [257, 769, 1281, 1793, 2049, 2081, 2097, 2324, 2561, 2593, 2609, 2836, 3073, 3092, 3105, 3377, 3585, 3604, 3617, 3889]
  | 13, 17 => [257, 769, 1025, 1537, 2049, 2065, 2097, 2340, 2561, 2577, 2609, 2852, 3089, 3108, 3121, 3329, 3601, 3620, 3633, 3841]
  | 13, 18 => [257, 769, 1281, 1793, 2049, 2065, 2081, 2356, 2561, 2577, 2593, 2868, 3073, 3105, 3124, 3345, 3585, 3617, 3636, 3857]
  | 13, 19 => [257, 769, 1025, 1537, 2049, 2065, 2081, 2097, 2561, 2577, 2593, 2609, 3089, 3121, 3329, 3361, 3601, 3633, 3841, 3873]
  | 13, 20 => [513, 769, 1537, 1793, 2065, 2081, 2097, 2321, 2337, 2353, 2564, 2820, 3105, 3361, 3588, 3601, 3633, 3844, 3857, 3889]
  | 13, 21 => [513, 769, 1025, 1281, 2049, 2081, 2097, 2305, 2337, 2353, 2580, 2836, 3121, 3377, 3585, 3604, 3617, 3841, 3860, 3873]
  | 13, 22 => [513, 769, 1537, 1793, 2049, 2065, 2097, 2305, 2321, 2353, 2596, 2852, 3073, 3329, 3601, 3620, 3633, 3857, 3876, 3889]
  | 13, 23 => [513, 769, 1025, 1281, 2049, 2065, 2081, 2305, 2321, 2337, 2612, 2868, 3089, 3345, 3585, 3617, 3636, 3841, 3873, 3892]
  | 13, 24 => [513, 769, 1537, 1793, 2049, 2065, 2081, 2097, 2305, 2321, 2337, 2353, 3073, 3105, 3329, 3361, 3601, 3633, 3857, 3889]
  | 13, 25 => [513, 769, 1025, 1281, 2065, 2081, 2097, 2321, 2337, 2353, 2564, 2820, 3076, 3089, 3121, 3332, 3345, 3377, 3617, 3873]
  | 13, 26 => [513, 769, 1537, 1793, 2049, 2081, 2097, 2305, 2337, 2353, 2580, 2836, 3073, 3092, 3105, 3329, 3348, 3361, 3633, 3889]
  | 13, 27 => [513, 769, 1025, 1281, 2049, 2065, 2097, 2305, 2321, 2353, 2596, 2852, 3089, 3108, 3121, 3345, 3364, 3377, 3585, 3841]
  | 13, 28 => [513, 769, 1537, 1793, 2049, 2065, 2081, 2305, 2321, 2337, 2612, 2868, 3073, 3105, 3124, 3329, 3361, 3380, 3601, 3857]
  | 13, 29 => [513, 769, 1025, 1281, 2049, 2065, 2081, 2097, 2305, 2321, 2337, 2353, 3089, 3121, 3345, 3377, 3585, 3617, 3841, 3873]
  | 13, 30 => [257, 513, 1281, 1537, 2065, 2081, 2097, 2308, 2564, 2833, 2849, 2865, 3105, 3332, 3345, 3377, 3588, 3601, 3633, 3873]
  | 13, 31 => [257, 513, 1025, 1793, 2049, 2081, 2097, 2324, 2580, 2817, 2849, 2865, 3121, 3329, 3348, 3361, 3585, 3604, 3617, 3889]
  | 13, 32 => [257, 513, 1281, 1537, 2049, 2065, 2097, 2340, 2596, 2817, 2833, 2865, 3073, 3345, 3364, 3377, 3601, 3620, 3633, 3841]
  | 13, 33 => [257, 513, 1025, 1793, 2049, 2065, 2081, 2356, 2612, 2817, 2833, 2849, 3089, 3329, 3361, 3380, 3585, 3617, 3636, 3857]
  | 13, 34 => [257, 513, 1281, 1537, 2049, 2065, 2081, 2097, 2817, 2833, 2849, 2865, 3073, 3105, 3345, 3377, 3601, 3633, 3841, 3873]
  | 13, 35 => [257, 513, 1025, 1793, 2065, 2081, 2097, 2308, 2564, 2833, 2849, 2865, 3076, 3089, 3121, 3361, 3617, 3844, 3857, 3889]
  | 13, 36 => [257, 513, 1281, 1537, 2049, 2081, 2097, 2324, 2580, 2817, 2849, 2865, 3073, 3092, 3105, 3377, 3633, 3841, 3860, 3873]
  | 13, 37 => [257, 513, 1025, 1793, 2049, 2065, 2097, 2340, 2596, 2817, 2833, 2865, 3089, 3108, 3121, 3329, 3585, 3857, 3876, 3889]
  | 13, 38 => [257, 513, 1281, 1537, 2049, 2065, 2081, 2356, 2612, 2817, 2833, 2849, 3073, 3105, 3124, 3345, 3601, 3841, 3873, 3892]
  | 13, 39 => [257, 513, 1025, 1793, 2049, 2065, 2081, 2097, 2817, 2833, 2849, 2865, 3089, 3121, 3329, 3361, 3585, 3617, 3857, 3889]
  | 14, 0 => [2065, 2321, 2577, 2833]
  | 14, 1 => [1025, 1281, 1537, 1793, 2049, 2305, 2561, 2817]
  | 14, 2 => [2049, 2065, 2305, 2321, 2561, 2577, 2817, 2833, 3074, 3330, 3586, 3842, 4097, 4353, 4609, 4865]
  | 14, 3 => [1025, 1281, 1537, 1793, 2065, 2321, 2577, 2833, 3090, 3346, 3602, 3858, 4098, 4113, 4354, 4369, 4610, 4625, 4866, 4881]
  | 14, 4 => [2049, 2305, 2561, 2817, 4097, 4114, 4353, 4370, 4609, 4626, 4865, 4882, 5122, 5378, 5634, 5890]
  | 14, 5 => [1025, 1281, 1537, 1793, 2049, 2065, 2305, 2321, 2561, 2577, 2817, 2833, 4113, 4369, 4625, 4881, 5138, 5394, 5650, 5906]
  | 14, 6 => [2065, 2321, 2577, 2833, 3074, 3330, 3586, 3842, 5124, 5154, 5380, 5410, 5636, 5666, 5892, 5922]
  | 14, 7 => [1025, 1281, 1537, 1793, 2049, 2305, 2561, 2817, 3090, 3346, 3602, 3858, 5140, 5170, 5396, 5426, 5652, 5682, 5908, 5938]
  | 14, 8 => [2049, 2065, 2305, 2321, 2561, 2577, 2817, 2833, 4097, 4353, 4609, 4865, 5122, 5156, 5378, 5412, 5634, 5668, 5890, 5924]
  | 14, 9 => [1025, 1281, 1537, 1793, 2065, 2321, 2577, 2833, 4098, 4113, 4354, 4369, 4610, 4625, 4866, 4881, 5138, 5172, 5394, 5428, 5650, 5684, 5906, 5940]
  | 14, 10 => [2049, 2305, 2561, 2817, 3074, 3330, 3586, 3842, 4097, 4114, 4353, 4370, 4609, 4626, 4865, 4882, 5154, 5410, 5666, 5922]
  | 14, 11 => [1025, 1281, 1537, 1793, 2049, 2065, 2305, 2321, 2561, 2577, 2817, 2833, 3090, 3346, 3602, 3858, 4113, 4369, 4625, 4881, 5170, 5426, 5682, 5938]
  | 14, 12 => [257, 769, 1281, 1793, 2065, 2306, 2577, 2818, 3330, 3842, 4354, 4369, 4866, 4881, 5380, 5410, 5892, 5922]
  | 14, 13 => [257, 769, 1025, 1537, 2049, 2322, 2561, 2834, 3346, 3858, 4353, 4370, 4865, 4882, 5396, 5426, 5908, 5938]
  | 14, 14 => [257, 769, 1281, 1793, 2049, 2065, 2561, 2577, 3074, 3586, 4097, 4369, 4609, 4881, 5378, 5412, 5890, 5924]
  | 14, 15 => [257, 769, 1025, 1537, 2065, 2306, 2577, 2818, 3090, 3602, 4098, 4113, 4610, 4625, 5394, 5428, 5906, 5940]
  | 14, 16 => [257, 769, 1281, 1793, 2049, 2322, 2561, 2834, 3330, 3842, 4097, 4114, 4609, 4626, 5122, 5410, 5634, 5922]
  | 14, 17 => [257, 769, 1025, 1537, 2049, 2065, 2561, 2577, 3346, 3858, 4113, 4353, 4625, 4865, 5138, 5426, 5650, 5938]
  | 14, 18 => [257, 769, 1281, 1793, 2065, 2306, 2577, 2818, 3074, 3586, 4354, 4369, 4866, 4881, 5124, 5154, 5636, 5666]
  | 14, 19 => [257, 769, 1025, 1537, 2049, 2322, 2561, 2834, 3090, 3602, 4353, 4370, 4865, 4882, 5140, 5170, 5652, 5682]
  | 14, 20 => [257, 769, 1281, 1793, 2049, 2065, 2561, 2577, 3330, 3842, 4097, 4369, 4609, 4881, 5122, 5156, 5634, 5668]
  | 14, 21 => [257, 769, 1025, 1537, 2065, 2306, 2577, 2818, 3346, 3858, 4098, 4113, 4610, 4625, 5138, 5172, 5650, 5684]
  | 14, 22 => [257, 769, 1281, 1793, 2049, 2322, 2561, 2834, 3074, 3586, 4097, 4114, 4609, 4626, 5154, 5378, 5666, 5890]
  | 14, 23 => [257, 769, 1025, 1537, 2049, 2065, 2561, 2577, 3090, 3602, 4113, 4353, 4625, 4865, 5170, 5394, 5682, 5906]
  | 14, 24 => [513, 769, 1537, 1793, 2065, 2321, 2562, 2818, 3586, 3842, 4610, 4625, 4866, 4881, 5636, 5666, 5892, 5922]
  | 14, 25 => [513, 769, 1025, 1281, 2049, 2305, 2578, 2834, 3602, 3858, 4609, 4626, 4865, 4882, 5652, 5682, 5908, 5938]
  | 14, 26 => [513, 769, 1537, 1793, 2049, 2065, 2305, 2321, 3074, 3330, 4097, 4353, 4625, 4881, 5634, 5668, 5890, 5924]
  | 14, 27 => [513, 769, 1025, 1281, 2065, 2321, 2562, 2818, 3090, 3346, 4098, 4113, 4354, 4369, 5650, 5684, 5906, 5940]
  | 14, 28 => [513, 769, 1537, 1793, 2049, 2305, 2578, 2834, 3586, 3842, 4097, 4114, 4353, 4370, 5122, 5378, 5666, 5922]
  | 14, 29 => [513, 769, 1025, 1281, 2049, 2065, 2305, 2321, 3602, 3858, 4113, 4369, 4609, 4865, 5138, 5394, 5682, 5938]
  | 14, 30 => [513, 769, 1537, 1793, 2065, 2321, 2562, 2818, 3074, 3330, 4610, 4625, 4866, 4881, 5124, 5154, 5380, 5410]
  | 14, 31 => [513, 769, 1025, 1281, 2049, 2305, 2578, 2834, 3090, 3346, 4609, 4626, 4865, 4882, 5140, 5170, 5396, 5426]
  | 14, 32 => [513, 769, 1537, 1793, 2049, 2065, 2305, 2321, 3586, 3842, 4097, 4353, 4625, 4881, 5122, 5156, 5378, 5412]
  | 14, 33 => [513, 769, 1025, 1281, 2065, 2321, 2562, 2818, 3602, 3858, 4098, 4113, 4354, 4369, 5138, 5172, 5394, 5428]
  | 14, 34 => [513, 769, 1537, 1793, 2049, 2305, 2578, 2834, 3074, 3330, 4097, 4114, 4353, 4370, 5154, 5410, 5634, 5890]
  | 14, 35 => [513, 769, 1025, 1281, 2049, 2065, 2305, 2321, 3090, 3346, 4113, 4369, 4609, 4865, 5170, 5426, 5650, 5906]
  | 14, 36 => [257, 513, 1281, 1537, 2065, 2306, 2562, 2833, 3330, 3586, 4354, 4369, 4610, 4625, 5380, 5410, 5636, 5666]
  | 14, 37 => [257, 513, 1025, 1793, 2049, 2322, 2578, 2817, 3346, 3602, 4353, 4370, 4609, 4626, 5396, 5426, 5652, 5682]
  | 14, 38 => [257, 513, 1281, 1537, 2049, 2065, 2817, 2833, 3074, 3842, 4097, 4369, 4625, 4865, 5378, 5412, 5634, 5668]
  | 14, 39 => [257, 513, 1025, 1793, 2065, 2306, 2562, 2833, 3090, 3858, 4098, 4113, 4866, 4881, 5394, 5428, 5650, 5684]
  | 14, 40 => [257, 513, 1281, 1537, 2049, 2322, 2578, 2817, 3330, 3586, 4097, 4114, 4865, 4882, 5122, 5410, 5666, 5890]
  | 14, 41 => [257, 513, 1025, 1793, 2049, 2065, 2817, 2833, 3346, 3602, 4113, 4353, 4609, 4881, 5138, 5426, 5682, 5906]
  | 14, 42 => [257, 513, 1281, 1537, 2065, 2306, 2562, 2833, 3074, 3842, 4354, 4369, 4610, 4625, 5124, 5154, 5892, 5922]
  | 14, 43 => [257, 513, 1025, 1793, 2049, 2322, 2578, 2817, 3090, 3858, 4353, 4370, 4609, 4626, 5140, 5170, 5908, 5938]
  | 14, 44 => [257, 513, 1281, 1537, 2049, 2065, 2817, 2833, 3330, 3586, 4097, 4369, 4625, 4865, 5122, 5156, 5890, 5924]
  | 14, 45 => [257, 513, 1025, 1793, 2065, 2306, 2562, 2833, 3346, 3602, 4098, 4113, 4866, 4881, 5138, 5172, 5906, 5940]
  | 14, 46 => [257, 513, 1281, 1537, 2049, 2322, 2578, 2817, 3074, 3842, 4097, 4114, 4865, 4882, 5154, 5378, 5634, 5922]
  | 14, 47 => [257, 513, 1025, 1793, 2049, 2065, 2817, 2833, 3090, 3858, 4113, 4353, 4609, 4881, 5170, 5394, 5650, 5938]
  | _, _ => []

def weightSum (xs : List ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  xs.foldl (fun acc e => acc + ((e &&& 15 : ℕ) : ℤ) * f (e >>> 8) ((e >>> 4) &&& 15)) 0

def sumList (xs : List ℕ) (x : ℕ → ℕ → ℕ) : ℕ :=
  xs.foldl (fun acc e => acc + (e &&& 15) * x (e >>> 8) ((e >>> 4) &&& 15)) 0

theorem sumList_cast (xs : List ℕ) (x : ℕ → ℕ → ℕ) :
    (sumList xs x : ℤ) = weightSum xs (fun tg j => (x tg j : ℤ)) := by
  have hfold_n (l : List ℕ) (a : ℕ) :
      l.foldl (fun acc e => acc + (e &&& 15) * x (e >>> 8) ((e >>> 4) &&& 15)) a =
        a + (l.map (fun e => (e &&& 15) * x (e >>> 8) ((e >>> 4) &&& 15))).sum := by
    induction l generalizing a with
    | nil => simp
    | cons h t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  have hfold_z (l : List ℕ) (a : ℤ) :
      l.foldl (fun acc e => acc + ((e &&& 15 : ℕ) : ℤ) * (x (e >>> 8) ((e >>> 4) &&& 15) : ℤ)) a =
        a + (l.map (fun e => ((e &&& 15 : ℕ) : ℤ) * (x (e >>> 8) ((e >>> 4) &&& 15) : ℤ))).sum := by
    induction l generalizing a with
    | nil => simp
    | cons h t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  unfold sumList weightSum
  rw [hfold_n, hfold_z, Nat.zero_add, zero_add]
  induction xs with
  | nil => simp
  | cons h t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]

private theorem valid_gid_0 : ∀ c : Fin 8,
    ∀ p : Fin 2, ∀ mIdx : Fin 3, ∀ j : Fin (modeDiv 20 mIdx.val).totient,
      weightSum (positive20 0 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 0 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 20 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_0 : ∀ c : Fin 8,
    ∀ e ∈ positive20 0 c.val ++ negative20 0 c.val,
      (e >>> 8) / 4 < modeCount 20 ∧ Nat.mod (e >>> 8) 4 < signOrder 20 ∧
      ((e >>> 4) &&& 15) < (modeDiv 20 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_1 : ∀ c : Fin 12,
    ∀ p : Fin 2, ∀ mIdx : Fin 4, ∀ j : Fin (modeDiv 28 mIdx.val).totient,
      weightSum (positive20 1 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 1 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 28 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_1 : ∀ c : Fin 12,
    ∀ e ∈ positive20 1 c.val ++ negative20 1 c.val,
      (e >>> 8) / 4 < modeCount 28 ∧ Nat.mod (e >>> 8) 4 < signOrder 28 ∧
      ((e >>> 4) &&& 15) < (modeDiv 28 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_2 : ∀ c : Fin 20,
    ∀ p : Fin 2, ∀ mIdx : Fin 4, ∀ j : Fin (modeDiv 44 mIdx.val).totient,
      weightSum (positive20 2 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 2 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 44 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_2 : ∀ c : Fin 20,
    ∀ e ∈ positive20 2 c.val ++ negative20 2 c.val,
      (e >>> 8) / 4 < modeCount 44 ∧ Nat.mod (e >>> 8) 4 < signOrder 44 ∧
      ((e >>> 4) &&& 15) < (modeDiv 44 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_3 : ∀ c : Fin 24,
    ∀ p : Fin 2, ∀ mIdx : Fin 6, ∀ j : Fin (modeDiv 52 mIdx.val).totient,
      weightSum (positive20 3 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 3 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 52 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_3 : ∀ c : Fin 24,
    ∀ e ∈ positive20 3 c.val ++ negative20 3 c.val,
      (e >>> 8) / 4 < modeCount 52 ∧ Nat.mod (e >>> 8) 4 < signOrder 52 ∧
      ((e >>> 4) &&& 15) < (modeDiv 52 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_4 : ∀ c : Fin 32,
    ∀ p : Fin 2, ∀ mIdx : Fin 5, ∀ j : Fin (modeDiv 68 mIdx.val).totient,
      weightSum (positive20 4 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 4 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 68 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_4 : ∀ c : Fin 32,
    ∀ e ∈ positive20 4 c.val ++ negative20 4 c.val,
      (e >>> 8) / 4 < modeCount 68 ∧ Nat.mod (e >>> 8) 4 < signOrder 68 ∧
      ((e >>> 4) &&& 15) < (modeDiv 68 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_5 : ∀ c : Fin 32,
    ∀ p : Fin 2, ∀ mIdx : Fin 10, ∀ j : Fin (modeDiv 80 mIdx.val).totient,
      weightSum (positive20 5 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 5 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 80 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_5 : ∀ c : Fin 32,
    ∀ e ∈ positive20 5 c.val ++ negative20 5 c.val,
      (e >>> 8) / 4 < modeCount 80 ∧ Nat.mod (e >>> 8) 4 < signOrder 80 ∧
      ((e >>> 4) &&& 15) < (modeDiv 80 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_6 : ∀ c : Fin 36,
    ∀ p : Fin 2, ∀ mIdx : Fin 6, ∀ j : Fin (modeDiv 76 mIdx.val).totient,
      weightSum (positive20 6 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 6 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 76 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_6 : ∀ c : Fin 36,
    ∀ e ∈ positive20 6 c.val ++ negative20 6 c.val,
      (e >>> 8) / 4 < modeCount 76 ∧ Nat.mod (e >>> 8) 4 < signOrder 76 ∧
      ((e >>> 4) &&& 15) < (modeDiv 76 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_7 : ∀ c : Fin 40,
    ∀ p : Fin 2, ∀ mIdx : Fin 6, ∀ j : Fin (modeDiv 100 mIdx.val).totient,
      weightSum (positive20 7 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 7 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 100 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_7 : ∀ c : Fin 40,
    ∀ e ∈ positive20 7 c.val ++ negative20 7 c.val,
      (e >>> 8) / 4 < modeCount 100 ∧ Nat.mod (e >>> 8) 4 < signOrder 100 ∧
      ((e >>> 4) &&& 15) < (modeDiv 100 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_8 : ∀ c : Fin 44,
    ∀ p : Fin 2, ∀ mIdx : Fin 4, ∀ j : Fin (modeDiv 92 mIdx.val).totient,
      weightSum (positive20 8 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 8 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 92 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_8 : ∀ c : Fin 44,
    ∀ e ∈ positive20 8 c.val ++ negative20 8 c.val,
      (e >>> 8) / 4 < modeCount 92 ∧ Nat.mod (e >>> 8) 4 < signOrder 92 ∧
      ((e >>> 4) &&& 15) < (modeDiv 92 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_9 : ∀ c : Fin 8,
    ∀ p : Fin 4, ∀ mIdx : Fin 2, ∀ j : Fin (modeDiv 24 mIdx.val).totient,
      weightSum (positive20 9 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 9 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 24 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_9 : ∀ c : Fin 8,
    ∀ e ∈ positive20 9 c.val ++ negative20 9 c.val,
      (e >>> 8) / 4 < modeCount 24 ∧ Nat.mod (e >>> 8) 4 < signOrder 24 ∧
      ((e >>> 4) &&& 15) < (modeDiv 24 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_10 : ∀ c : Fin 16,
    ∀ p : Fin 4, ∀ mIdx : Fin 3, ∀ j : Fin (modeDiv 40 mIdx.val).totient,
      weightSum (positive20 10 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 10 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 40 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_10 : ∀ c : Fin 16,
    ∀ e ∈ positive20 10 c.val ++ negative20 10 c.val,
      (e >>> 8) / 4 < modeCount 40 ∧ Nat.mod (e >>> 8) 4 < signOrder 40 ∧
      ((e >>> 4) &&& 15) < (modeDiv 40 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_11 : ∀ c : Fin 24,
    ∀ p : Fin 4, ∀ mIdx : Fin 4, ∀ j : Fin (modeDiv 56 mIdx.val).totient,
      weightSum (positive20 11 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 11 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 56 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_11 : ∀ c : Fin 24,
    ∀ e ∈ positive20 11 c.val ++ negative20 11 c.val,
      (e >>> 8) / 4 < modeCount 56 ∧ Nat.mod (e >>> 8) 4 < signOrder 56 ∧
      ((e >>> 4) &&& 15) < (modeDiv 56 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_12 : ∀ c : Fin 32,
    ∀ p : Fin 4, ∀ mIdx : Fin 4, ∀ j : Fin (modeDiv 96 mIdx.val).totient,
      weightSum (positive20 12 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 12 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 96 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_12 : ∀ c : Fin 32,
    ∀ e ∈ positive20 12 c.val ++ negative20 12 c.val,
      (e >>> 8) / 4 < modeCount 96 ∧ Nat.mod (e >>> 8) 4 < signOrder 96 ∧
      ((e >>> 4) &&& 15) < (modeDiv 96 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_13 : ∀ c : Fin 40,
    ∀ p : Fin 4, ∀ mIdx : Fin 4, ∀ j : Fin (modeDiv 88 mIdx.val).totient,
      weightSum (positive20 13 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 13 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 88 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_13 : ∀ c : Fin 40,
    ∀ e ∈ positive20 13 c.val ++ negative20 13 c.val,
      (e >>> 8) / 4 < modeCount 88 ∧ Nat.mod (e >>> 8) 4 < signOrder 88 ∧
      ((e >>> 4) &&& 15) < (modeDiv 88 ((e >>> 8) / 4)).totient := by decide +kernel
private theorem valid_gid_14 : ∀ c : Fin 48,
    ∀ p : Fin 4, ∀ mIdx : Fin 6, ∀ j : Fin (modeDiv 104 mIdx.val).totient,
      weightSum (positive20 14 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) -
      weightSum (negative20 14 c.val) (fun tg j0 => if tg = tagOf p.val mIdx.val ∧ j0 = j.val then 1 else 0) =
        entryBasisFast 104 p.val mIdx.val c.val j.val := by decide +kernel
private theorem supp_gid_14 : ∀ c : Fin 48,
    ∀ e ∈ positive20 14 c.val ++ negative20 14 c.val,
      (e >>> 8) / 4 < modeCount 104 ∧ Nat.mod (e >>> 8) 4 < signOrder 104 ∧
      ((e >>> 4) &&& 15) < (modeDiv 104 ((e >>> 8) / 4)).totient := by decide +kernel

theorem validTable {q c p mIdx j : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q)
    (hp : p < signOrder q) (hmIdx : mIdx < modeCount q) (hj : j < (modeDiv q mIdx).totient) :
    weightSum (positive20 (groupId q) c) (fun tg j0 => if tg = tagOf p mIdx ∧ j0 = j then 1 else 0) -
    weightSum (negative20 (groupId q) c) (fun tg j0 => if tg = tagOf p mIdx ∧ j0 = j then 1 else 0) =
      entryBasis q p mIdx c j := by
  rw [← entryBasisFast_eq hm hmIdx]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact valid_gid_0 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_9 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_1 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_1 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_10 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_2 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_10 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_3 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_11 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_10 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_4 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_11 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_6 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_5 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_11 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_13 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_8 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_12 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_7 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩
  · exact valid_gid_14 ⟨c, hc⟩ ⟨p, hp⟩ ⟨mIdx, hmIdx⟩ ⟨j, hj⟩

theorem validSupp {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q)
    (e : ℕ) (he : e ∈ positive20 (groupId q) c ++ negative20 (groupId q) c) :
    (e >>> 8) / 4 < modeCount q ∧ Nat.mod (e >>> 8) 4 < signOrder q ∧
    ((e >>> 4) &&& 15) < (modeDiv q ((e >>> 8) / 4)).totient := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact supp_gid_0 ⟨c, hc⟩ e he
  · exact supp_gid_9 ⟨c, hc⟩ e he
  · exact supp_gid_1 ⟨c, hc⟩ e he
  · exact supp_gid_1 ⟨c, hc⟩ e he
  · exact supp_gid_10 ⟨c, hc⟩ e he
  · exact supp_gid_2 ⟨c, hc⟩ e he
  · exact supp_gid_10 ⟨c, hc⟩ e he
  · exact supp_gid_3 ⟨c, hc⟩ e he
  · exact supp_gid_11 ⟨c, hc⟩ e he
  · exact supp_gid_10 ⟨c, hc⟩ e he
  · exact supp_gid_4 ⟨c, hc⟩ e he
  · exact supp_gid_11 ⟨c, hc⟩ e he
  · exact supp_gid_6 ⟨c, hc⟩ e he
  · exact supp_gid_5 ⟨c, hc⟩ e he
  · exact supp_gid_11 ⟨c, hc⟩ e he
  · exact supp_gid_13 ⟨c, hc⟩ e he
  · exact supp_gid_8 ⟨c, hc⟩ e he
  · exact supp_gid_12 ⟨c, hc⟩ e he
  · exact supp_gid_7 ⟨c, hc⟩ e he
  · exact supp_gid_14 ⟨c, hc⟩ e he

private theorem weightSum_modes {q : ℕ} (hm : Even4AP.Good20 q) (xs : List ℕ) (f : ℕ → ℕ → ℤ)
    (supp : ∀ e ∈ xs, (e >>> 8) / 4 < modeCount q ∧ Nat.mod (e >>> 8) 4 < signOrder q ∧
      ((e >>> 4) &&& 15) < (modeDiv q ((e >>> 8) / 4)).totient) :
    weightSum xs f =
      ∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), ∑ j0 ∈ range (modeDiv q mIdx).totient,
        weightSum xs (fun a b => if a = tagOf p mIdx ∧ b = j0 then 1 else 0) * f (tagOf p mIdx) j0 := by
  have hs4 : signOrder q ≤ 4 := by rcases signOrder_le_4 hm with h | h <;> omega
  have hfold (l : List ℕ) (g : ℕ → ℤ) (a : ℤ) :
      l.foldl (fun acc e => acc + g e) a = a + (l.map g).sum := by
    induction l generalizing a with
    | nil => simp
    | cons h t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  have hmap (l : List ℕ) (g : ℕ → ℕ → ℤ) :
      weightSum l g = (l.map (fun e => ((e &&& 15 : ℕ) : ℤ) * g (e >>> 8) ((e >>> 4) &&& 15))).sum := by
    unfold weightSum; rw [hfold, zero_add]
  induction xs with
  | nil => simp [hmap]
  | cons h t ih =>
    have ih' := ih (fun e he => supp e (List.mem_cons_of_mem _ he))
    have h0 := supp h (List.mem_cons_self ..)
    simp only [hmap, List.map_cons, List.sum_cons] at ih' ⊢
    have hsplit : ((h &&& 15 : ℕ) : ℤ) * f (h >>> 8) ((h >>> 4) &&& 15) =
        ∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), ∑ j0 ∈ range (modeDiv q mIdx).totient,
          ((h &&& 15 : ℕ) : ℤ) * (if h >>> 8 = tagOf p mIdx ∧ ((h >>> 4) &&& 15) = j0 then 1 else 0) *
            f (tagOf p mIdx) j0 := by
      have htg : tagOf (Nat.mod (h >>> 8) 4) ((h >>> 8) / 4) = h >>> 8 := by
        unfold tagOf; exact Nat.div_add_mod (h >>> 8) 4
      rw [Finset.sum_eq_single ((h >>> 8) / 4)]
      · rw [Finset.sum_eq_single (Nat.mod (h >>> 8) 4)]
        · rw [Finset.sum_eq_single ((h >>> 4) &&& 15)]
          · simp [htg]
          · intro b _ hb; simp [Ne.symm hb]
          · intro hc; exact (hc (mem_range.mpr h0.2.2)).elim
        · intro b hb_mem hb
          have hb4 : b < 4 := (mem_range.mp hb_mem).trans_le hs4
          apply Finset.sum_eq_zero; intro j0 _
          have hne : h >>> 8 ≠ tagOf b ((h >>> 8) / 4) := by
            intro heq
            have : Nat.mod (h >>> 8) 4 = b := by
              have hmod_eq := congrArg (fun z => Nat.mod z 4) heq
              unfold tagOf at hmod_eq
              exact hmod_eq.trans ((Nat.mul_add_mod 4 ((h >>> 8) / 4) b).trans (Nat.mod_eq_of_lt hb4))
            exact hb this.symm
          simp [hne]
        · intro hc; exact (hc (mem_range.mpr h0.2.1)).elim
      · intro a _ ha
        apply Finset.sum_eq_zero; intro b hb
        apply Finset.sum_eq_zero; intro j0 _
        have hb4 : b < 4 := (mem_range.mp hb).trans_le hs4
        have hne : h >>> 8 ≠ tagOf b a := by
          intro heq
          have : (h >>> 8) / 4 = a := by unfold tagOf at heq; omega
          exact ha this.symm
        simp [hne]
      · intro hc; exact (hc (mem_range.mpr h0.1)).elim
    rw [hsplit, ih']
    simp only [← Finset.sum_add_distrib, mul_assoc]
    apply sum_congr rfl; intro mIdx _
    apply sum_congr rfl; intro p _
    apply sum_congr rfl; intro j0 _
    split_ifs <;> ring

end Even4AP.TraceTablesEven

namespace Even4AP.TraceIdentitiesEven
open Finset Polynomial PrimePowerAP PrimePowerAP.ClassProduct PrimePowerAP.ScalarLayers
open Even4AP.GroupEven Even4AP.PlansEven Even4AP.ScalarLayersEven Even4AP.PackedPowerEven
open Even4AP.FactorCycloEven Even4AP.TraceTablesEven

def combined (q c : ℕ) (x : ℕ → ℕ → ℕ) : ℤ :=
  ∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), ∑ j ∈ range (modeDiv q mIdx).totient,
    entryBasis q p mIdx c j * (x (tagOf p mIdx) j : ℤ)

theorem entryFull_eq {q p mIdx c b : ℕ} (hm : Even4AP.Good20 q) (hp : p < signOrder q)
    (hmIdx : mIdx < modeCount q) (hc : c < size q) (hb : b < size q) :
    entryFull q p mIdx c b =
      ∑ j ∈ range (modeDiv q mIdx).totient, entryBasis q p mIdx c j * coord q p mIdx j b := by
  let m := cycm q
  have mp := cycm_pos hm
  have hs0 : signOrder q ≤ 4 := by rcases signOrder_le_4 hm with h | h <;> omega
  unfold size at hc hb
  have hpc : c / m < 4 := (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).trans_le hs0
  have hpb : b / m < 4 := (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])).trans_le hs0
  have hp4 : p < 4 := hp.trans_le hs0
  have heb : RamanujanWeights.coefficient (modeDiv q mIdx)
        (Nat.mod (modeProj q mIdx (Nat.mod c (cycm q)) + modeDiv q mIdx -
          modeProj q mIdx (Nat.mod b (cycm q))) (modeDiv q mIdx)) =
      ∑ j ∈ range (modeDiv q mIdx).totient,
        RamanujanWeights.coefficient (modeDiv q mIdx)
          (Nat.mod (modeProj q mIdx (Nat.mod c (cycm q)) + modeDiv q mIdx - j) (modeDiv q mIdx)) *
          baseCoordEven (modeDiv q mIdx) j (modeProj q mIdx (Nat.mod b (cycm q))) :=
    entry_basis (modeDiv_supported hm hmIdx)
      (modeProj_lt hm hmIdx (Nat.mod_lt c mp)) (modeProj_lt hm hmIdx (Nat.mod_lt b mp))
  rw [entryFull, signChar_mul hp4 hpc hpb, heb, Finset.mul_sum]
  apply sum_congr rfl; intro j _
  unfold entryBasis coord
  ring

theorem trace_polyEven {q p mIdx c : ℕ} (hm : Even4AP.Good20 q) (hp : p < signOrder q)
    (hmIdx : mIdx < modeCount q) (hc : c < size q) (k : ℕ) :
    (∑ j ∈ range (modeDiv q mIdx).totient, C (entryBasis q p mIdx c j) * signedPolyEven q p mIdx j k) =
      ∑ b ∈ range (size q), C (entryFull q p mIdx c b) * (CP20 q k b).map (Nat.castRingHom ℤ) := by
  simp only [signedPolyEven_forward hm, Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro b hb
  simp_rw [← mul_assoc, ← C_mul, ← sum_mul, ← map_sum]
  rw [entryFull_eq hm hp hmIdx hc (mem_range.mp hb)]

theorem complete_matrixEven {q : ℕ} (hm : Even4AP.Good20 q) (c : ℕ) (hc : c < size q) (P : ℕ → ℤ[X]) :
    (∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), ∑ b ∈ range (size q),
      C (entryFull q p mIdx c b) * P b) = C (size q : ℤ) * P c := by
  have mp := cycm_pos hm
  have hsb := signBits_spec hm
  have hso : signOrder q = 2 ^ signBits q := rfl
  have diag (b : ℕ) (hb : b < size q) :
      (∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), entryFull q p mIdx c b) =
        if c = b then (size q : ℤ) else 0 := by
    let sc := c / cycm q
    let ec := Nat.mod c (cycm q)
    let sb := b / cycm q
    let eb := Nat.mod b (cycm q)
    have hsc : sc < 2 ^ signBits q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hc)
    have hsb0 : sb < 2 ^ signBits q := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hb)
    have hec : ec < cycm q := Nat.mod_lt c mp
    have heb : eb < cycm q := Nat.mod_lt b mp
    have hsum1 : (∑ p ∈ range (signOrder q), signChar p (sc ^^^ sb)) =
        if sc = sb then (signOrder q : ℤ) else 0 := by
      simpa only [hso, Nat.cast_pow, Nat.cast_ofNat] using signChar_ortho hsb hsc hsb0
    have hsum2 := cyc_diagonal hm hec heb
    calc
      _ = ∑ mIdx ∈ range (modeCount q), (RamanujanWeights.coefficient (modeDiv q mIdx)
            (Nat.mod (modeProj q mIdx ec + modeDiv q mIdx - modeProj q mIdx eb) (modeDiv q mIdx)) *
            ∑ p ∈ range (signOrder q), signChar p (sc ^^^ sb)) := by
          apply sum_congr rfl; intro mIdx _
          rw [Finset.mul_sum]
          apply sum_congr rfl; intro p _
          unfold entryFull; ring
      _ = (∑ mIdx ∈ range (modeCount q), RamanujanWeights.coefficient (modeDiv q mIdx)
            (Nat.mod (modeProj q mIdx ec + modeDiv q mIdx - modeProj q mIdx eb) (modeDiv q mIdx))) *
          (∑ p ∈ range (signOrder q), signChar p (sc ^^^ sb)) := by rw [← Finset.sum_mul]
      _ = (if ec = eb then (cycm q : ℤ) else 0) * (if sc = sb then (signOrder q : ℤ) else 0) := by
          rw [hsum1, hsum2]
      _ = if c = b then (size q : ℤ) else 0 := by
          have hc_eq : c = cycm q * sc + ec := (Nat.div_add_mod c (cycm q)).symm
          have hb_eq : b = cycm q * sb + eb := (Nat.div_add_mod b (cycm q)).symm
          by_cases hcb : c = b
          · simp [hcb, sc, ec, sb, eb, size, mul_comm]
          · have hneq : ¬ (ec = eb ∧ sc = sb) := by
              rintro ⟨he, hs⟩
              exact hcb (by rw [hc_eq, hb_eq, he, hs])
            split_ifs with h1 h2
            · exact (hneq ⟨h1, h2⟩).elim
            all_goals simp
  calc
    _ = ∑ b ∈ range (size q), ∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q),
          C (entryFull q p mIdx c b) * P b := by
        calc
          _ = ∑ mIdx ∈ range (modeCount q), ∑ b ∈ range (size q), ∑ p ∈ range (signOrder q),
                C (entryFull q p mIdx c b) * P b := by
              apply sum_congr rfl; intro mIdx _; exact Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ b ∈ range (size q), C (if c = b then (size q : ℤ) else 0) * P b := by
        apply sum_congr rfl; intro b hb
        simp_rw [← Finset.sum_mul, ← map_sum]
        exact congrArg (fun z => C z * P b) (diag b (mem_range.mp hb))
    _ = C (size q : ℤ) * P c := by
        rw [Finset.sum_eq_single_of_mem c (mem_range.mpr hc)]
        · simp
        · intro b _ hne; simp [Ne.symm hne]

abbrev scale20 (q k : ℕ) := (2 ^ (Even4AP.width q)) ^ (Even4AP.span q k)
def output20 (q k c : ℕ) (x : ℕ → ℕ → ℕ) :=
  FullCyclicReconstruction.read (size q) (1 <<< bits20 q k) (combined q c x)

abbrev Valid20 {q : ℕ} (k : ℕ) (_hm : Even4AP.Good20 q) (x : ℕ → ℕ → ℕ) :=
  ∀ p < signOrder q, ∀ mIdx < modeCount q, ∀ j < (modeDiv q mIdx).totient,
    (x (tagOf p mIdx) j : ℤ) ≡ evaluationEven q p mIdx k j [ZMOD ↑(size q * scale20 q k)]

theorem asValid20 {q k : ℕ} (hm : Even4AP.Good20 q) (layers : (p mIdx : ℕ) → LayerEven q p mIdx k) :
    Valid20 k hm (combinedData20 layers) := by
  intro p hp mIdx hmIdx j hj
  have hs4 : signOrder q ≤ 4 := by rcases signOrder_le_4 hm with h | h <;> omega
  have hp4 : p < 4 := hp.trans_le hs4
  have htag_m : tagOf p mIdx / 4 = mIdx := by unfold tagOf; omega
  have htag_p : Nat.mod (tagOf p mIdx) 4 = p := by
    unfold tagOf; exact (Nat.mul_add_mod 4 mIdx p).trans (Nat.mod_eq_of_lt hp4)
  have e := (layers p mIdx).valid ⟨j, hj⟩
  rw [combinedData20, htag_m, htag_p, FactorBasis.extend, dite_eq_left hj]
  simpa only [period20, FactorMixer.modulus, bits20, pow_mul, scale20] using e

theorem output20_eq {q k c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (x : ℕ → ℕ → ℕ)
    (ok : Valid20 k hm x) : Exact (Even4AP.width q) (Even4AP.span q k) (CP20 q k c) (output20 q k c x) := by
  have qm : 0 < size q := GroupEven.size_pos hm
  rw [output20, bits20, Nat.one_shiftLeft, pow_mul]
  apply FullCyclicReconstruction.read_eq qm
  let b : ℕ := 2 ^ (Even4AP.width q)
  have law (mIdx : ℕ) (hmIdx : mIdx ∈ range (modeCount q)) (p : ℕ) (hp : p ∈ range (signOrder q)) :
      (∑ j ∈ range (modeDiv q mIdx).totient, C (entryBasis q p mIdx c j) * signedPolyEven q p mIdx j k) =
        ∑ t ∈ range (size q), C (entryFull q p mIdx c t) * (CP20 q k t).map (Nat.castRingHom ℤ) :=
    trace_polyEven hm (mem_range.mp hp) (mem_range.mp hmIdx) hc k
  have all :
      (∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), ∑ j ∈ range (modeDiv q mIdx).totient,
        C (entryBasis q p mIdx c j) * signedPolyEven q p mIdx j k) =
      C (size q : ℤ) * (CP20 q k c).map (Nat.castRingHom ℤ) := by
    calc
      _ = ∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), ∑ t ∈ range (size q),
            C (entryFull q p mIdx c t) * (CP20 q k t).map (Nat.castRingHom ℤ) := by
          apply sum_congr rfl; intro mIdx hmIdx
          apply sum_congr rfl; intro p hp
          exact law mIdx hmIdx p hp
      _ = _ := complete_matrixEven hm c hc _
  have val := congrArg (fun P : ℤ[X] => P.eval ((Nat.castRingHom ℤ) b)) all
  simp only [eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, eval_map_apply] at val
  let y : ℕ := (CP20 q k c).eval b
  have casted : ((size q * y : ℕ) : ℤ) = (size q : ℤ) * (y : ℤ) := Nat.cast_mul ..
  have total : combined q c x ≡
      (∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), ∑ j ∈ range (modeDiv q mIdx).totient,
        entryBasis q p mIdx c j * evaluationEven q p mIdx k j)
      [ZMOD ↑(size q * scale20 q k)] :=
    Int.ModEq.sum fun mIdx hmIdx => Int.ModEq.sum fun p hp => Int.ModEq.sum fun j hj =>
      (ok p (mem_range.mp hp) mIdx (mem_range.mp hmIdx) j (mem_range.mp hj)).mul_left (entryBasis q p mIdx c j)
  have target : (∑ mIdx ∈ range (modeCount q), ∑ p ∈ range (signOrder q), ∑ j ∈ range (modeDiv q mIdx).totient,
      entryBasis q p mIdx c j * evaluationEven q p mIdx k j) = (size q : ℤ) * (y : ℤ) := val
  rw [target, ← casted] at total
  exact total

def run20 (m bits : ℕ) (pos neg : List ℕ) (x : ℕ → ℕ → ℕ) : ℕ :=
  let M := m <<< bits
  let pr := FactorMachine.cut m bits (sumList pos x)
  let nr := FactorMachine.cut m bits (sumList neg x)
  let diff := if nr ≤ pr then pr - nr else pr + M - nr
  diff / m

theorem combined_eq {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (x : ℕ → ℕ → ℕ) :
    ((sumList (positive20 (groupId q) c) x : ℤ) - (sumList (negative20 (groupId q) c) x : ℤ)) =
      combined q c x := by
  have hp_supp : ∀ e ∈ positive20 (groupId q) c, (e >>> 8) / 4 < modeCount q ∧
      Nat.mod (e >>> 8) 4 < signOrder q ∧ ((e >>> 4) &&& 15) < (modeDiv q ((e >>> 8) / 4)).totient :=
    fun e he => validSupp hm hc e (List.mem_append_left _ he)
  have hn_supp : ∀ e ∈ negative20 (groupId q) c, (e >>> 8) / 4 < modeCount q ∧
      Nat.mod (e >>> 8) 4 < signOrder q ∧ ((e >>> 4) &&& 15) < (modeDiv q ((e >>> 8) / 4)).totient :=
    fun e he => validSupp hm hc e (List.mem_append_right _ he)
  rw [sumList_cast, sumList_cast,
    weightSum_modes hm (positive20 (groupId q) c) (fun tg j => (x tg j : ℤ)) hp_supp,
    weightSum_modes hm (negative20 (groupId q) c) (fun tg j => (x tg j : ℤ)) hn_supp]
  simp only [← sum_sub_distrib, ← sub_mul]
  unfold combined
  apply sum_congr rfl; intro mIdx hmIdx
  apply sum_congr rfl; intro p hp
  apply sum_congr rfl; intro j hj
  rw [validTable hm hc (mem_range.mp hp) (mem_range.mp hmIdx) (mem_range.mp hj)]

theorem run20_eq {q c : ℕ} (hm : Even4AP.Good20 q) (hc : c < size q) (bits : ℕ) (x : ℕ → ℕ → ℕ) :
    run20 (size q) bits (positive20 (groupId q) c) (negative20 (groupId q) c) x =
      FullCyclicReconstruction.read (size q) (1 <<< bits) (combined q c x) := by
  let m := size q
  have hm0 : 0 < m := GroupEven.size_pos hm
  let M := m * 2 ^ bits
  have hM : 0 < M := Nat.mul_pos hm0 (Nat.two_pow_pos _)
  have hshift : m <<< bits = M := Nat.shiftLeft_eq m bits
  have h1bits : m * (1 <<< bits) = M := by rw [Nat.one_shiftLeft]
  unfold run20 FullCyclicReconstruction.read FullCyclicReconstruction.numerator
  rw [FactorMixer.cut_eq, FactorMixer.cut_eq, FactorMixer.modulus, hshift, h1bits, ← combined_eq hm hc x]
  dsimp only
  let P := sumList (positive20 (groupId q) c) x
  let N := sumList (negative20 (groupId q) c) x
  have hpr : Nat.mod P M < M := Nat.mod_lt P hM
  have hnr : Nat.mod N M < M := Nat.mod_lt N hM
  congr 1
  have hP_eq : ((Nat.mod P M : ℕ) : ℤ) ≡ (P : ℤ) [ZMOD (M : ℤ)] := by
    exact_mod_cast (Nat.mod_modEq P M)
  have hN_eq : ((Nat.mod N M : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (M : ℤ)] := by
    exact_mod_cast (Nat.mod_modEq N M)
  change (if Nat.mod N M ≤ Nat.mod P M then Nat.mod P M - Nat.mod N M else Nat.mod P M + M - Nat.mod N M) =
    (Int.emod ((P : ℤ) - (N : ℤ)) (M : ℤ)).toNat
  split_ifs with hle
  · have hsub : ((Nat.mod P M - Nat.mod N M : ℕ) : ℤ) = (Nat.mod P M : ℤ) - (Nat.mod N M : ℤ) :=
      Nat.cast_sub hle
    have hm1 : ((Nat.mod P M - Nat.mod N M : ℕ) : ℤ) ≡ (P : ℤ) - (N : ℤ) [ZMOD (M : ℤ)] :=
      hsub ▸ hP_eq.sub hN_eq
    have hmod : Int.emod ((P : ℤ) - (N : ℤ)) (M : ℤ) = ((Nat.mod P M - Nat.mod N M : ℕ) : ℤ) :=
      Eq.trans hm1.symm (Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (by exact_mod_cast (show Nat.mod P M - Nat.mod N M < M by omega)))
    rw [hmod, Int.toNat_natCast]
  · have hlt : Nat.mod P M < Nat.mod N M := Nat.lt_of_not_ge hle
    have hle2 : Nat.mod N M ≤ Nat.mod P M + M := by omega
    have hsub : ((Nat.mod P M + M - Nat.mod N M : ℕ) : ℤ) =
        (Nat.mod P M : ℤ) + (M : ℤ) - (Nat.mod N M : ℤ) := by
      rw [Nat.cast_sub hle2, Nat.cast_add]
    have hM0 : ((M : ℤ) ≡ 0 [ZMOD (M : ℤ)]) := by simp [Int.ModEq]
    have hm1 : ((Nat.mod P M + M - Nat.mod N M : ℕ) : ℤ) ≡ (P : ℤ) - (N : ℤ) [ZMOD (M : ℤ)] := by
      rw [hsub]
      simpa only [add_zero] using (hP_eq.add hM0).sub hN_eq
    have hmod : Int.emod ((P : ℤ) - (N : ℤ)) (M : ℤ) = ((Nat.mod P M + M - Nat.mod N M : ℕ) : ℤ) :=
      Eq.trans hm1.symm (Int.emod_eq_of_lt (Int.natCast_nonneg _)
        (by exact_mod_cast (show Nat.mod P M + M - Nat.mod N M < M by omega)))
    rw [hmod, Int.toNat_natCast]

noncomputable def rows20 {q k : ℕ} (hm : Even4AP.Good20 q) (x : ℕ → ℕ → ℕ) (ok : Valid20 k hm x) :
    ScalarLayersEven.Rows20 q k where
  data c := run20 (size q) (bits20 q k) (positive20 (groupId q) c) (negative20 (groupId q) c) x
  correct c hc := (run20_eq (c := c) hm hc (bits20 q k) x).trans (output20_eq hm hc x ok)

end Even4AP.TraceIdentitiesEven
