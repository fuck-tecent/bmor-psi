import Mathlib

noncomputable section
namespace WDRearrange
open Finset

private abbrev Idx (p e : ℕ) := Fin (2^e) × Fin (2^p)
private def wal (k : ℕ) (x y : Fin (2^k)) : ℂ :=
  ∏ i : Fin k, (-1 : ℂ)^((finFunctionFinEquiv.symm x i).val * (finFunctionFinEquiv.symm y i).val)
private def log5 (k x : ℕ) : ℕ := sInf {i : ℕ | 5^i ≡ 1+4*x [MOD 4*(2^k)]}
private def zeta (k : ℕ) : ℂ := (Complex.exp (2*Real.pi*Complex.I/(2 : ℂ)^k))⁻¹
private def digit {p e : ℕ} (j : Idx p e) := j.2.val + 2^p * j.1.val

private def leftM (p e : ℕ) : Matrix (Idx p e × Fin (2^p)) (Idx p e) ℂ := Matrix.of fun x j =>
  ∑ y : Fin (2^p), wal e x.1.1 j.1 * wal p x.1.2 y *
    zeta (p+e+(p+1)) ^ ((2*x.2.val+1)*log5 (p+e+(p+1)) (digit j + 2^(p+e)*y.val))
private def rightM (p e : ℕ) : Matrix (Idx p e) (Fin (2^p) × Fin (2^(p+e))) ℂ := Matrix.of fun j x =>
  wal p x.1 j.2 * (zeta (p+e+(p+1))^(2*2^p * log5 (p+e+(p+1)) (digit j))) ^ x.2.val

private lemma fiveOddLevel (t : ℕ) :
    ∃ c : ℕ, 5^(2^t) = 1 + (4*2^t)*(2*c+1) := by
  induction t with
  | zero => exact ⟨0, by norm_num⟩
  | succ t ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c + 2^t*(2*c+1)^2, ?_⟩
    rw [pow_succ, pow_mul, hc]
    ring

private lemma fiveOrder (k : ℕ) : orderOf (5 : ZMod (4*2^k)) = 2^k := by
  have he (n : ℕ) : (5 : ZMod (4*2^k))^n = 1 ↔ 1 ≡ 5^n [MOD 4*2^k] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
    exact eq_comm
  have ht : (5 : ZMod (4*2^k))^(2^k) = 1 := by
    rw [he, Nat.modEq_iff_exists_eq_add (Nat.succ_le_of_lt (by positivity))]
    obtain ⟨c,hc⟩ := fiveOddLevel k
    exact ⟨2*c+1,hc⟩
  cases k with
  | zero =>
    rw [pow_zero, orderOf_eq_one_iff]
    simpa using ht
  | succ t =>
    refine orderOf_eq_prime_pow ?_ ht
    rw [he, Nat.modEq_iff_exists_eq_add (Nat.succ_le_of_lt (by positivity))]
    rintro ⟨v,hv⟩
    obtain ⟨c,hc⟩ := fiveOddLevel t
    have hh : (4*2^t)*(2*c+1) = (4*2^t)*(2*v) := by
      rw [hc, pow_succ] at hv
      rw [Nat.add_left_cancel hv]
      ring
    have := Nat.eq_of_mul_eq_mul_left (by positivity) hh
    omega

private lemma fiveExpIff (k a b : ℕ) :
    5^a ≡ 5^b [MOD 4*2^k] ↔ a ≡ b [MOD 2^k] := by
  have ho : IsOfFinOrder (5 : ZMod (4*2^k)) := orderOf_pos_iff.mp (by rw [fiveOrder]; positivity)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ho.pow_eq_pow_iff_modEq, fiveOrder]

private lemma log5Spec (k x : ℕ) : 5^(log5 k x) ≡ 1+4*x [MOD 4*2^k] := by
  have hp : 0 < 2^k := by positivity
  have hex : ∀ i : Fin (2^k), ∃ j : Fin (2^k), 5^i.val ≡ 1+4*j.val [MOD 4*2^k] := by
    intro i
    have h4 : 1 ≡ 5^i.val [MOD 4] := by
      simpa using (show 1 ≡ 5 [MOD 4] by decide).pow i.val
    obtain ⟨z,hz⟩ := (Nat.modEq_iff_exists_eq_add (Nat.succ_le_of_lt (by positivity))).mp h4
    refine ⟨⟨z % 2^k,Nat.mod_lt z hp⟩, ?_⟩
    rw [hz]
    exact ((Nat.mod_modEq z (2^k)).symm.mul_left' 4).add_left 1
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply Nat.ModEq.eq_of_lt_of_lt _ i.isLt j.isLt
    apply (fiveExpIff k i.val j.val).mp
    exact (hf i).trans (by rw [hij]; exact (hf j).symm)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hinj ⟨x % 2^k, Nat.mod_lt x hp⟩
  have hi' := hf i
  rw [hi] at hi'
  exact Nat.sInf_mem (s := {j : ℕ | 5^j ≡ 1+4*x [MOD 4*2^k]})
    ⟨i.val,hi'.trans (((Nat.mod_modEq x (2^k)).mul_left' 4).add_left 1)⟩

private lemma log5Equiv (k a b d : ℕ) (hd : d ≤ k) :
    log5 k a ≡ log5 k b [MOD 2^d] ↔ a ≡ b [MOD 2^d] := by
  have hdiv : 4*2^d ∣ 4*2^k := mul_dvd_mul_left 4 (pow_dvd_pow 2 hd)
  have ha := (log5Spec k a).of_dvd hdiv
  have hb := (log5Spec k b).of_dvd hdiv
  rw [← fiveExpIff]
  exact ⟨fun h => Nat.ModEq.mul_left_cancel' (by decide : (4:ℕ) ≠ 0)
      (Nat.ModEq.add_left_cancel' 1 (ha.symm.trans (h.trans hb))),
    fun h => ha.trans (((h.mul_left' 4).add_left 1).trans hb.symm)⟩

private lemma rootCompare (k d a b : ℕ) (hd : d ≤ k) :
    (zeta k ^ (2^(k-d)*a) = zeta k ^ (2^(k-d)*b)) ↔ a ≡ b [MOD 2^d] := by
  have hk : (2:ℕ)^k ≠ 0 := by positivity
  have hz : IsPrimitiveRoot (zeta k) (2^k) := by
    simpa only [zeta, Nat.cast_pow, Nat.cast_ofNat] using (Complex.isPrimitiveRoot_exp _ hk).inv
  have he : (2:ℕ)^(k-d) * 2^d = 2^k := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [(hz.isOfFinOrder hk).pow_eq_pow_iff_modEq, ← hz.eq_orderOf, ← he]
  exact Nat.ModEq.mul_left_cancel_iff' (by positivity)

private lemma zetaNZ (k : ℕ) : zeta k ≠ 0 :=
  inv_ne_zero (Complex.exp_ne_zero _)

private lemma rightInj (p e : ℕ) : Function.Injective (fun j : Idx p e =>
    zeta (p+e+(p+1))^(2*2^p * log5 (p+e+(p+1)) (digit j))) := by
  intro i j hij
  have hd : p+e ≤ p+e+(p+1) := Nat.le_add_right _ _
  have hr := rootCompare (p+e+(p+1)) (p+e)
    (log5 (p+e+(p+1)) (digit i)) (log5 (p+e+(p+1)) (digit j)) hd
  rw [Nat.add_sub_cancel_left, pow_succ', log5Equiv _ _ _ _ hd] at hr
  have h := hr.mp hij
  rw [pow_add, mul_comm ((2:ℕ)^p) (2^e)] at h
  apply finProdFinEquiv.injective
  exact Fin.ext (h.eq_of_lt_of_lt (finProdFinEquiv i).isLt (finProdFinEquiv j).isLt)

private lemma leftInj (p e : ℕ) : ∀ i : Fin (2^e), Function.Injective (fun j : Fin (2^p) =>
    zeta (p+e+(p+1))^(2 * log5 (p+e+(p+1)) (digit (p:=p) (e:=e) (i,j)))) := by
  intro i j j' hj
  have h := congrArg (fun z : ℂ => z ^ (2^p : ℕ)) hj
  have he : (i,j) = (i,j') := by
    apply rightInj p e
    simpa only [← pow_mul, mul_assoc, mul_comm, mul_left_comm] using h
  exact congrArg Prod.snd he

private lemma walOrth (k : ℕ) (a b : Fin (2^k)) :
    (∑ x, wal k x a * wal k x b) = if a = b then ((2^k : ℕ) : ℂ) else 0 := by
  let e : (Fin k → Fin 2) ≃ Fin (2^k) := finFunctionFinEquiv
  let F (i : Fin k) (u : Fin 2) :=
    (-1:ℂ) ^ (u.val * (e.symm a i).val) * (-1:ℂ) ^ (u.val * (e.symm b i).val)
  have hbit (d c : Fin 2) :
      (∑ u : Fin 2, (-1:ℂ) ^ (u.val * d.val) * (-1:ℂ) ^ (u.val * c.val)) =
      if d = c then 2 else 0 := by
    fin_cases d <;> fin_cases c <;> norm_num [Fin.sum_univ_two]
  calc
    _ = ∑ v : Fin k → Fin 2, ∏ i, F i (v i) := by
      rw [← Equiv.sum_comp e]
      apply sum_congr rfl
      intro v _
      simp only [wal, F, e, Equiv.symm_apply_apply, prod_mul_distrib]
    _ = ∏ i, ∑ u : Fin 2, F i u := (Fintype.prod_sum F).symm
    _ = ∏ i, (if e.symm a i = e.symm b i then (2:ℂ) else 0) := by
      exact prod_congr rfl fun i _ => hbit (e.symm a i) (e.symm b i)
    _ = _ := by
      by_cases h : a = b
      · simp [h]
      · rw [ite_eq_right h]
        have hne : ¬ ∀ i, e.symm a i = e.symm b i :=
          fun h' => h (e.symm.injective (funext h'))
        obtain ⟨i, hi⟩ := not_forall.mp hne
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private lemma vanderCancel {ι : Type} [Fintype ι] (n : ℕ) (hn : Fintype.card ι = n)
    (a c : ι → ℂ) (ha : Function.Injective a)
    (h : ∀ k : Fin n, (∑ i, a i ^ k.val * c i) = 0) : ∀ i, c i = 0 := by
  let t : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  have hzero : c ∘ t = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (ha.comp t.injective) ?_
    intro k
    refine Eq.trans ?_ (h k)
    exact Fintype.sum_equiv t _ _ (fun j => mul_comm _ _)
  intro i
  obtain ⟨j, rfl⟩ := t.surjective i
  exact congrFun hzero j

private lemma rightKernel (p e : ℕ)
    (hi : Function.Injective (fun j : Idx p e =>
      zeta (p+e+(p+1))^(2*2^p * log5 (p+e+(p+1)) (digit j))))
    (c : Idx p e → ℂ) (h : (rightM p e).transpose.mulVec c = 0) : c = 0 := by
  let s : Fin (2^p) := ⟨0, by positivity⟩
  let a := fun j : Idx p e => zeta (p+e+(p+1))^(2*2^p * log5 (p+e+(p+1)) (digit j))
  have hn : Fintype.card (Idx p e) = 2^(p+e) := by
    simp [Idx, pow_add, Nat.mul_comm]
  have hz := vanderCancel (2^(p+e)) hn a (fun j => wal p s j.2 * c j) hi
  have hw : ∀ j : Idx p e, wal p s j.2 * c j = 0 := by
    apply hz
    intro k
    have hk := congrFun h (s, k)
    change (∑ j, wal p s j.2 * a j ^ k.val * c j) = 0 at hk
    refine Eq.trans ?_ hk
    exact Finset.sum_congr rfl (fun j _ => by ring)
  funext j
  have hnz : wal p s j.2 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  exact (mul_eq_zero.mp (hw j)).resolve_left hnz

private lemma leftKernel (p e : ℕ)
    (hi : ∀ i : Fin (2^e), Function.Injective (fun j : Fin (2^p) =>
      zeta (p+e+(p+1))^(2 * log5 (p+e+(p+1)) (digit (p:=p) (e:=e) (i,j)))))
    (c : Idx p e → ℂ) (h : (leftM p e).mulVec c = 0) : c = 0 := by
  have recover (k : ℕ) (b : Fin (2^k) → ℂ)
      (hb : ∀ x, (∑ y, wal k x y * b y) = 0) (a : Fin (2^k)) : b a = 0 := by
    have hz : ((2^k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))
    apply (mul_eq_zero.mp ?_).resolve_left hz
    calc
      ((2^k : ℕ) : ℂ) * b a =
          ∑ y, (∑ x, wal k x a * wal k x y) * b y := by
        simp_rw [walOrth]
        simp
      _ = ∑ x, wal k x a * (∑ y, wal k x y * b y) := by
        simp only [sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      _ = 0 := by simp [hb]
  let K := p+e+(p+1)
  let phase (m : Fin (2^p)) (j : Idx p e) (y : Fin (2^p)) :=
    zeta K ^ ((2*m.val+1) * log5 K (digit j + 2^(p+e)*y.val))
  have h1 (r : Fin (2^e)) (m : Fin (2^p)) :
      (∑ j : Idx p e, wal e r j.1 * (phase m j 0 * c j)) = 0 := by
    apply recover p (fun y => ∑ j : Idx p e, wal e r j.1 * (phase m j y * c j)) _ 0
    intro s
    simp only [mul_sum]
    rw [sum_comm]
    have hh := congrFun h ((r,s),m)
    change (∑ j : Idx p e, (∑ y, wal e r j.1 * wal p s y * phase m j y) * c j) = 0 at hh
    rw [← hh]
    apply sum_congr rfl
    intro j _
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by ring
  have h2 (i : Fin (2^e)) (m : Fin (2^p)) :
      (∑ j, phase m (i,j) 0 * c (i,j)) = 0 := by
    apply recover e (fun i => ∑ j, phase m (i,j) 0 * c (i,j)) _ i
    intro r
    simpa only [Fintype.sum_prod_type, mul_sum] using h1 r m
  funext ⟨i,j⟩
  let A (l : Fin (2^p)) := log5 K (digit (p:=p) (e:=e) (i,l))
  have hv := vanderCancel (ι := Fin (2^p)) (2^p) (Fintype.card_fin _)
    (fun l => zeta K ^ (2 * A l)) (fun l => zeta K ^ A l * c (i,l)) (hi i)
  have hm : ∀ m : Fin (2^p), (∑ l, (zeta K ^ (2 * A l)) ^ m.val * (zeta K ^ A l * c (i,l))) = 0 := by
    intro m
    rw [← h2 i m]
    apply sum_congr rfl
    intro l _
    simp only [phase, Fin.val_zero, mul_zero, add_zero, ← mul_assoc, ← pow_mul, ← pow_add, A]
    congr 2
    ring
  exact (mul_eq_zero.mp (hv hm j)).resolve_left (pow_ne_zero _ (zetaNZ K))

private lemma rankFactor {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
    (A : Matrix ι κ ℂ) (B : Matrix κ η ℂ) (s : ℂ) (hs : s ≠ 0)
    (hA : ∀ c, A.mulVec c = 0 → c = 0)
    (hB : ∀ c, B.transpose.mulVec c = 0 → c = 0) :
    (s • (A * B)).rank = Fintype.card κ := by
  have full {α : Type} (M : Matrix α κ ℂ) (hm : ∀ c, M.mulVec c = 0 → c = 0) :
      M.rank = Fintype.card κ := by
    have hi : Function.Injective M.mulVec := by
      intro x y hxy
      apply sub_eq_zero.mp
      apply hm
      rw [Matrix.mulVec_sub, hxy, sub_self]
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hi, Module.finrank_fintype_fun_eq_card]
  have ha := full A hA
  have hb := full B.transpose hB
  rw [Matrix.rank_transpose] at hb
  rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs)]
  have hlo := Matrix.rank_mul_ge A B
  rw [ha,hb] at hlo
  exact le_antisymm ((Matrix.rank_mul_le_left A B).trans_eq ha) (Nat.le_of_add_le_add_right hlo)

private lemma splitPhase
    (hlog : ∀ k a b d : ℕ, d ≤ k → (log5 k a ≡ log5 k b [MOD 2^d] ↔ a ≡ b [MOD 2^d]))
    (p e a y m h : ℕ) :
    let k := p+e+(p+1)
    let u := log5 k (a+2^(p+e)*y)
    zeta k ^ ((2*(m+2^p*h)+1)*u) =
    zeta k ^ ((2*m+1)*u) * (zeta k^(2*2^p * log5 k a))^h := by
  intro k u
  have hm : u ≡ log5 k a [MOD 2^(p+e)] :=
    (hlog k _ _ (p+e) (by unfold k; omega)).mpr (by simp [Nat.ModEq])
  have hz : zeta k ^ (2*2^p*u) = zeta k ^ (2*2^p * log5 k a) := by
    have hk : 2 * 2^p = (2:ℕ)^(k-(p+e)) := by
      rw [show k-(p+e) = p+1 by unfold k; omega, pow_succ,Nat.mul_comm]
    rw [hk]
    exact (rootCompare k (p+e) _ _ (by unfold k; omega)).mpr hm
  rw [show (2*(m+2^p*h)+1)*u = (2*m+1)*u + (2*2^p*u)*h by ring, pow_add,
      pow_mul _ (2*2^p*u),hz]

private def rawV (p e : ℕ) : Matrix (Idx p e × Fin (2^p)) (Fin (2^p) × Fin (2^(p+e))) ℂ :=
  Matrix.of fun x v =>
    (∑ j : Idx p e, ∑ y : Fin (2^p),
      wal p v.1 j.2 * wal e x.1.1 j.1 * wal p x.1.2 y *
      zeta (p+e+(p+1)) ^ ((2*(x.2.val+2^p*v.2.val)+1) *
        log5 (p+e+(p+1)) (digit j + 2^(p+e)*y.val))) /
        (((2^p:ℕ):ℂ)*((2^(p+e):ℕ):ℂ))

private lemma factorV
    (hlog : ∀ k a b d : ℕ, d ≤ k → (log5 k a ≡ log5 k b [MOD 2^d] ↔ a ≡ b [MOD 2^d]))
    (p e : ℕ) :
    rawV p e = (((2^p:ℕ):ℂ)*((2^(p+e):ℕ):ℂ))⁻¹ • (leftM p e * rightM p e) := by
  ext x v
  simp only [rawV, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    leftM,rightM,div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [splitPhase hlog p e (digit j) y.val x.2.val v.2.val]
  ring

end WDRearrange
end

open WDRearrange

theorem Conjectures.Goldbach.Ogp08Rank : (by
  classical
  exact
    ∀ p e : ℕ, 2 ≤ p → e ≤ 1 →
    let q := p+e
    let L := 2^p
    let H := 2^q
    let J := Fin (2^e) × Fin L
    let w := fun (k : ℕ) (x y : Fin (2^k)) => ∏ i : Fin k, (-1 : ℂ)^((finFunctionFinEquiv.symm x i).val * (finFunctionFinEquiv.symm y i).val)
    let u := fun x : ℕ => sInf {i : ℕ | 5^i ≡ 1+4*x [MOD 4*(2^(q+(p+1)))]}
    let root := (Complex.exp (2*Real.pi*Complex.I/(2 : ℂ)^(q+(p+1))))⁻¹
    let T := fun (r : J) (s : Fin L) (h : Fin H) (m : Fin L) =>
      (∑ j : J, ∑ y : Fin L, w p s j.2 * w e r.1 j.1 * w p r.2 y *
       root^((2*(m.val+L*h.val)+1)*u (j.2.val+L*j.1.val+H*y.val)))/((L : ℂ)*H)
    let V : Matrix (J × Fin L) (Fin L × Fin H) ℂ := Matrix.of (fun x y => T x.1 y.1 y.2 x.2)
    V.rank = H) := by
  intro p e _hp _he
  change (rawV p e).rank = 2^(p+e)
  rw [factorV log5Equiv p e]
  have hs : (((2^p:ℕ):ℂ)*((2^(p+e):ℕ):ℂ))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  exact (rankFactor (leftM p e) (rightM p e) _ hs
    (leftKernel p e (leftInj p e)) (rightKernel p e (rightInj p e))).trans
    (by simp [Idx, pow_add, Nat.mul_comm])
