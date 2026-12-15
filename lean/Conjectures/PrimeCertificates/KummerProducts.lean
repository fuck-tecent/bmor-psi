import Mathlib

/- Cyclic Kummer shifts and short monomials.
Reference: fchvvjchvccj-cmyk/prime-certificates-bit-complexity,
docs/worklog/2026-12-15-screen-order.md. -/

namespace KProd
open Finset

theorem count (e : ℕ) (he : 2 ≤ e) :
    ((univ : Finset (Fin e → Fin e)).filter
      (fun a => (∑ i : Fin e, (a i).val) < e)).card = Nat.choose (2 * e - 1) (e - 1) := by
  let V := (univ : Finset (Fin e → Fin e)).filter (fun a => (∑ i, (a i).val) < e)
  let pad : ↥V → {P : Fin (e+1) → ℕ // ∑ i, P i = e-1} := fun a =>
    ⟨Fin.cons (e-1 - ∑ i, (a.val i).val) (fun i => (a.val i).val), by
      rw [Fin.sum_cons]
      have ha : (∑ i, (a.val i).val) < e := (mem_filter.mp a.property).2
      omega⟩
  have hi : Function.Injective pad := by
    intro a b h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hc := congrArg (fun t => t.val (Fin.succ i)) h
    simpa only [pad, Fin.cons_succ] using hc
  have hs : Function.Surjective pad := by
    rintro ⟨p,hp⟩
    rw [Fin.sum_univ_succ] at hp
    have hsum : (∑ i : Fin e, p i.succ) < e := by omega
    let a : Fin e → Fin e := fun i => ⟨p i.succ, lt_of_le_of_lt
      (single_le_sum (f := fun j : Fin e => p j.succ) (fun j _ => Nat.zero_le _) (mem_univ i)) hsum⟩
    refine ⟨⟨a, mem_filter.mpr ⟨mem_univ _, hsum⟩⟩, ?_⟩
    apply Subtype.ext
    funext i
    cases i using Fin.cases with
    | zero =>
        simp only [pad, Fin.cons_zero, a]
        omega
    | succ i => simp only [pad, Fin.cons_succ, a]
  rw [card_eq_of_equiv_fintype ((Equiv.ofBijective pad ⟨hi,hs⟩).trans
    (Sym.equivNatSumOfFintype (Fin (e+1)) (e-1)).symm), Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

end KProd

namespace KProd
open Finset

theorem shift {F : Type} [Field F] (e N : ℕ) (z x : F) (he : 2 ≤ e)
    (hz : orderOf z = e)
    (h : ∀ i : Fin e, (z ^ i.val * x - 1) ^ N = z ^ ((i.val + 1) % e) * x - 1)
    (a : Fin e → Fin e) (j : ℕ) :
    (∏ i : Fin e, (z ^ i.val * x - 1) ^ (a i).val) ^ (N^j) =
      ∏ i : Fin e, (z ^ i.val * (z^j * x) - 1) ^ (a i).val := by
  have red (k : ℕ) : z ^ (k % e) = z ^ k := by
    rw [← hz]
    exact pow_mod_orderOf z k
  have step (k : ℕ) : (z ^ k * x - 1) ^ N = z ^ (k+1) * x - 1 := by
    have hs := h ⟨k % e,Nat.mod_lt k (by omega)⟩
    change (z ^ (k % e) * x - 1) ^ N = z ^ ((k % e+1) % e) * x - 1 at hs
    rw [red,red,pow_succ,red,← pow_succ] at hs
    exact hs
  have cyc (k t : ℕ) : (z ^ k * x - 1) ^ (N^t) = z ^ (k+t) * x - 1 := by
    induction t with
    | zero => rw [pow_zero,pow_one,add_zero]
    | succ t ih => rw [pow_succ N,pow_mul,ih,step,Nat.add_assoc]
  rw [← Finset.prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_mul,Nat.mul_comm,pow_mul,cyc,pow_add,mul_assoc]

end KProd

namespace KProd
open Polynomial Finset

noncomputable def pol {F : Type} [Field F] {e : ℕ} (z : F) (a : Fin e → Fin e) :
    Polynomial F := ∏ i : Fin e, (C (z ^ i.val) * X - 1) ^ (a i).val

theorem unique {F : Type} [Field F] {e : ℕ} (z : F) (he : 2 ≤ e) (hz : orderOf z = e)
    (a b : Fin e → Fin e) (h : pol z a = pol z b) : a = b := by
  have hn : z ≠ 0 := by
    rintro rfl
    rw [orderOf_zero] at hz
    omega
  have hr : IsPrimitiveRoot z e := hz ▸ IsPrimitiveRoot.orderOf z
  funext i
  let L (j : Fin e) := C (z ^ j.val) * X - 1
  let rest (u : Fin e → Fin e) := ∏ j ∈ univ.erase i, (L j) ^ (u j).val
  have splitprod (u : Fin e → Fin e) : pol z u = L i ^ (u i).val * rest u :=
    (mul_prod_erase univ (fun j => L j ^ (u j).val) (mem_univ i)).symm
  have hnL : L i ≠ 0 := by
    intro heq
    have hv := congrArg (eval 0) heq
    simp [L] at hv
  let x := (z ^ i.val)⁻¹
  have hi : eval x (L i) = 0 := by
    rw [show L i = C (z ^ i.val) * X - 1 from rfl, eval_sub, eval_mul, eval_C, eval_X,
      eval_one, mul_inv_cancel₀ (pow_ne_zero _ hn), sub_self]
  have hu (u : Fin e → Fin e) : eval x (rest u) ≠ 0 := by
    unfold rest
    rw [eval_prod]
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    rw [eval_pow]
    apply pow_ne_zero
    rw [show L j = C (z ^ j.val) * X - 1 from rfl, eval_sub, eval_mul, eval_C, eval_X, eval_one]
    intro hv
    have heq := (mul_inv_eq_one₀ (pow_ne_zero i.val hn)).mp (sub_eq_zero.mp hv)
    exact (mem_erase.mp hj).1 (Fin.ext (hr.pow_inj j.isLt i.isLt heq))
  have le (u v : Fin e → Fin e) (huv : pol z u = pol z v) : (u i).val ≤ (v i).val := by
    by_contra! ht
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht.le
    have hkp : k ≠ 0 := by omega
    rw [splitprod u,splitprod v,hk,pow_add,mul_assoc] at huv
    have ev := congrArg (eval x) (mul_left_cancel₀ (pow_ne_zero _ hnL) huv)
    rw [eval_mul,eval_pow,hi,zero_pow hkp,zero_mul] at ev
    exact hu v ev.symm
  exact Fin.ext (le_antisymm (le a b h) (le b a h.symm))

end KProd

namespace KProd
open Polynomial Finset

theorem low {F : Type} [Field F] {e : ℕ} (z : F) (a : Fin e → Fin e)
    (ha : (∑ i, (a i).val) < e) : (pol z a).natDegree < e := by
  unfold pol
  refine lt_of_le_of_lt ((natDegree_prod_le _ _).trans (sum_le_sum ?_)) ha
  intro i _
  rw [natDegree_pow]
  have hl : (C (z ^ i.val) * X - 1).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (le_of_eq natDegree_X)
    · simp
  simpa only [mul_one] using Nat.mul_le_mul_left (a i).val hl

theorem values {F : Type} [Field F] {e : ℕ} (z t : F) (a : Fin e → Fin e) :
    eval t (pol z a) = ∏ i : Fin e, (z ^ i.val * t - 1) ^ (a i).val := by
  simp only [pol, eval_prod, eval_pow, eval_sub,eval_mul,eval_C,eval_X,eval_one]

end KProd

theorem Conjectures.PrimeCertificates.KummerProducts : (by
  classical
  exact
    ∀ (F : Type) [Field F] (e N : ℕ) (z x : F), 2 ≤ e → 1 ≤ N →
      orderOf z = e → x ≠ 0 →
      let y := fun i : Fin e => z ^ i.val * x - 1
      (∀ i : Fin e, y i ^ N = z ^ ((i.val + 1) % e) * x - 1) →
      let V := (Finset.univ : Finset (Fin e → Fin e)).filter
        (fun a => (∑ i : Fin e, (a i).val) < e)
      (V.image (fun a => ∏ i : Fin e, y i ^ (a i).val)).card =
        Nat.choose (2 * e - 1) (e - 1)) := by
  classical
  intro F _ e N z x he _hN hz hx y h V
  have hr : IsPrimitiveRoot z e := hz ▸ IsPrimitiveRoot.orderOf z
  have hi : Function.Injective (fun i : Fin e => z^i.val * x) := by
    intro i j hij
    exact Fin.ext (hr.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx hij))
  refine Eq.trans (Finset.card_image_iff.mpr ?_) (KProd.count e he)
  intro a ha b hb hab
  apply KProd.unique z he hz a b
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hi
  · intro j
    rw [KProd.values, KProd.values, ← KProd.shift e N z x he hz h a,
      ← KProd.shift e N z x he hz h b]
    exact congrArg (fun t : F => t ^ (N^j.val)) hab
  rw [Fintype.card_fin]
  exact max_lt (KProd.low z a (Finset.mem_filter.mp ha).2)
    (KProd.low z b (Finset.mem_filter.mp hb).2)
