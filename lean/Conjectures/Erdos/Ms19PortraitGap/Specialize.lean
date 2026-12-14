import Conjectures.Erdos.Ms19PortraitGap.Primitive
import Conjectures.Erdos.Ms19PortraitGap.Places
import Conjectures.Erdos.Ms19PortraitGap.Jump

/-!
Specialize the parameter to zero via a valuation ring. Period is preserved:
two distinct translates have divided difference one, whereas a multiplier
of the squaring map at a returning point cannot equal one.
-/

namespace Portrait
open IsLocalRing Sieve Finset

variable {K : Type} [Field K] [CharZero K] {c z : K} {n d : ℕ}

omit [CharZero K] in
lemma square_it (z : K) : it 0 z = squares z := by
  ext i
  induction i with
  | zero => simp [squares]
  | succ i ih => rw [it_succ,ih,add_zero,squares,squares,pow_succ (2:ℕ) i,pow_mul]

omit [CharZero K] in
lemma root_power (hn : 0 < n) (h : it 0 z n = z) (hz : z ≠ 0) :
    IsOfFinOrder z := by
  rw [square_it,squares] at h
  have hp := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne'
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2^n-1,by omega,?_⟩
  apply mul_right_cancel₀ hz
  rw [← pow_succ,Nat.sub_add_cancel hp.le,h,one_mul]

lemma zero_mult_ne (hn : 0 < n) (h : it 0 z n = z) : mult (it 0 z) n ≠ 1 := by
  by_cases hz : z = 0
  · have e : mult (it 0 z) n = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by rw [it_zero,hz,mul_zero])
    rw [e]
    exact zero_ne_one
  obtain ⟨k,hk,he⟩ := (root_power hn h hz).exists_pow_eq_one
  intro eq
  have e := congrArg (fun a => a^k) eq
  have aux (i : ℕ) : (it 0 z i)^k = 1 := by
    rw [square_it,squares,pow_right_comm,he,one_pow]
  change (mult (it 0 z) n)^k = (1:K)^k at e
  rw [mult, ← Finset.prod_pow,one_pow] at e
  simp only [mul_pow,aux,mul_one,Finset.prod_const,Finset.card_range,← pow_mul] at e
  exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (Nat.mul_pos hk hn).ne').ne
    (show 1 = 2^(k*n) by exact_mod_cast e.symm)

lemma preserve_period {R : Type} [CommRing R] [IsDomain R]
    (f : R →+* K) {u v : R} (h : it u v n = v)
    (hn : 0 < n) (hu : f u = 0) (hd : it u v d ≠ v) :
    it 0 (f v) d ≠ f v := by
  intro e
  have he : f ∘ it u v = it 0 (f v) := funext fun i => by rw [Function.comp_apply,it_map,hu]
  have h' := congrArg f h
  rw [it_map,hu] at h'
  have j := congrArg f (jump_one h hd)
  rw [map_jump,he,jump_eq_mult (periodic e),map_one] at j
  exact zero_mult_ne hn h' j

lemma square_combo (hn : 3 ≤ n) (h : it 0 z n = z)
    (exactp : ∀ d, 0 < d → d < n → it 0 z d ≠ z)
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) : combo n (it 0 z) a b ≠ 0 := by
  have hz : z ≠ 0 := by
    intro e
    apply exactp 1 one_pos (by omega)
    rw [it_succ,it_zero,e]; ring
  let m := orderOf z
  have hm : 0 < m := (root_power (by omega) h hz).orderOf_pos
  have hr : IsPrimitiveRoot z m := ⟨pow_orderOf_eq_one _, fun _ =>
    orderOf_dvd_iff_pow_eq_one.mpr⟩
  have iff' (d : ℕ) : it 0 z d = z ↔ (2 : ZMod m)^d = 1 := by
    rw [square_it,squares,root_eq hm hr, Nat.cast_pow,Nat.cast_ofNat]
  have ho : orderOf (2 : ZMod m) = n := by
    rw [orderOf_eq_iff (by omega : 0 < n)]
    exact ⟨(iff' n).mp h,fun d hd hd' => mt (iff' d).mpr (exactp d hd' hd)⟩
  rw [square_it]
  exact combo_ne hm hr hn ho a b hab

theorem independent_combo (ht : Transcendental ℚ c) (h : it c z n = z)
    (hn : 3 ≤ n) (inj : Set.InjOn (it c z) (Set.Iio n))
    (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) : combo n (it c z) a b ≠ 0 := by
  obtain ⟨O,hO,hc⟩ := origin ht
  let u : O := ⟨c,(O.valuation_le_one_iff c).mp hc.le⟩
  have hb : Bounded c z := ⟨0,n,by omega,by simpa using h⟩
  let v : O := ⟨z,O.mem_of_valuation_le_one _ (integral_orbit _ hb hc.le)⟩
  have hcyc : it u v n = v := by
    apply Subtype.ext
    change O.subtype (it u v n) = z
    rw [it_map]
    exact h
  let f := residue O
  have fu : f u = 0 := (residue_eq_zero_iff u).mpr ((O.valuation_lt_one_iff u).mpr hc)
  have h0 := congrArg f hcyc
  rw [it_map,fu] at h0
  have full (d : ℕ) (hd : 0 < d) (h' : d < n) : it 0 (f v) d ≠ f v := by
    apply preserve_period f hcyc (by omega) fu
    intro e
    have he := congrArg O.subtype e
    rw [it_map] at he
    exact hd.ne' (inj (Set.mem_Iio.mpr h') (Set.mem_Iio.mpr (by omega : 0 < n)) he)
  have map_it (S : Type) [CommRing S] (g : O →+* S) :
      g ∘ it u v = it (g u) (g v) := funext fun i => it_map g u v i
  intro he
  have e : combo n (it u v) a b = 0 := by
    apply (show Function.Injective O.subtype from Subtype.val_injective)
    rw [map_combo,map_it,map_zero]
    exact he
  have h1 := congrArg f e
  rw [map_combo,map_it,fu,map_zero] at h1
  exact square_combo hn h0 full a b hab h1

end Portrait
