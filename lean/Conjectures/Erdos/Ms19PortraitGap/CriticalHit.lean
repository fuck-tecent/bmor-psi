import Conjectures.Erdos.Ms19PortraitGap.CriticalTwo

/-! A parameter with a preperiodic critical point is integral at 2.
The preceding dyadic calculation rules out a simultaneous vanishing. -/

namespace Portrait
open IsLocalRing

lemma map_it {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (c z : K) :
    f ∘ it c z = it (f c) (f z) := funext fun i => it_map f c z i

variable {K : Type} [Field K] [CharZero K] {c z p : K} {t n : ℕ}

lemma hits_zero (hit : mult (it c z) t = 0) (hb : Bounded c z) : Bounded c 0 := by
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hit
  have h : it c z i = 0 := (mul_eq_zero.mp hi).resolve_left two_ne_zero
  rw [← h]
  exact bounded_it hb i

lemma critical_hit (ht : mult (it c z) t = 0)
    (hb : Bounded c z) (hn : 0 < n) (cyc : it c p n = p)
    (tail : it c z t = -p) :
    tailJac (it c p) (it c z) n t ≠ 0 := by
  cases t with
  | zero => simp at ht
  | succ t =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨O,hO⟩ := above_two K
      have h0 := hits_zero ht hb
      have hc : O.valuation c ≤ 1 := by
        by_contra! e
        have u := polar_orbit O.valuation h0 e
        have hh := zero_lt_one.trans e
        rw [← u,map_zero,zero_pow (by decide : 2 ≠ 0)] at hh
        exact (lt_irrefl _ hh)
      have hp : Bounded c p := ⟨0,n+1,hn,by simpa using cyc⟩
      let u : O := ⟨c,O.mem_of_valuation_le_one _ hc⟩
      let v : O := ⟨z,O.mem_of_valuation_le_one _ (integral_orbit _ hb hc)⟩
      let w : O := ⟨p,O.mem_of_valuation_le_one _ (integral_orbit _ hp hc)⟩
      let x := it u w
      let y := it u v
      have hi : Function.Injective O.subtype := Subtype.val_injective
      have ex : O.subtype ∘ x = it c p := map_it _ u w
      have ey : O.subtype ∘ y = it c z := map_it _ u v
      have hyt : y t * mult y t = 0 := by
        have hy : mult y (t+1) = 0 := by
          apply hi
          rw [map_mult,ey,map_zero]; exact ht
        rw [mult_succ,mul_assoc] at hy
        exact (mul_eq_zero.mp hy).resolve_left two_ne_zero
      have hxy : x n ^ 2 + u = -(y t ^ 2 + u) := by
        apply hi
        unfold x y
        rw [← it_succ,← it_succ]
        rw [map_neg,it_map,it_map]
        change it c p (n+1) = -it c z (t+1)
        rw [cyc,tail,neg_neg]
      let f := residue O
      have hf : (f ∘ x) n ^ 2 = (f ∘ y) t ^ 2 := by
        have e := congrArg f hxy
        have minus (a : ResidueField O) : -a = a := by
          rw [neg_eq_iff_add_eq_zero,← two_mul,hO,zero_mul]
        rw [map_neg,minus,map_add,map_add,map_pow,map_pow] at e
        exact add_right_cancel e
      have hg : (f ∘ y) t * mult (f ∘ y) t = 0 := by
        simpa only [map_mul,map_mult,map_zero,Function.comp_apply] using congrArg f hyt
      rw [twice_half]
      intro e
      have hh : halfJac x y n t = 0 := by
        apply hi
        rw [map_halfJac,ex,ey,map_zero]
        exact (mul_eq_zero.mp e).resolve_left two_ne_zero
      have hh' := congrArg f hh
      rw [map_halfJac,map_zero,dyadic_half hO hg hf] at hh'
      exact one_ne_zero hh'

end Portrait
