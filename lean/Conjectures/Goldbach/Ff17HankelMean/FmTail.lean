import Mathlib

namespace Fm

def tail (n k : ℕ) (v : Fin (2*n-k) → ZMod 3) (i : Fin (2*(n-k))) : ZMod 3 :=
  if h : k+i.val < 2*n-k then -v ⟨k+i.val,h⟩ else 0

theorem tailSum (n k : ℕ) (hk : k ≤ n) (f : (Fin (2*(n-k)) → ZMod 3) → ℚ) :
    (∑ v, f (tail n k v)) = 3^k * ∑ v, f v := by
  let splitAtK : (Fin (2*n-k) → ZMod 3) →
      (Fin k → ZMod 3) × (Fin (2*(n-k)) → ZMod 3) :=
    fun v => (fun i => v ⟨i.val, by omega⟩, tail n k v)
  have hbij : Function.Bijective splitAtK := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro u v heq
      funext i
      by_cases hi : i.val < k
      · exact congrFun (congrArg Prod.fst heq) ⟨i.val, hi⟩
      · let j : Fin (2*(n-k)) := ⟨i.val-k, by omega⟩
        have hs : k+j.val = i.val := Nat.add_sub_of_le (le_of_not_gt hi)
        have hlt : k+j.val < 2*n-k := hs.trans_lt i.isLt
        have he : tail n k u j = tail n k v j := congrFun (congrArg Prod.snd heq) j
        have hj : (⟨k+j.val,hlt⟩ : Fin (2*n-k)) = i := Fin.ext hs
        simpa only [tail, dite_eq_left hlt, hj, neg_inj] using he
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
      rw [show k + 2*(n-k) = 2*n-k by omega]
  let e := Equiv.ofBijective splitAtK hbij
  calc
    _ = ∑ x : (Fin k → ZMod 3) × (Fin (2*(n-k)) → ZMod 3), f x.2 :=
      e.sum_comp (fun x => f x.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _x : Fin k → ZMod 3, ∑ v, f v) = _
      rw [Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, ZMod.card]
      simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

theorem char (k : ℕ) (a z : ZMod 3) :
    (legendreSym 3 (((-1 : ZMod 3)^(k.choose 2) * a^k * z).val) : ℚ) =
      (-1:ℚ)^(k.choose 2) * (legendreSym 3 a.val : ℚ)^k * (legendreSym 3 z.val : ℚ) := by
  have hm : quadraticChar (ZMod 3) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, ZMod.exists_sq_eq_neg_one_iff]
    decide
  simp only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val, map_mul, map_pow,
    hm, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

end Fm
