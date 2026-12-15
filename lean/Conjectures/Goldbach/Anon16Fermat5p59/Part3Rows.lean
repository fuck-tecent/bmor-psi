import Conjectures.Goldbach.Anon16Fermat5p59.Part1Reduction

/- The residue ratio argument follows quietsmile, Anon16Fermat5p37 Part5Factors.
   Here one more factor may be unavailable, so we use three distinct values. -/
noncomputable section
namespace F559Real
local instance : Fact (Nat.Prime 709) := ⟨by decide +kernel⟩
namespace Rows

/-- Index 29 represents a constant row. -/
def entry (s m : ℕ) (j : Fin 30) (i : Fin 29) : ZMod 709 :=
  if hj : j.val < 29 then (v s i - v s ⟨j.val,hj⟩)^m else 1

def ix (i : Fin 6) : Fin 29 := ⟨i.val,by omega⟩

abbrev clearAt (j k : Fin 30) (i : Fin 6) : Prop :=
  i.val ≠ j.val ∧ i.val ≠ k.val

abbrev differ (j k : Fin 30) (i l : Fin 6) : Prop :=
  entry 1 432 j (ix i) * entry 2 12 k (ix l) ≠
    entry 2 12 k (ix i) * entry 1 432 j (ix l)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem triples : ∀ j k : Fin 30, j.val ≠ 29 ∨ k.val ≠ 29 →
    ∃ i : Fin 6, clearAt j k i ∧
    ∃ l : Fin 6, clearAt j k l ∧ differ j k i l ∧
    ∃ m : Fin 6, clearAt j k m ∧ differ j k i m ∧ differ j k l m := by
  decide +kernel

variable {P : Places} {q b a : R}

theorem shape (h : Datum P q b a) (t : Factors P q b a)
    (r : R →+* ZMod 709) (s m : ℕ)
    (hr : r (q*H b (a*q^2)) = 0)
    (hf : ∀ i, r (t.F i) = r b + r (a*q^2) * v s i) :
    ∃ j : Fin 30, (j.val = 29 → r q = 0) ∧
      ∃ c : ZMod 709, c ≠ 0 ∧ ∀ i : Fin 29, i.val ≠ j.val →
        r (t.F i) ≠ 0 ∧ r (t.F i)^m = c * entry s m j i := by
  by_cases hq : r q = 0
  · have hb : r b ≠ 0 := by
      have hc := h.cp.map r
      rw [hq,isCoprime_zero_left] at hc
      exact hc.ne_zero
    refine ⟨29,fun _ => hq,r b ^ m,pow_ne_zero _ hb,fun i _ => ?_⟩
    have he : r (t.F i) = r b := by simp [hf,hq]
    rw [he,entry,dite_eq_right (by decide),mul_one]
    exact ⟨hb,rfl⟩
  have hn : r (a*q^2) ≠ 0 := by
    rw [map_mul,map_pow]
    refine mul_ne_zero ?_ (pow_ne_zero _ hq)
    rcases h.c with ha|ha
    · rw [ha,map_one]; exact one_ne_zero
    · rw [ha,map_ofNat]; decide
  rw [t.prod,map_mul,map_mul,map_ofNat,map_prod] at hr
  have hp := (mul_eq_zero.mp ((mul_eq_zero.mp hr).resolve_left hq)).resolve_left
    (by decide : (59 : ZMod 709) ≠ 0)
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hp
  refine ⟨j.castSucc,by simp; omega,r (a*q^2)^m,pow_ne_zero _ hn,?_⟩
  intro i hi
  have hc := (t.cop i j (fun he => hi (congrArg Fin.val he))).map r
  rw [hj,isCoprime_zero_right] at hc
  refine ⟨hc.ne_zero,?_⟩
  have eq : r (t.F i) = r (a*q^2) * (v s i - v s j) := by
    rw [hf,mul_sub]
    rw [hf] at hj
    linear_combination hj
  rw [eq,mul_pow,entry,Fin.val_castSucc,dite_eq_left j.isLt]

theorem residue_row (h : Datum P q b a) (t : Factors P q b a)
    (r : R →+* ZMod 709) (s m : ℕ) (hm : 12 ∣ m)
    (hr : r (q*H b (a*q^2)) = 0)
    (hf : ∀ i, r (t.F i) = r b + r (a*q^2) * v s i) :
    ∃ j : Fin 30, (j.val = 29 → r q = 0) ∧
      ∀ i l : Fin 29, i ≠ t.bad → l ≠ t.bad → i.val ≠ j.val → l.val ≠ j.val →
        r (↑(t.E i / t.E l) : R)^m * entry s m j l = entry s m j i := by
  obtain ⟨j,hj,c,hc,he⟩ := shape h t r s m hr hf
  have eq (i : Fin 29) (hi : i ≠ t.bad) (hij : i.val ≠ j.val) :
      r (t.E i)^m = c * entry s m j i := by
    obtain ⟨hn,heq⟩ := he i hij
    rw [t.extract i hi,map_mul,map_pow] at hn heq
    have hx : r (t.X i) ≠ 0 := fun hh => hn (by rw [hh]; norm_num)
    have hp : (r (t.X i)^59)^12 = 1 := by
      rw [←pow_mul,show (59:ℕ)*12=709-1 by decide,ZMod.pow_card_sub_one_eq_one hx]
    obtain ⟨k,rfl⟩ := hm
    rwa [mul_pow,pow_mul (r (t.X i)^59),hp,one_pow,one_mul] at heq
  refine ⟨j,hj,fun i l hi hl hij hlj => ?_⟩
  apply mul_left_cancel₀ hc
  rw [mul_left_comm,←eq l hl hlj,←eq i hi hij,←mul_pow,←map_mul,←Units.val_mul,div_mul_cancel]

end Rows
end F559Real
end
