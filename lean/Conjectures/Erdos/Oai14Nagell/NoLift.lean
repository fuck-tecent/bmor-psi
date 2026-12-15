import Conjectures.Erdos.Oai14Nagell.Index
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int

namespace NagellFive

theorem not_lift {l d E m k : ℕ} {C : ℤ} (lp : l.Prime) (mp : 0< m)
    (dv : l^m ∣ d) (nd : ¬ l^(m+1) ∣ d) (cd : ¬ (l:ℤ) ∣ C) (ce : ¬ l∣E) :
    ¬ (l:ℤ)^((k+1)*m) ∣ C * (E:ℤ) * (d:ℤ)^k := by
  obtain ⟨w,rfl⟩ := dv
  have hw : ¬ l∣w := by
    intro h
    apply nd
    rw [pow_succ]
    exact mul_dvd_mul_left _ h
  have pp := Nat.prime_iff_prime_int.mp lp
  rintro ⟨r,hr⟩
  have short : (l:ℤ)^m ∣ C * (E:ℤ) * (w:ℤ)^k := by
    refine ⟨r,mul_left_cancel₀ (pow_ne_zero k (pow_ne_zero m pp.ne_zero)) ?_⟩
    calc
      ((l:ℤ)^m)^k * (C * (E:ℤ) * (w:ℤ)^k) =
          C * (E:ℤ) * ((↑(l^m*w) : ℤ)^k) := by
            rw [Nat.cast_mul,Nat.cast_pow,mul_pow]
            ac_rfl
      _ = (l:ℤ)^((k+1)*m) * r := hr
      _ = ((l:ℤ)^m)^k * ((l:ℤ)^m * r) := by
            rw [Nat.succ_mul,pow_add,Nat.mul_comm k m,pow_mul,mul_assoc]
  have bad : (l:ℤ) ∣ C * (E:ℤ) * (w:ℤ)^k :=
    (dvd_pow_self (l:ℤ) mp.ne').trans short
  rcases pp.dvd_or_dvd bad with h|h
  · rcases pp.dvd_or_dvd h with c|e
    · exact cd c
    · exact ce (Int.natCast_dvd_natCast.mp e)
  · exact hw (Int.natCast_dvd_natCast.mp (pp.dvd_of_dvd_pow h))


theorem modulus_ok {l q e : ℕ} (lp : l.Prime) (lo : 7≤ l)
    (hm : Nat.ModEq (l^4-1) (q*e) 1) :
    5 ∣ (l^4-1) ∧ Nat.Coprime q (l^4-1) ∧ Even (l^4-1) ∧ 1< l^4-1 := by
  have hl := Nat.pow_le_pow_left lo 4
  have hn (a : ℕ) (a1 : 1 < a) (al : a < l) : l % a ≠ 0 := by
    intro h
    rcases lp.eq_one_or_self_of_dvd a (Nat.dvd_of_mod_eq_zero h) with t|t <;> omega
  have f : l^4 % 5=1 := by
    rw [Nat.pow_mod]
    have tab : ∀ i : Fin 5, i.val ≠ 0 → i.val^4 % 5=1 := by decide
    exact tab ⟨l % 5,Nat.mod_lt _ (by decide)⟩ (hn 5 (by decide) (by omega))
  have g : l^4 % 2=1 := by
    rw [Nat.pow_mod,show l % 2=1 by have := hn 2 (by decide) (by omega); omega]
  exact ⟨by omega,Nat.coprime_of_mul_modEq_one e hm,even_iff_two_dvd.mpr (by omega),by omega⟩

theorem exact_ord {l d : ℕ} (lp : l.Prime) (dp : 0< d) (dv : l∣d) :
    ∃ m : ℕ, 0< m ∧ l^m∣d ∧ ¬ l^(m+1)∣d := by
  refine ⟨d.factorization l,lp.factorization_pos_of_dvd dp.ne' dv,?_,?_⟩
  · exact (lp.pow_dvd_iff_le_factorization dp.ne').mpr le_rfl
  · rw [lp.pow_dvd_iff_le_factorization dp.ne']
    omega

theorem nonramified {x y q : ℕ} (lo : 3≤ q) (eqn : 1+x+x^2+x^3+x^4=y^q) : ¬ 5∣y := by
  intro hy
  have hd : 25 ∣ y^q := by
    obtain ⟨t,ht⟩ := hy
    rw [ht,show q=2+(q-2) by omega,pow_add,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right (5^2) (t^2)) _
  rw [← eqn] at hd
  have h : Nat.ModEq 25 x (x % 25) := by rw [Nat.ModEq,Nat.mod_mod]
  have r : Nat.ModEq 25 1 1 := by rfl
  have g := ((((r.add h).add (h.pow 2)).add (h.pow 3)).add (h.pow 4))
  have tab : ∀ i : Fin 25, ¬25∣1+i.val+i.val^2+i.val^3+i.val^4 := by decide +kernel
  exact tab ⟨x % 25,Nat.mod_lt _ (by decide)⟩ ((g.dvd_iff (dvd_refl 25)).mp hd)

end NagellFive
