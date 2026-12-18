import Conjectures.Goldbach.FctQuartic.TileSound
import Conjectures.Goldbach.FctQuartic.TileDone
import Conjectures.Goldbach.FctQuartic.Dyadic
namespace Quartic.Tile

variable {r t u v y a b m p : ℕ}

def passes (q u v : ℕ) : Bool :=
  (List.range q).any fun i => ((1+8*u)^7+32*v^7) % q == i^2 % q

set_option maxHeartbeats 2000000 in
lemma table7 : ∀ i j : Fin 7, ((1+8*i.val) % 7 ≠ 0 ∨ j.val % 7 ≠ 0) →
    passes 49 i j → (i.val,j.val) ∈ l7 := by decide
lemma table9 : ∀ i j : Fin 9, ((1+8*i.val) % 3 ≠ 0 ∨ j.val % 3 ≠ 0) →
    passes 9 i j → (i.val,j.val) ∈ l9 := by decide
lemma table5 : ∀ i j : Fin 5, ((1+8*i.val) % 5 ≠ 0 ∨ j.val % 5 ≠ 0) →
    passes 5 i j → (i.val,j.val) ∈ l5 := by decide

lemma eqs (hm : m ∣ 315) :
    xval r u 0 ≡ ((1+8*(u % m):ℕ):ℤ) [ZMOD (m:ℤ)] ∧
    zval t v 0 ≡ ((v % m:ℕ):ℤ) [ZMOD (m:ℤ)] := by
  have aux (n w : ℕ) : (n:ℤ)+315*(↑(0:ℕ):ℤ)-315*w ≡ (↑(n % m):ℤ) [ZMOD (m:ℤ)] := by
    apply Int.ModEq.trans _ (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).symm
    rw [Int.modEq_iff_dvd]
    convert dvd_mul_of_dvd_left (by exact_mod_cast hm : (m:ℤ) ∣ 315) (w:ℤ) using 1
    push_cast;ring
  unfold xval zval
  push_cast
  exact ⟨(Int.ModEq.refl _).add ((Int.ModEq.refl _).mul (aux u r)),aux v t⟩

lemma regular (hm : m ∣ 315) (hp : p ∣ m) (hp' : 1 < p)
    (hc : Nat.Coprime (xval r u 0).natAbs (zval t v 0).natAbs) :
    (1+8*(u % m)) % p ≠ 0 ∨ (v % m) % p ≠ 0 := by
  obtain ⟨hx,hz⟩ := eqs (r:=r) (t:=t) (u:=u) (v:=v) hm
  have hpz : (p:ℤ) ∣ m := by exact_mod_cast hp
  by_contra! h
  have ha : (p:ℤ) ∣ xval r u 0 := (hx.of_dvd hpz).dvd_iff.mpr
    (by exact_mod_cast Nat.dvd_of_mod_eq_zero h.1)
  have hb : (p:ℤ) ∣ zval t v 0 := (hz.of_dvd hpz).dvd_iff.mpr
    (by exact_mod_cast Nat.dvd_of_mod_eq_zero h.2)
  have h1 := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr ha) (Int.natAbs_dvd_natAbs.mpr hb)
  rw [hc.gcd_eq_one,Int.natAbs_natCast] at h1
  exact hp'.not_ge (Nat.le_of_dvd (by decide) h1)

lemma lift7 {a b : ℤ} (h : a ≡ b [ZMOD 7]) : a^7 ≡ b^7 [ZMOD 49] := by
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp h
  rw [Int.modEq_iff_dvd,show b=a+7*k by omega]
  refine ⟨a^6*k+21*a^5*k^2+245*a^4*k^3+1715*a^3*k^4+7203*a^2*k^5+
    16807*a*k^6+16807*k^7,?_⟩
  ring

lemma good {q : ℕ} (hq : 0 < q) (hm : m ∣ 315)
    (step : ∀ a b : ℤ, a ≡ b [ZMOD (m:ℤ)] → a^7 ≡ b^7 [ZMOD (q:ℤ)])
    (he : xval r u 0 ^ 7 + 32*zval t v 0 ^ 7 = (y:ℤ)^2) :
    passes q (u % m) (v % m) := by
  obtain ⟨hx,hz⟩ := eqs (r:=r) (t:=t) (u:=u) (v:=v) hm
  have h := (step _ _ hx).add ((Int.ModEq.refl 32).mul (step _ _ hz))
  rw [he] at h
  refine List.any_eq_true.mpr ⟨y % q,List.mem_range.mpr (Nat.mod_lt y hq),?_⟩
  rw [beq_iff_eq,←Nat.pow_mod]
  apply Int.natCast_modEq_iff.mp
  push_cast at h ⊢
  exact h.symm

lemma crt_ok (x : ℕ) : crt (x % 7) (x % 9) (x % 5) = x % 315 := by
  change (x % 7*225+x % 9*280+x % 5*126) % 315 = x % 315
  omega

lemma covered (h : l7.all (check r t)) (hr : r ≤ 1015) (ht : t ≤ 1015)
    (hu : u < 65835) (hv : v < 319725) (hy : 1 < y)
    (he : xval r u 0 ^ 7 + 32*zval t v 0 ^ 7 = (y:ℤ)^2)
    (hb : zval t v 0 ≠ 0)
    (hc : Nat.Coprime (xval r u 0).natAbs (zval t v 0).natAbs) : False := by
  have a7 := table7 ⟨u % 7,by omega⟩ ⟨v % 7,by omega⟩
    (regular (m:=7) (by decide) (by decide) (by decide) hc)
    (good (by decide) (by decide) (fun _ _ => lift7) he)
  have a9 := table9 ⟨u % 9,by omega⟩ ⟨v % 9,by omega⟩
    (regular (m:=9) (by decide) (by decide) (by decide) hc)
    (good (by decide) (by decide) (fun _ _ e => e.pow 7) he)
  have a5 := table5 ⟨u % 5,by omega⟩ ⟨v % 5,by omega⟩
    (regular (m:=5) (by decide) (by decide) (by decide) hc)
    (good (by decide) (by decide) (fun _ _ e => e.pow 7) he)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ a7) _ a9) _ a5
  change row r t (crt (u % 7) (u % 9) (u % 5)) (crt (v % 7) (v % 9) (v % 5)) = true at hh
  rw [crt_ok,crt_ok] at hh
  have ha' : xval r (u % 315) (u/315) = xval r u 0 := by unfold xval;omega
  have hb' : zval t (v % 315) (v/315) = zval t v 0 := by unfold zval;omega
  exact sound (i:=u/315) (j:=v/315) hr ht (by omega) (by omega)
    (by rw [ha',hb'];exact he) hy (by rwa [hb']) (by rwa [ha',hb']) hh
end Quartic.Tile
