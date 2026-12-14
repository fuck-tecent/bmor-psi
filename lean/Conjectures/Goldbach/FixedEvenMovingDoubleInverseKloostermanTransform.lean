import Mathlib

open Finset
noncomputable section
namespace MovingKI
def inv (a q : ℕ) := Int.gcdA (a:ℤ) (q:ℤ)
def E (q : ℕ) (u : ℤ) := Complex.exp (2*(Real.pi : ℂ)*Complex.I*(u:ℂ)/(q:ℂ))
variable {a q e c n s b y v z : ℕ}

lemma one (h : a.Coprime q) : (a:ℤ) * inv a q ≡ 1 [ZMOD q] := by
  change (a:ℤ) * Nat.gcdA a q ≡ 1 [ZMOD q]
  simpa only [h.gcd_eq_one,Nat.cast_one] using Int.gcd_a_modEq a q

lemma same (hq : 0<q) {u w : ℤ} (h : u ≡ w [ZMOD q]) : E q u = E q w := by
  obtain ⟨d,hd⟩ := h.symm.dvd
  have hu : u = w+q*d := by linarith
  rw [hu]
  unfold E
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨d,?_⟩
  push_cast
  have hq0 : (q:ℂ)≠0 := Nat.cast_ne_zero.mpr hq.ne'
  field_simp

lemma unique (h : a.Coprime q) {x : ℤ} (hx : (a:ℤ)*x ≡ 1 [ZMOD q]) :
    x ≡ inv a q [ZMOD q] := by
  calc
    x = 1*x := by ring
    _ ≡ ((a:ℤ)*inv a q)*x [ZMOD q] := (one h).symm.mul_right _
    _ = ((a:ℤ)*x)*inv a q := by ring
    _ ≡ 1*inv a q [ZMOD q] := hx.mul_right _
    _ = _ := one_mul _

lemma transfer (hy : y.Coprime c) (hb : b.Coprime c) (hz : z.Coprime c)
    (hv : v.Coprime c) (hm : y ≡ e*v [MOD c]) :
    (e:ℤ) * inv (b*y) c ≡ (z:ℤ) * inv (b*z*v) c [ZMOD c] := by
  have h : (y:ℤ) ≡ (e:ℤ)*v [ZMOD c] := by simpa only [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hm
  apply Int.ModEq.trans (b := inv (b*v) c)
  · apply unique (hb.mul_left hv)
    calc
      _ = (b:ℤ)*((e:ℤ)*v)*inv (b*y) c := by push_cast;ring
      _ ≡ (b:ℤ)*y*inv (b*y) c [ZMOD c] := (h.symm.mul_left _).mul_right _
      _ ≡ 1 [ZMOD c] := by simpa only [Nat.cast_mul] using one (hb.mul_left hy)
  · symm
    apply unique (hb.mul_left hv)
    rw [show (↑(b*v):ℤ)*((z:ℤ)*inv (b*z*v) c) = (↑(b*z*v):ℤ)*inv (b*z*v) c by push_cast;ring]
    exact one ((hb.mul_left hz).mul_left hv)

lemma phase (he : 0<e) (hc : 0<c) (hce : e.Coprime c) (hcs : c=n*s)
    (hy : y ≡ n [MOD e]) (hv : y ≡ e*v [MOD c]) (k : ℤ) :
    E (e*c) (k*y) = E e (k*inv s e) * E c (k*v) := by
  have hs : s.Coprime e := (Nat.coprime_mul_iff_left.mp (hcs ▸ hce.symm : (n*s).Coprime e)).2
  have hyu : (y:ℤ) ≡ (c:ℤ)*inv s e + (e:ℤ)*v [ZMOD ↑(e*c:ℕ)] := by
    rw [Nat.cast_mul]
    apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hce : (e:ℤ).natAbs.Coprime (c:ℤ).natAbs)).mp
    constructor
    · apply (Int.natCast_modEq_iff.mpr hy).trans
      rw [hcs,Nat.cast_mul,mul_assoc]
      have hh := ((one hs).symm.mul_left (n:ℤ)).add
        ((dvd_mul_right (e:ℤ) (v:ℤ)).zero_modEq_int)
      simpa using hh
    · have hh := Int.natCast_modEq_iff.mpr hv
      rw [Nat.cast_mul] at hh
      exact hh.trans (by simp)
  rw [same (by positivity) (hyu.mul_left k)]
  unfold E
  rw [←Complex.exp_add]
  congr 1
  have he0 : (e:ℂ)≠0 := Nat.cast_ne_zero.mpr he.ne'
  have hc0 : (c:ℂ)≠0 := Nat.cast_ne_zero.mpr hc.ne'
  push_cast
  field_simp

lemma bij {F G : ℕ → ℂ} (he : 0<e) (hc : 0<c) (hce : e.Coprime c)
    (f : ∀ y v : ℕ, y.Coprime c → v.Coprime c → y ≡ n [MOD e] → y ≡ e*v [MOD c] → F y = G v) :
    (∑ y ∈ (range (e*c)).filter (fun y => y % e = n % e ∧ y.Coprime c), F y) =
      ∑ v ∈ (range c).filter (fun v => v.Coprime c), G v := by
  let Y (v : ℕ) := (Nat.chineseRemainder hce n (e*v)).val
  have hy (v : ℕ) : Y v ≡ n [MOD e] ∧ Y v ≡ e*v [MOD c] :=
    (Nat.chineseRemainder hce n (e*v)).prop
  have cop (v : ℕ) (h : v.Coprime c) : (Y v).Coprime c :=
    (hy v).2.gcd_eq.trans (hce.mul_left h).gcd_eq_one
  symm
  apply sum_bij (fun v _ => Y v)
  · intro v hv
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.chineseRemainder_lt_mul hce _ _ he.ne' hc.ne'),
      (hy v).1,cop v (mem_filter.mp hv).2⟩
  · intro a ha b hb h
    have hh := (hy a).2.symm.trans (h.symm ▸ (hy b).2 : Y a ≡ e*b [MOD c])
    exact (Nat.ModEq.cancel_left_of_coprime hce.symm.gcd_eq_one hh).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  · intro y h
    obtain ⟨hr,hn,hc'⟩ := mem_filter.mp h
    have hi : ∃ w : ℕ, e*w ≡ 1 [MOD c] := by
      by_cases h1 : 1<c
      · obtain ⟨w,_,hw⟩ := Nat.exists_mul_mod_eq_one_of_coprime hce h1
        exact ⟨w,hw.trans (Nat.mod_eq_of_lt h1).symm⟩
      · rw [show c=1 by omega]
        exact ⟨0,Nat.modEq_one⟩
    obtain ⟨w,hw⟩ := hi
    let v := w*y % c
    have hv : y ≡ e*v [MOD c] := by
      have ht := (Nat.mod_modEq (w*y) c).mul_left e
      rw [←mul_assoc] at ht
      exact (ht.trans (by simpa only [one_mul] using hw.mul_right y)).symm
    have hv' : (e*v).Coprime c := hv.symm.gcd_eq.trans hc'.gcd_eq_one
    exact ⟨v,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hc),(Nat.coprime_mul_iff_left.mp hv').2⟩,
      ((Nat.chineseRemainder_modEq_unique hce hn hv).eq_of_lt_of_lt (mem_range.mp hr)
        (Nat.chineseRemainder_lt_mul hce _ _ he.ne' hc.ne')).symm⟩
  · intro v hv
    exact (f _ _ (cop _ (mem_filter.mp hv).2) (mem_filter.mp hv).2 (hy v).1 (hy v).2).symm

end MovingKI
open MovingKI

namespace MovingKI
lemma product {e c y v b b' : ℕ} (hy : y.Coprime c) (hv : v.Coprime c) (hm : y ≡ e*v [MOD c])
    (hb : (b*b').Coprime c) (A f h h' : ℤ) :
    let r := if b = b' then b else b*b'
    let Δ := if b = b' then h-h' else h*b'-h'*b
    A*e*f*(h * inv (b*y) c - h' * inv (b'*y) c) ≡ A*f*Δ * inv (r*v) c [ZMOD c] := by
  obtain ⟨hb1,hb2⟩ := Nat.coprime_mul_iff_left.mp hb
  dsimp only
  by_cases he : b=b'
  · subst b'
    simp only [if_true]
    have ht := transfer (z:=1) hy hb1 (by simp) hv hm
    rw [mul_one,Nat.cast_one,one_mul] at ht
    convert ht.mul_left (A*f*(h-h')) using 1
    ring
  · rw [if_neg he,if_neg he]
    have h1 := transfer hy hb1 hb2 hv hm
    have h2 := transfer hy hb2 hb1 hv hm
    rw [mul_comm b' b] at h2
    convert ((h1.mul_left h).sub (h2.mul_left h')).mul_left (A*f) using 1 <;> ring
end MovingKI

theorem Conjectures.Goldbach.FixedEvenMovingDoubleInverseKloostermanTransform : (by
  classical
  exact ∀ (e n s b b' : ℕ) (A f h h' k : ℤ),
    0 < e → 0 < n → 0 < s → 0 < b → 0 < b' →
    let c := n*s
    Nat.Coprime e c → Nat.Coprime (b*b') c →
    let r := if b = b' then b else b*b'
    let Δ := if b = b' then h-h' else h*b'-h'*b
    let inv := fun (z q : ℕ) => Int.gcdA (z : ℤ) (q : ℤ)
    let E := fun (q : ℕ) (u : ℤ) =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) / (q : ℂ))
    (∑ y ∈ (Finset.range (e*c)).filter (fun y : ℕ =>
        y % e = n % e ∧ Nat.Coprime y c),
      E c (A*e*f*(h * inv (b*y) c - h' * inv (b'*y) c)) * E (e*c) (k*y)) =
      E e (k * inv s e) *
      ∑ v ∈ (Finset.range c).filter (fun v : ℕ => Nat.Coprime v c),
        E c (A*f*Δ * inv (r*v) c + k*v)) := by
  classical
  intro e n s b b' A f h h' k he hn hs _ _ c hce hb r Δ i g
  have hc : 0<c := by unfold c;positivity
  rw [Finset.mul_sum]
  apply MovingKI.bij (n:=n) he hc hce
  intro y v hy hv hye hyv
  change E c (A*e*f*(h * MovingKI.inv (b*y) c - h' * MovingKI.inv (b'*y) c)) *
    E (e*c) (k*y) = E e (k * MovingKI.inv s e) * E c (A*f*Δ * MovingKI.inv (r*v) c + k*v)
  rw [same hc (MovingKI.product hy hv hyv hb A f h h'),phase he hc hce (by rfl : c=n*s) hye hyv]
  unfold E
  rw [Int.cast_add,mul_add,add_div,Complex.exp_add]
  ring
