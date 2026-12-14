import Mathlib
namespace P763
def good (s t n m : ℕ) (A δ X : ℤ) := (↑(n*t) : ℤ) ∣ X*m*s - A*δ
lemma equivD {d a : ℕ} {μ A : ℤ} (h : a.Coprime d) (hd : (d:ℤ) ∣ a*μ-A) (x : ℤ) :
    ((d:ℤ) ∣ (a:ℤ)*x-A) ↔ (d:ℤ) ∣ x-μ := by
  constructor
  · intro hx
    apply h.symm.isCoprime.dvd_of_dvd_mul_left
    convert dvd_sub hx hd using 1
    ring
  intro hx
  convert dvd_add (dvd_mul_of_dvd_right hx (a:ℤ)) hd using 1
  ring
lemma first (q s t n m : ℕ) (A δ : ℤ) (hq : 0 < q) (_hs : 0 < s) (_ht : 0 < t)
    (hn : 0 < n) (_hm : 0 < m)
    (hst : Nat.Coprime s t) (hnm : Nat.Coprime n m) (hns : Nat.Coprime n (q*s)) (hmt : Nat.Coprime m (q*t))
    (hδ : (n : ℤ) - m = q * δ) :
    (∃ X, good s t n m A δ X) ∧
    ∀ X : ℤ, good s t n m A δ X → ∃ μ : ℤ, (n : ℤ)*μ = (q : ℤ)*X*s + A ∧
      (↑(q*s) : ℤ) ∣ (n:ℤ)*μ-A ∧ (↑(q*t) : ℤ) ∣ (m:ℤ)*μ-A ∧
      ∀ x : ℤ, ((↑(q*s) : ℤ) ∣ (n : ℤ)*x-A ∧ (↑(q*t) : ℤ) ∣ (m : ℤ)*x-A) ↔
          (↑(q*s*t):ℤ) ∣ x-μ := by
  constructor
  · have hh := (hnm.symm.mul_right (Nat.coprime_mul_iff_right.mp hmt).2).mul_left
      ((Nat.coprime_mul_iff_right.mp hns).2.symm.mul_right hst)
    obtain ⟨u,v,H⟩ := hh.isCoprime
    refine ⟨A*δ*u,-A*δ*v,?_⟩
    push_cast at *
    linear_combination A*δ*H
  intro X hX
  obtain ⟨k,hk⟩ := hX
  push_cast at hk
  have eq : (m:ℤ)*(q*X*s + A) = n*(A+q*t*k) := by
    linear_combination (q:ℤ)*hk - A*hδ
  obtain ⟨μ,hμ⟩ := hnm.isCoprime.dvd_of_dvd_mul_left (show (n:ℤ) ∣ m*(q*X*s + A) from ⟨_,eq⟩)
  have e : (m:ℤ)*μ = A+q*t*k := by
    apply mul_left_cancel₀ (show (n:ℤ) ≠ 0 by omega)
    rw [mul_left_comm, ← hμ,eq]
  have d1 : (↑(q*s):ℤ) ∣ (n:ℤ)*μ-A := by
    refine ⟨X,?_⟩;rw [← hμ];push_cast;ring
  have d2 : (↑(q*t):ℤ) ∣ (m:ℤ)*μ-A := by
    refine ⟨k,?_⟩;rw [e];push_cast;ring
  refine ⟨μ,hμ.symm,d1,d2,fun x => ?_⟩
  rw [equivD hns d1,equivD hmt d2]
  push_cast
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨y,hy⟩ := dvd_trans (dvd_mul_right _ _) h1
    rw [hy,mul_dvd_mul_iff_left (show (q:ℤ) ≠ 0 by omega)] at h1 h2
    rw [hy,mul_assoc,mul_dvd_mul_iff_left (show (q:ℤ) ≠ 0 by omega)]
    exact hst.isCoprime.mul_dvd h1 h2
  intro h
  exact ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (by rw [mul_right_comm];exact dvd_mul_right _ _) h⟩
end P763
open Finset
namespace Pair763
noncomputable section
def E (c : ℕ) (u : ℤ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) / (c : ℂ))
def I (d : ℕ) (x : ℤ) := if (d:ℤ) ∣ x then (1:ℂ) else 0
def F (L d : ℕ) (h μ : ℤ) := ∑ x ∈ range L, I d (x-μ) * E L (h*x)

lemma shift (f : ℤ → ℂ) (L : ℕ) (h : ∀ z, f (z+L) = f z) (a : ℤ) :
    (∑ x ∈ range L, f x) = ∑ x ∈ range L, f (a+x) := by
  have step (b : ℤ) : (∑ x ∈ range L, f (b+x)) = ∑ x ∈ range L, f (b+1+x) := by
    have h0 := sum_range_succ (fun i : ℕ => f (b+i)) L
    rw [sum_range_succ' (fun i : ℕ => f (b+i)),h] at h0
    simp only [Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one] at h0
    apply add_right_cancel (b := f b)
    rw [←h0]
    congr 1
    exact sum_congr rfl fun x _ => by ring_nf
  induction a using Int.induction_on with
  | zero => simp
  | succ i hi => exact hi.trans (step _)
  | pred i hi => exact hi.trans (by simpa using (step (-(i:ℤ)-1)).symm)

lemma Eadd (L : ℕ) (a b : ℤ) : E L (a+b) = E L a * E L b := by
  unfold E
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

lemma Eone {L : ℕ} (hL : 0 < L) (a : ℤ) : E L a = 1 ↔ (L:ℤ) ∣ a := by
  have hn : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hp : (2*(Real.pi:ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  rw [E,Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have e : (a:ℂ) = (L:ℂ)*k := by
      apply mul_left_cancel₀ hp
      rw [(div_eq_iff hn).mp hk]
      ring
    exact_mod_cast e
  · rintro ⟨k,rfl⟩
    refine ⟨k,(div_eq_iff hn).mpr ?_⟩
    push_cast
    ring

lemma count (d e : ℕ) (hd : 0 < d) :
    (∑ x ∈ range (d*e), I d x) = (e:ℂ) := by
  simp only [I,Int.natCast_dvd_natCast,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 1
  have en : (range (d*e)).filter (fun x => d ∣ x) = (range e).image (d * ·) := by
    ext x
    simp only [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨h, k,rfl⟩
      exact ⟨k,(Nat.mul_lt_mul_left hd).mp h,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hd).mpr hk,dvd_mul_right _ _⟩
  rw [en,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h),card_range]

lemma transform (L d e : ℕ) (hd : 0 < d) (he : 0 < e) (hL : L = d*e) (h μ : ℤ) :
    F L d h μ = if (e:ℤ) ∣ h then (e:ℂ)*E L (h*μ) else 0 := by
  subst L
  let L := d*e
  have hl : 0 < L := Nat.mul_pos hd he
  have hp (a : ℤ) (ha : (d:ℤ) ∣ a) (x : ℤ) :
      I d (x+a-μ) = I d (x-μ) := by
    rw [show x+a-μ=x-μ+a by ring]
    simp [I,dvd_add_left ha]
  have hs := shift (fun x : ℤ => I d (x-μ) * E L (h*x)) L (by
    intro z
    have hv : (d:ℤ) ∣ (L:ℤ) := by exact_mod_cast dvd_mul_right d e
    rw [hp _ hv, mul_add,Eadd,(Eone hl _).mpr (dvd_mul_left _ _),mul_one])
  change F L d h μ = _
  split_ifs with hh
  · rw [F,hs μ,← count d e hd, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [add_sub_cancel_left,mul_add,Eadd]
    by_cases hx : (d:ℤ) ∣ (x:ℤ)
    · have hv : (L:ℤ) ∣ h*x := by
        dsimp [L]
        rw [mul_comm h]
        exact mul_dvd_mul hx hh
      rw [(Eone hl _).mpr hv,mul_one]
    · simp [I,hx]
  · have hz : E L (h*d) ≠ 1 := by
      rw [Ne,Eone hl]
      dsimp [L]
      rw [mul_comm h,mul_dvd_mul_iff_left (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0)]
      exact hh
    have hu : F L d h μ = F L d h μ * E L (h*d) := by
      unfold F
      nth_rw 1 [hs d]
      rw [sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [add_comm (d:ℤ),hp _ (dvd_refl _),mul_add,Eadd,mul_assoc]
    exact (mul_eq_zero.mp (show F L d h μ * (E L (h*d) - 1) = 0 by
      rw [mul_sub, mul_one,←hu,sub_self])).resolve_right (sub_ne_zero.mpr hz)

lemma centerE {n q s t : ℕ} (hn : 0 < n) (hq : 0 < q) (hs : 0 < s) (ht : 0 < t)
    {μ X A : ℤ} (hc : (n:ℤ)*μ=(q:ℤ)*X*s+A) (h : ℤ) :
    E (q*s*t) (h*μ) = E (n*t) (h*X) * E (q*s*t*n) (h*A) := by
  have hh : (n:ℂ)*μ=(q:ℂ)*X*s+A := by exact_mod_cast hc
  unfold E
  rw [←Complex.exp_add]
  congr 1
  push_cast
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs0 : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  linear_combination (h:ℂ) * hh

end
end Pair763
open Pair763


theorem Conjectures.Goldbach.FixedEvenMovingDoubleCenterCompleteTransform : (by
  classical
  exact ∀ (q s t n m : ℕ) (A δ : ℤ),
    0 < q → 0 < s → 0 < t → 0 < n → 0 < m →
    Nat.Coprime s t → Nat.Coprime n m → Nat.Coprime n (q*s) → Nat.Coprime m (q*t) →
    (n : ℤ) - m = q * δ →
    let L := q*s*t
    let E := fun (c : ℕ) (u : ℤ) =>
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) / (c : ℂ))
    let B := fun (a r : ℕ) (x : ℤ) =>
      (if (↑(q*r) : ℤ) ∣ (a : ℤ)*x - A then (1 : ℂ) else 0) -
      (if (q : ℤ) ∣ (a : ℤ)*x - A then (1 : ℂ)/(r : ℂ) else 0)
    let good := fun X : ℤ => (↑(n*t) : ℤ) ∣ X*m*s - A*δ
    (∃ X, good X) ∧
    (∀ X : ℤ, good X →
      (∃ μ : ℤ, (n : ℤ)*μ = (q : ℤ)*X*s + A ∧
        ∀ x : ℤ, ((↑(q*s) : ℤ) ∣ (n : ℤ)*x-A ∧ (↑(q*t) : ℤ) ∣ (m : ℤ)*x-A) ↔
          (L : ℤ) ∣ x-μ) ∧
      (∀ h : ℤ,
        (∑ x ∈ Finset.range L, B n s x * B m t x * E L (h*x)) =
        if (s : ℤ) ∣ h ∨ (t : ℤ) ∣ h then 0 else E (n*t) (h*X) * E (L*n) (h*A)))) := by
  intro q s t n m A δ hq hs ht hn hm hst hnm hns hmt hδ
  obtain ⟨ex,hh⟩ := P763.first q s t n m A δ hq hs ht hn hm hst hnm hns hmt hδ
  refine ⟨ex,fun X hX => ?_⟩
  obtain ⟨μ,hμ,d1,d2,eq⟩ := hh X hX
  refine ⟨⟨μ,hμ,eq⟩,fun h => ?_⟩
  let L := q*s*t
  have e1 := P763.equivD (Nat.coprime_mul_iff_right.mp hns).1
    (dvd_trans (by exact_mod_cast dvd_mul_right q s : (q:ℤ) ∣ ((q*s:ℕ):ℤ)) d1)
  have e2 := P763.equivD (Nat.coprime_mul_iff_right.mp hmt).1
    (dvd_trans (by exact_mod_cast dvd_mul_right q t : (q:ℤ) ∣ ((q*t:ℕ):ℤ)) d2)
  have es : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have et : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  trans F L L h μ - F L (q*s) h μ / t - F L (q*t) h μ / s + F L q h μ / (s*t:ℂ)
  · unfold F
    rw [sum_div,sum_div,sum_div,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    unfold I
    simp only [L,E,←eq x,← P763.equivD hns d1 x,←P763.equivD hmt d2 x,e1,e2]
    by_cases he : (q:ℤ) ∣ (x:ℤ)-μ
    · simp only [he,ite_true]
      by_cases j : (↑(q*s):ℤ) ∣ (n:ℤ)*x-A <;> by_cases k : (↑(q*t):ℤ) ∣ (m:ℤ)*x-A <;>
        simp only [j,k,ite_true,ite_false,false_and,true_and] <;> ring
    · have h1 : ¬ (↑(q*s):ℤ) ∣ (n:ℤ)*x-A := fun hv => he ((e1 _).mp
        (dvd_trans (by exact_mod_cast dvd_mul_right q s) hv))
      have h2 : ¬ (↑(q*t):ℤ) ∣ (m:ℤ)*x-A := fun hv => he ((e2 _).mp
        (dvd_trans (by exact_mod_cast dvd_mul_right q t) hv))
      simp only [he,h1,h2,ite_false,false_and]
      ring
  · have hl : 0 < L := by unfold L; positivity
    change _ = if (s:ℤ) ∣ h ∨ (t:ℤ) ∣ h then (0:ℂ) else E (n*t) (h*X) * E (q*s*t*n) (h*A)
    rw [transform L L 1 hl one_pos (mul_one L).symm,
      transform L (q*s) t (by positivity) ht rfl,
      transform L (q*t) s (by positivity) hs (mul_right_comm q s t),
      transform L q (s*t) hq (by positivity) (mul_assoc q s t),
      ← centerE hn hq hs ht hμ h]
    have hd : ((↑(s*t):ℤ) ∣ h) ↔ (s:ℤ) ∣ h ∧ (t:ℤ) ∣ h := by
      rw [Nat.cast_mul]
      exact ⟨fun hv => ⟨dvd_trans (dvd_mul_right _ _) hv,dvd_trans (dvd_mul_left _ _) hv⟩,
        fun v => hst.isCoprime.mul_dvd v.1 v.2⟩
    simp only [hd]
    by_cases h1 : (s:ℤ) ∣ h <;> by_cases h2 : (t:ℤ) ∣ h <;>
      simp [h1,h2,L] <;> field_simp <;> ring
