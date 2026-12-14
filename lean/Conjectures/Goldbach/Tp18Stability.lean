import Mathlib

namespace Conjectures.Goldbach.Tp18Stability_aux
open Finset
def F (c d : ℤ) (x : ℕ × ℕ) : ℤ := c*x.1^2+d*x.2^2
def B (c d : ℤ) (m : ℕ) (a : ℤ) :=
  ((range m) ×ˢ (range m)).filter (fun x =>
    Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (F c d x) a)
theorem unitEq {m : ℕ} {a b : ℤ} (h : Int.ModEq m a b) :
    Int.gcd a m = Int.gcd b m := by
  rw [← Int.gcd_emod a, ← Int.gcd_emod b, show a % m = b % m from h]

theorem unitPow {p e : ℕ} (he : 0 < e) (a : ℤ) :
    Int.gcd a (↑(p^e : ℕ)) = 1 ↔ Int.gcd a p = 1 := by
  change Nat.Coprime a.natAbs (Int.natAbs ↑(p^e : ℕ)) ↔ Nat.Coprime a.natAbs (Int.natAbs ↑p)
  simp only [Int.natAbs_natCast, Nat.coprime_pow_right_iff he]

def red (m : ℕ) (a : ℤ) := (a % m).toNat
theorem red_spec {m : ℕ} (h : 0 < m) (a : ℤ) :
    red m a < m ∧ Int.ModEq m (red m a) a := by
  have h' : (0 : ℤ) < m := by exact_mod_cast h
  have e : (red m a : ℤ) = a % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  constructor
  · have := Int.emod_lt_of_pos a h'
    omega
  · rw [e]
    exact Int.mod_modEq _ _

theorem shift {m : ℕ} (hm : 0 < m) (c d a b t : ℤ)
    (ht : Int.gcd t m = 1) (hab : Int.ModEq m (t^2*a) b) :
    (B c d m a).card ≤ (B c d m b).card := by
  let f := fun x : ℕ => red m (t*x)
  have hf (x : ℕ) : f x < m ∧ Int.ModEq m (f x) (t*x) := red_spec hm _
  have inj (x y : ℕ) (hx : x < m) (hy : y < m) (h : f x = f y) : x = y := by
    have H := (hf x).2.symm.trans (h.symm ▸ (hf y).2 : Int.ModEq m (f x) (t*y))
    have K := H.cancel_left_div_gcd (by positivity)
    rw [Int.gcd_comm, ht, Nat.cast_one, Int.ediv_one] at K
    exact (Int.natCast_modEq_iff.mp K).eq_of_lt_of_lt hx hy
  apply card_le_card_of_injOn (fun x => (f x.1, f x.2))
  · rintro ⟨x,y⟩ h
    simp only [B, mem_coe, mem_filter, mem_product, mem_range] at h ⊢
    refine ⟨⟨(hf x).1,(hf y).1⟩, ?_, ?_⟩
    · change Nat.gcd (f x) m = 1
      rw [← Int.gcd_natCast_natCast, unitEq (hf x).2]
      change Nat.Coprime (t*(x : ℤ)).natAbs (Int.natAbs ↑m)
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.Coprime.mul_left ht h.2.1
    · unfold F at *
      apply Int.ModEq.trans _ hab
      apply Int.ModEq.trans _ (h.2.2.mul_left (t^2))
      convert (((hf x).2.pow 2).mul_left c).add (((hf y).2.pow 2).mul_left d) using 1
      ring
  · rintro ⟨x,y⟩ h ⟨u,v⟩ k e
    simp only [B, mem_coe, mem_filter, mem_product, mem_range, Prod.mk.injEq] at h k e
    exact Prod.ext (inj x u h.1.1 k.1.1 e.1) (inj y v h.1.2 k.1.2 e.2)

theorem lift_le {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hlevel : 2 < p ∨ (p = 2 ∧ 3 ≤ e)) (c d a b : ℤ)
    (ha : Int.gcd a p = 1) (hab : Int.ModEq ↑(p^e : ℕ) a b) :
    (B c d (p^(e+1)) a).card ≤ (B c d (p^(e+1)) b).card := by
  have hk : ∃ k l : ℤ, 2*k = (p:ℤ)^e*l ∧ (p:ℤ) ∣ k ∧
      (p:ℤ)^(e+1) ∣ k^2 ∧ Int.gcd l p = 1 := by
    rcases hlevel with h | ⟨rfl,h⟩
    · refine ⟨p^e,2,by ring, dvd_pow_self _ he.ne', ?_, ?_⟩
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
      · have H := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h)).symm
        exact_mod_cast H.gcd_eq_one
    · obtain ⟨n,rfl⟩ : ∃ n, e = n+3 := ⟨e-3,by omega⟩
      push_cast
      refine ⟨2^(n+2),1,by ring, dvd_pow_self _ (by omega), ?_, by decide⟩
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
  obtain ⟨k,l,hk,hpk,hs,hl⟩ := hk
  obtain ⟨r,hr⟩ := hpk
  obtain ⟨s,hs⟩ := hs
  obtain ⟨z,hz⟩ := hab.dvd
  push_cast at hz
  have hu : Int.gcd (l*a) p = 1 := by
    change Nat.Coprime (l*a).natAbs (Int.natAbs ↑p)
    rw [Int.natAbs_mul]
    exact Nat.Coprime.mul_left hl ha
  have bez := Int.gcd_eq_gcd_ab (l*a) p
  rw [hu, Nat.cast_one] at bez
  let u := Int.gcdA (l*a) p * z
  have hpos := hp.pos
  apply shift (by positivity) c d a b (1+k*u)
  · apply (unitPow (by omega : 0 < e+1) _).mpr
    have H : Int.ModEq p (1+k*u) 1 := by
      rw [Int.modEq_iff_dvd, hr]
      exact ⟨-r*u, by ring⟩
    rw [unitEq H, Int.gcd_one_left]
  · rw [Int.modEq_iff_dvd]
    push_cast
    refine ⟨Int.gcdB (l*a) p * z - s*u^2*a, ?_⟩
    dsimp [u]
    linear_combination hz + (p:ℤ)^e*z*bez - a*Int.gcdA (l*a) p*z*hk -
      (Int.gcdA (l*a) p*z)^2*a*hs

theorem blocks (m p : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ range (m*p), f i = ∑ i ∈ range m, ∑ j ∈ range p, f (m*j+i) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ (n := p)]
    rw [sum_add_distrib]

theorem periodic (m p : ℕ) (f : ℕ → ℚ) (h : ∀ i j, f (m*j+i) = f i) :
    ∑ i ∈ range (m*p), f i = p * ∑ i ∈ range m, f i := by
  rw [blocks]
  simp_rw [h]
  simp [mul_sum]

theorem offset (m i j : ℕ) : Int.ModEq m (↑(m*j+i : ℕ)) i := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-↑j, by push_cast; ring⟩

theorem fibre {m p : ℕ} (hm : 0 < m) (hp : 0 < p) (a b : ℤ) :
    (∑ j ∈ range p, if Int.ModEq ↑(m*p : ℕ) b (a+m*j) then (1:ℚ) else 0) =
      if Int.ModEq m b a then 1 else 0 := by
  have md : (m:ℤ) ∣ ↑(m*p : ℕ) := by simp
  have low (j : ℕ) (h : Int.ModEq ↑(m*p : ℕ) b (a+m*j)) : Int.ModEq m b a :=
    (h.of_dvd md).trans (Int.modEq_iff_dvd.mpr ⟨-↑j, by ring⟩)
  split_ifs with h
  · obtain ⟨z,hz⟩ := h.dvd
    let i := red p (-z)
    obtain ⟨hi,hi'⟩ := red_spec hp (-z)
    have eq (j : ℕ) : Int.ModEq ↑(m*p : ℕ) b (a+m*j) ↔ Int.ModEq p j (-z) := by
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Nat.cast_mul,
        show a + m*j - b = -(↑m * (-z-j)) by linear_combination hz, dvd_neg,
        mul_dvd_mul_iff_left (by positivity : (m:ℤ) ≠ 0)]
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · exact ite_eq_left ((eq i).mpr hi')
    · intro j hj hji
      exact ite_eq_right fun H => hji ((Int.natCast_modEq_iff.mp (((eq j).mp H).trans hi'.symm)).eq_of_lt_of_lt (mem_range.mp hj) hi)
  · exact sum_eq_zero fun j _ => ite_eq_right fun H => h (low j H)

def W (c d : ℤ) (m : ℕ) (a : ℤ) : ℚ :=
  if Int.gcd a m = 1 then (B c d m a).card else 0

theorem count (c d : ℤ) (m : ℕ) (a : ℤ) :
    W c d m a = ∑ x ∈ range m, ∑ y ∈ range m,
      if Int.gcd a m = 1 ∧ Nat.Coprime x m ∧ Int.ModEq m (F c d (x,y)) a then (1:ℚ) else 0 := by
  unfold W B
  rw [← sum_boole, sum_product]
  by_cases h : Int.gcd a m = 1 <;> simp [h]

theorem perW {m : ℕ} {a b : ℤ} (c d : ℤ) (h : Int.ModEq m a b) :
    W c d m a = W c d m b := by
  unfold W B
  simp_rw [unitEq h, show ∀ x : ℤ, Int.ModEq m x a ↔ Int.ModEq m x b from
    fun x => ⟨fun H => H.trans h, fun H => H.trans h.symm⟩]

theorem reduceW {p e : ℕ} (hp : p.Prime) (he : 0 < e) (c d a : ℤ) :
    (∑ j ∈ range p, W c d (p^e*p) (a+↑(p^e : ℕ)*j)) = p*(p*W c d (p^e) a) := by
  have hpos := hp.pos
  let m := p^e
  have hu (j : ℕ) : Int.gcd (a+↑m*j) ↑(m*p : ℕ) = 1 ↔ Int.gcd a m = 1 := by
    have h : Int.ModEq m (a+↑m*j) a := Int.modEq_iff_dvd.mpr ⟨-↑j,by ring⟩
    rw [← unitEq h]
    unfold m
    rw [← pow_succ, unitPow (by omega : 0 < e+1), unitPow he]
  have hx (x : ℕ) : Nat.Coprime x (m*p) ↔ Nat.Coprime x m := by
    unfold m
    rw [← pow_succ, Nat.coprime_pow_right_iff (by omega : 0 < e+1), Nat.coprime_pow_right_iff he]
  let f := fun x y : ℕ => if Int.gcd a m = 1 ∧ Nat.Coprime x m ∧ Int.ModEq m (F c d (x,y)) a then (1:ℚ) else 0
  have hy (x y j : ℕ) : f x (m*j+y) = f x y := by
    have h := ((offset m y j).pow 2).mul_left d
    have H := h.add_left (c*(x:ℤ)^2)
    simp only [f,F, show Int.ModEq _ _ a ↔ _ from ⟨fun h => H.symm.trans h,fun h => H.trans h⟩] <;> congr 1
  have hv (x y j : ℕ) : f (m*j+x) y = f x y := by
    have H := (((offset m x j).pow 2).mul_left c).add_right (d*(y:ℤ)^2)
    have k := unitEq (offset m x j)
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast] at k
    simp only [f,F,Nat.Coprime,k, show Int.ModEq _ _ a ↔ _ from ⟨fun h => H.symm.trans h,fun h => H.trans h⟩] <;> congr 1
  calc
    _ = ∑ x ∈ range (m*p), ∑ y ∈ range (m*p), f x y := by
      simp_rw [count]
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      change (∑ j ∈ range p, if Int.gcd (a+↑m*j) ↑(m*p : ℕ) = 1 ∧ Nat.Coprime x (m*p) ∧ Int.ModEq ↑(m*p : ℕ) (F c d (x,y)) (a+↑m*j) then (1:ℚ) else 0) = _
      simp_rw [hu, hx]
      unfold f
      simp only [← and_assoc, Nat.Coprime]
      by_cases u : Int.gcd a m = 1 ∧ Nat.gcd x m = 1
      · simp only [u,true_and]
        exact fibre (show 0 < m by unfold m; positivity) hpos a (F c d (x,y))
      · simp only [u,false_and,ite_false,sum_const_zero]
    _ = _ := by
      rw [periodic m p _ (by intro i j; simp_rw [hv])]
      simp_rw [fun x => periodic m p (f x) (hy x)]
      rw [← mul_sum, count]

theorem scale {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hl : 2 < p ∨ (p = 2 ∧ 3 ≤ e)) (c d a : ℤ) :
    W c d (p^e*p) a = p*W c d (p^e) a := by
  have h (j : ℕ) : W c d (p^e*p) (a+↑(p^e : ℕ)*j) = W c d (p^e*p) a := by
    have H : Int.ModEq ↑(p^e : ℕ) (a+↑(p^e : ℕ)*j) a := Int.modEq_iff_dvd.mpr ⟨-↑j,by ring⟩
    have K := unitEq (H.of_dvd (by exact_mod_cast dvd_pow_self p he.ne' : (p:ℤ) ∣ ↑(p^e : ℕ)))
    unfold W
    rw [← pow_succ]
    simp only [unitPow (by omega : 0 < e+1), K]
    split
    next u => rw [le_antisymm (lift_le hp he hl c d _ _ (K.trans u) H) (lift_le hp he hl c d _ _ u H.symm)]
    rfl
  have H := reduceW hp he c d a
  simp_rw [h, sum_const, card_range, nsmul_eq_mul] at H
  exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℚ) ≠ 0) H

def R (c d : ℤ) (m : ℕ) (a : ℤ) := W c d m a / ∑ x ∈ range m, W c d m x
def T (c d : ℤ) (m : ℕ) (j : Bool) (a : ℤ) : ℚ :=
  if j then R c d m a else if Int.gcd a m = 1 then 1/(Nat.totient m : ℚ) else 0
def G (c d : ℤ) (m : ℕ) (j : Bool) (N : ℤ) :=
  (m : ℚ) * ∑ a ∈ range m, R c d m a * T c d m j (N-a)

theorem step {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (hl : 2 < p ∨ (p = 2 ∧ 3 ≤ e)) (c d : ℤ) (j : Bool) (N : ℤ) :
    G c d (p^(e+1)) j N = G c d (p^e) j N := by
  have pn : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have r (a : ℤ) : R c d (p^e*p) a = R c d (p^e) a / p := by
    unfold R
    simp_rw [scale hp he hl]
    rw [← mul_sum, periodic (p^e) p (fun i => W c d (p^e) i) (fun i k => perW c d (offset _ _ _)),
      mul_div_mul_left _ _ pn, div_mul_eq_div_div_swap]
  have t (a : ℤ) : T c d (p^e*p) j a = T c d (p^e) j a / p := by
    unfold T
    rw [r]
    split
    · rfl
    rw [← pow_succ]
    simp only [unitPow (by omega : 0 < e+1), unitPow he,
      Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow hp he]
    split
    · rw [show p^e*(p-1) = p^(e-1)*(p-1)*p by
            rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel he], Nat.cast_mul, div_mul_eq_div_div]
    · simp
  unfold G
  rw [pow_succ]
  simp_rw [r,t, div_mul_div_comm, ← sum_div]
  rw [periodic (p^e) p (fun i => R c d (p^e) i * T c d (p^e) j (N-i)) (by
    intro i k
    have H := (Int.ModEq.refl N).sub (offset (p^e) i k)
    unfold T R
    rw [perW c d (offset _ _ _), perW c d H, unitEq H]), Nat.cast_mul]
  field_simp

theorem wn (c d : ℤ) (m : ℕ) (a : ℤ) : 0 ≤ W c d m a := by
  unfold W
  split <;> positivity

theorem rp {m : ℕ} (hm : 0 < m) (c d a : ℤ) : 0 < R c d m a ↔ 0 < W c d m a := by
  unfold R
  constructor
  · intro H
    exact lt_of_le_of_ne (wn _ _ _ _) fun h => by rw [← h,zero_div] at H; exact lt_irrefl _ H
  · intro H
    obtain ⟨hi,h⟩ := red_spec hm a
    exact div_pos H (sum_pos' (fun i _ => wn _ _ _ _) ⟨_,mem_range.mpr hi, by rw [perW c d h]; exact H⟩)

theorem gp {m : ℕ} (hm : 0 < m) (c d : ℤ) (j : Bool) (N : ℤ) :
    0 < G c d m j N ↔ ∃ a : ℤ, 0 < W c d m a ∧
      (if j then 0 < W c d m (N-a) else Int.gcd (N-a) m = 1) := by
  have rn (a : ℤ) : 0 ≤ R c d m a :=
    div_nonneg (wn _ _ _ _) (sum_nonneg fun _ _ => wn _ _ _ _)
  have tn (a : ℤ) : 0 ≤ T c d m j a := by
    unfold T
    split
    · exact rn _
    split <;> positivity
  have tp (a : ℤ) : 0 < T c d m j a ↔ (if j then 0 < W c d m a else Int.gcd a m = 1) := by
    unfold T
    split
    · exact rp hm _ _ _
    have := Nat.totient_pos.mpr hm
    split <;> simp_all only [iff_true, iff_false, not_lt, le_refl] <;> positivity
  unfold G
  rw [mul_pos_iff_of_pos_left (by positivity : (0:ℚ) < m)]
  constructor
  · intro H
    have ex : ∃ i ∈ range m, 0 < R c d m i * T c d m j (N-i) := by
      by_contra! h
      exact H.not_ge (sum_nonpos h)
    obtain ⟨i,_,h⟩ := ex
    have k := (mul_pos_iff.mp h).resolve_right (fun z => (rn i).not_gt z.1)
    exact ⟨i,(rp hm _ _ _).mp k.1,(tp _).mp k.2⟩
  · rintro ⟨a,h,k⟩
    obtain ⟨hi,E⟩ := red_spec hm a
    apply sum_pos' (fun i _ => mul_nonneg (rn _) (tn _))
    refine ⟨_,mem_range.mpr hi,mul_pos ((rp hm _ _ _).mpr ?_) ((tp _).mpr ?_)⟩
    · rwa [perW c d E]
    · have K := (Int.ModEq.refl N).sub E
      rwa [perW c d K,unitEq K]

theorem down {e : ℕ} (he : 0 < e) (c d : ℤ) (j : Bool) (N : ℤ) :
    0 < G c d (2^(e+1)) j N → 0 < G c d (2^e) j N := by
  have w (a : ℤ) (h : 0 < W c d (2^(e+1)) a) : 0 < W c d (2^e) a := by
    rw [pow_succ] at h
    have k := reduceW Nat.prime_two he c d a
    rw [sum_range_succ, sum_range_one] at k
    simp only [Nat.cast_zero,mul_zero,add_zero] at k
    have u := wn c d (2^e*2) (a+↑(2^e : ℕ)*(↑(1:ℕ):ℤ))
    push_cast at k h u
    linarith
  rw [gp (by positivity), gp (by positivity)]
  rintro ⟨a,h,k⟩
  refine ⟨a,w a h,?_⟩
  split at k <;> simp_all only [ite_true, ite_false, unitPow he, unitPow (by omega : 0 < e+1)]
  simp

end Conjectures.Goldbach.Tp18Stability_aux

open Conjectures.Goldbach.Tp18Stability_aux

theorem Conjectures.Goldbach.Tp18Stability : (by
  classical
  exact
    ∀ c d : ℤ, 0 < c → 0 < d → Int.gcd c d = 1 →
    let S := fun (m : ℕ) (a : ℤ) =>
      (((Finset.range m) ×ˢ (Finset.range m)).filter (fun x =>
        Nat.Coprime x.1 m ∧ Int.ModEq (m : ℤ) (c*x.1^2 + d*x.2^2) a)).card
    let w := fun (m : ℕ) (a : ℤ) => if Int.gcd a m = 1 then (S m a : ℚ) else 0
    let R := fun (m : ℕ) (a : ℤ) => w m a / (∑ x ∈ Finset.range m, w m x)
    let G := fun (m : ℕ) (j : Bool) (N : ℤ) =>
      (m : ℚ) * ∑ a ∈ Finset.range m, R m a *
        (if j then R m (N-a) else if Int.gcd (N-a) m = 1 then 1/(Nat.totient m : ℚ) else 0)
    ∀ (j : Bool) (N : ℤ),
      (∀ (p : ℕ), p.Prime → 2 < p → ∀ e : ℕ, 1 ≤ e → G (p^e) j N = G p j N) ∧
      (∀ e : ℕ, 3 ≤ e → G (2^e) j N = G 8 j N) ∧
      (0 < G 8 j N → 0 < G 2 j N ∧ 0 < G 4 j N)) := by
  intro c d _ _ _
  dsimp only
  intro j N
  change (∀ p : ℕ, p.Prime → 2 < p → ∀ e : ℕ, 1 ≤ e → G c d (p^e) j N = G c d p j N) ∧
    (∀ e : ℕ, 3 ≤ e → G c d (2^e) j N = G c d 8 j N) ∧
    (0 < G c d 8 j N → 0 < G c d 2 j N ∧ 0 < G c d 4 j N)
  refine ⟨?_,?_,?_⟩
  · intro p hp h e he
    induction e, he using Nat.le_induction with
    | base => simp
    | succ n hn ih => exact (step hp hn (.inl h) c d j N).trans ih
  · intro e he
    induction e, he using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (step Nat.prime_two (by omega : 0 < n) (.inr ⟨rfl,hn⟩) c d j N).trans ih
  · intro h
    have k := down (by decide : 0 < 2) c d j N h
    exact ⟨down (by decide : 0 < 1) c d j N k,k⟩
