import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongCheck
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.LongDefs

/-!
From the integral certificates to a real argument.  At a distance of 64
progression positions, the scanned counts give a pair of bounds.  Between
these positions we use monotonicity both of the number of hits and of the
number of misses.  With a density p in the progression, the loss is at most
64 p (1 - p), plus one for rounding a real argument.
-/

noncomputable section
namespace QuadAP.Words

open Finset PrimePowerAP PrimePowerAP.WordOps PrimePowerAP.LogShort

def Valid (P : Plan) (q : ℕ) : Prop :=
  0 < q ∧ 0 < cutoff q ∧ 0 < P.den ∧ 0 < Rank.denominator q ∧
  (∀ p ∈ P.ps, Nat.Prime p) ∧
  q.Coprime P.ps.prod ∧ (q*P.ps.prod) ∣ wheel^5 ∧ wheel ∣ (q*P.ps.prod)^3 ∧
  (∀ a : Fin q, cap < first q a.val ∧ first q a.val ≤ cap+q ∧
    first q a.val % q = a.val ∧
    q*P.off q a.val ≡ first q a.val [MOD P.ps.prod]) ∧
  P.num * Rank.denominator q = Rank.numerator * q * 64 * P.den ∧
  Rank.numerator * q ≤ Rank.denominator q ∧
  top ≤ (cap + q*(64*(P.runs*P.pages*width))) * cutoff q

instance (P : Plan) (q : ℕ) : Decidable (Valid P q) := by
  unfold Valid
  infer_instance

private theorem total_hits (V off n : ℕ) : total (hit V off) n ≤ n := by
  have h : ∀ i < n, hit V off i ≤ 1 := by intro i _; unfold hit; split <;> decide
  simpa using total_cap h

private theorem total_diff (V off : ℕ) {m n : ℕ} (h : m ≤ n) :
    total (hit V off) m ≤ total (hit V off) n ∧
    total (hit V off) n ≤ total (hit V off) m + (n-m) := by
  have h' : total (hit V off) n = total (hit V off) m +
      total (hit V (off+m)) (n-m) := by
    conv_lhs => rw [← Nat.add_sub_of_le h]
    simp only [total, sum_range_add, hit, add_assoc]
  have := total_hits V (off+m) (n-m)
  omega

private theorem card_window {q a r V off n : ℕ} (hq : 0 < q) (ha : a < q)
    (hc : a.Coprime q) (hqv : q.Coprime V)
    (h1 : q*V ∣ wheel^5) (h2 : wheel ∣ (q*V)^3)
    (hr : cap < r) (hr' : r ≤ cap + q) (hra : r % q = a)
    (hoff : q*off ≡ r [MOD V]) (hn : cap ≤ n) :
    ((Ioc cap n).filter (fun k => k.Coprime wheel ∧ Nat.mod k q = a)).card =
      total (hit V off) ((n+q-r)/q) := by
  have rem (j : ℕ) : (q*j+r) % q = a := (Nat.mul_add_mod _ _ _).trans hra
  have equiv (j : ℕ) : (q*j+r).Coprime wheel ↔ (off+j).Coprime V := by
    have full : (q*j+r).Coprime wheel ↔ (q*j+r).Coprime (q*V) :=
      ⟨fun h => (h.pow_right 5).coprime_dvd_right h1,
        fun h => (h.pow_right 3).coprime_dvd_right h2⟩
    have hqa : q*j+r ≡ a [MOD q] := (rem j).trans (Nat.mod_eq_of_lt ha).symm
    have hu : (q*j+r).Coprime q := by rw [Nat.Coprime,hqa.gcd_eq]; exact hc
    have hv : q*j+r ≡ q*(off+j) [MOD V] := by
      rw [Nat.mul_add, Nat.add_comm (q*off)]
      exact hoff.symm.add_left _
    have cop : (q*j+r).Coprime V ↔ (q*(off+j)).Coprime V := by
      rw [Nat.Coprime, hv.gcd_eq]
    rw [full, Nat.coprime_mul_iff_right, and_iff_right hu, cop, Nat.coprime_mul_iff_left,
      and_iff_right hqv]
  have inside (j : ℕ) : j < (n+q-r)/q ↔ q*j+r ≤ n := by
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hq,Nat.succ_mul, Nat.mul_comm j]
    omega
  unfold total hit
  rw [sum_boole]
  symm
  apply card_bij (fun i _ => q*i+r)
  · intro i hi
    obtain ⟨h,i'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(inside i).mp (mem_range.mp h)⟩,
      (equiv i).mpr i',rem i⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)
  · intro m hm
    obtain ⟨he,hc',hmod⟩ := mem_filter.mp hm
    obtain ⟨hl,hi⟩ := mem_Ioc.mp he
    have mr : m ≡ r [MOD q] := hmod.trans hra.symm
    have le : r ≤ m := by
      by_contra! h
      have := Nat.le_of_dvd (show 0 < r-m by omega) mr.dvd'
      omega
    obtain ⟨i,hi'⟩ := mr.symm.dvd'
    have h : q*i+r=m := by omega
    subst m
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr ((inside i).mpr hi), (equiv i).mp hc'⟩,rfl⟩

private theorem card_split {q a n : ℕ} (hn : cap ≤ n) :
    Density.count q wheel a (n:ℝ) = Density.count q wheel a (cap:ℝ) +
      ((Ioc cap n).filter (fun k => k.Coprime wheel ∧ Nat.mod k q = a)).card := by
  simp only [Density.count, Density.points, Nat.floor_natCast]
  have eq : Icc 1 n = Icc 1 cap ∪ Ioc cap n := by
    ext k
    simp only [mem_Icc,mem_union,mem_Ioc]
    omega
  rw [eq, filter_union, card_union_of_disjoint]
  apply disjoint_left.mpr
  intro x hx hy
  exact (not_lt_of_ge (mem_Icc.mp (mem_filter.mp hx).1).2) (mem_Ioc.mp (mem_filter.mp hy).1).1

private theorem interpolate {p e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {V off m k : ℕ} (hk : k ≤ 64*m)
    (grid : ∀ i ≤ m, |(upto V off i:ℝ) - p*(64*i)| ≤ e) :
    |(total (hit V off) k:ℝ) - p*k| ≤ e + 16 := by
  let i := k/64
  have hi : i ≤ m := by dsimp [i]; omega
  by_cases h : k = 64*i
  · rw [h,Nat.cast_mul,Nat.cast_ofNat]
    exact (grid i hi).trans (by linarith)
  have ha : 64*i ≤ k := by dsimp [i]; omega
  have hb : k ≤ 64*(i+1) := by dsimp [i]; omega
  have him : i+1 ≤ m := by omega
  obtain ⟨l,u⟩ := abs_le.mp (grid i hi)
  obtain ⟨l',u'⟩ := abs_le.mp (grid (i+1) him)
  have left : (upto V off i:ℝ) ≤ total (hit V off) k := by exact_mod_cast (total_diff V off ha).1
  have right : (total (hit V off) k:ℝ) ≤ upto V off (i+1) := by exact_mod_cast (total_diff V off hb).1
  have gain : (total (hit V off) k:ℝ) ≤ (upto V off i:ℝ) + (k - (64*i:ℕ):ℝ) := by
    rw [← Nat.cast_sub ha]
    exact_mod_cast (total_diff V off ha).2
  have loss : (upto V off (i+1):ℝ) ≤ (total (hit V off) k:ℝ) + ((64*(i+1):ℕ) - k:ℝ) := by
    rw [← Nat.cast_sub hb]
    exact_mod_cast (total_diff V off hb).2
  push_cast at l' u' gain loss
  have cost : 64*p*(1-p) ≤ 16 := by nlinarith [sq_nonneg (2*p-1)]
  have h1 := sub_nonneg.mpr hp'
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left l h1, mul_le_mul_of_nonneg_left left h1,
      mul_le_mul_of_nonneg_left l' hp, mul_le_mul_of_nonneg_left loss hp, cost]
  · linarith only [mul_le_mul_of_nonneg_left u hp, mul_le_mul_of_nonneg_left gain hp,
      mul_le_mul_of_nonneg_left u' h1, mul_le_mul_of_nonneg_left right h1, cost]

private theorem argument_bound {n r q k : ℕ} (hq : 0 < q) (hr : cap < r)
    (hr' : r ≤ cap + q) (hn : cap ≤ n) (hk : k = (n+q-r)/q)
    {t ρ : ℝ} (ht : (n:ℝ) ≤ t) (ht' : t < (n:ℝ)+1)
    (hρ : 0 ≤ ρ) (hρ' : ρ*q ≤ 1) :
    |ρ*q*k - ρ*(t-cap)| ≤ 1 := by
  have dm : q*k + (n+q-r) % q = n+q-r := hk ▸ Nat.div_add_mod (n+q-r) q
  have rem := Nat.mod_lt (n+q-r) hq
  have low : (n:ℝ)+1 ≤ (q:ℝ)*k+r := by exact_mod_cast (by omega : n+1 ≤ q*k+r)
  have high : (q:ℝ)*k+r ≤ n+q := by exact_mod_cast (by omega : q*k+r ≤ n+q)
  have hrl : (cap:ℝ) ≤ r := by exact_mod_cast hr.le
  have hru : (r:ℝ) ≤ (cap:ℝ)+q := by exact_mod_cast hr'
  apply abs_le.mpr
  have h₁ : t-cap ≤ (q:ℝ)*k+q := by linarith
  have h₂ : (q:ℝ)*k ≤ t-cap+q := by linarith
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ hρ,hρ'],
    by linarith only [mul_le_mul_of_nonneg_left h₂ hρ,hρ']⟩

theorem shift {P : Plan} {q : ℕ} (hv : Valid P q) (hf : Batch P q 0 (q*P.runs))
    (a : ℕ) (ha : a < q) (hc : a.Coprime q) (t : ℝ) (ht : (cap:ℝ) ≤ t)
    (htop : t * cutoff q ≤ top) :
    |(Density.count q wheel a t : ℝ) - Density.count q wheel a cap -
      Rank.rho q * (t - cap)| ≤ (level q:ℝ) + 17 := by
  obtain ⟨hq,hcut,hd,hden,hp,hqv,h1,h2,phase,hnum,hrho,cover⟩ := hv
  obtain ⟨hr,hr',hra,hoff⟩ := phase ⟨a,ha⟩
  change cap < first q a at hr
  change first q a ≤ cap + q at hr'
  let n := ⌊t⌋₊
  let k := (n+q-first q a)/q
  let m := P.runs*P.pages*width
  have hn : cap ≤ n := Nat.le_floor ht
  have lo : (n:ℝ) ≤ t := Nat.floor_le ((Nat.cast_nonneg _).trans ht)
  have hi : t < (n:ℝ)+1 := Nat.lt_floor_add_one t
  have hk : k ≤ 64*m := by
    have ht1 : t ≤ (↑(cap + q*(64*m)) : ℝ) := by
      apply (mul_le_mul_iff_left₀ (show (0:ℝ) < cutoff q by exact_mod_cast hcut)).mp
      exact htop.trans (by exact_mod_cast cover)
    have nle : n ≤ cap + q*(64*m) := by exact_mod_cast lo.trans ht1
    apply Nat.le_of_lt_succ
    change (n+q-first q a)/q < 64*m+1
    rw [Nat.div_lt_iff_lt_mul hq, Nat.succ_mul, Nat.mul_comm (64*m),
      Nat.sub_lt_iff_lt_add (hr'.trans (Nat.add_le_add_right hn q))]
    linarith only [nle,hr]
  have card : Density.count q wheel a t = Density.count q wheel a cap +
      total (hit P.ps.prod (P.off q a)) k := by
    have floor : Density.count q wheel a t = Density.count q wheel a (n:ℝ) := by
      simp only [Density.count, Density.points, Nat.floor_natCast,n]
    rw [floor, card_split hn, card_window hq ha hc hqv h1 h2 hr hr' hra hoff hn]
  have hr₀ : 0 ≤ Rank.rho q := by unfold Rank.rho; positivity
  have hr₁ : Rank.rho q*q ≤ 1 := by
    rw [Rank.rho, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hden), one_mul]
    exact_mod_cast hrho
  have dp : (0:ℝ) < P.den := by exact_mod_cast hd
  have slope : Rank.rho q*q*64*(P.den:ℝ) = P.num := by
    rw [Rank.rho, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_eq_iff (by exact_mod_cast hden.ne')]
    exact_mod_cast hnum.symm
  have line (i : ℕ) (h : i ≤ m) :
      |(upto P.ps.prod (P.off q a) i:ℝ) - Rank.rho q*q*(64*i)| ≤ level q := by
    obtain ⟨le,ge⟩ := batch_sound hp hf ha hc i h
    have l : (P.num:ℝ)*i ≤ (level q:ℝ)*P.den + P.den*(upto P.ps.prod (P.off q a) i:ℝ) :=
      by exact_mod_cast le
    have u : (P.den:ℝ)*upto P.ps.prod (P.off q a) i ≤ (level q:ℝ)*P.den + P.num*(i:ℝ) :=
      by exact_mod_cast ge
    rw [← slope] at l u
    apply abs_le.mpr
    constructor <;> apply (mul_le_mul_iff_left₀ dp).mp <;> linarith only [l,u]
  have counts := interpolate (mul_nonneg hr₀ (Nat.cast_nonneg q)) hr₁ hk line
  have arg := argument_bound hq hr hr' hn (show k = _ from rfl) lo hi hr₀ hr₁
  rw [card,Nat.cast_add,add_sub_cancel_left]
  simpa only [show (level q:ℝ)+16+1 = level q + 17 by ring] using
    (abs_sub_le _ (Rank.rho q*q*k) _).trans (add_le_add counts arg)

end QuadAP.Words
end
