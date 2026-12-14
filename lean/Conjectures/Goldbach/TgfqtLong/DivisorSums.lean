import Conjectures.Goldbach.TgfqtLong.LocalAverages
import Conjectures.Goldbach.TgfqtWindow

/-!
# From a short average comparison to the long-divisor bound

Split a divisor and its complement at the midpoint, with the tie on the first side.
The equation B C + h = Q Z gives two affine functions of the same W. Group by the
derivative of W before estimating the signed sums. The only input to link is ShortInput.
-/

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

namespace Shift
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def wt (T : Finset K[X]) := ∑ P ∈ T, P.natDegree

def full (T : Finset K[X]) := ∏ P ∈ T, P

def nice (S : Finset K[X]) := ∀ P ∈ S, P.Monic ∧ Irreducible P

def value (S : Finset K[X]) (u : K[X] → K[X] → ℝ) (x : K[X]) := ∏ P ∈ S, u P x

theorem avg_root {P : K[X]} (hm : P.Monic) [Fintype (AdjoinRoot P)]
    {u : K[X] → ℝ} {v : AdjoinRoot P → ℝ}
    (he : ∀ x, u x = v (AdjoinRoot.mk P x)) :
    avg P.natDegree u =
    (Fintype.card (AdjoinRoot P) : ℝ)⁻¹ * ∑ y, v y := by
  change (Fintype.card K : ℝ)^(-(P.natDegree:ℤ)) * (∑ x ∈ low P.natDegree, u x) = _
  rw [root_sum hm _ _ he, root_card hm, Nat.cast_pow, zpow_neg, zpow_natCast]

end Shift
end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open Shift

structure Inputs (t : ℕ) (S : Finset K[X]) (w s : K[X] → ℕ) (u : K[X] → K[X] → ℝ) : Prop where
  pos : 1 ≤ t
  primes : nice S
  slots : ∀ P ∈ S, 1 ≤ w P
  shape : ∀ P ∈ S, Marked P (w P) (s P) (u P)
  limit : weighted S w ≤ 600*ringChar K*t

def ShortBound (K : Type) [Field K] [Fintype K] [DecidableEq K] (ε E : ℝ) : Prop :=
  ∀ (t : ℕ) (S : Finset K[X]) (w s : K[X] → ℕ) (u : K[X] → K[X] → ℝ),
    Inputs t S w s u →
    err t S u ≤ E * (Fintype.card K : ℝ) ^ (-ε * (t:ℝ))

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
theorem cp_needed {h B C Q Z : K[X]} (hb : IsCoprime B h) (hc : IsCoprime C h)
    (he : B*C+h = Q*Z) : IsCoprime B Q ∧ IsCoprime (B*Q) h := by
  have hq : Q ∣ B*C+h := ⟨Z,he⟩
  have hc' : IsCoprime (B*C+h) h := by
    simpa only [mul_one] using (hb.mul_left hc).add_mul_left_left 1
  have hb' : IsCoprime B (B*C+h) := by
    rw [add_comm]
    exact hb.add_mul_left_right C
  exact ⟨hb'.of_isCoprime_of_dvd_right hq,
    hb.mul_left (hc'.of_isCoprime_of_dvd_left hq)⟩

theorem choose_uv {h B Q : K[X]} (hq : Q.Monic) (hc : IsCoprime B Q) :
    ∃ u v : K[X], ((Q.natDegree = 0 ∧ u = 0) ∨ u.natDegree < Q.natDegree) ∧
      Q*v = h + B*u := by
  obtain ⟨a,b,hab⟩ := hc
  let u := (-a*h) % Q
  have hd : Q ∣ (-a*h)-u := (dvd_sub_iff_mod_eq hq (mod_mem_low hq _)).mpr rfl
  obtain ⟨z,hz⟩ := hd
  refine ⟨u, b*h-B*z, ?_, ?_⟩
  · by_cases h0 : Q.natDegree = 0
    · left
      refine ⟨h0,?_⟩
      by_contra hu
      have hh := mem_low_iff_degree_lt.mp (mod_mem_low hq (-a*h))
      change u.degree < _ at hh
      rw [degree_eq_natDegree hu,h0] at hh
      exact (show ¬ u.natDegree < 0 from Nat.not_lt_zero _) (by exact_mod_cast hh)
    · exact Or.inr (natDegree_mod_lt _ h0)
  · linear_combination h * hab + B * hz

structure Frame (n j k : ℕ) (h B Q u v : K[X]) : Prop where
  nonzero : h ≠ 0
  small : h.natDegree < n
  long : 101*n/200 < j
  top : j ≤ n
  half : 2*k ≤ n
  monB : B ∈ mon (n-j)
  monQ : Q ∈ mon k
  cop : IsCoprime B Q
  copH : IsCoprime (B*Q) h
  red : (Q.natDegree = 0 ∧ u = 0) ∨ u.natDegree < Q.natDegree
  rel : Q*v = h + B*u

structure Fit (A a : K[X]) (d : ℕ) : Prop where
  monic : A.Monic
  cop : IsCoprime a A
  bound : a.natDegree < A.natDegree + d

variable {n j k d : ℕ} {h B Q u v C Z A a W : K[X]}

theorem Frame.dpos (g : Frame n j k h B Q u v) : 0 < j-k := by
  have := Conjectures.Goldbach.TgfqtWindow n j k g.long g.half
  omega

theorem Frame.param (g : Frame n j k h B Q u v) :
    (∀ W ∈ mon (j-k), u + Q*W ∈ mon j ∧ v+B*W ∈ mon (n-k) ∧
      B*(u+Q*W)+h = Q*(v+B*W)) ∧
    (∀ C ∈ mon j, ∀ Z : K[X], B*C+h=Q*Z →
      ∃! W : K[X], W ∈ mon (j-k) ∧ C = u+Q*W ∧ Z = v+B*W) ∧
    IsCoprime u Q ∧ IsCoprime v B := by
  obtain ⟨bm,bd⟩ := mem_mon_iff.mp g.monB
  obtain ⟨qm,qd⟩ := mem_mon_iff.mp g.monQ
  have hd := g.dpos
  have hj := g.top
  have hr := g.small
  have he : Q ∣ B*u+h := ⟨v, by rw [g.rel, add_comm]⟩
  have ht := FqtPellet.parametrize B Q u v h j bm qm g.cop he g.red g.rel (by omega)
    (Or.inr (by omega))
  dsimp only at ht
  rw [qd, show B.natDegree + (j-k) = n-k by omega] at ht
  exact ⟨ht.1,ht.2.1,ht.2.2 g.copH⟩

theorem Frame.fits (g : Frame n j k h B Q u v) : Fit Q u (j-k) ∧ Fit B v (j-k) := by
  obtain ⟨bm,bd⟩ := mem_mon_iff.mp g.monB
  obtain ⟨qm,qd⟩ := mem_mon_iff.mp g.monQ
  have hd := g.dpos
  have hj := g.top
  have hr := g.small
  have hu : u.natDegree < j := by
    rcases g.red with ⟨_,rfl⟩|h
    · rw [natDegree_zero];omega
    · omega
  refine ⟨⟨qm,g.param.2.2.1,by omega⟩,bm,g.param.2.2.2,?_⟩
  by_cases h0 : v = 0
  · rw [h0,natDegree_zero];omega
  have hh := natDegree_add_le h (B*u)
  rw [← g.rel, natDegree_mul qm.ne_zero h0] at hh
  have hm : (B*u).natDegree ≤ B.natDegree + u.natDegree := natDegree_mul_le
  omega

theorem Fit.monic_value (hf : Fit A a d) (hw : W ∈ mon d) :
    a+A*W ∈ mon (A.natDegree+d) := by
  obtain ⟨wm,wd⟩ := mem_mon_iff.mp hw
  apply FqtPellet.shift_mon _ (Or.inr hf.bound)
  exact mem_mon_iff.mpr ⟨hf.monic.mul wm, by rw [natDegree_mul hf.monic.ne_zero wm.ne_zero,wd]⟩

theorem Fit.degree_D (hf : Fit A a d) {r : K[X]} (hr : r ∈ mon d) :
    (DerSigns.D A a r.derivative).natDegree ≤ d + 2*A.natDegree := by
  have hd := (mem_mon_iff.mp hr).2
  have hb := hf.bound
  have h₁ := natDegree_mul_le (p:=A^2) (q:=r.derivative)
  have h₂ := natDegree_mul_le (p:=A) (q:=a.derivative)
  have h₃ := natDegree_mul_le (p:=A.derivative) (q:=a)
  rw [natDegree_pow] at h₁
  have h₄ := natDegree_derivative_le r
  have h₅ := natDegree_derivative_le a
  have h₆ := natDegree_derivative_le A
  apply (natDegree_sub_le _ _).trans
  exact max_le ((natDegree_add_le _ _).trans (by omega)) (by omega)

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open FqtPellet
variable {A a D r s P W h : K[X]} {d : ℕ}

theorem mob_pellet (f : K[X]) : mob f = (FqtPellet.mu f : ℝ) := by
  rw [eq_mobZ]
  unfold mobZ FqtPellet.mu
  split_ifs <;> rfl

omit [Fintype K] [DecidableEq K] in
theorem derivative_rel (A a W : K[X]) :
    A * (a+A*W).derivative - A.derivative * (a+A*W) = DerSigns.D A a W.derivative := by
  rw [derivative_add, derivative_mul]
  unfold DerSigns.D
  ring

theorem Fit.zero (ho : Odd (Fintype.card K)) (hf : Fit A a d) (hW : W ∈ mon d)
    (hz : DerSigns.D A a W.derivative = 0) : mob (a+A*W) = 0 := by
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp (hf.monic_value hW)
  have hn : 1 ≤ (a+A*W).natDegree := by have hb := hf.bound;omega
  have h0 := FqtPellet.deriv_zero ho hm (hf.cop.add_mul_left_left W) hn
    ((derivative_rel A a W).trans hz)
  rw [mob_pellet,h0,Int.cast_zero]

def constantPart (A a r D : K[X]) (m : ℕ) : ℤ :=
  (-1)^m * quadraticChar K
    (((-1 : K) ^ (m*(m-1)/2 + m*D.natDegree) * D.leadingCoeff^m) /
       resultant (a+A*r) A) *
  (∏ P ∈ primes D, eta P (base A a P) ^ ord P D)

theorem constant_bound (ho : Odd (Fintype.card K)) (hd : D ≠ 0)
    (A a r : K[X]) (m : ℕ) : |(constantPart A a r D m : ℝ)| ≤ 1 := by
  have hl (x : K) : |(quadraticChar K x : ℝ)| ≤ 1 := chi_abs_le_one _
  unfold constantPart
  simp only [Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one,
    abs_mul, abs_prod, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply le_trans _ (show (1:ℝ)*1 ≤ 1 by norm_num)
  apply mul_le_mul (hl _) _ (prod_nonneg (fun _ _ => by positivity)) zero_le_one
  apply le_trans _ (prod_const_one (s := primes D)).le
  refine prod_le_prod₀ (by intros; positivity) fun P hp => ?_
  obtain ⟨hm,hi,_⟩ := (mem_primes_iff hd).mp hp
  rw [← eta_res ho hm hi]
  simpa only [one_pow] using pow_le_pow_left₀
    (abs_nonneg _) (hl (P.resultant (base A a P))) (ord P D)

def factors (D A : K[X]) (c : K[X] → K[X]) (x : K[X]) :=
  ∏ P ∈ avoid D A, factor P (c P) (ord P D) x

theorem Fit.prod (ho : Odd (Fintype.card K)) (hf : Fit A a d)
    (hr : r ∈ mon d) (hd : D ≠ 0) (he : D = DerSigns.D A a r.derivative)
    {c : K[X] → K[X]} (hc : good D A r a c) (hs : s ∈ low (width K d)) :
    mob (a + A*(r+s^ringChar K)) =
      (constantPart A a r D (A.natDegree+d) : ℝ) * factors D A c s := by
  obtain ⟨hw,hy⟩ := mem_sel.mp (fiber_mem hr hs)
  obtain ⟨hm,hm'⟩ := mem_mon_iff.mp (hf.monic_value hw)
  have hr' := (mem_mon_iff.mp (hf.monic_value hr)).2
  have ht := FqtPellet.deriv_nonzero (r:=r) (s:=s) ho hf.monic hf.cop
  dsimp only at ht
  rw [derivative_rel, hy, ← he, hm'] at ht
  have hEq := ht hm hr' hd c hc
  rw [mob_pellet,hEq]
  simp only [Int.cast_mul,Int.cast_prod,Int.cast_pow,constantPart,factors,factor]

theorem cp_iff {f : K[X]} (hh : h ≠ 0) :
    IsCoprime f h ↔ ∀ P ∈ primes h, ¬P ∣ f := by
  constructor
  · intro hc P hp hd
    obtain ⟨_,hi,he⟩ := (mem_primes_iff hh).mp hp
    exact hi.not_isUnit (hc.isUnit_of_dvd' hd he)
  · intro ha
    apply IsRelPrime.isCoprime
    intro g hgf hgh
    by_contra hgu
    obtain ⟨P,hm,hi,hp⟩ := exists_monic_irreducible_factor g hgu
    exact ha P ((mem_primes_iff hh).mpr ⟨hm,hi,hp.trans hgh⟩) (hp.trans hgf)

omit [Fintype K] [DecidableEq K] in
theorem square_cut (P x a : K[X]) :
    factor P a 2 x = if P ∣ x+a then 0 else 1 := by
  have he : Ideal.Quotient.mk (Ideal.span {P}) (x+a) = 0 ↔ P ∣ x+a :=
    AdjoinRoot.mk_eq_zero
  unfold factor FqtPellet.eta quadraticCharFun
  split_ifs <;> norm_num <;> grind

def atShift (P A a r c : K[X]) : Prop :=
  P ∣ A*c^ringChar K - (A*r+a)

omit [DecidableEq K] in
theorem atShift.zero {c : K[X]} (hi : Irreducible P) (ha : ¬ P ∣ A)
    (hc : atShift P A a r c) (x : K[X]) :
    P ∣ a+A*(r+x^ringChar K) ↔ P ∣ x+c := by
  have hp : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
  let : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let F := a+A*(r+x^ringChar K)
  have he : P ∣ A*(x+c)^ringChar K - F := by
    rw [add_pow_char]
    unfold F
    unfold atShift at hc
    convert hc using 1
    ring
  constructor
  · intro h
    change P ∣ F at h
    have h₁ : P ∣ A*(x+c)^ringChar K := by
      simpa only [sub_add_cancel] using dvd_add he h
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp h₁).resolve_left ha)
  · intro h
    have h₁ : P ∣ A*(x+c)^ringChar K := dvd_mul_of_dvd_right
      (dvd_pow h (CharP.char_is_prime K _).ne_zero) _
    change P ∣ F
    simpa only [sub_sub_cancel] using dvd_sub h₁ he

theorem combined_shift (hd : D ≠ 0) (hh : h ≠ 0) (hc : IsCoprime A h) (r a : K[X]) :
    ∃ c, good D A r a c ∧ ∀ P ∈ primes h, atShift P A a r (c P) := by
  obtain ⟨c,hc'⟩ := good_exists (mul_ne_zero hd hh) A r a
  refine ⟨c,?_,?_⟩
  · intro P hp
    obtain ⟨hs,ha⟩ := mem_sel.mp hp
    obtain ⟨hm,hi,hdiv⟩ := (mem_primes_iff hd).mp hs
    exact hc' P (mem_sel.mpr ⟨(mem_primes_iff (mul_ne_zero hd hh)).mpr
      ⟨hm,hi,dvd_mul_of_dvd_left hdiv _⟩,ha⟩)
  · intro P hp
    obtain ⟨hm,hi,hdiv⟩ := (mem_primes_iff hh).mp hp
    exact hc' P (mem_sel.mpr ⟨(mem_primes_iff (mul_ne_zero hd hh)).mpr
      ⟨hm,hi,dvd_mul_of_dvd_right hdiv _⟩,(cp_iff hh).mp hc P hp⟩)

def holes (h : K[X]) (c : K[X] → K[X]) (x : K[X]) : ℝ :=
  ∏ P ∈ primes h, factor P (c P) 2 x

theorem holes_eq (hh : h ≠ 0) (hc : IsCoprime A h) {c : K[X] → K[X]}
    (he : ∀ P ∈ primes h, atShift P A a r (c P)) (x : K[X]) :
    (if IsCoprime (a+A*(r+x^ringChar K)) h then (1:ℝ) else 0) = holes h c x := by
  let f := a+A*(r+x^ringChar K)
  have hp (P) (hP : P ∈ primes h) :
      factor P (c P) 2 x = if ¬P ∣ f then 1 else 0 := by
    obtain ⟨_,hi,_⟩ := (mem_primes_iff hh).mp hP
    have hf : P ∣ f ↔ P ∣ x+c P := (he P hP).zero hi ((cp_iff hh).mp hc P hP) x
    rw [square_cut]
    by_cases hz : P ∣ f
    · simp [hz,hf.mp hz]
    · simp [hz,mt hf.mpr hz]
  rw [holes, prod_congr rfl hp, prod_ite_zero, prod_const_one]
  simp only [cp_iff hh,f]

omit [DecidableEq K] in
theorem same_shift {Q B u v c b : K[X]} (hi : Irreducible P) (hQ : ¬P ∣ Q)
    (hB : ¬P ∣ B) (he : Q*v = h+B*u)
    (h₁ : atShift P Q u r c) (h₂ : atShift P B v r b) :
    P ∣ c-b ↔ P ∣ h := by
  let W := r + (-c)^ringChar K
  have hc : P ∣ u+Q*W := (h₁.zero hi hQ (-c)).mpr (by simp)
  have hb : P ∣ v+B*W ↔ P ∣ c-b := by
    rw [h₂.zero hi hB,neg_add_eq_sub,dvd_sub_comm]
  have eq : Q*(v+B*W) - B*(u+Q*W) = h := by linear_combination he
  have hu : P ∣ B*(u+Q*W) := dvd_mul_of_dvd_right hc _
  have hp : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hi
  rw [← hb, ← eq]
  constructor
  · intro hv
    exact dvd_sub (dvd_mul_of_dvd_right hv _) hu
  · intro hz
    have hh := dvd_add hz hu
    rw [sub_add_cancel] at hh
    exact (hp.dvd_mul.mp hh).resolve_left hQ

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open FqtPellet Shift
variable {n j k d : ℕ} {h B Q u v P r D D' a b : K[X]}

def activeSet (D Q h : K[X]) :=
  sel (primes D) (fun P => ¬P ∣ Q*h ∧ Odd (ord P D))

def allSet (D D' Q B h : K[X]) := avoid D Q ∪ avoid D' B ∪ primes h

def slot (S : Finset K[X]) (P : K[X]) := if P ∈ S then 1 else 0

def marks (D D' Q B h : K[X]) (P : K[X]) :=
  slot (avoid D Q) P + slot (avoid D' B) P + slot (primes h) P

def useExp (D Q P : K[X]) := if P ∈ avoid D Q then ord P D else 0

def signedAt (D D' Q B h : K[X]) (c b : K[X] → K[X]) (P x : K[X]) :=
  factor P (c P) (useExp D Q P + 2 * slot (primes h) P) x *
    factor P (b P) (useExp D' B P) x

theorem active_mem {P : K[X]} (hp : P ∈ activeSet D Q h) :
    P ∈ avoid D Q ∧ P ∉ primes h ∧ ¬P ∣ h ∧ Odd (ord P D) := by
  obtain ⟨hm,hh,ho⟩ := mem_sel.mp hp
  have ha : ¬ P ∣ h := fun hd => hh (dvd_mul_of_dvd_right hd Q)
  have hb : ¬ P ∣ Q := fun hd => hh (dvd_mul_of_dvd_left hd h)
  have hn : h ≠ 0 := fun hz => ha (by rw [hz]; exact dvd_zero _)
  exact ⟨mem_sel.mpr ⟨hm,hb⟩,fun ht => ha ((mem_primes_iff hn).mp ht).2.2,ha,ho⟩

theorem active_degree (hd : D ≠ 0) (Q h : K[X]) :
    (DerSigns.radP D (Q*h)).natDegree = wt (activeSet D Q h) := by
  change (∏ P ∈ activeSet D Q h, id P).natDegree = _
  exact natDegree_prod_of_monic _ _ fun P hp =>
    ((mem_primes_iff hd).mp (mem_sel.mp hp).1).1

theorem all_nice (hd : D ≠ 0) (hd' : D' ≠ 0) (hh : h ≠ 0) (Q B : K[X]) :
    nice (allSet D D' Q B h) := by
  intro P hp
  have hs {f : K[X]} (hf : f ≠ 0) (hm : P ∈ primes f) : P.Monic ∧ Irreducible P :=
    ⟨((mem_primes_iff hf).mp hm).1,((mem_primes_iff hf).mp hm).2.1⟩
  simp only [allSet,mem_union] at hp
  rcases hp with (h|h)|h
  · exact hs hd (mem_sel.mp h).1
  · exact hs hd' (mem_sel.mp h).1
  · exact hs hh h

omit [Fintype K] in
theorem slot_sum {S T : Finset K[X]} (h : T ⊆ S) :
    (∑ P ∈ S, P.natDegree * slot T P) = wt T := by
  simp only [slot,mul_ite,mul_one,mul_zero,sum_ite_mem,inter_eq_right.mpr h,wt]

theorem marks_degree (hd : D ≠ 0) (hd' : D' ≠ 0) (hh : h ≠ 0) (Q B : K[X]) :
    weighted (allSet D D' Q B h) (marks D D' Q B h) ≤
      D.natDegree + D'.natDegree + h.natDegree := by
  have hb {f : K[X]} (hf : f ≠ 0) (A : K[X]) : wt (avoid f A) ≤ f.natDegree :=
    (sum_le_sum_of_subset (show avoid f A ⊆ primes f from fun _ h => (mem_sel.mp h).1)).trans
      (FqtGauss.degree_sum_le hf)
  let S := allSet D D' Q B h
  have h₁ : avoid D Q ⊆ S := subset_union_left.trans subset_union_left
  have h₂ : avoid D' B ⊆ S := subset_union_right.trans subset_union_left
  have h₃ : primes h ⊆ S := subset_union_right
  simp only [weighted,marks,mul_add,sum_add_distrib]
  rw [slot_sum h₁,slot_sum h₂,slot_sum h₃]
  exact Nat.add_le_add (Nat.add_le_add (hb hd Q) (hb hd' B)) (FqtGauss.degree_sum_le hh)

theorem marks_pos {P : K[X]} (hp : P ∈ allSet D D' Q B h) :
    1 ≤ marks D D' Q B h P := by
  simp only [allSet,mem_union] at hp
  unfold marks slot
  split_ifs <;> first | omega | tauto

omit [Fintype K] [DecidableEq K] in
theorem classify (P a b : K[X]) (e f w : ℕ) (hw : place e + place f ≤ w) :
    ∃ s, Marked P w s (fun x => factor P a e x * factor P b f x) ∧
      (Odd e → (f ≠ 0 → ¬ P ∣ a-b) → s ≠ 0) := by
  by_cases hh : P ∣ a-b
  · refine ⟨grade (e+f) 0,⟨a,a,e+f,0,(fun _ h => (h rfl).elim),?_,rfl,?_⟩,?_⟩
    · unfold place at *
      split_ifs at * <;> omega
    · funext x
      rw [← factor_eq hh f x]
      simp [factor,pow_add]
    · intro he hf
      have hz : f = 0 := by by_contra h;exact hf h hh
      simp [grade,hz,he]
  · refine ⟨grade e f,⟨a,b,e,f,fun _ _ => hh,hw,rfl,rfl⟩,?_⟩
    intro he _
    simp only [grade,he,ite_true]
    split <;> decide

theorem slot_allow (D Q P : K[X]) : place (useExp D Q P) ≤ slot (avoid D Q) P := by
  unfold place useExp slot
  split_ifs <;> omega

theorem all_allow (D D' Q B h P : K[X]) :
    place (useExp D Q P + 2 * slot (primes h) P) + place (useExp D' B P) ≤
      marks D D' Q B h P := by
  have h₁ := slot_allow D Q P
  have h₂ := slot_allow D' B P
  unfold marks
  unfold place at *
  split_ifs at * <;> omega

theorem all_marked (hd : D ≠ 0) (he : Q*v = h+B*u)
    {c b : K[X] → K[X]} (hc : good D Q r u c) (hb : good D' B r v b) :
    ∃ s : K[X] → ℕ,
      (∀ P ∈ allSet D D' Q B h,
        Marked P (marks D D' Q B h P) (s P) (signedAt D D' Q B h c b P)) ∧
      ∀ P ∈ activeSet D Q h, s P ≠ 0 := by
  have ch (P : K[X]) := classify P (c P) (b P) _ _ _ (all_allow D D' Q B h P)
  choose s hs hact using ch
  refine ⟨s,fun P _ => hs P,?_⟩
  intro P hp
  obtain ⟨ha,hph,hn,ho⟩ := active_mem hp
  obtain ⟨hm,hQ⟩ := mem_sel.mp ha
  have hi := ((mem_primes_iff hd).mp hm).2.1
  apply hact P
  · simpa only [useExp,ite_eq_left ha,slot,ite_eq_right hph,mul_zero,add_zero] using ho
  intro hnz
  have hP : P ∈ avoid D' B := by
    by_contra hn
    exact hnz (by rw [useExp,ite_eq_right hn])
  exact mt (same_shift hi hQ (mem_sel.mp hP).2 he (hc P ha) (hb P hP)).mp hn

theorem all_prod (D D' Q B h : K[X]) (c b : K[X] → K[X]) (x : K[X]) :
    (∏ P ∈ allSet D D' Q B h, signedAt D D' Q B h c b P x) =
      factors D Q c x * holes h c x * factors D' B b x := by
  let S := allSet D D' Q B h
  have h₁ : avoid D Q ⊆ S := subset_union_left.trans subset_union_left
  have h₂ : avoid D' B ⊆ S := subset_union_right.trans subset_union_left
  have h₃ : primes h ⊆ S := subset_union_right
  have hp (P : K[X]) : signedAt D D' Q B h c b P x =
      (if P ∈ avoid D Q then factor P (c P) (ord P D) x else 1) *
      (if P ∈ primes h then factor P (c P) 2 x else 1) *
      (if P ∈ avoid D' B then factor P (b P) (ord P D') x else 1) := by
    simp only [signedAt,useExp,slot,factor,pow_add]
    split_ifs <;> simp
  simp_rw [hp]
  simp only [prod_mul_distrib,prod_ite_mem,inter_eq_right.mpr h₁,inter_eq_right.mpr h₂,
    inter_eq_right.mpr h₃,factors,holes,S]

theorem Frame.marks (g : Frame n j k h B Q u v)
    (hd : D ≠ 0) (hd' : D' ≠ 0) (h₁ : D.natDegree ≤ j-k+2*Q.natDegree)
    (h₂ : D'.natDegree ≤ j-k+2*B.natDegree) :
    weighted (allSet D D' Q B h) (marks D D' Q B h) < 3*n := by
  have hdQ := (mem_mon_iff.mp g.monQ).2
  have hdB := (mem_mon_iff.mp g.monB).2
  have hj := g.top
  have hh := g.small
  have hk := g.dpos
  exact (marks_degree hd hd' g.nonzero Q B).trans_lt (by omega)

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

open FqtPellet Shift
variable {n j k d : ℕ} {h B Q u v r D D' : K[X]}

def U (two : Bool) (B Q u v h W : K[X]) : ℝ :=
  if IsCoprime (u+Q*W) h then mob (u+Q*W) * (if two then mob (v+B*W) else 1) else 0

def secondD (two : Bool) (B v y : K[X]) := if two then DerSigns.D B v y else 1

def fiberTotal (d : ℕ) (f : K[X] → ℝ) (y : K[X]) :=
  ∑ W ∈ sel (mon d) (fun W => W.derivative = y), f W

theorem Frame.vanish (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    {y : K[X]} (hd : DerSigns.D Q u y = 0 ∨ secondD two B v y = 0) :
    fiberTotal (j-k) (U two B Q u v h) y = 0 := by
  apply sum_eq_zero
  intro W hw
  obtain ⟨hW,rfl⟩ := mem_sel.mp hw
  rw [U]
  rcases hd with h₁|h₂
  · simp [g.fits.1.zero ho hW h₁]
  · cases two with
    | false => simp [secondD] at h₂
    | true =>
      have he : DerSigns.D B v W.derivative = 0 := h₂
      simp [g.fits.2.zero ho hW he]

theorem Frame.deg_second (g : Frame n j k h B Q u v) (two : Bool) (hr : r ∈ mon (j-k)) :
    (secondD two B v r.derivative).natDegree ≤ j-k+2*B.natDegree := by
  cases two
  · simp [secondD]
  · exact g.fits.2.degree_D hr

theorem factors_one (B : K[X]) (b : K[X] → K[X]) (x : K[X]) : factors 1 B b x = 1 := by
  have he : avoid 1 B = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro P hp
    have hP := (mem_primes_iff one_ne_zero).mp (mem_sel.mp hp).1
    exact hP.2.1.not_isUnit (isUnit_of_dvd_one hP.2.2)
  rw [factors,he,prod_empty]

theorem Frame.second_part (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    (hr : r ∈ mon (j-k)) (hd' : D' ≠ 0) (he' : D' = secondD two B v r.derivative)
    {b : K[X] → K[X]} (hb : good D' B r v b) :
    ∃ β : ℝ, |β| ≤ 1 ∧ ∀ x ∈ low (width K (j-k)),
      (if two then mob (v + B*(r+x^ringChar K)) else 1) = β * factors D' B b x := by
  cases two
  · refine ⟨1,by norm_num,fun x _ => ?_⟩
    simp [he',secondD,factors_one]
  · refine ⟨_,constant_bound ho hd' B v r (B.natDegree+(j-k)),fun x hx => ?_⟩
    exact g.fits.2.prod ho hr hd' he' hb hx

theorem Frame.rep (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    (hr : r ∈ mon (j-k)) (hd : D ≠ 0) (he : D = DerSigns.D Q u r.derivative)
    (hd' : D' ≠ 0) (he' : D' = secondD two B v r.derivative) :
    ∃ (c b : K[X] → K[X]) (γ : ℝ), good D Q r u c ∧ good D' B r v b ∧ |γ| ≤ 1 ∧
      ∀ x ∈ low (width K (j-k)),
      U two B Q u v h (r+x^ringChar K) =
      γ * value (allSet D D' Q B h) (signedAt D D' Q B h c b) x := by
  have hq := (IsCoprime.mul_left_iff.mp g.copH).2
  obtain ⟨c,hc,hc'⟩ := combined_shift hd g.nonzero hq r u
  obtain ⟨b,hb⟩ := good_exists hd' B r v
  obtain ⟨β,hβ,hβ'⟩ := g.second_part ho two hr hd' he' hb
  let α : ℝ := (constantPart Q u r D (Q.natDegree+(j-k)) : ℝ)
  have hα : |α| ≤ 1 := constant_bound ho hd Q u r _
  refine ⟨c,b,α*β,hc,hb,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα).trans hβ
  intro x hx
  have hh := holes_eq g.nonzero hq hc' x
  have h₁ := g.fits.1.prod ho hr hd he hc hx
  have h₂ := hβ' x hx
  rw [U,value,all_prod,← hh,h₁,h₂]
  unfold α
  split <;> ring

theorem unnorm {f z : K[X] → ℝ} {α : ℝ} (hr : r ∈ mon d) (ha : |α| ≤ 1)
    (he : ∀ x ∈ low (width K d), f (r+x^ringChar K) = α*z x) :
    |fiberTotal d f r.derivative| ≤ (Fintype.card K : ℝ)^width K d * |avg (width K d) z| := by
  rw [fiberTotal,fiber_sum hr,sum_congr rfl he,← mul_sum,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) ha).trans
  let t := width K d
  let q := (Fintype.card K : ℝ)
  change |∑ x ∈ low t, z x| ≤ q^t * |q^(-(t:ℤ)) * ∑ x ∈ low t, z x|
  have hq : 0 < q := by unfold q; positivity
  rw [abs_mul, zpow_neg, zpow_natCast, abs_of_pos (by positivity : 0 < (q^t)⁻¹),
    mul_inv_cancel_left₀ (by positivity)]

theorem Frame.witness (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    (hr : r ∈ mon (j-k)) (hd : D ≠ 0) (he : D = DerSigns.D Q u r.derivative)
    (hd' : D' ≠ 0) (he' : D' = secondD two B v r.derivative) :
    let t := width K (j-k)
    let S := allSet D D' Q B h
    ∃ (s : K[X] → ℕ) (z : K[X] → K[X] → ℝ),
      Inputs t S (TgfqtLongProof.marks D D' Q B h) s z ∧
      |fiberTotal (j-k) (U two B Q u v h) r.derivative| ≤
      (Fintype.card K : ℝ)^t * (DerSigns.mass Q u h r.derivative + err t S z) := by
  intro t S
  obtain ⟨c,b,γ,hc,hb,hγ,hval⟩ := g.rep ho two hr hd he hd' he'
  obtain ⟨s,hs,hs'⟩ := all_marked hd g.rel hc hb
  have hn := all_nice hd hd' g.nonzero Q B
  let z := signedAt D D' Q B h c b
  have hm := g.marks hd hd' (he.symm ▸ g.fits.1.degree_D hr)
    (he'.symm ▸ g.deg_second two hr)
  have hw := tail_width (Conjectures.Goldbach.TgfqtWindow n j k g.long g.half)
    (CharP.char_is_prime K (ringChar K)).pos hm
  refine ⟨s,z,⟨hw.1,hn,fun _ hp => marks_pos hp,hs,hw.2⟩,?_⟩
  have ht : activeSet D Q h ⊆ S := fun _ hp =>
    mem_union_left _ (mem_union_left _ (active_mem hp).1)
  have hprod : |∏ P ∈ S, avg P.natDegree (z P)| ≤ DerSigns.mass Q u h r.derivative := by
    rw [DerSigns.mass, DerSigns.rad, ← he, active_degree hd]
    exact complete_bound ho hn hs ht hs'
  apply (unnorm hr hγ hval).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change |avg t (value S z)| ≤ _
  let a := avg t (value S z)
  let b' := ∏ P ∈ S, avg P.natDegree (z P)
  change |a| ≤ DerSigns.mass Q u h r.derivative + |a-b'|
  exact (show |a| ≤ |b'| + |a-b'| by
    simpa only [add_sub_cancel] using abs_add_le b' (a-b')).trans
      (add_le_add_left hprod _)

def fiberCap (h Q u y : K[X]) (d : ℕ) (ε E : ℝ) :=
  let x := (Fintype.card K : ℝ)
  x^(width K d) * (DerSigns.mass Q u h y + E*x^(-ε*(width K d:ℝ)))

theorem Frame.fiber_bound (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    {ε E : ℝ} (hE : 0 ≤ E) (hs : ShortBound K ε E)
    (hr : r ∈ mon (j-k)) (hd : DerSigns.D Q u r.derivative ≠ 0) :
    |fiberTotal (j-k) (U two B Q u v h) r.derivative| ≤
      fiberCap h Q u r.derivative (j-k) ε E := by
  by_cases he : secondD two B v r.derivative = 0
  · rw [g.vanish ho two (Or.inr he),abs_zero]
    unfold fiberCap DerSigns.mass
    dsimp only
    positivity
  obtain ⟨s,z,hi,hb⟩ := g.witness ho two hr hd rfl he rfl
  apply hb.trans
  exact mul_le_mul_of_nonneg_left (add_le_add_right (hs _ _ _ _ _ hi) _) (by positivity)

def cap (Q h : K[X]) (d : ℕ) (ε E : ℝ) :=
  let x := (Fintype.card K : ℝ)
  x^width K d * DerSigns.budget Q h d + E*x^((d:ℝ)-ε*(width K d:ℝ))

theorem Frame.accumulate (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    {ε E : ℝ} (hE : 0 ≤ E)
    (hf : ∀ r ∈ mon (j-k), DerSigns.D Q u r.derivative ≠ 0 →
        |fiberTotal (j-k) (U two B Q u v h) r.derivative| ≤
          fiberCap h Q u r.derivative (j-k) ε E) :
    |∑ W ∈ mon (j-k), U two B Q u v h W| ≤ cap Q h (j-k) ε E := by
  have hu : u = 0 ∨ u.natDegree < Q.natDegree := g.red.imp (fun h => h.2) id
  have hmass := DerSigns.mass_bound (j-k) (mem_mon_iff.mp g.monQ).1 g.nonzero hu
  apply FqtGauss.sum_fibers K _ _ _ _ ε (fun y => by unfold DerSigns.mass; positivity)
    hmass _ E hE
  · exact fun _ _ hz => g.vanish ho two (Or.inl hz)
  · intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    exact hf r hr

theorem Frame.sum_bound (ho : Odd (Fintype.card K)) (g : Frame n j k h B Q u v) (two : Bool)
    {ε E : ℝ} (hE : 0 ≤ E) (hs : ShortBound K ε E) :
    |∑ W ∈ mon (j-k), U two B Q u v h W| ≤ cap Q h (j-k) ε E :=
  g.accumulate ho two hE fun _ hr hd => g.fiber_bound ho two hE hs hr hd

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable {f L Q Z : K[X]} {n k : ℕ}

theorem halves (n : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ Icc 0 n, F i) =
      ∑ k ∈ Icc 0 (n/2), (F k + if 2*k < n then F (n-k) else 0) := by
  let p (l : ℕ) := 2*l ≤ n
  have hp : (Icc 0 n).filter p = Icc 0 (n/2) := by
    ext x
    simp only [mem_filter,mem_Icc,p]
    omega
  rw [← sum_filter_add_sum_filter_not (Icc 0 n) p F, hp, sum_add_distrib, ← sum_filter]
  congr 1
  symm
  apply sum_bij (fun k _ => n-k)
  · intro k hk
    simp only [mem_filter,mem_Icc,p] at *
    omega
  · intro k hk j hj he
    simp only [mem_filter,mem_Icc] at hk hj
    omega
  · intro l hl
    simp only [mem_filter,mem_Icc,p] at hl
    refine ⟨n-l,?_,by omega⟩
    simp only [mem_filter,mem_Icc]
    omega
  · intro k _
    rfl

theorem divisor_lift (hf : f ∈ mon n) (hL : L ∈ mon k) :
    (if L.Monic ∧ L ∣ f then mob L * (L.natDegree : ℝ) else 0) =
    ∑ R ∈ mon (n-k), if f = L*R then (k:ℝ) * mob L else 0 := by
  obtain ⟨hm,hd⟩ := mem_mon_iff.mp hf
  obtain ⟨lm,ld⟩ := mem_mon_iff.mp hL
  have hiff : L ∣ f ↔ ∃ R ∈ mon (n-k), f = L*R := by
    constructor
    · rintro ⟨R,he⟩
      have hrm : R.Monic := lm.of_mul_monic_left (he ▸ hm)
      have hrd := hd
      rw [he,natDegree_mul lm.ne_zero hrm.ne_zero] at hrd
      exact ⟨R,mem_mon_iff.mpr ⟨hrm,by omega⟩,he⟩
    · rintro ⟨R,_,he⟩
      exact ⟨R,he⟩
  rw [sum_ite_zero _ (fun R => f = L*R)
    (fun i _ j _ hi hj => mul_left_cancel₀ lm.ne_zero (hi.symm.trans hj))]
  simp only [lm, true_and, ld, ← hiff, mul_comm (mob L)]

def divisorTerm (f : K[X]) (n k : ℕ) :=
  ∑ Q ∈ mon k, ∑ Z ∈ mon (n-k), if f = Q*Z then (k:ℝ) * mob Q else 0

theorem expansion (hf : f ∈ mon n) :
    mang f = -(∑ k ∈ Icc 0 n, divisorTerm f n k) := by
  have hm := (mem_mon_iff.mp hf).1
  let S := (Icc 0 n).biUnion (mon (F:=K))
  have hd : (↑(Icc 0 n) : Set ℕ).PairwiseDisjoint (mon (F:=K)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro P hi hj
    exact hij ((mem_mon_iff.mp hi).2.symm.trans (mem_mon_iff.mp hj).2)
  let z (L : K[X]) := if L.Monic ∧ L ∣ f then mob L * (L.natDegree:ℝ) else 0
  have he : mang f = -(∑ᶠ L, z L) := by
    convert Conjectures.Goldbach.TgfqtMobius K f hm using 1
    · unfold mang
      congr!
    · unfold z mob
      congr!
  have hs : Function.support z ⊆ S := by
    intro L hL
    by_cases hp : L.Monic ∧ L ∣ f
    · have hdeg := natDegree_le_of_dvd hp.2 hm.ne_zero
      rw [(mem_mon_iff.mp hf).2] at hdeg
      exact mem_biUnion.mpr ⟨L.natDegree,mem_Icc.mpr ⟨Nat.zero_le _,hdeg⟩,
        mem_mon_iff.mpr ⟨hp.1,rfl⟩⟩
    · exact (hL (ite_eq_right hp)).elim
  rw [he,finsum_eq_sum_of_support_subset _ hs]
  unfold S
  rw [sum_biUnion hd]
  exact congrArg Neg.neg (sum_congr rfl fun k _ => sum_congr rfl fun L hL => divisor_lift hf hL)

def weight (n k : ℕ) (Q Z : K[X]) : ℝ :=
  (k : ℝ) * mob Q + if 2*k < n then ((n-k:ℕ):ℝ) * mob Z else 0

theorem div_pair (f : K[X]) (hk : k ≤ n/2) :
    (divisorTerm f n k + if 2*k < n then divisorTerm f n (n-k) else 0) =
    ∑ Q ∈ mon k, ∑ Z ∈ mon (n-k), if f = Q*Z then weight n k Q Z else 0 := by
  have hkn : n - (n-k) = k := by omega
  by_cases h : 2*k < n
  · rw [ite_eq_left h]
    unfold divisorTerm
    rw [hkn, sum_comm (s:=mon (n-k)), ← sum_add_distrib]
    refine sum_congr rfl fun Q _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun Z _ => ?_
    rw [mul_comm Z Q]
    by_cases he : f = Q*Z <;> simp [weight,h,he]
  · simp [h,weight,divisorTerm]

theorem mang_pairs (hf : f ∈ mon n) :
    mang f = -(∑ k ∈ Icc 0 (n/2), ∑ Q ∈ mon k, ∑ Z ∈ mon (n-k),
      if f = Q*Z then weight n k Q Z else 0) := by
  rw [expansion hf, halves]
  exact congrArg Neg.neg (sum_congr rfl fun _ hk => div_pair f (mem_Icc.mp hk).2)

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable {n j k : ℕ} {B Q h u v : K[X]}

def cell (n j k : ℕ) (h B Q : K[X]) : ℝ :=
  ∑ C ∈ units j h, ∑ Z ∈ mon (n-k), if B*C+h = Q*Z then mob C * weight n k Q Z else 0

theorem term_cells (hj : j ≤ n) (hh : h.natDegree < n) :
    term n h j =
      -((j:ℝ) * ∑ k ∈ Icc 0 (n/2), ∑ B ∈ units (n-j) h, ∑ Q ∈ mon k, cell n j k h B Q) := by
  let G (C B : K[X]) (k : ℕ) (Q Z : K[X]) :=
    if B*C+h = Q*Z then mob C * weight n k Q Z else 0
  have hc (C) (hC : C ∈ units j h) (B) (hB : B ∈ units (n-j) h) :
      mob C * mang (h+C*B) =
      -(∑ k ∈ Icc 0 (n/2), ∑ Q ∈ mon k, ∑ Z ∈ mon (n-k), G C B k Q Z) := by
    have hf := mon_add_prod hh hj (mem_sel.mp hC).1 (mem_sel.mp hB).1
    rw [mang_pairs hf,mul_neg,add_comm h,mul_comm C B]
    simp only [G,mul_sum,mul_ite,mul_zero]
  rw [term_units,← mul_neg]
  congr 1
  simp only [mul_sum]
  rw [sum_congr rfl (fun C hC => sum_congr rfl (fun B hB => hc C hC B hB))]
  simp only [sum_neg_distrib]
  congr 1
  rw [sum_comm (s:=units j h)]
  have hB (B : K[X]) :
      (∑ C ∈ units j h, ∑ i ∈ Icc 0 (n/2), ∑ Q ∈ mon i, ∑ Z ∈ mon (n-i), G C B i Q Z) =
      ∑ i ∈ Icc 0 (n/2), ∑ Q ∈ mon i, cell n j i h B Q := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  simp_rw [hB]
  exact sum_comm

theorem cell_zero (hb : B ∈ units (n-j) h)
    (hbad : ¬ (IsCoprime B Q ∧ IsCoprime (B*Q) h)) : cell n j k h B Q = 0 := by
  refine sum_eq_zero fun C hC => sum_eq_zero fun Z _ => ite_eq_right ?_
  intro he
  exact hbad (cp_needed (mem_units.mp hb).2 (mem_units.mp hC).2 he)

theorem Frame.change_sum (g : Frame n j k h B Q u v) (f : K[X] → K[X] → ℝ) :
    (∑ C ∈ units j h, ∑ Z ∈ mon (n-k), if B*C+h = Q*Z then f C Z else 0) =
    ∑ W ∈ mon (j-k), if IsCoprime (u+Q*W) h then f (u+Q*W) (v+B*W) else 0 := by
  let X := (units j h ×ˢ mon (n-k)).filter (fun p => B*p.1+h = Q*p.2)
  have he : (∑ p ∈ X, f p.1 p.2) =
      ∑ C ∈ units j h, ∑ Z ∈ mon (n-k), if B*C+h = Q*Z then f C Z else 0 := by
    unfold X
    rw [sum_filter, sum_product]
  rw [← he,← sum_filter]
  symm
  apply sum_bij (fun W _ => (u+Q*W,v+B*W))
  · intro W hw
    obtain ⟨hW,hc⟩ := mem_filter.mp hw
    obtain ⟨hc',hz,he⟩ := g.param.1 W hW
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_sel.mpr ⟨hc',hc⟩,hz⟩,he⟩
  · intro W _ Y _ he
    exact mul_left_cancel₀ (mem_mon_iff.mp g.monQ).1.ne_zero
      (add_left_cancel (congrArg Prod.fst he))
  · rintro ⟨C,Z⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    have hc := mem_sel.mp (mem_product.mp hp).1
    obtain ⟨W,⟨hW,hc',hz⟩,_⟩ := g.param.2.1 C hc.1 Z he
    refine ⟨W,mem_filter.mpr ⟨hW,?_⟩,Prod.ext hc'.symm hz.symm⟩
    rw [← hc']
    exact hc.2
  · intros; rfl

theorem Frame.cell_eq (g : Frame n j k h B Q u v) :
    cell n j k h B Q =
    (k:ℝ) * mob Q * (∑ W ∈ mon (j-k), U false B Q u v h W) +
    (if 2*k < n then ((n-k:ℕ):ℝ) else 0) * ∑ W ∈ mon (j-k), U true B Q u v h W := by
  rw [cell, g.change_sum (fun C Z => mob C * weight n k Q Z),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun W _ => ?_
  by_cases hl : 2*k < n <;> by_cases hc : IsCoprime (u+Q*W) h <;>
    simp [U,weight,hc,hl] <;> ring

end TgfqtLongProof
end

noncomputable section
open Finset Polynomial FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical
namespace TgfqtLongProof

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

variable {n j k d : ℕ} {B Q h u v : K[X]} {ε E : ℝ}

def ByPair (K : Type) [Field K] [Fintype K] [DecidableEq K] (ε E : ℝ) : Prop :=
  ∀ {n j k : ℕ} {h B Q u v : K[X]}, Frame n j k h B Q u v → ∀ two,
    |∑ W ∈ mon (j-k), U two B Q u v h W| ≤ cap Q h (j-k) ε E

def coef (K : Type) [Fintype K] : ℝ :=
  ((Fintype.card K:ℝ)-1) * Fintype.card K

omit [DecidableEq K] in
theorem coef_pos (K : Type) [Field K] [Fintype K] : 0 < coef K := by
  have hx : (1:ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  exact mul_pos (sub_pos.mpr hx) (by positivity)

def upper (n d : ℕ) (Q h : K[X]) (ε E : ℝ) : ℝ :=
  let x := (Fintype.card K : ℝ)
  coef K * (2*(n:ℝ)+1) * DerSigns.loss Q h * x^((d:ℝ)/2 + (width K d:ℝ)) +
    E*x^((d:ℝ)-ε*(width K d:ℝ))

theorem upper_nn (hE : 0 ≤ E) : 0 ≤ upper n d Q h ε E := by
  have := coef_pos K
  unfold upper DerSigns.loss
  dsimp only
  positivity

theorem cap_le (hd : Q.natDegree+d ≤ n) : cap Q h d ε E ≤ upper n d Q h ε E := by
  let x := (Fintype.card K:ℝ)
  have hx : 1 < x := by unfold x;exact_mod_cast Fintype.one_lt_card
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hco := coef_pos K
  have hl : 0 ≤ DerSigns.loss Q h := by unfold DerSigns.loss; positivity
  have hd' : (Q.natDegree:ℝ)+(d:ℝ) ≤ n := by exact_mod_cast hd
  unfold cap upper
  dsimp only
  apply add_le_add_left
  calc
    _ = coef K * (2*((Q.natDegree:ℝ)+d)+1) * DerSigns.loss Q h *
        x^((d:ℝ)/2 + (width K d:ℝ)) := by
      unfold DerSigns.budget coef
      dsimp only
      rw [Real.rpow_add hx0, Real.rpow_natCast]
      unfold x
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hco.le) hl) (by positivity)

theorem Frame.cell_bound (g : Frame n j k h B Q u v) (hs : ByPair K ε E) :
    |cell n j k h B Q| ≤ (n:ℝ) * upper n (j-k) Q h ε E := by
  have hk := g.half
  have h0 := g.dpos
  have hn := g.top
  have hq := (mem_mon_iff.mp g.monQ).2
  have hb (two : Bool) := (hs g two).trans
    (cap_le (n:=n) (by omega))
  have h1 : |(k:ℝ) * mob Q| ≤ k := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (by positivity) (abs_mob_le Q)
  have h2 : |(if 2*k < n then ((n-k:ℕ):ℝ) else 0)| ≤ (n:ℝ)-k := by
    rw [← Nat.cast_sub (by omega)]
    split <;> simp
  rw [g.cell_eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (if 2*k < n then ((n-k:ℕ):ℝ) else 0)]
  apply (add_le_add (mul_le_mul h1 (hb false) (abs_nonneg _) (by positivity))
    (mul_le_mul h2 (hb true) (abs_nonneg _) ((abs_nonneg _).trans h2))).trans
  exact le_of_eq (by ring)

theorem term_bound (hE : 0 ≤ E) (hs : ByPair K ε E) (hn : h ≠ 0) (hh : h.natDegree < n)
    (hj : j ∈ Icc (101*n/200+1) n) :
    |term n h j| ≤ ∑ k ∈ Icc 0 (n/2), ∑ _B ∈ mon (F:=K) (n-j),
      ∑ Q ∈ mon k, (j:ℝ)*n*upper n (j-k) Q h ε E := by
  obtain ⟨hl,ht⟩ := mem_Icc.mp hj
  rw [term_cells ht hh,abs_neg,abs_mul,Nat.abs_cast]
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ j)).trans
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := (mem_Icc.mp hk).2
  have hb : units (n-j) h ⊆ mon (n-j) := fun _ hx => (mem_sel.mp hx).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hb (fun B _ _ =>
    sum_nonneg fun Q _ => mul_nonneg (by positivity) (upper_nn hE)))
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ j)).trans
  rw [mul_sum]
  refine sum_le_sum fun B hB => ?_
  apply (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ j)).trans
  rw [mul_sum]
  refine sum_le_sum fun Q hQ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  by_cases hc : IsCoprime B Q ∧ IsCoprime (B*Q) h
  · obtain ⟨u,v,hu,hv⟩ := choose_uv (h:=h) (mem_mon_iff.mp hQ).1 hc.1
    have g : Frame n j k h B Q u v := ⟨hn,hh,hl,ht,by omega,hb hB,hQ,hc.1,hc.2,hu,hv⟩
    exact g.cell_bound hs
  rw [cell_zero hB hc,abs_zero]
  exact mul_nonneg (by positivity) (upper_nn hE)

def GoalField (K : Type) [Field K] [Fintype K] [DecidableEq K] : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (h : K[X]), h ≠ 0 → h.natDegree < n →
    |∑ j ∈ Ioc (101*n/200) n, term n h j| ≤ C*(n:ℝ)^4*(Fintype.card K:ℝ)^((1-c)*n)

theorem combine (hp : 3 ≤ ringChar K) (he : 0 < ε) (hE : 0 < E) (hs : ByPair K ε E) :
    GoalField K := by
  obtain ⟨c,C,hc,hC,hb⟩ := FqtDerivativeTail.long_sum_bound (mon (F:=K)) (Fintype.card K)
    (ringChar K) (fun Q h => (primes (Q*h)).card+(primes Q).card)
    (fun n h => h ≠ 0 ∧ h.natDegree < n) Fintype.one_lt_card hp
    ((2*(Fintype.card K)^5000:ℕ):ℝ) card_mon FqtGauss.hlo ε (coef K) E he (coef_pos K) hE
  refine ⟨c,C,hc,hC,?_⟩
  intro n h hn hh
  rw [long_Ioc]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (fun _ hj => term_bound hE.le hs hn hh hj)).trans
    (hb n (by omega) h ⟨hn,hh⟩)

theorem from_short (ho : Odd (Fintype.card K)) (hp : 3 ≤ ringChar K)
    (hx : ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ShortBound K ε E) : GoalField K := by
  obtain ⟨ε,E,he,hE,hs⟩ := hx
  apply combine hp he hE
  intro n j k h B Q u v g two
  exact g.sum_bound ho two hE.le hs

end TgfqtLongProof
end

section

namespace TgfqtLongProof
open scoped Classical

def ShortInput : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] (p : ℕ) [CharP K p], p.Prime → Odd p →
    (600 * Real.exp 1 * p : ℝ)^2 < Fintype.card K →
    ∃ ε E : ℝ, 0 < ε ∧ 0 < E ∧ ShortBound K ε E

theorem link (h : ShortInput) : (by
  classical
  exact
    ∀ (K : Type) [Field K] [Fintype K],
    let q : ℝ := Fintype.card K
    let M := fun (n : ℕ) (f : Polynomial K) => f.Monic ∧ f.natDegree = n
    let L := fun (f : Polynomial K) => ∑ᶠ P : Polynomial K, if P.Monic ∧ Irreducible P ∧ ∃ a : ℕ, 0 < a ∧ f = P ^ a then (P.natDegree : ℝ) else 0
    let mu := fun (f : Polynomial K) => if Squarefree f then (-1 : ℝ) ^ Set.ncard {P : Polynomial K | P.Monic ∧ Irreducible P ∧ P ∣ f} else 0
    let term := fun (n : ℕ) (h : Polynomial K) (j : ℕ) =>
      (j : ℝ) * ∑ᶠ C : Polynomial K, if M j C ∧ IsCoprime C h then
        mu C * (∑ᶠ b : Polynomial K, if M (n-j) b ∧ IsCoprime b h then L (h+C*b) else 0)
      else 0
    ∀ (p : ℕ) [CharP K p], p.Prime → Odd p → (600 * Real.exp 1 * p : ℝ) ^ 2 < q →
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧
    ∀ (n : ℕ) (h : Polynomial K), h ≠ 0 → h.natDegree < n →
    |∑ j ∈ Finset.Ioc (101*n/200) n, term n h j| ≤ B * (n:ℝ)^4 * q ^ ((1-c) * n)) := by
  classical
  intro K f t q M L mu term p ch hp ho hq
  have hcard : Odd (Fintype.card K) := by
    obtain ⟨e,_,he⟩ := FiniteField.card K p
    rw [he]
    exact ho.pow
  have hp3 : 3 ≤ ringChar K := by
    rw [ringChar.eq K p]
    have h2 := hp.two_le
    obtain ⟨i,hi⟩ := ho
    omega
  exact from_short hcard hp3 (h K p hp ho hq)

end TgfqtLongProof

end
