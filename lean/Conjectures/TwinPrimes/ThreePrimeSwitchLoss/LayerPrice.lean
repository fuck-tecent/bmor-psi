import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveLayer
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveBoundary

section PartSieveLayerPrice

open Finset Real BuchstabSwitching
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def start (X : ℕ) (ρ L : ℝ) : ℝ := (X:ℝ)^((1-ρ)*L)

def upperAt (X : ℕ) (ρ L : ℝ) (A : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  WPlus g (start X ρ L / (A:ℝ)) P

def lowerAt (X : ℕ) (ρ L : ℝ) (A : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  WMinus g (start X ρ L / (A:ℝ)) P

def branch (X : ℕ) (ρ L : ℝ) (A p : ℕ) (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  if guardPass A p (some (level X ρ L)) then
    lowerAt X ρ L (A*p) g (P.filter (· < p)) else 0

/-- Signed gain from raising the fourth level alone. The third-level
guard is applied outside this sum. -/
def rebate (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut A : ℕ) (x y z : ℝ)
    (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ s ∈ P.filter (cut ≤ ·), g s *
    (upperAt X ρ (C.third x y z) (A*s) g (P.filter (· < s)) -
     upperAt X ρ (C.fourth x y z (rep N X ρ s)) (A*s) g (P.filter (· < s)))

def discount (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut A r : ℕ) (x y : ℝ)
    (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  let z := rep N X ρ r
  if guardPass A r (some (level X ρ (C.third x y z))) then
    C.rebate N X ρ cut (A*r) x y z g (P.filter (· < r)) else 0

/-- Change of the active upper weight after fixing the first two primes. -/
def charge (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut A : ℕ) (x y : ℝ)
    (g : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  (upperAt X ρ (4/7) A g (P.filter (· < cut)) -
   upperAt X ρ (5/8) A g (P.filter (· < cut))) +
  ∑ r ∈ P.filter (cut ≤ ·), g r *
    (branch X ρ (5/8) A r g P -
     branch X ρ (C.third x y (rep N X ρ r)) A r g P -
     C.discount N X ρ cut A r x y g P)

def price (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ) (g : ℕ → ℝ)
    (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => guardPass 1 p (some (level X ρ (5/8)))), g p *
    ∑ q ∈ P.filter (· < p), g q *
      C.charge N X ρ cut (p*q) (rep N X ρ p) (rep N X ρ q) g (P.filter (· < q))

theorem guard_real {A : ℕ} (hA : 0 < A) (p X : ℕ) (ρ L : ℝ) :
    guardPass A p (some (level X ρ L)) ↔ (p:ℝ)^3 < start X ρ L / (A:ℝ) := by
  rw [guardPass_some,level,Nat.lt_ceil,lt_div_iff₀ (Nat.cast_pos.mpr hA),Nat.cast_mul,
    Nat.cast_pow,mul_comm]
  exact Iff.rfl

theorem upperAt_split (X : ℕ) (ρ L : ℝ) (cut : ℕ) {A : ℕ} (hA : 0 < A)
    (g : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p) :
    upperAt X ρ L A g P = upperAt X ρ L A g (P.filter (· < cut)) -
      ∑ p ∈ P.filter (cut ≤ ·), g p * branch X ρ L A p g P := by
  rw [upperAt,WPlus_cut g _ P cut hP]
  simp only [branch,guard_real hA,upperAt,lowerAt,Nat.cast_mul,div_mul_eq_div_div]

theorem lowerAt_split (X : ℕ) (ρ L : ℝ) (cut A : ℕ)
    (g : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p) :
    lowerAt X ρ L A g P = lowerAt X ρ L A g (P.filter (· < cut)) -
      ∑ p ∈ P.filter (cut ≤ ·), g p * upperAt X ρ L (A*p) g (P.filter (· < p)) := by
  rw [lowerAt,WMinus_cut g _ P cut hP]
  simp only [upperAt,lowerAt,Nat.cast_mul,div_mul_eq_div_div]

private theorem base_upper (X : ℕ) (ρ L : ℝ) {A : ℕ} (hA : 0 < A)
    (g : ℕ → ℝ) (P : Finset ℕ) :
    SieveTree.base true g ((level X ρ L:ℝ)/A) P = upperAt X ρ L A g P :=
  rosser_base_ceil true (start X ρ L) hA P g

private theorem base_lower (X : ℕ) (ρ L : ℝ) {A : ℕ} (hA : 0 < A)
    (g : ℕ → ℝ) (P : Finset ℕ) :
    SieveTree.base false g ((level X ρ L:ℝ)/A) P = lowerAt X ρ L A g P :=
  rosser_base_ceil false (start X ρ L) hA P g

theorem afterThree_value (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ)
    (x y z : ℝ) {A : ℕ} (hA : 0 < A) (g : ℕ → ℝ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 1 ≤ p) :
    ((C.afterThree N X ρ cut x y z).toTree A false).eval false g P =
      lowerAt X ρ (C.third x y z) A g P + C.rebate N X ρ cut A x y z g P := by
  rw [afterThree,SieveRecipe.toTree,SieveTree.eval,base_lower _ _ _ hA,
    lowerAt_split _ _ _ cut _ _ hP,rebate]
  simp only [Bool.not_false,SieveRecipe.gate,Bool.false_eq_true,↓reduceIte,guardPass_none,
    SieveRecipe.toTree,SieveTree.eval,mul_sub,sum_sub_distrib]
  rw [sub_add_sub_cancel]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  rw [base_upper _ _ _ (Nat.mul_pos hA (hP _ (mem_filter.mp hs).1))]
  rfl

theorem afterTwo_value (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ)
    (x y : ℝ) {A : ℕ} (hA : 0 < A) (g : ℕ → ℝ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 1 ≤ p) :
    ((C.afterTwo N X ρ cut x y).toTree A true).eval true g P =
      upperAt X ρ (5/8) A g P + C.charge N X ρ cut A x y g P := by
  rw [afterTwo,SieveRecipe.toTree,SieveTree.eval,base_upper _ _ _ hA,
    upperAt_split _ _ _ cut hA _ hP,charge]
  suffices hh : (∑ p ∈ P.filter (cut ≤ ·), g p *
      (if guardPass A p (some (level X ρ (C.third x y (tick (key N X ρ p))))) then
        (C.afterThree N X ρ cut x y (tick (key N X ρ p))).toTree (A*p) false else
          SieveTree.endBranch).eval false g (P.filter (· < p))) =
      ∑ p ∈ P.filter (cut ≤ ·), g p *
       (branch X ρ (C.third x y (rep N X ρ p)) A p g P + C.discount N X ρ cut A p x y g P) by
    simp only [Bool.not_true,SieveRecipe.gate,↓reduceIte]
    rw [hh]
    simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
    ring
  refine sum_congr rfl fun p hp => ?_
  simp only [branch,discount,rep]
  by_cases he : guardPass A p (some (level X ρ (C.third x y (tick (key N X ρ p)))))
  · simp only [he,↓reduceIte]
    exact congrArg (g p * ·) (C.afterThree_value (P:=P.filter (· < p))
      N X ρ cut x y (tick (key N X ρ p)) (Nat.mul_pos hA
      (hP p (mem_filter.mp hp).1)) g (fun q hq => hP q (mem_filter.mp hq).1))
  · simp [SieveTree.eval,he]
private theorem clip_twice {P : Finset ℕ} {p q : ℕ} (h : q ∈ P.filter (· < p)) :
    (P.filter (· < p)).filter (· < q) = P.filter (· < q) := by
  ext n
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun hn => ⟨⟨hn.1,hn.2.trans (mem_filter.mp h).2⟩,hn.2⟩⟩

private theorem clip_below_zero (P : Finset ℕ) : P.filter (· < 0) = ∅ :=
  filter_false_of_mem fun _ _ => Nat.not_lt_zero _

private theorem clip_above_zero (P : Finset ℕ) : P.filter (0 ≤ ·) = P :=
  filter_true_of_mem fun _ _ => Nat.zero_le _

private theorem upper_empty (g : ℕ → ℝ) (D : ℝ) : WPlus g D ∅ = 1 := by
  simp [WPlus,sum_filter,DPlus_empty]

private theorem lower_empty (g : ℕ → ℝ) (D : ℝ) : WMinus g D ∅ = 1 := by
  simp [WMinus,sum_filter,DMinus_empty]

theorem afterOne_value (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ)
    (x : ℝ) {A : ℕ} (hA : 0 < A) (g : ℕ → ℝ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 1 ≤ p) :
    ((C.afterOne N X ρ cut x).toTree A false).eval false g P =
      lowerAt X ρ (5/8) A g P -
      ∑ q ∈ P, g q * C.charge N X ρ cut (A*q) x (rep N X ρ q) g (P.filter (· < q)) := by
  rw [afterOne,SieveRecipe.toTree,SieveTree.eval,lowerAt_split _ _ _ 0 _ _ hP,
    clip_below_zero,clip_above_zero]
  have he : lowerAt X ρ (5/8) A g ∅ = 1 := lower_empty g _
  simp only [Bool.not_false,SieveRecipe.gate,Bool.false_eq_true,↓reduceIte,guardPass_none,
    SieveTree.base,lower_empty,he,sub_sub,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  rw [C.afterTwo_value (P:=P.filter (· < q)) _ _ _ _ _ _ (Nat.mul_pos hA (hP q hq)) _
    (fun n hn => hP n (mem_filter.mp hn).1),mul_add]
  rfl

/-- Exact telescoping identity. The first two layers are unchanged.
The only remaining terms are the small-prime seed, the signed third-level
loss and the signed fourth-level discount. -/
theorem recipe_value (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ)
    (g : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p) :
    ((C.recipe N X ρ cut).toTree 1 true).eval true g P =
      WPlus g (start X ρ (5/8)) P + C.price N X ρ cut g P := by
  have he : WPlus g (start X ρ (5/8)) P = upperAt X ρ (5/8) 1 g P := by simp [upperAt]
  rw [recipe,SieveRecipe.toTree,SieveTree.eval,he,upperAt_split _ _ _ 0 Nat.one_pos _ hP,
    clip_below_zero,clip_above_zero,price,sum_filter]
  have he' : upperAt X ρ (5/8) 1 g ∅ = 1 := upper_empty g _
  have hr (x y z : ℝ) : x-y+z=x-(y-z) := by ring
  simp only [Bool.not_true,SieveRecipe.gate,↓reduceIte,SieveTree.base,upper_empty,he',
    hr,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  simp only [branch,one_mul]
  by_cases h : guardPass 1 p (some (level X ρ (5/8)))
  · simp only [h,↓reduceIte]
    rw [C.afterOne_value (P:=P.filter (· < p)) _ _ _ _ _ (hP p hp) _ (fun n hn => hP n (mem_filter.mp hn).1),
      mul_sub]
    apply congrArg (fun y => g p * lowerAt X ρ (5/8) p g (P.filter (· < p)) - g p * y)
    refine sum_congr rfl fun q hq => ?_
    rw [clip_twice hq]
    rfl
  · simp [h,SieveTree.eval]

end

end Tri.LayerPolicy

end PartSieveLayerPrice

section PartSieveLayerSeedPrice

open Finset Real BuchstabSwitching
open scoped Classical

namespace Tri.LayerPolicy
noncomputable section

def below (P : Finset ℕ) (d : ℕ) : Finset ℕ := P.filter (· < d)
def above (P : Finset ℕ) (d : ℕ) : Finset ℕ := P.filter (d ≤ ·)

/-- Group the small-prime terms before taking the limit in the presieve.
Every remaining sum now runs over a fixed positive-power interval. -/
def grouped (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ) (g : ℕ → ℝ)
    (P : Finset ℕ) : ℝ :=
  let B := below P cut
  let R := above P cut
  (upperAt X ρ (4/7) 1 g B - upperAt X ρ (5/8) 1 g B) +
    ∑ p ∈ R, g p *
      (lowerAt X ρ (5/8) p g B - lowerAt X ρ (4/7) p g B +
        ∑ q ∈ below R p, g q *
          C.charge N X ρ cut (p*q) (rep N X ρ p) (rep N X ρ q) g (below P q))

theorem sum_below_above (P : Finset ℕ) (cut : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ P, f p = (∑ p ∈ below P cut, f p) + ∑ p ∈ above P cut, f p := by
  simpa only [below,above,not_lt] using (sum_filter_add_sum_filter_not P (· < cut) f).symm

theorem below_below {P : Finset ℕ} {p q : ℕ} (h : q ≤ p) :
    below (below P p) q = below P q := by
  ext n
  simp only [below,mem_filter]
  exact ⟨fun hn => ⟨hn.1.1,hn.2⟩,fun hn => ⟨⟨hn.1,hn.2.trans_le h⟩,hn.2⟩⟩

theorem below_below' {P : Finset ℕ} {p q : ℕ} (h : p ≤ q) :
    below (below P p) q = below P p := by
  exact filter_true_of_mem fun _ hn => (mem_filter.mp hn).2.trans_le h

theorem above_below (P : Finset ℕ) (p cut : ℕ) :
    above (below P p) cut = below (above P cut) p := by
  ext n
  simp only [above,below,mem_filter,and_right_comm]

private theorem charge_small (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut A : ℕ)
    (x y : ℝ) (g : ℕ → ℝ) (P : Finset ℕ) {q : ℕ} (hq : q ≤ cut) :
    C.charge N X ρ cut A x y g (below P q) =
      upperAt X ρ (4/7) A g (below P q) - upperAt X ρ (5/8) A g (below P q) := by
  have he : (below P q).filter (cut ≤ ·) = ∅ :=
    filter_false_of_mem fun p hp => ((mem_filter.mp hp).2.trans_le hq).not_ge
  rw [charge,he,sum_empty,add_zero]
  exact congrArg (fun S => upperAt X ρ (4/7) A g S - upperAt X ρ (5/8) A g S)
    (below_below' hq)

private theorem small_lower (C : LayerPolicy) (N X : ℕ) (ρ : ℝ)
    (cut p : ℕ) (x : ℝ) (g : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p)
    (k : ℕ) (hk : k ≤ cut) :
    (∑ q ∈ below P k, g q *
      C.charge N X ρ cut (p*q) x (rep N X ρ q) g (below P q)) =
      lowerAt X ρ (5/8) p g (below P k) - lowerAt X ρ (4/7) p g (below P k) := by
  have hp : ∀ n ∈ below P k, 1 ≤ n := fun _ hn => hP _ (mem_filter.mp hn).1
  have h₀ : (below P k).filter (· < 0) = ∅ := filter_false_of_mem fun _ _ => Nat.not_lt_zero _
  have h₁ : (below P k).filter (0 ≤ ·) = below P k := filter_true_of_mem fun _ _ => Nat.zero_le _
  have h₂ (L : ℝ) : lowerAt X ρ L p g ∅ = 1 := by
    simp [lowerAt,WMinus,sum_filter,DMinus_empty]
  rw [lowerAt_split _ _ _ 0 _ _ hp,lowerAt_split _ _ _ 0 p g hp,h₀,h₁,h₂,h₂]
  rw [sub_sub_sub_cancel_left,← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hq' := (mem_filter.mp hq).2.le
  rw [charge_small _ _ _ _ _ _ _ _ _ _ (hq'.trans hk),← mul_sub]
  exact congrArg (fun S => g q *
    (upperAt X ρ (4/7) (p*q) g S - upperAt X ρ (5/8) (p*q) g S))
    (below_below (P:=P) hq').symm

private theorem upper_unguarded {X : ℕ} {ρ L : ℝ} {P : Finset ℕ}
    (g : ℕ → ℝ) (hP : ∀ p ∈ P, 1 ≤ p)
    (hg : ∀ p ∈ P, guardPass 1 p (some (level X ρ L))) :
    upperAt X ρ L 1 g P = 1-∑ p ∈ P, g p*lowerAt X ρ L p g (below P p) := by
  rw [upperAt_split _ _ _ 0 Nat.one_pos _ hP]
  rw [filter_false_of_mem (fun _ _ => Nat.not_lt_zero _),
    filter_true_of_mem (fun _ _ => Nat.zero_le _)]
  have he : upperAt X ρ L 1 g ∅ = 1 := by simp [upperAt,WPlus,sum_filter,DPlus_empty]
  rw [he]
  congr 1
  exact sum_congr rfl fun p hp => by rw [branch,ite_eq_left (hg p hp),one_mul]; rfl

theorem price_grouped (C : LayerPolicy) (N X : ℕ) (ρ : ℝ) (cut : ℕ)
    (g : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, 1 ≤ p)
    (hmain : ∀ p ∈ P, guardPass 1 p (some (level X ρ (5/8))))
    (hsmall : ∀ p ∈ below P cut, guardPass 1 p (some (level X ρ (4/7)))) :
    C.price N X ρ cut g P = C.grouped N X ρ cut g P := by
  rw [price,filter_true_of_mem hmain,sum_below_above _ cut,grouped]
  congr 1
  · have hp : ∀ n ∈ below P cut, 1 ≤ n := fun _ hn => hP _ (mem_filter.mp hn).1
    rw [upper_unguarded g hp hsmall,
      upper_unguarded g hp (fun p h => hmain _ (mem_filter.mp h).1),
      sub_sub_sub_cancel_left,← sum_sub_distrib]
    refine sum_congr rfl fun p h => ?_
    have hp' := (mem_filter.mp h).2.le
    rw [← mul_sub,below_below hp']
    exact congrArg (g p * ·) (C.small_lower N X ρ cut p _ g hP p hp')
  · refine sum_congr rfl fun p hp => ?_
    have hp' := (mem_filter.mp hp).2
    congr 1
    rw [sum_below_above _ cut]
    have hb : below (P.filter (· < p)) cut = below P cut := below_below hp'
    have hr : above (P.filter (· < p)) cut = below (above P cut) p := above_below _ _ _
    rw [hb,hr]
    exact congrArg (· + _ ) (C.small_lower N X ρ cut p _ g hP cut le_rfl)

end
end Tri.LayerPolicy

end PartSieveLayerSeedPrice

section PartSieveLayerNormalize

open Finset Real Filter TripleSwitch BuchstabSwitching ChenCore
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def coord (X : ℕ) (ρ : ℝ) (p : ℕ) : ℝ := exponent X p / (1-ρ)

def factor (X : ℕ) (ρ u : ℝ) : ℝ :=
  (1-ρ)*log X*sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u))/(2*twinConst)

def active (X : ℕ) (ρ u w : ℝ) : Finset ℕ := largePrimes X u (start X ρ w)

def F (L x y : ℝ) : ℝ := buchstabF 2 ((L-x)/y)/y
def f (L x y : ℝ) : ℝ := buchstabf 2 ((L-x)/y)/y

def Profile (X : ℕ) (ρ u a ε : ℝ) : Prop :=
  ∀ (A : ℕ) (L w : ℝ), 0 < A → a ≤ w →
    (coord X ρ A + w ≤ L →
      |factor X ρ u * upperAt X ρ L A chenG (active X ρ u w) - F L (coord X ρ A) w| ≤ ε) ∧
    (coord X ρ A + 2*w ≤ L →
      |factor X ρ u * lowerAt X ρ L A chenG (active X ρ u w) - f L (coord X ρ A) w| ≤ ε)

theorem coord_one (X : ℕ) (ρ : ℝ) : coord X ρ 1 = 0 := by simp [coord,exponent]

theorem coord_mul {X A p : ℕ} {ρ : ℝ} (hA : 0 < A) (hp : 0 < p) :
    coord X ρ (A*p) = coord X ρ A + coord X ρ p := by
  rw [coord,sieve_exponent_mul hA hp,add_div]; rfl

theorem coord_lt {X p : ℕ} {ρ w : ℝ} (hX : 1 < (X:ℝ)) (hρ : ρ < 1) (hp : 0 < p) :
    coord X ρ p < w ↔ (p:ℝ) < start X ρ w := by
  rw [coord,div_lt_iff₀ (sub_pos.mpr hρ),mul_comm w,sieve_exponent_lt hX hp]; rfl

theorem coord_guard {X A p : ℕ} {ρ L : ℝ} (hX : 1 < (X:ℝ)) (hρ : ρ < 1)
    (hA : 0 < A) (hp : 0 < p) :
    guardPass A p (some (level X ρ L)) ↔ coord X ρ A + 3*coord X ρ p < L := by
  rw [level,sieve_guard_exp hX hA hp,coord,coord,← mul_div_assoc,← add_div,
    div_lt_iff₀ (sub_pos.mpr hρ),mul_comm L]

theorem start_coord {X p : ℕ} {ρ : ℝ} (hX : 1 < (X:ℝ)) (hρ : ρ < 1) (hp : 0 < p) :
    start X ρ (coord X ρ p) = p := by
  rw [start,coord,mul_div_cancel₀ _ (sub_pos.mpr hρ).ne',exponent,
    Real.rpow_def_of_pos (zero_lt_one.trans hX),mul_div_cancel₀ _ (Real.log_pos hX).ne',
    Real.exp_log (Nat.cast_pos.mpr hp)]

theorem start_log {X : ℕ} (hX : 1 < (X:ℝ)) (ρ w : ℝ) :
    log (start X ρ w) = (1-ρ)*w*log X :=
  Real.log_rpow (zero_lt_one.trans hX) _

theorem start_ratio {X A : ℕ} {ρ w : ℝ} (hX : 1 < (X:ℝ)) (hρ : ρ < 1)
    (hA : 0 < A) (hw : 0 < w) (L : ℝ) :
    log (start X ρ L / (A:ℝ)) / log (start X ρ w) = (L-coord X ρ A)/w := by
  have hs : 0 < start X ρ L := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  rw [Real.log_div hs.ne' (Nat.cast_pos.mpr hA).ne',start_log hX,start_log hX,coord,exponent]
  have h₁ := Real.log_pos hX
  have h₂ := sub_pos.mpr hρ
  field_simp

theorem eventually_profile {ρ a ε : ℝ} (hρ : ρ < 1) (ha : 0 < a) (hε : 0 < ε) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ u ∈ Set.Ioo (0:ℝ) u₀,
      ∀ᶠ X : ℕ in atTop, Profile X ρ u a ε := by
  obtain ⟨u₀,hu₀,hm⟩ := eventually_sieve_main_terms
    (mul_pos (sub_pos.mpr hρ) ha) (mul_pos hε ha)
  refine ⟨u₀,hu₀,fun u hu => ?_⟩
  filter_upwards [hm u hu,eventually_gt_atTop (1:ℕ)] with X hm hX
  intro A L w hA haw
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have h₁ := sub_pos.mpr hρ
  have hw := ha.trans_le haw
  have hd : 0 < start X ρ L / (A:ℝ) :=
    div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) (Nat.cast_pos.mpr hA)
  have hh := hm _ (start X ρ w) hd (Real.one_lt_rpow hx (mul_pos h₁ hw))
    (Real.rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left haw h₁.le))
  dsimp only at hh
  rw [start_ratio hx hρ hA hw] at hh
  have haux (W v : ℝ)
      (h : |log (start X ρ w)*sieveV chenG (siftPrimes 2 1 ((X:ℝ)^u))*W/(2*twinConst)
        - v| ≤ ε*a) : |factor X ρ u * W - v / w| ≤ ε := by
    rw [start_log hx] at h
    rw [← mul_le_mul_iff_left₀ hw,← abs_of_pos hw,← abs_mul,abs_of_pos hw,sub_mul,
      div_mul_cancel₀ _ hw.ne']
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left haw hε.le))
    apply le_of_eq
    congr 2
    rw [factor]
    ring
  constructor
  · intro ht
    exact haux _ _ (hh.1 ((le_div_iff₀ hw).mpr (by linarith only [ht])))
  · intro ht
    exact haux _ _ (hh.2 ((le_div_iff₀ hw).mpr (by linarith only [ht])))

theorem main_profile {X : ℕ} {ρ u a ε : ℝ} (hp : Profile X ρ u a ε) (ha : a ≤ 5/24) :
    |factor X ρ u * WPlus chenG (start X ρ (5/8)) (active X ρ u (5/24)) - 16/5| ≤ ε := by
  have h := (hp 1 (5/8) _ Nat.one_pos ha).1 (by rw [coord_one]; norm_num)
  rw [coord_one,F,show ((5/8:ℝ)-0)/(5/24)=3 by norm_num,
    buchstabF_on_zero_three 2 (by norm_num) le_rfl,upperAt] at h
  norm_num at h ⊢
  exact h

end

end Tri.LayerPolicy

end PartSieveLayerNormalize

section PartSieveLayerWindow

open Finset Real Filter TripleSwitch BuchstabSwitching ChenCore
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def P (X : ℕ) (ρ u : ℝ) := active X ρ u (5/24)
def R (X : ℕ) (ρ a : ℝ) := active X ρ ((1-ρ)*a) (5/24)

structure Window (X : ℕ) (ρ u a : ℝ) : Prop where
  large : 1 < (X:ℝ)
  contract : ρ < 1
  small : u ≤ (1-ρ)*a
  pos : 0 < a
  limit : a ≤ 1/20
  mass : (∑ p ∈ R X ρ a, chenG p) ≤ 1/a

variable {X n : ℕ} {ρ u a : ℝ}

theorem eventually_window (hρ : ρ < 1) (hu : u ≤ (1-ρ)*a) (ha : 0 < a) (ha' : a ≤ 1/20) :
    ∀ᶠ X : ℕ in atTop, Window X ρ u a := by
  have h₁ := sub_pos.mpr hρ
  have h₂ := mul_pos h₁ ha
  filter_upwards [large_condition h₂ zero_lt_one,eventually_gt_atTop (1:ℕ)] with X hm hX
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  refine ⟨hx,hρ,hu,ha,ha',?_⟩
  let B := R X ρ a
  have hb := hm (start X ρ (5/24))
  have hw : 1 < start X ρ a := Real.one_lt_rpow hx h₂
  have hwz : start X ρ a ≤ start X ρ (5/24) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left (by linarith) h₁.le)
  have hS (p : ℕ) (hp : p ∈ B) :
      p ∈ B ∧ start X ρ a ≤ (p:ℝ) ∧ (p:ℝ) < start X ρ (5/24) :=
    ⟨hp,(mem_filter.mp hp).2,(large_spec hp).2.2⟩
  refine le_trans (le_add_of_nonneg_left zero_le_one)
    ((sum_bound hb hw hwz hS).trans ?_)
  rw [start_log hx,start_log hx]
  have hh := Real.log_pos hx
  field_simp
  norm_num

theorem active_below {w : ℝ} (hw : w ≤ 5/24)
    (hX : 1 < (X:ℝ)) (hρ : ρ < 1) :
    below (P X ρ u) (level X ρ w) = active X ρ u w := by
  have hm : start X ρ w ≤ start X ρ (5/24) :=
    Real.rpow_le_rpow_of_exponent_le hX.le (mul_le_mul_of_nonneg_left hw (sub_pos.mpr hρ).le)
  ext p
  change p ∈ (largePrimes X u (start X ρ (5/24))).filter (· < ⌈start X ρ w⌉₊) ↔ _
  simp only [active,largePrimes,siftPrimes,mem_filter,mem_range,Nat.lt_ceil]
  exact ⟨fun h => ⟨⟨h.2,h.1.1.2⟩,h.1.2⟩,fun h =>
    ⟨⟨⟨h.1.1.trans_le hm,h.1.2⟩,h.2⟩,h.1.1⟩⟩

theorem Window.below_cut (h : Window X ρ u a) :
    below (P X ρ u) (level X ρ a) = active X ρ u a :=
  active_below (by linarith [h.limit]) h.large h.contract

theorem Window.above_cut (h : Window X ρ u a) :
    above (P X ρ u) (level X ρ a) = R X ρ a := by
  have hm := Real.rpow_le_rpow_of_exponent_le h.large.le h.small
  ext p
  simp only [above,P,active,R,level,largePrimes,mem_filter,Nat.ceil_le]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hm.trans h.2⟩,h.2⟩⟩

theorem Window.subset (h : Window X ρ u a) : R X ρ a ⊆ P X ρ u :=
  h.above_cut ▸ (show above (P X ρ u) (level X ρ a) ⊆ P X ρ u from filter_subset _ _)

theorem Window.mem (h : Window X ρ u a) {p : ℕ} (hp : p ∈ R X ρ a) :
    0 < p ∧ a ≤ coord X ρ p ∧ coord X ρ p < 5/24 := by
  have h₁ := (large_spec hp).1.pos
  exact ⟨h₁,le_of_not_gt (fun he => ((coord_lt h.large h.contract h₁).mp he).not_ge
    (mem_filter.mp hp).2),(coord_lt h.large h.contract h₁).mpr (large_spec hp).2.2⟩

theorem Window.below_prime (h : Window X ρ u a) {p : ℕ} (hp : p ∈ R X ρ a) :
    below (P X ρ u) p = active X ρ u (coord X ρ p) := by
  rw [active,start_coord h.large h.contract (h.mem hp).1]
  exact large_filter (large_spec hp).2.2.le

theorem Window.tail_seed (h : Window X ρ u a) {p : ℕ} (hp : p ∈ R X ρ a) :
    below (below (P X ρ u) p) (level X ρ a) = active X ρ u a := by
  have ht : level X ρ a ≤ p := Nat.ceil_le.mpr (mem_filter.mp hp).2
  rw [below_below ht,h.below_cut]

theorem Window.tail_primes (h : Window X ρ u a) (p : ℕ) :
    above (below (P X ρ u) p) (level X ρ a) = below (R X ρ a) p := by
  rw [above_below,h.above_cut]

theorem Window.tail_mass (h : Window X ρ u a) (p : ℕ) :
    (∑ q ∈ below (R X ρ a) p, chenG q) ≤ 1/a :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => (chenG_range q).1)).trans h.mass

theorem Window.price (h : Window X ρ u a) (C : LayerPolicy) (N : ℕ) (g : ℕ → ℝ) :
    C.price N X ρ (level X ρ a) g (P X ρ u) =
      C.grouped N X ρ (level X ρ a) g (P X ρ u) := by
  refine C.price_grouped _ _ _ _ _ (fun p hp => (large_spec hp).1.pos) ?_ ?_
  · intro p hp
    have hp' := (large_spec hp).1.pos
    rw [coord_guard h.large h.contract Nat.one_pos hp',coord_one]
    linarith only [(coord_lt h.large h.contract hp').mpr (large_spec hp).2.2]
  · intro p hp
    rw [h.below_cut] at hp
    have hp' := (large_spec hp).1.pos
    rw [coord_guard h.large h.contract Nat.one_pos hp',coord_one]
    linarith only [(coord_lt h.large h.contract hp').mpr (large_spec hp).2.2,h.limit]

end

end Tri.LayerPolicy

end PartSieveLayerWindow

section PartSieveMesh

open Finset Filter Real TripleSwitch ChenCore ChenMertens TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical Topology

namespace Tri.LayerPolicy

noncomputable section

structure Mesh (N lo hi : ℕ) (a : ℝ) : Prop where
  size : 0 < N
  pos : 0 < lo
  left : lo / (N:ℝ) = a
  right : hi / (N:ℝ) = 5/24
  limit : a ≤ 1/20

def point (N i : ℕ) : ℝ := i / (N:ℝ)
def idx (N X : ℕ) (ρ : ℝ) (p : ℕ) : ℕ := ⌊coord X ρ p * N⌋₊
def slice (N X : ℕ) (ρ a : ℝ) (i : ℕ) : Finset ℕ :=
  (R X ρ a).filter (fun p => idx N X ρ p = i)
def mass (N X : ℕ) (ρ a : ℝ) (i : ℕ) := ∑ p ∈ slice N X ρ a i, chenG p

variable {X N lo hi i p q : ℕ} {a ρ : ℝ}

theorem Mesh.apos (m : Mesh N lo hi a) : 0 < a := by
  rw [← m.left]
  exact div_pos (Nat.cast_pos.mpr m.pos) (Nat.cast_pos.mpr m.size)

theorem Mesh.hi_le (m : Mesh N lo hi a) : hi ≤ N := by
  have h := (div_le_one (Nat.cast_pos.mpr m.size)).mp
    (m.right.le.trans (by norm_num : (5/24:ℝ) ≤ 1))
  exact_mod_cast h

theorem Mesh.le_point (m : Mesh N lo hi a) (hi : lo ≤ i) : a ≤ point N i := by
  rw [← m.left]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)

theorem Mesh.point_le (m : Mesh N lo hi a) (hi' : i ≤ hi) : point N i ≤ 5/24 := by
  rw [← m.right]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi') (Nat.cast_nonneg _)

theorem Mesh.idx_mem (m : Mesh N lo hi a) (hx : 1 < (X:ℝ)) (hρ : ρ < 1)
    (hp : p ∈ R X ρ a) : idx N X ρ p ∈ Ico lo hi := by
  have hw : 0 < p := (large_spec hp).1.pos
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr m.size
  have hm : a ≤ coord X ρ p :=
    le_of_not_gt fun h => ((coord_lt hx hρ hw).mp h).not_ge (mem_filter.mp hp).2
  have ht : coord X ρ p < 5/24 := (coord_lt hx hρ hw).mpr (large_spec hp).2.2
  refine mem_Ico.mpr ⟨Nat.le_floor ((div_le_iff₀ hn).mp (m.left.le.trans hm)),?_⟩
  exact (Nat.floor_lt (mul_nonneg (m.apos.le.trans hm) hn.le)).mpr
    ((lt_div_iff₀ hn).mp (ht.trans_eq m.right.symm))

theorem idx_mono (hx : 1 < (X:ℝ)) (hρ : ρ < 1) (hp : 0 < p) (hpq : p ≤ q) :
    idx N X ρ p ≤ idx N X ρ q :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sieve_exponent_mono hx hp hpq) (sub_pos.mpr hρ).le)
    (Nat.cast_nonneg _))

theorem Mesh.rep_eq (m : Mesh N lo hi a) (hx : 1 < (X:ℝ)) (hρ : ρ < 1)
    (hp : p ∈ R X ρ a) : rep N X ρ p = point N (idx N X ρ p) := by
  have h := (mem_Ico.mp (m.idx_mem hx hρ hp)).2.le.trans m.hi_le
  change ((min (idx N X ρ p) N:ℕ):ℝ)/N = _
  rw [min_eq_left h]
  rfl

theorem Mesh.idx_bounds (m : Mesh N lo hi a) (hx : 1 < (X:ℝ)) (hρ : ρ < 1) (p : ℕ) :
    point N (idx N X ρ p) ≤ coord X ρ p ∧
      coord X ρ p < point N (idx N X ρ p) + 1/N := by
  have h0 : 0 ≤ coord X ρ p :=
    div_nonneg (sieve_exponent_nonneg hx) (sub_pos.mpr hρ).le
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr m.size
  rw [point,div_le_iff₀ hn,← add_div,lt_div_iff₀ hn]
  exact ⟨Nat.floor_le (mul_nonneg h0 hn.le),Nat.lt_floor_add_one _⟩

theorem Mesh.slice_eq (m : Mesh N lo hi a) (hx : 1 < (X:ℝ)) (hρ : ρ < 1)
    (hX : 2 < start X ρ a) (hi' : i ∈ Ico lo hi) :
    slice N X ρ a i =
      primeBin X ((1-ρ)*point N i) ((1-ρ)*point N (i+1)) := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr m.size
  have hl := m.le_point (mem_Ico.mp hi').1
  have hu := m.point_le (i:=i+1) (mem_Ico.mp hi').2
  ext p
  rw [slice,mem_filter,mem_primeBin_iff]
  constructor
  · rintro ⟨hp,rfl⟩
    have hp' := (large_spec hp).1
    obtain ⟨h₁,h₂⟩ := m.idx_bounds hx hρ p
    refine ⟨hp',le_of_not_gt (fun h => h₁.not_gt ((coord_lt hx hρ hp'.pos).mpr h)),?_⟩
    apply (coord_lt (w:=point N (idx N X ρ p + 1)) hx hρ hp'.pos).mp
    simpa [point,add_div] using h₂
  · rintro ⟨hp,hl',hu'⟩
    have hp₀ : 2 < p := by
      have he : start X ρ a ≤ (p:ℝ) := le_trans
        (Real.rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_left hl
          (sub_pos.mpr hρ).le)) hl'
      exact_mod_cast hX.trans_le he
    have he : point N i ≤ coord X ρ p :=
      le_of_not_gt fun h => ((coord_lt hx hρ hp.pos).mp h).not_ge hl'
    have he' := (coord_lt (w:=point N (i+1)) hx hρ hp.pos).mpr hu'
    refine ⟨?_,Nat.floor_eq_iff (mul_nonneg ((m.apos.le.trans hl).trans he) hn.le) |>.mpr
      ⟨(div_le_iff₀ hn).mp he,by simpa using (lt_div_iff₀ hn).mp he'⟩⟩
    have hh := (coord_lt hx hρ hp.pos).mp (he'.trans_le hu)
    have hh' : start X ρ a ≤ (p:ℝ) :=
      le_of_not_gt fun h => (hl.trans he).not_gt ((coord_lt hx hρ hp.pos).mpr h)
    simp only [R,active,largePrimes,siftPrimes,mem_filter,mem_range,Nat.lt_ceil]
    exact ⟨⟨hh,hp,hp₀,by simp; exact Nat.not_dvd_of_pos_of_lt (by decide) hp₀⟩,hh'⟩

end

end Tri.LayerPolicy

end PartSieveMesh

section PartSieveMeshPrice

open Finset

namespace Tri.LayerPolicy
noncomputable section

def gridSaving (C : LayerPolicy) (N lo : ℕ) (x y z : ℝ) (k : ℕ) :=
  if x+y+3*z+5/N ≤ C.third x y z then
    ∑ s ∈ Ico lo k, 1/(s:ℝ) *
      (F (C.third x y z) (x+y+z+point N s) (point N s) -
       F (C.fourth x y z (point N s)) (x+y+z+point N s) (point N s))
  else 0

def gridLoss (C : LayerPolicy) (N lo : ℕ) (x y z : ℝ) (k : ℕ) :=
  f (5/8) (x+y+z) z - f (C.third x y z) (x+y+z) z - C.gridSaving N lo x y z k

def gridSurcharge (C : LayerPolicy) (N lo hi : ℕ) :=
  ∑ i ∈ Ico lo hi, 1/(i:ℝ) *
    ∑ j ∈ Ico lo i, 1/(j:ℝ) *
      ∑ k ∈ Ico lo j, 1/(k:ℝ) * C.gridLoss N lo (point N i) (point N j) (point N k) k

end
end Tri.LayerPolicy

end PartSieveMeshPrice
