import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveLayer
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchSieveBoundary

section PartSieveLayerPrice

open Finset Real BuchstabSwitching
open scoped Classical

namespace ChenTriangle.LayerPolicy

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

end ChenTriangle.LayerPolicy

end PartSieveLayerPrice

section PartSieveLayerSeedPrice

open Finset Real BuchstabSwitching
open scoped Classical

namespace ChenTriangle.LayerPolicy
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
end ChenTriangle.LayerPolicy

end PartSieveLayerSeedPrice

section PartSieveLayerNormalize

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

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

end ChenTriangle.LayerPolicy

end PartSieveLayerNormalize

section PartSieveLayerWindow

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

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

end ChenTriangle.LayerPolicy

end PartSieveLayerWindow

section PartSieveMesh

open Finset Filter Real ChenSwitch ChenCore ChenMertens TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical Topology

namespace ChenTriangle.LayerPolicy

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

end ChenTriangle.LayerPolicy

end PartSieveMesh

section PartSieveMeshPrice

open Finset

namespace ChenTriangle.LayerPolicy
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
end ChenTriangle.LayerPolicy

end PartSieveMeshPrice

section PartSieveMeshMass

open Finset Filter Real ChenSwitch ChenCore ChenMertens TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical Topology

namespace ChenTriangle.LayerPolicy

noncomputable section

variable {N X lo hi i : ℕ} {ρ a : ℝ}

private theorem mesh_log_gap {x : ℝ} (hx : 0 < x) :
    |log ((x+1)/x) - 1/x| ≤ 1/x^2 := by
  have hp : 0 < x+1 := by positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hp hx)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hx hp)
  rw [Real.log_div hp.ne' hx.ne'] at h₁ ⊢
  rw [Real.log_div hx.ne' hp.ne'] at h₂
  have h₃ : (x+1)/x-1 = 1/x := by field_simp; ring
  have h₄ : 1/x-1/(x+1) ≤ 1/x^2 := by field_simp; nlinarith
  have h₅ : x/(x+1)-1 = -(1/(x+1)) := by field_simp; ring
  rw [abs_le]
  exact ⟨by linarith,by linarith [show 0 ≤ 1/x^2 by positivity]⟩

private theorem mesh_primeBin {u v e : ℝ} (hu : 0 < u) (huv : u ≤ v) (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, |(∑ p ∈ primeBin X u v, (1:ℝ)/((p:ℝ)-1)) - log (v/u)| ≤ e := by
  have ht := ((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop)
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    ht.eventually (eventually_ge_atTop (2+2/e)),
    hl.eventually (eventually_ge_atTop (4*(mertensC+1)/(e*u)))] with X hX hp hm
  change 2+2/e ≤ (X:ℝ)^u at hp
  change 4*(mertensC+1)/(e*u) ≤ log X at hm
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have h₂ : 2 ≤ (X:ℝ)^u := by linarith [show 0 < 2/e by positivity]
  refine (primeBin_recip_pred_sub_log_bound hX hu huv h₂).trans ?_
  suffices h₁ : 2*(mertensC+1)/(u*log X) ≤ e/2 by
    have h₂' : 1/((X:ℝ)^u-1) ≤ e/2 :=
      (div_le_iff₀ (by linarith : 0 < (X:ℝ)^u-1)).mpr (by
        have hh := (div_le_iff₀ he).mp (by linarith only [hp] : 2/e ≤ (X:ℝ)^u-1)
        linarith only [hh])
    linarith only [h₁,h₂']
  have hh := (div_le_iff₀ (mul_pos he hu)).mp hm
  exact (div_le_iff₀ (mul_pos hu (Real.log_pos hx))).mpr (by linarith only [hh])

theorem Mesh.eventually_mass (m : Mesh N lo hi a) (hρ : ρ < 1) :
    ∀ᶠ X : ℕ in atTop, ∀ i ∈ Ico lo hi, |mass N X ρ a i - 1/i| ≤ 2/(i:ℝ)^2 := by
  apply (eventually_all_finset (Ico lo hi)).mpr
  intro i hi'
  have hi₀ := m.pos.trans_le (mem_Ico.mp hi').1
  have hr := sub_pos.mpr hρ
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr m.size
  have hip : 0 < (i:ℝ) := Nat.cast_pos.mpr hi₀
  have hp := m.apos.trans_le (m.le_point (mem_Ico.mp hi').1)
  have hle : point N i ≤ point N (i+1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hn.le
  have hh := mesh_primeBin (mul_pos hr hp) (mul_le_mul_of_nonneg_left hle hr.le)
    (show 0 < 1/(i:ℝ)^2 by positivity)
  filter_upwards [hh,eventually_gt_atTop (1:ℕ),
    ((tendsto_rpow_atTop (mul_pos hr m.apos)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (2:ℝ))] with X hh hx hpow
  have hx' : 1 < (X:ℝ) := by exact_mod_cast hx
  have hEq : (1-ρ)*point N (i+1)/((1-ρ)*point N i) = ((i:ℝ)+1)/i := by
    unfold point
    push_cast
    field_simp
  rw [hEq,← m.slice_eq hx' hρ hpow hi'] at hh
  have hsum : mass N X ρ a i = ∑ p ∈ slice N X ρ a i, (1:ℝ)/((p:ℝ)-1) :=
    sum_congr rfl fun p hp => by rw [chenG,ite_eq_left (large_spec (mem_filter.mp hp).1).2.1]
  rw [hsum]
  exact (abs_sub_le _ (log (((i:ℝ)+1)/i)) _).trans
    ((add_le_add hh (mesh_log_gap hip)).trans_eq (by ring))

structure Ready (N X lo hi : ℕ) (ρ a : ℝ) : Prop extends Mesh N lo hi a where
  large : 1 < (X:ℝ)
  contract : ρ < 1
  bounded : (∑ p ∈ R X ρ a, chenG p) ≤ 1/a
  approx : ∀ i ∈ Ico lo hi, |mass N X ρ a i - 1/i| ≤ 2/(i:ℝ)^2

theorem Mesh.eventually_ready (m : Mesh N lo hi a) (hρ : ρ < 1) :
    ∀ᶠ X : ℕ in atTop, Ready N X lo hi ρ a := by
  filter_upwards [m.eventually_mass hρ,eventually_window hρ le_rfl m.apos m.limit] with X hm hw
  exact ⟨m,hw.large,hρ,hw.mass,hm⟩

end

end ChenTriangle.LayerPolicy

end PartSieveMeshMass

section PartSieveMeshTransfer

open Finset Filter Real ChenSwitch ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

noncomputable section

def meshLoss (a : ℝ) (N : ℕ) (e B : ℝ) := (1/a)*e + (5/a^2/N)*B

variable {N X lo hi i p q : ℕ} {ρ a : ℝ}

theorem Mesh.point_ge (m : Mesh N lo hi a) {i : ℕ} (hi' : lo ≤ i) :
    a*N ≤ (i:ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr m.size)).mp (m.le_point hi')

theorem Mesh.sum_le (m : Mesh N lo hi a) {I : Finset ℕ} (h : I ⊆ Ico lo hi)
    (w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i ∈ I, |w i| ≤ B) :
    |∑ i ∈ I, (1/(i:ℝ))*w i| ≤ (1/a)*B := by
  have ha := m.apos
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr m.size
  have hcard : I.card ≤ N := le_trans (card_le_card h) (by rw [Nat.card_Ico]; exact (Nat.sub_le _ _).trans m.hi_le)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ I, 1/(a*N)*B := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul,abs_of_nonneg (show 0 ≤ 1/(i:ℝ) by positivity)]
      exact mul_le_mul (one_div_le_one_div_of_le (by positivity)
        (m.point_ge (mem_Ico.mp (h hi)).1)) (hw i hi) (abs_nonneg _) (by positivity)
    _ = (I.card:ℝ)*(1/(a*N)*B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ N*(1/(a*N)*B) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = _ := by field_simp

theorem Ready.mem (m : Ready N X lo hi ρ a) {p : ℕ} (hp : p ∈ R X ρ a) :
    0 < p ∧ a ≤ coord X ρ p ∧ coord X ρ p < 5/24 :=
  (Window.mem ⟨m.large,m.contract,le_rfl,m.apos,m.limit,m.bounded⟩ hp)

theorem Ready.in_mesh (m : Ready N X lo hi ρ a) {p : ℕ} (hp : p ∈ R X ρ a) :
    LayerPolicy.idx N X ρ p ∈ Ico lo hi := m.idx_mem m.large m.contract hp

theorem Ready.mesh_gap (m : Ready N X lo hi ρ a) {I : Finset ℕ} (hI : I ⊆ Ico lo hi)
    (w : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ i ∈ I, |w i| ≤ B) :
    (∑ i ∈ I, mass N X ρ a i * w i) - (∑ i ∈ I, 1/(i:ℝ) * w i)
        ≤ 2/a^2/N*B := by
  have ha := m.apos
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr m.size
  have hcard : I.card ≤ N := le_trans (card_le_card hI) (by rw [Nat.card_Ico]; exact (Nat.sub_le _ _).trans m.hi_le)
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ I, 2/(a*N)^2*B := by
      refine sum_le_sum fun i hi => ?_
      rw [← sub_mul]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul ((m.approx i (hI hi)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ (by positivity) (m.point_ge (mem_Ico.mp (hI hi)).1) 2)))
        (hw i hi) (abs_nonneg _) (by positivity)
    _ = (I.card:ℝ)*(2/(a*N)^2*B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ N*(2/(a*N)^2*B) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = _ := by field_simp

theorem Ready.equal_bin (m : Ready N X lo hi ρ a) (hi' : i ∈ Ico lo hi) :
    mass N X ρ a i ≤ 3/a^2/N := by
  have ha := m.apos
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr m.size
  have hi₁ : 1 ≤ (i:ℝ) := Nat.one_le_cast.mpr (m.pos.trans_le (mem_Ico.mp hi').1)
  have ha' : a ≤ 1 := by linarith only [m.limit]
  have he := (abs_le.mp (m.approx i hi')).2
  have h₂ : 2/(i:ℝ)^2 ≤ 2/(i:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith only [hi₁])
  calc
    _ ≤ 3/(i:ℝ) := by rw [show (3:ℝ) = 1+2 by norm_num,add_div]; linarith only [he,h₂]
    _ ≤ 3/(a*N) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (m.point_ge (mem_Ico.mp hi').1)
    _ ≤ 3/(a^2*N) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right (by nlinarith only [ha,ha']) hn.le)
    _ = _ := div_mul_eq_div_div _ _ _

theorem sum_fiber {N X : ℕ} {ρ a : ℝ} (I : Finset ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ (R X ρ a).filter (fun p => idx N X ρ p ∈ I), chenG p*w (idx N X ρ p)) =
      ∑ i ∈ I, mass N X ρ a i*w i := by
  rw [← sum_fiberwise_of_maps_to (fun p hp => (mem_filter.mp hp).2 :
    ∀ p ∈ (R X ρ a).filter (fun p => idx N X ρ p ∈ I), idx N X ρ p ∈ I)]
  refine sum_congr rfl fun i hi => ?_
  rw [mass,sum_mul]
  have he : ((R X ρ a).filter (fun p => idx N X ρ p ∈ I)).filter
      (fun p => idx N X ρ p = i) = slice N X ρ a i :=
    by
      rw [filter_filter]
      exact filter_congr fun p _ => ⟨And.right,fun e => ⟨by rw [e]; exact hi,e⟩⟩
  rw [he]
  exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]

end

end ChenTriangle.LayerPolicy

end PartSieveMeshTransfer

section PartSieveMeshOrdered

open Finset Filter Real ChenSwitch ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

variable {N X lo hi i p q : ℕ} {ρ a : ℝ}

theorem Ready.ordered (m : Ready N X lo hi ρ a) (hp : p ∈ R X ρ a) :
    Ico lo (idx N X ρ p) ⊆ Ico lo hi :=
  Ico_subset_Ico_right (mem_Ico.mp (m.in_mesh hp)).2.le

theorem Ready.representative (m : Ready N X lo hi ρ a) {p : ℕ} (hp : p ∈ R X ρ a) :
    rep N X ρ p = point N (idx N X ρ p) := m.rep_eq m.large m.contract hp

theorem Ready.coord_bounds (m : Ready N X lo hi ρ a) (p : ℕ) :
    point N (idx N X ρ p) ≤ coord X ρ p ∧
      coord X ρ p < point N (idx N X ρ p) + 1/N := m.idx_bounds m.large m.contract p

private theorem Ready.transfer (m : Ready N X lo hi ρ a) {I : Finset ℕ}
    (hI : I ⊆ Ico lo hi) (v : ℕ → ℝ) (w : ℕ → ℝ) {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hw : ∀ i ∈ I, |w i| ≤ B)
    (h : ∀ p ∈ R X ρ a, idx N X ρ p ∈ I → v p - w (idx N X ρ p) ≤ e) :
    (∑ p ∈ (R X ρ a).filter (fun p => idx N X ρ p ∈ I), chenG p*v p) -
      ∑ i ∈ I, (1/(i:ℝ))*w i ≤ (1/a)*e + (2/a^2/N)*B := by
  refine le_trans ?_ (add_le_add (le_refl ((1/a)*e)) (m.mesh_gap hI w hB hw))
  rw [← sum_fiber,← add_sub_assoc,add_comm ((1/a)*e),sub_le_sub_iff_right,
    ← sub_le_iff_le_add',← sum_sub_distrib]
  have hsum := (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun p => idx N X ρ p ∈ I) (R X ρ a)) (fun q _ _ => (chenG_range q).1)).trans
    m.bounded
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum he)
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (h p (mem_filter.mp hp).1 (mem_filter.mp hp).2) (chenG_range p).1

theorem Ready.total_transfer (m : Ready N X lo hi ρ a)
    (v : ℕ → ℝ) (w : ℕ → ℝ) {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hw : ∀ i ∈ Ico lo hi, |w i| ≤ B)
    (h : ∀ p ∈ R X ρ a, v p - w (idx N X ρ p) ≤ e) :
    (∑ p ∈ R X ρ a, chenG p*v p) - ∑ i ∈ Ico lo hi, (1/(i:ℝ))*w i ≤
      meshLoss a N e B := by
  have ht := m.transfer Subset.rfl v w he hB hw (fun p hp _ => h p hp)
  rw [filter_true_of_mem (fun p hp => m.in_mesh hp)] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
      (Nat.cast_nonneg _)) hB))

private theorem Ready.smaller_prime (m : Ready N X lo hi ρ a)
    (hp : p ∈ R X ρ a) (h : idx N X ρ q < idx N X ρ p) : q < p :=
  lt_of_not_ge fun hq => h.not_ge (idx_mono m.large m.contract (m.mem hp).1 hq)

theorem Ready.below_transfer (m : Ready N X lo hi ρ a)
    (hp : p ∈ R X ρ a) (v : ℕ → ℝ) (w : ℕ → ℝ) {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hv : ∀ q ∈ R X ρ a, q < p → v q ≤ B)
    (hw : ∀ i ∈ Ico lo (idx N X ρ p), |w i| ≤ B)
    (h : ∀ q ∈ R X ρ a, q < p → idx N X ρ q < idx N X ρ p →
      v q - w (idx N X ρ q) ≤ e) :
    (∑ q ∈ below (R X ρ a) p, chenG q*v q) -
      ∑ i ∈ Ico lo (idx N X ρ p), (1/(i:ℝ))*w i ≤ meshLoss a N e B := by
  let I := Ico lo (idx N X ρ p)
  let F := fun q => idx N X ρ q ∈ I
  have ht := m.transfer (m.ordered hp) v w he hB hw (fun q hq hi =>
    h q hq (m.smaller_prime hp (mem_Ico.mp hi).2) (mem_Ico.mp hi).2)
  have hf : (below (R X ρ a) p).filter F = (R X ρ a).filter F := by
    ext q
    simp only [below,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,m.smaller_prime hp (mem_Ico.mp h.2).2⟩,h.2⟩⟩
  have hsub : (below (R X ρ a) p).filter (fun q => ¬F q) ⊆ slice N X ρ a (idx N X ρ p) := by
    intro q hq
    obtain ⟨hh,hn⟩ := mem_filter.mp hq
    obtain ⟨hq,hqp⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hq,le_antisymm (idx_mono m.large m.contract (m.mem hq).1 hqp.le)
      (le_of_not_gt (fun h => hn (mem_Ico.mpr ⟨(mem_Ico.mp (m.in_mesh hq)).1,h⟩)))⟩
  have hsmall : (∑ q ∈ (below (R X ρ a) p).filter (fun q => ¬ F q), chenG q*v q) ≤
      3/a^2/N*B := by
    have hm := (sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => (chenG_range q).1)).trans
      (m.equal_bin (m.in_mesh hp))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hB)
    rw [sum_mul]
    exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (hv q (mem_filter.mp (mem_filter.mp hq).1).1 (mem_filter.mp (mem_filter.mp hq).1).2)
      (chenG_range q).1
  rw [← sum_filter_add_sum_filter_not _ F,hf,add_sub_right_comm,meshLoss]
  exact (add_le_add ht hsmall).trans_eq (by ring)

end ChenTriangle.LayerPolicy

end PartSieveMeshOrdered

section PartSieveMeshContinuous

open Finset Filter Real ChenSwitch BuchstabSwitching
open scoped Classical

namespace ChenTriangle.LayerPolicy

noncomputable section

/-- A clipped profile keeps the argument away from zero. On every
active upper leaf and every lower leaf this agrees with the raw profile. -/
def meshProfile (φ : ℝ → ℝ) (v : ℝ × ℝ) := φ (max 1 (v.1/v.2))/v.2

def Close (N : ℕ) (a e : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ x y z w : ℝ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
    a ≤ z → z ≤ 1 → a ≤ w → w ≤ 1 →
    |x-y| ≤ 4/N → |z-w| ≤ 4/N →
      |meshProfile φ (x,z) - meshProfile φ (y,w)| ≤ e

theorem eventually_close {a e : ℝ} (ha : 0 < a) (he : 0 < e)
    {φ : ℝ → ℝ} (hf : ContinuousOn φ (Set.Ioi 0)) :
    ∀ᶠ N : ℕ in atTop, Close N a e φ := by
  let K := Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc a 1
  have hk : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hpos : ∀ v : ℝ × ℝ, v ∈ K → v.2 ≠ 0 := fun v hv => (ha.trans_le hv.2.1).ne'
  have hc : ContinuousOn (meshProfile φ) K := by
    apply ContinuousOn.div _ continuous_snd.continuousOn hpos
    refine hf.comp (continuousOn_const.sup
      (continuous_fst.continuousOn.div continuous_snd.continuousOn hpos)) ?_
    exact fun v _ => Set.mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _))
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) e he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4/δ))] with N hn
  change 4/δ < (N:ℝ) at hn
  have hn' : 0 < (N:ℝ) := (by positivity : (0:ℝ) < 4/δ).trans hn
  have hne := (div_lt_iff₀ hn').mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hn : (4:ℝ) < δ*N)
  intro x y z w hx hx' hy hy' hz hz' hw hw' hxy hzw
  have h₁ : (x,z) ∈ K := ⟨⟨hx,hx'⟩,hz,hz'⟩
  have h₂ : (y,w) ∈ K := ⟨⟨hy,hy'⟩,hw,hw'⟩
  have h₃ : dist (x,z) (y,w) < δ := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    exact ⟨hxy.trans_lt hne,hzw.trans_lt hne⟩
  simpa [Real.dist_eq] using (hc' _ h₁ _ h₂ h₃).le

theorem meshProfile_lower (L x y : ℝ) :
    meshProfile (buchstabf 2) (L-x,y) = f L x y := by
  unfold meshProfile f
  dsimp only
  rcases le_total 1 ((L-x)/y) with h|h
  · rw [max_eq_right h]
  · rw [max_eq_left h,buchstabf_le_two _ (by norm_num : (1:ℝ) ≤ 2),
      buchstabf_le_two _ (h.trans (by norm_num))]

theorem meshProfile_upper {L x y : ℝ} (hy : 0 < y) (h : x+y ≤ L) :
    meshProfile (buchstabF 2) (L-x,y) = F L x y := by
  unfold meshProfile F
  dsimp only
  rw [max_eq_right ((le_div_iff₀ hy).mpr (by linarith))]

theorem lower_bound {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (L x : ℝ) :
    |f L x y| ≤ 2/a := by
  rw [← meshProfile_lower,meshProfile,abs_div,abs_of_pos (ha.trans_le hy)]
  exact div_le_div₀ (by norm_num) (profile_f_bound (le_max_left _ _)) ha hy

theorem upper_bound {a L x y : ℝ} (ha : 0 < a) (hy : a ≤ y) (h : x+y ≤ L) :
    |F L x y| ≤ 2/a := by
  rw [← meshProfile_upper (ha.trans_le hy) h,meshProfile,abs_div,abs_of_pos (ha.trans_le hy)]
  exact div_le_div₀ (by norm_num) (profile_F_bound (le_max_left _ _)) ha hy

theorem gain_bounds {a L M x y : ℝ} (ha : 0 < a) (hy : a ≤ y)
    (h : x+y ≤ L) (h' : L ≤ M) :
    0 ≤ F L x y - F M x y ∧ |F L x y - F M x y| ≤ 4/a := by
  have hp := ha.trans_le hy
  have h₁ : 0 < (L-x)/y := div_pos (by linarith) hp
  have h₂ := div_le_div_of_nonneg_right (sub_le_sub_right h' _ : L-x ≤ M-x) hp.le
  constructor
  · exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (buchstabF_antitoneOn (c:=2) (by norm_num) (Set.mem_Ioi.mpr h₁)
        (Set.mem_Ioi.mpr (h₁.trans_le h₂)) h₂) hp.le)
  · exact (abs_sub _ _).trans ((add_le_add (upper_bound ha hy h)
      (upper_bound ha hy (h.trans h'))).trans_eq (by ring))

end

end ChenTriangle.LayerPolicy

end PartSieveMeshContinuous

section PartSieveMeshAtom

open Finset Real ChenSwitch BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost

namespace ChenTriangle.LayerPolicy

structure Atom (N : ℕ) (a x x₀ : ℝ) : Prop where
  lo : a ≤ x₀
  left : x₀ ≤ x
  right : x < x₀ + 1/N
  hi : x < 5/24

variable {X N lo hi p q r s : ℕ} {ρ a e L x y z w x₀ y₀ z₀ w₀ : ℝ}

theorem Ready.atom (m : Ready N X lo hi ρ a) (hp : p ∈ R X ρ a) :
    Atom N a (coord X ρ p) (point N (idx N X ρ p)) :=
  ⟨m.le_point (mem_Ico.mp (m.in_mesh hp)).1,(m.coord_bounds p).1,(m.coord_bounds p).2,
    (m.mem hp).2.2⟩

theorem Ready.ord (m : Ready N X lo hi ρ a) (hs : s ∈ R X ρ a) (hsr : s < r) :
    coord X ρ s ≤ coord X ρ r :=
  div_le_div_of_nonneg_right (sieve_exponent_mono m.large (m.mem hs).1 hsr.le)
    (sub_pos.mpr m.contract).le

theorem Atom.gate (hx : Atom N a x x₀) (hy : Atom N a y y₀) (hz : Atom N a z z₀)
    (h : x₀+y₀+3*z₀+5/N ≤ L) : x+y+3*z < L := by
  rw [show (5:ℝ)/N = 5*(1/N) by ring] at h
  linarith only [h,hx.right,hy.right,hz.right]

theorem Atom.lower (hx : Atom N a x x₀) (hy : Atom N a y y₀) (hz : Atom N a z z₀)
    (ha : 0 < a) (hc : Close N a e (buchstabf 2))
    (hl : 4/7 ≤ L) (hu : L ≤ 5/8) :
    |f L (x+y+z) z - f L (x₀+y₀+z₀) z₀| ≤ e := by
  rw [← meshProfile_lower,← meshProfile_lower]
  apply hc
  all_goals obtain ⟨h₁,h₂,h₃,h₄⟩ := hx; obtain ⟨h₅,h₆,h₇,h₈⟩ := hy
  all_goals obtain ⟨h₉,h₁₀,h₁₁,h₁₂⟩ := hz
  all_goals try rw [abs_le,show (4:ℝ)/N = 4*(1/N) by ring]
  all_goals first | linarith | constructor <;> linarith

theorem Atom.upper (hx : Atom N a x x₀) (hy : Atom N a y y₀)
    (hz : Atom N a z z₀) (hw : Atom N a w w₀)
    (ha : 0 < a) (hc : Close N a e (buchstabF 2)) (hu : L ≤ 5/8)
    (hm : x+y+z+w+w ≤ L) :
    |F L (x+y+z+w) w - F L (x₀+y₀+z₀+w₀) w₀| ≤ e := by
  have hm' : x₀+y₀+z₀+w₀+w₀ ≤ L := by
    linarith only [hx.left,hy.left,hz.left,hw.left,hm]
  rw [← meshProfile_upper (ha.trans_le (hw.lo.trans hw.left)) hm,
    ← meshProfile_upper (ha.trans_le hw.lo) hm']
  apply hc
  all_goals obtain ⟨h₁,h₂,h₃,h₄⟩ := hx; obtain ⟨h₅,h₆,h₇,h₈⟩ := hy
  all_goals obtain ⟨h₉,h₁₀,h₁₁,h₁₂⟩ := hz; obtain ⟨h₁₃,h₁₄,h₁₅,h₁₆⟩ := hw
  all_goals try rw [abs_le,show (4:ℝ)/N = 4*(1/N) by ring]
  all_goals first | linarith | constructor <;> linarith

theorem grid_gain_bound {C : LayerPolicy} {a₁ a₂ a₃ : ℝ} (hc : C.Valid a₁ a₂ a₃)
    (ha : 0 < a) (h₀ : a ≤ w₀) (hw : w₀ ≤ z₀) (hg : x₀+y₀+3*z₀ ≤ C.third x₀ y₀ z₀) :
    |F (C.third x₀ y₀ z₀) (x₀+y₀+z₀+w₀) w₀ -
     F (C.fourth x₀ y₀ z₀ w₀) (x₀+y₀+z₀+w₀) w₀| ≤ 4/a :=
  (gain_bounds ha h₀ (by linarith only [hw,hg]) (hc.higher _ _ _ _)).2

theorem Mesh.grid_loss_bound (m : Mesh N lo hi a) {C : LayerPolicy}
    {a₁ a₂ a₃ : ℝ} (hc : C.Valid a₁ a₂ a₃) {k : ℕ} (hk : k ∈ Ico lo hi)
    (x₀ y₀ : ℝ) :
    |C.gridLoss N lo x₀ y₀ (point N k) k| ≤ 4/a + (1/a)*(4/a) := by
  have ha := m.apos
  have hz := m.le_point (mem_Ico.mp hk).1
  rw [gridLoss]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sub _ _).trans ((add_le_add (lower_bound ha hz _ _) (lower_bound ha hz _ _)).trans_eq
      (by ring))
  · rw [gridSaving]
    split
    · rename_i hh
      refine m.sum_le (Ico_subset_Ico_right (mem_Ico.mp hk).2.le) _ (by positivity) ?_
      intro s hs
      have hs' : point N s ≤ point N k := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (mem_Ico.mp hs).2.le) (Nat.cast_nonneg _)
      exact grid_gain_bound hc ha (m.le_point (mem_Ico.mp hs).1) hs'
        (le_trans (le_add_of_nonneg_right (by positivity)) hh)
    · rw [abs_zero]
      positivity

end ChenTriangle.LayerPolicy

end PartSieveMeshAtom

section PartSieveLayerError

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore
  TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

noncomputable section

def seedBound (n : ℕ) (a : ℝ) := (2 / (n.factorial:ℝ)) / a

def seedCost (n : ℕ) (a : ℝ) :=
  seedBound n a + (1/a)*(seedBound n a + (1/a)*seedBound n a)

def errorCost (a : ℝ) :=
  1 + (2 + (1/a)*(2 + (1/a)*(2 + (1/a)*(2 + (1/a)*2))))

variable {X n : ℕ} {ρ u a ε : ℝ}

/-- Both signed changes on the small-prime seed are bounded by the
initial gap, uniformly in the accumulated initial product. -/
theorem Window.seed (h : Window X ρ u a) (he : Profile X ρ u a ε)
    (hn : 2 ≤ n) (hn' : (n:ℝ)*a ≤ 3/20) {A : ℕ} (hA : 0 < A)
    (hc : coord X ρ A ≤ 5/12) :
    let B := active X ρ u a
    factor X ρ u * (upperAt X ρ (4/7) A chenG B - upperAt X ρ (5/8) A chenG B)
        ≤ seedBound n a + 2*ε ∧
    factor X ρ u * (lowerAt X ρ (5/8) A chenG B - lowerAt X ρ (4/7) A chenG B)
        ≤ seedBound n a + 2*ε := by
  let r := (4/7-coord X ρ A)/a
  let s := (5/8-coord X ρ A)/a
  have hr : (n:ℝ) ≤ r := (le_div_iff₀ h.pos).mpr (by linarith only [hc,hn'])
  have hr' : 0 < r := (Nat.cast_pos.mpr (show 0<n by omega)).trans_le hr
  have hrs : r ≤ s := div_le_div_of_nonneg_right (by linarith) h.pos.le
  have hs := hr'.trans_le hrs
  have hg := sieve_profile_gap hn hr
  have hmono := buchstabf_monotoneOn (c:=2) (by norm_num)
    (show r ∈ Set.Ioi 0 from hr') (show s ∈ Set.Ioi 0 from hs) hrs
  have hanti := buchstabF_antitoneOn (c:=2) (by norm_num)
    (show r ∈ Set.Ioi 0 from hr') (show s ∈ Set.Ioi 0 from hs) hrs
  have hd := buchstabf_lt_buchstabF (c:=2) (by norm_num) hs
  have hF : F (4/7) (coord X ρ A) a - F (5/8) (coord X ρ A) a ≤ seedBound n a := by
    rw [F,F,← sub_div]
    exact div_le_div_of_nonneg_right (show buchstabF 2 r-buchstabF 2 s ≤ _ by
      linarith only [hg,hmono,hd]) h.pos.le
  have hf : f (5/8) (coord X ρ A) a - f (4/7) (coord X ρ A) a ≤ seedBound n a := by
    rw [f,f,← sub_div]
    exact div_le_div_of_nonneg_right (show buchstabf 2 s-buchstabf 2 r ≤ _ by
      linarith only [hg,hanti,hd]) h.pos.le
  obtain ⟨h₁,h₂⟩ := he A (4/7) a hA le_rfl
  obtain ⟨h₃,h₄⟩ := he A (5/8) a hA le_rfl
  have hl := h.limit
  dsimp only
  rw [mul_sub,mul_sub]
  exact ⟨by linarith only [hF,(abs_le.mp (h₁ (by linarith))).2,
    (abs_le.mp (h₃ (by linarith))).1],
    by linarith only [hf,(abs_le.mp (h₂ (by linarith))).1,(abs_le.mp (h₄ (by linarith))).2]⟩

theorem Window.branch (h : Window X ρ u a) (he : Profile X ρ u a ε) (hε : 0 ≤ ε)
    {A r q : ℕ} (hA : 0 < A) (hr : r ∈ R X ρ a) (hrq : r < q) (L : ℝ) :
    |factor X ρ u * LayerPolicy.branch X ρ L A r chenG (below (P X ρ u) q) -
      f L (coord X ρ A + coord X ρ r) (coord X ρ r)| ≤ ε := by
  obtain ⟨hr₁,hr₂,_⟩ := h.mem hr
  rw [LayerPolicy.branch,coord_guard h.large h.contract hA hr₁]
  split
  · rename_i hg
    have hEq : (below (P X ρ u) q).filter (· < r) = active X ρ u (coord X ρ r) :=
      (below_below hrq.le).trans (h.below_prime hr)
    rw [hEq,← coord_mul hA hr₁]
    exact (he _ _ _ (Nat.mul_pos hA hr₁) hr₂).2
      (by rw [coord_mul hA hr₁]; linarith only [hg])
  · rename_i hn
    have hz : (L-(coord X ρ A + coord X ρ r))/coord X ρ r ≤ 2 :=
      (div_le_iff₀ (h.pos.trans_le hr₂)).mpr (by linarith only [hn])
    simpa [f,buchstabf_le_two 2 hz] using hε

private theorem sub_ineq {μ A B x y e : ℝ} (ha : |μ*A-x| ≤ e) (hb : |μ*B-y| ≤ e) :
    |μ*(A-B)-(x-y)| ≤ 2*e := by
  rw [mul_sub,abs_le]
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  obtain ⟨hl',hr'⟩ := abs_le.mp hb
  constructor <;> linarith only [hl,hr,hl',hr']

theorem sum_error {S : Finset ℕ} {μ B e : ℝ} {x y : ℕ → ℝ}
    (hB : (∑ p ∈ S, chenG p) ≤ B) (he : 0 ≤ e)
    (h : ∀ p ∈ S, μ*x p - y p ≤ e) :
    μ*(∑ p ∈ S, chenG p*x p) - ∑ p ∈ S, chenG p*y p ≤ B*e := by
  rw [mul_sum,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB he)
  rw [sum_mul]
  exact sum_le_sum fun p hp => by
    rw [mul_left_comm,← mul_sub]
    exact mul_le_mul_of_nonneg_left (h p hp) (chenG_range p).1

theorem sum_gain {S : Finset ℕ} {μ B e : ℝ} {x y : ℕ → ℝ}
    (hB : (∑ p ∈ S, chenG p) ≤ B) (he : 0 ≤ e)
    (h : ∀ p ∈ S, |μ*x p - y p| ≤ e) :
    (∑ p ∈ S, chenG p*y p) - μ*(∑ p ∈ S, chenG p*x p) ≤ B*e := by
  rw [mul_sum,← sum_sub_distrib]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hB he)
  rw [sum_mul]
  exact sum_le_sum fun p hp => by
    rw [mul_left_comm μ,← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (h p hp)).1]) (chenG_range p).1

def saving (C : LayerPolicy) (N X : ℕ) (ρ a : ℝ) (A r : ℕ) (x y : ℝ) :=
  let z := rep N X ρ r
  let L := C.third x y z
  if coord X ρ A + 3*coord X ρ r < L then
    ∑ s ∈ below (R X ρ a) r, chenG s *
      (F L (coord X ρ A+coord X ρ r+coord X ρ s) (coord X ρ s) -
       F (C.fourth x y z (rep N X ρ s)) (coord X ρ A+coord X ρ r+coord X ρ s) (coord X ρ s))
  else 0

def loss (C : LayerPolicy) (N X : ℕ) (ρ a : ℝ) (A r : ℕ) (x y : ℝ) :=
  f (5/8) (coord X ρ A+coord X ρ r) (coord X ρ r) -
    f (C.third x y (rep N X ρ r)) (coord X ρ A+coord X ρ r) (coord X ρ r) -
    C.saving N X ρ a A r x y

def surcharge (C : LayerPolicy) (N X : ℕ) (ρ a : ℝ) :=
  ∑ p ∈ R X ρ a, chenG p *
    ∑ q ∈ below (R X ρ a) p, chenG q *
      ∑ r ∈ below (R X ρ a) q, chenG r *
        C.loss N X ρ a (p*q) r (rep N X ρ p) (rep N X ρ q)

theorem Window.saving (h : Window X ρ u a) (he : Profile X ρ u a ε) (hε : 0 ≤ ε)
    {C : LayerPolicy} {a₁ a₂ a₃ : ℝ} (hc : C.Valid a₁ a₂ a₃) (N : ℕ)
    {A r q : ℕ} (hA : 0 < A) (hr : r ∈ R X ρ a) (hrq : r < q) (x y : ℝ) :
    C.saving N X ρ a A r x y -
      factor X ρ u * C.discount N X ρ (level X ρ a) A r x y chenG (below (P X ρ u) q)
        ≤ (1/a)*(2*ε) := by
  obtain ⟨hr₁,_,_⟩ := h.mem hr
  simp only [LayerPolicy.saving,discount,coord_guard h.large h.contract hA hr₁]
  split
  · rename_i hg
    rw [rebate]
    change _ - _ * (∑ s ∈ above (below (below (P X ρ u) q) r) (level X ρ a), _) ≤ _
    rw [below_below hrq.le,h.tail_primes]
    refine sum_gain (h.tail_mass r) (by positivity) ?_
    intro s hs
    obtain ⟨hs,hsr⟩ := mem_filter.mp hs
    obtain ⟨hs₁,hs₂,_⟩ := h.mem hs
    have hcoord : coord X ρ s ≤ coord X ρ r :=
      div_le_div_of_nonneg_right (sieve_exponent_mono h.large hs₁ hsr.le)
        (sub_pos.mpr h.contract).le
    have hg' : coord X ρ (A*r*s) + coord X ρ s ≤ C.third x y (rep N X ρ r) := by
      rw [coord_mul (Nat.mul_pos hA hr₁) hs₁,coord_mul hA hr₁]
      linarith only [hg,hcoord]
    have hEq : ((below (P X ρ u) q).filter (· < r)).filter (· < s) =
        active X ρ u (coord X ρ s) := by
      change below (below (below _ q) r) s = _
      rw [below_below hrq.le,below_below hsr.le,h.below_prime hs]
    rw [hEq,← coord_mul hA hr₁,← coord_mul (Nat.mul_pos hA hr₁) hs₁]
    exact sub_ineq ((he _ _ _ (Nat.mul_pos (Nat.mul_pos hA hr₁) hs₁) hs₂).1 hg')
      ((he _ _ _ (Nat.mul_pos (Nat.mul_pos hA hr₁) hs₁) hs₂).1 (hg'.trans (hc.higher _ _ _ _)))
  · rw [mul_zero,sub_zero]
    have ha := h.pos
    positivity

end

end ChenTriangle.LayerPolicy

end PartSieveLayerError

section PartSieveMeshSaving

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

variable {X N lo hi p q r : ℕ} {ρ a e a₁ a₂ a₃ : ℝ} {C : LayerPolicy}

theorem Ready.saving_nonneg (m : Ready N X lo hi ρ a) (hc : C.Valid a₁ a₂ a₃)
    (A r : ℕ) (x y : ℝ) : 0 ≤ C.saving N X ρ a A r x y := by
  simp only [saving]
  split
  · rename_i hg
    refine sum_nonneg fun s hs => mul_nonneg (chenG_range s).1 ?_
    obtain ⟨hs,hsr⟩ := mem_filter.mp hs
    exact (gain_bounds m.apos (m.mem hs).2.1 (by linarith only [hg,m.ord hs hsr])
      (hc.higher _ _ _ _)).1
  · exact le_rfl

theorem Ready.loss_le (m : Ready N X lo hi ρ a) (hc : C.Valid a₁ a₂ a₃)
    (hr : r ∈ R X ρ a) (A : ℕ) (x y : ℝ) : C.loss N X ρ a A r x y ≤ 4/a := by
  rw [loss]
  refine (sub_le_self _ (m.saving_nonneg hc _ _ _ _)).trans ((le_abs_self _).trans
    ((abs_sub _ _).trans ?_))
  exact (add_le_add (lower_bound m.apos (m.mem hr).2.1 _ _)
    (lower_bound m.apos (m.mem hr).2.1 _ _)).trans_eq (by ring)

private theorem Ready.below_gain (m : Ready N X lo hi ρ a)
    (hp : p ∈ R X ρ a) (v : ℕ → ℝ) (w : ℕ → ℝ) {B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hv : ∀ q ∈ R X ρ a, q < p → 0 ≤ v q)
    (hw : ∀ i ∈ Ico lo (idx N X ρ p), |w i| ≤ B)
    (h : ∀ q ∈ R X ρ a, q < p → idx N X ρ q < idx N X ρ p →
      w (idx N X ρ q) - v q ≤ e) :
    (∑ i ∈ Ico lo (idx N X ρ p), (1/(i:ℝ))*w i) -
      ∑ q ∈ below (R X ρ a) p, chenG q*v q ≤ meshLoss a N e B := by
  have ht := m.below_transfer hp (fun q => -v q) (fun i => -w i) he hB
    (fun q hq hqp => (neg_nonpos.mpr (hv q hq hqp)).trans hB)
    (fun i hi => by simpa only [abs_neg] using hw i hi)
    (fun q hq hqp hqi => by rw [neg_sub_neg]; exact h q hq hqp hqi)
  simpa only [mul_neg,sum_neg_distrib,neg_sub_neg] using ht

theorem Ready.saving_gap (m : Ready N X lo hi ρ a) (hc : C.Valid a₁ a₂ a₃)
    (he : 0 ≤ e) (hF : Close N a e (buchstabF 2))
    (hp : p ∈ R X ρ a) (hq : q ∈ R X ρ a) (hr : r ∈ R X ρ a) :
    C.gridSaving N lo (point N (idx N X ρ p)) (point N (idx N X ρ q))
      (point N (idx N X ρ r)) (idx N X ρ r) -
    C.saving N X ρ a (p*q) r (rep N X ρ p) (rep N X ρ q)
      ≤ meshLoss a N (2*e) (4/a) := by
  have ha := m.apos
  rw [gridSaving]
  split
  · rename_i hg
    have h := (m.atom hp).gate (m.atom hq) (m.atom hr) hg
    simp only [saving,m.representative hp,m.representative hq,m.representative hr,
      coord_mul (m.mem hp).1 (m.mem hq).1,ite_eq_left h]
    refine m.below_gain hr _ _ (by positivity) (by positivity) ?_ ?_ ?_
    · intro s hs hsr
      exact (gain_bounds ha (m.mem hs).2.1 (by linarith only [h,m.ord hs hsr])
        (hc.higher _ _ _ _)).1
    · intro i hi
      have hle : point N i ≤ point N (idx N X ρ r) := div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (mem_Ico.mp hi).2.le) (Nat.cast_nonneg _)
      exact grid_gain_bound hc ha (m.le_point (mem_Ico.mp hi).1) hle
        (le_trans (le_add_of_nonneg_right (by positivity)) hg)
    · intro s hs hsr _
      rw [m.representative hs]
      have hm : coord X ρ p+coord X ρ q+coord X ρ r+coord X ρ s+coord X ρ s ≤
          C.third (point N (idx N X ρ p)) (point N (idx N X ρ q)) (point N (idx N X ρ r)) :=
        by linarith only [h,m.ord hs hsr]
      have h₁ := (m.atom hp).upper (m.atom hq) (m.atom hr) (m.atom hs) ha hF (hc.third_le _ _ _) hm
      have h₂ := (m.atom hp).upper (m.atom hq) (m.atom hr) (m.atom hs) ha hF
        (hc.upper _ _ _ (point N (idx N X ρ s))) (hm.trans (hc.higher _ _ _ _))
      linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  · exact (sub_nonpos.mpr (m.saving_nonneg hc _ _ _ _)).trans (by unfold meshLoss; positivity)

theorem Ready.loss_gap (m : Ready N X lo hi ρ a) (hc : C.Valid a₁ a₂ a₃) (he : 0 ≤ e)
    (hf : Close N a e (buchstabf 2)) (hF : Close N a e (buchstabF 2))
    (hp : p ∈ R X ρ a) (hq : q ∈ R X ρ a) (hr : r ∈ R X ρ a) :
    C.loss N X ρ a (p*q) r (rep N X ρ p) (rep N X ρ q) -
    C.gridLoss N lo (point N (idx N X ρ p)) (point N (idx N X ρ q))
      (point N (idx N X ρ r)) (idx N X ρ r) ≤ 2*e + meshLoss a N (2*e) (4/a) := by
  have h := m.saving_gap hc he hF hp hq hr
  have h₁ := (m.atom hp).lower (m.atom hq) (m.atom hr) m.apos hf (L:=5/8) (by norm_num) le_rfl
  have h₂ := (m.atom hp).lower (m.atom hq) (m.atom hr) m.apos hf
    (hc.lower (point N (idx N X ρ p)) (point N (idx N X ρ q)) (point N (idx N X ρ r)))
    (hc.third_le _ _ _)
  simp only [loss,gridLoss,coord_mul (m.mem hp).1 (m.mem hq).1,
    m.representative hp,m.representative hq,m.representative hr] at h ⊢
  linarith only [h,(abs_le.mp h₁).2,(abs_le.mp h₂).1]

end ChenTriangle.LayerPolicy

end PartSieveMeshSaving

section PartSieveMeshCompare

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical

namespace ChenTriangle.LayerPolicy

noncomputable section

def meshBound (a : ℝ) := 4/a + (1/a)*(4/a)

def meshError (a : ℝ) (N : ℕ) (e : ℝ) :=
  meshLoss a N (meshLoss a N (meshLoss a N (2*e + meshLoss a N (2*e) (4/a))
    (meshBound a)) ((1/a)*meshBound a)) ((1/a)*((1/a)*meshBound a))

variable {X N lo hi p q r : ℕ} {ρ a e a₁ a₂ a₃ : ℝ} {C : LayerPolicy}

theorem Ready.true_sum_le (m : Ready N X lo hi ρ a) (p : ℕ) (v : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ q ∈ R X ρ a, q < p → v q ≤ B) :
    (∑ q ∈ below (R X ρ a) p, chenG q*v q) ≤ (1/a)*B := by
  have hm : (∑ q ∈ below (R X ρ a) p, chenG q) ≤ 1/a :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => (chenG_range q).1)).trans m.bounded
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hB)
  rw [sum_mul]
  exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
    (h q (mem_filter.mp hq).1 (mem_filter.mp hq).2) (chenG_range q).1

theorem Ready.compare (m : Ready N X lo hi ρ a) (hc : C.Valid a₁ a₂ a₃) (he : 0 ≤ e)
    (hf : Close N a e (buchstabf 2)) (hF : Close N a e (buchstabF 2)) :
    C.surcharge N X ρ a - C.gridSurcharge N lo hi ≤ meshError a N e := by
  have ha := m.apos
  have hB : 0 ≤ meshBound a := by unfold meshBound; positivity
  have h₀ {r A : ℕ} (hr : r ∈ R X ρ a) (x y : ℝ) :
      C.loss N X ρ a A r x y ≤ meshBound a :=
    (m.loss_le hc hr _ _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [surcharge,gridSurcharge,meshError]
  refine m.total_transfer _ _ (by unfold meshLoss; positivity) (by positivity) ?_ ?_
  · intro i hi'
    refine m.sum_le (Ico_subset_Ico_right (mem_Ico.mp hi').2.le) _ (by positivity) ?_
    intro j hj
    have hj' : j < hi := (mem_Ico.mp hj).2.trans (mem_Ico.mp hi').2
    refine m.sum_le (Ico_subset_Ico_right hj'.le) _ hB ?_
    exact fun k hk => m.grid_loss_bound hc (Ico_subset_Ico_right hj'.le hk) _ _
  intro p hp
  refine m.below_transfer hp _ _ (by unfold meshLoss; positivity) (by positivity) ?_ ?_ ?_
  · exact fun q _ _ => m.true_sum_le q _ hB (fun _ hr _ => h₀ hr _ _)
  · intro j hj
    have hj' : j < hi := (mem_Ico.mp (m.ordered hp hj)).2
    refine m.sum_le (Ico_subset_Ico_right hj'.le) _ hB ?_
    exact fun k hk => m.grid_loss_bound hc (Ico_subset_Ico_right hj'.le hk) _ _
  intro q hq _ _
  refine m.below_transfer hq _ _ (by unfold meshLoss; positivity) hB
    (fun _ hr _ => h₀ hr _ _) (fun _ hk => m.grid_loss_bound hc (m.ordered hq hk) _ _) ?_
  exact fun _ hr _ _ => m.loss_gap hc he hf hF hp hq hr

end
end ChenTriangle.LayerPolicy

end PartSieveMeshCompare

section PartSieveMeshLimit

open Finset Real Filter ChenSwitch BuchstabSwitching ChenCore TwinSwitch.Sieve TwinSwitch.Sieve.Cost
open scoped Classical Topology

namespace ChenTriangle.LayerPolicy

theorem meshError_tendsto (a e : ℝ) :
    Tendsto (fun N : ℕ => meshError a N e) atTop (𝓝 (meshError a 0 e)) := by
  have h : Tendsto (fun N : ℕ => 5/a^2/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t (v : ℝ) : Tendsto (fun _N : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
  have h₁ := (t (1/a)).mul ((t (2*e)).add (((t (1/a)).mul (t (2*e))).add (h.mul (t (4/a)))))
  have h₂ := h₁.add (h.mul (t (meshBound a)))
  have h₃ := ((t (1/a)).mul h₂).add (h.mul (t ((1/a)*meshBound a)))
  have h₄ := ((t (1/a)).mul h₃).add (h.mul (t ((1/a)*((1/a)*meshBound a))))
  simpa only [meshError,meshLoss,Nat.cast_zero,div_zero] using h₄

theorem meshError_small (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ N : ℕ in atTop, meshError a N e < ε := by
  have h : ContinuousAt (fun e : ℝ => meshError a 0 e) 0 := by
    unfold meshError meshLoss
    fun_prop
  have h₀ : meshError a 0 0 < ε := by simpa [meshError,meshLoss] using hε
  have h' := h.tendsto.eventually (gt_mem_nhds h₀)
  have hh : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,he'⟩ := Filter.Eventually.exists
    (Filter.Eventually.and hh (h'.filter_mono nhdsWithin_le_nhds))
  exact ⟨e,he,(meshError_tendsto a e).eventually (gt_mem_nhds he')⟩

/-- Uniform cost comparison. The mesh is held fixed while the source
scale increases, and the choice of levels is uniform in both limits. -/
theorem eventually_grid {a ρ ε : ℝ} (ha : 0 < a) (hρ : ρ < 1) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ lo hi : ℕ, Mesh N lo hi a →
      ∀ᶠ X : ℕ in atTop, ∀ a₁ a₂ a₃ : ℝ, ∀ C : LayerPolicy,
        C.Valid a₁ a₂ a₃ → C.surcharge N X ρ a ≤ C.gridSurcharge N lo hi + ε := by
  obtain ⟨e,he,hsmall⟩ := meshError_small a hε
  filter_upwards [hsmall,eventually_close ha he (buchstabf_continuousOn 2),
    eventually_close ha he (buchstabF_continuousOn 2)] with N hN hf hF
  intro lo hi m
  filter_upwards [m.eventually_ready hρ] with X hr
  intro a₁ a₂ a₃ C hc
  exact sub_le_iff_le_add'.mp ((hr.compare hc he.le hf hF).trans hN.le)

end ChenTriangle.LayerPolicy

end PartSieveMeshLimit
