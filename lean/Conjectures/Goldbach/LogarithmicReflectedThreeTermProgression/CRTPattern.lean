import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTRegular
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales

/-! Products of translated weights with shifted constant terms.
The empty family gives the constant one. -/

noncomputable section
namespace ShortAP.CRT
open Filter Finset
open scoped BigOperators Classical

variable {X B : ℕ} {η ε : ℝ} {ν : ℤ → ℝ} {E : Finset ℤ}

structure Stage (X B : ℕ) (η ε : ℝ) (ν : ℤ → ℝ) : Prop where
  pos : 0 < X
  large : 2 ≤ L X
  medium : L X ^ 8 ≤ X
  small : 0 < ε
  sieve : Sieve X ν
  reg : Regular X η (ε/2) ν
  short : ∀ v : ℤ, v ≠ 0 → v.natAbs ≤ L X ^ 9 → EulerGood X η v
  tails : ∀ (s t : Finset ℤ), (X:ℝ) ≤ (t.card:ℝ)*(L X:ℝ)^B → ∀ f : ℤ → ℤ → ℤ,
    (∀ i ∈ s, Set.InjOn (f i) (t : Set ℤ)) →
    (∀ i ∈ s, ∀ j ∈ t, |f i j| ≤ 100*(X:ℤ)) →
    (𝔼 i ∈ s, 𝔼 j ∈ t, if EulerGood X η (f i j) then (0:ℝ) else 1) ≤ 1/(L X:ℝ)^100
  budget : 20 * (43 * (L X:ℝ))^32 * (32^2 * (1/(L X:ℝ)^100)) ≤ ε/2
  extra : 32^2 * (1/(L X:ℝ)^100) ≤ 1/(L X:ℝ)^80

theorem Stage.zpos (st : Stage X B η ε ν) : 0 < Z X :=
  div_pos (by exact_mod_cast st.pos) (by exact_mod_cast W_pos X)

theorem Stage.lge (st : Stage X B η ε ν) : 1 ≤ (L X:ℝ) := by
  exact_mod_cast (show 1 ≤ L X from le_trans (by decide) st.large)

structure Wide (X B : ℕ) (E : Finset ℤ) : Prop where
  many : (X:ℝ) ≤ (E.card:ℝ)*(L X:ℝ)^B
  sub : ∀ n ∈ E, |n| ≤ 2*(X:ℤ)

theorem Stage.nonempty (st : Stage X B η ε ν) (he : Wide X B E) : E.Nonempty := by
  by_contra! h
  have := he.many
  simp [h] at this
  exact st.pos.ne' this

structure Pattern (ι : Type) where
  a : ι → ℤ
  c : ι → ℝ

namespace Pattern
variable {ι κ : Type}
def blank : Pattern Empty := ⟨fun _ => 0, fun _ => 0⟩
def join (p : Pattern ι) (q : Pattern κ) : Pattern (ι ⊕ κ) :=
  ⟨Sum.elim p.a q.a, Sum.elim p.c q.c⟩
def shift (p : Pattern ι) (h : ℤ) : Pattern ι := ⟨fun i => h+p.a i, p.c⟩

def Valid (p : Pattern ι) (X : ℕ) (x : ℤ) := ∀ i, Within X (x + p.a i)

structure Good (p : Pattern ι) (X : ℕ) (η : ℝ) : Prop where
  size : ∀ i, |p.a i| ≤ 6*(X:ℤ)
  coeff : ∀ i, |p.c i| ≤ 2
  diff : ∀ i j, i ≠ j → EulerGood X η (p.a i - p.a j)

theorem good_blank : blank.Good X η :=
  ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

theorem valid_blank (x : ℤ) : blank.Valid X x := fun i => i.elim

theorem good_of_short (st : Stage X B η ε ν) {p : Pattern ι}
    (hc : ∀ i, |p.c i| ≤ 2) (ha : ∀ i, (p.a i).natAbs ≤ L X ^ 8)
    (hinj : Function.Injective p.a) : p.Good X η := by
  refine ⟨?_,hc,?_⟩
  · intro i
    have := (ha i).trans st.medium
    rw [abs_le]
    omega
  · intro i j hn
    apply st.short _ (sub_ne_zero.mpr (hinj.ne hn))
    have := Int.natAbs_sub_le (p.a i) (p.a j)
    rw [show 9 = 8+1 by decide, pow_succ]
    have hm := Nat.mul_le_mul_left (L X ^ 8) st.large
    have := ha i
    have := ha j
    omega

theorem valid_join {p : Pattern ι} {q : Pattern κ} {x : ℤ}
    (hp : p.Valid X x) (hq : q.Valid X x) : (p.join q).Valid X x := by
  rintro (i|i)
  · exact hp i
  · exact hq i

theorem valid_shift {p : Pattern ι} {x h : ℤ} (hp : p.Valid X (x+h)) :
    (p.shift h).Valid X x := by
  intro i
  simpa only [add_assoc, shift] using hp i

variable [Fintype ι] [Fintype κ]

def val (p : Pattern ι) (ν : ℤ → ℝ) (x : ℤ) : ℝ :=
  ∏ i, (ν (x+p.a i) + (p.c i-1))

def main (p : Pattern ι) : ℝ := ∏ i, p.c i

theorem val_join (p : Pattern ι) (q : Pattern κ) (ν : ℤ → ℝ) (x : ℤ) :
    (p.join q).val ν x = p.val ν x * q.val ν x := by
  simp [val,join,Fintype.prod_sum_type]

theorem main_join (p : Pattern ι) (q : Pattern κ) :
    (p.join q).main = p.main * q.main := by
  simp [main,join,Fintype.prod_sum_type]

theorem val_blank (ν : ℤ → ℝ) (x : ℤ) : blank.val ν x = 1 := by simp [val]
theorem main_blank : blank.main = 1 := by simp [main]

theorem val_shift (p : Pattern ι) (h : ℤ) (ν : ℤ → ℝ) (x : ℤ) :
    (p.shift h).val ν x = p.val ν (x+h) := by simp [val,shift,add_assoc]

theorem main_shift (p : Pattern ι) (h : ℤ) : (p.shift h).main = p.main := rfl

end Pattern
end ShortAP.CRT
