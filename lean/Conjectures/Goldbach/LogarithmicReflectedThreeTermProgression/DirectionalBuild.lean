import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalMass
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.LongPairs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTMass
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTShift
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.ShortScales
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.DirectionalCover

/-! Apply uniform arithmetic estimates on the common support of the two directional shifts. -/
noncomputable section
namespace ShortAP
open Finset Filter
open scoped BigOperators Classical

theorem Long.cutPair {X : ℕ} {J : Finset ℤ} (hj : Long X J) (d : ℤ) :
    Long X (Directional.cutPair J d) := by
  simpa only [Directional.cutPair, Decouple.pairs, sub_eq_add_neg] using hj.pairs (-d)

namespace Directional

private def localize (X : ℕ) (g : ℤ → ℝ) (x : ℤ) := if Within X x then g x else 0

private theorem loc_eq {X : ℕ} {x : ℤ} (g : ℤ → ℝ) (hx : Within X x) :
    localize X g x = g x := ite_eq_left hx

theorem test_of_scheme (R : ℕ) {ε δ : ℝ} (hδ : 0 < δ)
    (h : ∀ {m a b : ℕ} (p : Scheme m a b), p.C = 2^200 → p.Variance δ →
      lossOne p.q p.L p.A p.B p.r p.s ≤ δ → lossTwo p.q p.L p.A p.B p.r p.s ≤ δ →
      TestBound p.q p.A p.B p.W p.ν p.f p.E p.J p.Z ε) :
    ∀ᶠ X : ℕ in atTop, ∀ {m a b q : ℕ} {ν : ℤ → ℝ} {E J Y : Finset ℤ}
      {A : Vec m → Fin a → ℤ} {B : Vec m → Fin b → ℤ} {r s : ℤ},
      m ≤ 4 → a ≤ 2 → b ≤ 4 → |r| ≤ 2 → |s| ≤ 2 → q.Prime → 20*q*W X ≤ H X →
      lossOne q (L X:ℝ) A B r s ≤ δ → lossTwo q (L X:ℝ) A B r s ≤ δ →
      LinearShift A r → LinearShift B s →
      (∀ l ∈ box m q, ∀ i, |A l i| ≤ 10*(q:ℤ)) →
      (∀ l ∈ box m q, ∀ i, |B l i| ≤ 10*(q:ℤ)) →
      Sieve X ν → Long X J → Long X Y →
      (∀ x ∈ J, (X:ℤ) ≤ 4*x ∧ 10*x ≤ 19*(X:ℤ)) →
      (∀ n ∈ E, ∀ x ∈ J, n-x ∈ Y) →
      (X:ℝ) ≤ (E.card:ℝ) * (L X:ℝ)^R → (∀ n ∈ E, |n| ≤ 2*(X:ℤ)) →
      TestBound q A B (W X) ν (f X) E J (Z X) ε
    := by
  filter_upwards [eventually_ge_atTop 1, L_tendsto.eventually (eventually_ge_atTop 1),
    eventually_H_le, crt_mass, crt_shift R (pow_pos hδ 2)] with X hx hl hh hm hv
  intro m a b q ν E J Y A B r s hm4 ha hb hr hs hq hu ho ht hA hB hA' hB' hν hj hy hj' hY he hE
  obtain ⟨U,hU,hw,hc⟩ := cover_exists hx hh hu hj hj'
  have hju (x : ℤ) (hx : x ∈ J) : x ∈ U := by
    have h0 : (0:ℤ) ∈ segment q := mem_Ico.mpr ⟨le_rfl,by exact_mod_cast hq.pos⟩
    simpa only [mul_zero, add_zero] using hc r hr 0 h0 x hx
  have hbnd (i : ℤ) (hi : |i| ≤ 20*(q:ℤ)) : ((W X:ℤ)*i).natAbs ≤ L X^8 := by
    have him := abs_le.mp (short_mul_le hu hi)
    have hk : ((W X:ℤ)*i).natAbs ≤ H X := by omega
    exact hk.trans (Nat.pow_le_pow_right hl (by decide))
  have hne : E.Nonempty := by
    by_contra hz
    rw [not_nonempty_iff_eq_empty.mp hz, card_empty, Nat.cast_zero, zero_mul] at he
    exact (not_lt_of_ge he) (by exact_mod_cast hx)
  have hZ : 0 < Z X := by
    have hw' := W_pos X
    unfold Z
    positivity
  let p : Scheme m a b := {
    q := q, W := W X, r := r, s := s, A := A, B := B
    ν := localize X ν, f := localize X (f X)
    E := E, J := J, U := U, Y := Y, Z := Z X, L := L X, C := 2^200
    mq := hm4, na := ha, nb := hb, hq := hq.pos, hr := hr, hs := hs
    hA := hA, hB := hB, aShort := hA', bShort := hB'
    hf := by
      intro x
      unfold localize
      split
      · exact f_nonneg X x
      · exact le_rfl
    hν := by
      intro x
      unfold localize
      split
      · next hx => exact (hν.2 x hx.1 hx.2).2.1
      · exact le_rfl
    hZ := hZ, hC := by positivity
    hE := hne, hY := hy.2, hsub := hY, hR := hc r hr, hS := hc s hs
    mass := by
      intro ι _ _ hi F hF
      have had (x) (hx : x ∈ U) (i) := (hw x hx).2 _ (hF i)
      refine le_trans ?_ (hm hν hi F (fun i => hbnd _ (hF i)) hU had)
      refine le_of_eq (sum_congr rfl fun x hx => prod_congr rfl fun i _ => ?_)
      rw [loc_eq ν (had x hx i)] }
  have hvar : p.Variance δ := by
    intro l hl u v hu hv' hi
    let F := formsS2 A B r s l u v
    have hF : ∀ i, |F i| ≤ 20*(q:ℤ) :=
      p.short_two hu hv' hl
    have hcb : Fintype.card (Bool × Bool ⊕ Bool × Fin a ⊕ Bool × Fin b) ≤ 16 := by
      simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
      omega
    have hjp : Long X (p.overlap u v) := (hj.cutPair _).cutPair _
    have hg (x) (hx : x ∈ p.overlap u v) (i) : Within X (x + W X * F i) :=
      (hw x (hju x (mem_filter.mp (mem_filter.mp hx).1).1)).2 _ (hF i)
    have hs' := hv hν hcb F (fun i => hbnd _ (hF i)) hi (tag a b) (tag_ne a b) hjp hg he hE hy
    refine le_trans ?_ hs'
    refine le_of_eq (sum_congr rfl fun y _ => congrArg (fun t : ℝ => t^2)
       (expect_congr rfl fun n _ => ?_))
    by_cases hg' : n-y ∈ p.overlap u v
    · rw [ite_eq_left hg',ite_eq_left hg']
      refine prod_congr rfl fun i _ => ?_
      change (if i ∈ tag a b then localize X ν (n-y+W X*F i)-1
        else localize X ν (n-y+W X*F i)) = _
      rw [loc_eq ν (hg _ hg' i)]
    · rw [ite_eq_right hg',ite_eq_right hg']
  have tested := h p rfl hvar ho ht
  intro D hd hd'
  refine le_trans ?_ (tested D hd hd')
  refine le_of_eq (congrArg abs (expect_congr rfl fun l hl =>
    expect_congr rfl fun n _ => congrArg (fun t => t / Z X)
      (sum_congr rfl fun x hx => ?_)))
  have hxw := hw x (hju x hx)
  have heq {d : ℕ} (G : Fin d → ℤ) (hG : ∀ i, |G i| ≤ 10*(q:ℤ)) :
      (∏ i, localize X (f X) (x + W X * G i)) = ∏ i, f X (x + W X * G i) := by
    refine prod_congr rfl fun i _ => loc_eq _ (hxw.2 _ ?_)
    have := hG i
    omega
  change target A B (W X) ν (f X) l x * D l (n-x) =
    target A B (W X) (localize X ν) (localize X (f X)) l x * D l (n-x)
  unfold target
  rw [loc_eq ν hxw.1,heq (A l) (hA' _ hl),heq (B l) (hB' _ hl)]

end Directional
end ShortAP
