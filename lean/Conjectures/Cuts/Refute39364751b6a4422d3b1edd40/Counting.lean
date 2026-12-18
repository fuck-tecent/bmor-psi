import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Conjectures.Cuts.Refute39364751b6a4422d3b1edd40.Geometry

/- We use a single ultrafilter extending the events of asymptotic probability one over the even inputs. This keeps every subsequent finite choice on the same sample. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

abbrev Ω := ℕ × ℕ

def rounds (w : ℕ) : ℕ := 2^w
def width (w : ℕ) : ℕ := 4*rounds w
def degree (w : ℕ) : ℕ := 2^(rounds w)
def bottom (w : ℕ) : ℕ := 2^(degree w)

def choices (w : ℕ) : Finset ℕ :=
  (Ico (bottom w) (2*bottom w)).filter Even

theorem bottom_double (w : ℕ) : bottom w = 2^(degree w - 1) * 2 := by
  unfold bottom
  rw [←pow_succ]
  have hd : 0 < degree w := by unfold degree; positivity
  rw [Nat.sub_add_cancel hd]

theorem choices_lower (w : ℕ) : bottom w ≤ 2*(choices w).card := by
  have hd := bottom_double w
  have he : Even (bottom w) := by rw [hd,mul_two]; exact ⟨_,rfl⟩
  have h : (range (2^(degree w-1))).card ≤ (choices w).card := by
    apply card_le_card_of_injOn (fun a : ℕ => bottom w + 2*a)
    · intro a ha
      have hl := mem_range.mp ha
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right _ _,by dsimp; omega⟩,
        he.add (by exact ⟨a,by omega⟩)⟩
    · intro a _ b _ hab
      dsimp at hab
      omega
  rw [card_range] at h
  omega

theorem choices_pos (w : ℕ) : 0 < (choices w).card := by
  have := choices_lower w
  have h : 0 < bottom w := by unfold bottom; positivity
  omega

def bad (s : Set Ω) (w : ℕ) := (choices w).filter (fun n => (w,n) ∉ s)

def almostAll : Filter Ω where
  sets := {s | ∀ m : ℕ, ∀ᶠ w in atTop, m*(bad s w).card ≤ (choices w).card}
  univ_sets := by
    intro m
    exact Eventually.of_forall (by simp [bad])
  sets_of_superset := by
    intro s t hs hst m
    filter_upwards [hs m] with w hw
    have h : bad t w ⊆ bad s w := by
      intro n hn
      obtain ⟨h,h'⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨h, fun h'' => h' (hst h'')⟩
    exact (Nat.mul_le_mul_left m (card_le_card h)).trans hw
  inter_sets := by
    intro s t hs ht m
    filter_upwards [hs (2*m), ht (2*m)] with w h₁ h₂
    have h : bad (s ∩ t) w ⊆ bad s w ∪ bad t w := by
      intro n hn
      simp only [bad,mem_filter,Set.mem_inter_iff,mem_union] at *
      tauto
    have hd := Nat.mul_le_mul_left m ((card_le_card h).trans (card_union_le _ _))
    rw [Nat.mul_add] at hd
    rw [Nat.mul_assoc] at h₁ h₂
    omega

theorem almost_nonempty : almostAll.NeBot := by
  refine ⟨fun h => ?_⟩
  have h₁ := empty_mem_iff_bot.mpr h
  change ∀ m : ℕ, ∀ᶠ w in atTop, m*(bad (∅:Set Ω) w).card ≤ (choices w).card at h₁
  obtain ⟨w,hw⟩ := (h₁ 2).exists
  simp [bad] at hw
  have := choices_pos w
  omega

def usual : Ultrafilter Ω := @Ultrafilter.of Ω almostAll almost_nonempty

theorem big_event {P : Ω → Prop}
    (h : ∀ m : ℕ, ∀ᶠ w in atTop, m*((choices w).filter (fun n => ¬ P (w,n))).card ≤
      (choices w).card) : ∀ᶠ ω in usual.toFilter, P ω := by
  let _ := almost_nonempty
  exact (show ∀ᶠ ω in almostAll, P ω from h).filter_mono (Ultrafilter.of_le _)

theorem input_ok : ∀ᶠ ω in usual.toFilter, ω.2 ∈ choices ω.1 := by
  apply big_event
  intro m
  exact Eventually.of_forall fun w => by
    have h : ((choices w).filter fun n => n ∉ choices w) = ∅ := by ext; simp
    simp [h]

theorem later {P : ℕ → Prop} (h : ∀ᶠ w in atTop, P w) : ∀ᶠ ω in usual.toFilter, P ω.1 := by
  apply big_event
  intro m
  filter_upwards [h] with w hw
  simp [hw]

theorem later_ge (k : ℕ) : ∀ᶠ ω in usual.toFilter, k ≤ ω.1 := later (eventually_ge_atTop k)

theorem pick {α : Type} [Nonempty α] {P : Ω → α → Prop}
    (h : ∀ᶠ ω in usual.toFilter, ∃ a, P ω a) : ∃ f : Ω → α, ∀ᶠ ω in usual.toFilter, P ω (f ω) := by
  refine ⟨fun ω => if hh : ∃ a, P ω a then hh.choose else Classical.arbitrary _, ?_⟩
  filter_upwards [h] with ω hω
  simpa only [dite_eq_left hω] using hω.choose_spec

theorem dichotomy (P : Ω → Prop) :
    (∀ᶠ ω in usual.toFilter, P ω) ∨ ∀ᶠ ω in usual.toFilter, ¬ P ω :=
  Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => Classical.em _)

end
end Veto

/- Prices for finite data. The mass of an atypically small fibre is bounded by the sum of the bids on its values. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {α β : Type}

def pop (w : ℕ) : ℝ := (choices w).card
def freq (X : Ω → α) (w : ℕ) (a : α) : ℝ :=
  ((choices w).filter fun n => X (w,n) = a).card

theorem pop_pos (w : ℕ) : 0 < pop w := Nat.cast_pos.mpr (choices_pos w)

theorem freq_nonneg (X : Ω → α) (w : ℕ) (a : α) : 0 ≤ freq X w a := Nat.cast_nonneg _

theorem scale_sum (s : Finset α) (f : α → ℝ) (v : ℝ) :
    (∑ a ∈ s, v*f a) = v*∑ a ∈ s, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,ih,mul_add]

theorem sum_scale (s : Finset α) (f : α → ℝ) (v : ℝ) :
    (∑ a ∈ s, f a*v) = (∑ a ∈ s, f a)*v := by
  simp only [mul_comm _ v,scale_sum]

theorem freq_le (X : Ω → α) (w : ℕ) (s : Finset α) :
    ∑ a ∈ s, freq X w a ≤ pop w := by
  have hf (a : α) : freq X w a =
      ∑ n ∈ choices w, if X (w,n) = a then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  simp only [hf]
  rw [sum_comm]
  apply le_trans (b := ∑ _ ∈ choices w, (1:ℝ))
  · apply sum_le_sum
    intro n _
    rw [sum_ite_eq]
    split <;> norm_num
  · simp [pop]

theorem count_by_values (X : Ω → α) (w : ℕ) {s : Finset ℕ} (hs : s ⊆ choices w) :
    (s.card:ℝ) ≤ ∑ a ∈ s.image (fun n => X (w,n)), freq X w a := by
  have h := sum_fiberwise_of_maps_to (s := s) (g := fun n => X (w,n))
    (t := s.image (fun n => X (w,n))) (fun n hn => mem_image_of_mem _ hn)
    (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [←h]
  apply sum_le_sum
  intro a _
  apply Nat.cast_le.mpr
  apply card_le_card
  exact filter_subset_filter _ hs

theorem pay (X : Ω → α) (d : ℕ → α → ℝ)
    (hd : ∀ w (s : Finset α), (∑ a ∈ s, d w a) ≤ pop w) :
    ∀ᶠ ω in usual.toFilter, d ω.1 (X ω) ≤ (2:ℝ)^ω.1 * freq X ω.1 (X ω) := by
  apply big_event
  intro m
  filter_upwards [eventually_ge_atTop m] with w hw
  let S := (choices w).filter fun n => ¬d w (X (w,n)) ≤ (2:ℝ)^w * freq X w (X (w,n))
  let T := S.image (fun n => X (w,n))
  have he : (m:ℝ) ≤ 2^w := by exact_mod_cast hw.trans (Nat.lt_two_pow_self (n := w)).le
  have hh : (m:ℝ) * S.card ≤ pop w := by
    calc
      _ ≤ (2:ℝ)^w * ∑ a ∈ T, freq X w a := by
        exact mul_le_mul he (count_by_values X w (filter_subset _ _)) (by positivity)
          (by positivity)
      _ ≤ ∑ a ∈ T, d w a := by
        rw [←scale_sum]
        apply sum_le_sum
        intro a ha
        obtain ⟨n,hn,rfl⟩ := mem_image.mp ha
        exact (lt_of_not_ge (mem_filter.mp hn).2).le
      _ ≤ _ := hd _ _
  change m * S.card ≤ (choices w).card
  unfold pop at hh
  exact_mod_cast hh

theorem product_pay (X : Ω → α) (Y : Ω → β) :
    ∀ᶠ ω in usual.toFilter, freq X ω.1 (X ω) * freq Y ω.1 (Y ω) / pop ω.1 ≤
      (2:ℝ)^ω.1 * freq (fun z => (X z,Y z)) ω.1 (X ω,Y ω) := by
  apply pay (fun z => (X z,Y z)) (fun w p => freq X w p.1 * freq Y w p.2 / pop w)
  intro w s
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hs : s ⊆ A ×ˢ B := fun _ h => mem_product.mpr
    ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
  have hp := pop_pos w
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (by
    exact fun p _ _ => div_nonneg (mul_nonneg (freq_nonneg _ _ _) (freq_nonneg _ _ _)) hp.le))
  simp only [div_eq_mul_inv]
  rw [sum_scale, sum_product]
  simp only [scale_sum]
  rw [sum_scale, ←div_eq_mul_inv, div_le_iff₀ hp]
  exact mul_le_mul (freq_le X w A) (freq_le Y w B)
    (sum_nonneg fun _ _ => freq_nonneg _ _ _) hp.le

end
end Veto

/- Costs allow a fixed polynomial factor in the number of rounds. Their leading exponents may depend on the outcome. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {α β : Type} {X : Ω → α} {Y : Ω → β} {a b d : Ω → ℕ}

theorem conditional_pay (X : Ω → α) (Y : Ω → β) (B : ℕ → α → Finset β) :
    ∀ᶠ ω in usual.toFilter, Y ω ∈ B ω.1 (X ω) →
      freq X ω.1 (X ω) ≤ (B ω.1 (X ω)).card * ((2:ℝ)^ω.1 * freq Y ω.1 (Y ω)) := by
  let bid : ℕ → α × β → ℝ := fun w p =>
    if p.2 ∈ B w p.1 then freq X w p.1 / (B w p.1).card else 0
  have ht (w) (s : Finset (α × β)) : ∑ p ∈ s, bid w p ≤ pop w := by
    let A := s.image Prod.fst
    let D := s.image Prod.snd
    have hs : s ⊆ A ×ˢ D := fun _ h => mem_product.mpr
      ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
    have hb (p : α × β) : 0 ≤ bid w p := by
      unfold bid
      split
      · exact div_nonneg (freq_nonneg _ _ _) (by positivity)
      · exact le_rfl
    apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => hb p))
    rw [sum_product]
    apply le_trans _ (freq_le X w A)
    apply sum_le_sum
    intro x _
    change (∑ y ∈ D, if y ∈ B w x then freq X w x / (B w x).card else 0) ≤ freq X w x
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hz : (B w x).card = 0
    · simp [hz, freq_nonneg]
    · have hp : (0:ℝ) < (B w x).card := by exact_mod_cast Nat.pos_of_ne_zero hz
      have he : D.filter (· ∈ B w x) ⊆ B w x := fun _ h => (mem_filter.mp h).2
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card he))
        (div_nonneg (freq_nonneg _ _ _) hp.le)).trans_eq (mul_div_cancel₀ _ hp.ne')
  filter_upwards [pay (fun ω => (X ω,Y ω)) bid ht] with ω hω
  intro hy
  have hp : (0:ℝ) < (B ω.1 (X ω)).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,hy⟩)
  unfold bid at hω
  rw [ite_eq_left hy] at hω
  have hf : freq (fun z => (X z,Y z)) ω.1 (X ω,Y ω) ≤ freq Y ω.1 (Y ω) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    simp only [mem_filter, Prod.mk.injEq] at hn ⊢
    exact ⟨hn.1,hn.2.2⟩
  rw [mul_comm]
  exact (div_le_iff₀ hp).mp (hω.trans (mul_le_mul_of_nonneg_left hf (by positivity)))

def Cost (X : Ω → α) (a : Ω → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ ω in usual.toFilter, pop ω.1 ≤
    base^(a ω + C*(ω.1+1)) * freq X ω.1 (X ω)

def Tiny (X : Ω → α) := Cost X (fun _ => 0)

theorem Cost.relax (h : Cost X a) {D : ℕ}
    (h' : ∀ᶠ ω in usual.toFilter, a ω ≤ b ω + D*(ω.1+1)) : Cost X b := by
  obtain ⟨C,hc⟩ := h
  refine ⟨D+C,?_⟩
  filter_upwards [hc,h'] with ω he hh
  refine he.trans (mul_le_mul_of_nonneg_right (base_mono ?_) (freq_nonneg _ _ _))
  rw [add_mul D C]
  omega

theorem Cost.mono (h : Cost X a)
    (h' : ∀ᶠ ω in usual.toFilter, a ω ≤ b ω) : Cost X b :=
  h.relax (D := 0) (by simpa)

theorem Cost.congr (h : Cost X a) {X' : Ω → α}
    (h' : ∀ᶠ ω in usual.toFilter, X ω = X' ω) : Cost X' a := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+10000,?_⟩
  filter_upwards [hc,h',conditional_pay X X' (fun _ x => {x})] with ω he hh hp
  specialize hp (mem_singleton.mpr hh.symm)
  simp only [card_singleton,Nat.cast_one,one_mul] at hp
  have hb := base_pos
  calc
    _ ≤ _ := he
    _ ≤ base^(a ω+C*(ω.1+1))*(base^(10000*ω.1)*freq X' ω.1 (X' ω)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right
        (pow2_upper _) (freq_nonneg _ _ _))) (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc,←pow_add]
      exact mul_le_mul_of_nonneg_right (base_mono (by rw [add_mul C];omega)) (freq_nonneg _ _ _)

theorem Cost.map (h : Cost X a) (f : ℕ → α → β) :
    Cost (fun ω => f ω.1 (X ω)) a := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C,?_⟩
  filter_upwards [hc] with ω he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg base_pos.le _))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hs,hx⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hs,congrArg (f ω.1) hx⟩

theorem Cost.pair (h : Cost X a) (g : Cost Y b) :
    Cost (fun ω => (X ω,Y ω)) (fun ω => a ω + b ω) := by
  obtain ⟨C,hc⟩ := h
  obtain ⟨D,hd⟩ := g
  refine ⟨C+D+10000,?_⟩
  filter_upwards [hc,hd,product_pay X Y] with ω he hh hp
  have hb := base_pos
  let W := fun z => (X z,Y z)
  have hu := pop_pos ω.1
  have hm := mul_le_mul he hh hu.le (hu.le.trans he)
  rw [mul_mul_mul_comm, ←pow_add] at hm
  let e := a ω + C*(ω.1+1) + (b ω+D*(ω.1+1))
  calc
    _ = pop ω.1 * pop ω.1 / pop ω.1 := (mul_div_cancel_right₀ _ hu.ne').symm
    _ ≤ base^e * (freq X ω.1 (X ω)*freq Y ω.1 (Y ω) / pop ω.1) := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right hm hu.le
    _ ≤ base^e * (base^(10000*ω.1) * freq W ω.1 (W ω)) :=
      mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right
        (pow2_upper _) (freq_nonneg _ _ _))) (by positivity)
    _ ≤ _ := by
      rw [←mul_assoc,←pow_add]
      refine mul_le_mul_of_nonneg_right (base_mono ?_) (freq_nonneg _ _ _)
      unfold e
      simp only [add_mul]
      omega

end
end Veto

/- Combining descriptions and allowing a bounded number of small parameters. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {α β γ : Type} {X : Ω → α} {Y : Ω → β} {a b d : Ω → ℕ}

theorem Cost.image₂ (h : Cost X a) (g : Cost Y b) (f : ℕ → α → β → γ) :
    Cost (fun ω => f ω.1 (X ω) (Y ω)) (fun ω => a ω + b ω) :=
  (h.pair g).map (fun w p => f w p.1 p.2)

theorem Cost.withTiny (h : Cost X a) (g : Tiny Y) (f : ℕ → α → β → γ) :
    Cost (fun ω => f ω.1 (X ω) (Y ω)) a :=
  h.image₂ g f

theorem Tiny.pair (h : Tiny X) (g : Tiny Y) : Tiny (fun ω => (X ω, Y ω)) :=
  Cost.pair h g

theorem Tiny.map (h : Tiny X) (f : ℕ → α → β) :
    Tiny (fun ω => f ω.1 (X ω)) := Cost.map h f

theorem Tiny.congr (h : Tiny X) {X' : Ω → α}
    (he : ∀ᶠ ω in usual.toFilter, X ω = X' ω) : Tiny X' := Cost.congr h he

theorem Tiny.param (f : ℕ → α) : Tiny (fun ω => f ω.1) := by
  refine ⟨0,?_⟩
  apply Eventually.of_forall
  intro ω
  simp [freq,pop]

theorem Tiny.const (x : α) : Tiny (fun _ => x) := Tiny.param fun _ => x

theorem Cost.zero (h : Tiny X) (a : Ω → ℕ) : Cost X a :=
  Cost.mono h (Eventually.of_forall fun _ => Nat.zero_le _)

theorem Cost.booklet (h : Cost X a) (B : ℕ → α → Finset β) {D : ℕ}
    (hm : ∀ᶠ ω in usual.toFilter, Y ω ∈ B ω.1 (X ω))
    (hs : ∀ᶠ ω in usual.toFilter, ((B ω.1 (X ω)).card:ℝ) ≤
      base^(b ω + D*(ω.1+1))) :
    Cost Y (fun ω => a ω+b ω) := by
  obtain ⟨C,hc⟩ := h
  refine ⟨C+D+10000,?_⟩
  filter_upwards [hm,hs,hc,conditional_pay X Y B] with ω he hl hh hp
  have hb := base_pos
  have hf := freq_nonneg Y ω.1 (Y ω)
  calc
    _ ≤ _ := hh
    _ ≤ base^(a ω+C*(ω.1+1)) *
          (base^(b ω+D*(ω.1+1))*(base^(10000*ω.1)*freq Y ω.1 (Y ω))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (hp he).trans
      apply mul_le_mul hl _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow2_upper _) hf
    _ ≤ _ := by
      rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add]
      apply mul_le_mul_of_nonneg_right _ hf
      apply base_mono
      simp only [add_mul]
      omega

theorem Tiny.booklet (h : Tiny X) (B : ℕ → α → Finset β) {D : ℕ}
    (hm : ∀ᶠ ω in usual.toFilter, Y ω ∈ B ω.1 (X ω))
    (hs : ∀ᶠ ω in usual.toFilter, ((B ω.1 (X ω)).card:ℝ) ≤
      base^(b ω + D*(ω.1+1))) : Cost Y b := by
  simpa using Cost.booklet h B hm hs

theorem direct_book (B : ℕ → Finset β) {D : ℕ}
    (hm : ∀ᶠ ω in usual.toFilter, Y ω ∈ B ω.1)
    (hs : ∀ᶠ ω in usual.toFilter, ((B ω.1).card:ℝ) ≤ base^(b ω + D*(ω.1+1))) :
    Cost Y b :=
  (Tiny.const ()).booklet (fun w _ => B w) hm hs

theorem Tiny.bounded {z : Ω → ℕ} {k : ℕ}
    (h : ∀ᶠ ω in usual.toFilter, z ω ≤ k * rounds ω.1) : Tiny z := by
  apply direct_book (D := 10000*(k+2)) (fun w => range (k*rounds w+1))
  · filter_upwards [h] with ω hw
    exact mem_range.mpr (Nat.lt_succ_of_le hw)
  · apply Eventually.of_forall
    intro ω
    rw [card_range,zero_add]
    apply le_trans _ (pow2_upper ((k+2)*(ω.1+1)) |>.trans_eq (by rw [mul_assoc]))
    have he : k*rounds ω.1+1 ≤ 2^((k+2)*(ω.1+1)) := by
      calc
        _ ≤ (k+1) * 2^ω.1 := by
          unfold rounds
          rw [Nat.succ_mul]
          have := Nat.two_pow_pos ω.1
          omega
        _ ≤ 2^(k+1) * 2^ω.1 :=
          Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ ≤ _ := by
          rw [←pow_add]
          apply Nat.pow_le_pow_right (by decide)
          rw [add_mul]
          nlinarith
    exact_mod_cast he

theorem Tiny.bool (v : Ω → Bool) : Tiny v := by
  have h : Tiny (fun ω => (v ω).toNat) := by
    apply Tiny.bounded (k := 1)
    apply Eventually.of_forall
    intro ω
    have hp : 0 < rounds ω.1 := Nat.two_pow_pos _
    cases v ω <;> simp
    omega
  refine (h.map (fun _ n => decide (n = 1))).congr ?_
  exact Eventually.of_forall fun ω => by cases v ω <;> rfl

theorem Tiny.of_le {x y : Ω → ℕ} {k : ℕ}
    (h : ∀ᶠ ω in usual.toFilter, x ω ≤ y ω)
    (g : ∀ᶠ ω in usual.toFilter, y ω ≤ k * rounds ω.1) : Tiny x := by
  apply Tiny.bounded (k := k)
  filter_upwards [h,g] with _ he ge
  exact he.trans ge

theorem Tiny.small {x : Ω → ℕ}
    (h : ∀ᶠ ω in usual.toFilter, x ω ≤ rounds ω.1) : Tiny x := by
  exact Tiny.bounded (k := 1) (by simpa using h)

theorem Tiny.index {x : Ω → ℕ}
    (h : ∀ᶠ ω in usual.toFilter, x ω ≤ width ω.1) : Tiny x :=
  Tiny.bounded (k := 4) h

theorem Tiny.time : Tiny (fun ω : Ω => ω.1+5) := by
  apply Tiny.bounded (k := 5)
  apply Eventually.of_forall
  intro ω
  have := Nat.lt_two_pow_self (n := ω.1)
  unfold rounds
  omega

end
end Veto

/- A bounded number of fields can be described separately, even if their labels depend on the input. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {α β : Type} {K : ℕ}

theorem Cost.collect [Nonempty α] [DecidableEq β]
    (F : Ω → Finset α) (v : Ω → α → β) (a : Ω → α → ℕ)
    (hk : ∀ᶠ ω in usual.toFilter, (F ω).card ≤ K)
    (hf : ∀ i : Ω → α, (∀ᶠ ω in usual.toFilter, i ω ∈ F ω) →
      Cost (fun ω => v ω (i ω)) (fun ω => a ω (i ω))) :
    Cost (fun ω => (F ω).image (v ω)) (fun ω => ∑ j ∈ F ω, a ω j) := by
  induction K generalizing F with
  | zero =>
    apply Cost.zero
    apply (Tiny.const (∅ : Finset β)).congr
    filter_upwards [hk] with ω h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), image_empty]
  | succ K ih =>
    rcases dichotomy (fun ω => (F ω).Nonempty) with h|h
    · obtain ⟨i,hi⟩ := pick (P := fun ω x => x ∈ F ω) h
      let G (ω : Ω) := (F ω).erase (i ω)
      have hg : ∀ᶠ ω in usual.toFilter, (G ω).card ≤ K := by
        filter_upwards [hk,hi] with ω h₁ h₂
        unfold G
        rw [card_erase_of_mem h₂]
        omega
      have h₁ := ih G hg (fun j hj => hf j (by
        filter_upwards [hj] with ω h'
        exact mem_of_mem_erase h'))
      have h₂ := hf i hi
      have ha := h₁.image₂ h₂ (fun _ s b => insert b s)
      refine (ha.congr ?_).mono ?_
      · filter_upwards [hi] with ω h'
        unfold G
        rw [←image_insert,insert_erase h']
      · filter_upwards [hi] with ω h'
        exact (sum_erase_add _ _ h').le
    · apply Cost.zero
      apply (Tiny.const (∅ : Finset β)).congr
      filter_upwards [h] with ω h'
      rw [not_nonempty_iff_eq_empty.mp h',image_empty]

theorem Tiny.set [Nonempty α] (S : Ω → Finset α)
    (hk : ∀ᶠ ω in usual.toFilter, (S ω).card ≤ K)
    (hf : ∀ i : Ω → α, (∀ᶠ ω in usual.toFilter, i ω ∈ S ω) → Tiny i) :
    Tiny S := by
  have h := Cost.collect S (fun _ a => a) (fun _ _ => 0) hk hf
  simpa [Tiny] using h

theorem Tiny.zone {V : Ω → Zone}
    (hk : ∀ᶠ ω in usual.toFilter, (V ω).card ≤ K)
    (hv : ∀ᶠ ω in usual.toFilter, ∀ e ∈ V ω, e.1 ≤ width ω.1 ∧ e.2 ≤ width ω.1) :
    Tiny V := by
  apply Tiny.set _ hk
  intro i hi
  have hl : Tiny (fun ω => (i ω).1) := by
    apply Tiny.index
    filter_upwards [hv,hi] with ω g h
    exact (g _ h).1
  have hr : Tiny (fun ω => (i ω).2) := by
    apply Tiny.index
    filter_upwards [hv,hi] with ω g h
    exact (g _ h).2
  exact hl.pair hr

theorem Tiny.union [DecidableEq α] {F G : Ω → Finset α} (h : Tiny F) (g : Tiny G) :
    Tiny (fun ω => F ω ∪ G ω) :=
  (h.pair g).map (fun _ p => p.1 ∪ p.2)

theorem Cost.union [DecidableEq α] {F G : Ω → Finset α} {a b : Ω → ℕ}
    (h : Cost F a) (g : Cost G b) :
    Cost (fun ω => F ω ∪ G ω) (fun ω => a ω + b ω) :=
  h.image₂ g (fun _ s t => s ∪ t)

theorem Tiny.elem {F : Ω → Finset α} {X : Ω → α} (h : Tiny F)
    (hm : ∀ᶠ ω in usual.toFilter, X ω ∈ F ω)
    (hk : ∀ᶠ ω in usual.toFilter, (F ω).card ≤ K) : Tiny X := by
  apply h.booklet (D := 10000*K) (fun _ s => s) hm
  filter_upwards [hk] with ω he
  apply le_trans (b := (2:ℝ)^K)
  · exact_mod_cast he.trans Nat.lt_two_pow_self.le
  · exact (pow2_upper K).trans (base_mono (by rw [Nat.mul_succ];omega))

end
end Veto

/- Encoding a block of digits with its length and signed weight. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

def cap (w : ℕ) : ℕ := w+5

theorem cap_ok {w t : ℕ} (h : t ≤ rounds w) : t+8 < 2 ^ cap w := by
  unfold cap
  rw [pow_add, show 2 ^ 5 = (32:ℕ) by decide]
  unfold rounds at h
  have := Nat.two_pow_pos w
  omega

theorem cap_le (w : ℕ) : cap w ≤ 5 * rounds w := by
  have := Nat.lt_two_pow_self (n := w)
  unfold cap rounds
  omega

theorem weight_bound (i j : ℕ) (x : ℤ) : weight i j x ≤ j - i := by
  let y := slice i j x
  have hp : (0:ℤ) < 2^(j-i) := by positivity
  have hu : y < 2^(j-i) := Int.emod_lt_of_pos _ hp
  have hd : 0 ≤ y := Int.emod_nonneg _ hp.ne'
  have hw : y.natAbs < 2^(j-i) := by
    have h' : (y.natAbs:ℤ) < 2^(j-i) := by omega
    exact_mod_cast h'
  unfold weight
  apply Nat.find_min'
  refine ⟨y,Light.short hw,?_⟩
  simp [y,slice,Int.ModEq]

theorem compressed {A : ℝ} {m d w : ℕ} (h : A ≤ 4*base^m*base^d) :
    A ≤ base^(m+d+20000*(w+1)) := by
  have hx : (4:ℝ) ≤ base^(20000*(w+1)) := by
    have : (4:ℝ) = 2^2 := by norm_num
    rw [this]
    exact (pow2_upper 2).trans (base_mono (by omega))
  apply h.trans
  rw [pow_add,pow_add, mul_comm _ (base^(20000*(w+1))), ←mul_assoc]
  have hb := base_pos
  gcongr

theorem sum_times {α : Type} (F : Finset α) (f : α → ℕ) (a : ℕ) :
    (∑ i ∈ F, a*f i) = a*(∑ i ∈ F, f i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F he ih => rw [sum_insert he,sum_insert he,ih, mul_add]

variable {a b K : ℕ} {x : Ω → ℤ} {i j u : Ω → ℕ}

theorem Tiny.weight (gi : ∀ᶠ ω in usual.toFilter, j ω ≤ width ω.1)
    (i : Ω → ℕ) (x : Ω → ℤ) : Tiny (fun ω => Veto.weight (i ω) (j ω) (x ω)) := by
  apply Tiny.index
  filter_upwards [gi] with ω hω
  exact (weight_bound _ _ _).trans ((Nat.sub_le _ _).trans hω)

theorem cost_slice (p : Valid a b) (x : Ω → ℤ)
    (hi : ∀ᶠ ω in usual.toFilter, i ω ≤ j ω)
    (hj : ∀ᶠ ω in usual.toFilter, j ω ≤ width ω.1) :
    Cost (fun ω => (i ω, slice (i ω) (j ω) (x ω)))
      (fun ω => a*(j ω-i ω)+b*weight (i ω) (j ω) (x ω)) := by
  have hI : Tiny i := Tiny.of_le hi (k := 4) hj
  have hn : Tiny (fun ω => j ω-i ω) := by
    apply Tiny.index
    filter_upwards [hj] with ω he
    exact (Nat.sub_le _ _).trans he
  have hh := hn.pair (Tiny.weight hj i x)
  have hr : Cost (fun ω => slice (i ω) (j ω) (x ω))
      (fun ω => a*(j ω-i ω)+b*weight (i ω) (j ω) (x ω)) := by
    apply hh.booklet (D := 20000) (fun _ q => book q.1 q.2)
    · exact Eventually.of_forall fun _ => slice_book _ _ _
    · apply Eventually.of_forall
      intro ω
      apply compressed
      rw [pow_mul,pow_mul]
      apply (book_card p _ _).trans
      have hb := base_pos
      gcongr
      norm_num
  exact hr.withTiny hI (fun _ v e => (e,v))

theorem cost_high (p : Valid a b) (x : Ω → ℤ)
    (hi : ∀ᶠ ω in usual.toFilter, i ω ≤ j ω)
    (hj : ∀ᶠ ω in usual.toFilter, j ω ≤ width ω.1)
    (hu : ∀ᶠ ω in usual.toFilter, u ω ≤ rounds ω.1)
    (hn : ∀ᶠ ω in usual.toFilter, Near (j ω) (x ω) (2^(i ω)*2^(cap ω.1+u ω))) :
    Cost (fun ω => (i ω, slice (i ω) (j ω) (x ω)))
      (fun ω => a*u ω+b*weight (i ω) (j ω) (x ω)) := by
  have hI : Tiny i := Tiny.of_le hi (k := 4) hj
  have hJ := Tiny.index hj
  have ht := (hI.pair hJ).pair ((Tiny.small hu).pair (Tiny.weight hj i x))
  have hr : Cost (fun ω => slice (i ω) (j ω) (x ω))
      (fun ω => a*(cap ω.1+u ω+1)+b*weight (i ω) (j ω) (x ω)) := by
    apply ht.booklet (D := 20000) (fun w q => window (q.1.2-q.1.1) (cap w+q.2.1+1) q.2.2)
    · filter_upwards [hi,hn] with ω he hh
      exact slice_window he hh
    · apply Eventually.of_forall
      intro ω
      apply compressed
      rw [pow_mul,pow_mul]
      exact window_card p _ _ _
  apply (hr.withTiny hI (fun _ v e => (e,v))).relax (D := 6*a)
  apply Eventually.of_forall
  intro ω
  unfold cap
  simp only [mul_add,mul_one,mul_assoc]
  nlinarith [Nat.zero_le (a*ω.1)]

end
end Veto

/- Adding the charges for the three classes of bit intervals. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

variable {a b d e u y K : ℕ} {x : Ω → ℤ} {S : Ω → Zone} {F E : Ω → Finset ℕ}
    {t r s : Ω → ℕ} {h : Ω → ℕ → ℕ}

theorem cost_packet (p : Valid a b) (x : Ω → ℤ)
    (hk : ∀ᶠ ω in usual.toFilter, (S ω).card ≤ K)
    (hf : ∀ᶠ ω in usual.toFilter, F ω ⊆ cuts (width ω.1) (S ω)) :
    Cost (fun ω => packet (width ω.1) (S ω) (x ω) (F ω))
      (fun ω => a * spanLen (width ω.1) (S ω) (F ω) +
        b * mass (width ω.1) (S ω) (x ω) (F ω)) := by
  have hl : ∀ᶠ ω in usual.toFilter, (F ω).card ≤ 2*K := by
    filter_upwards [hk,hf] with ω hh he
    exact (card_le_card he).trans ((cuts_card _ _).trans (Nat.mul_le_mul_left _ hh))
  unfold packet spanLen mass priceAt
  simp only [←sum_times,←sum_add_distrib]
  apply Cost.collect _ _ _ hl
  intro i hi
  apply cost_slice p
  · filter_upwards [hi,hf] with ω he hh
    exact (lt_edge (hh he)).le
  · exact Eventually.of_forall fun _ => edge_le _ _ _

theorem cost_gaps (p : Valid a b) (x : Ω → ℤ)
    (hk : ∀ᶠ ω in usual.toFilter, (S ω).card ≤ K)
    (hu : ∀ᶠ ω in usual.toFilter, ∀ i ∈ gaps (width ω.1) (S ω),
        h ω i ≤ rounds ω.1 ∧
        Near (edge (width ω.1) (S ω) i) (x ω) (2^i*2^(cap ω.1+h ω i))) :
    Cost (fun ω => packet (width ω.1) (S ω) (x ω) (gaps (width ω.1) (S ω)))
      (fun ω => a * (∑ i ∈ gaps (width ω.1) (S ω), h ω i) +
        b * mass (width ω.1) (S ω) (x ω) (gaps (width ω.1) (S ω))) := by
  have hl : ∀ᶠ ω in usual.toFilter, (gaps (width ω.1) (S ω)).card ≤ K := by
    filter_upwards [hk] with ω he
    exact (gaps_card _ _).trans he
  unfold packet mass priceAt
  simp only [←sum_times,←sum_add_distrib]
  apply Cost.collect _ _ _ hl
  intro i hi
  apply cost_high p
  · filter_upwards [hi] with ω he
    exact (lt_edge (mem_sdiff.mp he).1).le
  · exact Eventually.of_forall fun _ => edge_le _ _ _
  · filter_upwards [hi,hu] with ω he hh
    exact (hh _ he).1
  · filter_upwards [hi,hu] with ω he hh
    exact (hh _ he).2

theorem combined_bound {L T C R U : ℕ} {V : Zone} {H : ℕ → ℕ} {A B : Finset ℕ} {z : ℤ}
    (g : Diagram L T C K R U V A B H z) (x y a d : ℕ) :
    a * spanLen L V A + x * mass L V z A +
      (d * spanLen L V B + (x+K*y)*mass L V z B) +
      (y*(∑ i ∈ gaps L V, H i)+(x+(K-1)*y)*mass L V z (gaps L V)) ≤
    a*R + d*U + (x+K*y)*allowance K T C := by
  have hl := Nat.mul_le_mul_left a g.large
  have hr := Nat.mul_le_mul_left d g.small
  have hw := Nat.mul_le_mul_left x g.total
  have hc := Nat.mul_le_mul_left y g.charges
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add hl hr)
    (Nat.add_le_add hw hc) |>.trans_eq (by ring))
  exact le_of_eq (by ring)

theorem cost_diagram (pa : Valid a u) (pb : Valid d (u+K*y)) (ph : Valid y (u+(K-1)*y))
    (hs : Tiny S) (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hd : ∀ᶠ ω in usual.toFilter,
      Diagram (width ω.1) (t ω) (cap ω.1) K (r ω) (s ω) (S ω) (F ω) (E ω) (h ω) (x ω)) :
    Cost (fun ω => x ω % 2^(width ω.1))
      (fun ω => a*r ω + d*s ω + (u+K*y)*t ω) := by
  have hk := hd.mono (fun _ g => g.limit)
  have ha := cost_packet (F := F) pa x hk (by
    filter_upwards [hd] with ω g
    rw [←g.split]
    exact subset_union_left.trans subset_union_left)
  have hb := cost_packet (F := E) pb x hk (by
    filter_upwards [hd] with ω g
    rw [←g.split]
    exact subset_union_right.trans subset_union_left)
  have hg := cost_gaps (h := h) ph x hk (by
    filter_upwards [hd,ht] with ω g he
    exact fun i hi => ⟨((g.bound _ hi).1).trans he, (g.bound _ hi).2⟩)
  have hp := ((ha.union hb).union hg).withTiny hs (fun w f v => readPacket (width w) v f)
  apply (hp.congr (hd.mono fun _ g => g.read_back)).relax (D := (u+K*y)*(2+10*K))
  filter_upwards [hd] with ω g
  apply (combined_bound g u y a d).trans
  have hu : allowance K (t ω) (cap ω.1) ≤ t ω + (2+10*K)*(ω.1+1) := by
    unfold allowance cap
    nlinarith
  apply (Nat.add_le_add_left (Nat.mul_le_mul_left (u+K*y) hu) _).trans_eq
  ring

end
end Veto

/- Concrete bounds for clouds started by two, three, or four distinct hits. -/
namespace Veto
open Finset

open Filter
open scoped Classical
noncomputable section

theorem wide_price (u : ℕ) : Valid 10000 u := by
  refine ⟨one_base _,one_base _,?_⟩
  have h := base_hi
  calc
    (2:ℝ)+base^10000*base^u ≤ base^10000*base^u+base^10000*base^u := by
      apply add_le_add_left
      exact h.trans (by simpa using mul_le_mul_of_nonneg_left (one_base u) (one_base 10000 |>.trans'
        zero_le_one))
    _ = 2*(base^10000*base^u) := (two_mul _).symm
    _ ≤ base^10000*(base^10000*base^u) := mul_le_mul_of_nonneg_right h
      (mul_nonneg (zero_le_one.trans (one_base _)) (zero_le_one.trans (one_base _)))
    _ = _ := by rw [←mul_assoc, sq]

variable {a d u y K : ℕ} {A B : Ω → Zone} {x : Ω → ℤ} {r s t : Ω → ℕ}

theorem cost_cloud (pa : Valid a u) (pb : Valid d (u+K*y)) (ph : Valid y (u+(K-1)*y))
    (ha : Tiny A) (hb : Tiny B)
    (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hg : ∀ᶠ ω in usual.toFilter, Cloud (width ω.1) (t ω) (A ω) (B ω) (x ω))
    (hk : ∀ᶠ ω in usual.toFilter, (A ω ∪ B ω).card ≤ K)
    (hr : ∀ᶠ ω in usual.toFilter, (ink (A ω)).card ≤ r ω ∧
      (ink (B ω)).card ≤ r ω ∧ (r ω ≤ s ω ∨ A ω = B ω)) :
    Cost (fun ω => x ω % 2^(width ω.1)) (fun ω => a*r ω+d*s ω+(u+K*y)*t ω) := by
  have hh : ∀ᶠ ω in usual.toFilter, ∃ F E h,
      Diagram (width ω.1) (t ω) (cap ω.1) K (r ω) (s ω) (A ω ∪ B ω) F E h (x ω) := by
    filter_upwards [ht,hg,hk,hr] with ω h₁ g h₂ h₃
    exact g.diagram (cap_ok h₁) h₂ h₃.1 h₃.2.1 h₃.2.2
  obtain ⟨F,hF⟩ := pick hh
  obtain ⟨E,hE⟩ := pick hF
  obtain ⟨h,hd⟩ := pick hE
  exact cost_diagram pa pb ph (ha.union hb) ht hd

theorem cost_flat (pa : Valid a u) (ph : Valid y (u+(K-1)*y))
    (ha : Tiny A) (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hg : ∀ᶠ ω in usual.toFilter, Cloud (width ω.1) (t ω) (A ω) (A ω) (x ω))
    (hk : ∀ᶠ ω in usual.toFilter, (A ω).card ≤ K)
    (hr : ∀ᶠ ω in usual.toFilter, (ink (A ω)).card ≤ r ω) :
    Cost (fun ω => x ω % 2^(width ω.1)) (fun ω => a*r ω+(u+K*y)*t ω) := by
  apply (cost_cloud (s := fun _ => 0) (r := r) pa (wide_price _) ph ha ha ht hg
    (by simpa using hk) (hr.mono fun _ h => ⟨h,h,Or.inr rfl⟩)).mono
  exact Eventually.of_forall fun _ => by simp

theorem price_pair (ha : Tiny A) (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hg : ∀ᶠ ω in usual.toFilter, Cloud (width ω.1) (t ω) (A ω) (A ω) (x ω))
    (hk : ∀ᶠ ω in usual.toFilter, (A ω).card ≤ 2)
    (hr : ∀ᶠ ω in usual.toFilter, (ink (A ω)).card ≤ 2) :
    Cost (fun ω => x ω % 2^(width ω.1)) (fun ω => 15240*t ω) := by
  apply (cost_flat (K := 2) (r := fun _ => 2) rate0 pair_rate ha ht hg hk hr).relax
    (D := 20000)
  apply Eventually.of_forall
  intro ω
  change 20000 + 15240*t ω ≤ _
  omega

theorem price_three (ha : Tiny A) (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hg : ∀ᶠ ω in usual.toFilter, Cloud (width ω.1) (t ω) (A ω) (A ω) (x ω))
    (hk : ∀ᶠ ω in usual.toFilter, (A ω).card ≤ 4)
    (hr : ∀ᶠ ω in usual.toFilter, (ink (A ω)).card ≤ r ω) :
    Cost (fun ω => x ω % 2^(width ω.1)) (fun ω => 6204*r ω+27649*t ω) :=
  cost_flat (K := 4) (y := 3722) rate12761 rate23927 ha ht hg hk hr

theorem price_four (ha : Tiny A) (hb : Tiny B)
    (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hg : ∀ᶠ ω in usual.toFilter, Cloud (width ω.1) (t ω) (A ω) (B ω) (x ω))
    (hk : ∀ᶠ ω in usual.toFilter, (A ω ∪ B ω).card ≤ 6)
    (hr : ∀ᶠ ω in usual.toFilter, (ink (A ω)).card ≤ r ω ∧ (ink (B ω)).card ≤ r ω) :
    Cost (fun ω => x ω % 2^(width ω.1))
      (fun ω => 2888*r ω+1586*r ω+39480*t ω) :=
  cost_cloud (K := 6) (y := 1770) rate28860 rate39480 rate37710 ha hb ht hg hk
    (hr.mono fun _ hh => ⟨hh.1,hh.2,Or.inl le_rfl⟩)

theorem price_last (ha : Tiny A) (ht : ∀ᶠ ω in usual.toFilter, t ω ≤ rounds ω.1)
    (hg : ∀ᶠ ω in usual.toFilter, Cloud (width ω.1) (t ω) (A ω) (A ω) (x ω))
    (hk : ∀ᶠ ω in usual.toFilter, (A ω).card ≤ 6)
    (hr : ∀ᶠ ω in usual.toFilter, (ink (A ω)).card ≤ r ω) :
    Cost (fun ω => x ω % 2^(width ω.1)) (fun ω => 3466*r ω+37470*t ω) :=
  cost_flat (K := 6) (y := 2020) rate25350 rate35450 ha ht hg hk hr

end
end Veto
