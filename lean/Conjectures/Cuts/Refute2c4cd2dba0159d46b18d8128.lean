import Mathlib
import Main

namespace FWindow
noncomputable section

def good (Y : ℕ) (P : Finset ℕ) :=
  (Finset.Icc (Y+2) (2*Y-1)).filter (fun m => Squarefree m ∧ ∀ p ∈ P, ¬p ∣ m)

def va (a q : ℕ) : ℝ := if q = 0 then 0 else (if Squarefree q then 1 else 0) *
    ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 * (if Nat.Coprime q a then 1 else 0)

def v1 (q : ℕ) : ℝ := if q = 0 then 0 else (if Squarefree q then 1 else 0) *
    ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2

def window (a H n : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc (n+1) (n+H), (va a q - v1 q)

def gap (a H n : ℕ) : ℝ := window a H n - window a H (n+H)

def starts (X H : ℕ) := Finset.Ico X (2*X-H)

def Target (C : ℝ) (ca : ℕ → ℝ) : Prop :=
  ∀ (X H : ℝ) (a : ℕ), 2 ≤ X → 1 ≤ H → H ≤ X → 1 ≤ a → (a : ℝ) ≤ X →
    let diffErr : ℝ → ℝ := fun x =>
      (∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊, (va a q - v1 q)) - (ca a - ca 1) * H
    (1 / X) * (∫ x in X..(2 * X), (diffErr x) ^ 2) ≤ C * Real.rpow H (1 / 2 + 1 / 4)

end
end FWindow

namespace FWindow
open Finset

private def divsUp (Y d : ℕ) : Finset ℕ :=
  (Icc 1 (2 * Y / d)).image (fun t => d * t)

private lemma in_divsUp {Y d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hy : n ≤ 2*Y)
    (hdv : d ∣ n) : n ∈ divsUp Y d := by
  obtain ⟨t, rfl⟩ := hdv
  have ht : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  exact mem_image.mpr ⟨t, mem_Icc.mpr ⟨ht, (Nat.le_div_iff_mul_le hd).mpr
    (by rwa [Nat.mul_comm])⟩, rfl⟩

private lemma divsUp_card (Y d : ℕ) (hd : 0 < d) :
    ((divsUp Y d).card : ℝ) ≤ 2 * Y / d := by
  have hn : (divsUp Y d).card ≤ 2 * Y / d := by
    refine le_trans (card_image_le (s := Icc 1 (2 * Y / d))) ?_
    simp [Nat.card_Icc]
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ hp).mpr
  exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hn

private lemma divsUp_odd (Y j : ℕ) :
    let d := 2 * (j+2) + 1
    ((divsUp Y (d*d)).card : ℝ) ≤
      (Y:ℝ) / 2 * (1 / ((j:ℝ)+2) - 1 / ((j:ℝ)+3)) := by
  dsimp
  apply le_trans (divsUp_card _ _ (by positivity))
  push_cast
  field_simp
  linarith

private lemma divsUp_sum (Y N : ℕ) :
    (∑ j ∈ range N, ((divsUp Y ((2*(j+2)+1)*(2*(j+2)+1))).card : ℝ)) ≤
      (Y:ℝ) / 2 * (1/2 - 1/((N:ℝ)+2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have hx := divsUp_odd Y N
    dsimp at hx
    push_cast
    rw [show (N:ℝ) + 1 + 2 = (N:ℝ) + 3 by ring]
    linarith

private lemma real_biUnion {I : Type} (S : Finset I) (f : I → Finset ℕ) :
    ((S.biUnion f).card : ℝ) ≤ ∑ i ∈ S, ((f i).card : ℝ) := by
  exact_mod_cast (card_biUnion_le (s := S) (t := f))

private lemma forbidden_card (Y h : ℕ) (P : Finset ℕ)
    (hh : 512 ≤ h) (hc : P.card = h^7) (hp : ∀ p ∈ P, 2*h^8 < p) :
    ((P.biUnion (divsUp Y)).card : ℝ) ≤ (Y:ℝ) / 512 := by
  have hhr : (512:ℝ) ≤ h := by exact_mod_cast hh
  have hpos : (0:ℝ) < h := by linarith
  apply le_trans (real_biUnion P _)
  calc
    _ ≤ ∑ _p ∈ P, (2*(Y:ℝ)/(2*h^8)) := by
      apply sum_le_sum
      intro p hpp
      have hpp' := hp p hpp
      apply le_trans (divsUp_card Y p (by omega))
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast hpp'.le
    _ = (Y:ℝ) / h := by
      rw [sum_const, nsmul_eq_mul, hc]
      push_cast
      field_simp
    _ ≤ (Y:ℝ) / 512 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hhr

theorem good_count (Y h : ℕ) (P : Finset ℕ) (hy : 512 ≤ Y) (hh : 512 ≤ h)
    (hc : P.card = h^7) (hp : ∀ p ∈ P, 2*h^8 < p) :
    (Y:ℝ) ≤ 100 * ((good Y P).card:ℝ) := by
  let U := Icc (Y+2) (2*Y-1)
  let V := (range (2*Y)).biUnion (fun j => divsUp Y ((2*(j+2)+1)*(2*(j+2)+1)))
  let W := P.biUnion (divsUp Y)
  have hcov : U ⊆ good Y P ∪ divsUp Y 4 ∪ divsUp Y 9 ∪ V ∪ W := by
    intro n hn
    have hI := mem_Icc.mp hn
    have hpos : 0 < n := by omega
    have hup : n ≤ 2*Y := by omega
    simp only [mem_union]
    by_cases hq : ∀ p ∈ P, ¬p ∣ n
    · left
      by_cases hf : Squarefree n
      · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨hn, hf, hq⟩)))
      rw [Nat.squarefree_iff_prime_squarefree] at hf
      push Not at hf
      obtain ⟨p, hpr, hd⟩ := hf
      have hu := Nat.le_of_dvd hpos (dvd_trans (dvd_mul_right p p) hd)
      have hl := hpr.two_le
      rcases hpr.eq_two_or_odd' with rfl | ⟨i, rfl⟩
      · exact Or.inl (Or.inl (Or.inr (in_divsUp (by decide) hpos hup hd)))
      by_cases hi : i = 1
      · subst i
        exact Or.inl (Or.inr (in_divsUp (by decide) hpos hup hd))
      right
      have hi' : i = i-2+2 := by omega
      exact mem_biUnion.mpr ⟨i-2, mem_range.mpr (by omega),
        in_divsUp (by positivity) hpos hup (by rwa [← hi'])⟩
    · right
      push Not at hq
      obtain ⟨p,hpp,hd⟩ := hq
      have := hp p hpp
      exact mem_biUnion.mpr ⟨p, hpp, in_divsUp (by omega) hpos hup hd⟩
  have hcount : U.card ≤ (good Y P).card + (divsUp Y 4).card + (divsUp Y 9).card +
      V.card + W.card := by
    refine le_trans (card_le_card hcov) ?_
    refine le_trans (card_union_le _ _) (Nat.add_le_add_right ?_ _)
    refine le_trans (card_union_le _ _) (Nat.add_le_add_right ?_ _)
    refine le_trans (card_union_le _ _) (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  have hu : Y ≤ U.card + 2 := by
    dsimp [U]
    rw [Nat.card_Icc]
    omega
  have htotal : (Y:ℝ) ≤ ((good Y P).card:ℝ) + (divsUp Y 4).card +
      (divsUp Y 9).card + V.card + W.card + 2 := by
    exact_mod_cast le_trans hu (Nat.add_le_add_right hcount 2)
  have hv : (V.card:ℝ) ≤ (Y:ℝ)/4 := by
    apply le_trans (real_biUnion _ _)
    apply le_trans (divsUp_sum Y (2*Y))
    have hx : 0 ≤ (Y:ℝ) / 2 * (1 / (((2*Y:ℕ):ℝ)+2)) := by positivity
    linarith
  have hw : (W.card:ℝ) ≤ (Y:ℝ)/512 := forbidden_card Y h P hh hc hp
  have hy' : (512:ℝ) ≤ Y := by exact_mod_cast hy
  have h2 := divsUp_card Y 4 (by decide)
  have h3 := divsUp_card Y 9 (by decide)
  norm_num only [Nat.cast_ofNat] at h2 h3
  linarith

end FWindow

namespace FWindow
open Filter Finset

private theorem pi_bounds : ∃ T : ℝ, ∀ x ≥ T,
    (3 / 4 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (5 / 4 : ℝ) * (x / Real.log x) := by
  have h := Nat.isEquivalent_primeCounting.isLittleO.bound
    (show (0 : ℝ) < 1 / 4 by norm_num)
  apply Filter.eventually_atTop.mp
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx'
  have hr : 0 ≤ x / Real.log x :=
    div_nonneg (by linarith) (Real.log_pos hx').le
  have ha : |(Nat.primeCounting ⌊x⌋₊ : ℝ) - x / Real.log x| ≤
      (1 / 4 : ℝ) * (x / Real.log x) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hr] using hx
  exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩

private theorem log_bound {x : ℝ} (hx : 1024 ≤ x) :
    Real.log (2 * x^8) ≤ x := by
  have hp : 0 < x := by linarith
  have hs : 32 ≤ Real.sqrt x :=
    (Real.le_sqrt (by norm_num) hp.le).2 (by linarith)
  have hy := Real.sq_sqrt hp.le
  have hz : (32 : ℝ) * Real.sqrt x ≤ x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg x)]
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hp)
  rw [Real.log_sqrt hp.le] at hl
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
  norm_num at h2 ⊢
  linarith

private theorem block_count (T : ℝ) (H : ∀ x ≥ T,
    (3 / 4 : ℝ) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (5 / 4 : ℝ) * (x / Real.log x))
    {h : ℕ} (hh : 1024 ≤ h) (hT : T ≤ (h : ℝ)) :
    h^7 ≤ Nat.primeCounting (16*h^8) - Nat.primeCounting (2*h^8) := by
  let x : ℝ := h
  let y : ℝ := x^8
  have hx : 1024 ≤ x := by
    change (1024:ℝ) ≤ (h:ℝ)
    exact_mod_cast hh
  have hy : x ≤ y := by
    dsimp [y]
    exact le_self_pow₀ (by linarith) (by decide)
  have h4 : 4 ≤ y := by linarith
  have hu : T ≤ 2*y := by change T ≤ x at hT; linarith
  have hv : T ≤ 16*y := by linarith
  have hu' : 0 < Real.log (2*y) := Real.log_pos (by linarith)
  have hv' : 0 < Real.log (16*y) := Real.log_pos (by linarith)
  have he : Real.log (16*y) ≤ 2 * Real.log (2*y) := by
    rw [show 2 * Real.log (2*y) = Real.log ((2*y)^2) by
      simp]
    apply Real.log_le_log (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (show 0 ≤ y by linarith)]
  have hlow : 4*y / Real.log (2*y) ≤
      (3/4 : ℝ) * (16*y / Real.log (16*y)) := by
    rw [← mul_div_assoc,le_div_iff₀ hv']
    calc
      4*y / Real.log (2*y) * Real.log (16*y)
          ≤ 4*y / Real.log (2*y) * (2*Real.log (2*y)) := by
              exact mul_le_mul_of_nonneg_left he (div_nonneg (by linarith) hu'.le)
      _ = 8*y := by
        rw [show 4*y / Real.log (2*y) * (2*Real.log (2*y)) =
              8 * (y / Real.log (2*y) * Real.log (2*y)) by ring,
          div_mul_cancel₀ _ hu'.ne']
      _ ≤ (3/4 : ℝ) * (16*y) := by linarith
  have hlog : Real.log (2*y) ≤ x := log_bound hx
  have hpower : x^7 ≤ y / Real.log (2*y) := by
    apply (le_div_iff₀ hu').mpr
    calc
      x^7 * Real.log (2*y) ≤ x^7*x := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = y := by simp [y,pow_succ]
  have flo₁ : ⌊2*y⌋₊ = 2*h^8 := by
    change ⌊2*(h:ℝ)^8⌋₊ = _
    exact_mod_cast Nat.floor_natCast (R := ℝ) (2*h^8)
  have flo₂ : ⌊16*y⌋₊ = 16*h^8 := by
    change ⌊16*(h:ℝ)^8⌋₊ = _
    exact_mod_cast Nat.floor_natCast (R := ℝ) (16*h^8)
  have hA := (H (2*y) hu).2
  have hB := hlow.trans (H (16*y) hv).1
  rw [flo₁] at hA
  rw [flo₂] at hB
  have hcast : ((h : ℝ)^7) + (Nat.primeCounting (2*h^8) : ℝ) ≤
      (Nat.primeCounting (16*h^8) : ℝ) := by
    change x^7 + _ ≤ _
    rw [mul_div_assoc] at hA
    have hnn : 0 ≤ y / Real.log (2*y) := div_nonneg (by linarith) hu'.le
    linarith [show (5 / 4 : ℝ) * (2*y) / Real.log (2*y) =
                    (5 / 2 : ℝ) * (y / Real.log (2*y)) by rw [← mul_div_assoc]; ring,
              show (4*y) / Real.log (2*y) = 4 * (y / Real.log (2*y)) by ring]
  have hnat : h^7 + Nat.primeCounting (2*h^8) ≤ Nat.primeCounting (16*h^8) := by
    exact_mod_cast hcast
  omega

theorem primes : ∃ B : ℕ, 1 ≤ B ∧ ∀ L : ℕ, ∃ (h X : ℕ) (P : Finset ℕ),
    L ≤ h ∧ 512 ≤ h ∧ h^8 ≤ X ∧ P.card = h^7 ∧ (∏ p ∈ P, p) ≤ X ∧
    ∀ p ∈ P, Nat.Prime p ∧ 2*h^8 < p ∧ p ≤ B*h^8 ∧ p ∣ X ∧ 512 ≤ X/p := by
  obtain ⟨T, hT⟩ := pi_bounds
  refine ⟨16, by decide, ?_⟩
  intro L
  let h := max (max L 1024) ⌈T⌉₊
  have hh : 1024 ≤ h := (le_max_right _ _).trans (le_max_left _ _)
  have hhT : T ≤ (h : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast le_max_right (max L 1024) ⌈T⌉₊)
  let Q := Nat.primesLE (16*h^8) \ Nat.primesLE (2*h^8)
  have hQ : h^7 ≤ Q.card := by
    have hsub : Nat.primesLE (2*h^8) ⊆ Nat.primesLE (16*h^8) := by
      intro p hp
      obtain ⟨hp0, hp1⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primesLE.mpr ⟨by omega, hp1⟩
    rw [show Q = _ from rfl, Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
    exact block_count T hT hh hhT
  obtain ⟨P,hPQ,hPC⟩ := Finset.exists_subset_card_eq hQ
  have hmem (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2*h^8 < p ∧ p ≤ 16*h^8 := by
    obtain ⟨ht, hs⟩ := Finset.mem_sdiff.mp (hPQ hp)
    obtain ⟨hu, hv⟩ := Nat.mem_primesLE.mp ht
    exact ⟨hv, lt_of_not_ge (fun hb => hs (Nat.mem_primesLE.mpr ⟨hb,hv⟩)),hu⟩
  let M := ∏ p ∈ P, p
  have hM : 0 < M := Finset.prod_pos fun p hp => (hmem p hp).1.pos
  let X := 512 * M * h^8
  have h8 : 0 < h^8 := pow_pos (by omega) _
  have hXm : M ≤ X := by
    calc M ≤ 512*M := by omega
      _ ≤ X := Nat.le_mul_of_pos_right _ h8
  have hXh : h^8 ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨h,X,P,(le_max_left _ _).trans (le_max_left _ _),by omega,hXh,hPC,hXm,?_⟩
  intro p hp
  obtain ⟨ha,hb,hc⟩ := hmem p hp
  have hd : p ∣ M := Finset.dvd_prod_of_mem id hp
  have hpM : p ≤ M := Nat.le_of_dvd hM hd
  refine ⟨ha,hb,hc,hd.trans ?_,(Nat.le_div_iff_mul_le ha.pos).2 ?_⟩
  · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left M 512) (h^8)
  · exact (Nat.mul_le_mul_left 512 hpM).trans (Nat.le_mul_of_pos_right _ h8)

end FWindow

namespace FWindow
open Finset

def Hit (P : Finset ℕ) (X H n p : ℕ) : Prop :=
  ∃ m ∈ good (X/p) P, n < p*m ∧ p*m ≤ n+H

noncomputable def active (P : Finset ℕ) (X H n : ℕ) : Finset ℕ := by
  classical
  exact P.filter (Hit P X H n)

theorem mem_active {P : Finset ℕ} {X H n p : ℕ} :
    p ∈ active P X H n ↔ p ∈ P ∧ Hit P X H n p := by
  classical
  exact mem_filter

end FWindow

namespace FWindow
open Finset

theorem hit_lower (P : Finset ℕ) (X H : ℕ) (p : ℕ) (hp : p ∈ P) (hd : p ∣ X) (hs : 2*H < p) :
    (good (X/p) P).card * H ≤ ((starts X H).filter (fun n => p ∈ active P X H n)).card := by
  let M := good (X/p) P
  let F := fun t : ℕ × ℕ => p * t.1 - (t.2 + 1)
  have hdiv : p * (X/p) = X := Nat.mul_div_cancel' hd
  have hm {m : ℕ} (h : m ∈ M) : X + 2*p ≤ p*m ∧ p*m+p ≤ 2*X := by
    obtain ⟨l,u⟩ := mem_Icc.mp (mem_filter.mp h).1
    have hu : m+1 ≤ 2*(X/p) := by omega
    have l' := Nat.mul_le_mul_left p l
    have u' := Nat.mul_le_mul_left p hu
    constructor <;> nlinarith
  have hmap (t : ℕ × ℕ) (ht : t ∈ M ×ˢ range H) :
      F t ∈ (starts X H).filter (fun n => p ∈ active P X H n) := by
    obtain ⟨ht1,ht2⟩ := mem_product.mp ht
    have ht3 := mem_range.mp ht2
    obtain ⟨l,u⟩ := hm ht1
    refine mem_filter.mpr ⟨mem_Ico.mpr ?_,mem_active.mpr ⟨hp,t.1,ht1,?_⟩⟩ <;>
      unfold F <;> omega
  have hin : Set.InjOn F (↑(M ×ˢ range H)) := by
    intro s hs' t ht' heq
    obtain ⟨hs1,hs2⟩ := mem_product.mp hs'
    obtain ⟨ht1,ht2⟩ := mem_product.mp ht'
    have hts := mem_range.mp hs2
    have htt := mem_range.mp ht2
    have hsm := (hm hs1).1
    have htm := (hm ht1).1
    unfold F at heq
    have hst : s.1 = t.1 := by
      rcases lt_trichotomy s.1 t.1 with h|h|h
      · have hmul := Nat.mul_le_mul_left p (show s.1+1 ≤ t.1 from h)
        rw [Nat.mul_add, mul_one] at hmul
        omega
      · exact h
      · have hmul := Nat.mul_le_mul_left p (show t.1+1 ≤ s.1 from h)
        rw [Nat.mul_add, mul_one] at hmul
        omega
    exact Prod.ext hst (by rw [hst] at heq hsm; omega)
  calc
    _ = (M ×ˢ range H).card := by rw [card_product, card_range]
    _ = ((M ×ˢ range H).image F).card := (card_image_of_injOn hin).symm
    _ ≤ _ := card_le_card (image_subset_iff.mpr hmap)

end FWindow

namespace FWindow
open Finset

theorem cube (P T : Finset ℕ) (ht : T ⊆ P) (f : Finset ℕ → ℝ)
    (hf : ∀ p ∈ T, ∀ A ⊆ P, p ∉ A → 1 ≤ f A - f (insert p A)) :
    (P.powerset.card:ℝ) * T.card ≤ 4 * ∑ A ∈ P.powerset, (f A)^2 := by
  induction T using Finset.induction_on generalizing P f with
  | empty =>
    rw [card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun A _ => sq_nonneg _)
  | @insert p T hp ih =>
    have hP : p ∈ P := ht (mem_insert_self _ _)
    let Q := P.erase p
    have hQ : p ∉ Q := notMem_erase _ _
    have qsub : Q ⊆ P := erase_subset _ _
    have hT : T ⊆ Q := fun a ha =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem ha hp,ht <| mem_insert_of_mem ha⟩
    let g := fun A : Finset ℕ => (f A + f (insert p A))/2
    have hg : ∀ r ∈ T, ∀ A ⊆ Q, r ∉ A → 1 ≤ g A - g (insert r A) := by
      intro r hr A hA hra
      have hrp : r ≠ p := ne_of_mem_of_not_mem hr hp
      have ha := hf r (mem_insert_of_mem hr) A (hA.trans qsub) hra
      have hb := hf r (mem_insert_of_mem hr) (insert p A)
        (insert_subset_iff.mpr ⟨hP,hA.trans qsub⟩) (by simp [hrp,hra])
      dsimp only [g]
      rw [insert_comm p r]
      linarith
    have h0 := ih Q hT g hg
    have h1 : (Q.powerset.card:ℝ) + 4 * ∑ A ∈ Q.powerset, (g A)^2 ≤
        2 * ((∑ A ∈ Q.powerset, (f A)^2) + ∑ A ∈ Q.powerset, (f (insert p A))^2) := by
      have hc : (Q.powerset.card:ℝ) = ∑ _A ∈ Q.powerset, (1:ℝ) := by simp
      rw [hc,←sum_add_distrib, mul_sum, ← sum_add_distrib,mul_sum]
      apply sum_le_sum
      intro A hA
      have H := mem_powerset.mp hA
      have hd := hf p (mem_insert_self _ _) A (H.trans qsub) (notMem_mono H hQ)
      dsimp [g]
      nlinarith [sq_nonneg (f A - f (insert p A) - 1)]
    have he : P = insert p Q := (insert_erase hP).symm
    have hc : (P.powerset.card:ℝ) = 2 * Q.powerset.card := by
      rw [he,card_powerset,card_powerset,card_insert_of_notMem hQ,pow_succ']
      norm_cast
    rw [hc,card_insert_of_notMem hp,Nat.cast_add,Nat.cast_one,he,sum_powerset_insert hQ]
    linarith

end FWindow

namespace FWindow
open Finset

def modulus (A : Finset ℕ) := ∏ p ∈ A, p

theorem modulus_range {A P : Finset ℕ} {X : ℕ}
    (hpr : ∀ p ∈ P, Nat.Prime p) (hs : A ⊆ P) (hp : (∏ p ∈ P, p) ≤ X) :
    1 ≤ modulus A ∧ modulus A ≤ X := by
  have hpos : ∀ Q : Finset ℕ, Q ⊆ P → 0 < modulus Q := by
    intro Q hQ
    exact prod_pos fun p h => (hpr p (hQ h)).pos
  have hd : modulus A ∣ modulus P := prod_dvd_prod_of_subset _ _ (fun i => i) hs
  exact ⟨hpos A hs,(Nat.le_of_dvd (hpos P (by exact Subset.rfl)) hd).trans hp⟩

theorem change_weight {p : ℕ} {A : Finset ℕ} (hp : Nat.Prime p) (ha : p ∉ A) (q : ℕ) :
    va (modulus (insert p A)) q = if p ∣ q then 0 else va (modulus A) q := by
  have he : modulus (insert p A) = p * modulus A := prod_insert ha
  rw [he]
  simp only [va, Nat.coprime_mul_iff_right, Nat.coprime_comm (n := q) (m := p),
    hp.coprime_iff_not_dvd]
  split_ifs <;> first | ring1 | grind

theorem va_nn (A q : ℕ) : 0 ≤ va A q := by
  unfold va
  split_ifs <;> positivity

theorem hit_weight {P A : Finset ℕ} {X p m : ℕ}
    (hpr : ∀ q ∈ P, Nat.Prime q) (hp : p ∈ P) (ha : A ⊆ P) (hn : p ∉ A)
    (hm : m ∈ good (X/p) P) : 1 ≤ va (modulus A) (p*m) := by
  obtain ⟨hI,hs,hd⟩ := mem_filter.mp hm
  have hpos : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) (mem_Icc.mp hI).1
  have hp' := hpr p hp
  have hcp := hp'.coprime_iff_not_dvd.mpr (hd p hp)
  have hsq := (Nat.squarefree_mul hcp).mpr ⟨hp'.squarefree,hs⟩
  have hcop : Nat.Coprime (p*m) (modulus A) := by
    apply Nat.Coprime.prod_right
    intro r hr
    have hr' := hpr r (ha hr)
    rw [Nat.coprime_comm,hr'.coprime_iff_not_dvd,hr'.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hr' hp']
    exact not_or.mpr ⟨ne_of_mem_of_not_mem hr hn,hd r (ha hr)⟩
  have hpm : 0 < p*m := mul_pos hp'.pos hpos
  rw [va, ite_eq_right hpm.ne', ite_eq_left hsq, ite_eq_left hcop, one_mul, mul_one]
  apply one_le_pow₀
  have hphi : 0 < Nat.totient (p*m) := Nat.totient_pos.mpr hpm
  exact (one_le_div (by positivity)).mpr (Nat.cast_le.mpr (Nat.totient_le _))

theorem gap_change {P A : Finset ℕ} {X H n p : ℕ}
    (hpr : ∀ q ∈ P, Nat.Prime q) (hp : p ∈ active P X H n) (hs : 2*H < p)
    (ha : A ⊆ P) (hn : p ∉ A) :
    1 ≤ gap (modulus A) H n - gap (modulus (insert p A)) H n := by
  obtain ⟨hpp,m,hm,hlo,hhi⟩ := mem_active.mp hp
  have hp' := hpr p hpp
  have he : window (modulus A) H (n+H) = window (modulus (insert p A)) H (n+H) := by
    refine sum_congr rfl fun q hq => ?_
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hq
    have hd : ¬ p ∣ q := by
      intro hd
      have hdiv : p ∣ q - p*m := Nat.dvd_sub hd (dvd_mul_right _ _)
      have := Nat.le_of_dvd (by omega : 0 < q - p*m) hdiv
      omega
    rw [change_weight hp' hn,ite_eq_right hd]
  rw [gap,gap,he,sub_sub_sub_cancel_right,window,window, ← sum_sub_distrib]
  apply le_trans _ (single_le_sum (f := fun q =>
    (va (modulus A) q - v1 q) - (va (modulus (insert p A)) q - v1 q)) ?_
      (show p*m ∈ Icc (n+1) (n+H) from mem_Icc.mpr ⟨hlo,hhi⟩))
  · rw [sub_sub_sub_cancel_right,change_weight hp' hn,ite_eq_left (dvd_mul_right p m),sub_zero]
    exact hit_weight (X:=X) hpr hpp ha hn hm
  intro q _
  rw [sub_sub_sub_cancel_right,change_weight hp' hn]
  split
  · simpa only [sub_zero] using va_nn (modulus A) q
  exact (sub_self _).ge

theorem gap_square (X H n : ℕ) (P : Finset ℕ) (hpr : ∀ p ∈ P, Nat.Prime p)
    (hs : ∀ p ∈ P, 2*H < p) :
    (P.powerset.card:ℝ) * (active P X H n).card ≤
      4 * ∑ A ∈ P.powerset, (gap (modulus A) H n)^2 := by
  apply cube P (active P X H n) (fun p hp => (mem_active.mp hp).1)
  intro p hp A ha hn
  exact gap_change hpr hp (hs p (mem_active.mp hp).1) ha hn

end FWindow

namespace FWindow
open Finset MeasureTheory

private theorem step_integral (f : ℝ → ℝ) (g : ℕ → ℝ)
    (h : ∀ n : ℕ, ∀ t ∈ Set.Ico (n:ℝ) ((n+1:ℕ):ℝ), f t = g n)
    (X : ℕ) : (∫ t in (X:ℝ)..2*(X:ℝ), f t) = ∑ n ∈ Ico X (2*X), g n := by
  have he (n : ℕ) : Set.EqOn f (fun _ => g n) (Set.Ico (n:ℝ) ((n+1:ℕ):ℝ)) :=
    fun t ht => h n t ht
  have hn (n : ℕ) : (n:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ n
  have hi (n : ℕ) : IntervalIntegrable f volume (n:ℝ) ((n+1:ℕ):ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hn n),
      ← integrableOn_congr_set_ae Ico_ae_eq_Ioc, integrableOn_congr_fun (he n) measurableSet_Ico]
    exact integrableOn_const measure_Ico_lt_top.ne
  have hv (n : ℕ) : (∫ x in (n:ℝ)..((n+1:ℕ):ℝ), f x) = g n := by
    rw [intervalIntegral.integral_of_le (hn n), ← integral_Ico_eq_integral_Ioc,
      setIntegral_congr_fun measurableSet_Ico (he n), setIntegral_const,
      Real.volume_real_Ico_of_le (hn n), smul_eq_mul]
    push_cast
    ring
  rw [show 2*(X:ℝ) = ((2*X:ℕ):ℝ) by push_cast; ring]
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun i : ℕ => (i:ℝ)) (show X ≤ 2*X by omega) (fun i _ => hi i)]
  exact sum_congr rfl fun i _ => hv i

private theorem bound_gap (a X H : ℕ) (r : ℝ) :
    (∑ n ∈ starts X H, (gap a H n)^2) ≤
      4*(∑ n ∈ Ico X (2*X), (window a H n - r)^2) := by
  let W := fun n => (window a H n - r)^2
  have h0 (n : ℕ) : 0 ≤ W n := sq_nonneg _
  have hleft : ∑ n ∈ starts X H, W n ≤ ∑ n ∈ Ico X (2*X), W n := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => h0 i)
    intro i hi
    simp only [starts, mem_Ico] at *
    omega
  have hright : ∑ n ∈ starts X H, W (n+H) ≤ ∑ n ∈ Ico X (2*X), W n := by
    rw [← sum_image (f := W) (g := fun i => i+H) (by
      intro x _ y _ hxy
      exact Nat.add_right_cancel hxy)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => h0 i)
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    simp only [starts, mem_Ico] at *
    omega
  calc
    _ ≤ ∑ n ∈ starts X H, (2*W n + 2*W (n+H)) := by
      apply sum_le_sum
      intro n _
      unfold W gap
      nlinarith [sq_nonneg (window a H n + window a H (n+H) - 2*r)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      unfold W at *
      linarith

theorem upper {C : ℝ} {ca : ℕ → ℝ} (ht : Target C ca) {h X a : ℕ}
    (hh : 512 ≤ h) (hx : h^8 ≤ X) (ha : 1 ≤ a) (hax : a ≤ X) :
    (∑ n ∈ starts X (h^8), (gap a (h^8) n)^2) ≤ 4 * C * (X:ℝ) * (h:ℝ)^6 := by
  let H := h^8
  have hH : 2 ≤ H := by
    have : 512^8 ≤ h^8 := by gcongr
    unfold H
    omega
  have hX : 2 ≤ X := hH.trans hx
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  let r := (ca a - ca 1)*(H:ℝ)
  let f := fun x : ℝ =>
    ((∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + (H:ℝ)⌋₊, (va a q - v1 q)) - r)^2
  have he : (∫ x in (X:ℝ)..2*(X:ℝ), f x) =
      ∑ n ∈ Ico X (2*X), (window a H n - r)^2 := by
    refine step_integral f _ ?_ X
    intro n t ht
    have hn := le_trans (Nat.cast_nonneg _) ht.1
    have hf := (Nat.floor_eq_iff (n := n) hn).mpr ⟨ht.1, by simpa using ht.2⟩
    dsimp [f,window]
    rw [Nat.floor_add_natCast hn H, hf]
  have hab : Real.rpow (H:ℝ) (1 / 2 + 1 / 4) = (h:ℝ)^6 := by
    unfold H
    rw [Real.rpow_eq_pow, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg h),
      show ((8:ℕ):ℝ) * (1/2+1/4) = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hi : (1 / (X:ℝ)) * (∫ x in (X:ℝ)..2*(X:ℝ), f x) ≤
      C * Real.rpow H (1/2+1/4) := ht X H a (by exact_mod_cast hX)
        (by exact_mod_cast (show 1 ≤ H by omega)) (by exact_mod_cast hx) ha (by exact_mod_cast hax)
  rw [he, hab, one_div, inv_mul_le_iff₀ hp] at hi
  refine le_trans (bound_gap a X H r) ?_
  linarith

end FWindow

namespace FWindow
open Finset

theorem lower {h B X : ℕ} {P : Finset ℕ} (hh : 512 ≤ h) (hc : P.card = h^7)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ 2*h^8 < p ∧ p ≤ B*h^8 ∧ p ∣ X ∧ 512 ≤ X/p) :
    (h:ℝ)^7 * X ≤ 100 * (B:ℝ) * (∑ n ∈ starts X (h^8), ((active P X (h^8) n).card:ℝ)) := by
  let J := starts X (h^8)
  let A := active P X (h^8)
  have hcnt : (∑ p ∈ P, ((J.filter (fun n => p ∈ A n)).card:ℝ)) =
      ∑ n ∈ J, ((A n).card:ℝ) := by
    calc
      _ = ∑ p ∈ P, ∑ n ∈ J, if p ∈ A n then (1:ℝ) else 0 := by simp
      _ = ∑ n ∈ J, ∑ p ∈ P, if p ∈ A n then (1:ℝ) else 0 := sum_comm
      _ = _ := by
        refine sum_congr rfl fun n _ => ?_
        have he : P.filter (fun p => p ∈ A n) = A n := by
          ext p
          exact mem_filter.trans ⟨And.right,fun u => ⟨(mem_active.mp u).1,u⟩⟩
        rw [← sum_filter, he, sum_const, nsmul_eq_mul, mul_one]
  have hrow (p : ℕ) (hit : p ∈ P) :
      (X:ℝ) ≤ 100 * B * ((J.filter (fun n => p ∈ A n)).card:ℝ) := by
    obtain ⟨_,hs,ht,hd,hy⟩ := hp p hit
    have h1 := good_count (X/p) h P hy hh hc (fun q hq => (hp q hq).2.1)
    have h2 : ((good (X/p) P).card:ℝ) * (h:ℝ)^8 ≤ ((J.filter (fun n => p ∈ A n)).card:ℝ) := by
      unfold J A
      exact_mod_cast hit_lower P X (h^8) p hit hd hs
    have ht' : (p:ℝ) ≤ (B:ℝ)*(h:ℝ)^8 := by exact_mod_cast ht
    calc
      _ = (p:ℝ)*((X/p:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
      _ ≤ ((B:ℝ)*(h:ℝ)^8)*(100*((good (X/p) P).card:ℝ)) := by gcongr
      _ = 100 * (B:ℝ) * (((good (X/p) P).card:ℝ) * (h:ℝ)^8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc
    _ = ∑ _p ∈ P, (X:ℝ) := by simp [hc]
    _ ≤ ∑ p ∈ P, 100 * (B:ℝ) * ((J.filter (fun n => p ∈ A n)).card:ℝ) :=
      sum_le_sum hrow
    _ = _ := by rw [← mul_sum,hcnt]

end FWindow

namespace FWindow
open Finset

theorem total_upper {C : ℝ} {ca : ℕ → ℝ} (ht : Target C ca)
    {h X : ℕ} (hh : 512 ≤ h) (hx : h^8 ≤ X)
    (P : Finset ℕ) (hm : (∏ p ∈ P, p) ≤ X)
    (hpr : ∀ p ∈ P, Nat.Prime p) (hs : ∀ p ∈ P, 2*h^8 < p) :
    (∑ n ∈ starts X (h^8), ((active P X (h^8) n).card:ℝ)) ≤
      16 * C * (X:ℝ) * (h:ℝ)^6 := by
  have hP : (0:ℝ) < P.powerset.card := by rw [card_powerset]; positivity
  apply le_of_mul_le_mul_left _ hP
  calc
    _ ≤ ∑ n ∈ starts X (h^8), 4 * ∑ A ∈ P.powerset, (gap (modulus A) (h^8) n)^2 := by
      rw [mul_sum]
      exact sum_le_sum fun n _ => gap_square _ _ _ _ hpr hs
    _ = 4 * ∑ A ∈ P.powerset, ∑ n ∈ starts X (h^8), (gap (modulus A) (h^8) n)^2 := by
      rw [← mul_sum,sum_comm]
    _ ≤ 4 * ∑ _A ∈ P.powerset, 4 * C * (X:ℝ) * (h:ℝ)^6 := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun A hA => ?_) (by norm_num)
      obtain ⟨h1,h2⟩ := modulus_range hpr (mem_powerset.mp hA) hm
      exact upper ht hh hx h1 h2
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      ring

theorem contradiction {C : ℝ} {ca : ℕ → ℝ} (ht : Target C ca)
    (hlower : ∀ {h B X : ℕ} {P : Finset ℕ}, 512 ≤ h → P.card = h^7 →
      (∀ p ∈ P, Nat.Prime p ∧ 2*h^8 < p ∧ p ≤ B*h^8 ∧ p ∣ X ∧ 512 ≤ X/p) →
        (h:ℝ)^7 * X ≤ 100 * (B:ℝ) * (∑ n ∈ starts X (h^8), ((active P X (h^8) n).card:ℝ))) :
    False := by
  obtain ⟨B,_hb,hprime⟩ := primes
  obtain ⟨L,hL⟩ := exists_nat_gt (1600 * (B:ℝ) * C)
  obtain ⟨h,X,P,hl,hh,hx,hc,hm,hp⟩ := hprime L
  have h1 : 1600 * (B:ℝ) * C < h := hL.trans_le (Nat.cast_le.mpr hl)
  have hh' : (0:ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  have hx' : (0:ℝ) < X := by
    exact_mod_cast ((pow_pos (show 0 < h by omega) 8).trans_le hx)
  have hu := total_upper ht hh hx P hm (fun p hp' => (hp p hp').1)
    (fun p hp' => (hp p hp').2.1)
  have hl' := (hlower hh hc hp).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hs := mul_lt_mul_of_pos_right h1 (show (0:ℝ) < (X:ℝ) * (h:ℝ)^6 by positivity)
  linarith only [hs,hl']

end FWindow

theorem Conjectures.Cuts.Refute2c4cd2dba0159d46b18d8128 : ¬ (RiemannHypothesis →
  ∀ (δ : ℝ), 0 < δ →
  ∃ (C : ℝ) (ca : ℕ → ℝ), 0 < C ∧
    ∀ (X H : ℝ) (a : ℕ), 2 ≤ X → 1 ≤ H → H ≤ X → 1 ≤ a → (a : ℝ) ≤ X →
      let va : ℕ → ℝ := fun q =>
        if q = 0 then 0
        else (if Squarefree q then 1 else 0) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 *
          (if Nat.Coprime q a then 1 else 0)
      let v1 : ℕ → ℝ := fun q =>
        if q = 0 then 0
        else (if Squarefree q then 1 else 0) * ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2
      let diffErr : ℝ → ℝ := fun x =>
        (∑ q ∈ Finset.Icc (⌊x⌋₊ + 1) ⌊x + H⌋₊, (va q - v1 q)) - (ca a - ca 1) * H
      (1 / X) * (∫ x in X..(2 * X), (diffErr x) ^ 2) ≤ C * Real.rpow H (1 / 2 + δ)) := by
  intro ht
  obtain ⟨C,ca,_hc,hv⟩ := ht riemannHypothesis (1 / 4) (by norm_num)
  exact FWindow.contradiction (C := C) (ca := ca) hv FWindow.lower
