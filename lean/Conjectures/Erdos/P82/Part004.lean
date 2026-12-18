import Conjectures.Erdos.P82.Part003

section SourceBankSender
namespace Bounty.Regular82.Bank
open Finset
open scoped Classical
noncomputable section
variable {q m : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Primary (q m : ℕ) := Fin q × Fin m
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def primaryHit (w : Word q) (j : Fin q) : Step → Bool → ℤ
  | none, true => bit (w true j)
  | none, false => 1 - bit (w true j)
  | some s, true => bit (w s j)
  | some s, false => 1 - bit (w (!s) j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primaryHit_binary (w : Word q) (j : Fin q) (x : Step) (s : Bool) :
    Binary (primaryHit w j x s) := by
  have h := bit_bounds (w true j)
  have h' := bit_bounds (w false j)
  rcases x with _ | (_ | _) <;> cases s <;>
    simp [Binary, primaryHit] <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primaryHit_sum (w : Word q) (j : Fin q) (x : Step) :
    ∑ s, primaryHit w j x s = 1 + delta w j * step x := by
  rcases x with _ | (_ | _) <;>
    simp [primaryHit, delta, step, sgn] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def surplus (w : Word q) (f : Primary q m → Step) : ℤ :=
  ∑ p, delta w p.1 * step (f p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def noise (w : Y → Word q) (f : Primary q m → Step) (p : Pair (Primary q m)) : ℤ :=
  (∑ y, primaryHit (w y) p.1.1 (f p.1) p.2) - (Fintype.card Y : ℤ) / 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_card (ht : Even (Fintype.card Y)) :
    (Fintype.card Y : ℤ) / 2 + (Fintype.card Y : ℤ) / 2 = Fintype.card Y := by
  have h := Int.even_iff.mp ((Int.even_coe_nat _).mpr ht)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noise_sum (w : Y → Word q) (f : Primary q m → Step) (ht : Even (Fintype.card Y)) :
    ∑ p, noise w f p = ∑ y, surplus (w y) f := by
  unfold surplus
  rw [Fintype.sum_prod_type, sum_comm (f := fun y p => delta (w y) p.1 * step (f p))]
  refine sum_congr rfl fun p _ => ?_
  unfold noise
  rw [sum_sub_distrib, sum_comm]
  simp only [primaryHit_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_bool,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat]
  have h := half_card (Y := Y) ht
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem noise_bound (w : Y → Word q) (f : Primary q m → Step)
    (ht : Even (Fintype.card Y)) {U : ℤ} (hw : Balanced w U) (p : Pair (Primary q m)) :
    (noise w f p)^2 ≤ U := by
  have he (s : Bool) (j : Fin q) :
      ((∑ y, (1 - bit (w y s j))) - (Fintype.card Y : ℤ)/2)^2 ≤ U := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
    have h := half_card (Y := Y) ht
    rw [show (Fintype.card Y : ℤ) - ∑ y, bit (w y s j) - (Fintype.card Y : ℤ)/2 =
        -((∑ y, bit (w y s j)) - (Fintype.card Y : ℤ)/2) by omega, neg_sq]
    exact hw s j
  rcases p with ⟨p, a⟩
  unfold noise
  dsimp only
  cases f p with
  | none =>
    cases a
    · exact he true p.1
    · exact hw true p.1
  | some s =>
    cases a
    · exact he (!s) p.1
    · exact hw s p.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem round_even (x : ℝ) : ∃ e : ℤ, Even e ∧ |x - e| ≤ 1 := by
  let n := ⌊(x+1)/2⌋
  have hn : (n : ℝ) ≤ (x+1)/2 := Int.floor_le _
  have hn' : (x+1)/2 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨n+n, ⟨n, rfl⟩, ?_⟩
  rw [abs_le, Int.cast_add]
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem common_correction {z : Y → ℤ} {R : ℝ} (ht : 0 < Fintype.card Y)
    (hz : Centered z R) (hR : 4 * (Fintype.card Y : ℝ) ≤ R^2) :
    ∃ e : ℤ, Even e ∧ |e| ≤ 6 * (Fintype.card Y : ℤ) ∧
      |∑ y, (z y - e)| ≤ Fintype.card Y ∧
      (∑ y, ((z y - e : ℤ) : ℝ)^2) ≤ R^2 := by
  let μ := (∑ y, (z y : ℝ)) / (Fintype.card Y : ℝ)
  obtain ⟨e, he, he'⟩ := round_even μ
  obtain ⟨hμ, hvar⟩ := hz
  change |μ| ≤ _ at hμ
  change (∑ y, ((z y : ℝ) - μ)^2) ≤ _ at hvar
  have hpos : (0:ℝ) < Fintype.card Y := by exact_mod_cast ht
  have h1 : (1:ℝ) ≤ Fintype.card Y := by exact_mod_cast ht
  refine ⟨e, he, ?_, ?_, ?_⟩
  · have h : |(e : ℝ)| ≤ 6 * Fintype.card Y := by
      rw [abs_le] at he' hμ ⊢
      constructor <;> linarith
    exact_mod_cast h
  · have hsum : (∑ y, (z y : ℝ)) = Fintype.card Y * μ :=
      (mul_div_cancel₀ _ hpos.ne').symm
    have h : |∑ y, ((z y : ℝ) - e)| ≤ Fintype.card Y := by
      rw [sum_sub_distrib, hsum, sum_const, card_univ, nsmul_eq_mul, ← mul_sub, abs_mul,
        abs_of_pos hpos]
      exact mul_le_of_le_one_right hpos.le he'
    exact_mod_cast h
  · push_cast
    calc
      _ ≤ ∑ y, (2 * ((z y : ℝ) - μ)^2 + 2 * 1) := by
        refine sum_le_sum fun y _ => ?_
        have hsq : (μ - (e : ℝ))^2 ≤ 1 := by
          simpa using (sq_le_sq' (abs_le.mp he').1 (abs_le.mp he').2)
        nlinarith [sq_nonneg (((z y : ℝ) - μ) - (μ - e))]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
        nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sender_selection {w : Y → Word q} {z : Y → ℤ} {R : ℝ}
    (ht : 0 < Fintype.card Y) (hz : Centered z R)
    (hR : 4 * (Fintype.card Y : ℝ) ≤ R^2) (heven : Even (∑ y, z y))
    (hmat : Rounded w m R) :
    ∃ (e : ℤ) (f : Primary q m → Step), |e| ≤ 6 * (Fintype.card Y : ℤ) ∧ Even e ∧
      (∀ y, surplus (w y) f + e = z y) ∧
      |∑ y, surplus (w y) f| ≤ Fintype.card Y ∧ Even (∑ y, surplus (w y) f) := by
  obtain ⟨e, he, hb, hsum, hnorm⟩ := common_correction ht hz hR
  obtain ⟨c, hc, hZ⟩ := hmat (fun y => z y - e) hnorm
  choose g hg using fun j => step_sum (Fin m) (c j) (by simpa using hc j)
  let f : Primary q m → Step := fun p => g p.1 p.2
  have hf (y) : surplus (w y) f = z y - e := by
    rw [surplus, Fintype.sum_prod_type]
    simp only [f, ← mul_sum, hg, hZ]
  refine ⟨e, f, hb, he, fun y => by rw [hf]; omega, ?_, ?_⟩
  · simpa only [hf] using hsum
  · simp only [hf, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    exact heven.sub (he.mul_left _)
end
end Bounty.Regular82.Bank
end SourceBankSender
section SourceBankIntrinsic
namespace Bounty.Regular82.Bank
open Finset
open scoped Classical
noncomputable section
variable {S : Type} [Fintype S]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure Matching (S : Type) [Fintype S] where
  mark : S → Bool
  first : S → S
  second : S → S
  nofix₁ : ∀ i, first i ≠ i
  nofix₂ : ∀ i, second i ≠ i
  separate : ∀ i, first i ≠ second i
  inv₁ : Function.Involutive first
  inv₂ : Function.Involutive second
  stable : ∀ i, mark (first i) = mark i
  half : 2 * (∑ i, bit (mark i)) = (Fintype.card S : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem matching_exists (S : Type) [Fintype S] (h : 4 ∣ Fintype.card S) :
    Nonempty (Matching S) := by
  obtain ⟨n, hn⟩ := h
  let e : S ≃ Bool × Bool × Fin n := Fintype.equivOfCardEq
    (by simp [hn]; ring)
  let a := fun i => e.symm ((e i).1, !(e i).2.1, (e i).2.2)
  let b := fun i => e.symm (!(e i).1, (e i).2)
  refine ⟨⟨fun i => (e i).1, a, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    have hh := congrArg (fun x => (e x).2.1) hi
    simpa [a] using hh
  · intro i hi
    have hh := congrArg (fun x => (e x).1) hi
    simpa [b] using hh
  · intro i hi
    have hh := congrArg (fun x => (e x).1) hi
    simpa [a,b] using hh
  · intro i
    simp [a]
  · intro i
    simp [b]
  · intro i
    simp [a]
  · rw [e.sum_comp (fun x => bit x.1), Fintype.sum_prod_type]
    simp [bit, hn]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def residual (H : Pair S → ℤ) (mark f : S → Bool) (p : Pair S) :=
  H p + bit (f p.1) - bit (mark p.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem intrinsic_zero (M : Matching S) (H : Pair S → ℤ)
    (he : Even (∑ p, H p)) (hb : |∑ p, H p| ≤ Fintype.card S) :
    ∃ f : S → Bool, (∑ p, residual H M.mark f p) = 0 := by
  let z := (∑ i, bit (M.mark i)) - (∑ p, H p) / 2
  rw [Int.even_iff] at he
  rw [abs_le] at hb
  have hm := M.half
  have hzl : 0 ≤ z := by unfold z; omega
  have hzu : z ≤ Fintype.card S := by unfold z; omega
  obtain ⟨T, -, ht⟩ := exists_subset_card_eq (s := (univ : Finset S))
    (n := z.toNat) (by rw [card_univ]; omega)
  let f := fun i => decide (i ∈ T)
  have hf : (∑ i, bit (f i)) = z := by
    have h (i) : bit (f i) = if i ∈ T then 1 else 0 := by
      by_cases hi : i ∈ T <;> simp [bit, f, hi]
    simp [h, ht, Int.toNat_of_nonneg hzl]
  have h (w : S → Bool) :
      (∑ p : Pair S, bit (w p.1)) = 2 * ∑ i, bit (w i) := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool, two_mul]
  refine ⟨f, ?_⟩
  unfold residual
  rw [sum_sub_distrib, sum_add_distrib, h, h, hf]
  unfold z
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem intrinsic_norm (H : Pair S → ℤ) (mark f : S → Bool)
    {U : ℤ} (hH : ∀ p, (H p)^2 ≤ U) (hU : 32*(U+1) ≤ Fintype.card S) :
    4 * (∑ p, (-residual H mark f p)^2) ≤ (Fintype.card S : ℤ)^2 := by
  have h (p : Pair S) : (-residual H mark f p)^2 ≤ 2*(U+1) := by
    let z := bit (f p.1) - bit (mark p.1)
    have hz : z^2 ≤ 1 := by
      have h := bit_bounds (f p.1)
      have h' := bit_bounds (mark p.1)
      have : z^2 ≤ (1:ℤ)^2 := by
        unfold z
        apply sq_le_sq' <;> omega
      simpa using this
    rw [neg_sq, residual, add_sub_assoc]
    change (H p + z)^2 ≤ _
    nlinarith [sq_nonneg (H p - z), hH p]
  have hs := sum_le_sum (s := univ) (fun p _ => h p)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool] at hs
  push_cast at hs
  nlinarith [mul_le_mul_of_nonneg_left hU (Int.natCast_nonneg (Fintype.card S))]
end
end Bounty.Regular82.Bank
end SourceBankIntrinsic
section SourceBankPrimary
namespace Bounty.Regular82.Bank
open Finset
open scoped Classical
noncomputable section
variable {S : Type} [Fintype S] {q m : ℕ} (M : Matching S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def same (a : ℤ) (i j : S) : ℤ :=
  1 - (if i = j then 1 else 0) -
    (if M.first i = j then bit (M.mark i) else 0) - (if M.second i = j then a else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_diag (a : ℤ) (i : S) : same M a i i = 0 := by
  simp [same, M.nofix₁, M.nofix₂]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_binary {a : ℤ} (ha : Binary a) (i j : S) : Binary (same M a i j) := by
  by_cases h : i = j
  · subst j
    rw [same_diag]
    norm_num [Binary]
  have hb := bit_bounds (M.mark i)
  have hs := M.separate i
  unfold Binary at ha ⊢
  unfold same
  rw [if_neg h]
  split_ifs <;> first | omega | grind
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_symm (a : ℤ) (i j : S) : same M a i j = same M a j i := by
  have hf : M.first i = j ↔ M.first j = i := by
    constructor
    · rintro rfl
      exact M.inv₁ i
    · rintro rfl
      exact M.inv₁ j
  have hs : M.second i = j ↔ M.second j = i := by
    constructor
    · rintro rfl
      exact M.inv₂ i
    · rintro rfl
      exact M.inv₂ j
  have he : (if M.first i = j then bit (M.mark i) else 0) =
      (if M.first j = i then bit (M.mark j) else 0) := by
    rw [← hf]
    split
    · next h => rw [← h, M.stable]
    · rfl
  unfold same
  rw [he, hs, eq_comm (a := i) (b := j)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem same_sum (a : ℤ) (i : S) :
    ∑ j, same M a i j = (Fintype.card S : ℤ) - 1 - bit (M.mark i) - a := by
  simp [same, sum_sub_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cut (l : Layout) (s : Bool) : ℤ := if s then 0 else bit l.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure PrimaryLines (S : Type) [Fintype S] where
  line : Layout → S → S → ℤ
  binary : ∀ l i j, Binary (line l i j)
  diag : ∀ l i, line l i i = 0
  row : ∀ l i, ∑ j, line l i j = l.1.val
  col : ∀ l j, ∑ i, line l i j = l.1.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primary_lines (hs : 3 ≤ Fintype.card S) : Nonempty (PrimaryLines S) := by
  choose A hb h0 hr hc using fun l : Layout => mixed S l.1.val (by omega)
  exact ⟨⟨A,hb,h0,hr,hc⟩⟩
variable (B : PrimaryLines S)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def primaryAdj (l : Layout) (a : ℤ) (p r : Pair S) : ℤ :=
  if p.2 = r.2 then same M (cut l p.2) p.1 r.1 else
    (if p.2 then B.line l p.1 r.1 else B.line l r.1 p.1) +
    (if p.1 = r.1 then a else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primaryAdj_binary (l : Layout) {a : ℤ} (ha : Binary a) (p r : Pair S) :
    Binary (primaryAdj M B l a p r) := by
  unfold primaryAdj
  split
  · apply same_binary
    unfold cut
    split
    · norm_num [Binary]
    · exact bit_bounds _
  · by_cases h : p.1 = r.1
    · simpa [h, B.diag] using ha
    · rw [if_neg h, add_zero]
      split <;> exact B.binary _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primaryAdj_symm (l : Layout) (a : ℤ) (p r : Pair S) :
    primaryAdj M B l a p r = primaryAdj M B l a r p := by
  rcases p with ⟨i,s⟩
  rcases r with ⟨j,t⟩
  cases s <;> cases t <;> simp [primaryAdj, same_symm M _ i j, eq_comm (a := i) (b := j)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primaryAdj_sum (l : Layout) (a : ℤ) (p : Pair S) :
    ∑ r, primaryAdj M B l a p r =
      (Fintype.card S : ℤ) + offset l p.2 + a - bit (M.mark p.1) := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
  rcases p with ⟨i,s⟩
  cases s <;> simp [primaryAdj, cut, offset, same_sum, B.row, B.col, sum_add_distrib] <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Last (a : State) := a.2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def joint (a b : State) : ℤ := bit (Last a && Last b)
variable (M' : Matching (Primary q m)) (B' : PrimaryLines (Primary q m))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def primary : Design q (Primary q m) where
  edge v u := if v.2.1.1 = u.2.1.1 then
    primaryAdj M' B' v.2.1.1 (joint v.2.1 u.2.1) (v.1,v.2.2) (u.1,u.2.2) else 0
  hit w v := primaryHit w v.1.1 v.2.1.2.1 v.2.2
  edge_binary v u := by
    split
    · exact primaryAdj_binary _ _ _ (bit_bounds _) _ _
    · norm_num [Binary]
  hit_binary _ _ := primaryHit_binary _ _ _ _
  symm v u := by
    have h : joint v.2.1 u.2.1 = joint u.2.1 v.2.1 := by simp [joint, Bool.and_comm]
    by_cases e : v.2.1.1 = u.2.1.1
    · simp only [e, h, ↓reduceIte]
      exact primaryAdj_symm _ _ _ _ _ _
    · rw [if_neg e, if_neg (Ne.symm e)]
  loopless v := by simp [primaryAdj, same_diag]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def setPrimary (l : Layout) (f : Primary q m → Step) (a : Primary q m → Bool)
    (i : Primary q m) : State := (l,f i,none,a i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_primary_edge (l : Layout) (f : Primary q m → Step) (a : Primary q m → Bool)
    (p r : Pair (Primary q m)) :
    (primary M' B').edge (lift (setPrimary l f a) p) (lift (setPrimary l f a) r) =
      primaryAdj M' B' l (bit (a p.1)) p r := by
  by_cases h : p.1 = r.1 <;>
    simp [primary, lift, setPrimary, primaryAdj, joint, Last, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primary_gain (l : Layout) (f : Primary q m → Step) (a : Primary q m → Bool)
    (w : Word q) : gain (primary M' B') (setPrimary l f a) w = surplus w f := by
  rw [gain, Fintype.sum_prod_type]
  simp only [primary, lift, setPrimary, primaryHit_sum, sum_add_distrib, surplus]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primary_load (l : Layout) (f : Primary q m → Step) (a : Primary q m → Bool)
    {Y : Type} [Fintype Y] (w : Y → Word q) (p : Pair (Primary q m)) :
    loadAt (primary M' B') (setPrimary l f a) w p =
      offset l p.2 + (Fintype.card Y:ℤ)/2 + residual (noise w f) M'.mark a p := by
  rw [loadAt]
  simp_rw [selected_primary_edge, primaryAdj_sum]
  simp only [primary, lift, setPrimary, residual, noise]
  ring
end
end Bounty.Regular82.Bank
end SourceBankPrimary
section SourceBankShifts
namespace Bounty.Regular82.Bank
open Finset
noncomputable section
variable {S T : Type} [Fintype S] [Fintype T] {q t : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Shifts (D : Design q S) (t : ℕ) (l : Layout) (e : ℤ) : Prop :=
  ∃ f : S → State, (∀ a, gain D f a = e) ∧
    ∀ {Y : Type} [Fintype Y], Fintype.card Y = t → ∀ (w : Y → Word q) p,
      loadAt D f w p = ordinaryLoad l t p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifts_add {D : Design q S} {E : Design q T} {l : Layout} {e d : ℤ}
    (hD : Shifts D t l e) (hE : Shifts E t l d) :
    Shifts (join D E (Wire.blank S T)) t l (e+d) := by
  obtain ⟨f,hf,hl⟩ := hD
  obtain ⟨g,hg,hr⟩ := hE
  refine ⟨Sum.elim f g, fun a => by rw [gain_join, hf, hg], ?_⟩
  intro Y _ ht w
  rintro ⟨i|j,s⟩
  · change loadAt _ _ _ (leftP (i,s)) = _
    rw [load_left, flow_blank, hl ht, add_zero]
  · change loadAt _ _ _ (rightP (j,s)) = _
    rw [load_right, flow_blank_rev, hr ht, add_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem single_shift (q : ℕ) (g : ℕ) (hg : 2*t + 2 < g) (he : Even g) :
    ∃ D : Design q (Fin g), ∀ (l : Layout) (x : Step), Shifts D t l (g * step x) := by
  obtain ⟨D,hD⟩ := block_exists q (S := Fin g) (t := t) (by simpa using he) (by simpa using hg)
  refine ⟨D, fun l x => ?_⟩
  let f := fun _ : Fin g => (l, (none : Step), x, false)
  obtain ⟨h,h'⟩ := hD l x f (fun _ => rfl)
  rw [Fintype.card_fin] at h
  exact ⟨f,h,h'⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_digit (q t v : ℕ) (hv : Even v) :
    ∃ (S : Type) (_ : Fintype S) (D : Design q S), Fintype.card S = 4*t+8+v ∧
      ∀ (l : Layout) (x : Step), Shifts D t l (v * step x) := by
  let n := 2*t + 4
  have hn : Even n := by rw [Nat.even_iff]; unfold n; omega
  obtain ⟨D,hD⟩ := single_shift (t:=t) q (n+v) (by unfold n; omega) (hn.add hv)
  obtain ⟨E,hE⟩ := single_shift (t:=t) q n (by unfold n; omega) hn
  refine ⟨Fin (n+v) ⊕ Fin n, inferInstance, join D E (Wire.blank _ _), ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    unfold n
    omega
  · intro l x
    have h : step (x.map Bool.not) = -step x := by rcases x with _ | (_ | _) <;> decide
    have hh := shifts_add (hD l x) (hE l (x.map Bool.not))
    rw [h, Nat.cast_add, show ((n : ℤ) + v) * step x + n * -step x = v * step x by ring] at hh
    exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split_even (v : ℕ) (hv : Even v) {e : ℤ} (he : Even e) (h : |e| < 2*(v:ℤ)) :
    ∃ (d : ℤ) (x : Step), Even d ∧ |d| < v ∧ d + v * step x = e := by
  rw [abs_lt] at h
  have hv' : Even (v : ℤ) := (Int.even_coe_nat v).mpr hv
  rcases lt_trichotomy e 0 with hl | hl | hl
  · refine ⟨e+v, some false, he.add hv', (abs_lt.mpr (by omega)), ?_⟩
    simp [step, sgn]
  · refine ⟨e,none,he, (abs_lt.mpr (by omega)), ?_⟩
    simp [step]
  · refine ⟨e-v,some true,he.sub hv', (abs_lt.mpr (by omega)), ?_⟩
    simp [step, sgn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem binary_shifts (q t n : ℕ) (hn : 2^n ≤ 6*t) :
    ∃ (S : Type) (_ : Fintype S) (D : Design q S),
      Fintype.card S ≤ (n+1)*(10*t+8) ∧
      ∀ (l : Layout) (e : ℤ), Even e → |e| < (2:ℤ)^(n+1) → Shifts D t l e := by
  induction n with
  | zero =>
    obtain ⟨D,hD⟩ := single_shift (t:=t) q (2*t+4) (by omega) (by rw [Nat.even_iff]; omega)
    refine ⟨Fin (2*t+4), inferInstance, D, ?_, ?_⟩
    · rw [Fintype.card_fin]
      omega
    · intro l e he he'
      rw [Int.even_iff] at he
      rw [abs_lt] at he'
      norm_num at he'
      have he0 : e = 0 := by omega
      simpa [step, he0] using hD l none
  | succ n ih =>
    have hv : Even (2^(n+1) : ℕ) := by rw [pow_succ, mul_two]; exact ⟨_,rfl⟩
    have hprev : 2^n ≤ 6*t := by rw [pow_succ] at hn; omega
    obtain ⟨S, _, D, hs, hd⟩ := ih hprev
    obtain ⟨T, _, E, ht, he⟩ := shift_digit q t _ hv
    refine ⟨S ⊕ T, inferInstance, join D E (Wire.blank _ _), ?_, ?_⟩
    · rw [Fintype.card_sum, ht, add_mul, one_mul]
      omega
    · intro l e hpar hbound
      have hb : |e| < 2 * (↑(2^(n+1) : ℕ) : ℤ) := by
        push_cast
        rw [mul_comm, ← pow_succ]
        exact hbound
      obtain ⟨d,x,hp,hb',heq⟩ := split_even _ hv hpar hb
      push_cast at hb'
      rw [← heq]
      exact shifts_add (hd l d hp hb') (he l x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shift_bank (q t : ℕ) (ht : 0 < t) :
    ∃ (S : Type) (_ : Fintype S) (D : Design q S),
      Fintype.card S ≤ (Nat.log 2 (6*t)+1)*(10*t+8) ∧
      ∀ (l : Layout) (e : ℤ), Even e → |e| ≤ 6*(t : ℤ) → Shifts D t l e := by
  obtain ⟨S, _, D, hs, hd⟩ := binary_shifts q t _ (Nat.pow_log_le_self 2 (by omega))
  refine ⟨S, inferInstance, D, hs, ?_⟩
  intro l e he hb
  apply hd l e he
  refine lt_of_le_of_lt hb ?_
  exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) (6*t)
end
end Bounty.Regular82.Bank
end SourceBankShifts
section SourceBank
namespace Bounty.Regular82.Bank
open Finset
noncomputable section
variable {q m t b K h : ℕ} {H W X Y : Type}
  [Fintype H] [Fintype W] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def HelperLaw (D : Design q H) (t : ℕ) : Prop :=
  ∀ (l : Layout) (f : H → State), (∀ i, (f i).1 = l ∧ (f i).2.2.1 = none) →
    (∀ a, gain D f a = 0) ∧
    ∀ {Y : Type} [Fintype Y], Fintype.card Y = t → ∀ (w : Y → Word q) p,
      loadAt D f w p = ordinaryLoad l t p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem helper_exists (q : ℕ) (he : Even (Fintype.card H)) (hg : 2*t+2 < Fintype.card H) :
    ∃ D : Design q H, HelperLaw D t := by
  obtain ⟨D,hD⟩ := block_exists q he hg
  refine ⟨D, fun l f hf => ?_⟩
  obtain ⟨ha,hb⟩ := hD l none f (fun i => Prod.ext (hf i).1 (hf i).2)
  exact ⟨by simpa only [step, mul_zero] using ha, hb⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primary_controls (M : Matching (Primary q m)) (B : PrimaryLines (Primary q m))
    (J : Wire (Primary q m) H) (hJ : Operates J b)
    (hcard : Fintype.card (Primary q m) = b) (o : X → Bool) (w : Y → Word q)
    (l : Layout) (d U u v : ℤ) (hu : |u| ≤ 4 * (b : ℤ)) (hv : |v| ≤ 4 * (b : ℤ))
    (ho : ∀ s, count o s + offset l s + (Fintype.card Y:ℤ)/2 + sgn s * v = d)
    (hw : Balanced w U) (hU : 32 * (U+1) ≤ (b:ℤ))
    (ht : Fintype.card Y ≤ b) (he : Even (Fintype.card Y))
    (r : Primary q m → Step) (hs : |∑ y, surplus (w y) r| ≤ Fintype.card Y)
    (hp : Even (∑ y, surplus (w y) r)) :
    ∃ (a : Primary q m → State) (f : H → State),
      (∀ i, (f i).1 = l ∧ (f i).2.2.1 = none) ∧ (∑ i, step (f i).2.1) = u ∧
      (∀ p, flow J.rev f a p = 0) ∧
      (∀ y, gain (primary M B) a (w y) = surplus (w y) r) ∧
      ∀ p, count o p.2 + loadAt (primary M B) a w p + flow J a f p = d := by
  have he' : Even (∑ p, noise w r p) := (noise_sum w r he).symm ▸ hp
  have hs' : |∑ p, noise w r p| ≤ Fintype.card (Primary q m) := by
    rw [noise_sum w r he, hcard]
    exact hs.trans (by exact_mod_cast ht)
  obtain ⟨bits,hz⟩ := intrinsic_zero M (noise w r) he' hs'
  have hn := intrinsic_norm (noise w r) M.mark bits
    (noise_bound w r he hw) (by rw [hcard]; exact hU)
  rw [hcard] at hn
  let adjustment := fun p => -residual (noise w r) M.mark bits p
  have hz' : (∑ p, adjustment p) = 0 := by simp only [adjustment, sum_neg_distrib, hz, neg_zero]
  obtain ⟨f,hf,hfu,hfJ⟩ := hJ l u v hu hv adjustment hz' hn
  obtain ⟨hj,hj'⟩ := hfJ (setPrimary l r bits)
  refine ⟨setPrimary l r bits, f, hf, hfu, hj', fun y => primary_gain M B _ _ _ _, ?_⟩
  intro p
  rw [primary_load, hj]
  unfold adjustment
  have ho' := ho p.2
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem correct_all (M : Matching (Primary q m)) (B : PrimaryLines (Primary q m))
    (J : Wire (Primary q m) H) (D : Design q H) (E : Design q W)
    (hJ : Operates J b) (hD : HelperLaw D t)
    (hE : ∀ l e, Even e → |e| ≤ 6*(t:ℤ) → Shifts E t l e)
    (hb : b = m*q) (ht : 0 < t) (he : Even t) (htb : t ≤ b) :
    Assembly.CanCorrect (whole (primary M B) E D J) m t := by
  intro X Y _ _ o w z d U R hy ho hd hmat hw hU hz hR hp
  rw [← hb] at ho hU
  obtain ⟨l,u,v,hu,hv,hl,hl'⟩ := layout_exists o d b (by omega) htb he ho hd
  have ht' : 0 < Fintype.card Y := hy.symm ▸ ht
  have hR' : 4*(Fintype.card Y:ℝ) ≤ R^2 := by rw [hy]; exact hR
  obtain ⟨e,r,hb',he',hr,hs,hp'⟩ := sender_selection ht' hz hR' hp hmat
  rw [hy] at hb'
  obtain ⟨g,hg,hg'⟩ := hE l e he' hb'
  have hc : Fintype.card (Primary q m) = b := by simp [Primary, hb, Nat.mul_comm]
  obtain ⟨a,f,hf,hfu,hj,ha,ha'⟩ := primary_controls M B J hJ hc o w l d U u v hu hv
    (by rw [hy]; exact hl') hw hU (by omega) (hy.symm ▸ he) r hs hp'
  obtain ⟨hfg,hfl⟩ := hD l f hf
  refine ⟨assign a g f, complete_of_load ?_ ?_⟩
  · intro y
    rw [whole_gain _ _ _ _ _ _ _ _ (hfg _), ha, hg, hr]
  · exact whole_load _ _ _ _ _ _ _ w l u hfu hj (hfl hy w) (hg' hy w) o d hl ha'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def slotBound (K h b t : ℕ) : ℕ :=
  37*b + 6*(K*2^h*(h+1)^2) + (Nat.log 2 (6*t)+1)*(10*t+8)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem specification (hh : 2 ≤ h) (hb : b = 2^h) (hq : q*m = b)
    (ht : 0 < t) (he : Even t) (htb : t ≤ b)
    (htrans : Shift.Transfers K h (Pair (Primary q m))) :
    ∃ (S : Type) (_ : Fintype S) (D : Design q S),
      Fintype.card S ≤ slotBound K h b t ∧ Assembly.CanCorrect D m t := by
  have hc : Fintype.card (Primary q m) = b := by simp [Primary,hq]
  obtain ⟨H, _, J, hHe, hHl, hHu, hJ⟩ := operated_wire (hc.trans hb) hb htrans
  obtain ⟨D,hD⟩ := helper_exists q (t:=t) hHe (by omega)
  obtain ⟨W, _, E, hW, hE⟩ := shift_bank q t ht
  have h4 : 4 ∣ Fintype.card (Primary q m) := by
    rw [hc,hb]
    exact Nat.pow_dvd_pow 2 hh
  have h3 : 3 ≤ Fintype.card (Primary q m) := by omega
  obtain ⟨M⟩ := matching_exists _ h4
  obtain ⟨B⟩ := primary_lines h3
  refine ⟨Slots (Primary q m) W H, inferInstance, whole (primary M B) E D J, ?_, ?_⟩
  · simp only [Slots, Triple, Fintype.card_sum, hc, slotBound]
    omega
  · exact correct_all M B J D E hJ hD hE (by rw [Nat.mul_comm, hq]) ht he htb
end
end Bounty.Regular82.Bank
end SourceBank
section SourceShiftFlow
namespace Bounty.Regular82.Shift
open Finset
variable {I J X Y : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Small (x : I → ℤ) : Prop := ∀ i, |x i| ≤ 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Represents [Fintype J] (A : J → I → ℤ) (d : I → ℤ) : Prop :=
  ∃ c : J → ℤ, Small c ∧ ∀ i, ∑ j, c j * A j i = d i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Covers (n : ℕ) (I : Type) (V P : (I → ℤ) → Prop) : Prop :=
  ∃ (J : Type) (_ : Fintype J), Fintype.card J ≤ n ∧
    ∃ A : J → I → ℤ, (∀ j, V (A j)) ∧ ∀ d, P d → Represents A d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Covers.add {n m : ℕ} {V P Q R : (I → ℤ) → Prop}
    (hP : Covers n I V P) (hQ : Covers m I V Q)
    (hs : ∀ d, R d → ∃ a b, P a ∧ Q b ∧ ∀ i, a i + b i = d i) :
    Covers (n+m) I V R := by
  obtain ⟨J, fJ, hj, A, hA, hp⟩ := hP
  obtain ⟨K, fK, hk, B, hB, hq⟩ := hQ
  refine ⟨J ⊕ K, inferInstance, ?_, Sum.elim A B, ?_, ?_⟩
  · rw [Fintype.card_sum]; exact Nat.add_le_add hj hk
  · rintro (j | k)
    · exact hA j
    · exact hB k
  · intro d hd
    obtain ⟨a, b, h1, h2, h3⟩ := hs d hd
    obtain ⟨c, hc, he⟩ := hp a h1
    obtain ⟨e, he', hf⟩ := hq b h2
    refine ⟨Sum.elim c e, ?_, ?_⟩
    · rintro (j | k)
      · exact hc j
      · exact he' k
    · intro i
      rw [Fintype.sum_sum_type]
      simpa only [Sum.elim_inl, Sum.elim_inr, he, hf] using
        (show (∑ j, c j * A j i) + (∑ k, e k * B k i) = d i by rw [he, hf, h3])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Covers.reindex {n : ℕ} {V P : (I → ℤ) → Prop} {W Q : (J → ℤ) → Prop}
    (h : Covers n I V P) (e : I ≃ J)
    (hv : ∀ v, V v → W (v ∘ e.symm))
    (hp : ∀ d, Q d → P (d ∘ e)) :
    Covers n J W Q := by
  obtain ⟨K, fK, hk, A, hA, ha⟩ := h
  refine ⟨K, fK, hk, fun k => A k ∘ e.symm, fun k => hv _ (hA k), ?_⟩
  intro d hd
  obtain ⟨c, hc, he⟩ := ha _ (hp d hd)
  exact ⟨c, hc, fun j => by simpa using he (e.symm j)⟩
variable [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Balanced (x : I → ℤ) : Prop := Small x ∧ ∑ i, x i = 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Ball (b : ℤ) (x : I → ℤ) : Prop := (∑ i, x i ^ 2) ≤ b ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Block (b : ℤ) (d : X × Y → ℤ) : Prop :=
  (∀ x, ∑ y, d (x, y) = 0) ∧ Ball b d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem balanced_reindex (e : J ≃ I) (v : I → ℤ) (hv : Balanced v) : Balanced (v ∘ e) :=
  ⟨fun j => hv.1 (e j), (e.sum_comp v).trans hv.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ball_reindex {b : ℤ} (e : J ≃ I) (d : I → ℤ) (hd : Ball b d) : Ball b (d ∘ e) :=
  (e.sum_comp (fun i => d i ^ 2)).le.trans hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_energy (p q a : ℤ) (h : |p + q - 2*a| ≤ 1) :
    a^2 + (p+q-a)^2 ≤ p^2 + q^2 ∧ (p-a)^2 ≤ p^2 + q^2 := by
  rw [abs_le] at h
  have ha : (p-a) * (q-a) ≤ 0 := by
    rcases le_total p a with hpa | hap
    · rcases eq_or_lt_of_le hpa with he | hlt
      · simp [he]
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
    · rcases eq_or_lt_of_le hap with he | hlt
      · simp [he]
      exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (q+a), sq_nonneg (q-a), sq_nonneg (p+q)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def along (v : X × Y → ℤ) (t : X × Bool × Y) : ℤ :=
  if t.2.1 then -v (t.1,t.2.2) else v (t.1,t.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem along_balanced {v : X × Y → ℤ} (h : Small v) : Balanced (along v) := by
  constructor
  · rintro ⟨x, f, y⟩
    cases f <;> simpa [along] using h (x, y)
  · simp [along, Fintype.sum_prod_type, sum_neg_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem along_cover {n : ℕ} {b : ℤ} (h : Covers n (X × Y) Small (Ball b)) :
    Covers n (X × Bool × Y) Balanced (fun v => ∃ w, Ball b w ∧ along w = v) := by
  obtain ⟨K, fK, hk, A, hA, ha⟩ := h
  refine ⟨K, fK, hk, fun k => along (A k), fun k => along_balanced (hA k), ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨c, hc, he⟩ := ha w hw
  refine ⟨c, hc, ?_⟩
  rintro ⟨x, f, y⟩
  cases f <;> simp [along, sum_neg_distrib, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem split {b : ℤ} (d : X × Bool × Y → ℤ) (hd : Block b d) :
    ∃ w : X × Y → ℤ, Ball b w ∧
      Block b (fun t : (X × Bool) × Y =>
        d (t.1.1,t.1.2,t.2) - along w (t.1.1,t.1.2,t.2)) := by
  let p := fun x y => d (x,false,y)
  let q := fun x y => d (x,true,y)
  have hs (x) : ∑ y, (p x y + q x y) = 2 * (0:ℤ) := by
    simpa [p, q, Fintype.sum_prod_type, sum_add_distrib, add_comm] using hd.1 x
  choose a ha he using fun x => halve _ _ (hs x)
  let w := fun t : X × Y => p t.1 t.2 - a t.1 t.2
  have hE : (∑ x, ∑ y, (p x y ^ 2 + q x y ^ 2)) ≤ b^2 := by
    simpa [Ball, p, q, Fintype.sum_prod_type, sum_add_distrib, add_comm] using hd.2
  refine ⟨w, ?_, ?_, ?_⟩
  · unfold Ball
    rw [Fintype.sum_prod_type]
    exact le_trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
      (pair_energy _ _ _ (he x y)).2) hE
  · rintro ⟨x, f⟩
    have hp := hs x
    rw [sum_add_distrib] at hp
    cases f <;> simp [along, w, sum_sub_distrib, ha,
      show (fun y => d (x,true,y)) = q x from rfl] <;> linarith
  · unfold Ball
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply le_trans _ hE
    refine sum_le_sum fun x _ => ?_
    rw [Fintype.sum_bool, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    simpa [along, w, p, q, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
      (pair_energy _ _ _ (he x y)).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_cover {n b : ℕ}
    (h : ∀ (I : Type) [Fintype I], Fintype.card I = b → Covers n I Small (Ball b))
    (k : ℕ) (hy : Fintype.card Y = 2^k) (hxy : Fintype.card X * Fintype.card Y = 2*b) :
    Covers (k*n) (X × Y) Balanced (Block b) := by
  induction k generalizing X Y with
  | zero =>
    obtain ⟨y, hy'⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card Y = 1 by simpa using hy)
    have : Unique Y := ⟨⟨y⟩, hy'⟩
    refine ⟨Empty, inferInstance, by simp, fun e => e.elim, fun e => e.elim, ?_⟩
    intro d hd
    refine ⟨fun e => e.elim, fun e => e.elim, ?_⟩
    rintro ⟨x, z⟩
    simpa [show z = default from Subsingleton.elim _ _] using (hd.1 x).symm
  | succ k ih =>
    let Z := Fin (2^k)
    have hz : Fintype.card Z = 2^k := Fintype.card_fin _
    have h' : Fintype.card X * 2^k = b := by
      rw [hy, pow_succ] at hxy
      nlinarith
    let e : (Bool × Z) ≃ Y := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_bool, hz, hy, pow_succ, mul_comm])
    have h1 := along_cover (h (X × Z) (by rw [Fintype.card_prod, hz, h']))
    have h2 := ih (X := X × Bool) hz (by
      rw [Fintype.card_prod, Fintype.card_bool, hz, ← h']
      ring)
    let a := Equiv.prodAssoc X Bool Z
    have h3 : Covers (k*n) (X × Bool × Z) Balanced
        (fun v => Block (b:ℤ) (v ∘ a)) :=
      h2.reindex a (balanced_reindex a.symm) (fun _ hQ => hQ)
    have h4 : Covers (n + k*n) (X × Bool × Z) Balanced (Block b) := by
      apply h1.add h3
      intro d hd
      obtain ⟨w, hw, hb⟩ := split d hd
      exact ⟨along w, fun t => d t - along w t, ⟨w, hw, rfl⟩, hb,
        fun _ => add_sub_cancel _ _⟩
    rw [Nat.succ_mul, add_comm]
    let E := Equiv.prodCongr (Equiv.refl X) e
    apply h4.reindex E (balanced_reindex E.symm)
    intro d hd
    exact ⟨fun x => (e.sum_comp fun y => d (x,y)).trans (hd.1 x), ball_reindex E d hd.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfer_of_cover {h K : ℕ} {R : Type} [Fintype R]
    (hcard : Fintype.card R = 2 * 2^h)
    (hc : ∀ (I : Type) [Fintype I], Fintype.card I = 2^h →
      Covers (K * 2^h * (h+1)) I Small (Ball ((2:ℤ)^h))) : Transfers K h R := by
  have ha : Covers ((h+1) * (K * 2^h * (h+1))) (Unit × R) Balanced
      (Block ((2:ℤ)^h)) := by
    simpa using block_cover (b := 2^h) (X := Unit) (Y := R)
      (n := K * 2^h * (h+1)) (fun I _ hi => by simpa using hc I hi)
      (h+1) (by rw [hcard, pow_succ, mul_comm]) (by simp [hcard])
  let e := Equiv.punitProd R
  obtain ⟨J, fJ, hj, A, hA, ha⟩ := ha
  let f := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, hj.trans (le_of_eq (by ring)), fun j => A (f j) ∘ e.symm,
    fun j => (balanced_reindex e.symm _ (hA (f j))).1,
    fun j => (balanced_reindex e.symm _ (hA (f j))).2, ?_⟩
  intro d hz hd
  have hb : Ball ((2:ℤ)^h) d := by
    unfold Ball
    have hn := sum_nonneg (s := univ) fun i _ => sq_nonneg (d i)
    linarith
  obtain ⟨c, hC, he⟩ := ha (d ∘ e) ⟨fun _ => hz, ball_reindex e d hb⟩
  refine ⟨c ∘ f, fun j => hC (f j), ?_⟩
  intro i
  exact (f.sum_comp fun j => c j * A j (e.symm i)).trans
    (by simpa using he (e.symm i))
end Bounty.Regular82.Shift
end SourceShiftFlow
section SourceShiftCarry
namespace Bounty.Regular82.Shift
open Finset
variable {I : Type} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unary (m : ℕ) (z : ℤ) (hz : |z| ≤ (m:ℤ)) :
    ∃ c : Fin m → ℤ, Small c ∧ ∑ j, c j = z := by
  classical
  rw [abs_le] at hz
  obtain ⟨T, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
    (n := z.natAbs) (by simpa using (show z.natAbs ≤ m by omega))
  refine ⟨fun i => if i ∈ T then (if 0 ≤ z then (1:ℤ) else -1) else 0, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ T <;> by_cases hs : 0 ≤ z <;> norm_num [hi, hs]
  · rw [← sum_filter]
    by_cases h : 0 ≤ z
    · simp [h, ht]
    · simp [h, ht, abs_of_neg (lt_of_not_ge h)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_cover (I : Type) [Fintype I] :
    Covers (Fintype.card I) I Small Small := by
  classical
  refine ⟨I, inferInstance, le_rfl, fun i j => if i = j then 1 else 0, ?_, ?_⟩
  · intro i j
    by_cases he : i = j <;> simp [he]
  · exact fun d hd => ⟨d, hd, fun _ => by simp⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Test (W : I → I → ℤ) (m : ℕ) (d : I → ℤ) : Prop :=
  ∀ j, |∑ i, W j i * d i| ≤ (m:ℤ) * Fintype.card I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def extBit (f : Bool) (x : I → ℤ) (t : Bool × I) : ℤ :=
  if f && t.1 then -x t.2 else x t.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def layer (W : I → I → ℤ) (j : Bool × I) := extBit j.1 (W j.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def combine (f : Bool) (x : Bool × I → ℤ) (i : I) : ℤ :=
  x (false, i) + (if f then -x (true, i) else x (true, i))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def halfBit (f : Bool) (x : Bool × I → ℤ) (i : I) : ℤ := combine f x i / 2
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_ext {x : I → ℤ} (f : Bool) (hx : Small x) : Small (extBit f x) := by
  rintro ⟨b,i⟩
  cases f <;> cases b <;> simpa [extBit] using hx i
omit [Fintype I] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem carry (x : Bool × I → ℤ) :
    Small (fun t => x t - (extBit false (halfBit false x) t + extBit true (halfBit true x) t)) := by
  rintro ⟨b,i⟩
  rw [abs_le]
  cases b <;> simp only [halfBit, combine, extBit, Bool.false_eq_true,
    Bool.false_and, Bool.and_false, Bool.true_and, ↓reduceIte] <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_half {W : I → I → ℤ} (hw : ∀ j, Small (W j)) {m : ℕ}
    {d : Bool × I → ℤ} (hd : Test (layer W) m d) (f : Bool) :
    Test W (m+1) (halfBit f d) := by
  intro j
  have hp : |∑ i, W j i * combine f d i| ≤
      (m:ℤ) * (2 * Fintype.card I) := by
    have h := hd (f,j)
    cases f <;>
      simpa [layer, extBit, combine, Fintype.sum_prod_type, sum_add_distrib, mul_add,
        Fintype.card_prod, add_comm] using h
  have he : |∑ i, W j i * (combine f d i - 2 * halfBit f d i)| ≤
      (Fintype.card I:ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : I, (1:ℤ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        have ht : |combine f d i - 2 * halfBit f d i| ≤ 1 := by
          rw [abs_le]; unfold halfBit; omega
        simpa using mul_le_mul (hw j i) ht (abs_nonneg _) zero_le_one
      _ = _ := by simp
  simp_rw [mul_sub, mul_left_comm (W j _) (2:ℤ), sum_sub_distrib, ← mul_sum] at he
  rw [abs_le] at he hp ⊢
  push_cast
  constructor <;> linarith [show (0:ℤ) ≤ Fintype.card I by positivity]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ext_cover {n : ℕ} {P : (I → ℤ) → Prop}
    (h : Covers n I Small P) (f : Bool) :
    Covers n (Bool × I) Small (fun v => ∃ x, P x ∧ extBit f x = v) := by
  obtain ⟨J, fJ, hj, A, hA, ha⟩ := h
  refine ⟨J, fJ, hj, fun j => extBit f (A j), fun j => small_ext _ (hA j), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hc, he⟩ := ha _ hx
  refine ⟨c, hc, ?_⟩
  rintro ⟨b,i⟩
  cases b <;> cases f <;> simp [extBit, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layer_cover {n m : ℕ} {W : I → I → ℤ} (hw : ∀ j, Small (W j))
    (h : Covers n I Small (Test W (m+1))) :
    Covers (n+n+Fintype.card (Bool × I)) (Bool × I) Small (Test (layer W) m) := by
  have h2 : Covers (n+n) (Bool × I) Small (fun v =>
      ∃ d, Test (layer W) m d ∧ ∀ t,
        extBit false (halfBit false d) t + extBit true (halfBit true d) t = v t) := by
    apply (ext_cover h false).add (ext_cover h true)
    rintro _ ⟨d, hd, he⟩
    exact ⟨_, _, ⟨_, test_half hw hd false, rfl⟩, ⟨_, test_half hw hd true, rfl⟩, he⟩
  apply h2.add (unit_cover _)
  intro d hd
  exact ⟨_, _, ⟨d, hd, fun _ => rfl⟩, carry d, fun _ => add_sub_cancel _ _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem walsh_cover (h m : ℕ) (hi : Fintype.card I = 2^h) :
    ∃ W : I → I → ℤ, (∀ j, Small (W j)) ∧
      Covers ((m+2*h) * 2^h) I Small (Test W m) := by
  induction h generalizing I m with
  | zero =>
    obtain ⟨y, hy⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card I = 1 by simpa using hi)
    have : Unique I := ⟨⟨y⟩, hy⟩
    refine ⟨fun _ _ => 1, fun _ _ => by simp, Fin m, inferInstance, by simp,
      fun _ _ => 1, fun _ _ => by simp, ?_⟩
    intro d hd
    obtain ⟨c, hc, he⟩ := unary m (d default) (by simpa [hi] using hd default)
    exact ⟨c, hc, fun i => by simp [he, show i = default from Subsingleton.elim _ _]⟩
  | succ h ih =>
    let J := Fin (2^h)
    have hj : Fintype.card J = 2^h := Fintype.card_fin _
    let e : Bool × J ≃ I := Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_bool, hj, hi, pow_succ, mul_comm])
    obtain ⟨W, hw, hc⟩ := ih (m+1) hj
    refine ⟨fun j => layer W (e.symm j) ∘ e.symm,
      fun j i => small_ext _ (hw (e.symm j).2) (e.symm i), ?_⟩
    have hk : (m + 2*(h+1)) * 2^(h+1) =
        (m+1+2*h)*2^h + (m+1+2*h)*2^h + Fintype.card (Bool × J) := by
      rw [Fintype.card_prod, Fintype.card_bool, hj, pow_succ]
      ring
    rw [hk]
    apply (layer_cover hw hc).reindex e (fun v hv i => hv (e.symm i))
    intro d hd j
    have ht := hd (e j)
    rw [← e.sum_comp, ← Fintype.card_congr e] at ht
    simpa [Function.comp] using ht
end Bounty.Regular82.Shift
end SourceShiftCarry
section SourceShiftRound
namespace Bounty.Regular82.Shift
open Finset Real
variable {I J : Type} [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bernoulli_bound {x a : ℝ} (hx : |x| ≤ 1) (ha : |a| ≤ 1) (b : ℝ) :
    (1 + x) / 2 * exp (b + a * (x - 1) / 2) +
    (1 - x) / 2 * exp (b + a * (x + 1) / 2) ≤ exp (b + a^2) := by
  have he (y : ℝ) (hy : |y| ≤ 2) : exp (a*y/2) ≤ 1 + a*y/2 + a^2 := by
    have hab : |a*y/2| ≤ |a| := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (div_le_iff₀ (by norm_num)).mpr (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    have ht := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hab.trans ha))).2
    linarith [sq_le_sq.mpr hab]
  rw [abs_le] at hx
  rw [exp_add, exp_add, exp_add]
  have h1 := mul_le_mul_of_nonneg_left (he (x-1) (abs_le.mpr (by constructor <;> linarith)))
    (show 0 ≤ (1+x)/2 by linarith)
  have h2 := mul_le_mul_of_nonneg_left (he (x+1) (abs_le.mpr (by constructor <;> linarith)))
    (show 0 ≤ (1-x)/2 by linarith)
  rw [← mul_left_comm (exp b), ← mul_left_comm (exp b), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  linarith [add_one_le_exp (a^2)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem choose_sign {x : ℝ} (hx : |x| ≤ 1)
    (a b : I → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    ∃ t : ℤ, |t| ≤ 1 ∧ (∑ i, exp (b i + a i * (x - t) / 2)) ≤
      ∑ i, exp (b i + (a i)^2) := by
  let p := (1+x)/2
  let q := (1-x)/2
  have hp : 0 ≤ p := by unfold p; linarith [(abs_le.mp hx).1]
  have hq : 0 ≤ q := by unfold q; linarith [(abs_le.mp hx).2]
  have hpq : p+q = 1 := by unfold p q; ring
  let T := fun t : ℤ => ∑ i, exp (b i + a i * (x - t) / 2)
  have he : p * T 1 + q * T (-1) ≤ ∑ i, exp (b i + (a i)^2) := by
    unfold p q T
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun i _ => by simpa using bernoulli_bound hx (ha i) (b i)
  rcases le_total (T 1) (T (-1)) with ht | ht
  · exact ⟨1, by norm_num, le_trans (show T 1 ≤ _ by
      nlinarith [mul_le_mul_of_nonneg_left ht hq, congrArg (· * T 1) hpq]) he⟩
  · exact ⟨-1, by norm_num, le_trans (show T (-1) ≤ _ by
      nlinarith [mul_le_mul_of_nonneg_left ht hp, congrArg (· * T (-1)) hpq]) he⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cond_exp (x : J → ℝ) (hx : ∀ j, |x j| ≤ 1)
    (a : I → J → ℝ) (ha : ∀ i j, |a i j| ≤ 1)
    (s : Finset J) (b : I → ℝ) :
    ∃ c : J → ℤ, Small c ∧
      (∑ i, exp (b i + ∑ j ∈ s, a i j * (x j - c j) / 2)) ≤
      ∑ i, exp (b i + ∑ j ∈ s, (a i j)^2) := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => exact ⟨fun _ => 0, fun _ => by simp, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨t, ht, h⟩ := choose_sign (hx j) (fun i => a i j)
      (fun i => b i + ∑ k ∈ s, (a i k)^2) (fun i => ha i j)
    obtain ⟨c, hc, he⟩ := ih (fun i => b i + a i j * (x j - t) / 2)
    refine ⟨Function.update c j t, ?_, ?_⟩
    · intro k
      by_cases hk : k = j
      · simpa [hk] using ht
      · simpa [Function.update_of_ne hk] using hc k
    · have heq (i) : (∑ k ∈ s, a i k * (x k - Function.update c j t k) / 2)
          = ∑ k ∈ s, a i k * (x k - c k) / 2 := by
        refine sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (show k ≠ j from fun h => hj (h ▸ hk))]
      simp only [sum_insert hj, Function.update_self, heq, ← add_assoc]
      refine he.trans ?_
      simpa only [add_right_comm] using h
variable [Fintype J]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem round_bound {h : ℕ} (hi : Fintype.card I = 2^h)
    (x : J → ℝ) (hx : ∀ j, |x j| ≤ 1) (a : I → J → ℝ)
    (ha : ∀ i j, |a i j| ≤ 1) {r : ℝ} (hr : ∀ i, (∑ j, (a i j)^2) ≤ r) :
    ∃ c : J → ℤ, Small c ∧
      ∀ i, |∑ j, a i j * (x j - c j)| ≤ 2 * ((h:ℝ) + 1 + r) := by
  let w := fun (t : I × Bool) (j : J) => if t.2 then a t.1 j else -a t.1 j
  have hw : ∀ i j, |w i j| ≤ 1 := by
    rintro ⟨i, f⟩ j
    cases f <;> simpa [w] using ha i j
  obtain ⟨c, hc, he⟩ := cond_exp x hx w hw univ (fun _ => 0)
  simp only [zero_add] at he
  have hcard : (Fintype.card (I × Bool) : ℝ) ≤ exp ((h:ℝ) + 1) := by
    have h1 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    rw [Fintype.card_prod, hi, Fintype.card_bool, ← pow_succ]
    push_cast
    simpa [← exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h1 (h+1)
  have hu (t : I × Bool) : (∑ j, w t j * (x j - c j) / 2) ≤ (h:ℝ) + 1 + r := by
    apply Real.exp_le_exp.mp
    refine (single_le_sum (f := fun i => exp (∑ j, w i j * (x j - c j) / 2))
      (fun i _ => (exp_pos _).le) (mem_univ t)).trans (he.trans ?_)
    calc
      _ ≤ ∑ _ : I × Bool, exp r := by
        refine sum_le_sum fun ⟨i,f⟩ _ => Real.exp_le_exp.mpr ?_
        cases f <;> simpa [w] using hr i
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, exp_add]
        exact mul_le_mul_of_nonneg_right hcard (exp_pos _).le
  refine ⟨c, hc, fun i => abs_le.mpr ?_⟩
  have h1 := hu (i, true)
  have h2 := hu (i, false)
  simp only [w, Bool.false_eq_true, ↓reduceIte, neg_mul, ← sum_div, sum_neg_distrib] at h1 h2
  constructor <;> linarith
end Bounty.Regular82.Shift
end SourceShiftRound
section SourceShiftCover
namespace Bounty.Regular82.Shift
open Finset
variable {I : Type} [Fintype I] {N h : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def proj (W : I → I → ℤ) (Z : I → Fin N → ℤ) (i : I) (j : Fin N) : ℝ :=
  (∑ k, (Z k j : ℝ) * W i k) / Fintype.card I
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cast_small {z : ℤ} (h : |z| ≤ 1) : |(z:ℝ)| ≤ 1 := by exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proj_small (W : I → I → ℤ) (Z : I → Fin N → ℤ)
    (hw : ∀ i, Small (W i)) (hz : ∀ i j, |Z i j| ≤ 1)
    (hi : Fintype.card I = 2^h) (i : I) (j : Fin N) : |proj W Z i j| ≤ 1 := by
  unfold proj
  have hp : 0 < (Fintype.card I:ℝ) := by rw [hi]; positivity
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, (1:ℝ) := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      simpa using mul_le_mul (cast_small (hz k j)) (cast_small (hw i k))
        (abs_nonneg _) zero_le_one
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proj_variance (W : I → I → ℤ) (Z : I → Fin N → ℤ)
    (hw : ∀ i, Small (W i)) (hi : Fintype.card I = 2^h)
    {C : ℝ} (hC : 0 < C) (hn : (N:ℝ) ≤ C * (2:ℝ)^h * ((h:ℝ)+1))
    (hop : ∀ u : I → ℝ, (∑ j, (∑ i, (Z i j : ℝ) * u i)^2) ≤ C * N * ∑ i, (u i)^2)
    (i : I) : (∑ j, (proj W Z i j)^2) ≤ C^2 * ((h:ℝ)+1) := by
  have hs : (∑ k, (W i k:ℝ)^2) ≤ (2:ℝ)^h := by
    calc
      _ ≤ ∑ _ : I, (1:ℝ) := by
        refine sum_le_sum fun k _ => ?_
        simpa using (sq_le_sq.mpr (show |(W i k:ℝ)| ≤ |(1:ℝ)| by
          simpa using cast_small (hw i k)))
      _ = _ := by simp [hi]
  simp only [proj, div_pow, ← sum_div, hi, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_le_iff₀ (by positivity)]
  refine (hop (fun k => W i k)).trans ?_
  calc
    _ ≤ C * (C * (2:ℝ)^h * ((h:ℝ)+1)) * (2:ℝ)^h :=
      mul_le_mul (mul_le_mul_of_nonneg_left hn hC.le) hs
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem proj_sum (W : I → I → ℤ) (Z : I → Fin N → ℤ)
    (hi : Fintype.card I = 2^h) (d : I → ℤ) (x : Fin N → ℝ)
    (he : ∀ i, ∑ j, (Z i j : ℝ) * x j = d i) (c : Fin N → ℤ) (i : I) :
    (∑ k, (W i k:ℝ) * ((d k:ℝ) - ∑ j, (c j:ℝ) * Z k j)) =
      (Fintype.card I:ℝ) * ∑ j, proj W Z i j * (x j - c j) := by
  have hp : (Fintype.card I:ℝ) ≠ 0 := by rw [hi]; positivity
  simp_rw [← he, ← sum_sub_distrib, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold proj
  rw [← mul_assoc, mul_div_cancel₀ _ hp, sum_mul]
  exact sum_congr rfl fun k _ => by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem residue (W : I → I → ℤ) (Z : I → Fin N → ℤ)
    (hw : ∀ i, Small (W i)) (hz : ∀ i j, |Z i j| ≤ 1)
    (hi : Fintype.card I = 2^h)
    {C : ℝ} (hC : 0 < C) (hn : (N:ℝ) ≤ C * (2:ℝ)^h * ((h:ℝ)+1))
    (hop : ∀ u : I → ℝ, (∑ j, (∑ i, (Z i j : ℝ) * u i)^2) ≤ C * N * ∑ i, (u i)^2)
    {a : ℕ} (ha : 2 * (1+C^2) ≤ (a:ℝ))
    (d : I → ℤ) (x : Fin N → ℝ) (hx : ∀ j, |x j| ≤ 1)
    (he : ∀ i, ∑ j, (Z i j : ℝ) * x j = d i) :
    ∃ c : Fin N → ℤ, Small c ∧
      Test W (a*(h+1)) (fun i => d i - ∑ j, c j * Z i j) := by
  obtain ⟨c, hc, hb⟩ := round_bound hi x hx (proj W Z)
    (proj_small W Z hw hz hi) (proj_variance W Z hw hi hC hn hop)
  refine ⟨c, hc, ?_⟩
  intro i
  have hh : |∑ k, (W i k:ℝ) * ((d k:ℝ) - ∑ j, (c j:ℝ) * Z k j)| ≤
      (a:ℝ) * ((h:ℝ)+1) * Fintype.card I := by
    rw [proj_sum W Z hi d x he c i, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I:ℝ)),
      mul_comm (Fintype.card I:ℝ)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (hb i).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ (h:ℝ) + 1 by positivity)]
  exact_mod_cast hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem cover {C : ℝ} (hC : 0 < C) {a m : ℕ} (ha : 2 * (1+C^2) ≤ (a:ℝ)) (hm : C ≤ (m:ℝ))
    (hi : Fintype.card I = 2^h) (Z : I → Fin N → ℤ)
    (hn : (N:ℝ) ≤ C * (2:ℝ)^h * ((h:ℝ)+1))
    (hz : ∀ i j, |Z i j| ≤ 1)
    (hu : ∀ u : I → ℝ, (∑ i, (u i)^2) = 1 → (2:ℝ)^h ≤ ∑ j, |∑ i, (Z i j : ℝ) * u i|)
    (hop : ∀ u : I → ℝ, (∑ j, (∑ i, (Z i j : ℝ) * u i)^2) ≤ C * N * ∑ i, (u i)^2) :
    Covers ((m + a + 2) * 2^h * (h+1)) I Small (Ball ((2:ℤ)^h)) := by
  obtain ⟨W, hw, hW⟩ := walsh_cover h (a*(h+1)) hi
  have hc : Covers N I Small (Represents fun j i => Z i j) :=
    ⟨Fin N, inferInstance, by simp, fun j i => Z i j, fun j i => hz i j, fun _ h => h⟩
  have h2 : Covers (N + (a*(h+1)+2*h) * 2^h) I Small (Ball ((2:ℤ)^h)) := by
    apply hc.add hW
    intro d hd
    have ht : (∑ i, (d i:ℝ)^2) ≤ ((2:ℝ)^h)^2 := by
      unfold Ball at hd
      exact_mod_cast hd
    obtain ⟨x, hx, he⟩ := Matrix82.cube Z (fun i => d i) (by positivity) ht hu
    obtain ⟨c, hc, ht⟩ := residue W Z hw hz hi hC hn hop ha d x hx he
    exact ⟨fun i => ∑ j, c j * Z i j, _, ⟨c, hc, fun _ => rfl⟩,
      ht, fun _ => add_sub_cancel _ _⟩
  obtain ⟨J, fJ, hJ, hA⟩ := h2
  have hn' : N ≤ m * 2^h * (h+1) := by
    have ht := hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity))
    exact_mod_cast ht
  refine ⟨J, fJ, hJ.trans ?_, hA⟩
  nlinarith [show (0:ℕ) ≤ 2^h by positivity]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Auxiliary : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, ∀ (I : Type) [Fintype I], Fintype.card I = 2^h →
    ∃ (N : ℕ) (Z : I → Fin N → ℤ), (N : ℝ) ≤ C * (2:ℝ)^h * ((h:ℝ)+1) ∧
    (∀ i j, |Z i j| ≤ 1) ∧
    (∀ u : I → ℝ, (∑ i, (u i)^2) = 1 → (2:ℝ)^h ≤ ∑ j, |∑ i, (Z i j : ℝ) * u i|) ∧
    (∀ u : I → ℝ, (∑ j, (∑ i, (Z i j : ℝ) * u i)^2) ≤ C * N * ∑ i, (u i)^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfers_of_auxiliary (h : Auxiliary) :
    ∃ K : ℕ, ∀ h : ℕ, ∀ (R : Type) [Fintype R],
      Fintype.card R = 2 * 2^h → Transfers K h R := by
  obtain ⟨C, hC, he⟩ := h
  obtain ⟨m, hm⟩ := exists_nat_gt C
  obtain ⟨a, ha⟩ := exists_nat_gt (2 * (1+C^2))
  refine ⟨m+a+2, ?_⟩
  intro h R _ hR
  apply transfer_of_cover hR
  intro I _ hi
  obtain ⟨N, Z, hn, hz, hu, hop⟩ := he h I hi
  exact cover hC ha.le hm.le hi Z hn hz hu hop
end Bounty.Regular82.Shift
end SourceShiftCover
section SourceShiftTransfers
namespace Bounty.Regular82.Shift
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordinary :
    ∃ K : ℕ, ∀ h : ℕ, ∀ (I : Type) [Fintype I], Fintype.card I = 2^h →
      ∃ n : ℕ, n ≤ K * 2^h * (h+1) ∧
        ∃ v : Fin n → I → ℤ, (∀ j i, |v j i| ≤ 1) ∧
        ∀ d : I → ℤ, (∑ i, d i ^ 2) ≤ ((2:ℤ)^h)^2 →
          ∃ c : Fin n → ℤ, (∀ j, |c j| ≤ 1) ∧ ∀ i, ∑ j, c j * v j i = d i := by
  obtain ⟨C, hC, he⟩ := Matrix82.exists_aux
  obtain ⟨m, hm⟩ := exists_nat_gt C
  obtain ⟨a, ha⟩ := exists_nat_gt (2 * (1+C^2))
  refine ⟨m+a+2, ?_⟩
  intro h I _ hi
  obtain ⟨N, Z, hn, hz, hu, hop⟩ := he h I hi
  obtain ⟨J, fJ, hj, A, hA, hD⟩ := cover hC ha.le hm.le hi Z hn hz hu hop
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, hj, fun j => A (e j), fun j => hA (e j), ?_⟩
  intro d hd
  obtain ⟨c, hc, hs⟩ := hD d hd
  exact ⟨c ∘ e, fun j => hc (e j), fun i =>
    (e.sum_comp fun j => c j * A j i).trans (hs i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem transfers :
    ∃ K : ℕ, ∀ h : ℕ, ∀ (R : Type) [Fintype R],
      Fintype.card R = 2 * 2^h → Transfers K h R :=
  transfers_of_auxiliary Matrix82.exists_aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem controls :
    ∃ K : ℕ, ∀ h : ℕ, ∀ (R : Type) [Fintype R], Fintype.card R = 2 * 2^h →
      ∃ n : ℕ, n ≤ K * 2^h * (h+1)^2 ∧
        ∃ edge : Fin n → {z : ℤ // |z| ≤ 1} → Bool → R → Bool,
          (∀ j s b, ∑ i, ((edge j s b i).toNat : ℤ) = (2:ℤ)^h) ∧
          ∀ d : R → ℤ, (∑ i, d i) = 0 → 4 * (∑ i, d i ^ 2) ≤ ((2:ℤ)^h)^2 →
            ∃ f : Fin n → {z : ℤ // |z| ≤ 1}, ∀ i,
              ∑ p : Fin n × Bool, ((edge p.1 (f p.1) p.2 i).toNat : ℤ) = n + d i := by
  obtain ⟨K, hK⟩ := transfers
  refine ⟨K, ?_⟩
  intro h R _ hr
  exact family R hr (hK h R hr) (fun z : {z : ℤ // |z| ≤ 1} => z.val)
    (fun z => z.property) (fun z hz => ⟨⟨z,hz⟩, rfl⟩)
end Bounty.Regular82.Shift
end SourceShiftTransfers
section SourceBankUniversal
namespace Bounty.Regular82.Bank
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem universal :
    ∃ K : ℕ, ∀ {q m t h : ℕ}, 2 ≤ h → q*m = 2^h → 0 < t → Even t → t ≤ q*m →
      ∃ (S : Type) (_ : Fintype S) (D : Design q S),
        Fintype.card S ≤ slotBound K h (q*m) t ∧ Assembly.CanCorrect D m t := by
  obtain ⟨K,hK⟩ := Shift.transfers
  refine ⟨K, ?_⟩
  intro q m t h hh hb ht he htb
  have hc : Fintype.card (Pair (Primary q m)) = 2 * 2^h := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, hb, mul_comm]
  exact specification hh hb rfl ht he htb (hK h _ hc)
end Bounty.Regular82.Bank
end SourceBankUniversal
section SourceTraceTrial
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {W I T A : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Trials (I T A : Type) := I → T → A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def recode [DecidableEq A] (b : A) (target : W → Trials I T A) :
    W × Trials I T A ≃ W × Trials I T A where
  toFun p := (p.1, fun i j => Equiv.swap b (target p.1 i j) (p.2 i j))
  invFun p := (p.1, fun i j => Equiv.swap b (target p.1 i j) (p.2 i j))
  left_inv := by intro p; simp
  right_inv := by intro p; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem recode_hit [DecidableEq A] (b : A) (target : W → Trials I T A)
    (p : W × Trials I T A) (i : I) (j : T) :
    ((recode b target) p).2 i j = b ↔ p.2 i j = target p.1 i j := by
  change Equiv.swap b (target p.1 i j) (p.2 i j) = b ↔ _
  rw [← Equiv.eq_symm_apply]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Hits (b : A) (r : Trials I T A × Trials I T A × Trials I T A) : Prop :=
  ∀ i, ∃ j, r.1 i j = b ∧ r.2.1 i j = b ∧ r.2.2 i j = b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def bundle (I T A : Type) :
    Trials I T A × Trials I T A × Trials I T A ≃ Trials I T (A × A × A) where
  toFun r i j := (r.1 i j, r.2.1 i j, r.2.2 i j)
  invFun f := (fun i j => (f i j).1, fun i j => (f i j).2.1, fun i j => (f i j).2.2)
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl
variable (I T) [Fintype I] [Fintype T] [Fintype A] [DecidableEq A] [DecidableEq I] [DecidableEq T]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem one_slot_card (b : A) :
    Fintype.card {f : T → A // ∃ j, f j = b} =
      Fintype.card A ^ Fintype.card T - (Fintype.card A - 1) ^ Fintype.card T := by
  let miss (f : T → A) := ∀ j, f j ≠ b
  let e : {f : T → A // ∃ j, f j = b} ≃ {f : T → A // ¬ miss f} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun f => by simp [miss])
  let e' : {f : T → A // miss f} ≃ (T → {x : A // x ≠ b}) :=
    Equiv.subtypePiEquivPi (p := fun (_ : T) (x : A) => x ≠ b)
  have hc : Fintype.card {x : A // x ≠ b} = Fintype.card A - 1 := by
    simpa only [Fintype.card_subtype_eq] using Fintype.card_subtype_compl (fun x => x = b)
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_congr e',
    Fintype.card_fun, Fintype.card_fun, hc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem success_card (b : A) :
    (univ.filter (Hits (I:=I) (T:=T) b)).card =
      (Fintype.card (A × A × A) ^ Fintype.card T -
       (Fintype.card (A × A × A) - 1) ^ Fintype.card T) ^ Fintype.card I := by
  let e : {r : Trials I T A × Trials I T A × Trials I T A // Hits b r} ≃
      (I → {f : T → A × A × A // ∃ j, f j = (b,b,b)}) :=
    (Equiv.subtypeEquiv (bundle I T A)
      (p := Hits b) (q := fun f => ∀ i, ∃ j, f i j = (b,b,b))
      (fun r => by simp [Hits, bundle])).trans
        (Equiv.subtypePiEquivPi (p := fun (_ : I) (f : T → A × A × A) =>
          ∃ j, f j = (b,b,b)))
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, one_slot_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem success_lower (b : A) :
    (1 - (Fintype.card I : ℝ) *
      (((Fintype.card (A × A × A) : ℝ) - 1) / Fintype.card (A × A × A)) ^ Fintype.card T) *
      Fintype.card (Trials I T A × Trials I T A × Trials I T A) ≤
      ((univ.filter (Hits (I:=I) (T:=T) b)).card : ℝ) := by
  let _ : Nonempty A := ⟨b⟩
  let k : ℕ := Fintype.card (A × A × A)
  have hk : 1 ≤ k := Fintype.card_pos
  have hkl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hp : (k - 1) ^ Fintype.card T ≤ k ^ Fintype.card T :=
    Nat.pow_le_pow_left (Nat.sub_le k 1) _
  have h1 : (((k : ℝ) - 1) / k) ^ Fintype.card T ≤ 1 :=
    pow_le_one₀ (div_nonneg (sub_nonneg.mpr hkl) hkp.le)
      ((div_le_one hkp).mpr (sub_le_self _ zero_le_one))
  rw [success_card, Fintype.card_congr (bundle I T A)]
  unfold Trials
  rw [Fintype.card_fun, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub hp, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hk, Nat.cast_one]
  have hh := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(((k : ℝ) - 1) / k) ^ Fintype.card T
    by linarith) (Fintype.card I)
  rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hh
  refine (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤
    ((k:ℝ) ^ Fintype.card T) ^ Fintype.card I)).trans_eq ?_
  rw [← mul_pow, sub_mul, one_mul, div_pow, div_mul_cancel₀ _ (by positivity)]
end
end Bounty.Regular82.Trace
end SourceTraceTrial
section SourceBankTrials
namespace Bounty.Regular82.Trace
open Real Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem index_card (q : ℕ) (S T : Type) [Fintype S] [Fintype T] :
    Fintype.card ((Bool × Fin q) ⊕ (S × T × Bank.State × Bool)) =
      2*q + Fintype.card S * Fintype.card T * 216 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_option, Bank.Step]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem miss_bound {k s : ℝ} (hk : 1 ≤ k) (hs : 0 ≤ s) {t : ℕ}
    (ht : k * log (2*s) ≤ t) : s * ((k-1)/k)^t ≤ 1/2 := by
  rcases hs.eq_or_lt with he|hs
  · rw [← he]
    norm_num
  have hp : 0 < k := by linarith
  have hh : (k-1)/k ≤ exp (-(1/k)) := by
    rw [sub_div, div_self hp.ne']
    linarith [add_one_le_exp (-(1/k))]
  have hq : ((k-1)/k)^t ≤ (2*s)⁻¹ := by
    refine (pow_le_pow_left₀ (div_nonneg (by linarith) hp.le) hh t).trans ?_
    rw [← exp_nat_mul, ← exp_log (show 0 < 2*s by positivity), ← exp_neg, exp_le_exp,
      mul_neg, neg_le_neg_iff, mul_one_div]
    exact (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact ht)
  refine (mul_le_mul_of_nonneg_left hq hs.le).trans_eq ?_
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_success (S T : Type) [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    {A : Type} [Fintype A] [DecidableEq A] (b : A)
    (ht : (Fintype.card (A × A × A) : ℝ) * log (2 * Fintype.card S) ≤ Fintype.card T) :
    (1/2 : ℝ) * Fintype.card (Trials S T A × Trials S T A × Trials S T A) ≤
      ((univ.filter (Hits (I:=S) (T:=T) b)).card : ℝ) := by
  let _ : Nonempty A := ⟨b⟩
  have hk : (1:ℝ) ≤ Fintype.card (A × A × A) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A × A × A))
  have h := miss_bound hk (Nat.cast_nonneg (Fintype.card S)) ht
  refine le_trans ?_ (success_lower S T b)
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
end
end Bounty.Regular82.Trace
end SourceBankTrials
section SourceBankSize
namespace Bounty.Regular82.Bank
open Real Filter
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Letter := State × Bool → Bool
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trialFactor : ℝ := (2:ℝ)^216 * ((2:ℝ)^216 * (2:ℝ)^216)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def trials (L : ℝ) : ℕ := ⌈trialFactor * log L⌉₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def expandedBound (C : ℝ) := 4 + 216*C*(trialFactor+1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trialFactor_pos : 0 < trialFactor := by
  unfold trialFactor
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expandedBound_pos {C : ℝ} (hC : 0 < C) : 0 < expandedBound C := by
  have := trialFactor_pos
  unfold expandedBound
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trials_upper {L : ℝ} (he : 1 ≤ log L) :
    (trials L : ℝ) ≤ (trialFactor+1)*log L := by
  have hp := trialFactor_pos
  have hn : 0 ≤ trialFactor * log L := mul_nonneg hp.le (zero_le_one.trans he)
  unfold trials
  linarith only [Nat.ceil_lt_add_one hn,he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trials_lower {C L : ℝ} {s : ℕ} (hC : 0 < C)
    (he : 1 ≤ log L) (he' : 2*C ≤ (log L)^5)
    (hs : (s:ℝ)*(log L)^5 ≤ C*L) :
    trialFactor * log (2*(s:ℝ)) ≤ (trials L:ℝ) := by
  refine (mul_le_mul_of_nonneg_left ?_ trialFactor_pos.le).trans
    (Nat.le_ceil (trialFactor * log L))
  rcases Nat.eq_zero_or_pos s with h | h
  · simpa [h] using (zero_le_one.trans he)
  · refine Real.log_le_log (by positivity) ?_
    apply le_of_mul_le_mul_left _ hC
    linarith only [hs,mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α:=ℝ) s)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem expanded_size {C L : ℝ} {s : ℕ}
    (_hL : 0 < L) (he : 1 ≤ log L) (hq : 1 ≤ Scale.raw L 8)
    (hs : (s:ℝ)*(log L)^5 ≤ C*L) :
    ((2*Scale.width L + s * trials L * 216 : ℕ) : ℝ) * (log L)^4 ≤ expandedBound C * L := by
  have he0 := zero_lt_one.trans_le he
  have hq' : (Scale.width L:ℝ) * log L ^ 4 ≤ 2 * L := by
    have he' := pow_le_pow_right₀ he (by decide : 4 ≤ (8:ℕ))
    refine (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans ?_
    have h := Scale.width_high hq
    rw [Scale.raw, ← mul_div_assoc] at h
    exact (le_div_iff₀ (by positivity)).mp h
  have ht := trials_upper he
  have hst : (s:ℝ) * trials L * log L ^ 4 ≤ C*L*(trialFactor+1) := by
    have hf := trialFactor_pos
    calc
      _ ≤ (s:ℝ) * ((trialFactor+1) * log L) * log L ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
      _ = (s:ℝ) * (log L)^5 * (trialFactor+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  push_cast
  unfold expandedBound
  linarith only [hq', hst]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem trial_estimates {C : ℝ} (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, ∀ s : ℕ, (s:ℝ)*(log L)^5 ≤ C*L →
      trialFactor * log (2*(s:ℝ)) ≤ (trials L:ℝ) ∧
      ((2*Scale.width L + s * trials L * 216 : ℕ) : ℝ) * (log L)^4 ≤ expandedBound C * L := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (2*C))),
    (Scale.raw_tendsto 8).eventually (eventually_ge_atTop 1)] with L hL he hq s hs
  have he1 := (le_max_left _ _).trans he
  have he2 := (le_max_right _ _).trans he
  exact ⟨trials_lower hC he1 (he2.trans (le_self_pow₀ he1 (by decide))) hs,
    expanded_size hL he1 hq hs⟩
end
end Bounty.Regular82.Bank
end SourceBankSize
section SourceScaleSlots
namespace Bounty.Regular82.Scale
open Real Filter
variable {L : ℝ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primary_size (hL : 0 < L) (he : 2 ≤ log L)
    (hw : 1 ≤ raw L 8) (hq : 1 ≤ log (width L)) :
    (width L : ℝ) * mult L * log L ^ 7 ≤ 80 * L := by
  have he0 : 0 < log L := by linarith only [he]
  have he' := he.trans (le_self_pow₀ (show 1 ≤ log L by linarith only [he])
    (by decide : 8 ≠ (0 : ℕ)))
  have hq' : raw L 8 ≤ L / 2 := div_le_div_of_nonneg_left hL.le (by norm_num) he'
  have hq0 : 0 < (width L : ℝ) := by linarith only [width_low L, hw]
  have hql : log (width L) ≤ log L := log_le_log hq0 (by linarith only [hq', width_high hw])
  have hm : (mult L : ℝ) ≤ 2 * (20 * log (width L)) :=
    dyadic_high (by linarith only [hq])
  calc
    _ ≤ 2 * raw L 8 * (40 * log L) * log L ^ 7 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (width_high hw) (by linarith only [hm, hql])
        (Nat.cast_nonneg _) (by linarith only [hw])) (by positivity)
    _ = _ := by unfold raw; field_simp; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem layers {n : ℕ} (he : 1 ≤ log L) (hn : (2 : ℝ)^n ≤ L) :
    (n : ℝ) + 1 ≤ 3 * log L := by
  have hl := log_le_log (by positivity) hn
  rw [log_pow] at hl
  have h2 : 1 / 2 ≤ log 2 := by linarith only [log_two_gt_d9]
  linarith only [he, hl, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem size_total {e b t h j K N : ℝ}
    (he : 1 ≤ e) (hb : 0 ≤ b) (ht : 1 ≤ t) (hK : 0 ≤ K) (hh : 0 ≤ h)
    (hl : h + 1 ≤ 3 * e) (hj : j + 1 ≤ 3 * e)
    (h1 : b * e ^ 7 ≤ 80 * L) (h2 : t * e ^ 6 ≤ 2 * L)
    (hN : N ≤ 37 * b + 6 * (K * b * (h + 1)^2) + (j + 1) * (10 * t + 8)) :
    N * e ^ 5 ≤ (3068 + 4320 * K) * L := by
  have he0 : 0 < e := zero_lt_one.trans_le he
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hc : b * e ^ 5 ≤ 80 * L := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ he (by decide : 5 ≤ 7)) hb).trans h1
  have hd : K * b * (h + 1)^2 * e ^ 5 ≤ 720 * K * L := by
    calc
      _ ≤ K * b * (3 * e)^2 * e ^ 5 := by gcongr
      _ = 9 * K * (b * e ^ 7) := by ring
      _ ≤ 9 * K * (80 * L) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hs : (j + 1) * (10 * t + 8) * e ^ 5 ≤ 108 * L := by
    calc
      _ ≤ (3 * e) * (18 * t) * e ^ 5 := mul_le_mul_of_nonneg_right
        (mul_le_mul hj (by linarith only [ht]) (by positivity) (by positivity)) (by positivity)
      _ = 54 * (t * e ^ 6) := by ring
      _ ≤ _ := by linarith only [h2]
  linarith only [hc, hd, hs, mul_le_mul_of_nonneg_right hN (show 0 ≤ e ^ 5 by positivity)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem slots (K : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ (h N : ℕ),
    width L * mult L = 2 ^ h →
    N ≤ 37 * (width L * mult L) + 6 * (K * 2^h * (h+1)^2) +
      (Nat.log 2 (6 * senders L) + 1) * (10 * senders L + 8) →
    (N : ℝ) * (log L)^5 ≤ C * L := by
  refine ⟨3068 + 4320 * (K : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 80),
    (raw_tendsto 8).eventually (eventually_ge_atTop 1),
    (raw_tendsto 24).eventually (eventually_ge_atTop 2),
    log_width_tendsto.eventually (eventually_ge_atTop 1),
    senders_tendsto.eventually (eventually_ge_atTop 1)] with L hL he hw ht hq htp
  intro h N hh hN
  have he1 : 1 ≤ log L := by linarith only [he]
  have he0 : 0 < log L := zero_lt_one.trans_le he1
  have hb := primary_size hL (by linarith only [he]) hw hq
  have htp' : 1 ≤ (senders L : ℝ) := by exact_mod_cast htp
  have ht24 : (senders L : ℝ) * log L ^ 24 ≤ 2 * L := by
    have ht' := senders_high ht
    rw [raw, ← mul_div_assoc, le_div_iff₀ (by positivity)] at ht'
    exact ht'
  have ht6 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ he1 (by decide : 6 ≤ 24))
    (Nat.cast_nonneg (senders L))).trans ht24
  have hhh : (2 : ℝ)^h ≤ L := by
    have hh' : (width L : ℝ) * mult L = (2 : ℝ)^h := by exact_mod_cast hh
    rw [← hh']
    have hx := he.trans (le_self_pow₀ he1 (by decide : 7 ≠ (0 : ℕ)))
    have hz := mul_le_mul_of_nonneg_left hx
      (show 0 ≤ (width L : ℝ) * mult L by positivity)
    linarith only [hb, hz]
  have hj : (2 : ℝ) ^ Nat.log 2 (6 * senders L) ≤ L := by
    have hj' : (2 : ℝ) ^ Nat.log 2 (6 * senders L) ≤ 6 * (senders L : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show 6 * senders L ≠ 0 by omega)
    have hx := he.trans (le_self_pow₀ he1 (by decide : 6 ≠ (0 : ℕ)))
    linarith only [ht6, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (senders L)), hj', htp']
  rw [← hh] at hN
  refine size_total he1 (by positivity) htp' (Nat.cast_nonneg K) (Nat.cast_nonneg h)
    (layers he1 hhh) (layers he1 hj) hb ht6 ?_
  exact_mod_cast hN
end Bounty.Regular82.Scale
end SourceScaleSlots
section SourceBankScaled
namespace Bounty.Regular82.Bank
open Real Filter Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Transcript (L : ℝ) (S : Type) := Trace.Trials S (Fin (trials L)) Letter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev Enlarged (L : ℝ) (S : Type) :=
  (Bool × Fin (Scale.width L)) ⊕ (S × Fin (trials L) × State × Bool)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure AtScale (C L : ℝ) (S : Type) [Fintype S] (D : Design (Scale.width L) S) : Prop where
  correct : Assembly.CanCorrect D (Scale.mult L) (Scale.senders L)
  small : 32 * (⌊10 * (Scale.senders L:ℝ) * Real.log (Scale.width L)⌋ + 1) ≤
    ((Scale.mult L * Scale.width L : ℕ) : ℤ)
  positive : 0 < Scale.senders L
  even : Even (Scale.senders L)
  count : (Fintype.card S:ℝ) * (log L)^5 ≤ C * L
  enlarged : (Fintype.card (Enlarged L S):ℝ) * (log L)^4 ≤ expandedBound C * L
  threshold : trialFactor * log (2 * Fintype.card S) ≤ (trials L:ℝ)
section
variable [Fintype Letter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem letter_card : Fintype.card Letter = (2:ℕ)^216 := by
  have hc : Fintype.card (State × Bool) = 216 := by
    rw [Fintype.card_prod, state_card, Fintype.card_bool]
  let e : Letter ≃ (Fin 216 → Bool) :=
    Equiv.arrowCongr (Fintype.equivFinOfCardEq hc) (Equiv.refl Bool)
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem letter_cube : (Fintype.card (Letter × Letter × Letter):ℝ) = trialFactor := by
  rw [Fintype.card_prod, Fintype.card_prod, letter_card]
  unfold trialFactor
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem AtScale.success {C L : ℝ} {S : Type} [Fintype S] [DecidableEq S]
    {D : Design (Scale.width L) S} (h : AtScale C L S D) (a : Letter) :
    (1/2 : ℝ) * Fintype.card (Transcript L S × Transcript L S × Transcript L S) ≤
      ((univ.filter (Trace.Hits (I:=S) (T:=Fin (trials L)) a)).card : ℝ) := by
  apply Trace.half_success S (Fin (trials L)) a
  rw [Fintype.card_fin, letter_cube]
  exact h.threshold
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop,
    ∃ (S : Type) (_ : Fintype S) (D : Design (Scale.width L) S), AtScale C L S D := by
  obtain ⟨K,hK⟩ := universal
  obtain ⟨C,hC,hs⟩ := Scale.slots K
  refine ⟨C,hC,?_⟩
  filter_upwards [Scale.bank 0, hs, trial_estimates hC] with L hb hs' htr
  obtain ⟨ht,he,htb,⟨h,hh,-,hq⟩,hu⟩ := hb
  obtain ⟨S, _, D, hd, hc⟩ := hK hh hq ht he htb
  have hsize := hs' h (Fintype.card S) hq hd
  obtain ⟨h1,h2⟩ := htr (Fintype.card S) hsize
  refine ⟨S, inferInstance, D, hc, ?_, ht, he, hsize, ?_, h1⟩
  · rw [Nat.mul_comm (Scale.mult L)]
    exact hu
  · have hN : Fintype.card (Enlarged L S) = 2 * Scale.width L +
        Fintype.card S * Fintype.card (Fin (trials L)) * 216 :=
      Trace.index_card (Scale.width L) S (Fin (trials L))
    rw [hN, Fintype.card_fin]
    exact h2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem enlarged_sublinear {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Type) [Fintype S] (D : Design (Scale.width L) S),
      AtScale C L S D → (Fintype.card (Enlarged L S) : ℝ) ≤ ε * L := by
  filter_upwards [tendsto_log_atTop.eventually
    (eventually_ge_atTop (max 1 (expandedBound C / ε)))] with L h S _ D hD
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  have h3 := (div_le_iff₀ hε).mp (h2.trans (le_self_pow₀ h1 (by decide : 4 ≠ (0:ℕ))))
  apply le_of_mul_le_mul_left _ (expandedBound_pos hC)
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Enlarged L S)))
  linarith only [h4, mul_le_mul_of_nonneg_right hD.enlarged hε.le]
end
end Bounty.Regular82.Bank
end SourceBankScaled
section SourceControlDensity
namespace Bounty.Regular82.Control
open scoped Classical
open Finset Real
noncomputable section
variable {V : Type}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def nbr (G : SimpleGraph V) (S : Finset V) (x : V) := S.filter (G.Adj x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def links (G : SimpleGraph V) (S : Finset V) (x : V) := ((Finset.card (nbr G S x)) : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def weight (G : SimpleGraph V) (S : Finset V) : ℝ := ∑ x ∈ S, links G S x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def density (G : SimpleGraph V) (S : Finset V) := weight G S / ((Finset.card S) : ℝ)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem links_sum (G : SimpleGraph V) (S : Finset V) (x : V) :
    links G S x = ∑ y ∈ S, if G.Adj x y then 1 else 0 := by simp [links, nbr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem links_bounds (G : SimpleGraph V) (S : Finset V) (x : V) :
    0 ≤ links G S x ∧ links G S x ≤ (Finset.card S) := by
  exact ⟨Nat.cast_nonneg _, by unfold links nbr; exact_mod_cast card_filter_le _ _⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem density_bounds (G : SimpleGraph V) (S : Finset V) :
    0 ≤ density G S ∧ density G S ≤ 1 := by
  have hw : 0 ≤ weight G S := sum_nonneg (fun x _ => (links_bounds G S x).1)
  refine ⟨div_nonneg hw (sq_nonneg _), ?_⟩
  apply div_le_one_of_le₀ _ (sq_nonneg _)
  calc
    _ ≤ ∑ _ ∈ S, ((Finset.card S) : ℝ) := sum_le_sum (fun x _ => (links_bounds G S x).2)
    _ = _ := by simp [sq]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem erase_weight (G : SimpleGraph V) (S : Finset V) (x : V) (hx : x ∈ S) :
    weight G (S.erase x) = weight G S - 2 * links G S x := by
  have hd (y : V) : links G S y =
      links G (S.erase x) y + (if G.Adj y x then 1 else 0) := by
    rw [links_sum, links_sum]
    exact (sum_erase_add _ (fun z => if G.Adj y z then (1 : ℝ) else 0) hx).symm
  have he : (∑ y ∈ S.erase x, if G.Adj y x then (1 : ℝ) else 0) = links G S x := by
    rw [hd, links_sum]
    simp only [G.loopless.irrefl, ite_false, add_zero]
    exact sum_congr rfl (fun y _ => by rw [G.adj_comm])
  have h := sum_erase_add S (links G S) hx
  have h' : (∑ y ∈ S.erase x, links G S y) = weight G (S.erase x) + links G S x := by
    calc
      _ = ∑ y ∈ S.erase x, (links G (S.erase x) y + (if G.Adj y x then 1 else 0)) :=
        sum_congr rfl (fun y _ => hd y)
      _ = _ := by rw [sum_add_distrib, he]; rfl
  rw [h'] at h
  change _ = weight G S at h
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem delete_ineq {n p d r : ℝ} (hn : 1 < n) (hr : 0 < r) (hp : p ≤ 1)
    (h : (p * n^2 - 2 * d) / (n - 1)^2 + r * log (n - 1) ≤ p + r * log n) :
    p * n - d ≤ (1 + r * n) / 2 := by
  have h1 : 0 < n - 1 := by linarith
  have h0 : 0 < n := by linarith
  have hlog : log n - log (n - 1) ≤ 1 / (n - 1) := by
    rw [← log_div h0.ne' h1.ne']
    apply (log_le_sub_one_of_pos (div_pos h0 h1)).trans
    field_simp
    linarith
  have hh : (p * n^2 - 2 * d) / (n - 1)^2 ≤ p + r * (1 / (n - 1)) := by
    linarith [mul_le_mul_of_nonneg_left hlog hr.le]
  rw [div_le_iff₀ (by positivity : 0 < (n - 1)^2)] at hh
  have hk : (p + r * (1 / (n - 1))) * (n - 1)^2 = p * (n - 1)^2 + r * (n - 1) := by
    field_simp
  rw [hk] at hh
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dense_subset [Fintype V] [Nonempty V] (G : SimpleGraph V) {r : ℝ} (hr : 0 < r) :
    ∃ U : Finset V, U.Nonempty ∧ (Fintype.card V : ℝ) ≤ (Finset.card U) * exp (1 / r) ∧
      (∑ x ∈ U, |links G U x - density G U * (Finset.card U)|) ≤ (1 + r * (Finset.card U)) * (Finset.card U) := by
  let F (S : Finset V) := density G S + r * log (Finset.card S)
  let W := (univ : Finset (Finset V)).filter (fun S => S.Nonempty)
  have hall : (univ : Finset V) ∈ W := by simp [W]
  obtain ⟨U,hU,hmax⟩ := exists_max_image W F ⟨_,hall⟩
  have hu : U.Nonempty := (mem_filter.mp hU).2
  have hn : 0 < ((Finset.card U) : ℝ) := by exact_mod_cast card_pos.mpr hu
  have hw : density G U * ((Finset.card U) : ℝ)^2 = weight G U := div_mul_cancel₀ _ (by positivity)
  refine ⟨U, hu, ?_, ?_⟩
  · specialize hmax _ hall
    simp only [F, card_univ] at hmax
    have hlog : log (Fintype.card V : ℝ) ≤ log (Finset.card U) + 1 / r := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hr]
      linarith [(density_bounds G U).2, (density_bounds G univ).1]
    have h := exp_le_exp.mpr hlog
    rwa [exp_add, exp_log (by positivity), exp_log hn] at h
  · have hd (x : V) (hx : x ∈ U) :
        density G U * (Finset.card U) - links G U x ≤ (1 + r * (Finset.card U)) / 2 := by
      by_cases hs : 1 < (Finset.card U)
      · have hc : ((Finset.card (U.erase x)) : ℝ) = (Finset.card U) - 1 := by
          rw [card_erase_of_mem hx, Nat.cast_sub (by omega), Nat.cast_one]
        have he : U.erase x ∈ W := by
          simp [W, ← card_pos, card_erase_of_mem hx]; omega
        apply delete_ineq (by exact_mod_cast hs) hr (density_bounds G U).2
        have hf := hmax _ he
        change weight G (U.erase x) / _ + _ ≤ _ at hf
        rw [hw, ← erase_weight G U x hx, ← hc]
        exact hf
      · have h1 : (Finset.card U) = 1 := by have := card_pos.mpr hu; omega
        have hu' : U = {x} := (card_eq_one.mp h1).elim (fun y hy =>
          by rw [hy] at hx; rwa [mem_singleton.mp hx])
        rw [hu']
        simp [density, weight, links, nbr]
        linarith
    calc
      _ ≤ ∑ x ∈ U, (links G U x - density G U * (Finset.card U) + (1 + r * (Finset.card U))) := by
        apply sum_le_sum
        intro x hx
        exact abs_le.mpr ⟨by linarith [hd x hx], by have := mul_pos hr hn; linarith⟩
      _ = _ := by
        rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const,
          nsmul_eq_mul, nsmul_eq_mul]
        unfold weight at hw
        linarith
end
end Bounty.Regular82.Control
end SourceControlDensity
section SourceTraceLaw
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {X W R : Type} [Fintype W] [Fintype R] [DecidableEq W] [DecidableEq R]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def Flat (s : Finset X) (f : X → W) (δ : ℝ) : Prop :=
  ∀ w, |((s.filter fun x => f x = w).card : ℝ) * Fintype.card W - s.card| ≤ δ * s.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flat.equiv {s : Finset X} {f : X → W} {δ : ℝ}
    (h : Flat s f δ) (e : W ≃ R) : Flat s (fun x => e (f x)) δ := by
  intro r
  simp only [← e.eq_symm_apply, ← Fintype.card_congr e]
  exact h (e.symm r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fiber (s : Finset X) (f : X → W × R) (r : R) :=
  s.filter fun x => (f x).2 = r
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_partition {Y : Type} [AddCommMonoid Y] (s : Finset X) (f : X → W × R)
    (g : X → Y) : (∑ r, ∑ x ∈ fiber s f r, g x) = ∑ x ∈ s, g x :=
  sum_fiberwise s (fun x => (f x).2) g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_pair (s : Finset X) (f : X → W × R) (r : R) (w : W) :
    (fiber s f r).filter (fun x => (f x).1 = w) = s.filter (fun x => f x = (w, r)) := by
  ext x
  simp [fiber, Prod.ext_iff, and_assoc, and_left_comm, and_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiber_size (s : Finset X) (f : X → W × R) (r : R) :
    ∑ w, ((s.filter fun x => f x = (w,r)).card : ℝ) = (fiber s f r).card := by
  have h := sum_fiberwise (fiber s f r) (fun x => (f x).1) (fun _ => (1 : ℝ))
  simpa only [fiber_pair, sum_const, nsmul_eq_mul, mul_one] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flat.marginal [Nonempty W] {s : Finset X} {f : X → W × R} {δ : ℝ}
    (h : Flat s f δ) : Flat s (fun x => (f x).2) δ := by
  intro r
  change |((fiber s f r).card : ℝ) * Fintype.card R - s.card| ≤ _
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card W by positivity)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card W))]
  rw [← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card W))]
  calc
    _ = |∑ w, (((s.filter fun x => f x = (w,r)).card : ℝ) * Fintype.card (W × R) - s.card)| := by
      rw [sum_sub_distrib, ← sum_mul, fiber_size, sum_const, card_univ, nsmul_eq_mul,
        Fintype.card_prod, Nat.cast_mul]
      ring_nf
    _ ≤ ∑ w, |((s.filter fun x => f x = (w,r)).card : ℝ) * Fintype.card (W × R) - s.card| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : W, δ * s.card := sum_le_sum fun w _ => h (w,r)
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flat.lower {s : Finset X} {f : X → W} {δ : ℝ} (h : Flat s f δ) (w : W) :
    (1-δ) * s.card ≤ ((s.filter fun x => f x = w).card : ℝ) * Fintype.card W := by
  linarith [(abs_le.mp (h w)).1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flat.upper {s : Finset X} {f : X → W} {δ : ℝ} (h : Flat s f δ) (w : W) :
    ((s.filter fun x => f x = w).card : ℝ) * Fintype.card W ≤ (1+δ) * s.card := by
  linarith [(abs_le.mp (h w)).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flat.nonempty {s : Finset X} {f : X → W} {δ : ℝ} (h : Flat s f δ)
    (hs : s.Nonempty) (hd : δ < 1) (w : W) : (s.filter fun x => f x = w).Nonempty := by
  by_contra he
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have ht := (mul_pos (sub_pos.mpr hd) hp).trans_le (h.lower w)
  simp [not_nonempty_iff_eq_empty.mp he] at ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flat.conditional [Nonempty W] {s : Finset X} {f : X → W × R} {δ : ℝ}
    (h : Flat s f δ) (hd : 0 ≤ δ) (he : δ ≤ 1/2) (r : R) :
    Flat (fiber s f r) (fun x => (f x).1) (4 * δ) := by
  intro w
  let _ : Nonempty R := ⟨r⟩
  rw [fiber_pair]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < Fintype.card R by positivity)
  have hm : |((fiber s f r).card : ℝ) * Fintype.card R - s.card| ≤ δ * s.card :=
    h.marginal r
  have hl : (1 - δ) * s.card ≤ ((fiber s f r).card : ℝ) * Fintype.card R :=
    h.marginal.lower r
  let a := ((s.filter fun x => f x = (w, r)).card : ℝ)
  let b := ((fiber s f r).card : ℝ)
  have ht : |a * Fintype.card W * Fintype.card R - s.card| ≤ δ * s.card := by
    simpa only [Fintype.card_prod, Nat.cast_mul, ← mul_assoc] using h (w,r)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card R))]
  rw [← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card R))]
  calc
    _ = |(a * Fintype.card W * Fintype.card R - s.card) - (b * Fintype.card R - s.card)| := by
      dsimp [a,b]
      ring_nf
    _ ≤ δ * s.card + δ * s.card := (abs_sub _ _).trans (add_le_add ht hm)
    _ ≤ 4 * δ * (fiber s f r).card * Fintype.card R := by
      have hc : (s.card : ℝ) ≤ 2 * (fiber s f r).card * Fintype.card R := by
        nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) s.card)]
      linarith [mul_le_mul_of_nonneg_left hc hd]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def uniform (s : Finset X) (x : X) : ℝ := if x ∈ s then (s.card : ℝ)⁻¹ else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_sum [Fintype X] (s : Finset X) (g : X → ℝ) :
    (∑ x, uniform s x * g x) = (∑ x ∈ s, g x) / s.card := by
  simp [uniform, ite_mul, ← mul_sum, div_eq_inv_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_prob [Fintype X] (s : Finset X) (hs : s.Nonempty) :
    (∀ x, 0 ≤ uniform s x) ∧ ∑ x, uniform s x = 1 := by
  refine ⟨fun x => by unfold uniform; split <;> positivity, ?_⟩
  simpa [hs.card_pos.ne'] using uniform_sum s (fun _ => 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem Flat.prob [Fintype X] {s : Finset X} {f : X → W} {δ : ℝ}
    (h : Flat s f δ) (hs : s.Nonempty) (w : W) :
    1 - δ ≤ (∑ x with f x = w, uniform s x) * Fintype.card W ∧
      (∑ x with f x = w, uniform s x) * Fintype.card W ≤ 1 + δ := by
  have hw : (∑ x with f x = w, uniform s x) =
      ((s.filter fun x => f x = w).card : ℝ) / s.card := by
    simpa [mul_ite, ← sum_filter] using uniform_sum s (fun x => if f x = w then 1 else 0)
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  rw [hw, div_mul_eq_mul_div, le_div_iff₀ hp, div_le_iff₀ hp]
  exact ⟨h.lower w,h.upper w⟩
end
end Bounty.Regular82.Trace
end SourceTraceLaw
section SourceTraceWalsh
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pm (b : Bool) : ℝ := if b then -1 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def walsh (J : Finset I) (w : I → Bool) := ∏ i ∈ J, pm (w i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem walsh_abs (J : Finset I) (w : I → Bool) : |walsh J w| = 1 := by
  unfold walsh
  rw [abs_prod]
  apply prod_eq_one
  intro i _
  cases w i <;> simp [pm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem walsh_identity (w v : I → Bool) :
    ∑ J, walsh J w * walsh J v = if w = v then (2 : ℝ) ^ Fintype.card I else 0 := by
  unfold walsh
  simp_rw [← prod_mul_distrib]
  rw [← powerset_univ, ← prod_one_add]
  split
  · rename_i h
    subst v
    have hs (i : I) : 1 + pm (w i) * pm (w i) = 2 := by
      cases w i <;> norm_num [pm]
    simp only [hs, prod_const, card_univ]
  · rename_i h
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ v i := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    cases hw : w i <;> cases hv : v i <;> simp_all [pm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def corr (s : Finset V) (f : V → I → Bool) (g : V → ℝ) (J : Finset I) :=
  ∑ x ∈ s, g x * walsh J (f x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem walsh_inverse (s : Finset V) (f : V → I → Bool) (g : V → ℝ) (w : I → Bool) :
    (∑ x ∈ s with f x = w, g x) * 2 ^ Fintype.card I = ∑ J, corr s f g J * walsh J w := by
  simp only [corr, sum_mul, mul_assoc]
  rw [sum_comm (s := univ) (t := s)]
  simp_rw [← mul_sum, walsh_identity]
  simp [sum_filter, ite_mul, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem walsh_error {s : Finset V} {f : V → I → Bool} {g : V → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (h : ∀ J : Finset I, J.Nonempty → |corr s f g J| ≤ B)
    (w : I → Bool) :
    |(∑ x ∈ s with f x = w, g x) * 2 ^ Fintype.card I - ∑ x ∈ s, g x| ≤
      (2 : ℝ) ^ Fintype.card I * B := by
  rw [walsh_inverse]
  let a (J : Finset I) := corr s f g J * walsh J w
  have h0 : a ∅ = ∑ x ∈ s, g x := by simp [a,corr,walsh]
  change |∑ J, a J - _| ≤ _
  rw [← h0, ← sum_erase_eq_sub (mem_univ ∅)]
  calc
    _ ≤ ∑ J ∈ univ.erase (∅ : Finset I), |a J| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _J ∈ univ.erase (∅ : Finset I), B := by
      apply sum_le_sum
      intro J hJ
      dsimp [a]
      rw [abs_mul, walsh_abs, mul_one]
      exact h J (nonempty_iff_ne_empty.mpr (mem_erase.mp hJ).1)
    _ ≤ ∑ _J : Finset I, B := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hb)
    _ = _ := by simp [Fintype.card_finset]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem flat_of_corr {s : Finset V} {f : V → I → Bool} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ J : Finset I, J.Nonempty → |corr s f (fun _ => 1) J| ≤ ε * s.card) :
    Flat s f (2 ^ Fintype.card I * ε) := by
  intro w
  simpa only [sum_const, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using walsh_error (by positivity) h w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem test_restriction {s : Finset V} {f : V → I → Bool} {g : V → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (h0 : ∑ x ∈ s, g x = 0)
    (h : ∀ J : Finset I, J.Nonempty → |corr s f g J| ≤ B)
    (E : (I → Bool) → Prop) [DecidablePred E] :
    |∑ x ∈ s with E (f x), g x| ≤ 2 ^ Fintype.card I * B := by
  rw [← sum_fiberwise _ f]
  calc
    _ ≤ ∑ w, |∑ x ∈ s.filter (fun a => E (f a)) with f x = w, g x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : I → Bool, B := by
      apply sum_le_sum
      intro w _
      by_cases hw : E w
      · have he : (s.filter fun a => E (f a)).filter (fun x => f x = w) =
            s.filter (fun x => f x = w) := by
          ext x
          by_cases hx : f x = w <;> simp [hx, hw]
        rw [he]
        have ht := walsh_error hb h w
        rw [h0, sub_zero, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ Fintype.card I),
          mul_comm _ B] at ht
        exact le_of_mul_le_mul_right ht (by positivity)
      · have he : (s.filter fun a => E (f a)).filter (fun x => f x = w) = ∅ := by
          ext x
          by_cases hx : f x = w <;> simp [hx, hw]
        simpa [he] using hb
    _ = _ := by simp [Fintype.card_fun]
end
end Bounty.Regular82.Trace
end SourceTraceWalsh
section SourceTraceKernel
namespace Bounty.Regular82.Trace
noncomputable section
open Finset
open scoped Classical
variable {I V : Type} [Fintype I] [DecidableEq I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem self_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |a| ≤ c * Real.sqrt (a * b)) : a ≤ c^2 * b := by
  rcases ha.eq_or_lt with h0|hp
  · exact h0 ▸ mul_nonneg (sq_nonneg _) hb
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg ha hb)] at hs
  exact le_of_mul_le_mul_left (by linarith : a * a ≤ a * (c ^ 2 * b)) hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem kernel_restriction {s : Finset V} {f : V → I → Bool} {K : V → V → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (h0 : ∀ x ∈ s, ∑ y ∈ s, K x y = 0)
    (h : ∀ J : Finset I, J.Nonempty → ∑ x ∈ s, (corr s f (K x) J) ^ 2 ≤ B)
    (E : (I → Bool) → Prop) [DecidablePred E] :
    ∑ x ∈ s, (∑ y ∈ s with E (f y), K x y) ^ 2 ≤ (2 ^ Fintype.card I : ℝ)^2 * B := by
  let t := s.filter (fun y => E (f y))
  let d (x : V) := ∑ y ∈ t, K x y
  let a := ∑ x ∈ s, d x ^ 2
  let g (y : V) := ∑ x ∈ s, d x * K x y
  have hga : ∑ y ∈ t, g y = a := by
    unfold g
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by rw [← mul_sum, sq]
  have hg0 : ∑ y ∈ s, g y = 0 := by
    unfold g
    rw [sum_comm]
    apply sum_eq_zero
    intro x hx
    rw [← mul_sum, h0 x hx, mul_zero]
  have hg (J : Finset I) (hJ : J.Nonempty) : |corr s f g J| ≤ Real.sqrt (a * B) := by
    have hc : corr s f g J = ∑ x ∈ s, d x * corr s f (K x) J := by
      simp only [corr,g,sum_mul,mul_assoc,mul_sum]
      rw [sum_comm]
    rw [hc]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    refine (sum_mul_sq_le_sq_mul_sq s d (fun x => corr s f (K x) J)).trans ?_
    exact mul_le_mul_of_nonneg_left (h J hJ) (sum_nonneg fun _ _ => sq_nonneg _)
  have he := test_restriction (Real.sqrt_nonneg _) hg0 hg E
  change |∑ y ∈ t, g y| ≤ _ at he
  rw [hga] at he
  exact self_bound (sum_nonneg fun _ _ => sq_nonneg _) hb he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def degree (A : V → V → ℝ) (s : Finset V) (x : V) : ℝ :=
  (∑ y ∈ s, A x y) / s.card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def squareError (A : V → V → ℝ) (s : Finset V) (p : ℝ) (x : V) : ℝ :=
  (degree A s x - p)^2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def centered (A : V → V → ℝ) (s : Finset V) (x y : V) := A x y - degree A s x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_centered (A : V → V → ℝ) (s : Finset V) (x : V) :
    ∑ y ∈ s, centered A s x y = 0 := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · simp [hs]
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [centered, degree, sum_sub_distrib, mul_div_cancel₀ _ hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_change (A : V → V → ℝ) (s t : Finset V) (ht : t.Nonempty) (x : V) :
    degree A t x - degree A s x = (∑ y ∈ t, centered A s x y) / t.card := by
  have hn : (t.card : ℝ) ≠ 0 := by exact_mod_cast ht.card_pos.ne'
  simp only [centered,sum_sub_distrib,sum_const,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ hn]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem degree_restriction {s : Finset V} {f : V → I → Bool} {A : V → V → ℝ}
    {p v B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hv : ∑ x ∈ s, squareError A s p x = s.card * v)
    (h₁ : ∀ J : Finset I, J.Nonempty →
      |corr s f (fun x => squareError A s p x - v) J| ≤ B)
    (h₂ : ∀ J : Finset I, J.Nonempty →
      ∑ x ∈ s, (corr s f (centered A s x) J) ^ 2 ≤ C)
    (E : (I → Bool) → Prop) [DecidablePred E]
    (ht : (s.filter fun y => E (f y)).Nonempty) :
    let t := s.filter fun y => E (f y)
    ∑ x ∈ t, squareError A t p x ≤
      2 * (t.card * v + 2 ^ Fintype.card I * B) +
      2 * ((2 ^ Fintype.card I : ℝ)^2 * C / (t.card : ℝ)^2) := by
  let t := s.filter fun y => E (f y)
  have h0 : ∑ x ∈ s, (squareError A s p x - v) = 0 := by
    rw [sum_sub_distrib, hv, sum_const, nsmul_eq_mul, sub_self]
  have h₃ : ∑ x ∈ t, squareError A s p x ≤ t.card * v + 2 ^ Fintype.card I * B := by
    have h := (abs_le.mp (test_restriction hb h0 h₁ E)).2
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    exact sub_le_iff_le_add'.mp h
  have h₄ : ∑ x ∈ t, (degree A t x - degree A s x)^2 ≤
      (2 ^ Fintype.card I : ℝ)^2 * C / (t.card : ℝ)^2 := by
    simp_rw [degree_change A s t ht, div_pow]
    rw [← sum_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) ?_
    exact kernel_restriction hc (fun x _ => degree_centered A s x) h₂ E
  calc
    _ ≤ ∑ x ∈ t, (2 * squareError A s p x + 2 * (degree A t x - degree A s x)^2) := by
      apply sum_le_sum
      intro x _
      unfold squareError
      nlinarith [sq_nonneg (degree A t x - 2 * degree A s x + p)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left h₃ (by norm_num))
        (mul_le_mul_of_nonneg_left h₄ (by norm_num))
end
end Bounty.Regular82.Trace
end SourceTraceKernel
