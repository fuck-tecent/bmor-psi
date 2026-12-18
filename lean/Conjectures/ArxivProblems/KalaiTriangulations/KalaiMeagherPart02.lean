import Conjectures.ArxivProblems.KalaiTriangulations.KalaiMeagherPart01

noncomputable section
open Finset EarIntersectingTriangulations
open scoped Classical
namespace KalaiMeagher
open Finset
variable {n s : ℕ}

theorem walk_prepend_one (r j : ℕ) : walk r 1 j = walk (r+1) 0 j := by
  rw [Nat.add_comm r 1, walk_convolution 1 r 0 2 j (by decide)]
  simp [sum_range_succ, walk]

theorem walk_comparison {r m j : ℕ} {R : ℕ → ℤ} (hR : Rows r R)
    (hj : 2 ≤ j) (hjm : j ≤ m) (hm : m ≤ r+1) (hp : j % 2 = m % 2) :
    ((j : ℤ)+1) * ((m : ℤ)-j+2) * R (j-2) ≤ 
    ((j : ℤ)-1) * ((m : ℤ)+j+2) * R j := by
  obtain ⟨H, c, hR⟩ := hR
  rw [hR, hR]
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro h hh
  by_cases hpar : (r+h) % 2 = j % 2
  · let t := r + h % 2
    have hjt : j ≤ t := by dsimp [t]; omega
    have hmt : m ≤ t := by dsimp [t]; omega
    have hpt : j % 2 = t % 2 := by dsimp [t]; omega
    have he (k : ℕ) : walk r (h % 2) k = walk t 0 k := by
      have hδ : h % 2 = 0 ∨ h % 2 = 1 := by omega
      rcases hδ with hδ | hδ
      · simp [t,hδ]
      · simpa [t,hδ] using walk_prepend_one r k
    have hcross := tail_exchange r h j hj hpar
    simp only [he] at hcross
    have hcross' : (walk r h (j-2) : ℤ) * walk t 0 j ≤ 
        (walk r h j : ℤ) * walk t 0 (j-2) := by exact_mod_cast hcross
    let A := fun x : ℕ => ((j : ℤ)+1)*((x : ℤ)-j+2)
    let B := fun x : ℕ => ((j : ℤ)-1)*((x : ℤ)+j+2)
    have hA : 0 < A t := mul_pos (by omega) (by omega)
    have hAm : 0 ≤ A m := mul_nonneg (by omega) (by omega)
    have hpos := walk_baseline_pos t j hjt hpt
    have hratio := walk_baseline_ratio t j hj hjt hpt
    have hab : A m * B t ≤ B m * A t := by
      have hd : B m * A t - A m * B t =
          2 * (j : ℤ) * (j-1 : ℤ) * (j+1 : ℤ) * ((t : ℤ)-m) := by dsimp [A,B]; ring
      have h0 : 0 ≤ 2 * (j : ℤ) * (j-1 : ℤ) * (j+1 : ℤ) * ((t : ℤ)-m) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega))
          (by omega)) (by omega)) (by omega)
      omega
    have hratio' : A m * (walk t 0 (j-2) : ℤ) ≤ B m * (walk t 0 j : ℤ) := by
      apply (mul_le_mul_iff_right₀ hA).mp
      calc
        _ = A m * (A t * (walk t 0 (j-2) : ℤ)) := by ring
        _ = A m * (B t * (walk t 0 j : ℤ)) := by rw [show _ = _ from hratio]
        _ = (A m * B t) * (walk t 0 j : ℤ) := by ring
        _ ≤ (B m * A t) * (walk t 0 j : ℤ) := mul_le_mul_of_nonneg_right hab hpos.le
        _ = _ := by ring
    change A m * ((c h : ℤ) * walk r h (j-2)) ≤ B m * ((c h : ℤ) * walk r h j)
    rw [mul_left_comm (A m), mul_left_comm (B m)]
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = A m * ((walk r h (j-2) : ℤ) * walk t 0 j) := by ring
      _ ≤ A m * ((walk r h j : ℤ) * walk t 0 (j-2)) := mul_le_mul_of_nonneg_left hcross' hAm
      _ = (walk r h j : ℤ) * (A m * walk t 0 (j-2)) := by ring
      _ ≤ (walk r h j : ℤ) * (B m * walk t 0 j) := mul_le_mul_of_nonneg_left hratio' (Int.natCast_nonneg _)
      _ = _ := by ring
  · simp [walk_zero_of_parity _ _ _ hpar,
      walk_zero_of_parity r h (j-2) (by omega)]

theorem walk_growth (m j : ℕ) (hm : 11 ≤ m) :
    3*(walk m 0 j : ℤ) ≤ walk (m+2) 0 j := by
  by_cases hj : j ≤ m
  swap
  · rw [walk_zero_of_high _ _ _ (by omega),Nat.cast_zero,mul_zero]
    exact Int.natCast_nonneg _
  by_cases hp : j % 2 = m % 2
  swap
  · rw [walk_zero_of_parity _ _ _ (by omega),Nat.cast_zero,mul_zero]
    exact Int.natCast_nonneg _
  let k := (m-j)/2
  let a : ℤ := (k : ℤ)+1
  let b : ℤ := (m : ℤ)+2-k
  have ha : 0 < a := by dsimp [a]; omega
  have hb : 0 < b := by dsimp [b,k]; omega
  have h₀ := walk_ballot_mul m j hj hp
  have h₂ := walk_ballot_mul (m+2) j (by omega) (by omega)
  rw [show (m+2-j)/2=k+1 by dsimp [k]; omega] at h₂
  change ((m : ℤ)+1)*(walk m 0 j : ℤ) = ((j : ℤ)+1)*((m+1).choose k : ℤ) at h₀
  have h₂' : ((m : ℤ)+3)*(walk (m+2) 0 j : ℤ) =
      ((j : ℤ)+1)*((m+3).choose (k+1) : ℤ) := by
    rw [show m+2+1=m+3 by omega] at h₂
    push_cast at h₂
    linarith only [h₂]
  have hchoose₁ : ((m+3).choose (k+1) : ℤ)*a = ((m+2).choose k : ℤ)*((m : ℤ)+3) := by
    have hn := (Nat.choose_succ_right_eq (m+3) k).trans
      (Nat.choose_mul_succ_eq (m+2) k).symm
    rw [show m+2+1=m+3 by omega] at hn
    have h := congrArg (fun t : ℕ => (t : ℤ)) hn
    push_cast at h
    dsimp [a]
    linarith only [h]
  have hchoose₂ : ((m+2).choose k : ℤ)*b = ((m+1).choose k : ℤ)*((m : ℤ)+2) := by
    have hn := Nat.choose_mul_succ_eq (m+1) k
    rw [show m+1+1=m+2 by omega] at hn
    have h := congrArg (fun t : ℕ => (t : ℤ)) hn
    push_cast [Nat.cast_sub (show k ≤ m+2 by dsimp [k]; omega)] at h
    dsimp [b]
    linarith only [h]
  have he : a*b*(walk (m+2) 0 j : ℤ) = ((m : ℤ)+2)*((m : ℤ)+1)*(walk m 0 j : ℤ) := by
    apply (mul_right_inj' (show (m : ℤ)+3 ≠ 0 by omega)).mp
    calc
      _ = ((m : ℤ)+3)*(walk (m+2) 0 j : ℤ)*a*b := by ring
      _ = ((j : ℤ)+1)*(((m+3).choose (k+1) : ℤ)*a)*b := by rw [h₂']; ring
      _ = ((j : ℤ)+1)*(((m+2).choose k : ℤ)*b)*((m : ℤ)+3) := by rw [hchoose₁]; ring
      _ = ((m : ℤ)+2)*(((j : ℤ)+1)*((m+1).choose k : ℤ))*((m : ℤ)+3) := by rw [hchoose₂]; ring
      _ = _ := by rw [← h₀]; ring
  have hc : 3*(a*b) ≤ ((m : ℤ)+2)*((m : ℤ)+1) := by
    have h := sq_nonneg (a-b)
    have h' := mul_nonneg (show 0 ≤ (m : ℤ)-11 by omega) (show 0 ≤ (m : ℤ)+5 by omega)
    have hsum : a+b=(m : ℤ)+3 := by dsimp [a,b]; ring
    
    have hsq : (a+b)^2 = ((m : ℤ)+3)^2 := congrArg (·^2) hsum
    nlinarith only [h,h',hsq]
  apply (mul_le_mul_iff_left₀ (mul_pos ha hb)).mp
  calc
    _ = (3*(a*b))*(walk m 0 j : ℤ) := by ring
    _ ≤ ((m : ℤ)+2)*((m : ℤ)+1)*(walk m 0 j : ℤ) :=
      mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _)
    _ = _ := by rw [← he]; ring

def ExpansionProfile (s : ℕ) (S : Record) : Prop :=
  ∃ H : ℕ, ∃ c : ℕ → ℕ,
    u s S = ∑ j ∈ range H, (c j : ℤ) * walk (s-2) 0 j ∧
    w s S = ∑ j ∈ range H, (c j : ℤ) * walk s 0 j

theorem expansion_profile (hs : 13 ≤ s) {S : Record} (hS : S ∈ records s) :
    ExpansionProfile s S := by
  obtain ⟨H,c,hc⟩ := BlockWalk.BlockPositive.coefficients (BlockWalk.recordPoly_positive 0 s S)
  have hcount := BlockWalk.count_model (s := s) (by omega) hS
  exact ⟨H,c,hcount.1.trans (BlockWalk.recordValue_combination (s-2) hc),
    hcount.2.trans (BlockWalk.recordValue_combination s hc)⟩

theorem expansion_factor_of_profile (hs : 13 ≤ s) {S : Record}
    (hS : ExpansionProfile s S) : 3 * u s S ≤ w s S := by
  obtain ⟨H,c,hu,hw⟩ := hS
  rw [hu,hw,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (walk_growth (s-2) j (by omega)) (Int.natCast_nonneg (c j))
  rw [show s-2+2=s by omega] at h
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

theorem expansion_factor (hs : 13 ≤ s) {S : Record} (hS : S ∈ records s) :
    3 * u s S ≤ w s S := expansion_factor_of_profile hs (expansion_profile hs hS)

inductive Ends where
  | whole    
  | one      
  | tight    
  | inner    
  deriving DecidableEq, Repr

def Ends.outsideMin : Ends → ℕ
  | .whole => 0 | .one => 2 | .tight => 4 | .inner => 5

def Ends.tau4 : Ends → ℤ
  | .whole => 0 | .one => 6 | .tight => 6 | .inner => 8

def Ends.pair4 (e : Ends) (i j : ℕ) : ℤ :=
  match e with
  | .whole => 6
  | .one => if i = 1 ∨ j = 1 then 3 else 4
  | _ => 4

def Ends.localWeight (e : Ends) (L i : ℕ) : ℤ :=
  if (i = 1 ∧ (e = .whole ∨ e = .one)) ∨ (i = L ∧ e = .whole) then 3 else 4

def BinaryOn (L : ℕ) (z : ℕ → ℤ) : Prop := ∀ i ∈ Icc 1 L, z i = 0 ∨ z i = 1
def Mixed (L : ℕ) (z : ℕ → ℤ) : Prop := ∃ i ∈ Icc 1 L, ∃ j ∈ Icc 1 L, z i ≠ z j

def pairSum (L : ℕ) (c : ℕ → ℕ → ℤ) (v z : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * min (v i) (v j) * |z i - z j|

def Middle (L : ℕ) (whole : Bool) (R : ℕ → ℤ) : Prop :=
  ∀ z : ℕ → ℤ, BinaryOn L z → Mixed L z →
    let v := layers L R
    |8 * ∑ i ∈ Ico 1 L, (v (i+1) - v i) * (z i - z (i+1))| + 8 * R (L-1) ≤ 
      pairSum L (fun _ _ => if whole then 6 else 4) v z

def midSteps (L : ℕ) (whole : Bool) := if whole then L+1 else L+3
def row (m h j : ℕ) : ℤ := walk m h j

theorem chooseInt_symm (m : ℕ) (k : ℤ) : chooseInt m ((m : ℤ)-k) = chooseInt m k := by
  by_cases hk : k < 0
  · simp only [chooseInt, ite_eq_left (show 0 ≤ (m : ℤ)-k by omega),
      ite_eq_right (not_le.mpr hk)]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  by_cases hm : (m : ℤ) < k
  · simp only [chooseInt, ite_eq_right (show ¬ 0 ≤ (m : ℤ)-k by omega),
      ite_eq_left (show 0 ≤ k by omega)]
    rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
  simp only [chooseInt, ite_eq_left (show 0 ≤ k by omega),
    ite_eq_left (show 0 ≤ (m : ℤ)-k by omega)]
  rw [show ((m : ℤ)-k).toNat = m-k.toNat by omega, Nat.choose_symm (by omega)]

theorem chooseInt_zero (k : ℤ) : chooseInt 0 k = if k = 0 then 1 else 0 := by
  by_cases he : k = 0
  · subst k
    decide
  by_cases hl : k < 0
  · simp only [chooseInt, ite_eq_right (not_le.mpr hl), ite_eq_right he]
  simp only [chooseInt, ite_eq_left (show 0 ≤ k by omega), ite_eq_right he]
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

theorem walk_reflection (m h j : ℕ) (hp : (m+h) % 2 = j % 2) :
    (walk m h j : ℤ) = chooseInt m (((m : ℤ)+h-j)/2) -
      chooseInt m (((m : ℤ)-h-j)/2-1) := by
  induction m generalizing j with
  | zero =>
    simp only [walk, chooseInt_zero, Nat.cast_zero, zero_add]
    have hn : ((0 : ℤ)-h-j)/2-1 ≠ 0 := by omega
    by_cases he : h = j
    · subst h
      have hneg : ((- (j : ℤ) - j)/2-1) ≠ 0 := by omega
      simp [hneg]
    · have hz : ((h : ℤ)-j)/2 ≠ 0 := by omega
      rw [ite_eq_right hn, ite_eq_right hz, ite_eq_right he, sub_zero, Nat.cast_zero]
  | succ m ih =>
    rw [walk]
    by_cases hj : j=0
    · subst j
      simp only [ite_true, add_zero, Nat.cast_succ, Nat.cast_zero, sub_zero]
      let k : ℤ := ((m : ℤ)+1+h)/2
      let l : ℤ := ((m : ℤ)+1-h)/2-1
      rw [ih 1 (by omega)]
      have hk : ((m : ℤ)+h-↑(1:ℕ))/2 = k-1 := by dsimp [k]; omega
      have hl : ((m : ℤ)-h-↑(1:ℕ))/2-1 = l-1 := by dsimp [l]; omega
      have he : l = (m : ℤ)-k := by dsimp [k,l]; omega
      change _ = chooseInt (m+1) k - chooseInt (m+1) l
      rw [hk,hl,chooseInt_step m k,chooseInt_step m l]
      have hs : chooseInt m l = chooseInt m k := by rw [he,chooseInt_symm]
      omega
    · rw [ite_eq_right hj, Nat.cast_add, ih (j+1) (by omega), ih (j-1) (by omega)]
      simp only [Nat.cast_succ]
      let k : ℤ := ((m : ℤ)+1+h-j)/2
      let l : ℤ := ((m : ℤ)+1-h-j)/2-1
      have hk₁ : ((m : ℤ)+h-((j : ℤ)+1))/2 = k-1 := by dsimp [k]; omega
      have hk₂ : ((m : ℤ)+h-(j-1 : ℕ))/2 = k := by dsimp [k]; omega
      have hl₁ : ((m : ℤ)-h-((j : ℤ)+1))/2-1 = l-1 := by dsimp [l]; omega
      have hl₂ : ((m : ℤ)-h-(j-1 : ℕ))/2-1 = l := by dsimp [l]; omega
      rw [hk₁,hk₂,hl₁,hl₂]
      change _ = chooseInt (m+1) k - chooseInt (m+1) l
      rw [chooseInt_step m k,chooseInt_step m l]
      omega

def fastRow (m h j : ℕ) : ℤ :=
  if (m+h) % 2 = j % 2 then
    (if 0 ≤ ((m : ℤ)+h-j)/2 then (Nat.fast_choose m (((m : ℤ)+h-j)/2).toNat : ℤ) else 0) -
      (if 0 ≤ ((m : ℤ)-h-j)/2-1 then
        (Nat.fast_choose m (((m : ℤ)-h-j)/2-1).toNat : ℤ) else 0)
  else 0

theorem fastRow_eq (m h : ℕ) : fastRow m h = row m h := by
  funext j
  unfold fastRow row
  by_cases hp : (m+h) % 2 = j % 2
  · rw [ite_eq_left hp,walk_reflection m h j hp]
    simp only [chooseInt,← Nat.choose_eq_fast_choose]
  · rw [ite_eq_right hp,walk_zero_of_parity _ _ _ hp,Nat.cast_zero]

def ProfileLinear (f : (ℕ → ℤ) → ℤ) : Prop :=
  ∀ (H : ℕ) (c : ℕ → ℤ) (P : ℕ → ℕ → ℤ),
    f (fun j => ∑ h ∈ range H, c h * P h j) = ∑ h ∈ range H, c h * f (P h)

theorem ProfileLinear.eval (j : ℕ) : ProfileLinear (fun R => R j) :=
  fun _ _ _ => rfl

theorem ProfileLinear.scale {f : (ℕ → ℤ) → ℤ} (hf : ProfileLinear f) (a : ℤ) :
    ProfileLinear (fun R => a*f R) := by
  intro H c P
  dsimp only
  rw [hf, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem ProfileLinear.add {f g : (ℕ → ℤ) → ℤ} (hf : ProfileLinear f)
    (hg : ProfileLinear g) : ProfileLinear (fun R => f R+g R) := by
  intro H c P
  dsimp only
  rw [hf, hg]
  simp only [mul_add, sum_add_distrib]

theorem ProfileLinear.sub {f g : (ℕ → ℤ) → ℤ} (hf : ProfileLinear f)
    (hg : ProfileLinear g) : ProfileLinear (fun R => f R-g R) := by
  intro H c P
  dsimp only
  rw [hf, hg]
  simp only [mul_sub, sum_sub_distrib]

theorem ProfileLinear.sum {α : Type} (I : Finset α) {f : α → (ℕ → ℤ) → ℤ}
    (hf : ∀ i ∈ I, ProfileLinear (f i)) : ProfileLinear (fun R => ∑ i ∈ I, f i R) := by
  intro H c P
  calc
    _ = ∑ i ∈ I, ∑ h ∈ range H, c h * f i (P h) := sum_congr rfl fun i hi => hf i hi H c P
    _ = _ := by rw [sum_comm]; simp only [Finset.mul_sum]

theorem layerLinear (L i : ℕ) : ProfileLinear (fun R => layers L R i) :=
  ProfileLinear.sum _ fun _ _ => ProfileLinear.eval _

theorem layers_order (L i j : ℕ) {R : ℕ → ℤ} (hR : ∀ k, 0 ≤ R k)
    (hij : min i (L+1-i) ≤ min j (L+1-j)) :
    layers L R i ≤ layers L R j :=
  sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun _ _ _ => hR _)

def smallerLayer (L i j : ℕ) : ℕ :=
  if min i (L+1-i) ≤ min j (L+1-j) then i else j

theorem min_layers (L i j : ℕ) {R : ℕ → ℤ} (hR : ∀ k, 0 ≤ R k) :
    min (layers L R i) (layers L R j) = layers L R (smallerLayer L i j) := by
  unfold smallerLayer
  split_ifs with he
  · exact min_eq_left (layers_order L i j hR he)
  · exact min_eq_right (layers_order L j i hR (le_of_not_ge he))

def linearPairs (L : ℕ) (c : ℕ → ℕ → ℤ) (z R : ℕ → ℤ) : ℤ :=
  ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * layers L R (smallerLayer L i j) * |z i-z j|

theorem linearPairs_eq (L : ℕ) (c : ℕ → ℕ → ℤ) (z R : ℕ → ℤ) (hR : ∀ k, 0 ≤ R k) :
    linearPairs L c z R = pairSum L c (layers L R) z := by
  simp only [linearPairs, pairSum, min_layers L _ _ hR]

theorem linearPairsLinear (L : ℕ) (c : ℕ → ℕ → ℤ) (z : ℕ → ℤ) :
    ProfileLinear (linearPairs L c z) := by
  unfold linearPairs
  apply ProfileLinear.sum
  intro i _
  apply ProfileLinear.sum
  intro j _
  conv => enter [1,R]; rw [mul_comm _ |z i-z j|]
  exact ((layerLinear L (smallerLayer L i j)).scale (c i j)).scale |z i-z j|

theorem sum_linear_abs_le {m : ℕ} {R : ℕ → ℤ} (hR : Rows m R)
    {f g b : (ℕ → ℤ) → ℤ} (hf : ProfileLinear f) (hg : ProfileLinear g)
    (hb : ProfileLinear b)
    (h : ∀ a : ℕ, |f (row m a)| + g (row m a) ≤ b (row m a)) :
    |f R| + g R ≤ b R := by
  obtain ⟨H, c, hc⟩ := hR
  have he : R = fun j => ∑ a ∈ range H, (c a : ℤ) * row m a j := funext hc
  rw [he, hf, hg, hb]
  calc
    _ ≤ (∑ a ∈ range H, |(c a : ℤ)*f (row m a)|) +
        ∑ a ∈ range H, (c a : ℤ)*g (row m a) := add_le_add_left (abs_sum_le_sum_abs _ _) _
    _ ≤ _ := by
      simp_rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (c _)), ← sum_add_distrib, ← mul_add]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (Int.natCast_nonneg _)

theorem rows_nonneg {m : ℕ} {R : ℕ → ℤ} (hR : Rows m R) (j : ℕ) : 0 ≤ R j := by
  obtain ⟨H, c, hc⟩ := hR
  rw [hc]
  exact sum_nonneg fun _ _ => mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem layers_zero (L i : ℕ) {R : ℕ → ℤ}
    (h : ∀ j ≤ L-1, j % 2 = (L-1) % 2 → R j = 0) : layers L R i = 0 := by
  apply sum_eq_zero
  intro a ha
  have hlt := mem_range.mp ha
  have h1 := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 := lt_of_lt_of_le hlt (min_le_right _ _)
  exact h _ (by omega) (by omega)

def middleLinear (L : ℕ) (z R : ℕ → ℤ) : ℤ :=
  8 * ∑ i ∈ Ico 1 L, (layers L R (i+1)-layers L R i)*(z i-z (i+1))

theorem middleLinear_linear (L : ℕ) (z : ℕ → ℤ) :
    ProfileLinear (middleLinear L z) := by
  unfold middleLinear
  apply ProfileLinear.scale _ 8
  apply ProfileLinear.sum
  intro i _
  simpa only [mul_comm _ (z i-z (i+1))] using
    ((layerLinear L (i+1)).sub (layerLinear L i)).scale (z i-z (i+1))

def divergence (L : ℕ) (x : ℕ → ℕ → ℤ) (i : ℕ) : ℤ :=
  (∑ j ∈ Icc (i+2) L, x i j) - ∑ j ∈ Icc 1 (i-2), x j i

theorem divergence_sum (L : ℕ) (x : ℕ → ℕ → ℤ) (z : ℕ → ℤ) :
    (∑ i ∈ Icc 1 L, divergence L x i * z i) =
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, x i j * (z i-z j) := by
  simp only [divergence,sub_mul,Finset.sum_mul,Finset.sum_sub_distrib,mul_sub]
  congr 1
  calc
    _ = ∑ i ∈ Icc 1 L, ∑ j ∈ Icc 1 L, if j+2 ≤ i then x j i*z i else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_Icc] at hi ⊢
      omega
    _ = ∑ j ∈ Icc 1 L, ∑ i ∈ Icc 1 L, if j+2 ≤ i then x j i*z i else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_Icc]
      omega

theorem divergence_bound (L : ℕ) (x c : ℕ → ℕ → ℤ) (z : ℕ → ℤ)
    (hc : ∀ i ∈ Icc 1 L, ∀ j ∈ Icc (i+2) L, |x i j| ≤ c i j) :
    |∑ i ∈ Icc 1 L, divergence L x i * z i| ≤ 
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * |z i-z j| := by
  rw [divergence_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc i hi j hj) (abs_nonneg _)

def adjacentDivergence (L : ℕ) (x : ℕ → ℤ) (i : ℕ) : ℤ :=
  (if i < L then x i else 0) - (if 1 < i then x (i-1) else 0)

theorem adjacentDivergence_sum (L : ℕ) (x z : ℕ → ℤ) :
    (∑ i ∈ Icc 1 L, adjacentDivergence L x i * z i) =
      ∑ i ∈ Ico 1 L, x i * (z i - z (i+1)) := by
  simp only [adjacentDivergence,sub_mul,Finset.sum_sub_distrib,mul_sub,ite_mul,zero_mul,← sum_filter]
  have h : (Icc 1 L).filter (· < L) = Ico 1 L := by ext k; simp [mem_Icc]; omega
  rw [h]
  congr 1
  refine sum_nbij' (· - 1) (· + 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_Icc] at hi
    exact mem_Ico.mpr (by omega)
  · intro i hi
    simp only [mem_Ico] at hi
    simp only [mem_filter,mem_Icc]
    omega
  · intro i hi
    simp only [mem_filter,mem_Icc] at hi
    omega
  · intro i _
    omega
  · intro i hi
    simp only [mem_filter,mem_Icc] at hi
    rw [show i-1+1 = i by omega]

def comparisonPairs (L : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 L ×ˢ Icc 1 L).filter (fun ij => ij.1+2 ≤ ij.2)

theorem comparisonPairs_sum (L : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ ij ∈ comparisonPairs L, f ij.1 ij.2) =
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, f i j := by
  simp only [comparisonPairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_Icc]
  omega

def cycleVertex (L i : ℕ) : ℕ :=
  (if L = 12 then #[1,12,2,4,6,8,10,3,5,7,9,11]
    else #[1,13,2,4,6,8,10,12,3,5,7,9,11])[i]?.getD 0

def cyclePair (L i : ℕ) : ℕ × ℕ :=
  (min (cycleVertex L i) (cycleVertex L ((i+1) % L)),
    max (cycleVertex L i) (cycleVertex L ((i+1) % L)))

def cyclePairs (L : ℕ) : Finset (ℕ × ℕ) :=
  (range L).image (cyclePair L)

theorem cycle_valid {L : ℕ} (hL : L = 12 ∨ L = 13) :
    (∀ i ∈ Icc 1 L, ∃ k ∈ range L, cycleVertex L k = i) ∧
    (∀ i ∈ range L, cyclePair L i ∈ comparisonPairs L) ∧
    (∀ i ∈ range L, ∀ j ∈ range L, cyclePair L i = cyclePair L j → i=j) := by
  rcases hL with rfl | rfl <;> decide +kernel

theorem abs_min_max_sub (a b : ℕ) (z : ℕ → ℤ) :
    |z (min a b) - z (max a b)| = |z a - z b| := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]
  · rw [min_eq_right h,max_eq_left h,abs_sub_comm]

theorem cycle_sum_next (L : ℕ) (hL : 1 ≤ L) (f : ℕ → ℤ) :
    (∑ i ∈ range L, f ((i+1) % L)) = ∑ i ∈ range L, f i := by
  refine sum_nbij' (fun i => (i+1) % L) (fun i => if i=0 then L-1 else i-1) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · intro i hi
    exact mem_range.mpr (Nat.mod_lt _ (by omega))
  · intro i hi
    simp only [mem_range] at hi ⊢
    split_ifs <;> omega
  · intro i hi
    have hi' := mem_range.mp hi
    by_cases he : i+1 = L
    · rw [he,Nat.mod_self,ite_eq_left rfl]
      omega
    · rw [Nat.mod_eq_of_lt (by omega),ite_eq_right (by omega)]
      omega
  · intro i hi
    have hi' := mem_range.mp hi
    by_cases he : i=0
    · subst i
      rw [ite_eq_left rfl,show L-1+1=L by omega,Nat.mod_self]
    · rw [ite_eq_right he,show i-1+1=i by omega,Nat.mod_eq_of_lt hi']

theorem cycle_cuts (L : ℕ) (hL : L = 12 ∨ L = 13) (z : ℕ → ℤ)
    (hm : Mixed L z) :
    2 ≤ ∑ ij ∈ cyclePairs L, |z ij.1-z ij.2| := by
  obtain ⟨hc,he,hinj⟩ := cycle_valid hL
  have hp : 1 ≤ L := by omega
  let d := fun i => z (cycleVertex L i) - z (cycleVertex L ((i+1) % L))
  have h0 : ∑ i ∈ range L, d i = 0 := by
    dsimp only [d]
    rw [sum_sub_distrib,cycle_sum_next L hp (fun i => z (cycleVertex L i)),sub_self]
  have hx : ∃ i ∈ range L, d i ≠ 0 := by
    by_contra! hh
    have hconst (j : ℕ) (hj : j < L) :
        z (cycleVertex L j) = z (cycleVertex L 0) := by
      induction j with
      | zero => rfl
      | succ i ih =>
        have hd := hh i (mem_range.mpr (by omega))
        dsimp only [d] at hd
        rw [Nat.mod_eq_of_lt hj] at hd
        exact (sub_eq_zero.mp hd).symm.trans (ih (by omega))
    obtain ⟨i,hi,j,hj,hz⟩ := hm
    obtain ⟨i',hi',rfl⟩ := hc i hi
    obtain ⟨j',hj',rfl⟩ := hc j hj
    exact hz ((hconst i' (mem_range.mp hi')).trans (hconst j' (mem_range.mp hj')).symm)
  obtain ⟨i,hi,hd⟩ := hx
  have hd1 : 1 ≤ |d i| := by
    by_cases h : 0 ≤ d i
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg (by omega : d i < 0)]; omega
  have hsum := sum_erase_add (range L) d hi
  rw [h0,add_eq_zero_iff_eq_neg] at hsum
  have hrest := abs_sum_le_sum_abs d ((range L).erase i)
  rw [hsum,abs_neg] at hrest
  have htot := sum_erase_add (range L) (fun i => |d i|) hi
  have h' : 2 ≤ ∑ j ∈ range L, |d j| := by omega
  unfold cyclePairs
  rw [sum_image (fun i hi j hj hij => hinj i hi j hj hij)]
  simpa only [cyclePair,d,abs_min_max_sub] using h'

def IntervalTransferData.at (D : IntervalTransferData) (i : ℕ) : ℤ :=
  D.values[i]?.getD 0

def IntervalTransferData.send (D : IntervalTransferData) (i j : ℕ) : ℤ :=
  (D.transfers[i]?.getD #[])[j]?.getD 0

def middleSlope (v : ℕ → ℤ) (i : ℕ) : ℤ := 8*(v (i+1)-v i)

def MiddleCertificate (L : ℕ) (whole : Bool) (R : ℕ → ℤ)
    (D : IntervalTransferData) : Prop :=
  (∀ i ∈ Icc 1 L, D.at i = layers L R i) ∧
  D.terminal = R (L-1) ∧
  (∀ i ∈ Icc 1 L, divergence L D.send i = adjacentDivergence L (middleSlope D.at) i) ∧
  ∀ i ∈ Icc 1 L, ∀ j ∈ Icc (i+2) L,
    |D.send i j| ≤ (if whole then 6 else 4) * min (D.at i) (D.at j) -
      (if (i,j) ∈ cyclePairs L then 4 * D.terminal else 0)

instance (L : ℕ) (whole : Bool) (R : ℕ → ℤ) (D : IntervalTransferData) :
    Decidable (MiddleCertificate L whole R D) := by
  unfold MiddleCertificate
  infer_instance

theorem middle_of_certificate {L : ℕ} {whole : Bool} {R : ℕ → ℤ}
    (hL : L = 12 ∨ L = 13) (hR : 0 ≤ R (L-1)) {D : IntervalTransferData}
    (hc : MiddleCertificate L whole R D) : Middle L whole R := by
  obtain ⟨hv,ht,hd,hcap⟩ := hc
  intro z hz hm
  let c : ℤ := if whole then 6 else 4
  change |middleLinear L z R| + 8*R (L-1) ≤ pairSum L (fun _ _ => c) (layers L R) z
  have hlinear : middleLinear L z R = ∑ i ∈ Icc 1 L, divergence L D.send i*z i := by
    unfold middleLinear
    rw [Finset.mul_sum]
    calc
      _ = ∑ i ∈ Ico 1 L, middleSlope D.at i * (z i-z (i+1)) := by
        apply sum_congr rfl
        intro i hi
        have h := mem_Ico.mp hi
        simp only [middleSlope,hv i (mem_Icc.mpr (by omega)),hv (i+1) (mem_Icc.mpr (by omega)),mul_assoc]
      _ = _ := by
        rw [← adjacentDivergence_sum]
        exact sum_congr rfl fun i hi => by rw [hd i hi]
  rw [hlinear]
  have hb := divergence_bound L D.send
    (fun i j => c * min (D.at i) (D.at j) -
      (if (i,j) ∈ cyclePairs L then 4*D.terminal else 0)) z hcap
  simp only [sub_mul,sum_sub_distrib] at hb
  have hfull : (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c * min (D.at i) (D.at j) * |z i-z j|) =
      pairSum L (fun _ _ => c) (layers L R) z := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hj' := mem_Icc.mp hj
    rw [hv i hi,hv j (mem_Icc.mpr (by omega))]
  obtain ⟨_,he,_⟩ := cycle_valid hL
  have hsub : cyclePairs L ⊆ comparisonPairs L := by
    intro ij hij
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hij
    exact he i hi
  have hres : (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L,
      (if (i,j) ∈ cyclePairs L then 4*D.terminal else 0) * |z i-z j|) =
      (4*R (L-1))*∑ ij ∈ cyclePairs L, |z ij.1-z ij.2| := by
    rw [← comparisonPairs_sum]
    simp only [ite_mul,zero_mul,← sum_filter,ht,Finset.mul_sum]
    congr 1
    ext ij
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hsub h,h⟩⟩
  rw [hfull,hres] at hb
  have he' := mul_le_mul_of_nonneg_left (cycle_cuts L hL z hm) (show 0 ≤ 4*R (L-1) by omega)
  linarith only [hb,he']

def ValidMiddleTable (L : ℕ) (whole : Bool) : Prop :=
  ∀ h ∈ range (midSteps L whole + L), (h + midSteps L whole) % 2 = (L-1) % 2 →
    MiddleCertificate L whole (fastRow (midSteps L whole) h)
      (intervalData (if whole then 1 else 0) L h)

instance (L : ℕ) (whole : Bool) : Decidable (ValidMiddleTable L whole) :=
  decidableDforallFinset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem valid_middle_table {L : ℕ} (hL : L = 12 ∨ L = 13) (whole : Bool) :
    ValidMiddleTable L whole := by
  rcases hL with rfl | rfl <;> cases whole <;> decide +kernel

theorem middle_finite (L : ℕ) (whole : Bool) (hL : L = 12 ∨ L = 13)
    (h : ℕ) (hh : h ≤ midSteps L whole + (L-1))
    (hp : (h + midSteps L whole) % 2 = (L-1) % 2) :
    Middle L whole (row (midSteps L whole) h) := by
  have hc := valid_middle_table hL whole h (mem_range.mpr (by omega)) hp
  exact middle_of_certificate (whole := whole) (D := intervalData (if whole then 1 else 0) L h)
    hL (show 0 ≤ row (midSteps L whole) h (L-1) from Int.natCast_nonneg _)
    (fastRow_eq (midSteps L whole) h ▸ hc)

theorem middle_base (L : ℕ) (whole : Bool) (hL : L = 12 ∨ L = 13)
    (R : ℕ → ℤ) (hR : Rows (midSteps L whole) R) : Middle L whole R := by
  intro z hz hm
  let p := fun _ _ : ℕ => if whole then (6 : ℤ) else 4
  change |middleLinear L z R| + 8*R (L-1) ≤ pairSum L p (layers L R) z
  rw [← linearPairs_eq L p z R (rows_nonneg hR)]
  apply sum_linear_abs_le hR (middleLinear_linear _ _)
    ((ProfileLinear.eval (L-1)).scale 8) (linearPairsLinear _ _ _)
  intro a
  rw [linearPairs_eq L p z (row (midSteps L whole) a) (fun _ => Int.natCast_nonneg _)]
  by_cases hh : a ≤ midSteps L whole + (L-1)
  · by_cases hp : (a + midSteps L whole) % 2 = (L-1) % 2
    · exact middle_finite L whole hL a hh hp z hz hm
    · have h (k : ℕ) (hk : k ≤ L-1) (hpar : k % 2 = (L-1) % 2) :
          row (midSteps L whole) a k = 0 := by unfold row; rw [walk_zero_of_parity _ _ _ (by omega), Nat.cast_zero]
      simp [middleLinear, pairSum, layers_zero L _ h, h (L-1) le_rfl rfl]
  · have h (k : ℕ) (hk : k ≤ L-1) (_ : k % 2 = (L-1) % 2) :
        row (midSteps L whole) a k = 0 := by unfold row; rw [walk_zero_of_far _ _ _ (by omega), Nat.cast_zero]
    simp [middleLinear, pairSum, layers_zero L _ h, h (L-1) le_rfl rfl]

abbrev Edge := Σ _ : ℕ, ℕ

def comparisonEdges (L : ℕ) : Finset Edge :=
  (Icc 1 L).sigma (fun i => Icc (i+2) L)

def detourPlus (L : ℕ) : Finset Edge :=
  insert ⟨1,L-1⟩ (((Icc 4 (L-2)).image (fun k => ⟨1,k⟩)) ∪
    ((Icc 3 (L-3)).image (fun k => ⟨k,L-1⟩)))
def detourMinus (L : ℕ) : Finset Edge :=
  insert ⟨2,L⟩ (((Icc 4 (L-2)).image (fun k => ⟨2,k⟩)) ∪
    ((Icc 3 (L-3)).image (fun k => ⟨k,L⟩)))

theorem mem_detourPlus (L i j : ℕ) :
    (⟨i,j⟩ : Edge) ∈ detourPlus L ↔
      (i = 1 ∧ (j = L-1 ∨ 4 ≤ j ∧ j ≤ L-2)) ∨ (3 ≤ i ∧ i ≤ L-3 ∧ j = L-1) := by
  simp only [detourPlus, mem_insert, mem_union, mem_image, Sigma.mk.injEq,
    heq_eq_eq, mem_Icc]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k,hk,rfl,rfl⟩) <;> tauto
  · rintro (⟨rfl, (rfl | hj)⟩ | ⟨ha,hb,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨_,hj,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,⟨ha,hb⟩,rfl,rfl⟩)

theorem mem_detourMinus (L i j : ℕ) :
    (⟨i,j⟩ : Edge) ∈ detourMinus L ↔
      (i = 2 ∧ (j = L ∨ 4 ≤ j ∧ j ≤ L-2)) ∨ (3 ≤ i ∧ i ≤ L-3 ∧ j = L) := by
  simp only [detourMinus, mem_insert, mem_union, mem_image, Sigma.mk.injEq,
    heq_eq_eq, mem_Icc]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ | ⟨k,hk,rfl,rfl⟩) <;> tauto
  · rintro (⟨rfl, (rfl | hj)⟩ | ⟨ha,hb,rfl⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr (Or.inl ⟨_,hj,rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨_,⟨ha,hb⟩,rfl,rfl⟩)

theorem detour_signed (L : ℕ) (hL : 6 ≤ L) (z : ℕ → ℤ) :
    (∑ e ∈ detourPlus L, (z e.1-z e.2)) - (∑ e ∈ detourMinus L, (z e.1-z e.2)) =
      ((L : ℤ)-4) * (z 1 + z L - z 2 - z (L-1)) := by
  have hePlus : Disjoint ((Icc 4 (L-2)).image (fun k => (⟨1,k⟩ : Edge)))
      ((Icc 3 (L-3)).image (fun k => (⟨k,L-1⟩ : Edge))) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    obtain ⟨a, ha, h⟩ := mem_image.mp hi
    obtain ⟨b, hb, h'⟩ := mem_image.mp hj
    simp only [Sigma.mk.injEq, heq_eq_eq, mem_Icc] at h h' hb
    omega
  have heMinus : Disjoint ((Icc 4 (L-2)).image (fun k => (⟨2,k⟩ : Edge)))
      ((Icc 3 (L-3)).image (fun k => (⟨k,L⟩ : Edge))) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    obtain ⟨a, ha, h⟩ := mem_image.mp hi
    obtain ⟨b, hb, h'⟩ := mem_image.mp hj
    simp only [Sigma.mk.injEq, heq_eq_eq, mem_Icc] at h h' hb
    omega
  have hnPlus : (⟨1,L-1⟩ : Edge) ∉
      (Icc 4 (L-2)).image (fun k => (⟨1,k⟩ : Edge)) ∪
      (Icc 3 (L-3)).image (fun k => (⟨k,L-1⟩ : Edge)) := by
    simp only [mem_union, mem_image, Sigma.mk.injEq, heq_eq_eq, mem_Icc]
    rintro (⟨k,hk,_,h⟩ | ⟨k,hk,h,_⟩) <;> omega
  have hnMinus : (⟨2,L⟩ : Edge) ∉
      (Icc 4 (L-2)).image (fun k => (⟨2,k⟩ : Edge)) ∪
      (Icc 3 (L-3)).image (fun k => (⟨k,L⟩ : Edge)) := by
    simp only [mem_union, mem_image, Sigma.mk.injEq, heq_eq_eq, mem_Icc]
    rintro (⟨k,hk,_,h⟩ | ⟨k,hk,h,_⟩) <;> omega
  rw [detourPlus, detourMinus, sum_insert hnPlus, sum_insert hnMinus,
    sum_union hePlus, sum_union heMinus]
  have fstInj (i : ℕ) : Function.Injective (fun k => (⟨i,k⟩ : Edge)) :=
    fun a b h => (Sigma.mk.inj_iff.mp h).2 |> eq_of_heq
  have sndInj (j : ℕ) : Function.Injective (fun k => (⟨k,j⟩ : Edge)) :=
    fun a b h => congrArg Sigma.fst h
  rw [sum_image (fstInj 1).injOn, sum_image (fstInj 2).injOn,
    sum_image (sndInj (L-1)).injOn, sum_image (sndInj L).injOn]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc]
  have h1 : L-2+1-4 = L-5 := by omega
  have h2 : L-3+1-3 = L-5 := by omega
  rw [h1,h2, Nat.cast_sub (by omega : 5 ≤ L)]
  push_cast
  ring

theorem detour_used (L : ℕ) (hL : 6 ≤ L) (z : ℕ → ℤ) :
    ((L : ℤ)-4) * |z 1 + z L - z 2 - z (L-1)| ≤ 
      ∑ e ∈ detourPlus L ∪ detourMinus L, |z e.1-z e.2| := by
  have hd : Disjoint (detourPlus L) (detourMinus L) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hi hj
    rw [mem_detourPlus] at hi
    rw [mem_detourMinus] at hj
    omega
  have hh : 0 ≤ (L : ℤ)-4 := by omega
  rw [show ((L : ℤ)-4) * |z 1 + z L - z 2 - z (L-1)| =
    |((L : ℤ)-4) * (z 1 + z L - z 2 - z (L-1))| by rw [abs_mul, abs_of_nonneg hh],
    ← detour_signed L hL z, sum_union hd]
  exact (abs_sub _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) (abs_sum_le_sum_abs _ _))

theorem detour (L : ℕ) (hL : 6 ≤ L) (z : ℕ → ℤ) :
    ((L : ℤ)-4) * |z 1 + z L - z 2 - z (L-1)| ≤ 
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, |z i - z j| := by
  refine (detour_used L hL z).trans ?_
  rw [sum_sigma' (Icc 1 L) (fun i => Icc (i+2) L) (fun i j => |z i-z j|)]
  apply sum_le_sum_of_subset_of_nonneg
  · rintro ⟨i,j⟩ h
    simp only [mem_union, mem_detourPlus, mem_detourMinus, mem_sigma, mem_Icc] at h ⊢
    omega
  · exact fun _ _ _ => abs_nonneg _

theorem layers_first (L : ℕ) (R : ℕ → ℤ) (hL : 1 ≤ L) :
    layers L R 1 = R (L-1) := by
  rw [layers,show min 1 (L+1-1) = 1 by omega]
  simp

theorem layers_last (L : ℕ) (R : ℕ → ℤ) (hL : 1 ≤ L) :
    layers L R L = R (L-1) := by
  rw [layers,show min L (L+1-L) = 1 by omega]
  simp

theorem layers_trim {L i : ℕ} (hL : 2 ≤ L) (hi : i ∈ Icc 1 L)
    (R : ℕ → ℤ) : layers L R i = R (L-1) + layers (L-2) R (i-1) := by
  have h := mem_Icc.mp hi
  unfold layers
  rw [show min i (L+1-i) = min (i-1) (L-2+1-(i-1))+1 by omega, sum_range_succ']
  simp only [mul_zero,Nat.sub_zero]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro a ha
  congr 1
  omega

theorem layers_second {L : ℕ} (hL : 3 ≤ L) (R : ℕ → ℤ) :
    layers L R 2 = R (L-1) + R (L-3) := by
  rw [layers_trim (by omega : 2 ≤ L) (mem_Icc.mpr (by omega)), layers_first _ _ (by omega)]
  congr 2

theorem layers_penultimate {L : ℕ} (hL : 3 ≤ L) (R : ℕ → ℤ) :
    layers L R (L-1) = R (L-1) + R (L-3) := by
  rw [layers_trim (by omega : 2 ≤ L) (mem_Icc.mpr (by omega)),
    show L-1-1=L-2 by omega, layers_last _ _ (by omega)]
  congr 2

theorem trim_Icc_sum {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (f : ℕ → ℤ) :
    (∑ i ∈ Icc (a-1) (b-1), f (i+1)) = ∑ i ∈ Icc a b, f i := by
  refine sum_nbij' (·+1) (·-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  all_goals intro i hi; simp only [mem_Icc] at hi ⊢; omega

theorem pairSum_trim {L : ℕ} (hL : 4 ≤ L) (R z : ℕ → ℤ)
    (hR : ∀ j, 0 ≤ R j) (c : ℕ → ℕ → ℤ) (c₀ : ℤ)
    (hc : ∀ i j, 2 ≤ i → i+2 ≤ j → j ≤ L-1 → c i j = c₀) :
    pairSum L c (layers L R) z =
      pairSum (L-2) (fun _ _ => c₀) (layers (L-2) R) (fun i => z (i+1)) +
        R (L-1) * (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * |z i-z j|) := by
  let v := fun i => layers (L-2) R (i-1)
  have hsplit :
      pairSum L c (layers L R) z = pairSum L c v z +
        R (L-1) * (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * |z i-z j|) := by
    unfold pairSum
    simp only [Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hj' : j ∈ Icc 1 L := by
      obtain ⟨_,_⟩ := mem_Icc.mp hi
      obtain ⟨_,_⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr (by omega)
    rw [layers_trim (by omega) hi,layers_trim (by omega) hj', min_add_add_left]
    unfold v
    ring
  rw [hsplit]
  congr 1
  have h0 : v 1 = 0 := by simp [v,layers]
  have hlast : v L = 0 := by simp [v,layers,show L-2+1-(L-1) = 0 by omega]
  have hv (i : ℕ) : 0 ≤ v i := sum_nonneg (fun _ _ => hR _)
  unfold pairSum
  have houter :
      (∑ i ∈ Icc 2 (L-1), ∑ j ∈ Icc (i+2) L, c i j * min (v i) (v j) * |z i-z j|) =
        ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, c i j * min (v i) (v j) * |z i-z j| := by
    apply sum_subset
    · intro i hi
      exact mem_Icc.mpr (by have := mem_Icc.mp hi; omega)
    · intro i hi hi'
      simp only [mem_Icc] at hi hi'
      have h : v i = 0 := by
        rcases (show i=1 ∨ i=L by omega) with rfl | rfl
        · exact h0
        · exact hlast
      simp [h,min_eq_left (hv _)]
  rw [← houter]
  have hindex : (∑ i ∈ Icc 1 (L-2), ∑ j ∈ Icc (i+2) (L-2),
      c₀ * min (layers (L-2) R i) (layers (L-2) R j) * |z (i+1)-z (j+1)|) =
      ∑ i ∈ Icc 2 (L-1), ∑ j ∈ Icc (i+2) (L-1), c₀ * min (v i) (v j) * |z i-z j| := by
    conv_rhs =>
      rw [← trim_Icc_sum (a := 2) (b := L-1) (by omega) (by omega)]
    apply sum_congr (by congr 1)
    intro i hi
    rw [← trim_Icc_sum (a := i+1+2) (b := L-1) (by omega) (by omega)]
    apply sum_congr (by congr 1)
    intro j hj
    simp [v]
  rw [hindex]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_Icc.mp hi
  have hinner :
      (∑ j ∈ Icc (i+2) (L-1), c i j * min (v i) (v j) * |z i-z j|) =
        ∑ j ∈ Icc (i+2) L, c i j * min (v i) (v j) * |z i-z j| := by
    apply sum_subset
    · intro j hj
      exact mem_Icc.mpr (by have := mem_Icc.mp hj; omega)
    · intro j hj hj'
      simp only [mem_Icc] at hj hj'
      rw [show j=L by omega,hlast,min_eq_right (hv _)]
      simp
  rw [← hinner]
  apply sum_congr rfl
  intro j hj
  rw [hc i j hi'.1 (mem_Icc.mp hj).1 (mem_Icc.mp hj).2]

theorem middleLinear_trim {L : ℕ} (hL : 4 ≤ L) (R z : ℕ → ℤ) :
    middleLinear L z R =
      middleLinear (L-2) (fun i => z (i+1)) R +
        8 * R (L-3) * (z 1 + z L - z 2 - z (L-1)) := by
  let f := fun i => (layers L R (i+1)-layers L R i)*(z i-z (i+1))
  unfold middleLinear
  change 8 * (∑ i ∈ Ico 1 L, f i) = _
  have he := sum_Ico_succ_top (by omega : 1 ≤ L-1) f
  rw [show L-1+1=L by omega] at he
  rw [he]
  rw [← sum_Ico_consecutive f (by omega : 1 ≤ 2) (by omega : 2 ≤ L-1)]
  rw [show Ico 1 2 = {1} by decide,sum_singleton]
  have hs :
      (∑ i ∈ Ico 2 (L-1), f i) =
        ∑ i ∈ Ico 1 (L-2),
          (layers (L-2) R (i+1)-layers (L-2) R i)*(z (i+1)-z (i+1+1)) := by
    rw [show 2=1+1 by omega,show L-1=(L-2)+1 by omega,← sum_Ico_add' f 1 (L-2) 1]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    unfold f
    rw [layers_trim (i := i+1+1) (by omega) (mem_Icc.mpr (by omega)),
      layers_trim (i := i+1) (by omega) (mem_Icc.mpr (by omega))]
    simp
  rw [hs]
  simp only [f, show L-1+1=L by omega]
  rw [layers_first L R (by omega),layers_last L R (by omega),
    layers_second (by omega : 3 ≤ L) R,layers_penultimate (by omega : 3 ≤ L) R]
  ring

theorem mem_comparisonPairs (L i j : ℕ) :
    (i,j) ∈ comparisonPairs L ↔ 1 ≤ i ∧ i+2 ≤ j ∧ j ≤ L := by
  simp only [comparisonPairs,mem_filter,mem_product,mem_Icc]
  omega

theorem two_erasures_card (B : Finset ℕ) (i : ℕ) :
    (B.card : ℤ)-2 ≤ (((B.erase (i-1)).erase (i+1)).card : ℤ) := by
  have h₁ := pred_card_le_card_erase (s := B) (a := i-1)
  have h₂ := pred_card_le_card_erase (s := B.erase (i-1)) (a := i+1)
  omega

theorem comparison_card_lower {L : ℕ} (z : ℕ → ℤ)
    (A B : Finset ℕ) (hA : A ⊆ Icc 1 L) (hB : B ⊆ Icc 1 L)
    (hneq : ∀ i ∈ A, ∀ j ∈ B, z i ≠ z j) :
    (A.card : ℤ)*((B.card : ℤ)-2) ≤ 
      (((comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)).card : ℤ) := by
  let C := A.sigma (fun i => (B.erase (i-1)).erase (i+1))
  have hmem (x : Edge) (hx : x ∈ C) :
      x.1 ∈ A ∧ x.2 ∈ B ∧ (x.1+2 ≤ x.2 ∨ x.2+2 ≤ x.1) := by
    obtain ⟨hi,hj⟩ := mem_sigma.mp hx
    simp only [mem_erase] at hj
    exact ⟨hi,hj.2.2,by
      have hn : x.1 ≠ x.2 := fun h => hneq x.1 hi x.2 hj.2.2 (congrArg z h)
      omega⟩
  have hcard : C.card ≤ ((comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)).card := by
    apply card_le_card_of_injOn (s := C) (fun x => (min x.1 x.2,max x.1 x.2))
    · intro x hx
      obtain ⟨hi,hj,hd⟩ := hmem x hx
      have h₁ := mem_Icc.mp (hA hi)
      have h₂ := mem_Icc.mp (hB hj)
      have hn := hneq _ hi _ hj
      change (min x.1 x.2,max x.1 x.2) ∈ (comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)
      rcases hd with h | h
      · rw [min_eq_left (by omega),max_eq_right (by omega),mem_filter,mem_comparisonPairs]
        exact ⟨by omega,hn⟩
      · rw [min_eq_right (by omega),max_eq_left (by omega),mem_filter,mem_comparisonPairs]
        exact ⟨by omega,Ne.symm hn⟩
    · rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
      obtain ⟨hi,hj,ha⟩ := hmem ⟨i,j⟩ hi
      obtain ⟨hk,hl,hb⟩ := hmem ⟨k,l⟩ hk
      change (min i j,max i j) = (min k l,max k l) at he
      have heq : (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
        simp only [Prod.mk.injEq] at he
        omega
      rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact (hneq _ hi _ hl rfl).elim
  have hC : ((C.card : ℤ)) =
      ∑ i ∈ A, ((((B.erase (i-1)).erase (i+1)).card : ℤ)) := by
    simp [C,card_sigma]
  have h' : (C.card : ℤ) ≤ (((comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)).card : ℤ) := by
    exact_mod_cast hcard
  rw [hC] at h'
  refine le_trans ?_ h'
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun i _ => two_erasures_card B i)

theorem comparison_mass {L : ℕ} (hL : 6 ≤ L) (z : ℕ → ℤ)
    (hz : BinaryOn L z) (hm : Mixed L z) :
    (L : ℤ)-3 ≤ ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, |z i-z j| := by
  let A := (Icc 1 L).filter (fun i => z i = 0)
  let B := (Icc 1 L).filter (fun i => z i ≠ 0)
  have hA : A ⊆ Icc 1 L := filter_subset _ _
  have hB : B ⊆ Icc 1 L := filter_subset _ _
  have hn (i : ℕ) (hi : i ∈ A) (j : ℕ) (hj : j ∈ B) : z i ≠ z j := by
    rw [(mem_filter.mp hi).2]
    exact Ne.symm (mem_filter.mp hj).2
  have hcards : A.card+B.card=L := by
    simpa only [A,B,Nat.card_Icc,add_tsub_cancel_right] using
      Finset.card_filter_add_card_filter_not (s := Icc 1 L) (fun i => z i=0)
  obtain ⟨i,hi,j,hj,hneq⟩ := hm
  have hpos : 0 < A.card ∧ 0 < B.card := by
    rcases hz i hi with h₀ | h₁
    · exact ⟨card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h₀⟩⟩,
        card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,by omega⟩⟩⟩
    · rcases hz j hj with h₀ | h₁'
      · exact ⟨card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,h₀⟩⟩,
          card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,by omega⟩⟩⟩
      · omega
  have hprod (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (ht : a+b=L) :
      (L : ℤ)-3 ≤ (a : ℤ)*((b : ℤ)-2) := by
    have h := mul_nonneg (show 0 ≤ (a : ℤ)-1 by omega) (show 0 ≤ (b : ℤ)-3 by omega)
    have htt : (a : ℤ)+(b : ℤ) = (L : ℤ) := by exact_mod_cast ht
    nlinarith only [h,htt]
  have h :
      (L : ℤ)-3 ≤ (((comparisonPairs L).filter (fun ij => z ij.1 ≠ z ij.2)).card : ℤ) := by
    by_cases hab : A.card ≤ B.card
    · exact (hprod _ _ hpos.1 hab hcards).trans (comparison_card_lower z A B hA hB hn)
    · exact (hprod _ _ hpos.2 (by omega) (by omega)).trans
        (comparison_card_lower z B A hB hA (fun i hi j hj => (hn j hj i hi).symm))
  rw [← comparisonPairs_sum]
  refine h.trans_eq ?_
  rw [← sum_boole]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hij,hj⟩ := (mem_comparisonPairs L i j).mp hij
  rcases hz i (mem_Icc.mpr (by omega)) with h₀ | h₁ <;>
    rcases hz j (mem_Icc.mpr (by omega)) with h₀' | h₁' <;>
    simp_all

theorem binary_trim {L : ℕ} {z : ℕ → ℤ} (hz : BinaryOn L z) :
    BinaryOn (L-2) (fun i => z (i+1)) := by
  intro i hi
  exact hz (i+1) (mem_Icc.mpr (by have := mem_Icc.mp hi; omega))

theorem const_of_unmixed {L : ℕ} {z : ℕ → ℤ}
    (hm : ¬ Mixed (L-2) (fun i => z (i+1))) {i j : ℕ}
    (hi : i ∈ Icc 2 (L-1)) (hj : j ∈ Icc 2 (L-1)) : z i = z j := by
  by_contra hn
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  exact hm ⟨i-1,mem_Icc.mpr (by omega),j-1,mem_Icc.mpr (by omega),
    by simpa only [show i-1+1=i by omega,show j-1+1=j by omega] using hn⟩

theorem middleLinear_unmixed {L : ℕ} {z R : ℕ → ℤ}
    (hm : ¬ Mixed L z) : middleLinear L z R = 0 := by
  unfold middleLinear
  suffices h : (∑ i ∈ Ico 1 L, (layers L R (i+1)-layers L R i)*(z i-z (i+1))) = 0 by
    rw [h,mul_zero]
  apply sum_eq_zero
  intro i hi
  have h := mem_Ico.mp hi
  have hz : z i = z (i+1) := by
    by_contra hn
    exact hm ⟨i,mem_Icc.mpr (by omega),i+1,mem_Icc.mpr (by omega),hn⟩
  simp [hz]

theorem detour_spare {L : ℕ} (hL : 6 ≤ L) (z : ℕ → ℤ)
    (hz : BinaryOn L z) (hm : Mixed L z)
    (hc : ¬ Mixed (L-2) (fun i => z (i+1))) :
    ((L : ℤ)-4) * |z 1+z L-z 2-z (L-1)| + 2 ≤ 
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, |z i-z j| := by
  let D := detourPlus L ∪ detourMinus L
  let E : Finset Edge := {⟨1,L⟩,⟨1,3⟩,⟨L-2,L⟩}
  have hsubset : D ∪ E ⊆ comparisonEdges L := by
    rintro ⟨i,j⟩ he
    simp only [D,E,mem_union,mem_insert,mem_singleton,mem_detourPlus,mem_detourMinus,
      Sigma.mk.injEq,heq_eq_eq,comparisonEdges,mem_sigma,mem_Icc] at he ⊢
    omega
  have hdis : Disjoint D E := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ hd he
    simp only [D,E,mem_union,mem_insert,mem_singleton,mem_detourPlus,mem_detourMinus,
      Sigma.mk.injEq,heq_eq_eq] at hd he
    omega
  have hcut : 2 ≤ ∑ e ∈ E, |z e.1-z e.2| := by
    have hleft : z 3 = z 2 := const_of_unmixed hc (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    have hright : z (L-2) = z 2 :=
      const_of_unmixed hc (mem_Icc.mpr (by omega)) (mem_Icc.mpr (by omega))
    have hends : z 1 ≠ z 2 ∨ z L ≠ z 2 := by
      by_contra! he
      have hsame (i : ℕ) (hi : i ∈ Icc 1 L) : z i=z 2 := by
        have hi' := mem_Icc.mp hi
        rcases (show i=1 ∨ i=L ∨ i ∈ Icc 2 (L-1) by
          simp only [mem_Icc]; omega) with rfl | rfl | h
        · exact he.1
        · exact he.2
        · exact const_of_unmixed hc h (mem_Icc.mpr (by omega))
      obtain ⟨i,hi,j,hj,hn⟩ := hm
      exact hn ((hsame i hi).trans (hsame j hj).symm)
    have h₁ : (⟨1,L⟩ : Edge) ∉ ({⟨1,3⟩,⟨L-2,L⟩} : Finset Edge) := by
      simp only [mem_insert,mem_singleton,Sigma.mk.injEq,heq_eq_eq]
      omega
    have h₂ : (⟨1,3⟩ : Edge) ∉ ({⟨L-2,L⟩} : Finset Edge) := by
      simp only [mem_singleton,Sigma.mk.injEq,heq_eq_eq]
      omega
    dsimp only [E]
    rw [sum_insert h₁,sum_insert h₂,sum_singleton]
    change 2 ≤ |z 1-z L| + (|z 1-z 3| + |z (L-2)-z L|)
    rw [hleft,hright]
    rcases hz 1 (mem_Icc.mpr (by omega)) with h₀ | h₁ <;>
      rcases hz L (mem_Icc.mpr (by omega)) with h₀' | h₁' <;>
      rcases hz 2 (mem_Icc.mpr (by omega)) with h₀'' | h₁'' <;>
      simp_all
  have hdetour := detour_used L hL z
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun e : Edge => |z e.1-z e.2|)
    hsubset (fun _ _ _ => abs_nonneg _)
  rw [sum_union hdis] at hle
  rw [sum_sigma' (Icc 1 L) (fun i => Icc (i+2) L) (fun i j => |z i-z j|)]
  exact (add_le_add hdetour hcut).trans hle

theorem walk_comparison_linear {r j k : ℕ} {R : ℕ → ℤ}
    (hR : Rows r R) (hj : 2 ≤ j) (hm : j+2*k ≤ r+1) :
    ((k : ℤ)+1)*R (j-2) ≤ ((j : ℤ)+(k : ℤ)-1)*R j := by
  have hr := walk_comparison (m := j+2*k) (j := j) hR hj (by omega) hm (by omega)
  push_cast at hr
  have hn := mul_nonneg (show 0 ≤ (k : ℤ) by omega) (rows_nonneg hR j)
  apply (mul_le_mul_iff_left₀ (show 0 < (j : ℤ)+1 by omega)).mp
  nlinarith only [hr,hn]

theorem middle_ratio {L : ℕ} {whole : Bool} {R : ℕ → ℤ}
    (hL : 14 ≤ L) (hR : Rows (midSteps L whole) R) :
    8 * R (L-3) ≤ (if whole then 6 else 4) * ((L : ℤ)-4) * R (L-1) := by
  have hb := rows_nonneg hR (L-1)
  have hsub : L-1-2=L-3 := by omega
  have hcast : ((L-1 : ℕ) : ℤ)=(L : ℤ)-1 := by omega
  cases whole
  · have hr := walk_comparison_linear (j := L-1) (k := 2) hR (by omega) (by simp [midSteps])
    rw [hsub,hcast] at hr
    have he := mul_nonneg (show 0 ≤ (L : ℤ)-12 by omega) hb
    change 8 * R (L-3) ≤ 4*((L : ℤ)-4)*R (L-1)
    norm_num at hr
    nlinarith only [hr,he]
  · have hr := walk_comparison_linear (j := L-1) (k := 1) hR (by omega) (by simp [midSteps])
    rw [hsub,hcast] at hr
    have he := mul_nonneg (show 0 ≤ (L : ℤ)-10 by omega) hb
    change 8 * R (L-3) ≤ 6*((L : ℤ)-4)*R (L-1)
    norm_num at hr
    nlinarith only [hr,he]

theorem middle_step (L : ℕ) (whole : Bool) (hL : 14 ≤ L)
    (R : ℕ → ℤ) (hR : Rows (midSteps L whole) R)
    (ih : Middle (L-2) whole R) : Middle L whole R := by
  intro z hz hm
  let c : ℤ := if whole then 6 else 4
  let b := R (L-1)
  let d := R (L-3)
  let δ := z 1+z L-z 2-z (L-1)
  let E := ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, |z i-z j|
  have hc : 4 ≤ c := by cases whole <;> decide
  have hb : 0 ≤ b := rows_nonneg hR _
  have hd : 0 ≤ d := rows_nonneg hR _
  have htrim := pairSum_trim (by omega : 4 ≤ L) R z (rows_nonneg hR) (fun _ _ => c) c
    (fun _ _ _ _ _ => rfl)
  simp only [← Finset.mul_sum] at htrim
  have hlinear := middleLinear_trim (by omega : 4 ≤ L) R z
  change middleLinear L z R = middleLinear (L-2) (fun i => z (i+1)) R + 8*d*δ at hlinear
  change |middleLinear L z R| + 8*b ≤ pairSum L (fun _ _ => c) (layers L R) z
  rw [htrim,hlinear]
  change _ ≤ _ + b*(c*E)
  have hdet : ((L : ℤ)-4)*|δ| ≤ E := detour L (by omega) z
  have hr : 8*d ≤ (c*b)*((L : ℤ)-4) := by
    have := middle_ratio hL hR
    change 8*d ≤ c*((L : ℤ)-4)*b at this
    linarith only [this]
  have hpay {t : ℤ} (ht : 0 ≤ t) (hr : 8*d ≤ c*t*((L : ℤ)-4)) :
      |8*d*δ| ≤ c*t*E := by
    rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ 8*d)]
    calc
      _ ≤ c*t*((L : ℤ)-4)*|δ| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ = c*t*(((L : ℤ)-4)*|δ|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hdet (mul_nonneg (by omega) ht)
  by_cases hmid : Mixed (L-2) (fun i => z (i+1))
  · have hcore := ih _ (binary_trim hz) hmid
    change |middleLinear (L-2) (fun i => z (i+1)) R| + 8*d ≤ _ at hcore
    have he : |8*d*δ|+8*b ≤ 8*d+b*(c*E) := by
      by_cases hdb : b ≤ d
      · linarith only [hpay hb hr,hdb]
      · have hcut : 2 ≤ E := (show (2 : ℤ) ≤ (L : ℤ)-3 by omega).trans
          (comparison_mass (by omega) z hz hm)
        have hcoef : 8 ≤ c*((L : ℤ)-4) := by
          have := mul_le_mul_of_nonneg_right hc (show 0 ≤ (L : ℤ)-4 by omega)
          omega
        have hpay' := hpay hd (by
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right hcoef hd)
        have hmargin : 8*(b-d) ≤ c*(b-d)*E := by
          have hce : 8 ≤ c*E := (show (8 : ℤ) ≤ c*2 by omega).trans
            (mul_le_mul_of_nonneg_left hcut (by omega))
          convert mul_le_mul_of_nonneg_right hce (show 0 ≤ b-d by omega) using 1
          ring
        linarith only [hpay',hmargin]
    linarith only [hcore,he,abs_add_le (middleLinear (L-2) (fun i => z (i+1)) R) (8*d*δ)]
  · have hspare : ((L : ℤ)-4)*|δ|+2 ≤ E := detour_spare (by omega) z hz hm hmid
    have he : |8*d*δ|+8*b ≤ b*(c*E) := by
      rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ 8*d)]
      have h₁ := mul_le_mul_of_nonneg_right hr (abs_nonneg δ)
      have h₂ := mul_le_mul_of_nonneg_left hspare (mul_nonneg (show 0 ≤ c by omega) hb)
      have h₃ := mul_le_mul_of_nonneg_right hc hb
      linarith only [h₁,h₂,h₃]
    rw [middleLinear_unmixed hmid,zero_add]
    refine he.trans ?_
    have hnonneg :
        0 ≤ pairSum (L-2) (fun _ _ => c) (layers (L-2) R) (fun i => z (i+1)) := by
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (show 0 ≤ c by omega) (le_min (sum_nonneg fun _ _ => rows_nonneg hR _)
          (sum_nonneg fun _ _ => rows_nonneg hR _))) (abs_nonneg _)
    omega

theorem middle_bound (L : ℕ) (whole : Bool) (hL : 12 ≤ L)
    (R : ℕ → ℤ) (hR : Rows (midSteps L whole) R) : Middle L whole R := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases small : L ≤ 13
    · exact middle_base L whole (by omega) R hR
    apply middle_step L whole (by omega) R hR
    apply ih (L-2) (by omega) (by omega)
    exact rows_shorten hR (by cases whole <;> simp [midSteps])

def gapLinear (e : Ends) (L : ℕ) (R z : ℕ → ℤ) : ℤ :=
  let v := layers L R
  let b := e.localWeight L
  4 * (∑ i ∈ Icc 1 L, (b i - 4) * R (L+1) * z i) +
  4 * (∑ i ∈ Ico 1 L, ((b i - 2)*v (i+1) - (b (i+1) - 2)*v i) * (z i - z (i+1))) -
  (if e = .whole then 0 else 8 * v L * z L) -
  (if e = .tight ∨ e = .inner then 8 * v 1 * z 1 else 0)

def GapBound (e : Ends) (L : ℕ) (R : ℕ → ℤ) : Prop :=
  ∀ z : ℕ → ℤ, BinaryOn L z →
    |gapLinear e L R z| ≤ 
      (16-e.tau4) * R (L+1) * (∑ i ∈ Icc 1 L, z i) +
      pairSum L e.pair4 (layers L R) z

def gapSteps (e : Ends) (L : ℕ) := max 11 (L-1+e.outsideMin)

def GapData (e : Ends) (L : ℕ) (R : ℕ → ℤ) : Prop :=
  if e = .whole then 12 ≤ L ∧ R = row (L-1) 0 else Rows (gapSteps e L) R

theorem gapLinear_linear (e : Ends) (L : ℕ) (z : ℕ → ℤ) :
    ProfileLinear (fun R => gapLinear e L R z) := by
  unfold gapLinear
  dsimp only
  have h1 : ProfileLinear (fun R =>
      4 * ∑ i ∈ Icc 1 L, (e.localWeight L i-4)*R (L+1)*z i) := by
    apply ProfileLinear.scale _ 4
    apply ProfileLinear.sum
    intro i _
    conv => enter [1,R]; rw [mul_comm _ (z i)]
    exact ((ProfileLinear.eval (L+1)).scale _).scale _
  have h2 : ProfileLinear (fun R => 4 * ∑ i ∈ Ico 1 L,
      ((e.localWeight L i-2)*layers L R (i+1) -
        (e.localWeight L (i+1)-2)*layers L R i)*(z i-z (i+1))) := by
    apply ProfileLinear.scale _ 4
    apply ProfileLinear.sum
    intro i _
    conv => enter [1,R]; rw [mul_comm _ (z i-z (i+1))]
    exact (((layerLinear L (i+1)).scale _).sub ((layerLinear L i).scale _)).scale _
  have h0 : ProfileLinear (fun _ => 0) := fun H c P => by simp only [mul_zero, sum_const_zero]
  have h3 : ProfileLinear (fun R => 8 * layers L R L * z L) := by
    conv => enter [1,R]; rw [mul_comm _ (z L)]
    exact ((layerLinear L L).scale 8).scale _
  have h4 : ProfileLinear (fun R => 8 * layers L R 1 * z 1) := by
    conv => enter [1,R]; rw [mul_comm _ (z 1)]
    exact ((layerLinear L 1).scale 8).scale _
  have h3' : ProfileLinear (fun R => if e = .whole then 0 else 8*layers L R L*z L) := by
    by_cases he : e = .whole
    · simp only [he, ite_true]; exact h0
    · simp only [he, ite_false]; exact h3
  have h4' : ProfileLinear (fun R =>
      if e = .tight ∨ e = .inner then 8*layers L R 1*z 1 else 0) := by
    by_cases he : e = .tight ∨ e = .inner
    · simp only [he, ite_true]; exact h4
    · simp only [he, ite_false]; exact h0
  exact ((h1.add h2).sub h3').sub h4'

theorem gap_right_linear (e : Ends) (L : ℕ) (z : ℕ → ℤ) :
    ProfileLinear (fun R =>
      (16-e.tau4)*R (L+1)*(∑ i ∈ Icc 1 L, z i) + linearPairs L e.pair4 z R) := by
  conv => enter [1,R,1]; rw [mul_comm _ (∑ i ∈ Icc 1 L, z i)]
  exact (((ProfileLinear.eval (L+1)).scale _).scale _).add (linearPairsLinear _ _ _)

theorem zero_gap (e : Ends) (L : ℕ) (hL : 1 ≤ L) {R : ℕ → ℤ}
    (h : ∀ j ≤ L+1, j % 2 = (L+1) % 2 → R j = 0) : GapBound e L R := by
  have hl (i : ℕ) : layers L R i = 0 := layers_zero L i fun j hj hp =>
    h j (by omega) (by omega)
  intro z hz
  have hu := h (L+1) le_rfl rfl
  simp only [gapLinear, hu, hl, mul_zero, sub_zero, zero_mul, sum_const_zero, zero_add,
    pairSum, min_self]
  split_ifs <;> simp

def gapSlope (e : Ends) (L : ℕ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  4 * ((e.localWeight L i-2)*v (i+1) - (e.localWeight L (i+1)-2)*v i)

def gapRight (e : Ends) (L : ℕ) (v : ℕ → ℤ) : ℤ :=
  if e = .whole then 0 else 8*v L

def gapLeft (e : Ends) (v : ℕ → ℤ) : ℤ :=
  if e = .tight ∨ e = .inner then 8*v 1 else 0

def gapCoefficient (e : Ends) (L : ℕ) (v : ℕ → ℤ) (u : ℤ) (i : ℕ) : ℤ :=
  4*(e.localWeight L i-4)*u + adjacentDivergence L (gapSlope e L v) i -
    (if i=L then gapRight e L v else 0) - (if i=1 then gapLeft e v else 0)

theorem gapLinear_as_sum (e : Ends) {L : ℕ} (hL : 1 ≤ L) (R z : ℕ → ℤ) :
    gapLinear e L R z =
      ∑ i ∈ Icc 1 L, gapCoefficient e L (layers L R) (R (L+1)) i * z i := by
  unfold gapLinear
  simp only [gapCoefficient,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    adjacentDivergence_sum,ite_mul,zero_mul,mul_assoc,Finset.sum_ite_eq',
    mem_Icc.mpr ⟨hL,le_rfl⟩,mem_Icc.mpr ⟨le_rfl,hL⟩,ite_true,gapSlope]
  cases e <;> simp [gapRight,gapLeft,mul_sub,Finset.mul_sum,
    Finset.sum_sub_distrib] <;> ring

def GapCertificate (e : Ends) (L : ℕ) (R : ℕ → ℤ)
    (D : IntervalTransferData) : Prop :=
  (∀ i ∈ Icc 1 L, D.at i = layers L R i) ∧
  D.terminal = R (L+1) ∧
  (∀ i ∈ Icc 1 L,
    |gapCoefficient e L D.at D.terminal i - divergence L D.send i| ≤ (16-e.tau4)*D.terminal) ∧
  ∀ i ∈ Icc 1 L, ∀ j ∈ Icc (i+2) L, |D.send i j| ≤ e.pair4 i j * min (D.at i) (D.at j)

instance (e : Ends) (L : ℕ) (R : ℕ → ℤ) (D : IntervalTransferData) :
    Decidable (GapCertificate e L R D) := by
  unfold GapCertificate
  infer_instance

theorem gap_of_certificate {e : Ends} {L : ℕ} (hL : 1 ≤ L) {R : ℕ → ℤ}
    {D : IntervalTransferData} (hc : GapCertificate e L R D) : GapBound e L R := by
  obtain ⟨hv,ht,hd,hcap⟩ := hc
  intro z hz
  have hlinear :
      gapLinear e L R z = ∑ i ∈ Icc 1 L, gapCoefficient e L D.at D.terminal i * z i := by
    rw [gapLinear_as_sum e hL]
    apply sum_congr rfl
    intro i hi
    have h := mem_Icc.mp hi
    unfold gapCoefficient adjacentDivergence gapSlope gapRight gapLeft
    rw [ht]
    by_cases hlast : i = L
    · subst i
      by_cases hfirst : L = 1
      · subst L
        simp [hv 1 (mem_Icc.mpr ⟨le_rfl,le_rfl⟩)]
      · have hlast' : ¬ L < L := lt_irrefl _
        have hfirst' : 1 < L := by omega
        simp only [hlast', hfirst', hfirst, ite_false, ite_true,hv L hi,
          hv (L-1) (mem_Icc.mpr (by omega)),show L-1+1 = L by omega]
    · have hiL : i < L := by omega
      by_cases hfirst : i = 1
      · subst i
        simp only [hiL, hlast, ite_true, ite_false, lt_irrefl,
          hv 1 hi,hv (1+1) (mem_Icc.mpr (by omega))]
      · have hi1 : 1 < i := by omega
        simp only [hiL,hi1,hlast,hfirst,ite_false,ite_true,
          hv i hi,hv (i+1) (mem_Icc.mpr (by omega)),
          hv (i-1) (mem_Icc.mpr (by omega)),show i-1+1 = i by omega]
  let f := fun i => gapCoefficient e L D.at D.terminal i - divergence L D.send i
  have hbalance : gapLinear e L R z =
      (∑ i ∈ Icc 1 L, f i*z i) + ∑ i ∈ Icc 1 L, divergence L D.send i*z i := by
    rw [hlinear,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold f; ring
  have habs : |∑ i ∈ Icc 1 L, f i*z i| ≤ 
      (16-e.tau4)*R (L+1) * ∑ i ∈ Icc 1 L, z i := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have hn : 0 ≤ z i := by rcases hz i hi with h | h <;> simp [h]
    rw [abs_mul,abs_of_nonneg hn,← ht]
    exact mul_le_mul_of_nonneg_right (hd i hi) hn
  have hcomp := divergence_bound L D.send (fun i j => e.pair4 i j * min (D.at i) (D.at j)) z hcap
  have hcomp' :
      (∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, e.pair4 i j * min (D.at i) (D.at j) * |z i-z j|) =
        pairSum L e.pair4 (layers L R) z := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have h := mem_Icc.mp hj
    rw [hv i hi,hv j (mem_Icc.mpr (by omega))]
  rw [hcomp'] at hcomp
  rw [hbalance]
  exact (abs_add_le _ _).trans (add_le_add habs hcomp)

def gapDataCode : Ends → ℕ
  | .whole => 2 | .one => 3 | .tight => 4 | .inner => 5

def ValidGapTable (e : Ends) (L : ℕ) : Prop :=
  ∀ h ∈ range (gapSteps e L+L+2), (h+gapSteps e L) % 2 = (L+1) % 2 →
    (e = .whole → 12 ≤ L ∧ h = 0) →
    GapCertificate e L (fastRow (gapSteps e L) h) (intervalData (gapDataCode e) L h)

instance (e : Ends) (L : ℕ) : Decidable (ValidGapTable e L) :=
  decidableDforallFinset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem valid_gap_table (e : Ends) {L : ℕ} (hL : 1 ≤ L) (hL' : L ≤ 13) :
    ValidGapTable e L := by
  have h : L=1 ∨ L=2 ∨ L=3 ∨ L=4 ∨ L=5 ∨ L=6 ∨ L=7 ∨ L=8 ∨ L=9 ∨
      L=10 ∨ L=11 ∨ L=12 ∨ L=13 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases e <;> decide +kernel

theorem gap_finite (e : Ends) (L : ℕ) (hL : 1 ≤ L) (hsmall : L ≤ 13)
    (h : ℕ) (hh : h ≤ gapSteps e L + (L+1)) (hp : (h + gapSteps e L) % 2 = (L+1) % 2)
    (h0 : e = .whole → 12 ≤ L ∧ h = 0) :
    GapBound e L (row (gapSteps e L) h) := by
  have hc := valid_gap_table e hL hsmall h (mem_range.mpr (by omega)) hp h0
  exact gap_of_certificate (e := e) (D := intervalData (gapDataCode e) L h) hL
    (fastRow_eq (gapSteps e L) h ▸ hc)

theorem gap_base (e : Ends) (L : ℕ) (hL : 1 ≤ L) (hsmall : L ≤ 13)
    (R : ℕ → ℤ) (hR : GapData e L R) : GapBound e L R := by
  by_cases he : e = .whole
  · subst e
    simp only [GapData, ite_true] at hR
    obtain ⟨hL', rfl⟩ := hR
    have hsteps : gapSteps .whole L = L-1 := by
      simp only [gapSteps, Ends.outsideMin, Nat.add_zero]
      exact max_eq_right (by omega)
    rw [← hsteps]
    exact gap_finite .whole L hL hsmall 0 (by omega) (by omega) (by simp [hL'])
  · simp only [GapData, he, ite_false] at hR
    intro z hz
    rw [← linearPairs_eq L e.pair4 z R (rows_nonneg hR)]
    rw [← add_zero |gapLinear e L R z|]
    have h0 : ProfileLinear (fun _ => 0) := fun H c P => by simp only [mul_zero, sum_const_zero]
    apply sum_linear_abs_le hR (gapLinear_linear e L z) h0 (gap_right_linear e L z)
    intro a
    rw [linearPairs_eq L e.pair4 z (row (gapSteps e L) a) (fun _ => Int.natCast_nonneg _), add_zero]
    by_cases hh : a ≤ gapSteps e L + (L+1)
    · by_cases hp : (a + gapSteps e L) % 2 = (L+1) % 2
      · exact gap_finite e L hL hsmall a hh hp (fun hx => (he hx).elim) z hz
      · exact zero_gap e L hL (fun j hj hpar => by
          unfold row; rw [walk_zero_of_parity _ _ _ (by omega), Nat.cast_zero]) z hz
    · exact zero_gap e L hL (fun j hj _ => by
        unfold row; rw [walk_zero_of_far _ _ _ (by omega), Nat.cast_zero]) z hz

theorem sum_Icc_split {L : ℕ} (hL : 3 ≤ L) (f : ℕ → ℤ) :
    (∑ i ∈ Icc 1 L, f i) = (∑ i ∈ Icc 2 (L-1), f i) + f 1 + f L := by
  have he : Icc 1 L = insert L (insert 1 (Icc 2 (L-1))) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  rw [he,sum_insert (by simp only [mem_insert,mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega)]
  ring

theorem sum_Ico_split {L : ℕ} (hL : 3 ≤ L) (f : ℕ → ℤ) :
    (∑ i ∈ Ico 1 L, f i) = (∑ i ∈ Ico 2 (L-1), f i) + f 1 + f (L-1) := by
  have he := sum_Ico_succ_top (by omega : 1 ≤ L-1) f
  rw [show L-1+1=L by omega] at he
  rw [he,← sum_Ico_consecutive f (by omega : 1 ≤ 2) (by omega : 2 ≤ L-1)]
  rw [show Ico 1 2={1} by decide,sum_singleton]
  ring

def Ends.leftFree (e : Ends) : Bool := decide (e = .whole ∨ e = .one)
def Ends.rightFree (e : Ends) : Bool := decide (e = .whole)

def freeLabel (free : Bool) (x : ℤ) : ℤ := if free then x else 0

def endContribution (free : Bool) (b d x y : ℤ) : ℤ :=
  if free then 4*(d-b)*(x-y) else 8*d*(x-y)-8*b*x

theorem localWeight_inside (e : Ends) {L i : ℕ} (hi : i ∈ Icc 2 (L-1)) :
    e.localWeight L i = 4 := by
  have h := mem_Icc.mp hi
  simp only [Ends.localWeight,show i ≠ 1 by omega,show i ≠ L by omega,false_and,or_self,ite_false]

theorem gapLinear_trim (e : Ends) {L : ℕ} (hL : 4 ≤ L) (R z : ℕ → ℤ) :
    gapLinear e L R z =
      middleLinear (L-2) (fun i => z (i+1)) R +
      (endContribution e.leftFree (R (L-1)) (R (L-3)) (z 1) (z 2) +
        endContribution e.rightFree (R (L-1)) (R (L-3)) (z L) (z (L-1))) -
      4*R (L+1)*(freeLabel e.leftFree (z 1) + freeLabel e.rightFree (z L)) := by
  let f := fun i => ((e.localWeight L i - 2)*layers L R (i+1) -
    (e.localWeight L (i+1)-2)*layers L R i)*(z i-z (i+1))
  let g := fun i => (e.localWeight L i-4)*R (L+1)*z i
  have hg : ∑ i ∈ Icc 2 (L-1), g i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [g,localWeight_inside e hi]
  have hf : 4*(∑ i ∈ Ico 2 (L-1), f i) = middleLinear (L-2) (fun i => z (i+1)) R := by
    unfold middleLinear
    rw [show 2=1+1 by omega,show L-1=(L-2)+1 by omega,← sum_Ico_add' f 1 (L-2) 1]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_Ico.mp hi
    unfold f
    rw [localWeight_inside e (i := i+1) (mem_Icc.mpr (by omega)),
      localWeight_inside e (i := i+1+1) (mem_Icc.mpr (by omega)),
      layers_trim (i := i+1+1) (by omega) (mem_Icc.mpr (by omega)),
      layers_trim (i := i+1) (by omega) (mem_Icc.mpr (by omega))]
    simp
    ring
  unfold gapLinear
  change 4*(∑ i ∈ Icc 1 L, g i) + 4*(∑ i ∈ Ico 1 L, f i) - _ - _ = _
  rw [sum_Icc_split (by omega) g,hg,zero_add,sum_Ico_split (by omega) f]
  simp only [mul_add,hf]
  dsimp only [f,g]
  rw [show L-1+1=L by omega, layers_first L R (by omega), layers_last L R (by omega),
    layers_second (by omega : 3 ≤ L) R,layers_penultimate (by omega : 3 ≤ L) R,
    localWeight_inside e (i := 2) (mem_Icc.mpr (by omega)),
    localWeight_inside e (i := L-1) (mem_Icc.mpr (by omega))]
  cases e <;>
    simp [Ends.leftFree,Ends.rightFree,Ends.localWeight,freeLabel,endContribution,
      show 1 ≠ L by omega,show L ≠ 1 by omega] <;> ring

theorem gap_rows {e : Ends} {L : ℕ} {R : ℕ → ℤ}
    (hL : 14 ≤ L) (hR : GapData e L R) : Rows (gapSteps e L) R := by
  by_cases he : e = .whole
  · subst e
    obtain ⟨_,rfl⟩ := hR
    rw [show gapSteps .whole L = L-1 by
      simp only [gapSteps,Ends.outsideMin,add_zero]; exact max_eq_right (by omega)]
    exact ⟨1,fun _ => 1,by intro j; simp [row]⟩
  · simpa only [GapData,he,ite_false] using hR

theorem gap_ratio_whole {L : ℕ} {R : ℕ → ℤ}
    (hL : 14 ≤ L) (hR : GapData .whole L R) :
    R (L-3) = ((L : ℤ)-2)*R (L-1) := by
  obtain ⟨_,rfl⟩ := hR
  have hr := walk_baseline_ratio (L-1) (L-1) (by omega) le_rfl rfl
  rw [show L-1-2=L-3 by omega,show ((L-1 : ℕ) : ℤ)=(L : ℤ)-1 by omega] at hr
  change (walk (L-1) 0 (L-3) : ℤ) = ((L : ℤ)-2)*(walk (L-1) 0 (L-1) : ℤ)
  apply (mul_right_inj' (show (2*(L : ℤ)) ≠ 0 by omega)).mp
  linarith only [hr]

theorem gap_ratio_one {L : ℕ} {R : ℕ → ℤ}
    (hL : 14 ≤ L) (hR : Rows (gapSteps .one L) R) :
    2*R (L-3) ≤ ((L : ℤ)-1)*R (L-1) := by
  have hr := walk_comparison_linear (k := 1) (j := L-1) hR (by omega)
    (by simp [gapSteps,Ends.outsideMin])
  rw [show L-1-2=L-3 by omega,show ((L-1 : ℕ) : ℤ)=(L : ℤ)-1 by omega] at hr
  norm_num at hr
  convert hr using 1

theorem gap_ratio_bordered {e : Ends} {L : ℕ} {R : ℕ → ℤ}
    (he : e = .tight ∨ e = .inner) (hL : 14 ≤ L) (hR : Rows (gapSteps e L) R) :
    3*R (L-3) ≤ (L : ℤ)*R (L-1) := by
  have hr := walk_comparison_linear (k := 2) (j := L-1) hR (by omega)
    (by rcases he with rfl | rfl <;> simp [gapSteps,Ends.outsideMin])
  rw [show L-1-2=L-3 by omega,show ((L-1 : ℕ) : ℤ)=(L : ℤ)-1 by omega] at hr
  norm_num at hr
  convert hr using 1
  ring

theorem abs_end_free {b d x y : ℤ} (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    |endContribution true b d x y| ≤ 4*|d-b| := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [endContribution,abs_mul,abs_nonneg]

theorem abs_end_bordered {b d x y : ℤ} (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    |endContribution false b d x y| ≤ 8*max b d := by
  have h₁ := le_max_left b d
  have h₂ := le_max_right b d
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    norm_num [endContribution,abs_le] <;> omega

theorem min_pair4 (e : Ends) (i j : ℕ) :
    e.pair4 1 3 ≤ e.pair4 i j := by
  cases e <;> simp [Ends.pair4]
  split_ifs <;> decide

theorem pair4_nonneg (e : Ends) (i j : ℕ) : 0 ≤ e.pair4 i j := by
  have h : 0 ≤ e.pair4 1 3 := by cases e <;> decide
  exact h.trans (min_pair4 e i j)

theorem gap_mixed_ends (e : Ends) {L : ℕ} (hL : 14 ≤ L)
    {R : ℕ → ℤ} (hR : GapData e L R) (x y X Y : ℤ)
    (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) (hX : X=0 ∨ X=1) (hY : Y=0 ∨ Y=1) :
    |endContribution e.leftFree (R (L-1)) (R (L-3)) x y +
        endContribution e.rightFree (R (L-1)) (R (L-3)) X Y| ≤ 
      8*R (L-3) + R (L-1)*(e.pair4 1 3*((L : ℤ)-3)) := by
  let b := R (L-1)
  let d := R (L-3)
  have hrow := gap_rows hL hR
  have hb : 0 ≤ b := rows_nonneg hrow _
  have hd : 0 ≤ d := rows_nonneg hrow _
  have hfree₁ := abs_end_free (b := b) (d := d) hx hy
  have hfree₂ := abs_end_free (b := b) (d := d) hX hY
  have hborder₁ := abs_end_bordered hb hd hx hy
  have hborder₂ := abs_end_bordered hb hd hX hY
  have hA := mul_nonneg (show 0 ≤ (L : ℤ)-7 by omega) hb
  have hB := mul_nonneg (show 0 ≤ (L : ℤ)-9 by omega) hb
  have hc : 4*(|d-b|+|d-b|) ≤ 8*d + b*(6*((L : ℤ)-3)) := by
    by_cases h : b ≤ d
    · rw [abs_of_nonneg (show 0 ≤ d-b by omega)]
      nlinarith only [hb,hA]
    · rw [abs_of_neg (show d-b < 0 by omega)]
      nlinarith only [hd,hA,hb]
  have ho (hr : 2*d ≤ ((L : ℤ)-1)*b) :
      4*|d-b|+8*max b d ≤ 8*d+b*(3*((L : ℤ)-3)) := by
    by_cases h : b ≤ d
    · rw [max_eq_right h,abs_of_nonneg (show 0 ≤ d-b by omega)]
      nlinarith only [hr,hA,hb]
    · rw [max_eq_left (by omega : d ≤ b),abs_of_neg (show d-b < 0 by omega)]
      nlinarith only [hd,hA,hb]
  have ht (hr : 3*d ≤ (L : ℤ)*b) :
      8*max b d+8*max b d ≤ 8*d+b*(4*((L : ℤ)-3)) := by
    by_cases h : b ≤ d
    · rw [max_eq_right h]
      nlinarith only [hr,hB]
    · rw [max_eq_left (by omega : d ≤ b)]
      nlinarith only [hd,hA]
  cases e
  · change |endContribution true b d x y + endContribution true b d X Y| ≤ 8*d+b*(6*((L : ℤ)-3))
    exact (abs_add_le _ _).trans ((add_le_add hfree₁ hfree₂).trans (by linarith only [hc]))
  · change |endContribution true b d x y + endContribution false b d X Y| ≤ 8*d+b*(3*((L : ℤ)-3))
    exact (abs_add_le _ _).trans ((add_le_add hfree₁ hborder₂).trans (ho (gap_ratio_one hL hrow)))
  · change |endContribution false b d x y + endContribution false b d X Y| ≤ 8*d+b*(4*((L : ℤ)-3))
    exact (abs_add_le _ _).trans ((add_le_add hborder₁ hborder₂).trans
      (ht (gap_ratio_bordered (Or.inl rfl) hL hrow)))
  · change |endContribution false b d x y + endContribution false b d X Y| ≤ 8*d+b*(4*((L : ℤ)-3))
    exact (abs_add_le _ _).trans ((add_le_add hborder₁ hborder₂).trans
      (ht (gap_ratio_bordered (Or.inr rfl) hL hrow)))

def endSlope (free : Bool) : ℤ := if free then 4 else 8

theorem endContribution_difference (free : Bool) (b d x y : ℤ) :
    |endContribution free b d x y - endContribution free b d y y| =
      endSlope free * |d-b| * |x-y| := by
  have he : endContribution free b d x y - endContribution free b d y y =
      endSlope free * (d-b) * (x-y) := by
    cases free
    · simp [endContribution,endSlope]
      ring
    · simp [endContribution,endSlope]
  rw [he,abs_mul,abs_mul,abs_of_nonneg]
  cases free <;> decide

theorem gap_end_slopes (e : Ends) {L : ℕ} (hL : 14 ≤ L)
    {R : ℕ → ℤ} (hR : GapData e L R) :
    endSlope e.leftFree * |R (L-3)-R (L-1)| ≤ R (L-1)*(e.pair4 1 3*((L : ℤ)-3)) ∧
    endSlope e.rightFree * |R (L-3)-R (L-1)| ≤ R (L-1)*(e.pair4 2 L*((L : ℤ)-3)) := by
  let b := R (L-1)
  let d := R (L-3)
  have hrow := gap_rows hL hR
  have hb : 0 ≤ b := rows_nonneg hrow _
  have hd : 0 ≤ d := rows_nonneg hrow _
  have hA := mul_nonneg (show 0 ≤ (L : ℤ)-5 by omega) hb
  have hB := mul_nonneg (show 0 ≤ (L : ℤ)-3 by omega) hb
  have hc (hr : d = ((L : ℤ)-2)*b) : 4*|d-b| ≤ b*(6*((L : ℤ)-3)) := by
    have hd' : 0 ≤ d-b := by linarith only [hr,hB]
    rw [abs_of_nonneg hd']
    nlinarith only [hr,hB]
  have ho (hr : 2*d ≤ ((L : ℤ)-1)*b) : 2*|d-b| ≤ ((L : ℤ)-3)*b := by
    by_cases h : b ≤ d
    · rw [abs_of_nonneg (show 0 ≤ d-b by omega)]
      linarith only [hr]
    · rw [abs_of_neg (show d-b < 0 by omega)]
      linarith only [hd,hA]
  have ht (hr : 3*d ≤ (L : ℤ)*b) : 2*|d-b| ≤ ((L : ℤ)-3)*b := by
    apply ho
    nlinarith only [hr,hB]
  cases e
  · change 4*|d-b| ≤ b*(6*((L : ℤ)-3)) ∧ 4*|d-b| ≤ b*(6*((L : ℤ)-3))
    exact ⟨hc (gap_ratio_whole hL hR),hc (gap_ratio_whole hL hR)⟩
  · have he := ho (gap_ratio_one hL hrow)
    have hc' : Ends.one.pair4 2 L = 4 := by simp [Ends.pair4,show L≠1 by omega]
    rw [hc']
    change 4*|d-b| ≤ b*(3*((L : ℤ)-3)) ∧ 8*|d-b| ≤ b*(4*((L : ℤ)-3))
    constructor <;> nlinarith only [he,hB]
  · have he := ht (gap_ratio_bordered (Or.inl rfl) hL hrow)
    change 8*|d-b| ≤ b*(4*((L : ℤ)-3)) ∧ 8*|d-b| ≤ b*(4*((L : ℤ)-3))
    constructor <;> nlinarith only [he]
  · have he := ht (gap_ratio_bordered (Or.inr rfl) hL hrow)
    change 8*|d-b| ≤ b*(4*((L : ℤ)-3)) ∧ 8*|d-b| ≤ b*(4*((L : ℤ)-3))
    constructor <;> nlinarith only [he]

theorem gap_constant_ends (e : Ends) {L : ℕ} (hL : 14 ≤ L)
    {R : ℕ → ℤ} (hR : Rows (gapSteps e L) R) (x : ℤ) (hx : x=0 ∨ x=1) :
    |endContribution e.leftFree (R (L-1)) (R (L-3)) x x +
      endContribution e.rightFree (R (L-1)) (R (L-3)) x x| ≤ 
        (16-e.tau4)*R (L+1)*(((L : ℤ)-2)*x) := by
  rcases hx with rfl | rfl
  · simp [endContribution]
  let b := R (L-1)
  let u := R (L+1)
  have hb : 0 ≤ b := rows_nonneg hR _
  have hu : 0 ≤ u := rows_nonneg hR _
  have hcompare (k : ℕ) (hk : L+1+2*k ≤ gapSteps e L+1) :
      ((k : ℤ)+1)*b ≤ ((L : ℤ)+(k : ℤ))*u := by
    have h := walk_comparison_linear (k := k) (j := L+1) hR (by omega) hk
    rw [show L+1-2=L-1 by omega] at h
    change ((k : ℤ)+1)*b ≤ _ at h
    push_cast at h
    convert h using 1
    · congr 1; ring
  cases e
  · simp [endContribution, Ends.leftFree, Ends.rightFree, Ends.tau4]
    exact mul_nonneg (mul_nonneg (by decide) hu) (by omega)
  · have h := hcompare 0 (by simp [gapSteps,Ends.outsideMin]; omega)
    have h' := mul_nonneg (show 0 ≤ (L : ℤ)-10 by omega) hu
    simp [endContribution,Ends.leftFree,Ends.rightFree,Ends.tau4,abs_mul,abs_of_nonneg (show 0 ≤ R (L-1) from hb)]
    norm_num at h
    nlinarith only [h,h']
  · have h := hcompare 1 (by simp [gapSteps,Ends.outsideMin]; omega)
    have h' := mul_nonneg (show 0 ≤ (L : ℤ)-14 by omega) hu
    simp [endContribution,Ends.leftFree,Ends.rightFree,Ends.tau4]
    rw [show -(8 * b) + -(8*b)=-(16*b) by ring,abs_neg,abs_of_nonneg (by omega : 0 ≤ 16*b)]
    norm_num at h
    nlinarith only [h,h']
  · have h := hcompare 2 (by simp [gapSteps,Ends.outsideMin]; omega)
    have h' := mul_nonneg (show 0 ≤ (L : ℤ)-10 by omega) hu
    simp [endContribution,Ends.leftFree,Ends.rightFree,Ends.tau4]
    rw [show -(8 * b) + -(8*b)=-(16*b) by ring,abs_neg,abs_of_nonneg (by omega : 0 ≤ 16*b)]
    norm_num at h
    nlinarith only [h,h']

theorem gap_spare_pairs (e : Ends) {L : ℕ} (hL : 4 ≤ L) (z : ℕ → ℤ)
    (hm : ¬ Mixed (L-2) (fun i => z (i+1))) :
    e.pair4 1 3*((L : ℤ)-3)*|z 1-z 2| +
      e.pair4 2 L*((L : ℤ)-3)*|z L-z 2| ≤ 
      ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, e.pair4 i j*|z i-z j| := by
  let A := (Icc 3 (L-1)).image (fun j => (⟨1,j⟩ : Edge))
  let B := (Icc 2 (L-2)).image (fun i => (⟨i,L⟩ : Edge))
  let w := fun p : Edge => e.pair4 p.1 p.2*|z p.1-z p.2|
  have hsub : A ∪ B ⊆ comparisonEdges L := by
    rintro ⟨i,j⟩ hp
    simp only [A,B,mem_union,mem_image,Sigma.mk.injEq,heq_eq_eq,mem_Icc,comparisonEdges,mem_sigma] at hp ⊢
    rcases hp with ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩ <;> omega
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ ha hb
    simp only [A,B,mem_image,Sigma.mk.injEq,heq_eq_eq,mem_Icc] at ha hb
    obtain ⟨k, hk, _, _⟩ := ha
    obtain ⟨l, hl, _, _⟩ := hb
    omega
  have hleft : (∑ p ∈ A, w p) = e.pair4 1 3*((L : ℤ)-3)*|z 1-z 2| := by
    dsimp only [A]
    rw [sum_image (show Function.Injective (fun j => (⟨1,j⟩ : Edge)) from
      fun _ _ he => eq_of_heq (Sigma.mk.inj_iff.mp he).2).injOn]
    calc
      _ = ∑ _ ∈ Icc 3 (L-1), e.pair4 1 3 * |z 1-z 2| := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_Icc.mp hj
        have h := const_of_unmixed hm (i := j) (j := 2) (mem_Icc.mpr (by omega))
          (mem_Icc.mpr (by omega))
        dsimp [w]
        rw [h]
        cases e <;> simp [Ends.pair4]
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,show L-1+1-3=L-3 by omega]
        rw [Nat.cast_sub (by omega : 3 ≤ L)]
        ring
  have hright : (∑ p ∈ B, w p) = e.pair4 2 L*((L : ℤ)-3)*|z L-z 2| := by
    dsimp only [B]
    rw [sum_image (show Function.Injective (fun i => (⟨i,L⟩ : Edge)) from
      fun _ _ he => congrArg Sigma.fst he).injOn]
    calc
      _ = ∑ _ ∈ Icc 2 (L-2), e.pair4 2 L * |z L-z 2| := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_Icc.mp hi
        have h := const_of_unmixed hm (i := i) (j := 2) (mem_Icc.mpr (by omega))
          (mem_Icc.mpr (by omega))
        dsimp [w]
        rw [h,abs_sub_comm]
        cases e <;> simp [Ends.pair4,show i ≠ 1 by omega]
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,show L-2+1-2=L-3 by omega]
        rw [Nat.cast_sub (by omega : 3 ≤ L)]
        ring
  have h := sum_le_sum_of_subset_of_nonneg (f := w) hsub
    (fun p _ _ => mul_nonneg (pair4_nonneg e p.1 p.2) (abs_nonneg _))
  rw [sum_union hd,hleft,hright,comparisonEdges] at h
  dsimp only [w] at h
  rw [sum_sigma' (Icc 1 L) (fun i => Icc (i+2) L) (fun i j => e.pair4 i j*|z i-z j|)]
  exact h

theorem gap_free_budget (e : Ends) {L : ℕ} (hL : 4 ≤ L) (z : ℕ → ℤ) (u : ℤ)
    (hu : 0 ≤ u) (hz : BinaryOn L z) :
    |4*u*(freeLabel e.leftFree (z 1)+freeLabel e.rightFree (z L))| +
        (16-e.tau4)*u*(∑ i ∈ Icc 2 (L-1), z i) ≤ 
      (16-e.tau4)*u*∑ i ∈ Icc 1 L, z i := by
  have h₁ : 0 ≤ z 1 := by rcases hz 1 (mem_Icc.mpr (by omega)) with h | h <;> simp [h]
  have h₂ : 0 ≤ z L := by rcases hz L (mem_Icc.mpr (by omega)) with h | h <;> simp [h]
  have hfree (free : Bool) (x : ℤ) (hx : 0 ≤ x) :
      0 ≤ freeLabel free x ∧ freeLabel free x ≤ x := by cases free <;> simp [freeLabel,hx]
  obtain ⟨hl,hL'⟩ := hfree e.leftFree _ h₁
  obtain ⟨hr,hR'⟩ := hfree e.rightFree _ h₂
  have hc : 4 ≤ 16-e.tau4 := by cases e <;> decide
  rw [abs_of_nonneg (mul_nonneg (show 0 ≤ 4*u by omega) (add_nonneg hl hr)),
    sum_Icc_split (by omega)]
  have h := mul_le_mul_of_nonneg_left (add_le_add hL' hR') (show 0 ≤ 4*u by omega)
  have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hu) (add_nonneg h₁ h₂)
  linarith only [h,h']

set_option maxHeartbeats 1200000 in
theorem outer_ends (e : Ends) (L : ℕ) (hL : 14 ≤ L)
    (R : ℕ → ℤ) (hR : GapData e L R)
    (hm : Middle (L-2) (decide (e = .whole)) R) : GapBound e L R := by
  intro z hz
  let b := R (L-1)
  let d := R (L-3)
  let u := R (L+1)
  let c : ℤ := if decide (e = .whole) then 6 else 4
  let I := middleLinear (L-2) (fun i => z (i+1)) R
  let P := pairSum (L-2) (fun _ _ => c) (layers (L-2) R) (fun i => z (i+1))
  let Z := endContribution e.leftFree b d (z 1) (z 2) +
    endContribution e.rightFree b d (z L) (z (L-1))
  let W := ∑ i ∈ Icc 1 L, ∑ j ∈ Icc (i+2) L, e.pair4 i j*|z i-z j|
  let C := (16-e.tau4)*u
  let F := 4*u*(freeLabel e.leftFree (z 1)+freeLabel e.rightFree (z L))
  have hrow := gap_rows hL hR
  have hb : 0 ≤ b := rows_nonneg hrow _
  have hu : 0 ≤ u := rows_nonneg hrow _
  have htrim := pairSum_trim (by omega : 4 ≤ L) R z (rows_nonneg hrow) e.pair4 c
    (by intro i j hi hij hj; cases e <;> simp [c,Ends.pair4,show i ≠ 1 by omega,show j ≠ 1 by omega])
  rw [gapLinear_trim e (by omega),htrim]
  change |I + Z - F| ≤ C*(∑ i ∈ Icc 1 L, z i) + (P+b*W)
  have hallow : |F|+C*(∑ i ∈ Icc 2 (L-1), z i) ≤ C*(∑ i ∈ Icc 1 L, z i) :=
    gap_free_budget e (by omega) z u hu hz
  have htriangle : |I+Z-F| ≤ |I|+|Z|+|F| :=
    (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  suffices hcore : |I|+|Z| ≤ P+b*W+C*(∑ i ∈ Icc 2 (L-1), z i) by
    linarith only [hcore,hallow,htriangle]
  have h₁ := hz 1 (mem_Icc.mpr (by omega))
  have h₂ := hz 2 (mem_Icc.mpr (by omega))
  have h₃ := hz L (mem_Icc.mpr (by omega))
  have h₄ := hz (L-1) (mem_Icc.mpr (by omega))
  by_cases hmid : Mixed (L-2) (fun i => z (i+1))
  · have hI : |I|+8*d ≤ P := hm _ (binary_trim hz) hmid
    have hZ : |Z| ≤ 8*d+b*(e.pair4 1 3*((L : ℤ)-3)) :=
      gap_mixed_ends e hL hR _ _ _ _ h₁ h₂ h₃ h₄
    have hcut := comparison_mass (by omega : 6 ≤ L) z hz
    have hMW : e.pair4 1 3*((L : ℤ)-3) ≤ W := by
      refine (mul_le_mul_of_nonneg_left (hcut ?_) (pair4_nonneg e 1 3)).trans ?_
      · obtain ⟨i,hi,j,hj,hn⟩ := hmid
        exact ⟨i+1,mem_Icc.mpr (by have := mem_Icc.mp hi; omega),
          j+1,mem_Icc.mpr (by have := mem_Icc.mp hj; omega),hn⟩
      · dsimp only [W]
        simp only [Finset.mul_sum]
        exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (min_pair4 e i j) (abs_nonneg _)
    have hBW := mul_le_mul_of_nonneg_left hMW hb
    have hn : 0 ≤ C*(∑ i ∈ Icc 2 (L-1), z i) := by
      refine mul_nonneg (mul_nonneg ?_ hu) (sum_nonneg ?_)
      · cases e <;> decide
      · intro i hi
        rcases hz i (mem_Icc.mpr (by have := mem_Icc.mp hi; omega)) with he | he <;> simp [he]
    linarith only [hI,hZ,hBW,hn]
  · have hI : I=0 := middleLinear_unmixed hmid
    have hsame (i : ℕ) (hi : i ∈ Icc 2 (L-1)) : z i = z 2 :=
      const_of_unmixed hmid hi (mem_Icc.mpr (by omega))
    have hmidSum : ∑ i ∈ Icc 2 (L-1), z i = ((L : ℤ)-2)*z 2 := by
      calc
        _ = ∑ _ ∈ Icc 2 (L-1), z 2 := sum_congr rfl hsame
        _ = _ := by
          simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,show L-1+1-2=L-2 by omega]
          rw [Nat.cast_sub (by omega : 2 ≤ L),Nat.cast_ofNat]
    let Z₀ := endContribution e.leftFree b d (z 2) (z 2) +
      endContribution e.rightFree b d (z 2) (z 2)
    have hZ₀ : |Z₀| ≤ C*(∑ i ∈ Icc 2 (L-1), z i) := by
      rw [hmidSum]
      exact gap_constant_ends e hL hrow _ h₂
    have hZdiff : |Z-Z₀| ≤ b*W := by
      obtain ⟨hleft,hright⟩ := gap_end_slopes e hL hR
      have hsplit : Z-Z₀ =
          (endContribution e.leftFree b d (z 1) (z 2) -
            endContribution e.leftFree b d (z 2) (z 2)) +
          (endContribution e.rightFree b d (z L) (z 2) -
            endContribution e.rightFree b d (z 2) (z 2)) := by
        dsimp only [Z,Z₀]
        rw [hsame (L-1) (mem_Icc.mpr (by omega))]
        ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [endContribution_difference,endContribution_difference]
      refine (add_le_add (mul_le_mul_of_nonneg_right hleft (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hright (abs_nonneg _))).trans ?_
      have h : _ ≤ b*W := mul_le_mul_of_nonneg_left (gap_spare_pairs e (by omega) z hmid) hb
      linarith only [h]
    have hP : 0 ≤ P := by
      have hc : 0 ≤ c := by cases e <;> decide
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (show 0 ≤ c from hc) (le_min (sum_nonneg fun _ _ => rows_nonneg hrow _)
          (sum_nonneg fun _ _ => rows_nonneg hrow _))) (abs_nonneg _)
    have hZ : |Z| ≤ |Z-Z₀|+|Z₀| := by
      convert abs_add_le (Z-Z₀) Z₀ using 1
      congr 1
      ring
    rw [hI,abs_zero,zero_add]
    linarith only [hZ,hZdiff,hZ₀,hP]


end KalaiMeagher
