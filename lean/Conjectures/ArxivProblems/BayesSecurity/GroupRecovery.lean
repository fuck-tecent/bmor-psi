import Conjectures.ArxivProblems.BayesSecurity.GroupModel

/- Adapted for Goldbach from Open Math Agents PR 167944 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

namespace BidGrouping

section
open scoped BigOperators
namespace Kintali.QuotaSweep
structure State (B S E : Type*) where
  pressure : ℚ
  allocation : Record B S E → ℚ
structure Parameters (B S : Type*) where
  rate : S → ℚ
  mass : B → ℚ
  privateBuyers : Finset B
  upper : ℚ
  target : ℚ
namespace Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable (K : Book B S E)
variable [Fintype B] [Fintype S]
def segment (P : Parameters B S) (z : State B S E) (δ : ℚ) : State B S E :=
  ⟨z.pressure + δ * K.speed z.allocation, K.move z.allocation (K.through z.allocation P.rate) δ⟩
def budgetSlope (P : Parameters B S) (z : State B S E) : ℚ :=
  privateOutside P.privateBuyers (K.direction z.allocation (K.through z.allocation P.rate))
def budgetTime (P : Parameters B S) (z : State B S E) : ℚ :=
  (P.target - privateOutside P.privateBuyers z.allocation) / K.budgetSlope P z
theorem budget_affine (P : Parameters B S) (z : State B S E) (δ : ℚ) :
    privateOutside P.privateBuyers (K.segment P z δ).allocation =
      privateOutside P.privateBuyers z.allocation + δ * K.budgetSlope P z := by
  simp [segment, budgetSlope, K.privateOutside_move]
theorem crossing_time {P : Parameters B S} {z : State B S E} {δ : ℚ}
    (hδ : 0 < δ) (hstart : P.target < privateOutside P.privateBuyers z.allocation)
    (hend : privateOutside P.privateBuyers (K.segment P z δ).allocation ≤ P.target) :
    0 < K.budgetTime P z ∧ K.budgetTime P z ≤ δ ∧ K.budgetSlope P z < 0 ∧
      privateOutside P.privateBuyers (K.segment P z (K.budgetTime P z)).allocation = P.target := by
  rw [K.budget_affine] at hend ⊢
  have hs : K.budgetSlope P z < 0 := by
    by_contra! h
    linarith [mul_nonneg hδ.le h]
  refine ⟨div_pos_of_neg_of_neg (sub_neg.mpr hstart) hs, (div_le_iff_of_neg hs).mpr ?_, hs, ?_⟩
  · linarith
  · rw [budgetTime, div_mul_cancel₀ _ hs.ne]
    ring
variable [Fintype E]
def Feasible (P : Parameters B S) (z : State B S E) : Prop :=
  K.market.StableOn K.retainedRecords (quota P.rate P.mass z.pressure) z.allocation
theorem feasible_segment {P : Parameters B S} {z : State B S E} (hz : K.Feasible P z)
    (hr : ∀ s, 0 ≤ P.rate s) {δ : ℚ} (hδ : 0 ≤ δ)
    (hle : δ ≤ K.duration z.allocation P.rate z.pressure P.upper) :
    K.Feasible P (K.segment P z δ) := by
  simpa [Feasible, segment] using K.stable_segment hz hr hδ hle
/-- Existence needs only one stable budget crossing. A non-crossing event
strictly reduces the number of remaining records. -/
theorem contact_exists (P : Parameters B S) (hr : ∀ s, 0 ≤ P.rate s)
    (hm : ∀ b, 0 ≤ P.mass b) (hu : 0 < P.upper)
    (hstart : P.target < ∑ b ∈ P.privateBuyers, P.mass b)
    (hupper : ∀ z, K.Feasible P z → z.pressure = P.upper →
      privateOutside P.privateBuyers z.allocation < P.target) :
    ∃ z, K.Feasible P z ∧ 0 ≤ z.pressure ∧ privateOutside P.privateBuyers z.allocation = P.target := by
  have advance (fuel : ℕ) (z : State B S E) (hz : K.Feasible P z)
      (hn : 0 ≤ z.pressure) (ht : z.pressure < P.upper)
      (hb : P.target < privateOutside P.privateBuyers z.allocation)
      (hc : (K.remaining z.allocation).card < fuel) :
      ∃ y, K.Feasible P y ∧ 0 ≤ y.pressure ∧ privateOutside P.privateBuyers y.allocation = P.target := by
    induction fuel generalizing z with
    | zero => omega
    | succ n ih =>
      let δ := K.duration z.allocation P.rate z.pressure P.upper
      let y := K.segment P z δ
      have hw := fun b => K.worst_positive_of_flow (x := z.allocation) hr (b := b)
      have hd : 0 < δ := K.duration_pos hw ht
      have hs : 0 ≤ K.speed z.allocation := by unfold speed; split <;> decide
      have hy := K.feasible_segment hz hr hd.le le_rfl
      by_cases cross : privateOutside P.privateBuyers y.allocation ≤ P.target
      · obtain ⟨hp,hle,_,eq⟩ := K.crossing_time hd hb cross
        exact ⟨_,K.feasible_segment hz hr hp.le hle,add_nonneg hn (mul_nonneg hp.le hs),eq⟩
      · have below := lt_of_not_ge cross
        have ne : y.pressure ≠ P.upper := fun eq => (hupper y hy eq).asymm below
        obtain ⟨b,hrate,hzero⟩ := (K.upper_or_exhaustion z.allocation P.rate z.pressure P.upper).resolve_left ne
        have purchases := K.move_purchases (x := z.allocation) (K.through_nonneg hr z.allocation) hd.le
        have drop : (K.remaining y.allocation).card < (K.remaining z.allocation).card :=
          K.remaining_card_lt purchases (hw b hrate) hzero
        exact ih y hy (add_nonneg hn (mul_nonneg hd.le hs))
          (lt_of_le_of_ne (K.pressure_le_upper ht.le) ne) below (by omega)
  exact advance _ ⟨0,initial P.mass⟩ (K.initial_stable P.rate hm) le_rfl hu hstart
    (Nat.lt_succ_of_le (Finset.card_le_univ _))

end Book
end Kintali.QuotaSweep
end

-- StaticClock
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book
open Computability BigOperators ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP lenP getP idsP)
variable {A X : Type} [BitstringEncoding A] [BitstringEncoding X]
theorem catP {f g : A → List X} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a => f a ++ g a) :=
  isPolyTime_comp (g:=fun p : List X × List X => p.1++p.2) (isPolyTime_pair hf hg) isPolyTime_append
end StaticBook
end

-- Kintali.QuoteSearch.InitialSearch
section
namespace Kintali.QuoteSearch
/-- Bounded binary search on a closed interval of possible initial lengths. -/
def locate (accepts : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then lo else
      let mid := lo + (hi - lo) / 2
      if accepts mid then locate accepts fuel (mid + 1) hi
      else locate accepts fuel lo mid
def initialLength (accepts : ℕ → Bool) (quotes : ℕ) : ℕ :=
  locate accepts (quotes.log2 + 1) 0 quotes
theorem locate_eq {accepts : ℕ → Bool} {n k lo hi fuel : ℕ}
    (hCut : ∀ i < n, accepts i = true ↔ i < k)
    (hlo : lo ≤ k) (hhi : k ≤ hi) (hn : hi ≤ n) (hWidth : hi - lo < 2 ^ fuel) :
    locate accepts fuel lo hi = k := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [locate]
    simp only [pow_zero] at hWidth
    omega
  | succ t ih =>
    by_cases hStop : hi ≤ lo
    · rw [locate, ite_eq_left hStop]
      omega
    · let mid := lo + (hi - lo) / 2
      have hmn : mid < n := by dsimp [mid]; omega
      have hml : lo ≤ mid := by dsimp [mid]; omega
      have hmh : mid < hi := by dsimp [mid]; omega
      rw [pow_succ] at hWidth
      have hleft : mid - lo < 2 ^ t := by dsimp [mid]; omega
      have hright : hi - (mid + 1) < 2 ^ t := by dsimp [mid]; omega
      rw [locate, ite_eq_right hStop]
      change (if accepts mid then locate accepts t (mid + 1) hi
        else locate accepts t lo mid) = k
      cases he : accepts mid
      · have hk : k ≤ mid := by
          by_contra! hlt
          have htrue := (hCut mid hmn).mpr hlt
          simp [he] at htrue
        simp only [Bool.false_eq_true, ite_false]
        exact ih hlo hk (hmh.le.trans hn) hleft
      · have hk : mid < k := (hCut mid hmn).mp he
        simp only [ite_true]
        exact ih hk hhi hn hright
theorem initialLength_eq {accepts : ℕ → Bool} {quotes k : ℕ} (hk : k ≤ quotes)
    (hCut : ∀ i < quotes, accepts i = true ↔ i < k) :
    initialLength accepts quotes = k :=
  locate_eq hCut (Nat.zero_le k) hk (Nat.le_refl _) Nat.lt_log2_self
/-- If acceptance is initial-closed, the executable search yields its
entire initial. The search performs at most `quotes.log2 + 1` oracle
comparisons. -/
theorem initialLength_spec {accepts : ℕ → Bool} (quotes : ℕ)
    (hClosed : ∀ a b, a ≤ b → b < quotes → accepts b = true → accepts a = true) :
    initialLength accepts quotes ≤ quotes ∧
      ∀ i < quotes, accepts i = true ↔ i < initialLength accepts quotes := by
  let existsStop : ∃ i, quotes ≤ i ∨ accepts i = false := ⟨quotes, Or.inl (Nat.le_refl _)⟩
  let k := Nat.find existsStop
  have hk : k ≤ quotes := Nat.find_min' existsStop (Or.inl (Nat.le_refl _))
  have hCut (i : ℕ) (hi : i < quotes) : accepts i = true ↔ i < k := by
    constructor
    · intro ht
      by_contra! hki
      have hfalse : accepts k = false :=
        (Nat.find_spec existsStop).resolve_left (by omega)
      have htrue := hClosed k i hki hi ht
      simp [hfalse] at htrue
    · intro hlt
      have hno := Nat.find_min existsStop hlt
      cases he : accepts i
      · exact (hno (Or.inr he)).elim
      · rfl
  rw [initialLength_eq hk hCut]
  exact ⟨hk, hCut⟩
end Kintali.QuoteSearch
end

-- QuoteInterval
section
namespace QuoteInterval
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP)
variable {A : Type} [BitstringEncoding A]
abbrev Bounds := ℕ × ℕ
def middle (s : Bounds) := s.1+(s.2-s.1)/2
def advance (accept : ℕ → Bool) (s : Bounds) : Bounds :=
  if s.1 < s.2 then
    if accept (middle s) then (middle s+1,s.2) else (s.1,middle s)
  else s
def search (accept : ℕ → Bool) (n : ℕ) :=
  ((List.replicate (PinWalk.bits n+1) true).foldl (fun s _ => advance accept s) (0,n)).1
theorem horizon (n : ℕ) : n<2^(PinWalk.bits n+1) := by
  have h : n<2^(PinWalk.bits n) := by
    simpa [PinWalk.bits,bitEncode_nat_eq,ofBitsLE_encodeNat] using ofBitsLE_lt_two_pow (encodeNat n)
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
theorem search_spec (a : ℕ → Bool) (n : ℕ)
    (closed : ∀ i j, i ≤ j → j<n → a j=true → a i=true) :
    search a n ≤ n ∧ ∀ j<n, a j=true ↔ j<search a n := by
  obtain ⟨le,cut⟩ := Kintali.QuoteSearch.initialLength_spec n closed
  let k := Kintali.QuoteSearch.initialLength a n
  have run (ts : List Bool) (lo hi : ℕ) (l : lo ≤ k) (h : k ≤ hi) (b : hi ≤ n)
      (w : hi-lo < 2^ts.length) :
      (ts.foldl (fun s _ => advance a s) (lo,hi)).1 = k := by
    induction ts generalizing lo hi with
    | nil => simp only [List.foldl_nil,List.length_nil,pow_zero] at *; omega
    | cons t ts ih =>
      simp only [List.length_cons,pow_succ] at w
      rw [List.foldl_cons]
      by_cases diff : lo<hi
      · have jm : middle (lo,hi)<hi := by unfold middle; dsimp; omega
        have jl : lo ≤ middle (lo,hi) := Nat.le_add_right _ _
        have truth : a (middle (lo,hi))=true ↔ middle (lo,hi)<k := cut _ (jm.trans_le b)
        cases eqn : a (middle (lo,hi)) with
        | false =>
          have bound : k ≤ middle (lo,hi) := by by_contra! bad; simp [eqn] at truth; omega
          simp only [advance,diff,ite_true,eqn,Bool.false_eq_true,ite_false]
          exact ih _ _ l bound (jm.le.trans b) (by unfold middle; dsimp; omega)
        | true =>
          have bound := truth.mp eqn
          simp only [advance,diff,ite_true,eqn]
          exact ih _ _ bound h b (by unfold middle; dsimp; omega)
      · simp only [advance,diff,ite_false]
        exact ih _ _ l h b (by have pos : 0<2^ts.length := Nat.two_pow_pos _; omega)
  have eqn : search a n=k := by apply run _ _ _ (Nat.zero_le _) le le_rfl; simpa using horizon n
  rw [eqn]
  exact ⟨le,cut⟩
theorem within (a : ℕ → Bool) (ts : List Bool) (n : ℕ) (s : Bounds) (h : s.1 ≤ s.2 ∧ s.2 ≤ n) :
    let v := ts.foldl (fun u _ => advance a u) s
    v.1 ≤ v.2 ∧ v.2 ≤ n := by
  induction ts generalizing s with
  | nil => exact h
  | cons t ts ih =>
    apply ih
    rcases s with ⟨l,r⟩
    by_cases hr : l < r
    · change (advance a (l,r)).1 ≤ (advance a (l,r)).2 ∧ (advance a (l,r)).2 ≤ n
      by_cases ht : a (l + (r-l)/2) = true
      · simpa only [advance,hr,ite_true,ht, middle] using
          (show l+(r-l)/2+1 ≤ r ∧ r ≤ n by omega)
      · simpa only [advance,hr,ite_true,ht,Bool.false_eq_true,ite_false,middle] using
          (show l ≤ l+(r-l)/2 ∧ l+(r-l)/2 ≤ n by omega)
    · simpa only [advance,hr,ite_false] using h
theorem searchP {a : A × ℕ → Bool} (ha : IsPolyTime a)
    {n : A → ℕ} (hn : IsPolyTime n) : IsPolyTime (fun x => search (fun i => a (x,i)) (n x)) := by
  let I : Type := A × ℕ
  let arg := isPolyTime_fst (α:=I × Bounds) (β:=Bool)
  have s := sndP arg
  have l := fstP s
  have u := sndP s
  have add {B : Type} [BitstringEncoding B] {f g : B → ℕ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun x => f x+g x) := combineP hf hg isPolyTime_addNat
  have mid := add l (combineP (combineP u l isPolyTime_subNat) (isPolyTime_const 2) isPolyTime_divNat)
  have test := combineP (fstP (fstP arg)) mid ha
  have alive := BoundedMachine.notP (combineP u l isPolyTime_leNat)
  let f (v : (I × Bounds) × Bool) := advance (fun i => a (v.1.1.1,i)) v.1.2
  have fc : IsPolyTime f := by
    convert isPolyTime_ite alive (isPolyTime_ite test (isPolyTime_pair (add mid (isPolyTime_const 1)) u) (isPolyTime_pair l mid)) s using 1
    funext v
    dsimp [f,advance,middle]
    by_cases h : v.1.2.1 < v.1.2.2 <;> simp [h,not_le]; rfl
  have init := isPolyTime_pair (isPolyTime_const (α:=I) 0) isPolyTime_snd
  have fold := isPolyTime_foldlCtx init fc (Polynomial.C 4*Polynomial.X+1) (by
    intro v ts more
    let res := ts.foldl (fun s _ => advance (fun i => a (v.1,i)) s) (0,v.2)
    have bounds := within (fun i => a (v.1,i)) ts v.2 (0,v.2) ⟨Nat.zero_le _,le_rfl⟩
    have lsize : PinWalk.bits res.1 ≤ PinWalk.bits v.2 := encodeNat_length_mono (bounds.1.trans bounds.2)
    have usize : PinWalk.bits res.2 ≤ PinWalk.bits v.2 := encodeNat_length_mono bounds.2
    change PinWalk.bits (res.1,res.2)  ≤  _
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_one]
    change PinWalk.bits (res.1,res.2) ≤ 4*PinWalk.bits ((v.1,v.2),ts++more)+1
    simp only [PinWalk.pair_bits]
    omega)
  have clock := isPolyTime_comp hn isPolyTime_unaryBitLenSucc
  exact fstP (combineP (isPolyTime_pair isPolyTime_id hn) clock fold)
def interval (buyer site : ℕ → Bool) (n : ℕ) : Bounds :=
  let high := search buyer n
  (min (search (fun z => !(site z)) n) high, high)
theorem interval_spec (buyer site : ℕ → Bool) (n : ℕ)
    (down : ∀ a b, a ≤ b → b<n → buyer b=true → buyer a=true)
    (suffix : ∀ a b, a ≤ b → b<n → site a=true → site b=true) :
    let w := interval buyer site n
    w.1 ≤ w.2 ∧ w.2 ≤ n ∧ ∀ z<n, (w.1 ≤ z ∧ z<w.2) ↔ buyer z=true ∧ site z=true := by
  have neg : ∀ a b, a ≤ b → b<n → (!(site b))=true → (!(site a))=true := by
    intro a b hab hb h
    cases e : site a with
    | false => rfl
    | true => simp [suffix a b hab hb e] at h
  obtain ⟨high,cut⟩ := search_spec buyer n down
  obtain ⟨_,low⟩ := search_spec (fun z => !(site z)) n neg
  refine ⟨Nat.min_le_right _ _,high,?_⟩
  intro z hz
  have s : site z=true ↔ search (fun z => !(site z)) n ≤ z := by
    have h := low z hz
    cases e : site z <;> simp [e] at h ⊢ <;> omega
  change (min _ _ ≤ z ∧ z < search buyer n) ↔ _
  rw [cut z hz,s]
  omega
theorem intervalP {buyer site : A × ℕ → Bool} {n : A → ℕ}
    (hb : IsPolyTime buyer) (hs : IsPolyTime site) (hn : IsPolyTime n) :
    IsPolyTime (fun x => interval (fun z => buyer (x,z)) (fun z => site (x,z)) (n x)) := by
  have hi := searchP hb hn
  have lo := searchP (BoundedMachine.notP hs) hn
  have cmp := combineP lo hi isPolyTime_leNat
  convert isPolyTime_pair (isPolyTime_ite cmp lo hi) hi using 1
  funext x
  simp [interval,Nat.min_def]
end QuoteInterval
end

-- Kintali.Equilibrium
section
open scoped BigOperators
namespace Kintali
/-- Attacker costs are negatives of the payoffs. Only the defender's
gain from covering an attacked target enters her best-response condition. -/
structure Game (AttackType Target : Type*) where
  resources : ℕ
  prior : AttackType → ℚ
  intercept : AttackType → Target → ℚ
  slope : AttackType → Target → ℚ
  gain : Target → ℚ
namespace Game
variable {AttackType Target : Type*} [Fintype AttackType] [Fintype Target]
variable (g : Game AttackType Target)
def cost (i : AttackType) (j : Target) (x : ℚ) : ℚ :=
  g.intercept i j + g.slope i j * x
def pressure (joint : AttackType → Target → ℚ) (j : Target) : ℚ :=
  (∑ i, joint i j) * g.gain j
/-- The compact equilibrium predicate. Shape and length are built into
the finite index types. -/
structure IsBayesNash (x : Target → ℚ) (q : AttackType → Target → ℚ) : Prop where
  coverage_sum : (∑ j, x j) = g.resources
  coverage_bounds : ∀ j, 0 ≤ x j ∧ x j ≤ 1
  distribution : ∀ i, (∑ j, q i j) = 1 ∧ ∀ j, 0 ≤ q i j
  attacker : ∀ i j s, 0 < q i j → g.cost i j (x j) ≤ g.cost i s (x s)
  defender : ∀ j s, 0 < x j → x s < 1 →
    g.pressure (fun i t => g.prior i * q i t) s ≤
      g.pressure (fun i t => g.prior i * q i t) j
variable [DecidableEq Target]
end Game
end Kintali
end

-- Kintali.ExactRecovery.Grid
section
open scoped BigOperators
namespace Kintali.ExactRecovery
abbrev Quote (G : ℕ) := Fin (G + 1)
def price {G : ℕ} (z : Quote G) : ℚ := (z.val : ℚ) / G
def cap (G : ℕ) : Quote G := Fin.last G
theorem cap_price {G : ℕ} (hG : 0 < G) : price (cap G) = 1 := by
  simpa [price, cap] using div_self (by exact_mod_cast hG.ne' : (G : ℚ) ≠ 0)
/-- The minimum with G makes the function total, including at x=1. -/
def nextQuote (G : ℕ) (x : ℚ) : Quote G :=
  ⟨min G (⌊(G : ℚ) * x⌋₊ + 1), by omega⟩
theorem nextQuote_bounds {G : ℕ} (hG : 0 < G) {x : ℚ} (hx : 0 ≤ x) (hlt : x < 1) :
    x < price (nextQuote G x) ∧ price (nextQuote G x) ≤ x + 1 / G := by
  have gp : (0 : ℚ) < G := by exact_mod_cast hG
  have nn := mul_nonneg gp.le hx
  have floorBound : ⌊(G : ℚ) * x⌋₊ < G := (Nat.floor_lt nn).mpr
    (by simpa using mul_lt_mul_of_pos_left hlt gp)
  change x < ((min G (⌊(G : ℚ) * x⌋₊ + 1) : ℕ) : ℚ) / G ∧
    ((min G (⌊(G : ℚ) * x⌋₊ + 1) : ℕ) : ℚ) / G ≤ x + 1 / G
  rw [min_eq_right (by omega), Nat.cast_add, Nat.cast_one, lt_div_iff₀ gp, div_le_iff₀ gp, add_mul, div_mul_cancel₀ _ gp.ne']
  constructor
  · simpa only [mul_comm] using Nat.lt_floor_add_one ((G : ℚ) * x)
  · linarith [Nat.floor_le nn, mul_comm (G : ℚ) x]
theorem gap_mass {G : ℕ} (hG : 0 < G) (σ : ℚ) : (∑ _ : Fin G, σ / G) = σ := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.ne_of_gt hG]
theorem mass_above_price {G : ℕ} (hG : 0 < G) (σ : ℚ) (z : Quote G) :
    (∑ k : Fin G, if z.val ≤ k.val then σ / G else 0) = σ * (1 - price z) := by
  classical
  have count : (Finset.univ.filter (fun k : Fin G => z.val ≤ k.val)).card = G - z.val := by
    by_cases hz : z.val < G
    · let a : Fin G := ⟨z.val,hz⟩
      have eq : Finset.univ.filter (fun k : Fin G => z.val ≤ k.val) = Finset.Ici a := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
        rfl
      rw [eq, Fin.card_Ici]
    · have high : ∀ k : Fin G, ¬z.val ≤ k.val := fun k h => hz (h.trans_lt k.isLt)
      simp [high, Nat.sub_eq_zero_of_le (by omega : G ≤ z.val)]
  rw [← Finset.sum_filter, Finset.sum_const, count, nsmul_eq_mul, Nat.cast_sub (by omega : z.val ≤ G)]
  unfold price
  field_simp [Nat.ne_of_gt hG]
variable {I J : Type*} [Fintype I] [Fintype J]
def maxGain (g : Game I J) : ℚ :=
  (insert 0 (Finset.univ.image g.gain)).max' (Finset.insert_nonempty ..)
end Kintali.ExactRecovery
end

-- Kintali.ExactRecovery.Holdings
section
open scoped BigOperators
namespace Kintali.ExactRecovery
structure Holdings (I J : Type*) (G : ℕ) where
  real : I → J → Quote G → ℚ
  outside : I → ℚ
  privateBuy : J → Fin G → ℚ
  vacancy : J → ℚ
namespace Holdings
variable {I J : Type*} {G : ℕ}
def privateTotal (a : Holdings I J G) (j : J) : ℚ := ∑ k, a.privateBuy j k
def physical (a : Holdings I J G) (g : Game I J) (σ : ℚ) (j : J) : ℚ :=
  if 0 < g.gain j then 1 - a.privateTotal j / σ else 0
/-- The site's strictly worse holdings for its private bid in gap k. -/
def privateBlock (a : Holdings I J G) (σ : ℚ) (j : J) (k : Fin G) : Prop :=
  a.privateBuy j k < σ / G ∧
    (0 < a.vacancy j ∨ (∃ i z, z.val ≤ k.val ∧ 0 < a.real i j z) ∨
      (∃ h, h.val < k.val ∧ 0 < a.privateBuy j h))
/-- A sufficient reason for a site to accept a real quote, independent of
buyer tie ranks at that quote. -/
def siteAccepts (a : Holdings I J G) (j : J) (z : Quote G) : Prop :=
  0 < a.vacancy j ∨ ∃ k, k.val < z.val ∧ 0 < a.privateBuy j k
def quoteCost (g : Game I J) (i : I) (j : J) (z : Quote G) : ℚ := g.cost i j (price z)
/-- The endpoint used to price the outside record. -/
def endpoint (g : Game I J) (j : J) : ℚ := if 0 < g.gain j then 1 else 0
def outsideCost (g : Game I J) (redirect : I → J) (i : I) : ℚ :=
  g.cost i (redirect i) (endpoint g (redirect i))
def Eligible (g : Game I J) (redirect : I → J) (i : I) (j : J) (z : Quote G) : Prop :=
  0 < g.gain j ∧ quoteCost g i j z ≤ outsideCost g redirect i
/-- Either the real buyer has outside balance, which ranks last even on a
cost tie, or the buyer holds a strictly dearer real quote. -/
def buyerAccepts (a : Holdings I J G) (g : Game I J) (i : I) (j : J) (z : Quote G) : Prop :=
  0 < a.outside i ∨ ∃ k w, 0 < a.real i k w ∧ quoteCost g i j z < quoteCost g i k w
/-- This blocking configuration suffices for the cost comparisons. Full
ordinal stability also excludes improvements relying on same-cost tie ranks. -/
def costBlock (a : Holdings I J G) (g : Game I J) (i : I) (j : J) (z : Quote G) : Prop :=
  a.buyerAccepts g i j z ∧ a.siteAccepts j z
variable [Fintype I] [Fintype J]
def realTotal (a : Holdings I J G) (j : J) : ℚ := ∑ i, ∑ z, a.real i j z
/-- Balances and retained private stability at contact. An expanded stable
allocation supplies these facts even when optional real bids were omitted. -/
structure Contact (a : Holdings I J G) (g : Game I J) (redirect : I → J) (σ t : ℚ) : Prop where
  grid_pos : 0 < G
  sigma_pos : 0 < σ
  pressure_nonneg : 0 ≤ t
  real_nonneg : ∀ i j z, 0 ≤ a.real i j z
  outside_nonneg : ∀ i, 0 ≤ a.outside i
  private_bounds : ∀ j k, 0 ≤ a.privateBuy j k ∧ a.privateBuy j k ≤ σ / G
  vacancy_nonneg : ∀ j, 0 ≤ a.vacancy j
  buyer_balance : ∀ i, (∑ j, ∑ z, a.real i j z) + a.outside i = g.prior i
  site_balance : ∀ j, 0 < g.gain j →
    a.realTotal j + a.privateTotal j + a.vacancy j = t / g.gain j
  eligible_purchase : ∀ i j z, 0 < a.real i j z → Eligible g redirect i j z
  outside_min : ∀ i j, outsideCost g redirect i ≤ g.cost i j (endpoint g j)
  private_stable : ∀ j, 0 < g.gain j → ∀ k, ¬a.privateBlock σ j k
  budget : (∑ j, a.physical g σ j) = g.resources
variable {a : Holdings I J G} {g : Game I J} {redirect : I → J} {σ t : ℚ}
variable (h : a.Contact g redirect σ t)
include h
theorem privateTotal_bounds (j : J) : 0 ≤ a.privateTotal j ∧ a.privateTotal j ≤ σ := by
  refine ⟨Finset.sum_nonneg (fun k _ => (h.private_bounds j k).1), ?_⟩
  exact (Finset.sum_le_sum (fun k _ => (h.private_bounds j k).2)).trans_eq
    (gap_mass h.grid_pos σ)
theorem physical_bounds (j : J) : 0 ≤ a.physical g σ j ∧ a.physical g σ j ≤ 1 := by
  by_cases site : 0 < g.gain j
  · obtain ⟨lo,hi⟩ := privateTotal_bounds h j
    have upper : a.privateTotal j / σ ≤ 1 := (div_le_one h.sigma_pos).mpr hi
    have lower := div_nonneg lo h.sigma_pos.le
    simp only [physical, ite_eq_left site]
    constructor <;> linarith
  · simp [physical, site]
theorem physical_mul {j : J} (site : 0 < g.gain j) :
    a.physical g σ j * σ = σ - a.privateTotal j := by
  simp [physical, site, sub_mul, h.sigma_pos.ne']
theorem private_fill_of_worse {j : J} (site : 0 < g.gain j) (k : Fin G)
    (worse : 0 < a.vacancy j ∨ (∃ i z, z.val ≤ k.val ∧ 0 < a.real i j z) ∨
      (∃ u, u.val < k.val ∧ 0 < a.privateBuy j u)) : a.privateBuy j k = σ / G :=
  le_antisymm (h.private_bounds j k).2 (le_of_not_gt fun unfilled => h.private_stable j site k ⟨unfilled,worse⟩)
/-- The elementary private purchases fill from the top rank down. -/
theorem higher_gap_filled {j : J} (site : 0 < g.gain j) {k u : Fin G}
    (higher : u.val < k.val) (lowerPurchase : 0 < a.privateBuy j u) :
    a.privateBuy j k = σ / G :=
  private_fill_of_worse h site k (Or.inr (Or.inr ⟨u,higher,lowerPurchase⟩))
theorem purchased_quote_ge {i : I} {j : J} {z : Quote G} (purchase : 0 < a.real i j z) :
    a.physical g σ j ≤ price z := by
  have site := (h.eligible_purchase i j z purchase).1
  have mass : σ * (1 - price z) ≤ a.privateTotal j := by
    rw [← mass_above_price h.grid_pos]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with above
    · exact (private_fill_of_worse h site k (Or.inr (Or.inl ⟨i,z,above,purchase⟩))).ge
    · exact (h.private_bounds j k).1
  apply (mul_le_mul_iff_left₀ h.sigma_pos).mp
  rw [physical_mul h site]
  linarith [mul_sub σ 1 (price z), mul_comm σ (price z)]
theorem siteAccepts_of_above {j : J} (site : 0 < g.gain j) {z : Quote G}
    (above : a.physical g σ j < price z) : a.siteAccepts j z := by
  apply Or.inr
  by_contra! none
  have mass : a.privateTotal j ≤ σ * (1 - price z) := by
    rw [← mass_above_price h.grid_pos]
    apply Finset.sum_le_sum
    intro k _
    split_ifs with le
    · exact (h.private_bounds j k).2
    · exact none k (lt_of_not_ge le)
  have ht := mul_lt_mul_of_pos_right above h.sigma_pos
  rw [physical_mul h site] at ht
  linarith [mul_sub σ 1 (price z), mul_comm σ (price z)]
theorem vacancy_implies_zero {j : J} (vac : 0 < a.vacancy j) : a.physical g σ j = 0 := by
  by_cases site : 0 < g.gain j
  · have fill (k : Fin G) := private_fill_of_worse h site k (Or.inl vac)
    have total : a.privateTotal j = σ := by simpa [privateTotal, fill] using gap_mass h.grid_pos σ
    simp [physical, site, total, h.sigma_pos.ne']
  · simp [physical, site]
end Holdings
end Kintali.ExactRecovery
end

-- Kintali.ExactRecovery.Contact
section
open scoped BigOperators
namespace Kintali.ExactRecovery.Holdings
variable {I J : Type*} {G : ℕ}
def NextClear (a : Holdings I J G) (g : Game I J) (redirect : I → J) (σ : ℚ) : Prop :=
  ∀ i j, a.physical g σ j < 1 →
    let z := nextQuote G (a.physical g σ j)
    Eligible g redirect i j z → ¬a.costBlock g i j z
def CapClear (a : Holdings I J G) (g : Game I J) (redirect : I → J) : Prop :=
  ∀ i j, Eligible g redirect i j (cap G) → ¬a.costBlock g i j (cap G)
def HeldCost (a : Holdings I J G) (g : Game I J) (redirect : I → J) (i : I) (c : ℚ) : Prop :=
  (0 < a.outside i ∧ c = outsideCost g redirect i) ∨
    ∃ j z, 0 < a.real i j z ∧ c = quoteCost g i j z
variable [Fintype I] [Fintype J] {a : Holdings I J G} {g : Game I J} {redirect : I → J}
variable {σ t η : ℚ} (h : a.Contact g redirect σ t)
include h in
theorem held_le_outside {i : I} {c : ℚ} (held : a.HeldCost g redirect i c) :
    c ≤ outsideCost g redirect i := by
  obtain ⟨_,rfl⟩ | ⟨j,z,hp,rfl⟩ := held
  · rfl
  · exact (h.eligible_purchase i j z hp).2
include h in
/-- A held record costs at most η more than the physical cost at *every*
target, whether the next quote is eligible, pruned, or unnecessary. -/
theorem held_le_target (clear : a.NextClear g redirect σ) (ηnonneg : 0 ≤ η)
    (slope : ∀ i j, 0 ≤ g.slope i j) (step : ∀ i j, 0 < g.gain j → g.slope i j / G ≤ η)
    {i : I} {c : ℚ} (held : a.HeldCost g redirect i c) (j : J) :
    c ≤ g.cost i j (a.physical g σ j) + η := by
  have outside := held_le_outside h held
  have minCost := h.outside_min i j
  by_cases site : 0 < g.gain j
  · by_cases below : a.physical g σ j < 1
    · let z := nextQuote G (a.physical g σ j)
      obtain ⟨higher, close⟩ := nextQuote_bounds h.grid_pos (physical_bounds h j).1 below
      have atQuote : c ≤ quoteCost g i j z := by
        by_cases eligible : Eligible g redirect i j z
        · by_contra! dearer
          apply clear i j below eligible
          refine ⟨?_, siteAccepts_of_above h site higher⟩
          obtain ⟨out,_⟩ | ⟨k,w,purchased,rfl⟩ := held
          · exact Or.inl out
          · exact Or.inr ⟨k,w,purchased,dearer⟩
        · have pruned : outsideCost g redirect i < quoteCost g i j z :=
            lt_of_not_ge (fun le => eligible ⟨site,le⟩)
          exact outside.trans pruned.le
      apply atQuote.trans
      have inc := mul_le_mul_of_nonneg_left close (slope i j)
      change g.intercept i j + g.slope i j * price z ≤
        g.intercept i j + g.slope i j * a.physical g σ j + η
      change g.slope i j * price z ≤ _ at inc
      rw [mul_add, mul_one_div] at inc
      linarith [step i j site]
    · have full := le_antisymm (physical_bounds h j).2 (le_of_not_gt below)
      rw [full]
      simp only [endpoint, ite_eq_left site] at minCost
      linarith
  · simp only [physical, endpoint, ite_eq_right site] at minCost ⊢
    linarith
include h in
/-- Outside mass redirected into a positive-gain site goes only to a fully
covered site. The buyer prefers the eligible cap even at equal cost. -/
theorem outside_endpoint (clear : a.CapClear g redirect) {i : I} (out : 0 < a.outside i) :
    a.physical g σ (redirect i) = endpoint g (redirect i) := by
  let j := redirect i
  by_cases site : 0 < g.gain j
  · have value : price (cap G) = 1 := cap_price h.grid_pos
    have eligible : Eligible g redirect i j (cap G) := by
      refine ⟨site,?_⟩
      simp [quoteCost, outsideCost, endpoint, j, site, value]
    have full : a.physical g σ j = 1 := by
      apply le_antisymm (physical_bounds h j).2
      by_contra! below
      exact clear i j eligible ⟨Or.inl out, siteAccepts_of_above h site (value ▸ below)⟩
    change a.physical g σ j = endpoint g j
    simpa [endpoint, site] using full
  · change a.physical g σ j = endpoint g j
    simp [physical, endpoint, site]
variable [DecidableEq J]
/-- Outside balance is assigned to its endpoint-cost minimizer. -/
def joint (a : Holdings I J G) (redirect : I → J) (i : I) (j : J) : ℚ :=
  (∑ z, a.real i j z) + if redirect i = j then a.outside i else 0
def redirected (a : Holdings I J G) (redirect : I → J) (j : J) : ℚ :=
  ∑ i, if redirect i = j then a.outside i else 0
include h in
theorem joint_nonneg (i : I) (j : J) : 0 ≤ a.joint redirect i j := by
  apply add_nonneg (Finset.sum_nonneg (fun z _ => h.real_nonneg i j z))
  split_ifs <;> first | exact h.outside_nonneg i | exact le_rfl
include h in
theorem joint_sum (i : I) : (∑ j, a.joint redirect i j) = g.prior i := by
  have single : (∑ j, if redirect i = j then a.outside i else 0) = a.outside i := by
    rw [Finset.sum_eq_single (redirect i)]
    · simp
    · intro j _ ne; simp [Ne.symm ne]
    · simp
  simpa only [joint, Finset.sum_add_distrib, single] using h.buyer_balance i
include h in
theorem positive_joint_marked (next : a.NextClear g redirect σ) (caps : a.CapClear g redirect)
    (ηnonneg : 0 ≤ η) (slope : ∀ i j, 0 ≤ g.slope i j)
    (step : ∀ i j, 0 < g.gain j → g.slope i j / G ≤ η) {i : I} {j : J}
    (flow : 0 < a.joint redirect i j) (k : J) :
    g.cost i j (a.physical g σ j) ≤ g.cost i k (a.physical g σ k) + η := by
  by_cases bought : ∃ z, 0 < a.real i j z
  · obtain ⟨z,hz⟩ := bought
    have held : a.HeldCost g redirect i (quoteCost g i j z) := Or.inr ⟨j,z,hz,rfl⟩
    apply le_trans _ (held_le_target h next ηnonneg slope step held k)
    exact add_le_add_right (mul_le_mul_of_nonneg_left (purchased_quote_ge h hz) (slope i j)) _
  · have zero (z : Quote G) : a.real i j z = 0 :=
      le_antisymm (le_of_not_gt (fun pos => bought ⟨z,pos⟩)) (h.real_nonneg i j z)
    by_cases target : redirect i = j
    · subst j
      have out : 0 < a.outside i := by simpa [joint, zero] using flow
      have held : a.HeldCost g redirect i (outsideCost g redirect i) := Or.inl ⟨out,rfl⟩
      rw [outside_endpoint h caps out]
      exact held_le_target h next ηnonneg slope step held k
    · simp [joint, zero, target] at flow
omit [Fintype J] in
theorem pressure_split (j : J) :
    g.pressure (a.joint redirect) j = (a.realTotal j + a.redirected redirect j) * g.gain j := by
  simp [Game.pressure, joint, realTotal, redirected, Finset.sum_add_distrib]
include h in
theorem pressure_at_most (caps : a.CapClear g redirect) (gain : ∀ j, 0 ≤ g.gain j)
    {j : J} (below : a.physical g σ j < 1) : g.pressure (a.joint redirect) j ≤ t := by
  by_cases site : 0 < g.gain j
  · have noRedirect : a.redirected redirect j = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with target
      · apply le_antisymm _ (h.outside_nonneg i)
        by_contra! out
        have full := outside_endpoint h caps out
        rw [target] at full
        simp [endpoint, site] at full
        exact below.ne full
      · rfl
    rw [pressure_split, noRedirect, add_zero]
    have balance := (eq_div_iff site.ne').mp (h.site_balance j site)
    have extra : 0 ≤ (a.privateTotal j + a.vacancy j) * g.gain j :=
      mul_nonneg (add_nonneg (privateTotal_bounds h j).1 (h.vacancy_nonneg j)) site.le
    linarith only [balance, extra]
  · have zero := le_antisymm (le_of_not_gt site) (gain j)
    simpa [Game.pressure, zero] using h.pressure_nonneg
include h in
theorem pressure_at_least (smallPrivate : ∀ j, g.gain j * σ ≤ η) {j : J}
    (positive : 0 < a.physical g σ j) : t ≤ g.pressure (a.joint redirect) j + η := by
  have site : 0 < g.gain j := by
    by_contra! nonpos
    simp [physical, not_lt.mpr nonpos] at positive
  have noVac : a.vacancy j = 0 := le_antisymm
    (le_of_not_gt (fun vac => positive.ne' (vacancy_implies_zero h vac))) (h.vacancy_nonneg j)
  have balance := (eq_div_iff site.ne').mp (h.site_balance j site)
  rw [noVac, add_zero, add_mul] at balance
  have redirectedNonneg : 0 ≤ a.redirected redirect j := Finset.sum_nonneg
    (fun i _ => by split_ifs <;> first | exact h.outside_nonneg i | exact le_rfl)
  have small := (mul_le_mul_of_nonneg_right (privateTotal_bounds h j).2 site.le).trans
    ((mul_comm σ (g.gain j)).le.trans (smallPrivate j))
  rw [pressure_split, add_mul]
  linarith [mul_nonneg redirectedNonneg site.le]
end Kintali.ExactRecovery.Holdings
end

-- Kintali.ExactRecovery.Book
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Expanded
abbrev Buyer (I J : Type*) (G : ℕ) := I ⊕ (J × Fin G)
abbrev Bid (I J : Type*) (G : ℕ) := (I × (J × Quote G)) ⊕ (J × Fin G)
abbrev V (I J : Type*) (G : ℕ) := Vertex (Buyer I J G) J
abbrev R (I J : Type*) (G : ℕ) := Record (Buyer I J G) J (Bid I J G)
variable {I J : Type*} {G : ℕ}
def buyer : Bid I J G → Buyer I J G
  | .inl (i,_) => .inl i
  | .inr jk => .inr jk
def site : Bid I J G → J
  | .inl (_,j,_) => j
  | .inr (j,_) => j
abbrev realBid (i : I) (j : J) (z : Quote G) : Bid I J G := .inl (i,j,z)
abbrev privateBid (j : J) (k : Fin G) : Bid I J G := .inr (j,k)
variable [DecidableEq I] [DecidableEq J]
def ends : R I J G → Finset (V I J G)
  | .inl e => {.inl (buyer e), .inr (site e)}
  | .inr v => {v}
/-- Smaller values are preferred. At the site a real quote z has level
−2z and private bid k has level −(2k+1); slack has primary key ⊤. -/
def primary (g : Game I J) (v : V I J G) : R I J G → WithTop ℚ
  | .inr _ => ⊤
  | .inl (.inl (i,j,z)) => match v with
    | .inl _ => ↑(Holdings.quoteCost g i j z)
    | .inr _ => ↑(-(2 * (z.val : ℚ)))
  | .inl (.inr (_,k)) => match v with
    | .inl _ => ↑(0 : ℚ)
    | .inr _ => ↑(-(2 * (k.val : ℚ) + 1))
/-- At equal real costs, buyers use site index and quote. At equal real
quotes sites use buyer index. The final record code only orders nonincident
records or resolves equal keys when arbitrary index maps are supplied. -/
def tie (indexI : I → ℕ) (indexJ : J → ℕ) (v : V I J G) : R I J G → ℕ × ℕ
  | .inl (.inl (i,j,z)) => match v with
    | .inl _ => (indexJ j, z.val)
    | .inr _ => (indexI i, 0)
  | _ => (0,0)
abbrev Key := WithTop ℚ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ))
variable [Encodable I] [Encodable J]
def key (g : Game I J) (indexI : I → ℕ) (indexJ : J → ℕ) (v : V I J G) (e : R I J G) : Key :=
  toLex (primary g v e, toLex ((tie indexI indexJ v e).1,
    toLex ((tie indexI indexJ v e).2, Encodable.encode e)))
variable [Fintype I] [Fintype J]
/-- An ordinal realized by counting the records with smaller keys. -/
def ordinalRank {T K : Type*} [Fintype T] [LinearOrder K] (f : T → K) (e : T) : ℕ :=
  (Finset.univ.filter (fun a => f a < f e)).card
theorem ordinalRank_strict {T K : Type*} [Fintype T] [LinearOrder K] (f : T → K) {e b : T}
    (better : f e < f b) : ordinalRank f e < ordinalRank f b := by
  let cut (x : T) := Finset.univ.filter (fun y => f y < f x)
  apply Finset.card_lt_card (s := cut e) (t := cut b)
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hy).2).trans better⟩
  · intro equal
    have inside : e ∈ cut b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, better⟩
    rw [← equal] at inside
    exact (lt_irrefl _) (Finset.mem_filter.mp inside).2
theorem ordinalRank_lt_iff {T K : Type*} [Fintype T] [LinearOrder K] (f : T → K) (e b : T) :
    ordinalRank f e < ordinalRank f b ↔ f e < f b := by
  refine ⟨fun lt => ?_, ordinalRank_strict f⟩
  rcases lt_trichotomy (f e) (f b) with less | eq | greater
  · exact less
  · have same : ordinalRank f e = ordinalRank f b := by simp [ordinalRank, eq]
    exact (lt.ne same).elim
  · exact (lt_asymm lt (ordinalRank_strict f greater)).elim
def rank (g : Game I J) (indexI : I → ℕ) (indexJ : J → ℕ) (v : V I J G) (e : R I J G) : ℕ :=
  ordinalRank (key g indexI indexJ v) e
omit [DecidableEq I] [DecidableEq J] in
theorem rank_strict (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (v : V I J G)
    {e f : R I J G} (better : key g bi si v e < key g bi si v f) :
    rank g bi si v e < rank g bi si v f := ordinalRank_strict _ better
omit [DecidableEq I] [DecidableEq J] in
theorem rank_lt_of_primary (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (v : V I J G)
    {e f : R I J G} (better : primary g v e < primary g v f) :
    rank g bi si v e < rank g bi si v f :=
  rank_strict g bi si v (Prod.Lex.lt_iff.mpr (Or.inl better))
omit [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] in
theorem key_injective (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (v : V I J G) :
    Function.Injective (key g bi si v) := by
  intro e f equal
  exact Encodable.encode_injective <| congrArg
    (fun k : Key => (ofLex (ofLex (ofLex k).2).2).2) equal
omit [DecidableEq I] [DecidableEq J] in
theorem ordinary_before_slack (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (v w : V I J G) (e : Bid I J G) : rank g bi si v (bid e) < rank g bi si v (.inr w) := by
  apply rank_lt_of_primary
  rcases e with ⟨i,j,z⟩ | ⟨j,k⟩ <;> cases v <;> exact WithTop.coe_lt_top _
def market (g : Game I J) (bi : I → ℕ) (si : J → ℕ) : Market (V I J G) (R I J G) where
  ends := ends
  rank := rank g bi si
  degree := by rintro (e | v) <;> simp [ends]
  rank_injective := by
    intro v e f _ _ equal
    apply key_injective g bi si v
    rcases lt_trichotomy (key g bi si v e) (key g bi si v f) with less | same | greater
    · exact ((rank_strict g bi si v less).ne equal).elim
    · exact same
    · exact ((rank_strict g bi si v greater).ne equal.symm).elim
  slack_last := by
    rintro (e | u) degree v inc f hf different
    · simp [ends] at degree
    · have vu : v = u := by simpa [ends] using inc
      subst v
      rcases f with f | w
      · exact ordinary_before_slack g bi si u u f
      · exact (different (congrArg Sum.inr (Finset.mem_singleton.mp hf).symm)).elim
def permitted (g : Game I J) (redirect : I → J) (optional : I → J → Quote G → Bool) :
    Bid I J G → Bool
  | .inl (i,j,z) => decide (0 < g.gain j ∧ Holdings.quoteCost g i j z ≤ Holdings.outsideCost g redirect i) &&
      (decide (z = cap G) || optional i j z)
  | .inr (j,_) => decide (0 < g.gain j)
def book (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) : Book (Buyer I J G) J (Bid I J G) := by
  letI : LinearOrder (R I J G) := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact
    { market := market g bi si
      buyer := buyer
      site := site
      ends_bid := fun _ => rfl
      ends_outside := fun _ => rfl
      ends_vacancy := fun _ => rfl
      records := Finset.univ.sort
      complete := fun e => by simp
      retained := Finset.univ.filter (fun e => permitted g redirect optional e) }
theorem retained_real (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) (i : I) (j : J) (z : Quote G) :
    realBid i j z ∈ (book g bi si redirect optional).retained ↔
      Holdings.Eligible g redirect i j z ∧ (z = cap G ∨ optional i j z = true) := by
  change realBid i j z ∈ Finset.univ.filter _ ↔ _
  simp [permitted, Holdings.Eligible, and_assoc]
theorem retained_private (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) (j : J) (k : Fin G) :
    privateBid j k ∈ (book g bi si redirect optional).retained ↔ 0 < g.gain j := by
  change privateBid j k ∈ Finset.univ.filter _ ↔ _
  simp [permitted]
end Kintali.ExactRecovery.Expanded
end

-- Kintali.ExactRecovery.BookContact
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Expanded
variable {I J : Type*} {G : ℕ}
def holdings (X : R I J G → ℚ) : Holdings I J G where
  real i j z := X (bid (realBid i j z))
  outside i := X (outside (.inl i))
  privateBuy j k := X (bid (privateBid j k))
  vacancy j := X (vacancy j)
def quota (g : Game I J) (σ t : ℚ) : V I J G → ℚ
  | .inl (.inl i) => g.prior i
  | .inl (.inr (j,_)) => if 0 < g.gain j then σ / G else 0
  | .inr j => if 0 < g.gain j then t / g.gain j else 0
variable [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J] [Encodable I] [Encodable J]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {redirect : I → J}
variable {optional : I → J → Quote G → Bool} {X : R I J G → ℚ} {σ t : ℚ}
abbrev Stable (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) (σ t : ℚ) (X : R I J G → ℚ) : Prop :=
  let K := book g bi si redirect optional
  K.market.StableOn K.retainedRecords (quota g σ t) X
theorem select_row {U W : Type*} [DecidableEq U] [Fintype U] [Fintype W]
    (u : U) (f : U → W → ℚ) :
    (∑ i, ∑ w, if u = i then f i w else 0) = ∑ w, f u w := by
  rw [Finset.sum_comm]
  simp
theorem select_table {U V W : Type*} [DecidableEq U] [Fintype U] [Fintype V] [Fintype W]
    (u : U) (f : U → V → W → ℚ) :
    (∑ i, ∑ j, ∑ w, if u = i then f i j w else 0) = ∑ j, ∑ w, f u j w := by
  calc
    _ = ∑ i, if u = i then ∑ j, ∑ w, f i j w else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases eq : u = i <;> simp [eq]
    _ = _ := by simp
variable (stable : Stable g bi si redirect optional σ t X)
include stable in
theorem real_balance (i : I) :
    (∑ j, ∑ z, (holdings X).real i j z) + (holdings X).outside i = g.prior i := by
  have hb := stable.balance (.inl (.inl i))
  change (∑ r : R I J G, if Sum.inl (.inl i) ∈ ends r then X r else 0) = g.prior i at hb
  simp [ends, buyer, Fintype.sum_sum_type, Fintype.sum_prod_type] at hb
  exact (select_table i (fun i j z => X (bid (realBid i j z)))) ▸ hb
include stable in
theorem gap_balance (j : J) (k : Fin G) :
    (holdings X).privateBuy j k + X (outside (.inr (j,k))) = if 0 < g.gain j then σ / G else 0 := by
  have hb := stable.balance (.inl (.inr (j,k)))
  change (∑ r : R I J G, if Sum.inl (.inr (j,k)) ∈ ends r then X r else 0) = _ at hb
  simpa [ends, buyer, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_ite_irrel, holdings,
    quota, ite_and] using hb
include stable in
theorem site_balance (j : J) (active : 0 < g.gain j) :
    (holdings X).realTotal j + (holdings X).privateTotal j + (holdings X).vacancy j = t / g.gain j := by
  have hb := stable.balance (.inr j)
  change (∑ r : R I J G, if Sum.inr j ∈ ends r then X r else 0) = _ at hb
  simp [ends, site, Fintype.sum_sum_type, Fintype.sum_prod_type, quota, active] at hb
  have realRow (i : I) := select_row j (fun j z => X (bid (realBid i j z)))
  have privateRow := select_row j (fun j k => X (bid (privateBid j k)))
  simp only [bid, realBid, privateBid] at realRow privateRow
  simp only [realRow, privateRow] at hb
  exact hb
omit [DecidableEq I] [DecidableEq J] in
theorem real_before_lower_gap (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J)
    {z : Quote G} {k : Fin G} (lower : k.val < z.val) :
    rank g bi si (.inr j) (bid (realBid i j z)) < rank g bi si (.inr j) (bid (privateBid j k)) := by
  apply rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (z.val : ℚ)) < -(2 * (k.val : ℚ) + 1)
  have step : (k.val : ℚ) + 1 ≤ z.val := by exact_mod_cast lower
  linarith
omit [DecidableEq I] [DecidableEq J] in
theorem gap_before_lower_real (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J)
    {z : Quote G} {k : Fin G} (lower : z.val ≤ k.val) :
    rank g bi si (.inr j) (bid (privateBid j k)) < rank g bi si (.inr j) (bid (realBid i j z)) := by
  apply rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (k.val : ℚ) + 1) < -(2 * (z.val : ℚ))
  have step : (z.val : ℚ) ≤ k.val := by exact_mod_cast lower
  linarith
omit [DecidableEq I] [DecidableEq J] in
theorem gap_before_lower_gap (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (j : J)
    {k u : Fin G} (lower : u.val < k.val) :
    rank g bi si (.inr j) (bid (privateBid j k)) < rank g bi si (.inr j) (bid (privateBid j u)) := by
  apply rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (k.val : ℚ) + 1) < -(2 * (u.val : ℚ) + 1)
  have step : (u.val : ℚ) < k.val := by exact_mod_cast lower
  linarith
theorem costBlock_is_block (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J) (z : Quote G)
    (block : (holdings X).costBlock g i j z) : (market g bi si).Blocks X (bid (realBid i j z)) := by
  refine ⟨by simp [market, ends], ?_⟩
  intro v incident
  change v ∈ ({.inl (.inl i), .inr j} : Finset (V I J G)) at incident
  rcases Finset.mem_insert.mp incident with rfl | atSite
  · rcases block.1 with out | ⟨k,w,purchased,dearer⟩
    · exact ⟨outside (.inl i), by simp [market, ends], ordinary_before_slack .., out⟩
    · refine ⟨bid (realBid i k w), by simp [market, ends, buyer], ?_, purchased⟩
      exact rank_lt_of_primary g bi si _ (WithTop.coe_lt_coe.mpr dearer)
  · obtain rfl := Finset.mem_singleton.mp atSite
    rcases block.2 with vac | ⟨k,lower,purchased⟩
    · exact ⟨vacancy j, by simp [market, ends], ordinary_before_slack .., vac⟩
    · exact ⟨bid (privateBid j k), by simp [market, ends, site],
        real_before_lower_gap g bi si i j lower, purchased⟩
include stable in
theorem no_private_block (j : J) (active : 0 < g.gain j) (k : Fin G) :
    ¬(holdings X).privateBlock σ j k := by
  rintro ⟨unfilled,worse⟩
  let K := book g bi si redirect optional
  have retained := (retained_private g bi si redirect optional j k).mpr active
  apply stable.stable _ (K.mem_retainedRecords.mpr retained)
  refine ⟨K.bid_degree _, ?_⟩
  intro v incident
  change v ∈ ({.inl (.inr (j,k)), .inr j} : Finset (V I J G)) at incident
  rcases Finset.mem_insert.mp incident with rfl | atSite
  · have mass := gap_balance stable j k
    rw [ite_eq_left active] at mass
    refine ⟨outside (.inr (j,k)), by simp [book, market, ends], ordinary_before_slack .., ?_⟩
    linarith
  · obtain rfl := Finset.mem_singleton.mp atSite
    rcases worse with vac | ⟨i,z,lower,hp⟩ | ⟨u,lower,hp⟩
    · exact ⟨vacancy j, by simp [book, market, ends], ordinary_before_slack .., vac⟩
    · exact ⟨bid (realBid i j z), by simp [book, market, ends, site],
        gap_before_lower_real g bi si i j lower, hp⟩
    · exact ⟨bid (privateBid j u), by simp [book, market, ends, site],
        gap_before_lower_gap g bi si j lower, hp⟩
include stable in
/-- A stable expanded allocation at budget pressure provides every balance
and private-stability condition in the elementary contact model. -/
theorem stableContact (grid : 0 < G) (scale : 0 < σ) (pressure : 0 ≤ t)
    (outsideMin : ∀ i j, Holdings.outsideCost g redirect i ≤ g.cost i j (Holdings.endpoint g j))
    (budget : (∑ j, (holdings X).physical g σ j) = g.resources) :
    (holdings X).Contact g redirect σ t := by
  refine ⟨grid, scale, pressure, fun _ _ _ => stable.nonneg _, fun _ => stable.nonneg _,
    ?_, fun _ => stable.nonneg _, real_balance stable, site_balance stable, ?_, outsideMin,
    no_private_block stable, budget⟩
  · intro j k
    refine ⟨stable.nonneg _, ?_⟩
    have hb := gap_balance stable j k
    have hn := stable.nonneg (outside (.inr (j,k)))
    have bound : (if 0 < g.gain j then σ / G else 0) ≤ σ / G := by
      split_ifs <;> first | exact le_rfl | exact div_nonneg scale.le (Nat.cast_nonneg _)
    linarith
  · intro i j z hp
    let K := book g bi si redirect optional
    have hret := K.mem_retainedRecords.mp (stable.support _ (K.bid_degree (realBid i j z)) hp)
    exact ((retained_real g bi si redirect optional i j z).mp hret).1
include stable in
theorem caps_clear : (holdings X).CapClear g redirect := by
  intro i j eligible block
  let K := book g bi si redirect optional
  have retained := (retained_real g bi si redirect optional i j (cap G)).mpr ⟨eligible, Or.inl rfl⟩
  exact stable.stable _ (K.mem_retainedRecords.mpr retained) (costBlock_is_block bi si _ _ _ block)
theorem next_clear_of_not_blocks
    (noBlock : ∀ i j, (holdings X).physical g σ j < 1 →
      let z := nextQuote G ((holdings X).physical g σ j)
      Holdings.Eligible g redirect i j z → ¬(market g bi si).Blocks X (bid (realBid i j z))) :
    (holdings X).NextClear g redirect σ := by
  intro i j below
  dsimp only
  exact fun eligible block => noBlock i j below eligible (costBlock_is_block bi si i j _ block)
def privateOutsideSet (g : Game I J) (j : J) : Finset (R I J G) :=
  if 0 < g.gain j then Finset.univ.image (fun k : Fin G => outside (.inr (j,k))) else ∅
include stable in
theorem coverage_eq_physical (scale : 0 < σ) (grid : 0 < G) (j : J) :
    Market.coverage (privateOutsideSet g) σ X j = (holdings X).physical g σ j := by
  classical
  by_cases active : 0 < g.gain j
  · have inject : Function.Injective (fun k : Fin G => (outside (.inr (j,k)) : R I J G)) := by
      intro k u same
      simpa using same
    have balance := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => gap_balance stable j k)
    simp only [ite_eq_left active, Finset.sum_add_distrib, gap_mass grid] at balance
    simp only [Market.coverage, privateOutsideSet, ite_eq_left active, Finset.sum_image inject.injOn,
      Holdings.physical, Holdings.privateTotal]
    field_simp [scale.ne']
    linarith
  · simp [Market.coverage, privateOutsideSet, Holdings.physical, active]
end Kintali.ExactRecovery.Expanded
end

-- Kintali.ExactRecovery.Witness
section
open scoped BigOperators
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Expanded
variable {I J : Type*} {G : ℕ}
def siteRate (g : Game I J) (j : J) : ℚ := if 0 < g.gain j then 1 / g.gain j else 0
def buyerMass (g : Game I J) (σ : ℚ) : Buyer I J G → ℚ
  | .inl i => g.prior i
  | .inr (j,_) => if 0 < g.gain j then σ / G else 0
theorem quota_eq_sweep (g : Game I J) (σ t : ℚ) :
    quota g σ t = Book.quota (siteRate g) (buyerMass (G := G) g σ) t := by
  funext v
  rcases v with (i | ⟨j,k⟩) | j
  · rfl
  · rfl
  · by_cases active : 0 < g.gain j <;>
      simp [quota, Book.quota, siteRate, active, div_eq_mul_inv, mul_comm]
def activeSites [Fintype J] (g : Game I J) : Finset J := Finset.univ.filter fun j => 0 < g.gain j
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Encodable I] [Encodable J]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {redirect : I → J}
variable {optional : I → J → Quote G → Bool} {X Y : R I J G → ℚ} {σ t u η : ℚ}
/-- Positive nonpermanent ordinary real bids at the fixed full contact. -/
def supporting (Y : R I J G → ℚ) : Finset (R I J G) :=
  let keep : R I J G → Bool := fun r => match r with
    | .inl (.inl (_,_,z)) => decide (z ≠ cap G ∧ 0 < Y r)
    | _ => false
  Finset.univ.filter fun r => keep r = true
abbrev allQuotes : I → J → Quote G → Bool := fun _ _ _ => true
abbrev retained (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) : Finset (R I J G) :=
  (book g bi si redirect optional).retainedRecords
omit [DecidableEq I] [DecidableEq J] [Encodable I] [Encodable J] in
theorem mem_supporting {r : R I J G} : r ∈ supporting Y ↔
    ∃ i j z, r = bid (realBid i j z) ∧ z ≠ cap G ∧ 0 < Y r := by
  rcases r with (⟨i,j,z⟩ | ⟨j,k⟩) | v <;> simp [supporting, bid, realBid]
theorem retained_subset (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (redirect : I → J)
    (optional : I → J → Quote G → Bool) :
    retained g bi si redirect optional ⊆ retained g bi si redirect allQuotes := by
  intro r member
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp member
  apply (book g bi si redirect allQuotes).mem_retainedRecords.mpr
  rcases b with ⟨i,j,z⟩ | ⟨j,k⟩
  · exact (retained_real ..).mpr ⟨((retained_real ..).mp hb).1, Or.inr rfl⟩
  · exact (retained_private ..).mpr ((retained_private ..).mp hb)
theorem supporting_subset (full : Stable g bi si redirect allQuotes σ u Y) :
    supporting Y ⊆ retained g bi si redirect allQuotes := by
  intro r member
  obtain ⟨i,j,z,rfl,_,pos⟩ := mem_supporting.mp member
  exact full.support _ (by simp [book, market, ends]) pos
theorem covers_full_purchases (full : Stable g bi si redirect allQuotes σ u Y)
    (optional : I → J → Quote G → Bool) (r : R I J G)
    (degree : ((market g bi si).ends r).card = 2) (pos : 0 < Y r) :
    r ∈ retained g bi si redirect optional ∪ supporting Y := by
  let K := book g bi si redirect optional
  let F := book g bi si redirect (allQuotes (G := G))
  have mem := full.support r degree pos
  rcases r with (⟨i,j,z⟩ | ⟨j,k⟩) | v
  · by_cases capBid : z = cap G
    · apply Finset.mem_union_left _ (K.mem_retainedRecords.mpr _)
      exact (retained_real ..).mpr ⟨((retained_real ..).mp (F.mem_retainedRecords.mp mem)).1, Or.inl capBid⟩
    · exact Finset.mem_union_right _ (mem_supporting.mpr ⟨i,j,z,rfl,capBid,pos⟩)
  · apply Finset.mem_union_left _ (K.mem_retainedRecords.mpr _)
    exact (retained_private ..).mpr ((retained_private ..).mp (F.mem_retainedRecords.mp mem))
  · simp [market, ends] at degree
theorem supporting_card (full : Stable g bi si redirect allQuotes σ u Y) :
    (supporting Y).card ≤ Fintype.card I + (activeSites g).card := by
  let left : R I J G → V I J G := Sum.elim (fun e => .inl (buyer e)) id
  let right : R I J G → V I J G := Sum.elim (fun e => .inr (site e)) id
  have counted := Market.positive_support_card_le full (supporting Y) left right
    (by intro r hr; obtain ⟨_,_,_,_,_,pos⟩ := mem_supporting.mp hr; exact pos)
    (by intro r hr; obtain ⟨_,_,_,rfl,_,_⟩ := mem_supporting.mp hr; rfl)
    (by intro r hr; obtain ⟨_,_,_,rfl,_,_⟩ := mem_supporting.mp hr; simp [book, market, ends])
  have buyers : (supporting Y).image left ⊆ Finset.univ.image (fun i : I => Sum.inl (.inl i)) := by
    rintro v hv
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,j,z,rfl,_,_⟩ := mem_supporting.mp hr
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have sites : (supporting Y).image right ⊆ (activeSites g).image Sum.inr := by
    rintro v hv
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨i,j,z,rfl,_,_⟩ := mem_supporting.mp hr
    have hret := (book g bi si redirect allQuotes).mem_retainedRecords.mp (supporting_subset full hr)
    have active := ((retained_real ..).mp hret).1.1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,active⟩,rfl⟩
  apply counted.trans (Nat.add_le_add _ _)
  · exact ((Finset.card_le_card buyers).trans Finset.card_image_le).trans_eq Finset.card_univ
  · exact (Finset.card_le_card sites).trans Finset.card_image_le
end Kintali.ExactRecovery.Expanded
end

-- SupportTransfer
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Kintali.QuotaSweep BigOperators
open Arxiv.BayesGames
def model (g : GameInput) : Game (Fin g.numTypes) (Fin g.numTargets) :=
  ⟨g.1, g.prior, fun i j => -(g.attackerPayoff i j).1,
    fun i j => (g.attackerPayoff i j).1-(g.attackerPayoff i j).2,
    fun j => (g.defenderPayoff j).2-(g.defenderPayoff j).1⟩
def Success (g : GameInput) (η : ℚ) (x : List ℚ) : Prop :=
  ∃ (q : Fin g.numTypes → Fin g.numTargets → ℚ) (lam : ℚ),
    let c (j : Fin g.numTargets) := x[j.val]?.getD 0
    let u i j := (1-c j)*(g.attackerPayoff i j).1 + c j*(g.attackerPayoff i j).2
    let p j := (∑ i, q i j)*((g.defenderPayoff j).2-(g.defenderPayoff j).1)
    x.length=g.numTargets ∧ (∑ j, c j)=g.1 ∧ (∀ j, 0≤c j ∧ c j≤1) ∧ 0≤lam ∧
    (∀ i, (∑ j, q i j)=g.prior i ∧ ∀ j, 0≤q i j) ∧
    (∀ i j l, 0<q i j → u i l≤u i j+η) ∧
    ∀ j, (0<c j → lam≤p j+η) ∧ (c j<1 → p j≤lam+η)
theorem cost_payoff (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) (c : ℚ) :
    (model g).cost i j c = -((1-c)*(g.attackerPayoff i j).1+c*(g.attackerPayoff i j).2) := by
  unfold Game.cost model
  dsimp
  ring
section Compare
variable {I J : Type*} {G : ℕ} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Encodable I] [Encodable J] {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {redirect : I → J}
  {optional : I → J → Quote G → Bool} {X Y : R I J G → ℚ} {σ t u : ℚ}
theorem equal_or_support_block (trial : Stable g bi si redirect optional σ t X)
    (full : Stable g bi si redirect allQuotes σ u Y) (grid : 0<G) (scale : 0<σ)
    (equalBudget : (∑ j, (holdings X).physical g σ j) = ∑ j, (holdings Y).physical g σ j) :
    (holdings X).physical g σ = (holdings Y).physical g σ ∨
    ∃ r ∈ supporting Y, r ∉ retained g bi si redirect optional ∧ (market g bi si).Blocks X r := by
  let M := market (G := G) g bi si
  let isSite : V I J G → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let rate : V I J G → ℚ := Book.injection (siteRate g)
  let mass : V I J G → ℚ := Sum.elim (buyerMass g σ) (fun _ => 0)
  have qeq (s : ℚ) : quota (G := G) g σ s = Market.pressureQuota isSite rate mass s :=
    (quota_eq_sweep ..).trans (Book.quota_eq_pressureQuota ..)
  have sameModel (a : R I J G → ℚ) (s : ℚ) (sel : I → J → Quote G → Bool)
      (st : Stable g bi si redirect sel σ s a) :
      M.StableOn (retained g bi si redirect sel) (Market.pressureQuota isSite rate mass s) a := by
    rw [← qeq]
    exact st
  have bipartite (r : R I J G) (degree : (M.ends r).card = 2) :
      ∑ v ∈ M.ends r, Market.side isSite v = 0 := by
    rcases r with r | v
    · simp [M, market, ends, Market.side, isSite]
    · simp [M, market, ends] at degree
  have nonnegative (v : V I J G) : 0 ≤ rate v := by
    cases v with
    | inl => exact le_rfl
    | inr j =>
      unfold rate Book.injection siteRate
      simp only [Sum.elim_inr]
      split_ifs with active
      · exact one_div_nonneg.mpr active.le
      · rfl
  have outer (j : J) (r : R I J G) (hr : r ∈ privateOutsideSet g j) :
      ∃ v, isSite v = false ∧ M.ends r = {v} := by
    by_cases site : 0 < g.gain j
    · simp only [privateOutsideSet, ite_eq_left site, Finset.mem_image, Finset.mem_univ, true_and] at hr
      obtain ⟨k,rfl⟩ := hr
      exact ⟨_,rfl,rfl⟩
    · simp [privateOutsideSet, site] at hr
  have cx : Market.coverage (privateOutsideSet g) σ X = (holdings X).physical g σ :=
    funext (coverage_eq_physical trial scale grid)
  have cy : Market.coverage (privateOutsideSet g) σ Y = (holdings Y).physical g σ :=
    funext (coverage_eq_physical full scale grid)
  have hb : (∑ j, Market.coverage (privateOutsideSet g) σ X j) =
      ∑ j, Market.coverage (privateOutsideSet g) σ Y j := by rwa [cx, cy]
  rcases Market.contact_eq_or_omitted_blocker bipartite nonnegative scale outer
      (sameModel _ _ _ trial) (sameModel _ _ _ full) (retained_subset ..)
      (supporting_subset full) (covers_full_purchases full optional) hb with eqn|blocker
  · exact Or.inl (cx.symm.trans (eqn.trans cy))
  · exact Or.inr blocker
end Compare
section Board
variable {g : GameInput} {G : ℕ} {redirect : Fin g.numTypes → Fin g.numTargets}
  {optional : Fin g.numTypes → Fin g.numTargets → Quote G → Bool}
  {X Y : R (Fin g.numTypes) (Fin g.numTargets) G → ℚ} {σ t u η : ℚ}
theorem full_success (full : Stable (model g) Fin.val Fin.val redirect allQuotes σ u Y)
    (grid : 0<G) (scale : 0<σ) (press : 0≤u) (tol : 0≤η) (valid : g.Valid)
    (outsideMin : ∀ i j, Holdings.outsideCost (model g) redirect i ≤ (model g).cost i j (Holdings.endpoint (model g) j))
    (budget : (∑ j, (holdings Y).physical (model g) σ j)=g.1)
    (step : ∀ i j, 0 < (model g).gain j → (model g).slope i j / G ≤ η)
    (small : ∀ j, (model g).gain j * σ ≤ η) :
    Success g η (List.ofFn ((holdings Y).physical (model g) σ)) := by
  have contact := stableContact full grid scale press outsideMin budget
  have next : (holdings Y).NextClear (model g) redirect σ := by
    apply next_clear_of_not_blocks (bi:=Fin.val) (si:=Fin.val)
    intro i j _ z eligible
    apply full.stable
    apply (book (model g) Fin.val Fin.val redirect allQuotes).mem_retainedRecords.mpr
    exact (retained_real ..).mpr ⟨eligible,Or.inr rfl⟩
  have caps := caps_clear full
  have slope (i : Fin g.numTypes) (j : Fin g.numTargets) : 0≤(model g).slope i j :=
    sub_nonneg.mpr ((valid.2.2.2.2 i).2.2 j)
  have gain (j : Fin g.numTargets) : 0≤(model g).gain j := sub_nonneg.mpr (valid.2.2.2.1 j)
  refine ⟨(holdings Y).joint redirect,u,?_⟩
  simp only [List.length_ofFn,List.getElem?_ofFn,Fin.is_lt,dite_eq_left,Option.getD_some]
  refine ⟨True.intro,budget,Holdings.physical_bounds contact,press,fun i =>
    ⟨Holdings.joint_sum contact i,Holdings.joint_nonneg contact i⟩,?_,?_⟩
  · intro i j l pos
    have le := Holdings.positive_joint_marked contact next caps tol slope step pos l
    rw [cost_payoff,cost_payoff] at le
    linarith only [le]
  · intro j
    exact ⟨Holdings.pressure_at_least contact small,
      fun later => (Holdings.pressure_at_most contact caps gain later).trans (le_add_of_nonneg_right tol)⟩
end Board
end Extraction
end

-- FixedWitness
section
namespace Extraction
open Kintali.QuotaSweep Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.BayesGames BigOperators
def coordinates {k m G : ℕ} : R (Fin k) (Fin m) G → ℕ × ℕ × ℕ
  | .inl (.inl (i,j,z)) => (i.val,j.val,z.val)
  | _ => (0,0,0)
variable {g : GameInput} {G : ℕ} {redirect : Fin g.numTypes → Fin g.numTargets}
  {Y : R (Fin g.numTypes) (Fin g.numTargets) G → ℚ} {σ u η : ℚ}
theorem fixed_sparse_witness (full : Stable (model g) Fin.val Fin.val redirect allQuotes σ u Y)
    (grid : 0<G) (scale : 0<σ) (press : 0≤u) (tol : 0≤η) (valid : g.Valid)
    (outsideMin : ∀ i j, Holdings.outsideCost (model g) redirect i ≤ (model g).cost i j (Holdings.endpoint (model g) j))
    (budget : (∑ j, (holdings Y).physical (model g) σ j)=g.1)
    (step : ∀ i j, 0 < (model g).gain j → (model g).slope i j / G ≤ η)
    (small : ∀ j, (model g).gain j * σ ≤ η) :
    ∃ W : List (ℕ × ℕ × ℕ), W.length ≤ g.numTypes + g.numTargets ∧
      (∀ w ∈ W, w.1 < g.numTypes ∧ w.2.1 < g.numTargets ∧ w.2.2 < G) ∧
      ∀ optional t X, Stable (model g) Fin.val Fin.val redirect optional σ t X →
        (∑ j, (holdings X).physical (model g) σ j)=g.1 →
        Success g η (List.ofFn ((holdings X).physical (model g) σ)) ∨
        ∃ (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote G), (i.val,j.val,z.val) ∈ W ∧ Holdings.Eligible (model g) redirect i j z ∧
          bid (realBid i j z) ∉ retained (model g) Fin.val Fin.val redirect optional ∧
          (market (model g) Fin.val Fin.val).Blocks X (bid (realBid i j z)) := by
  classical
  refine ⟨(supporting Y).toList.map coordinates, ?_, ?_, ?_⟩
  · simp only [List.length_map,Finset.length_toList]
    have bound := supporting_card full
    have sites := Finset.card_le_univ (activeSites (model g))
    simp only [Fintype.card_fin] at bound sites
    omega
  · intro w mem
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,j,z,rfl,ncap,_⟩ := mem_supporting.mp (Finset.mem_toList.mp hr)
    refine ⟨i.isLt,j.isLt,?_⟩
    change z.val < G
    by_contra! bad
    apply ncap
    apply Fin.ext
    change z.val = G
    have := z.isLt
    omega
  · intro opt t X trial contact
    rcases equal_or_support_block trial full grid scale (contact.trans budget.symm) with same|om
    · rw [same]
      exact Or.inl (full_success full grid scale press tol valid outsideMin budget step small)
    · obtain ⟨r,member,missing,blocker⟩ := om
      obtain ⟨i,j,z,rfl,_,_⟩ := mem_supporting.mp member
      have ret := (book (model g) Fin.val Fin.val redirect allQuotes).mem_retainedRecords.mp (supporting_subset full member)
      have eligible := ((retained_real ..).mp ret).1
      exact Or.inr ⟨i,j,z,List.mem_map.mpr ⟨_,Finset.mem_toList.mpr member,rfl⟩,eligible,missing,blocker⟩
end Extraction
end

-- Kintali.Preprocessing
section
open scoped BigOperators
namespace Kintali
structure Strategy (k m : ℕ) where
  coverage : Fin m → ℚ
  attacks : Fin k → Fin m → ℚ
namespace Game
variable {k m : ℕ} (g : Game (Fin k) (Fin m))
def positiveTargets : List (Fin m) :=
  (List.finRange m).filter (fun j => decide (0 < g.gain j))
def defenseOrder : List (Fin m) :=
  g.positiveTargets ++ (List.finRange m).filter (fun j => !(decide (0 < g.gain j)))
theorem defenseOrder_perm : g.defenseOrder.Perm (List.finRange m) := by
  exact List.filter_append_perm (fun j => decide (0 < g.gain j)) (List.finRange m)
def earlyDefense : Finset (Fin m) :=
  (g.defenseOrder.take g.resources).toFinset
theorem earlyDefense_card (hBudget : g.resources ≤ m) :
    g.earlyDefense.card = g.resources := by
  have hn : g.defenseOrder.Nodup := g.defenseOrder_perm.nodup_iff.mpr (List.nodup_finRange m)
  have hOrder : g.defenseOrder.length = m := by simpa using g.defenseOrder_perm.length_eq
  rw [earlyDefense, List.toFinset_card_of_nodup (hn.sublist (List.take_sublist _ _)),
    List.length_take, hOrder, Nat.min_eq_left hBudget]
theorem positive_mem_earlyDefense (hEnough : g.positiveTargets.length ≤ g.resources)
    {j : Fin m} (hGain : 0 < g.gain j) : j ∈ g.earlyDefense := by
  rw [earlyDefense, List.mem_toFinset, defenseOrder, List.take_append, List.take_of_length_le hEnough]
  exact List.mem_append_left _ (by simp [positiveTargets, hGain])
/-- The least-index minimizing target. `List.minOn` retains the first
minimizer in the supplied target order. -/
def bestTarget (hm : 0 < m) (x : Fin m → ℚ) (i : Fin k) : Fin m :=
  (List.finRange m).minOn (fun j => g.cost i j (x j))
    (List.ne_nil_of_mem (List.mem_finRange ⟨0, hm⟩))
theorem bestTarget_spec (hm : 0 < m) (x : Fin m → ℚ) (i : Fin k) (j : Fin m) :
    g.cost i (g.bestTarget hm x i) (x (g.bestTarget hm x i)) ≤ g.cost i j (x j) :=
  List.apply_minOn_le_of_mem (f := fun a => g.cost i a (x a)) (List.mem_finRange j)
def earlyStrategy (hm : 0 < m) : Strategy k m :=
  let x : Fin m → ℚ := fun j => if j ∈ g.earlyDefense then 1 else 0
  ⟨x, fun i j => if j = g.bestTarget hm x i then 1 else 0⟩
/-- The zero budget, full budget, and enough-to-cover-positive-gains
cases of the main algorithm. -/
theorem earlyStrategy_correct (hm : 0 < m) (hBudget : g.resources ≤ m)
    (hPrior : ∀ i, 0 ≤ g.prior i) (hGain : ∀ j, 0 ≤ g.gain j)
    (hEarly : g.resources = 0 ∨ g.resources = m ∨ g.positiveTargets.length ≤ g.resources) :
    g.IsBayesNash (g.earlyStrategy hm).coverage (g.earlyStrategy hm).attacks := by
  let x := (g.earlyStrategy hm).coverage
  let q := (g.earlyStrategy hm).attacks
  change g.IsBayesNash x q
  have hx (j : Fin m) : x j = if j ∈ g.earlyDefense then 1 else 0 := rfl
  have hq (i : Fin k) (j : Fin m) : q i j = if j = g.bestTarget hm x i then 1 else 0 := rfl
  have hqNonneg (i : Fin k) (j : Fin m) : 0 ≤ q i j := by
    rw [hq]
    split <;> simp
  constructor
  · simp only [hx, ← Finset.sum_filter, Finset.sum_const, nsmul_one]
    simp [earlyDefense_card g hBudget]
  · intro j
    rw [hx]
    split <;> simp
  · intro i
    refine ⟨?_, hqNonneg i⟩
    simp only [hq, ← Finset.sum_filter]
    rw [show Finset.univ.filter (fun j => j = g.bestTarget hm x i) =
      {g.bestTarget hm x i} from by ext j; simp, Finset.sum_singleton]
  · intro i j s hp
    have hj : j = g.bestTarget hm x i := by
      by_contra! hne
      simp [hq, hne] at hp
    exact hj.symm ▸ g.bestTarget_spec hm x i s
  · intro j s hj hs
    have hjIn : j ∈ g.earlyDefense := by
      by_contra h
      simp [hx, h] at hj
    have hsOut : s ∉ g.earlyDefense := by
      intro h
      simp [hx, h] at hs
    have hZero : g.gain s = 0 := by
      rcases hEarly with h0 | hFull | hEnough
      · simp [earlyDefense, h0] at hjIn
      · have hmOrder : g.defenseOrder.length ≤ g.resources := by
          rw [g.defenseOrder_perm.length_eq, List.length_finRange, hFull]
        have hsIn : s ∈ g.earlyDefense := by
          rw [earlyDefense, List.mem_toFinset, List.take_of_length_le hmOrder,
            g.defenseOrder_perm.mem_iff]
          exact List.mem_finRange _
        exact (hsOut hsIn).elim
      · exact le_antisymm (le_of_not_gt (fun hp => hsOut (g.positive_mem_earlyDefense hEnough hp)))
          (hGain s)
    rw [pressure, hZero, mul_zero]
    exact mul_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hPrior i) (hqNonneg i j))) (hGain j)
end Game
end Kintali
end

-- Kintali.Theorem1
section
open scoped BigOperators
namespace Kintali
namespace Game
variable {k m : ℕ} (g : Game (Fin k) (Fin m))
structure Valid : Prop where
  targets : 0 < m
  budget : g.resources ≤ m
  prior_nonneg : ∀ i, 0 ≤ g.prior i
  prior_sum : (∑ i, g.prior i) = 1
  gain_nonneg : ∀ j, 0 ≤ g.gain j
  slope_nonneg : ∀ i j, 0 ≤ g.slope i j
def DirectCase : Prop :=
  g.resources = 0 ∨ g.resources = m ∨ g.positiveTargets.length ≤ g.resources
end Game
end Kintali
end

-- Kintali.BudgetContact
section
open scoped BigOperators
namespace Kintali.BudgetContact
open QuotaSweep ExactRecovery
variable {k m : ℕ}
def activeSites (g : Game (Fin k) (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun j => 0 < g.gain j
theorem activeSites_card (g : Game (Fin k) (Fin m)) :
    (activeSites g).card = g.positiveTargets.length := by
  have hf : g.positiveTargets.toFinset = activeSites g := by
    ext j
    simp [activeSites, Game.positiveTargets]
  rw [← hf]
  exact List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)
theorem interior_budget (g : Game (Fin k) (Fin m)) (normal : ¬g.DirectCase) :
    0 < g.resources ∧ g.resources < (activeSites g).card := by
  rw [activeSites_card]
  unfold Game.DirectCase at normal
  omega
def rate (g : Game (Fin k) (Fin m)) (j : Fin m) : ℚ :=
  if 0 < g.gain j then (g.gain j)⁻¹ else 0
theorem rate_nonneg (g : Game (Fin k) (Fin m)) (j : Fin m) :
    0 ≤ rate g j := by
  unfold rate
  split
  · positivity
  · exact le_rfl
variable {H : Type*} [Fintype H] [DecidableEq H]
def privateSet (g : Game (Fin k) (Fin m)) (siteOf : H → Fin m) : Finset (Fin k ⊕ H) :=
  Finset.univ.filter fun b => (match b with
    | .inl _ => false
    | .inr h => decide (0 < g.gain (siteOf h))) = true
def mass (g : Game (Fin k) (Fin m)) (privateMass : H → ℚ) : Fin k ⊕ H → ℚ :=
  Sum.elim g.prior privateMass
def sitePool (siteOf : H → Fin m) (j : Fin m) : Finset (Fin k ⊕ H) :=
  Finset.univ.filter fun b => (match b with
    | .inl _ => true
    | .inr h => decide (siteOf h = j)) = true
def target (g : Game (Fin k) (Fin m)) (σ : ℚ) : ℚ :=
  σ * (g.resources : ℚ)
def parameters (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m) (privateMass : H → ℚ) :
    Parameters (Fin k ⊕ H) (Fin m) :=
  ⟨rate g, mass g privateMass, privateSet g siteOf, 1 + maxGain g, target g σ⟩
omit [DecidableEq H] in
theorem pool_mass (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m)
    (privateMass : H → ℚ) (hPrior : (∑ i, g.prior i) = 1)
    (hPrivate : ∀ j, (∑ h, if siteOf h = j then privateMass h else 0) =
      if 0 < g.gain j then σ else 0)
    (j : Fin m) (hj : 0 < g.gain j) :
    (∑ b ∈ sitePool siteOf j, mass g privateMass b) = 1 + σ := by
  rw [sitePool, Finset.sum_filter, Fintype.sum_sum_type]
  simp [mass, hPrior, hPrivate j, hj]
omit [DecidableEq H] in
theorem privateSum_bySite (g : Game (Fin k) (Fin m)) (siteOf : H → Fin m)
    (values : Fin k ⊕ H → ℚ) :
    (∑ b ∈ privateSet g siteOf, values b) =
      ∑ j ∈ activeSites g, ∑ h, if siteOf h = j then values (.inr h) else 0 := by
  rw [privateSet, Finset.sum_filter, Fintype.sum_sum_type]
  simp only [Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_add, decide_eq_true_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_ite_eq]
  simp [activeSites]
def coverage (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m)
    (values : Fin k ⊕ H → ℚ) (j : Fin m) : ℚ :=
  if 0 < g.gain j then (∑ h, if siteOf h = j then values (.inr h) else 0) / σ else 0
omit [DecidableEq H] in
theorem coverage_sum (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m)
    (values : Fin k ⊕ H → ℚ) :
    (∑ j, coverage g σ siteOf values j) = (∑ b ∈ privateSet g siteOf, values b) / σ := by
  rw [privateSum_bySite, div_eq_mul_inv, Finset.sum_mul, activeSites, Finset.sum_filter]
  simp only [coverage, div_eq_mul_inv]
omit [DecidableEq H] in
theorem private_mass (g : Game (Fin k) (Fin m)) (σ : ℚ) (siteOf : H → Fin m)
    (privateMass : H → ℚ)
    (hPrivate : ∀ j, (∑ h, if siteOf h = j then privateMass h else 0) =
      if 0 < g.gain j then σ else 0) :
    (∑ b ∈ privateSet g siteOf, mass g privateMass b) = σ * (activeSites g).card := by
  rw [privateSum_bySite]
  simp only [mass, Sum.elim_inr, hPrivate]
  rw [show (∑ j ∈ activeSites g, if 0 < g.gain j then σ else 0) =
    ∑ _j ∈ activeSites g, σ from Finset.sum_congr rfl (fun j hj => by
      simp [(Finset.mem_filter.mp hj).2])]
  simp [mul_comm]
theorem upper_quota (g : Game (Fin k) (Fin m)) (σ : ℚ) (j : Fin m)
    (hj : 0 < g.gain j) (hPrivate : g.gain j * σ < 1) :
    1 + σ < rate g j * (1 + maxGain g) := by
  have hg : g.gain j ≤ maxGain g :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  rw [rate, ite_eq_left hj, ← div_eq_inv_mul]
  apply (lt_div_iff₀ hj).mpr
  linarith [mul_comm σ (g.gain j)]
variable {E : Type*} [DecidableEq E] [Fintype E]
/-- Reach exactly the private outside total that corresponds to the
given coverage budget. The assumptions apply to either private
representation. -/
theorem at_budget (g : Game (Fin k) (Fin m)) (valid : g.Valid) (normal : ¬g.DirectCase)
    (σ : ℚ) (hσ : 0 < σ) (small : ∀ j, g.gain j * σ < 1)
    (K : Book (Fin k ⊕ H) (Fin m) E) (siteOf : H → Fin m) (privateMass : H → ℚ)
    (hMass : ∀ h, 0 ≤ privateMass h)
    (hPrivate : ∀ j, (∑ h, if siteOf h = j then privateMass h else 0) =
      if 0 < g.gain j then σ else 0)
    (hSite : ∀ e h, K.buyer e = .inr h → K.site e = siteOf h)
    (hRetained : ∀ h, 0 < g.gain (siteOf h) → ∃ e ∈ K.retained, K.buyer e = .inr h) :
    let P := parameters g σ siteOf privateMass
    ∃ z, K.Feasible P z ∧ 0 ≤ z.pressure ∧
      Book.privateOutside P.privateBuyers z.allocation = P.target := by
  let P := parameters g σ siteOf privateMass
  obtain ⟨hPositive, hInterior⟩ := interior_budget g normal
  have hPositive' : (0 : ℚ) < g.resources := by exact_mod_cast hPositive
  have hInterior' : (g.resources : ℚ) < (activeSites g).card := by exact_mod_cast hInterior
  have hu : 0 < P.upper := by
    have hMax : 0 ≤ maxGain g := Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
    dsimp [P, parameters]
    linarith
  have htarget : 0 < P.target := mul_pos hσ hPositive'
  have hstart : P.target < ∑ b ∈ P.privateBuyers, P.mass b := by
    change target g σ < ∑ b ∈ privateSet g siteOf, mass g privateMass b
    rw [private_mass g σ siteOf privateMass hPrivate, target]
    exact mul_lt_mul_of_pos_left hInterior' hσ
  have hm : ∀ b, 0 ≤ P.mass b := by
    rintro (i | h)
    · exact valid.prior_nonneg i
    · exact hMass h
  apply K.contact_exists P (rate_nonneg g) hm hu hstart
  intro z hz eq
  have stable : K.market.StableOn K.retainedRecords (Book.quota P.rate P.mass P.upper) z.allocation :=
    eq ▸ hz
  have zero : Book.privateOutside P.privateBuyers z.allocation = 0 := by
    apply Finset.sum_eq_zero
    rintro (i | h) hb
    · simp [P, parameters, privateSet] at hb
    · have active : 0 < g.gain (siteOf h) := by simpa [P, parameters, privateSet] using hb
      obtain ⟨e, he, buyer⟩ := hRetained h active
      have inc (f : E) : K.buyer f ∈ sitePool siteOf (K.site f) := by
        cases b : K.buyer f with
        | inl i => simp [sitePool]
        | inr h => simp [sitePool, hSite f h b]
      have bound := K.sitePurchases_le_mass stable (K.site e) (sitePool siteOf (K.site e))
        (fun f hf => hf ▸ inc f)
      have high : (∑ c ∈ sitePool siteOf (K.site e), mass g privateMass c) <
          rate g (K.site e) * (1 + maxGain g) := by
        rw [hSite e h buyer, pool_mass g σ siteOf privateMass valid.prior_sum hPrivate _ active]
        exact upper_quota g σ (siteOf h) active (small _)
      have balance := K.vacancy_balance stable (K.site e)
      have exceeds : K.sitePurchases (K.site e) z.allocation < P.rate (K.site e) * P.upper :=
        bound.trans_lt high
      rw [← buyer]
      exact K.private_filled_of_vacancy stable he (by linarith)
  rwa [zero]
end Kintali.BudgetContact
end

-- Kintali.ExactRecovery.Pruning
section
open scoped BigOperators
namespace Kintali.ExactRecovery
variable {I J : Type*}
def minimizers [Fintype J] (f : J → ℚ) : Finset J :=
  Finset.univ.filter fun j => ∀ k, f j ≤ f k
theorem minimizers_nonempty [Fintype J] [Nonempty J] (f : J → ℚ) :
    (minimizers f).Nonempty := by
  obtain ⟨j,_,least⟩ := Finset.univ.exists_min_image f Finset.univ_nonempty
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => least k (Finset.mem_univ _)⟩⟩
def leastMinimum [Fintype J] [Nonempty J] [LinearOrder J] (f : J → ℚ) : J :=
  (minimizers f).min' (minimizers_nonempty f)
theorem leastMinimum_spec [Fintype J] [Nonempty J] [LinearOrder J] (f : J → ℚ) (j : J) :
    f (leastMinimum f) ≤ f j :=
  (Finset.mem_filter.mp ((minimizers f).min'_mem (minimizers_nonempty f))).2 j
def outsideTarget [Fintype J] [Nonempty J] [LinearOrder J] (g : Game I J) (i : I) : J :=
  leastMinimum fun j => g.cost i j (Holdings.endpoint g j)
theorem outsideTarget_min [Fintype J] [Nonempty J] [LinearOrder J] (g : Game I J) (i : I) (j : J) :
    Holdings.outsideCost g (outsideTarget g) i ≤ g.cost i j (Holdings.endpoint g j) :=
  leastMinimum_spec (fun k => g.cost i k (Holdings.endpoint g k)) j
/-- Number of eligible optional quotes, excluding the permanent cap G.
For positive slope, solve the affine cost inequality and take a floor. -/
def eligibleCount (g : Game I J) (redirect : I → J) (G : ℕ) (i : I) (j : J) : ℕ :=
  if 0 < g.gain j ∧ g.intercept i j ≤ Holdings.outsideCost g redirect i then
    if g.slope i j = 0 then G else
      min G (⌊((Holdings.outsideCost g redirect i - g.intercept i j) * G) / g.slope i j⌋₊ + 1)
  else 0
theorem eligibleCount_le (g : Game I J) (redirect : I → J) (G : ℕ) (i : I) (j : J) :
    eligibleCount g redirect G i j ≤ G := by
  unfold eligibleCount
  split_ifs <;> first | exact le_rfl | exact min_le_left .. | exact Nat.zero_le _
theorem eligible_iff_lt_count (g : Game I J) (redirect : I → J) {G : ℕ} (grid : 0 < G)
    (i : I) (j : J) (nonneg : 0 ≤ g.slope i j) (z : Fin G) :
    Holdings.Eligible g redirect i j z.castSucc ↔ z.val < eligibleCount g redirect G i j := by
  let w := Holdings.outsideCost g redirect i
  let a := g.intercept i j
  let b := g.slope i j
  have gp : (0 : ℚ) < G := by exact_mod_cast grid
  change (0 < g.gain j ∧ a + b * ((z.val : ℚ) / G) ≤ w) ↔ _
  unfold eligibleCount
  by_cases admissible : 0 < g.gain j ∧ a ≤ w
  · rw [ite_eq_left admissible]
    by_cases flat : b = 0
    · simp only [show g.slope i j = 0 from flat, ↓reduceIte, flat, zero_mul, add_zero,
        admissible.1, true_and]
      exact iff_of_true admissible.2 z.isLt
    · rw [ite_eq_right (show g.slope i j ≠ 0 from flat)]
      have bp : 0 < b := lt_of_le_of_ne nonneg (Ne.symm flat)
      have nn := div_nonneg (mul_nonneg (sub_nonneg.mpr admissible.2) gp.le) bp.le
      change (0 < g.gain j ∧ a + b * ((z.val : ℚ) / G) ≤ w) ↔
        z.val < min G (⌊(w-a) * G / b⌋₊ + 1)
      rw [lt_min_iff, and_iff_right z.isLt, Nat.lt_succ_iff, Nat.le_floor_iff nn, le_div_iff₀ bp,
        and_iff_right admissible.1]
      have identity : (a + b * ((z.val : ℚ) / G)) * G = a * G + b * z.val := by
        field_simp [gp.ne']
      constructor
      · intro cost
        have hm := mul_le_mul_of_nonneg_right cost gp.le
        linarith
      · intro bound
        apply (mul_le_mul_iff_left₀ gp).mp
        linarith
  · rw [ite_eq_right admissible]
    have extra := mul_nonneg nonneg (div_nonneg (Nat.cast_nonneg z.val) gp.le)
    exact iff_of_false (fun ⟨site,hc⟩ => admissible ⟨site, by dsimp [b] at hc; linarith⟩)
      (Nat.not_lt_zero _)
end Kintali.ExactRecovery
end

-- FullReference
section
namespace Extraction
open Kintali Kintali.QuotaSweep Kintali.ExactRecovery Kintali.ExactRecovery.Expanded BigOperators
open Arxiv.BayesGames
section
variable {k m : ℕ} (g : Game (Fin k) (Fin m))
theorem mass_at_sites {G : ℕ} (hG : 0<G) (σ : ℚ) (j : Fin m) :
    (∑ h : Fin m × Fin G, if h.1 = j then
      (if 0 < g.gain h.1 then σ / G else 0) else 0) =
      if 0 < g.gain j then σ else 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : 0 < g.gain j
  · simpa only [ite_eq_left h] using
      (gap_mass (G := G) hG σ)
  · simp [h]
theorem reference_exists {G : ℕ} (hG : 0<G) (σ : ℚ) (hσ : 0<σ)
    (hSmall : ∀ j, g.gain j * σ < 1) (redir : Fin k → Fin m)
    (valid : g.Valid) (normal : ¬g.DirectCase) :
    ∃ (p : ℚ) (Y : R (Fin k) (Fin m) G → ℚ), 0≤p ∧
    Stable g Fin.val Fin.val redir allQuotes σ p Y ∧ (∑ j, (holdings Y).physical g σ j) = g.resources := by
  let H := Fin m × Fin G
  let privateMass (h : H) := if 0 < g.gain h.1 then σ / G else 0
  let P := BudgetContact.parameters g σ (Prod.fst : H → Fin m) privateMass
  let K := book g Fin.val Fin.val redir (allQuotes (G := G))
  have hSite (e : Bid (Fin k) (Fin m) G) (h : H)
      (he : K.buyer e = .inr h) : K.site e = h.1 := by
    rcases e with real | gap
    · cases he
    · have hs : gap = h := Sum.inr.inj he
      exact congrArg Prod.fst hs
  have hRetained (h : H) (active : 0 < g.gain h.1) : ∃ e ∈ K.retained, K.buyer e = .inr h :=
    ⟨privateBid h.1 h.2, (retained_private _ _ _ _ _ _ _).mpr active, rfl⟩
  have hNonneg (h : H) : 0 ≤ privateMass h := by
    dsimp [privateMass]
    split <;> positivity
  obtain ⟨z,hStable,hPos,hBudget⟩ :=
    BudgetContact.at_budget g valid normal σ hσ hSmall K Prod.fst privateMass
      hNonneg (mass_at_sites g hG σ) hSite hRetained
  have hQuota : quota g σ z.pressure = Book.quota P.rate P.mass z.pressure := by
    rw [quota_eq_sweep]
    congr 1
    · funext j
      simp [P, BudgetContact.parameters, BudgetContact.rate, siteRate, one_div]
    · funext a
      cases a <;> rfl
  have hExpanded : Stable g Fin.val Fin.val redir allQuotes
      σ z.pressure z.allocation := by
    change K.market.StableOn K.retainedRecords (quota g σ z.pressure) z.allocation
    rwa [hQuota]
  have hCover (j : Fin m) :
      (holdings z.allocation).physical g σ j =
        BudgetContact.coverage g σ (Prod.fst : H → Fin m)
          (fun h => z.allocation (outside h)) j := by
    rw [← coverage_eq_physical hExpanded hσ hG]
    by_cases h : 0 < g.gain j
    · have hInj : Function.Injective (fun a : Fin G =>
          (outside (.inr (j, a)) : R (Fin k) (Fin m) G)) := by
        intro a b hab
        simpa using hab
      simp only [Market.coverage, privateOutsideSet, ite_eq_left h, Finset.sum_image hInj.injOn,
        BudgetContact.coverage]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp
      · intro a _ hne
        simp [hne]
      · intro hne
        exact (hne (Finset.mem_univ _)).elim
    · simp [Market.coverage, privateOutsideSet, BudgetContact.coverage, h]
  refine ⟨z.pressure, z.allocation, hPos, hExpanded, ?_⟩
  simp_rw [hCover]
  rw [BudgetContact.coverage_sum]
  change Book.privateOutside P.privateBuyers z.allocation / σ = g.resources
  rw [hBudget]
  change (σ * (g.resources : ℚ)) / σ = g.resources
  exact mul_div_cancel_left₀ _ hσ.ne'
end
theorem model_valid {g : GameInput} (h : g.Valid) : (model g).Valid :=
  ⟨h.1,h.2.1,fun i => (h.2.2.2.2 i).1,h.2.2.1,fun j => sub_nonneg.mpr (h.2.2.2.1 j),
    fun i j => sub_nonneg.mpr ((h.2.2.2.2 i).2.2 j)⟩
end Extraction
end

-- Kintali.ExactRecovery.QuoteOrder
section
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Expanded
variable {I J : Type*} {G : ℕ} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
theorem rank_lt_iff_key (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (v : V I J G) (e f : R I J G) :
    rank g bi si v e < rank g bi si v f ↔ key g bi si v e < key g bi si v f :=
  ordinalRank_lt_iff _ _ _
theorem buyer_rank_quote (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J)
    (slope : 0 ≤ g.slope i j) {z w : Quote G} (less : z < w) :
    rank g bi si (.inl (.inl i)) (bid (realBid i j z)) <
      rank g bi si (.inl (.inl i)) (bid (realBid i j w)) := by
  have step : price z ≤ price w :=
    div_le_div_of_nonneg_right (by exact_mod_cast less.le : (z.val : ℚ) ≤ w.val) (Nat.cast_nonneg _)
  have cost : Holdings.quoteCost g i j z ≤ Holdings.quoteCost g i j w := add_le_add_right (mul_le_mul_of_nonneg_left step slope) _
  rcases cost.lt_or_eq with strict | equal
  · apply rank_lt_of_primary
    exact WithTop.coe_lt_coe.mpr strict
  · apply rank_strict
    apply Prod.Lex.lt_iff.mpr
    refine Or.inr ⟨congrArg (fun v : ℚ => (v : WithTop ℚ)) equal, ?_⟩
    apply Prod.Lex.lt_iff.mpr
    exact Or.inr ⟨rfl, Prod.Lex.lt_iff.mpr (Or.inl less)⟩
theorem site_rank_quote (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (i : I) (j : J)
    {z w : Quote G} (less : z < w) :
    rank g bi si (.inr j) (bid (realBid i j w)) < rank g bi si (.inr j) (bid (realBid i j z)) := by
  apply rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (w.val : ℚ)) < -(2 * (z.val : ℚ))
  have h : (z.val : ℚ) < w.val := by exact_mod_cast less
  linarith
variable [DecidableEq I] [DecidableEq J]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {X : R I J G → ℚ} {i : I} {j : J}
theorem buyer_accepts_lower (slope : 0 ≤ g.slope i j) {z w : Quote G} (le : z ≤ w)
    (accept : (market g bi si).Accepts X (.inl (.inl i)) (bid (realBid i j w))) :
    (market g bi si).Accepts X (.inl (.inl i)) (bid (realBid i j z)) := by
  rcases lt_or_eq_of_le le with less | rfl
  · obtain ⟨f,inc,better,pos⟩ := accept
    exact ⟨f,inc,(buyer_rank_quote g bi si i j slope less).trans better,pos⟩
  · exact accept
theorem site_accepts_higher {z w : Quote G} (le : z ≤ w)
    (accept : (market g bi si).Accepts X (.inr j) (bid (realBid i j z))) :
    (market g bi si).Accepts X (.inr j) (bid (realBid i j w)) := by
  rcases lt_or_eq_of_le le with less | rfl
  · obtain ⟨f,inc,better,pos⟩ := accept
    exact ⟨f,inc,(site_rank_quote g bi si i j less).trans better,pos⟩
  · exact accept
theorem blocks_iff_accepts (z : Quote G) :
    (market g bi si).Blocks X (bid (realBid i j z)) ↔
      (market g bi si).Accepts X (.inl (.inl i)) (bid (realBid i j z)) ∧
      (market g bi si).Accepts X (.inr j) (bid (realBid i j z)) := by
  change ((_ : Finset (V I J G)).card = 2 ∧
    (∀ v ∈ ({.inl (.inl i), .inr j} : Finset (V I J G)), _)) ↔ _
  simp [market, ends, buyer, site]
end Kintali.ExactRecovery.Expanded
end

-- MarketIntervals
section
namespace Extraction
open Kintali Kintali.QuotaSweep Kintali.ExactRecovery Kintali.ExactRecovery.Expanded
open Arxiv.BayesGames BigOperators
abbrev Selection := List (List (List ℕ))
def row (Q : Selection) (i j : ℕ) : List ℕ := (Q[i]?.getD [])[j]?.getD []
def selected {k m G : ℕ} (Q : Selection) (i : Fin k) (j : Fin m) (z : Quote G) :=
  decide (z.val ∈ row Q i.val j.val)
variable {k m G : ℕ} {g : Game (Fin k) (Fin m)} {red : Fin k → Fin m}
  {X : R (Fin k) (Fin m) G → ℚ}
structure View (g : Game (Fin k) (Fin m)) (red : Fin k → Fin m)
    (X : R (Fin k) (Fin m) G → ℚ) where
  buyer : Fin k → Fin m → ℕ → Bool
  site : Fin k → Fin m → ℕ → Bool
  buyer_ok : ∀ i j (z : Fin G), Holdings.Eligible g red i j z.castSucc →
    (buyer i j z.val=true ↔ (market g Fin.val Fin.val).Accepts X (.inl (.inl i)) (bid (realBid i j z.castSucc)))
  site_ok : ∀ i j (z : Fin G), Holdings.Eligible g red i j z.castSucc →
    (site i j z.val=true ↔ (market g Fin.val Fin.val).Accepts X (.inr j) (bid (realBid i j z.castSucc)))
def bounds (v : View g red X) (i : Fin k) (j : Fin m) :=
  QuoteInterval.interval (v.buyer i j) (v.site i j) (eligibleCount g red G i j)
theorem bounds_spec (v : View g red X) (grid : 0<G) (slope : ∀ i j, 0≤g.slope i j)
    (i : Fin k) (j : Fin m) :
    let b := bounds v i j
    b.1 ≤ b.2 ∧ b.2 ≤ G ∧ ∀ (z : Fin G), (b.1 ≤ z.val ∧ z.val < b.2) ↔
      Holdings.Eligible g red i j z.castSucc ∧ (market g Fin.val Fin.val).Blocks X (bid (realBid i j z.castSucc)) := by
  let n := eligibleCount g red G i j
  have le : n ≤ G := eligibleCount_le .. 
  have elig (z : Fin G) : Holdings.Eligible g red i j z.castSucc ↔ z.val < n :=
    eligible_iff_lt_count _ _ grid _ _ (slope i j) z
  obtain ⟨ordered,high,exactTest⟩ := QuoteInterval.interval_spec (v.buyer i j) (v.site i j) n (by
    intro a b ab hb h
    let i₁ : Fin G := ⟨a, (ab.trans_lt hb).trans_le le⟩
    let i₂ : Fin G := ⟨b,hb.trans_le le⟩
    exact (v.buyer_ok i j i₁ ((elig i₁).mpr (ab.trans_lt hb))).mpr (buyer_accepts_lower (slope i j)
      (show i₁.castSucc ≤ i₂.castSucc from ab) ((v.buyer_ok i j i₂ ((elig i₂).mpr hb)).mp h))) (by
    intro a b ab hb h
    let i₁ : Fin G := ⟨a, (ab.trans_lt hb).trans_le le⟩
    let i₂ : Fin G := ⟨b,hb.trans_le le⟩
    exact (v.site_ok i j i₂ ((elig i₂).mpr hb)).mpr (site_accepts_higher
      (show i₁.castSucc ≤ i₂.castSucc from ab) ((v.site_ok i j i₁ ((elig i₁).mpr (ab.trans_lt hb))).mp h)))
  refine ⟨ordered,high.trans le,?_⟩
  intro z
  by_cases hz : z.val < n
  · have e := (elig z).mpr hz
    exact (exactTest z.val hz).trans (by rw [v.buyer_ok _ _ _ e,v.site_ok _ _ _ e,← blocks_iff_accepts, and_iff_right e])
  · constructor
    · intro h
      exact (hz (h.2.trans_le high)).elim
    · intro h
      exact (hz ((elig z).mp h.1)).elim
def table (v : View g red X) := List.ofFn fun i => List.ofFn fun j => bounds v i j
def cell (B : List (List (ℕ × ℕ))) (i j : ℕ) := (B[i]?.getD [])[j]?.getD (0,0)
theorem cell_table (v : View g red X) (i : Fin k) (j : Fin m) :
    cell (table v) i.val j.val = bounds v i j := by
  simp [cell,table]
theorem avoids_selection (v : View g red X) (grid : 0<G) (slope : ∀ i j, 0≤g.slope i j)
    {Q : Selection} {σ t : ℚ} (stable : Stable g Fin.val Fin.val red (selected Q) σ t X)
    (i : Fin k) (j : Fin m) :
    let b := bounds v i j
    b.1 ≤ b.2 ∧ b.2 ≤ G ∧ ∀ z ∈ row Q i.val j.val, ¬(b.1 ≤ z ∧ z < b.2) := by
  obtain ⟨ord,hi,exactQuote⟩ := bounds_spec v grid slope i j
  refine ⟨ord,hi,?_⟩
  intro z mem inRange
  let idx : Fin G := ⟨z,inRange.2.trans_le hi⟩
  obtain ⟨e,blocker⟩ := (exactQuote idx).mp inRange
  apply stable.stable _ _ blocker
  apply (book g Fin.val Fin.val red (selected Q)).mem_retainedRecords.mpr
  exact (retained_real ..).mpr ⟨e,Or.inr (decide_eq_true mem)⟩
end Extraction
end

-- GridMachine

end BidGrouping
