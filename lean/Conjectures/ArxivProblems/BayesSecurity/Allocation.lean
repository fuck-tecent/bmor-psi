import Conjectures.ArxivProblems.BayesSecurity.Routing

/- Adapted for Goldbach from Open Math Agents PR 167719 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

namespace BidMarket

section
namespace QuotaMarket
open QuotaComparison BigOperators ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP)
abbrev Sweep := OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H1
def Static : Prop := ∃ F : Input × ℚ → List ℚ, IsPolyTime F ∧
  ∀ z (h : Valid z) t, 0 ≤ t → Good h t (edgeVal (F (z,t)))
def mass (z : Input) (x : List ℚ) :=
  BudgetPadding.total (bids z).length fun e =>
    if decide (z.1 ≤ ((bids z)[e]?.getD (0,0,0)).1) then x[e]?.getD 0 else 0
theorem mass_eq {z} (h : Valid z) (x : List ℚ) :
    mass z x = purchase (l h) (privateAt z) (edgeVal x) := by
  simp [mass,BudgetPadding.total_eq,purchase_edges,privateAt,l,buyer,edgeVal]
  apply Finset.sum_congr rfl
  intro i _
  by_cases le : z.1 ≤ (bids z)[i.val].1 <;> simp [le]
theorem mass_cost : IsPolyTime (fun p : Input × List ℚ => mass p.1 p.2) := by
  have z := isPolyTime_fst (α:=Input) (β:=List ℚ)
  have b := fstP (sndP (sndP (sndP z)))
  have e := isPolyTime_snd (α:=Input × List ℚ) (β:=ℕ)
  have edge := getP ((0,0,0):Bid) (BudgetPadding.left b) e
  have priv := isPolyTime_comp (isPolyTime_pair (BudgetPadding.left (fstP z)) (fstP edge)) isPolyTime_leNat
  have x := getP (0:ℚ) (BudgetPadding.left (isPolyTime_snd (α:=Input) (β:=List ℚ))) e
  exact BudgetPadding.sumP (BoundedMachine.idsP b) (isPolyTime_ite priv x (isPolyTime_const (0:ℚ)))
noncomputable def prec : Polynomial ℕ := 6*(Polynomial.X+1)^2
theorem precision (z : Input) :
    let M := 2^prec.eval (L z)
    U z ≤ M ∧ ((bids z).length+1).factorial*(B z)^((bids z).length+1) ≤ M := by
  let n := (bids z).length+1
  have cap : n ≤ L z+1 := Nat.succ_le_succ (size z)
  have fac : n.factorial ≤ 2^(n*n) := calc
    _ ≤ n^n := Nat.factorial_le_pow _
    _ ≤ (2^n)^n := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
    _ = _ := (pow_mul ..).symm
  have exp : prec.eval (L z)=6*(L z+1)^2 := by simp [prec]
  rw [exp]
  constructor
  · change 4*(2^(L z))^3 ≤ _
    rw [← pow_mul,show 4=2^2 by decide,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · change n.factorial*(2^(L z))^n ≤ _
    calc
      _ ≤ 2^(n*n)*(2^L z)^n := Nat.mul_le_mul_right _ fac
      _ = 2^(n*n+L z*n) := by simp only [pow_add,pow_mul]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith only [Nat.mul_le_mul cap cap,Nat.mul_le_mul_left (L z) cap]
/-- Total private mass at a specified pressure, with existence of a stable
allocation realizing the reported mass on valid queries. -/
def StaticValue := ∃ v : Input × ℚ → ℚ, IsPolyTime v ∧ ∀ z (h : Valid z) t, 0 ≤ t →
  ∃ x : Edge z → ℚ, Good h t x ∧ purchase (l h) (privateAt z) x=v (z,t)
/-- Recovery at a supplied contact pressure. Only feasible contacts are promised. -/
def ContactRecovery := ∃ R : Input × ℚ → List ℚ, IsPolyTime R ∧ ∀ z (h : Valid z) t, 0 ≤ t →
  (∃ x : Edge z → ℚ, Good h t x ∧ purchase (l h) (privateAt z) x=target z) →
  Good h t (edgeVal (R (z,t))) ∧ mass z (R (z,t))=target z
theorem value_and_recovery (stat : Static) : StaticValue ∧ ContactRecovery := by
  obtain ⟨F,cost,spec⟩ := stat
  refine ⟨⟨fun p => mass p.1 (F p),isPolyTime_comp (g:=fun p : Input × List ℚ => mass p.1 p.2) (isPolyTime_pair isPolyTime_fst cost) mass_cost,
    fun z h t ht => ⟨_,spec z h t ht,(mass_eq h _).symm⟩⟩,F,cost,?_⟩
  rintro z h t ht ⟨x,stable,contact⟩
  have ok := spec z h t ht
  exact ⟨ok,(mass_eq h _).trans ((private_unique (strict_left h) (strict_right h)
    (nonneg h) ok stable _).trans contact)⟩
theorem value_cut {v : Input × ℚ → ℚ}
    (sv : ∀ z (h : Valid z) t, 0 ≤ t → ∃ x : Edge z → ℚ, Good h t x ∧ purchase (l h) (privateAt z) x=v (z,t))
    {z : Input} (h : Valid z) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ ((2^prec.eval (L z):ℕ):ℚ) ∧ q.den ≤ 2^prec.eval (L z) ∧
      v (z,q)=target z ∧ ∀ t, 0 ≤ t → (v (z,t) ≤ target z ↔ t ≤ q) := by
  classical
  let F (t : ℚ) := if ht : 0 ≤ t then (sv z h t ht).choose else fun _ => 0
  have spec (t : ℚ) (ht : 0 ≤ t) : Good h t (F t) ∧ purchase (l h) (privateAt z) (F t)=v (z,t) := by
    simpa [F,ht] using (sv z h t ht).choose_spec
  have one : 1 ≤ B z := Nat.one_le_two_pow
  have bound : B z ≤ U z := by
    change B z ≤ 4*(B z)^3
    nlinarith [Nat.pow_le_pow_left one 2,Nat.mul_le_mul_left (B z) (Nat.pow_le_pow_left one 2)]
  obtain ⟨q,lo,hi,den,atq,cut⟩ := static_contact (l h) (r h) _ _ (strict_left h) (strict_right h)
    (supplyAt z) (rateAt z) (nonneg h) (privateAt z) (target z) (U z) (B z) one
    (fun i => (supply_size z i).2) (rate_size z) (target_size z).2 F (fun t ht => (spec t ht).1)
    (fun t ht _ e => (edge_bound (spec t ht).1 e).trans (by exact_mod_cast bound))
    (by rw [purchase_zero (spec 0 le_rfl).1]; exact h.pos.le) (end_purchase (spec _ (Nat.cast_nonneg _)).1)
  exact ⟨q,lo,hi.trans (by exact_mod_cast (precision z).1),den.trans (precision z).2,
    (spec q lo).2.symm.trans atq,fun t ht => (spec t ht).2 ▸ cut t ht⟩
theorem sweep_of_values (hv : StaticValue) (hr : ContactRecovery) : Sweep := by
  obtain ⟨v,vc,sv⟩ := hv
  obtain ⟨R,rc,sr⟩ := hr
  let dec (p : Input × ℚ) := decide (v p ≤ target p.1)
  have dc : IsPolyTime dec := PinWalk.ratLeP vc (sndP (sndP (sndP (sndP isPolyTime_fst))))
  obtain ⟨search,sc,ss⟩ := EndpointSearch.search_verified dec prec dc
  refine ⟨fun z => (search z,R (z,search z)),isPolyTime_pair sc (isPolyTime_comp (isPolyTime_pair isPolyTime_id sc) rc),?_⟩
  intro nR bu si es T
  dsimp only
  intro bpos spos idx prefs tp high
  let z : Input := (nR,bu,si,es,T)
  have h : Valid z := ⟨bpos,spos,idx,prefs,tp,high⟩
  obtain ⟨q,lo,hi,den,atq,cut⟩ := value_cut sv h
  have result := ss z q lo hi den (fun t ht _ => by simpa only [dec,decide_eq_true_eq] using cut t ht)
  change search z = q at result
  obtain ⟨x,hx,mx⟩ := sv z h q lo
  obtain ⟨ok,mt⟩ := sr z h q lo ⟨x,hx,mx.trans atq⟩
  change 0 ≤ search z ∧ _
  rw [result]
  let f := edgeVal (z:=z) (R (z,q))
  have sumL (i : Fin bu.length) : (∑ e : Edge z, if buyer z e=i.val then f e else 0)=used (l h) f i := by
    unfold used
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : buyer z e=i.val
    · rw [ite_eq_left he,ite_eq_left (show l h e=i from Fin.ext he)]
    · rw [ite_eq_right he,ite_eq_right (show l h e≠i from fun eqn => he (congrArg Fin.val eqn))]
  have sumR (j : Fin si.length) : (∑ e : Edge z, if site z e=j.val then f e else 0)=used (r h) f j := by
    unfold used
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : site z e=j.val
    · rw [ite_eq_left he,ite_eq_left (show r h e=j from Fin.ext he)]
    · rw [ite_eq_right he,ite_eq_right (show r h e≠j from fun eqn => he (congrArg Fin.val eqn))]
  refine ⟨lo,ok.1,?_,?_,?_,?_⟩
  · intro i
    by_cases lt : i<bu.length
    · change (∑ e : Edge z, if buyer z e=i then f e else 0) ≤ bu[i]?.getD 0
      rw [sumL ⟨i,lt⟩,List.getElem?_eq_getElem lt]
      exact ok.2.1 ⟨i,lt⟩
    · have off (e : Edge z) : buyer z e ≠ i := by have b := (h.indices e).1; change buyer z e<bu.length at b; omega
      change (∑ e : Edge z, if buyer z e=i then f e else 0) ≤ bu[i]?.getD 0
      simp [off,List.getElem?_eq_none (by omega : bu.length ≤ i)]
  · intro j
    by_cases lt : j<si.length
    · change (∑ e : Edge z, if site z e=j then f e else 0) ≤ q*si[j]?.getD 0
      rw [sumR ⟨j,lt⟩,List.getElem?_eq_getElem lt]
      exact ok.2.2.1 ⟨j,lt⟩
    · have off (e : Edge z) : site z e ≠ j := by have b := (h.indices e).2; change site z e<si.length at b; omega
      change (∑ e : Edge z, if site z e=j then f e else 0) ≤ q*si[j]?.getD 0
      simp [off,List.getElem?_eq_none (by omega : si.length ≤ j)]
  · change (∑ e : Edge z, if z.1 ≤ buyer z e then f e else 0)=target z
    calc
      _ = purchase (l h) (privateAt z) f := by
        rw [purchase_edges]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : z.1 ≤ buyer z e <;> simp [privateAt,l,he]
      _ = _ := (mass_eq h _).symm.trans mt
  · intro e
    rcases ok.2.2.2 e with left|right
    · left
      refine ⟨?_,fun d same lt => left.2 d (Fin.ext same) lt⟩
      change (∑ k : Edge z, if buyer z k=buyer z e then f k else 0)=bu[buyer z e]?.getD 0
      apply (sumL (l h e)).trans
      rw [List.getElem?_eq_getElem (show buyer z e < bu.length from (h.indices e).1)]
      exact left.1
    · right
      refine ⟨?_,fun d same lt => right.2 d (Fin.ext same) lt⟩
      change (∑ k : Edge z, if site z k=site z e then f k else 0)=q*si[site z e]?.getD 0
      apply (sumR (r h e)).trans
      rw [List.getElem?_eq_getElem (show site z e < si.length from (h.indices e).2)]
      exact right.1
theorem sweep_of_static (h : Static) : Sweep :=
  sweep_of_values (value_and_recovery h).1 (value_and_recovery h).2
end QuotaMarket
end

-- Kintali.QuotaSweep.Endpoints
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] [Fintype E] (K : Book B S E)
def initial (mass : B → ℚ) : Record B S E → ℚ
  | .inl _ => 0
  | .inr (.inl b) => mass b
  | .inr (.inr _) => 0
theorem initial_stable (rate : S → ℚ) {mass : B → ℚ} (hm : ∀ b, 0 ≤ mass b) :
    K.market.StableOn K.retainedRecords (quota rate mass 0) (initial mass) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (e | b | s) <;> simp [initial, hm]
  · rintro (b | s) <;>
      simp [Fintype.sum_sum_type, initial, K.ends_outside, quota]
  · rintro (e | b | s) he hpos
    · simp [initial] at hpos
    · change (K.market.ends (outside b)).card = 2 at he
      simp [K.ends_outside] at he
    · simp [initial] at hpos
  · intro r hr hb
    obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hr
    have hsite : Sum.inr (K.site e) ∈ K.market.ends (bid e) := by simp
    obtain ⟨f, hf, _, hp⟩ := hb.2 (.inr (K.site e)) hsite
    rcases f with f | b | s
    · simp [initial] at hp
    · change Sum.inr (K.site e) ∈ K.market.ends (outside b) at hf
      simp [K.ends_outside] at hf
    · simp [initial] at hp
/-- The budget variable is the sum of private outside balances. The paper's
target for it is `σ*r`, since total purchased private mass is `σ*(m₊-r)`. -/
def privateOutside (privateBuyers : Finset B) (x : Record B S E → ℚ) : ℚ :=
  ∑ b ∈ privateBuyers, x (outside b)
omit [Fintype E] in
theorem privateOutside_move (p : Finset B) (x : Record B S E → ℚ)
    (q : Vertex B S → ℚ) (δ : ℚ) :
    privateOutside p (K.move x q δ) = privateOutside p x +
      δ * privateOutside p (K.direction x q) := by
  simp [privateOutside, move, Finset.sum_add_distrib, Finset.mul_sum]
theorem outside_antitone {x y : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ}
    {t u : ℚ} (hr : ∀ s, 0 ≤ rate s) (htu : t ≤ u)
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hy : K.market.StableOn K.retainedRecords (quota rate mass u) y) (b : B) :
    y (outside b) ≤ x (outside b) := by
  rw [quota_eq_pressureQuota] at hx hy
  let isSite : Vertex B S → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hside (e : Record B S E) (he : (K.market.ends e).card = 2) :
      (∑ v ∈ K.market.ends e, Market.side isSite v) = 0 := by
    rcases e with e | b | s
    · change (∑ v ∈ K.market.ends (bid e), Market.side isSite v) = 0
      simp [K.ends_bid, Market.side, isSite]
    · change (K.market.ends (outside b)).card = 2 at he
      simp [K.ends_outside] at he
    · change (K.market.ends (vacancy s)).card = 2 at he
      simp [K.ends_vacancy] at he
  have hinj (v : Vertex B S) : 0 ≤ injection rate v := by cases v <;> simp [injection, hr]
  have hout (b : B) (e : Record B S E) (he : e ∈ ({outside b} : Finset _)) :
      ∃ v, isSite v = false ∧ K.market.ends e = {v} := by
    obtain rfl := Finset.mem_singleton.mp he
    exact ⟨.inl b, rfl, K.ends_outside b⟩
  simpa [Market.coverage] using
    (Market.coverage_antitone hside hinj htu (by decide : (0 : ℚ) < 1) hout hy hx b)
theorem privateOutside_antitone {p : Finset B} {x y : Record B S E → ℚ}
    {rate : S → ℚ} {mass : B → ℚ} {t u : ℚ}
    (hr : ∀ s, 0 ≤ rate s) (htu : t ≤ u)
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x)
    (hy : K.market.StableOn K.retainedRecords (quota rate mass u) y) :
    privateOutside p y ≤ privateOutside p x :=
  Finset.sum_le_sum fun b _ => K.outside_antitone hr htu hx hy b
/-- Purchases of all ordinary bids at a site. -/
def sitePurchases (s : S) (x : Record B S E → ℚ) : ℚ :=
  ∑ e : E, if K.site e = s then x (bid e) else 0
theorem vacancy_balance {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (s : S) :
    K.sitePurchases s x + x (vacancy s) = rate s * t := by
  have h := hx.balance (.inr s)
  simpa [Fintype.sum_sum_type, sitePurchases, K.ends_bid, K.ends_outside, K.ends_vacancy,
    quota, eq_comm] using h
theorem buyer_balance {x : Record B S E → ℚ} {rate : S → ℚ} {mass : B → ℚ} {t : ℚ}
    (hx : K.market.StableOn K.retainedRecords (quota rate mass t) x) (b : B) :
    (∑ e : E, if K.buyer e = b then x (bid e) else 0) + x (outside b) = mass b := by
  have h := hx.balance (.inl b)
  simpa [Fintype.sum_sum_type, K.ends_bid, K.ends_outside, K.ends_vacancy, quota, eq_comm] using h
end Kintali.QuotaSweep.Book
end

-- Kintali.QuotaSweep.Run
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
/-- Build the association list eagerly; the next state holds only this table. -/
 def snapshot (x : Record B S E → ℚ) : List (Record B S E × ℚ) :=
  K.records.map fun e => (e, x e)
local instance : BEq (Record B S E) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Record B S E) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl
/-- Taking the completed table as a data argument avoids an incomplete
application from postponing the table construction until every lookup. -/
 def saved (t : ℚ) (entries : List (Record B S E × ℚ)) : State B S E :=
  ⟨t, fun e => (entries.lookup e).getD 0⟩
@[simp] theorem saved_pressure (t : ℚ) (entries : List (Record B S E × ℚ)) :
    (saved t entries).pressure = t := rfl
@[simp] theorem snapshot_eq (t : ℚ) (x : Record B S E → ℚ) :
    (saved t (K.snapshot x)).allocation = x := by
  funext e
  simp [saved, snapshot, List.lookup_graph x (K.complete e)]
variable [Fintype B] [Fintype S]
def segment (P : Parameters B S) (z : State B S E) (δ : ℚ) : State B S E :=
  saved (z.pressure + δ * K.speed z.allocation)
    (K.snapshot (K.move z.allocation (K.through z.allocation P.rate) δ))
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
/-- Run from a pressure below the upper endpoint with the private outside
total above target. A budget tie stops before processing further cycles. -/
def run (P : Parameters B S) : ℕ → State B S E → State B S E
  | 0, z => z
  | fuel + 1, z =>
    let finish := K.segment P z (K.duration z.allocation P.rate z.pressure P.upper)
    if privateOutside P.privateBuyers finish.allocation ≤ P.target then
      K.segment P z (K.budgetTime P z)
    else if P.upper ≤ finish.pressure then finish
    else run P fuel finish
def firstContact (P : Parameters B S) [Fintype E] : State B S E :=
  K.run P (Fintype.card (Record B S E) + 1) ⟨0, initial P.mass⟩
variable [Fintype E]
def Feasible (P : Parameters B S) (z : State B S E) : Prop :=
  K.market.StableOn K.retainedRecords (quota P.rate P.mass z.pressure) z.allocation
theorem feasible_segment {P : Parameters B S} {z : State B S E} (hz : K.Feasible P z)
    (hr : ∀ s, 0 ≤ P.rate s) {δ : ℚ} (hδ : 0 ≤ δ)
    (hle : δ ≤ K.duration z.allocation P.rate z.pressure P.upper) :
    K.Feasible P (K.segment P z δ) := by
  simpa [Feasible, segment] using K.stable_segment hz hr hδ hle
structure SweepResult (P : Parameters B S) (start finish : State B S E) : Prop where
  stable : K.Feasible P finish
  advances : start.pressure ≤ finish.pressure
  bounded : finish.pressure ≤ P.upper
  budget : P.target ≤ privateOutside P.privateBuyers finish.allocation
  stops : privateOutside P.privateBuyers finish.allocation = P.target ∨ finish.pressure = P.upper
  first : ∀ (y : State B S E), K.Feasible P y → y.pressure < finish.pressure →
    P.target < privateOutside P.privateBuyers y.allocation
theorem crossing_first {P : Parameters B S} {z : State B S E} {δ : ℚ}
    (hz : K.Feasible P z) (hr : ∀ s, 0 ≤ P.rate s)
    (hstart : P.target < privateOutside P.privateBuyers z.allocation)
    (hle : δ ≤ K.duration z.allocation P.rate z.pressure P.upper) (hs : K.budgetSlope P z < 0)
    (hc : privateOutside P.privateBuyers (K.segment P z δ).allocation = P.target)
    (y : State B S E) (hy : K.Feasible P y)
    (ht : y.pressure < (K.segment P z δ).pressure) :
    P.target < privateOutside P.privateBuyers y.allocation := by
  by_cases h : y.pressure ≤ z.pressure
  · exact hstart.trans_le (K.privateOutside_antitone hr h hy hz)
  · have htime := lt_of_not_ge h
    have hspeed : K.speed z.allocation = 1 := by
      by_cases hcycle : K.hasCycle z.allocation = true
      · simp [segment, speed, hcycle] at ht
        exact False.elim (ht.asymm htime)
      · simp [speed, hcycle]
    simp only [segment, saved_pressure, hspeed, mul_one] at ht
    let u := y.pressure - z.pressure
    have hu : 0 ≤ u := sub_nonneg.mpr htime.le
    have hud : u < δ := by dsimp [u]; linarith
    have hmid := K.feasible_segment hz hr hu (hud.le.trans hle)
    have heq : (K.segment P z u).pressure = y.pressure := by simp [segment, hspeed, u]
    have hcompare := K.privateOutside_antitone (p := P.privateBuyers) hr heq.ge hy hmid
    rw [K.budget_affine] at hc hcompare
    linarith [mul_lt_mul_of_neg_right hud hs]
/-- The full event count includes one final segment for the upper pressure or budget. -/
theorem run_spec (P : Parameters B S) (hr : ∀ s, 0 ≤ P.rate s)
    (fuel : ℕ) (z : State B S E) (hz : K.Feasible P z)
    (ht : z.pressure < P.upper) (hb : P.target < privateOutside P.privateBuyers z.allocation)
    (hcount : (K.remaining z.allocation).card < fuel) :
    K.SweepResult P z (K.run P fuel z) := by
  induction fuel generalizing z with
  | zero => omega
  | succ n ih =>
    let δ := K.duration z.allocation P.rate z.pressure P.upper
    let finish := K.segment P z δ
    have hw := fun b => K.worst_positive_of_flow (x := z.allocation) hr (b := b)
    have hd : 0 < δ := K.duration_pos hw ht
    have hsf : K.Feasible P finish := K.feasible_segment hz hr hd.le le_rfl
    have hspeed : 0 ≤ K.speed z.allocation := by unfold speed; split <;> decide
    have hadv : z.pressure ≤ finish.pressure := le_add_of_nonneg_right (mul_nonneg hd.le hspeed)
    have hcap : finish.pressure ≤ P.upper := K.pressure_le_upper ht.le
    change K.SweepResult P z (if privateOutside P.privateBuyers finish.allocation ≤ P.target then
      K.segment P z (K.budgetTime P z) else if P.upper ≤ finish.pressure then finish
      else K.run P n finish)
    split
    · rename_i hcross
      obtain ⟨hu, hle, hs, heq⟩ := K.crossing_time hd hb hcross
      refine ⟨K.feasible_segment hz hr hu.le hle, le_add_of_nonneg_right (mul_nonneg hu.le hspeed),
        ?_, heq.ge, Or.inl heq, K.crossing_first hz hr hb hle hs heq⟩
      exact (add_le_add_right (mul_le_mul_of_nonneg_right hle hspeed) z.pressure).trans hcap
    · rename_i hmiss
      have hmore := lt_of_not_ge hmiss
      split
      · rename_i hupper
        refine ⟨hsf, hadv, hcap, hmore.le, Or.inr (le_antisymm hcap hupper), ?_⟩
        intro y hy hlt
        exact hmore.trans_le (K.privateOutside_antitone hr hlt.le hy hsf)
      · rename_i hbelow
        have hbelow' := lt_of_not_ge hbelow
        have he := (K.upper_or_exhaustion z.allocation P.rate z.pressure P.upper).resolve_left
          hbelow'.ne
        obtain ⟨b, hrate, hzero⟩ := he
        have hnew := K.move_purchases (x := z.allocation) (K.through_nonneg hr z.allocation) hd.le
        have hlt : (K.remaining finish.allocation).card < (K.remaining z.allocation).card := by
          simpa [finish, segment] using K.remaining_card_lt hnew (hw b hrate) hzero
        have subrun := ih finish hsf hbelow' hmore (by omega)
        exact ⟨subrun.stable, hadv.trans subrun.advances, subrun.bounded, subrun.budget, subrun.stops, subrun.first⟩
theorem firstContact_spec {P : Parameters B S} (hr : ∀ s, 0 ≤ P.rate s)
    (hm : ∀ b, 0 ≤ P.mass b) (hu : 0 < P.upper)
    (hb : P.target < ∑ b ∈ P.privateBuyers, P.mass b) :
    K.SweepResult P ⟨0, initial P.mass⟩ (K.firstContact P) :=
  K.run_spec P hr _ _ (K.initial_stable P.rate hm) hu hb
    (Nat.lt_succ_of_le (Finset.card_le_univ _))
end Book
end Kintali.QuotaSweep
end

-- Kintali.QuotaSweep.Contact
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] [Fintype E] (K : Book B S E)
/-- A stable allocation in the same restriction at every nonnegative rational pressure. -/
def atPressure (rate : S → ℚ) (mass : B → ℚ) (t : ℚ) : Record B S E → ℚ :=
  if 0 < t then (K.firstContact ⟨rate, mass, ∅, t, -1⟩).allocation else initial mass
theorem atPressure_stable {rate : S → ℚ} {mass : B → ℚ} (hr : ∀ s, 0 ≤ rate s)
    (hm : ∀ b, 0 ≤ mass b) {t : ℚ} (ht : 0 ≤ t) :
    K.market.StableOn K.retainedRecords (quota rate mass t) (K.atPressure rate mass t) := by
  by_cases hp : 0 < t
  · let P : Parameters B S := ⟨rate, mass, ∅, t, -1⟩
    have h := K.firstContact_spec (P := P) hr hm hp (by simp [P])
    have hu := h.stops.resolve_left (by simp [privateOutside, P])
    have hs := h.stable
    unfold Feasible at hs
    rw [hu] at hs
    simpa [atPressure, hp, P] using hs
  · have he := le_antisymm (le_of_not_gt hp) ht
    subst t
    simpa [atPressure] using K.initial_stable rate hm
end Kintali.QuotaSweep.Book
end

-- StaticBook
section
namespace StaticBook
open QuotaMarket QuotaComparison Kintali Kintali.QuotaSweep
abbrev Buyers (z : Input) := Fin (buys z).length
abbrev Sites (z : Input) := Fin (rates z).length
abbrev V (z : Input) := Vertex (Buyers z) (Sites z)
abbrev R (z : Input) := Record (Buyers z) (Sites z) (Edge z)
def ceiling (z : Input) := (Finset.univ.sup (rank z))+1
theorem rank_lt (z : Input) (e : Edge z) : rank z e < ceiling z :=
  Nat.lt_succ_of_le (Finset.le_sup (f:=rank z) (Finset.mem_univ e))
def ends {z : Input} (h : Valid z) : R z → Finset (V z)
  | .inl e => {.inl (l h e), .inr (r h e)}
  | .inr v => {v}
def priority (z : Input) : V z → R z → ℕ
  | .inl _, .inl e => rank z e
  | .inr _, .inl e => e.val
  | .inl _, .inr _ => ceiling z
  | .inr _, .inr _ => (bids z).length
theorem left_mem {z} (h : Valid z) (b : Buyers z) (e : Edge z) :
    Sum.inl b ∈ ends h (bid e) ↔ b=l h e := by simp [ends]
theorem right_mem {z} (h : Valid z) (s : Sites z) (e : Edge z) :
    Sum.inr s ∈ ends h (bid e) ↔ s=r h e := by simp [ends]
theorem lower {z} (v w : V z) (e : Edge z) :
    priority z v (bid e)<priority z v (.inr w) := by
  cases v with
  | inl b => exact rank_lt z e
  | inr s => exact e.isLt
def market {z} (h : Valid z) : Market (V z) (R z) where
  ends := ends h
  rank := priority z
  degree := by rintro (e|v) <;> simp [ends]
  rank_injective := by
    rintro v (e|i) (f|j) he hf eqn
    · apply congrArg Sum.inl
      cases v with
      | inl b => exact strict_left h e f (((left_mem h _ _).mp he).symm.trans ((left_mem h _ _).mp hf)) eqn
      | inr s => exact Fin.ext eqn
    · exact False.elim ((lower v j e).ne eqn)
    · exact False.elim ((lower v i f).ne eqn.symm)
    · simp only [ends,Finset.mem_singleton] at he hf
      exact congrArg Sum.inr (he.symm.trans hf)
  slack_last := by
    rintro (e|i) deg v hv (f|j) hf ne
    · simp [ends] at deg
    · simp [ends] at deg
    · exact lower v i f
    · simp only [ends,Finset.mem_singleton] at hv hf
      exact False.elim (ne (congrArg Sum.inr (hf.symm.trans hv)))
def records (z : Input) : List (R z) :=
  (List.finRange (bids z).length).map Sum.inl ++
  (List.finRange (buys z).length).map (Sum.inr ∘ Sum.inl) ++
  (List.finRange (rates z).length).map (Sum.inr ∘ Sum.inr)
def book {z} (h : Valid z) : Book (Buyers z) (Sites z) (Edge z) where
  market := market h
  buyer := l h
  site := r h
  ends_bid := fun _ => rfl
  ends_outside := fun _ => rfl
  ends_vacancy := fun _ => rfl
  records := records z
  complete := by rintro (e|b|s) <;> simp [records]
  retained := Finset.univ
theorem project {z} (h : Valid z) {t : ℚ} {x : R z → ℚ}
    (ok : (market h).StableOn (book h).retainedRecords (Book.quota (rateAt z) (supplyAt z) t) x) :
    Good h t (fun e => x (bid e)) := by
  have buy (b : Buyers z) : used (l h) (fun e => x (bid e)) b+x (outside b)=supplyAt z b :=
    (book h).buyer_balance ok b
  have sell (s : Sites z) : used (r h) (fun e => x (bid e)) s+x (vacancy s)=t*rateAt z s := by
    rw [mul_comm]; exact (book h).vacancy_balance ok s
  refine ⟨fun e => ok.nonneg _,fun b => (le_add_of_nonneg_right (ok.nonneg _)).trans_eq (buy b),
    fun s => (le_add_of_nonneg_right (ok.nonneg _)).trans_eq (sell s),?_⟩
  intro e
  have no := ok.stable (bid e) ((book h).mem_retainedRecords.mpr (Finset.mem_univ e))
  have reject : ¬(market h).Accepts x (.inl (l h e)) (bid e) ∨ ¬(market h).Accepts x (.inr (r h e)) (bid e) := by
    by_contra! both
    apply no
    refine ⟨(book h).bid_degree e,?_⟩
    intro v hv
    change v ∈ ends h (bid e) at hv
    simp only [ends, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact both.1
    · exact both.2
  rcases reject with hb|hs
  · left
    have hz : x (outside (l h e))=0 := le_antisymm (le_of_not_gt (fun hp => hb ⟨outside (l h e),Finset.mem_singleton_self _,rank_lt z e,hp⟩)) (ok.nonneg _)
    refine ⟨by simpa only [hz,add_zero] using buy (l h e),?_⟩
    intro d he lt
    exact le_antisymm (le_of_not_gt (fun hp => hb ⟨bid d,(left_mem h _ _).mpr he.symm,lt,hp⟩)) (ok.nonneg _)
  · right
    have hz : x (vacancy (r h e))=0 := le_antisymm (le_of_not_gt (fun hp => hs ⟨vacancy (r h e),Finset.mem_singleton_self _,e.isLt,hp⟩)) (ok.nonneg _)
    refine ⟨by simpa only [hz,add_zero] using sell (r h e),?_⟩
    intro d he lt
    exact le_antisymm (le_of_not_gt (fun hp => hs ⟨bid d,(right_mem h _ _).mpr he.symm,lt,hp⟩)) (ok.nonneg _)
end StaticBook
end

-- StochasticGames.Precision
section
namespace StochasticGames
namespace Precision
/-- A scale clears a rational constant when the scaled value is an integer. -/
def Clears (D : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, (D : ℚ) * q = (z : ℚ)
theorem Clears.zero (D : ℕ) : Clears D 0 := ⟨0, by simp⟩
theorem Clears.one (D : ℕ) : Clears D 1 := ⟨D, by simp⟩
theorem Clears.add {D : ℕ} {a b : ℚ} (ha : Clears D a) (hb : Clears D b) :
    Clears D (a + b) := by
  obtain ⟨p, pEq⟩ := ha
  obtain ⟨q, qEq⟩ := hb
  exact ⟨p + q, by rw [mul_add, pEq, qEq, Int.cast_add]⟩
theorem Clears.sub {D : ℕ} {a b : ℚ} (ha : Clears D a) (hb : Clears D b) :
    Clears D (a - b) := by
  obtain ⟨p, pEq⟩ := ha
  obtain ⟨q, qEq⟩ := hb
  exact ⟨p - q, by rw [mul_sub, pEq, qEq, Int.cast_sub]⟩
/-- A single integer scale computed from the literal input constants. -/
def denominator (constants : List ℚ) : ℕ :=
  (constants.map Rat.den).prod
theorem denominator_pos (constants : List ℚ) : 0 < denominator constants := by
  induction constants with
  | nil => decide
  | cons head tail ih =>
      exact Nat.mul_pos head.den_pos ih
theorem divides_denominator {q : ℚ} {constants : List ℚ} (member : q ∈ constants) :
    q.den ∣ denominator constants := by
  induction constants with
  | nil => simp at member
  | cons head tail ih =>
      change q.den ∣ head.den * denominator tail
      rcases List.mem_cons.mp member with equals | inTail
      · subst head
        exact dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (ih inTail) _
theorem denominator_clears {q : ℚ} {constants : List ℚ} (member : q ∈ constants) :
    Clears (denominator constants) q := by
  obtain ⟨k, factorization⟩ := divides_denominator member
  refine ⟨q.num * (k : ℤ), ?_⟩
  rw [factorization, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc
    (q.den : ℚ) * (k : ℚ) * q = (q * (q.den : ℚ)) * (k : ℚ) := by ring
    _ = (q.num : ℚ) * (k : ℚ) := by rw [q.mul_den_eq_num]
end Precision
end StochasticGames
end

-- Kintali.QuotaSweep.Arithmetic
section
open scoped BigOperators
open StochasticGames.Precision
namespace Kintali.QuotaSweep.Arithmetic
theorem clears_multiple {d : ℕ} {x : ℚ} (h : Clears d x) (c : ℕ) : Clears (d*c) x := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i * (c : ℤ), ?_⟩
  push_cast
  calc
    _ = ((d : ℚ) * x) * c := by ring
    _ = _ := by rw [hi]
theorem clears_mul {d e : ℕ} {x y : ℚ} (hx : Clears d x) (hy : Clears e y) :
    Clears (d*e) (x*y) := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  refine ⟨i*j, ?_⟩
  push_cast
  calc
    _ = ((d : ℚ)*x)*((e : ℚ)*y) := by ring
    _ = _ := by rw [hi,hj]
theorem denominator_dvd {d : ℕ} {x : ℚ} (hd : 0 < d) (hx : Clears d x) : x.den ∣ d := by
  obtain ⟨i, hi⟩ := hx
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he : x = (i : ℚ) / d := (eq_div_iff hd').mpr (by simpa [mul_comm] using hi)
  rw [he]
  have h := Rat.den_dvd i (d : ℤ)
  exact_mod_cast (by simpa [Rat.divInt_eq_div] using h :
    (((i : ℚ) / (d : ℚ)).den : ℤ) ∣ (d : ℤ))
/-- A common scale and a uniform bound for integer numerators on that scale. -/
def Bounded (D N : ℕ) (q : ℚ) : Prop := Clears D q ∧ |(D : ℚ)*q| ≤ N
theorem bounded_zero (D N : ℕ) : Bounded D N 0 := ⟨Clears.zero D, by simp⟩
theorem bounded_mono {D N M : ℕ} {q : ℚ} (h : Bounded D N q) (hle : N ≤ M) :
    Bounded D M q := ⟨h.1, h.2.trans (by exact_mod_cast hle)⟩
theorem bounded_neg {D N : ℕ} {q : ℚ} (h : Bounded D N q) : Bounded D N (-q) :=
  ⟨by simpa using (Clears.zero D).sub h.1, by simpa using h.2⟩
theorem bounded_sub {D M N : ℕ} {x y : ℚ} (hx : Bounded D M x) (hy : Bounded D N y) :
    Bounded D (M+N) (x-y) := by
  refine ⟨hx.1.sub hy.1, ?_⟩
  rw [mul_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add hx.2 hy.2)
theorem clears_sum {A : Type*} {D : ℕ} (s : Finset A) {f : A → ℚ}
    (h : ∀ a ∈ s, Clears D (f a)) : Clears D (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Clears.zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih (fun b hb => h b (by simp [hb])))
theorem bounded_sum {A : Type*} {D N : ℕ} (s : Finset A) {f : A → ℚ}
    (h : ∀ a ∈ s, Bounded D N (f a)) : Bounded D (s.card*N) (∑ a ∈ s, f a) := by
  refine ⟨clears_sum s fun a ha => (h a ha).1, ?_⟩
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a ha => (h a ha).2).trans_eq
    (by simp))
/-- A positive rate with bounded integer numerator gives a strictly positive
factor no larger than that bound. This one factor works for every affine record. -/
theorem affine_ratio_pos {B D N : ℕ} {gap q : ℚ} (hD : 0 < D)
    (hg : Clears B gap) (hq : Bounded D N q) (hp : 0 < q) :
    ∃ c : ℕ, 0 < c ∧ c ≤ N ∧ ∀ v slope : ℚ, Clears B v → Clears D slope →
      Clears (B*c) (v + (gap/q)*slope) := by
  obtain ⟨k, hk⟩ := hq.1
  have hkq : (0 : ℚ) < k := hk ▸ mul_pos (by exact_mod_cast hD) hp
  have hkpos : 0 < k := by exact_mod_cast hkq
  let c := k.toNat
  have hc : (c : ℚ) = (D : ℚ)*q := by
    rw [hk]
    exact_mod_cast Int.toNat_of_nonneg hkpos.le
  refine ⟨c, by dsimp [c]; omega, ?_, ?_⟩
  · have hb := hq.2
    rw [abs_of_pos (mul_pos (by exact_mod_cast hD) hp), ← hc] at hb
    exact_mod_cast hb
  · intro v slope hv hs
    obtain ⟨a, ha⟩ := hv
    obtain ⟨g, hgap⟩ := hg
    obtain ⟨j, hj⟩ := hs
    refine ⟨a*c + g*j, ?_⟩
    push_cast
    calc
      _ = ((B : ℚ)*v)*c + ((B : ℚ)*gap)*((D : ℚ)*slope) := by
        rw [hc]
        field_simp [hp.ne']
      _ = _ := by rw [ha, hgap, hj]
theorem affine_ratio {B D N : ℕ} {gap q : ℚ} (hD : 0 < D)
    (hg : Clears B gap) (hq : Bounded D N q) :
    ∃ c : ℕ, 0 < c ∧ c ≤ max 1 N ∧ ∀ v slope : ℚ, Clears B v → Clears D slope →
      Clears (B*c) (v + (gap/q)*slope) := by
  rcases lt_trichotomy q 0 with hn | rfl | hp
  · obtain ⟨c, hc, hb, h⟩ := affine_ratio_pos hD
      (show Clears B (-gap) by simpa using (Clears.zero B).sub hg) (bounded_neg hq) (neg_pos.mpr hn)
    exact ⟨c, hc, hb.trans (le_max_right ..), by simpa using h⟩
  · exact ⟨1, by decide, le_max_left .., fun v _ hv _ => by simpa using hv⟩
  · obtain ⟨c, hc, hb, h⟩ := affine_ratio_pos hD hg hq hp
    exact ⟨c, hc, hb.trans (le_max_right ..), h⟩
theorem affine_cap {B D : ℕ} {v gap slope : ℚ} (hv : Clears B v) (hg : Clears B gap)
    (hs : Clears D slope) : Clears (B*D) (v + gap*slope) :=
  (clears_multiple hv D).add (clears_mul hg hs)
end Kintali.QuotaSweep.Arithmetic
end

-- Kintali.QuotaSweep.Scale
section
open scoped BigOperators
open StochasticGames.Precision
open Kintali.QuotaSweep.Arithmetic
namespace Kintali.QuotaSweep
namespace Routing
variable {V : Type*} [DecidableEq V] [Fintype V]
def rateBound (V : Type*) [Fintype V] (D A : ℕ) : ℕ :=
  max D (Fintype.card (Option V) * (Fintype.card V * A))
theorem path_bounded {D A : ℕ} {inject : V → ℚ} (h : ∀ v, Bounded D A (inject v))
    (next : V → Option V) (v : V) : Bounded D (rateBound V D A) (pathRate next inject v) := by
  apply bounded_mono _ (le_max_right ..)
  have harr (k : ℕ) : Bounded D (Fintype.card V * A) (arrival next inject k v) := by
    apply bounded_sum Finset.univ
    intro u _
    split
    · exact h u
    · exact bounded_zero D A
  simpa [pathRate] using bounded_sum (Finset.range (Fintype.card (Option V))) (fun k _ => harr k)
end Routing
namespace Book
variable {B S E : Type*} [DecidableEq B] [DecidableEq S] [DecidableEq E]
variable [Fintype B] [Fintype S] (K : Book B S E)
def recordBound (B S : Type*) [Fintype B] [Fintype S] (D A : ℕ) : ℕ :=
  Fintype.card S * Routing.rateBound (Vertex B S) D A +
  Fintype.card B * Routing.rateBound (Vertex B S) D A
/-- Per-event factor for the common denominator. -/
def factorBound (B S : Type*) [Fintype B] [Fintype S] (D A : ℕ) : ℕ :=
  max 1 (max D (max (Routing.rateBound (Vertex B S) D A)
    (Fintype.card B * recordBound B S D A)))
theorem through_bounded {D A : ℕ} {rate : S → ℚ} (hr : ∀ s, Bounded D A (rate s))
    (x : Record B S E → ℚ) (v : Vertex B S) :
    Bounded D (Routing.rateBound (Vertex B S) D A) (K.through x rate v) := by
  unfold through
  split
  · rcases K.aroundCycle_zero_or_one x v with h | h <;> rw [h]
    · exact bounded_zero _ _
    · exact bounded_mono ⟨Clears.one D, by simp⟩ (le_max_left D _ )
  · exact Routing.path_bounded (fun v => by
      cases v with
      | inl _ => exact bounded_zero D A
      | inr s => exact hr s) _ _
theorem direction_bounded {D A : ℕ} {rate : S → ℚ} (hr : ∀ s, Bounded D A (rate s))
    (x : Record B S E → ℚ) (r : Record B S E) :
    Bounded D (recordBound B S D A) (K.direction x (K.through x rate) r) := by
  apply bounded_sub
  · apply bounded_sum Finset.univ
    intro s _
    split
    · exact K.through_bounded hr x _
    · exact bounded_zero _ _
  · apply bounded_sum Finset.univ
    intro b _
    split
    · exact K.through_bounded hr x _
    · exact bounded_zero _ _
/-- A single scale for the pressure, allocation and two stopping constants. -/
structure Scale (P : Parameters B S) (z : State B S E) (d : ℕ) : Prop where
  pressure : Clears d z.pressure
  allocation : ∀ e, Clears d (z.allocation e)
  target : Clears d P.target
  upper : Clears d P.upper
theorem segment_scale {D A d : ℕ} {P : Parameters B S} {z : State B S E}
    (hr : ∀ s, Bounded D A (P.rate s)) (h : Scale P z d) (δ : ℚ) (c : ℕ)
    (hδ : ∀ v slope : ℚ, Clears d v → Clears D slope → Clears (d*c) (v + δ*slope)) :
    Scale P (K.segment P z δ) (d*c) := by
  have hs : Clears D (K.speed z.allocation) := by
    unfold speed
    split
    · exact Clears.zero _
    · exact Clears.one _
  refine ⟨hδ _ _ h.pressure hs, ?_, clears_multiple h.target c, clears_multiple h.upper c⟩
  intro e
  simp only [segment, snapshot_eq, move]
  exact hδ _ _ (h.allocation e) (K.direction_bounded hr _ e).1
theorem duration_scale {D A d : ℕ} {P : Parameters B S} {z : State B S E}
    (hD : 0 < D) (hr : ∀ s, Bounded D A (P.rate s)) (h : Scale P z d) :
    ∃ c : ℕ, 0 < c ∧ c ≤ factorBound B S D A ∧
      Scale P (K.segment P z (K.duration z.allocation P.rate z.pressure P.upper)) (d*c) := by
  let δ := K.duration z.allocation P.rate z.pressure P.upper
  have hm : δ ∈ K.times z.allocation P.rate z.pressure P.upper := K.duration_mem ..
  have cases' : δ = P.upper-z.pressure ∨ δ ∈ K.exhaustions z.allocation P.rate := by
    by_cases hc : K.hasCycle z.allocation = true
    · exact Or.inr (by simpa [times, hc] using hm)
    · simpa [times, hc] using hm
  rcases cases' with hc | he
  · refine ⟨D, hD, (le_max_left ..).trans (le_max_right ..), K.segment_scale hr h _ D ?_⟩
    intro v slope hv hs
    change Clears (d*D) (v+δ*slope)
    rw [hc]
    exact affine_cap hv (h.upper.sub h.pressure) hs
  · obtain ⟨b, _, hb⟩ := K.mem_exhaustions.mp he
    obtain ⟨c, hp, hc, ha⟩ := affine_ratio hD (h.allocation (K.worst z.allocation b))
      (K.through_bounded hr z.allocation (.inl b))
    refine ⟨c, hp, hc.trans (max_le_max_left 1 ?_), K.segment_scale hr h _ c ?_⟩
    · exact (le_max_left ..).trans (le_max_right ..)
    · intro v slope hv hs
      change Clears (d*c) (v+δ*slope)
      rw [← hb]
      exact ha _ _ hv hs
end Book
end Kintali.QuotaSweep
end

-- StaticStages
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book
open Kintali.QuotaSweep.Arithmetic StochasticGames.Precision
open BigOperators ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
abbrev Query := Input × ℚ
abbrev Snapshot := ℚ × List ℚ
abbrev St (z : Input) := State (Buyers z) (Sites z) (Edge z)
def params (p : Query) : Parameters (Buyers p.1) (Sites p.1) :=
  ⟨rateAt p.1,supplyAt p.1,∅,p.2,-1⟩
def start (p : Query) : St p.1 := ⟨0,initial (supplyAt p.1)⟩
def event (p : Query) (h : Valid p.1) (s : St p.1) : St p.1 :=
  if s.pressure<p.2 then
    (book h).segment (params p) s ((book h).duration s.allocation (rateAt p.1) s.pressure p.2)
  else s
def stateAt (p : Query) (h : Valid p.1) (j : ℕ) := (event p h)^[j] (start p)
def pack {z} (s : St z) : Snapshot := (s.pressure,(records z).map s.allocation)
def count (z : Input) := (bids z).length + (buys z).length + (rates z).length
theorem count_eq (z : Input) : count z = Fintype.card (R z) := by simp [count,R,Record,Nat.add_assoc]
theorem num_records (z : Input) : (records z).length=count z := by simp [records,count,Nat.add_assoc]
theorem run_initial (p : Query) (h : Valid p.1) (k : ℕ) (s : St p.1) (under : s.pressure < p.2) :
    (event p h)^[k] s = (book h).run (params p) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Book.run]
    let t := event p h s
    have he : (book h).segment (params p) s ((book h).duration s.allocation (rateAt p.1) s.pressure p.2)=t :=
      (ite_eq_left under : event p h s=_).symm
    simp only [params,privateOutside,Finset.sum_empty,show ¬(0:ℚ)≤ -1 by decide,ite_false]
    change (event p h)^[k] t = if p.2 ≤ _ then _ else _
    dsimp only [params] at he
    rw [he]
    split
    · rename_i le
      exact Function.iterate_fixed (f:=event p h) (by exact ite_eq_right (not_lt_of_ge le) : event p h t=t) k
    · rename_i more
      exact ih t (lt_of_not_ge more)
theorem last_good (p : Query) (h : Valid p.1) (ht : 0≤p.2) :
    Good h p.2 (fun e => (stateAt p h (count p.1+1)).allocation (bid e)) := by
  rcases ht.eq_or_lt with zero|pos
  · have fixed : event p h (start p)=start p := ite_eq_right (by change ¬(0:ℚ)<p.2; rw [← zero]; exact lt_irrefl _)
    rw [stateAt,Function.iterate_fixed fixed]
    apply project h
    rw [← zero]
    exact (book h).initial_stable _ (fun _ => (h.buys_pos _ (List.get_mem ..)).le)
  · rw [stateAt,run_initial p h _ _ pos,count_eq]
    have out := (book h).atPressure_stable (nonneg h) (fun i => (h.buys_pos (supplyAt p.1 i) (List.get_mem ..)).le) pos.le
    simpa only [atPressure,ite_eq_left pos,firstContact,params,start] using project h out
def constants (p : Query) := p.2 :: (buys p.1 ++ rates p.1)
def scale (p : Query) := denominator (constants p)
def limit (p : Query) := 2^(PinWalk.bits p+1)
def base (p : Query) := scale p + limit p + 2
def factor (p : Query) := (base p)^10
theorem len_data (p : Query) : (buys p.1).length≤PinWalk.bits p ∧
    (rates p.1).length≤PinWalk.bits p ∧ (bids p.1).length≤PinWalk.bits p := by
  rcases p with ⟨⟨k,b,s,e,T⟩,t⟩
  have bnd := list_length_le_bitEncode_length b
  have snd := list_length_le_bitEncode_length s
  have endb := list_length_le_bitEncode_length e
  change b.length≤PinWalk.bits b at bnd
  change s.length≤PinWalk.bits s at snd
  change e.length≤PinWalk.bits e at endb
  simp only [buys,rates,bids,PinWalk.pair_bits]
  omega
theorem abs_rat {q : ℚ} {M : ℕ} (h : q.num.natAbs ≤ M) : |q| ≤ (M:ℚ) := by
  have id := Rat.mul_den_eq_num q
  have a : |q| * (q.den:ℚ) ≤ M := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) q.den),← abs_mul,id,← Int.cast_abs]
    have ih := Int.ofNat_le.mpr h
    rw [Int.natCast_natAbs] at ih
    exact_mod_cast ih
  have one : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  nlinarith [mul_nonneg (abs_nonneg q) (sub_nonneg.mpr one)]
theorem values (p : Query) : |p.2|≤(limit p:ℚ) ∧
    (∀ b, |supplyAt p.1 b|≤(limit p:ℚ)) ∧ ∀ j, |rateAt p.1 j|≤(limit p:ℚ) := by
  have eqn := PinWalk.pair_bits p.1 p.2
  change PinWalk.bits p=_ at eqn
  have up : L p.1≤PinWalk.bits p+1 := by unfold L; omega
  exact ⟨abs_rat ((PinWalk.height_mono (PinWalk.height_bits _) (by omega : PinWalk.bits p.2≤PinWalk.bits p+1)).1),
    fun i => abs_rat (PinWalk.height_mono (supply_size p.1 i) up).1,
    fun j => abs_rat (PinWalk.height_mono (rate_size p.1 j) up).1⟩
theorem rates_bounded (p : Query) (j) :
    Bounded (scale p) (scale p*limit p) (rateAt p.1 j) := by
  refine ⟨denominator_clears (List.mem_cons_of_mem _ (List.mem_append_right _ (List.get_mem ..))),?_⟩
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((values p).2.2 j) (Nat.cast_nonneg _)
theorem initial_clear (p : Query) : Scale (params p) (start p) (scale p) := by
  refine ⟨Clears.zero _,?_,⟨-(scale p:ℤ),by simp [params]⟩,denominator_clears (List.mem_cons_self ..)⟩
  rintro (e|b|s)
  · exact Clears.zero _
  · exact denominator_clears (List.mem_cons_of_mem _ (List.mem_append_left _ (List.get_mem ..)))
  · exact Clears.zero _
theorem factor_le (p : Query) :
    factorBound (Buyers p.1) (Sites p.1) (scale p) (scale p*limit p) ≤ factor p := by
  let c := base p
  have one : 1≤c := by dsimp [c,base]; omega
  have a : scale p ≤ c := by dsimp [c,base]; omega
  have b : limit p ≤ c := by dsimp [c,base]; omega
  have lm : PinWalk.bits p ≤ limit p := by
    exact (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have nb := (len_data p).1.trans (lm.trans b)
  have ns := (len_data p).2.1.trans (lm.trans b)
  have nv : (buys p.1).length+(rates p.1).length+1 ≤ c := by
    have sumle : (buys p.1).length+(rates p.1).length ≤ PinWalk.bits p := by
      rcases p with ⟨⟨k,bs,ss,es,T⟩,t⟩
      have hb : bs.length≤PinWalk.bits bs := list_length_le_bitEncode_length _
      have hs : ss.length≤PinWalk.bits ss := list_length_le_bitEncode_length _
      simp only [buys,rates,PinWalk.pair_bits]; omega
    dsimp [c,base]; omega
  have prod : scale p*limit p≤c*c := Nat.mul_le_mul a b
  have small (k : ℕ) (hk : 1≤k) : c ≤ c^k := by simpa using Nat.pow_le_pow_right one hk
  have rate : Kintali.QuotaSweep.Routing.rateBound (Vertex (Buyers p.1) (Sites p.1)) (scale p) (scale p*limit p) ≤ c^4 := by
    simp only [Kintali.QuotaSweep.Routing.rateBound,Vertex,Fintype.card_option,Fintype.card_sum,Buyers,Sites,Fintype.card_fin,max_le_iff]
    exact ⟨a.trans (small _ (by decide)),(Nat.mul_le_mul nv (Nat.mul_le_mul (by omega : (buys p.1).length+(rates p.1).length≤c) prod)).trans_eq (by ring)⟩
  have recB : recordBound (Buyers p.1) (Sites p.1) (scale p) (scale p*limit p) ≤ c^5 := by
    unfold recordBound
    rw [← Nat.add_mul]
    simp only [Buyers,Sites,Fintype.card_fin]
    exact (Nat.mul_le_mul (by omega : (rates p.1).length+(buys p.1).length≤c) rate).trans_eq (by ring)
  unfold factorBound factor
  simp only [max_le_iff]
  refine ⟨one_le_pow₀ one,a.trans (small _ (by decide)),rate.trans (Nat.pow_le_pow_right one (by decide : 4≤10)),?_⟩
  simpa only [Buyers,Fintype.card_fin] using ((Nat.mul_le_mul nb recB).trans_eq (by ring : c*c^5=c^6)).trans (Nat.pow_le_pow_right one (by decide : 6≤10))
theorem initial_scale (p : Query) (h : Valid p.1) (k : ℕ) :
    ∃ d : ℕ, 0<d ∧ d ≤ scale p*(factor p)^k ∧ Scale (params p) (stateAt p h k) d := by
  induction k with
  | zero => exact ⟨scale p,denominator_pos _,by simp,initial_clear p⟩
  | succ k ih =>
    obtain ⟨d,dp,db,clear⟩ := ih
    rw [stateAt,Function.iterate_succ_apply']
    change ∃ d', 0<d' ∧ d'≤_ ∧ Scale _ (event p h (stateAt p h k)) d'
    unfold event
    split
    · obtain ⟨f,fp,fb,ok⟩ := (book h).duration_scale (P:=params p) (denominator_pos (constants p)) (rates_bounded p) clear
      exact ⟨d*f,Nat.mul_pos dp fp,(Nat.mul_le_mul db (fb.trans (factor_le p))).trans_eq (by ring),ok⟩
    · exact ⟨d,dp,db.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (by unfold factor base; positivity) (Nat.le_succ _))),clear⟩
end StaticBook
end

-- EventView
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book StaticRouting
open BigOperators
def vertexIndex (z : Input) : V z ≃ Fin ((buys z).length+(rates z).length) := finSumFinEquiv
def slot (z : Input) : R z → ℕ
  | .inl e => e.val
  | .inr (.inl b) => (bids z).length+b.val
  | .inr (.inr s) => (bids z).length+(buys z).length+s.val
theorem slot_inj (z : Input) : Function.Injective (slot z) := by
  rintro (e|b|s) (f|c|j) eqn <;> simp only [slot] at eqn <;>
    first | exact congrArg Sum.inl (Fin.ext (by omega)) | exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega)) |
      exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by omega)) | omega
theorem packed_get {z} (s : St z) (u : R z) : (pack s).2[slot z u]?.getD 0=s.allocation u := by
  simp only [pack,records,List.map_append,List.map_map,Function.comp_def]
  rcases u with e|b|j
  · simp only [slot]
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp)]
    simp [e.isLt]
  · simp only [slot]
    rw [List.getElem?_append_left (by simp),List.getElem?_append_right (by simp)]
    simp [b.isLt]
  · simp only [slot]
    rw [List.getElem?_append_right (by simp)]
    simp [j.isLt]
def network (p : Query) (h : Valid p.1) (s : St p.1) : Network :=
  let K := book h
  let idx := vertexIndex p.1
  ((graph idx (K.next s.allocation),orderCodes idx K,amounts idx (injection (rateAt p.1))),
    List.ofFn (fun b : Buyers p.1 => (StaticRouting.code idx (some (.inl b)),slot p.1 (K.worst s.allocation b))),
    List.ofFn (fun j : Sites p.1 => (StaticRouting.code idx (some (.inr j)),slot p.1 (K.proposal s.allocation j))))
def raw (p : Query) (h : Valid p.1) (s : St p.1) : RawFrame := (network p h s,p.2,pack s)
theorem via_ok (p : Query) (h : Valid p.1) (s : St p.1) (v : V p.1) :
    via (network p h s) (StaticRouting.code (vertexIndex p.1) (some v)) = (book h).through s.allocation (rateAt p.1) v :=
  flow_correct (vertexIndex p.1) (book h) s.allocation (rateAt p.1) v
theorem graph_zero (p : Query) (h : Valid p.1) (s : St p.1) :
    seedCode (network p h s).1.1 (network p h s).1.2.1=0 ↔ (book h).hasCycle s.allocation=false := by
  change seedCode (graph _ _) (orderCodes _ _)=0 ↔ _
  rw [seed_correct,hasCycle]
  cases (book h).cycleBuyer s.allocation <;> simp [StaticRouting.code]
theorem candidates_ok (p : Query) (h : Valid p.1) (s : St p.1) (q : ℚ) :
    q ∈ candidates (raw p h s) ↔ q ∈ (book h).times s.allocation (rateAt p.1) s.pressure p.2 := by
  unfold candidates times
  have buy : ∀ b : Buyers p.1, holding (raw p h s) (slot p.1 ((book h).worst s.allocation b)) =
      s.allocation ((book h).worst s.allocation b) := fun b => packed_get s _
  have src := via_ok p h s
  change q ∈ ((if seedCode (network p h s).1.1 (network p h s).1.2.1=0 then [p.2-s.pressure] else []) ++ _) ↔ _
  simp only [graph_zero]
  have inner : q ∈ (((network p h s).2.1.filter fun t => decide (0<via (network p h s) t.1)).map
      fun t => holding (raw p h s) t.2 / via (network p h s) t.1) ↔ q ∈ (book h).exhaustions s.allocation (rateAt p.1) := by
    rw [Book.mem_exhaustions]
    simp only [List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨a,⟨ha,pos⟩,eqn⟩
      obtain ⟨b,rfl⟩ := List.mem_ofFn.mp ha
      exact ⟨b,by simpa only [src] using pos,by simpa only [buy,src] using eqn⟩
    · rintro ⟨b,pos,eqn⟩
      refine ⟨_,⟨List.mem_ofFn.mpr ⟨b,rfl⟩,?_⟩,?_⟩
      · simpa only [src] using pos
      · simpa only [buy,src] using eqn
  dsimp only [raw] at inner ⊢
  rw [List.mem_append]
  apply (or_congr Iff.rfl inner).trans
  cases (book h).hasCycle s.allocation <;> simp
theorem minimum_cert (xs : List ℚ) {d : ℚ} (hd : d ∈ xs) (lo : ∀ y ∈ xs, d≤y) :
    minimum xs=d := by
  have aux (ys : List ℚ) (a : ℚ) (le : d≤a) (all : ∀ y ∈ ys,d≤y)
      (hit : a=d ∨ d ∈ ys) : ys.foldl min a=d := by
    induction ys generalizing a with
    | nil => simpa using hit
    | cons b bs ih =>
      rw [List.foldl_cons]
      have hb := all b (by simp)
      apply ih (min a b) (le_min le hb) (fun y hy => all y (by simp [hy]))
      rcases hit with rfl|hit
      · exact Or.inl (min_eq_left hb)
      · rcases List.mem_cons.mp hit with rfl|mem
        · exact Or.inl (min_eq_right le)
        · exact Or.inr mem
  cases xs with
  | nil => simp at hd
  | cons a as => exact aux (a::as) a (lo _ (by simp)) lo (Or.inr hd)
theorem duration_ok (p : Query) (h : Valid p.1) (s : St p.1) :
    StaticRouting.duration (raw p h s)=(book h).duration s.allocation (rateAt p.1) s.pressure p.2 := by
  apply minimum_cert
  · exact (candidates_ok ..).mpr ((book h).duration_mem ..)
  · intro y hy
    exact Finset.min'_le _ y ((candidates_ok ..).mp hy)
theorem gain_ok (p : Query) (h : Valid p.1) (s : St p.1) (u : R p.1) :
    sumPorts (network p h s) (network p h s).2.2 (slot p.1 u)=
      (book h).received s.allocation ((book h).through s.allocation (rateAt p.1)) u := by
  unfold sumPorts received
  change ((List.ofFn _).map _).sum=_
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,(slot_inj p.1).eq_iff,via_ok]
theorem loss_ok (p : Query) (h : Valid p.1) (s : St p.1) (u : R p.1) :
    sumPorts (network p h s) (network p h s).2.1 (slot p.1 u)=
      (book h).released s.allocation ((book h).through s.allocation (rateAt p.1)) u := by
  unfold sumPorts released
  change ((List.ofFn _).map _).sum=_
  simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def,(slot_inj p.1).eq_iff,via_ok]
theorem moved_ok (p : Query) (h : Valid p.1) (s : St p.1) (u : R p.1) :
    moved (raw p h s) (slot p.1 u) =
      (book h).move s.allocation ((book h).through s.allocation (rateAt p.1))
      ((book h).duration s.allocation (rateAt p.1) s.pressure p.2) u := by
  unfold moved Book.move direction
  rw [duration_ok]
  change (pack s).2[slot p.1 u]?.getD 0 + _ * (sumPorts (network p h s) _ _ - sumPorts (network p h s) _ _)=_
  dsimp only [raw]
  rw [packed_get,gain_ok,loss_ok]
theorem enumMap {X : Type} (n : ℕ) (f : ℕ → X) :
    (List.range n).map f=(List.finRange n).map (fun i => f i.val) := by
  apply List.ext_getElem <;> simp
theorem slot_order (z : Input) : (records z).map (slot z)=List.range (count z) := by
  unfold records count
  rw [List.range_add,List.range_add]
  simp only [List.map_append,List.map_map,Function.comp_def,slot]
  rw [enumMap _ (fun i => (bids z).length+(buys z).length+i),enumMap _ (fun i => (bids z).length+i)]
  congr 2
  apply List.ext_getElem <;> simp
theorem numeric_correct (p : Query) (h : Valid p.1) (s : St p.1) :
    numericEvent (raw p h s)=pack (event p h s) := by
  by_cases more : s.pressure<p.2
  · have sp := speed_correct (vertexIndex p.1) (book h) s.allocation
    change speedCode (network p h s).1.1 (network p h s).1.2.1 = _ at sp
    simp only [numericEvent,raw,pack,event,more,ite_eq_left,List.length_map,num_records]
    rw [← slot_order,List.map_map]
    apply Prod.ext
    · change s.pressure+StaticRouting.duration (raw p h s)*speedCode (network p h s).1.1 (network p h s).1.2.1=_
      rw [duration_ok,sp]; rfl
    · apply List.map_congr_left
      intro e _
      change moved (raw p h s) (slot p.1 e)=_
      rw [moved_ok]
      simp only [Book.segment,Book.snapshot_eq,params]
  · simp only [numericEvent,raw,pack,event,more,ite_false]
end StaticBook
end

-- SelectRecord
section
namespace StaticSelect
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP)
variable {A : Type} [BitstringEncoding A] {X : Type} [BitstringEncoding X]
def pick (better : X → X → Bool) (a b : X) := if better a b then b else a
omit [BitstringEncoding X] in
theorem fold_mem (better : X → X → Bool) (xs : List X) (a : X) : xs.foldl (pick better) a ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rcases List.mem_cons.mp (ih (pick better a b)) with eqn|mem
    · rw [List.foldl_cons,eqn]; cases eqb : better a b <;> simp [pick,eqb]
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem)
def choose (better : X → X → Bool) (d : X) (xs : List X) := xs.foldl (pick better) (xs[0]?.getD d)
theorem chooseP {better : X → X → Bool} (hc : IsPolyTime (fun p : X × X => better p.1 p.2))
    {xs : A → List X} {d : A → X} (hl : IsPolyTime xs) (hd : IsPolyTime d) (dummy : X) :
    IsPolyTime (fun a => choose better (d a) (xs a)) := by
  have old := sndP (isPolyTime_fst (α:=X × X) (β:=X))
  have new := isPolyTime_snd (α:=X × X) (β:=X)
  have step : IsPolyTime (fun p : (X × X) × X => pick better p.1.2 p.2) :=
    isPolyTime_ite (isPolyTime_comp (isPolyTime_pair old new) hc) new old
  have fold := isPolyTime_foldlCtx (isPolyTime_id (α:=X)) step Polynomial.X (by
    intro a pre tail
    rw [Polynomial.eval_X]
    change PinWalk.bits (pre.foldl (pick better) a)≤PinWalk.bits (a,pre++tail)
    rw [PinWalk.pair_bits]
    rcases List.mem_cons.mp (fold_mem better pre a) with h|h
    · rw [h]; omega
    · have b : PinWalk.bits (pre.foldl (pick better) a)≤PinWalk.bits (pre++tail) := elem_bitEncode_le_list_bitEncode (List.mem_append_left tail h)
      omega)
  have head := isPolyTime_ite (BoundedMachine.eqP (BoundedMachine.lenP hl) (isPolyTime_const 0)) hd (getP dummy hl (isPolyTime_const 0))
  have out := isPolyTime_comp (g:=fun p : X × List X => p.2.foldl (pick better) p.1) (isPolyTime_pair head hl) fold
  convert out using 1
  funext a
  cases eqn : xs a <;> simp [choose,BoundedMachine.get]
omit [BitstringEncoding X] in
theorem choose_map {Y : Type} (better : X → X → Bool) (encode : Y → X)
    (rel : Y → Y → Prop) [DecidableRel rel] (matching : ∀ a b, better (encode a) (encode b)=decide (rel b a))
    (xs : List Y) (d : Y) :
    choose better (encode d) (xs.map encode)=encode ((xs.foldl (List.argAux rel) none).getD d) := by
  have seeded (ys : List Y) (seed : Y) :
      (ys.map encode).foldl (pick better) (encode seed) =
        encode ((ys.foldl (List.argAux rel) (some seed)).getD d) := by
    induction ys generalizing seed with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,List.foldl_cons,List.argAux,pick,matching,decide_eq_true_eq]
      by_cases yes : rel y seed <;> simp [yes,ih]
  cases xs with
  | nil => rfl
  | cons x xs =>
    change (xs.map encode).foldl (pick better) (pick better (encode x) (encode x))=_
    rw [show pick better (encode x) (encode x)=encode x by simp [pick]]
    exact seeded xs x
end StaticSelect
end

-- BidCompiler
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book StaticRouting StaticSelect
abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × ℕ
abbrev Stored := Query × Snapshot
def bcode (b : ℕ) := b+1
def scode (z : Input) (s : ℕ) := (buys z).length+s+1
def rawBid (z : Input) (i : ℕ) := (bids z)[i]?.getD (0,0,0)
def bidRow (z : Input) (i : ℕ) : Row :=
  let d := rawBid z i
  ((bcode d.1,scode z d.2.1),(d.2.2,i),i)
def outsideRow (z : Input) (b : ℕ) : Row :=
  ((bcode b,0),(ceiling z,(bids z).length),(bids z).length+b)
def vacancyRow (z : Input) (j : ℕ) : Row :=
  ((0,scode z j),(ceiling z,(bids z).length),(bids z).length+(buys z).length+j)
def row (z : Input) : R z → Row
  | .inl e => bidRow z e.val
  | .inr (.inl b) => outsideRow z b.val
  | .inr (.inr j) => vacancyRow z j.val
def rows (z : Input) :=
  (List.range (bids z).length).map (bidRow z) ++ (List.range (buys z).length).map (outsideRow z) ++
  (List.range (rates z).length).map (vacancyRow z)
theorem row_table (z : Input) : rows z=(records z).map (row z) := by
  simp only [rows,records,enumMap,List.map_append,List.map_map]
  rfl
theorem row_slot (z : Input) (u : R z) : (row z u).2.2=slot z u := by rcases u with e|b|j <;> rfl
theorem buyer_rank (z : Input) (b : Buyers z) (u : R z) : (row z u).2.1.1=priority z (.inl b) u := by
  rcases u with e|b|j
  · simp [row,bidRow,rawBid,rank,priority]
  · rfl
  · rfl
theorem site_rank (z : Input) (j : Sites z) (u : R z) : (row z u).2.1.2=priority z (.inr j) u := by
  rcases u with e|b|j <;> rfl
theorem ownerB {z} (h : Valid z) (b : Buyers z) (r : R z) :
    (row z r).1.1=bcode b.val ↔ Sum.inl b ∈ ends h r := by
  rcases r with e|a|j <;>
    simp [row,bidRow,rawBid,bcode,outsideRow,vacancyRow,ends,l,QuotaMarket.buyer,Fin.ext_iff,eq_comm]
theorem ownerS {z} (h : Valid z) (j : Sites z) (e : Edge z) :
    (row z (bid e)).1.2=scode z j.val ↔ (book h).site e=j := by
  simp [row,bidRow,scode,rawBid,book,r,QuotaMarket.site,Fin.ext_iff,e.isLt]
def acceptRow (rs : List Row) (xs : List ℚ) (e : Row) :=
  rs.any fun d => decide (d.1.1=e.1.1 ∧ e.2.1.1<d.2.1.1 ∧ 0<xs[d.2.2]?.getD 0)
def bidsFor (z : Input) (xs : List ℚ) (b : ℕ) :=
  (rows z).filter fun d => decide (d.1.1=bcode b ∧ 0<xs[d.2.2]?.getD 0)
def offersFor (z : Input) (xs : List ℚ) (j : ℕ) :=
  (rows z).filter fun d => decide (d.1.1≠0 ∧ d.1.2=scode z j) && acceptRow (rows z) xs d
def worstRow (z : Input) (xs : List ℚ) (b : ℕ) :=
  choose (fun a d : Row => decide (a.2.1.1<d.2.1.1)) (outsideRow z b) (bidsFor z xs b)
def proposedRow (z : Input) (xs : List ℚ) (j : ℕ) :=
  choose (fun a d : Row => decide (d.2.1.2<a.2.1.2)) (vacancyRow z j) (offersFor z xs j)
theorem accept_ok {z} (h : Valid z) (s : St z) (e : Edge z) :
    acceptRow (rows z) (pack s).2 (row z (bid e))=(book h).accepts s.allocation (.inl (l h e)) (bid e) := by
  apply Bool.eq_iff_iff.mpr
  rw [Book.accepts_iff,acceptRow,List.any_eq_true,row_table]
  simp only [List.mem_map,decide_eq_true_eq]
  have own : (row z (bid e)).1.1=bcode (l h e).val := by simp [row,bidRow,rawBid,l,QuotaMarket.buyer,e.isLt]
  constructor
  · rintro ⟨_,⟨d,_,rfl⟩,hb,lt,hp⟩
    refine ⟨d,(ownerB h _ d).mp (hb.trans own),?_,?_⟩
    · change priority z (.inl (l h e)) (bid e)<priority z (.inl (l h e)) d
      simpa only [buyer_rank z (l h e)] using lt
    · simpa only [row_slot,packed_get] using hp
  · rintro ⟨d,hb,lt,hp⟩
    refine ⟨_,⟨d,(book h).complete d,rfl⟩,((ownerB h _ _).mpr hb).trans own.symm,?_,?_⟩
    · change priority z (.inl (l h e)) (bid e)<priority z (.inl (l h e)) d at lt
      simpa only [buyer_rank z (l h e)] using lt
    · simpa only [row_slot,packed_get] using hp
theorem filter_map_eq {X Y : Type} (xs : List X) (enc : X → Y) (a : Y → Bool) (b : X → Bool)
    (eqn : ∀ x, a (enc x)=b x) : (xs.map enc).filter a = (xs.filter b).map enc := by
  induction xs with
  | nil => rfl
  | cons r rs ih => cases h : b r <;> simp [eqn,h,ih]
theorem worst_ok {z} (h : Valid z) (s : St z) (b : Buyers z) :
    worstRow z (pack s).2 b.val = row z ((book h).worst s.allocation b) := by
  have selectedList : bidsFor z (pack s).2 b.val=((book h).holdings s.allocation b).map (row z) := by
    rw [bidsFor,row_table]
    apply filter_map_eq
    intro u
    simp only [row_slot,packed_get,ownerB h]
    rfl
  rw [worstRow,selectedList]
  refine choose_map (fun a d : Row => decide (a.2.1.1<d.2.1.1)) (row z) (fun d a => (market h).rank (.inl b) a < (market h).rank (.inl b) d) ?_ ((book h).holdings s.allocation b) (outside b)
  intro a d
  simp only [buyer_rank z b]
  rfl
theorem proposal_ok {z} (h : Valid z) (s : St z) (j : Sites z) :
    proposedRow z (pack s).2 j.val=row z ((book h).proposal s.allocation j) := by
  have selectedList : offersFor z (pack s).2 j.val=((book h).offers s.allocation j).map (row z) := by
    rw [offersFor,row_table]
    apply filter_map_eq
    intro u
    rcases u with e|b|k
    · have yes : (row z (bid e)).1.1≠0 := Nat.succ_ne_zero _
      change (decide ((row z (bid e)).1.1≠0 ∧ (row z (bid e)).1.2=scode z j.val) && acceptRow _ _ _) =
        (decide (e ∈ (book h).retained ∧ (book h).site e=j) && _)
      rw [← row_table,accept_ok h]
      have retained : e ∈ (book h).retained := Finset.mem_univ _
      apply congrArg (fun t : Bool => t && (book h).accepts s.allocation (.inl (l h e)) (bid e))
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,and_iff_right yes,and_iff_right retained,ownerS h]
    · simp [row,outsideRow,scode]
    · simp [row,vacancyRow]
  rw [proposedRow,selectedList]
  refine choose_map (fun a d : Row => decide (d.2.1.2<a.2.1.2)) (row z) (fun d a => (market h).rank (.inr j) d < (market h).rank (.inr j) a) ?_ ((book h).offers s.allocation j) (vacancy j)
  intro a d
  simp only [site_rank z j]
  rfl
end StaticBook
end

-- CompileNetwork
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book StaticRouting
def buyerPorts (u : Stored) := (List.range (buys u.1.1).length).map fun b =>
  (bcode b,worstRow u.1.1 u.2.2 b)
def sitePorts (u : Stored) := (List.range (rates u.1.1).length).map fun j =>
  (scode u.1.1 j,proposedRow u.1.1 u.2.2 j)
def compile (u : Stored) : Network :=
  let bs := buyerPorts u
  let ss := sitePorts u
  (((bs.map (fun d => d.2.1.2)) ++ (ss.map (fun d => d.2.1.1)), bs.map Prod.fst,
    ((buys u.1.1).map fun _ => (0:ℚ)) ++ rates u.1.1),
    bs.map (fun d => (d.1,d.2.2.2)),ss.map (fun d => (d.1,d.2.2.2)))
theorem buy_next (p : Query) (h : Valid p.1) (s : St p.1) (b : Buyers p.1) :
    (row p.1 ((book h).worst s.allocation b)).1.2=StaticRouting.code (vertexIndex p.1) ((book h).next s.allocation (.inl b)) := by
  simp only [Book.next]
  cases he : (book h).worst s.allocation b with
  | inl e => simp [row,bidRow,scode,rawBid,StaticRouting.code,vertexIndex,book,r,QuotaMarket.site,e.isLt]
  | inr v =>
    rcases v with a|j
    · rfl
    · have inc := (book h).worst_incident s.allocation b
      rw [he] at inc
      simp [book,market,ends] at inc
theorem site_next (p : Query) (h : Valid p.1) (s : St p.1) (j : Sites p.1) :
    (row p.1 ((book h).proposal s.allocation j)).1.1=StaticRouting.code (vertexIndex p.1) ((book h).next s.allocation (.inr j)) := by
  simp only [Book.next]
  cases he : (book h).proposal s.allocation j with
  | inl e => simp [row,bidRow,bcode,rawBid,StaticRouting.code,vertexIndex,book,l,QuotaMarket.buyer,e.isLt]
  | inr v =>
    rcases v with b|a
    · have inc := (book h).proposal_incident s.allocation j
      rw [he] at inc
      simp [book,market,ends] at inc
    · rfl
theorem splitVertices {z} {X : Type} (f : V z → X) :
    (List.ofFn fun i => f ((vertexIndex z).symm i))=
      (List.finRange (buys z).length).map (fun b => f (.inl b)) ++
      (List.finRange (rates z).length).map (fun j => f (.inr j)) := by
  rw [List.ofFn_add]
  change (List.ofFn fun b => f (finSumFinEquiv.symm (Fin.castAdd _ b))) ++ (List.ofFn fun j => f (finSumFinEquiv.symm (Fin.natAdd _ j))) = _
  simp only [List.ofFn_eq_map,finSumFinEquiv_symm_apply_castAdd,finSumFinEquiv_symm_apply_natAdd]
theorem order_eq (z : Input) (h : Valid z) :
    (book h).buyerOrder=List.finRange (buys z).length := by
  simp [Book.buyerOrder,book,records,List.filterMap_map,Function.comp_def]
theorem compile_correct (p : Query) (h : Valid p.1) (s : St p.1) :
    compile (p,pack s)=network p h s := by
  have bs : buyerPorts (p,pack s)=(List.finRange (buys p.1).length).map fun b => (bcode b.val,row p.1 ((book h).worst s.allocation b)) := by
    rw [buyerPorts,enumMap]; apply List.map_congr_left; intro b _; rw [worst_ok h]
  have ss : sitePorts (p,pack s)=(List.finRange (rates p.1).length).map fun j => (scode p.1 j.val,row p.1 ((book h).proposal s.allocation j)) := by
    rw [sitePorts,enumMap]; apply List.map_congr_left; intro j _; rw [proposal_ok h]
  unfold compile network
  simp only [bs,ss,List.map_map,Function.comp_def]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_)
  all_goals dsimp only [Prod.fst,Prod.snd]
  · unfold graph
    rw [splitVertices (fun v => StaticRouting.code (vertexIndex p.1) ((book h).next s.allocation v))]
    simp only [buy_next,site_next]
  · simp [orderCodes,order_eq,StaticRouting.code,vertexIndex,bcode]
  · unfold amounts
    rw [splitVertices (injection (rateAt p.1))]
    simp [injection,rateAt,List.map_const']
  · simp [List.ofFn_eq_map,StaticRouting.code,vertexIndex,bcode,row_slot]
  · simp [List.ofFn_eq_map,StaticRouting.code,vertexIndex,scode,row_slot]
end StaticBook
end

-- StaticClock
section
namespace StaticBook
open QuotaMarket Kintali Kintali.QuotaSweep Kintali.QuotaSweep.Book
open Kintali.QuotaSweep.Arithmetic StochasticGames.Precision
open Computability BigOperators ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP lenP getP idsP)
abbrev readB {A : Type} [BitstringEncoding A] {f : A → Input} (hf : IsPolyTime f) := fstP (sndP hf)
abbrev readS {A : Type} [BitstringEncoding A] {f : A → Input} (hf : IsPolyTime f) := fstP (sndP (sndP hf))
abbrev readE {A : Type} [BitstringEncoding A] {f : A → Input} (hf : IsPolyTime f) := fstP (sndP (sndP (sndP hf)))
variable {A X : Type} [BitstringEncoding A] [BitstringEncoding X]
theorem catP {f g : A → List X} (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime (fun a => f a ++ g a) :=
  isPolyTime_comp (g:=fun p : List X × List X => p.1++p.2) (isPolyTime_pair hf hg) isPolyTime_append
theorem fillP {Y : Type} [BitstringEncoding Y] {f : A → List X} (hf : IsPolyTime f) (val : Y) :
    IsPolyTime (fun a => (f a).map fun _ => val) := isPolyTime_mapCtx hf (isPolyTime_const val)
def clock (p : Query) : List Bool :=
  [true] ++ (bids p.1).map (fun _ => true) ++ (buys p.1).map (fun _ => true) ++ (rates p.1).map (fun _ => true)
theorem clockP : IsPolyTime clock :=
  catP (catP (catP (isPolyTime_const [true]) (fillP (readE isPolyTime_fst) true))
    (fillP (readB isPolyTime_fst) true)) (fillP (readS isPolyTime_fst) true)
theorem clock_length (p : Query) : (clock p).length=count p.1+1 := by simp [clock,count]
def ceilingNum (p : Query) := scale p * factor p^(clock p).length * (limit p)^2
theorem ceilingNumP : IsPolyTime ceilingNum := by
  have z := isPolyTime_fst (α:=Input) (β:=ℚ)
  have consts := catP (isPolyTime_comp isPolyTime_snd isPolyTime_singleton) (catP (readB z) (readS z))
  have den : IsPolyTime scale := isPolyTime_comp (g:=CapacityCost.denList) consts CapacityCost.denList_poly
  have lim : IsPolyTime limit := by
    change IsPolyTime (fun p : Query => 2^((bitEncode p).length+1))
    simpa using isPolyTime_pow2BitLenPow (α:=Query) 0
  have add {f g : Query → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) : IsPolyTime (fun p => f p+g p) := isPolyTime_comp (isPolyTime_pair a b) isPolyTime_addNat
  have bas : IsPolyTime base := add (add den lim) (isPolyTime_const 2)
  have power (f : Query → ℕ) (hf : IsPolyTime f) (ticks : Query → List Bool) (ht : IsPolyTime ticks) :
      IsPolyTime (fun p => (f p)^(ticks p).length) := by
    have mul := isPolyTime_comp (isPolyTime_mapCtx ht (BudgetPadding.left (C:=Bool) hf)) CapacityCost.product_poly
    simpa only [List.map_const',List.prod_replicate] using mul
  have fac : IsPolyTime factor := power base bas (fun _ => List.replicate 10 true) (isPolyTime_const _)
  have mag : IsPolyTime (fun p => (limit p)^2) := by simpa only [pow_two] using isPolyTime_comp (isPolyTime_pair lim lim) isPolyTime_mulNat
  have mul {f g : Query → ℕ} (a : IsPolyTime f) (b : IsPolyTime g) : IsPolyTime (fun p => f p*g p) := isPolyTime_comp (isPolyTime_pair a b) isPolyTime_mulNat
  exact mul (mul den (power factor fac clock clockP)) mag
theorem initial_feasible (p : Query) (h : Valid p.1) (ht : 0≤p.2) (k : ℕ) :
    let s := stateAt p h k
    0 ≤ s.pressure ∧ s.pressure≤p.2 ∧ (book h).Feasible (params p) s := by
  induction k with
  | zero => exact ⟨le_rfl,ht,(book h).initial_stable _ (fun _ => (h.buys_pos _ (List.get_mem ..)).le)⟩
  | succ k ih =>
    rcases ih with ⟨nn,cap,ok⟩
    rw [stateAt,Function.iterate_succ_apply']
    let s := stateAt p h k
    change 0≤(event p h s).pressure ∧ (event p h s).pressure≤p.2 ∧ (book h).Feasible (params p) (event p h s)
    by_cases more : s.pressure<p.2
    · rw [event,ite_eq_left more]
      have hr := nonneg h
      have delta := (book h).duration_pos (fun b => (book h).worst_positive_of_flow (x:=s.allocation) hr (b:=b)) more
      have speedNN : 0≤(book h).speed s.allocation := by unfold speed; split <;> decide
      exact ⟨nn.trans (le_add_of_nonneg_right (mul_nonneg delta.le speedNN)),
        (book h).pressure_le_upper cap,(book h).feasible_segment ok hr delta.le le_rfl⟩
    · simpa only [event,ite_eq_right more] using And.intro nn (And.intro cap ok)
theorem atomHeight (p : Query) (h : Valid p.1) (ht : 0≤p.2) {j} (hj : j≤(clock p).length) :
    let s := stateAt p h j
    PinWalk.Height s.pressure (PinWalk.bits (ceilingNum p)) ∧
      ∀ e, PinWalk.Height (s.allocation e) (PinWalk.bits (ceilingNum p)) := by
  let s := stateAt p h j
  obtain ⟨d,dp,db,c⟩ := initial_scale p h j
  obtain ⟨nn,cap,ok⟩ := initial_feasible p h ht j
  have hp : 0<factor p := by unfold factor base; positivity
  have lm : 1≤limit p := Nat.one_le_two_pow
  have mag : 1≤(limit p)^2 := one_le_pow₀ lm
  have bound : d * (limit p)^2 ≤ ceilingNum p :=
    Nat.mul_le_mul_right _ (db.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp hj)))
  have lim2 : (limit p:ℚ) ≤ ((limit p)^2:ℕ) := by exact_mod_cast (by nlinarith : limit p ≤ (limit p)^2)
  have rat {q : ℚ} (clr : Clears d q) (lo : 0≤q) (hi : q≤((limit p)^2:ℕ)) :
      PinWalk.Height q (PinWalk.bits (ceilingNum p)) := by
    have den := Nat.le_of_dvd dp (denominator_dvd dp clr)
    have num : (q.num:ℚ) ≤ (d * (limit p)^2 : ℕ) := by
      rw [← Rat.mul_den_eq_num,Nat.cast_mul,mul_comm q]
      exact mul_le_mul (by exact_mod_cast den) hi lo (Nat.cast_nonneg _)
    have un : q.num.natAbs ≤ d*(limit p)^2 := by
      have z : q.num≤(d*(limit p)^2:ℕ) := by exact_mod_cast num
      have pos := Rat.num_nonneg.mpr lo
      omega
    have nb : ceilingNum p ≤ 2^(PinWalk.bits (ceilingNum p)) := by
      simpa [PinWalk.bits,bitEncode_nat_eq,ofBitsLE_encodeNat] using (ofBitsLE_lt_two_pow (encodeNat (ceilingNum p))).le
    exact ⟨un.trans (bound.trans nb),den.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<(limit p)^2)).trans (bound.trans nb))⟩
  have pressureCap : s.pressure≤(limit p:ℚ) := cap.trans ((le_abs_self _).trans (values p).1)
  refine ⟨rat c.pressure nn (pressureCap.trans lim2),fun e => rat (c.allocation e) (ok.nonneg _) ?_⟩
  have inc := (book h).market.degree e
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<((book h).market.ends e).card by omega)
  have used := Finset.single_le_sum (f:=fun f => if v ∈ (book h).market.ends f then s.allocation f else 0)
    (fun f _ => by split; exact ok.nonneg _; exact le_rfl) (Finset.mem_univ e)
  rw [ite_eq_left hv,ok.balance] at used
  apply used.trans
  cases v with
  | inl b => exact ((le_abs_self _).trans ((values p).2.1 b)).trans lim2
  | inr j =>
    change rateAt p.1 j*s.pressure≤_
    rw [Nat.cast_pow,pow_two]
    exact mul_le_mul ((le_abs_self _).trans ((values p).2.2 j)) pressureCap nn (Nat.cast_nonneg _)
def pad (p : Query) := (true::clock p).flatMap fun _ =>
  (List.replicate 40 true).flatMap fun _ => List.replicate (PinWalk.bits (ceilingNum p)+1) true
theorem padP : IsPolyTime pad := by
  have ws : IsPolyTime (fun p : Query => List.replicate (PinWalk.bits (ceilingNum p)+1) true) := isPolyTime_comp (g:=fun n : ℕ => List.replicate ((bitEncode n).length+1) true) ceilingNumP isPolyTime_unaryBitLenSucc
  have block := isPolyTime_flatMapCtx (isPolyTime_const (α:=Query) (List.replicate 40 true)) (BudgetPadding.left (C:=Bool) ws)
  have h := isPolyTime_flatMapCtx (catP (isPolyTime_const [true]) clockP) (BudgetPadding.left (C:=Bool) block)
  exact h
theorem flat_length {A B : Type} (xs : List A) (ys : List B) : (xs.flatMap (fun _ => ys)).length=xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
theorem initial_fit (p : Query) (h : Valid p.1) (ht : 0≤p.2) {k} (hk : k≤(clock p).length) :
    BoundedMachine.size1 (pack (stateAt p h k))≤BoundedMachine.size1 (pad p) := by
  obtain ⟨hp,ha⟩ := atomHeight p h ht hk
  let W := PinWalk.bits (ceilingNum p)
  let N := count p.1
  let s := stateAt p h k
  have pressure := PinWalk.bits_height hp
  have items := FlowMachine.list_bits ((records p.1).map s.allocation) (7*(W+1)+3) (by
    intro q hq; obtain ⟨e,_,rfl⟩ := List.mem_map.mp hq; exact PinWalk.bits_height (ha e))
  have padded : (pad p).length=(N+2)*(40*(W+1)) := by
    simp only [pad,flat_length,List.length_replicate,List.length_cons,clock_length,N,W]
  have width : (pad p).length≤PinWalk.bits (pad p) := list_length_le_bitEncode_length _
  simp only [List.length_map,num_records] at items
  change PinWalk.bits ((records p.1).map s.allocation)≤_ at items
  change PinWalk.bits (pack s)+1≤PinWalk.bits (pad p)+1
  rw [pack,PinWalk.pair_bits]
  change PinWalk.bits s.pressure≤7*(W+1)+3 at pressure
  change PinWalk.bits ((records p.1).map s.allocation)≤N*(2*(7*(W+1)+3)+1) at items
  rw [padded] at width
  nlinarith only [pressure,items,width,(show 0≤N*W by omega)]
/-- Encoded clipping budget as an integer, for executing the same certified machine
without constructing its unary padding on every sweep event. -/
def storageLimit (p : Query) :=
  3 * ((count p.1+2)*(40*(PinWalk.bits (ceilingNum p)+1))) + 1
theorem storageLimit_eq (p : Query) : storageLimit p=BoundedMachine.size1 (pad p) := by
  have bits (xs : List Bool) : (bitEncode xs).length=3*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      change (delimit [b] ++ bitEncode xs).length=3*(xs.length+1)
      rw [List.length_append,length_delimit,List.length_singleton,ih]
      omega
  simp only [storageLimit,BoundedMachine.size1,bits,pad,flat_length,List.length_replicate,
    List.length_cons,clock_length]
end StaticBook
end

-- EventClosure
section
namespace StaticBook
open QuotaMarket ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib Kintali.QuotaSweep
open BoundedMachine (fstP sndP idsP getP)
def initialTable (p : Query) : Snapshot :=
  (0,(bids p.1).map (fun _ => 0) ++ buys p.1 ++ (rates p.1).map (fun _ => 0))
theorem initialTableP : IsPolyTime initialTable :=
  isPolyTime_pair (isPolyTime_const 0) (catP (catP (fillP (readE isPolyTime_fst) (0:ℚ))
    (readB isPolyTime_fst)) (fillP (readS isPolyTime_fst) (0:ℚ)))
theorem init_eq (p : Query) : initialTable p=pack (start p) := by
  unfold initialTable pack start records
  congr 1
  simp only [List.map_append,List.map_map,Function.comp_def,Book.initial,supplyAt]
  simp [List.map_const']
def takeBids (p : Query × Snapshot) := FixedCoverage.tab (bids p.1.1).length fun i => p.2.2[i]?.getD 0
theorem takeP : IsPolyTime takeBids :=
  isPolyTime_mapCtx (idsP (readE (fstP isPolyTime_fst))) (getP 0 (BudgetPadding.left (sndP isPolyTime_snd)) isPolyTime_snd)
theorem take_eq (p : Query) (s : St p.1) (e : Edge p.1) :
    edgeVal (takeBids (p,pack s)) e=s.allocation (bid e) := by
  rw [edgeVal,takeBids,FixedCoverage.tab_get]
  simp only [pack,records,List.map_append,List.map_map,Function.comp_def]
  rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_left (by simp)]
  simp [e.isLt]
def simulate (F : Query × Snapshot → Snapshot) (p : Query) :=
  takeBids (p,BoundedMachine.boundedFold initialTable (fun u : (Query × Snapshot) × Bool => F u.1) pad p (clock p))
theorem simulate_spec {F : Query × Snapshot → Snapshot} (fc : IsPolyTime F)
    (refineF : ∀ p (h : Valid p.1), 0≤p.2 → ∀ k, k<(clock p).length →
      F (p,pack (stateAt p h k))=pack (stateAt p h (k+1))) :
    IsPolyTime (simulate F) ∧ ∀ z (h : Valid z) t, 0≤t → Good h t (edgeVal (simulate F (z,t))) := by
  let step (p : (Query × Snapshot) × Bool) := F p.1
  have sc : IsPolyTime step := isPolyTime_comp isPolyTime_fst fc
  let execute (p : Query) := BoundedMachine.boundedFold initialTable step pad p (clock p)
  have ec : IsPolyTime execute := isPolyTime_comp (isPolyTime_pair isPolyTime_id clockP)
    (BoundedMachine.boundedFold_poly initialTableP sc padP)
  refine ⟨?_,?_⟩
  · change IsPolyTime (fun p : Query => takeBids (p,execute p))
    exact isPolyTime_comp (isPolyTime_pair isPolyTime_id ec) takeP
  intro z h t ht
  let p : Query := (z,t)
  have reach (xs : List Bool) (hx : xs.length≤(clock p).length) :
      xs.foldl (fun a b => step ((p,a),b)) (initialTable p) = pack (stateAt p h xs.length) := by
    induction xs using List.reverseRecOn with
    | nil => exact init_eq p
    | append_singleton xs b ih =>
      simp only [List.length_append,List.length_singleton] at hx ⊢
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,ih (by omega)]
      exact refineF p h ht _ (by omega)
  have final : execute p=pack (stateAt p h (clock p).length) := by
    unfold execute
    rw [BoundedMachine.boundedFold_eq p (clock p) (by
      intro pre tail b eqn
      have len := congrArg List.length eqn
      simp only [List.length_append,List.length_cons] at len
      rw [reach pre (by omega)]
      change BoundedMachine.size1 (F (p,pack (stateAt p h pre.length))) ≤ _
      rw [refineF p h ht _ (by omega)]
      exact initial_fit p h ht (by omega))]
    exact reach _ le_rfl
  change Good h t (edgeVal (takeBids (p,execute p)))
  rw [final,clock_length]
  have agree : edgeVal (takeBids (p,pack (stateAt p h (count z+1)))) =
      fun e : Edge z => (stateAt p h (count z+1)).allocation (bid e) := funext (take_eq p _)
  rw [agree]
  exact last_good p h ht
end StaticBook
end

-- CompileCost
section
namespace StaticBook
open QuotaMarket StaticRouting StaticSelect ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP idsP lenP eqP andP notP)
open BudgetPadding (left)
variable {A X : Type} [BitstringEncoding A] [BitstringEncoding X]
theorem nadd {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => a x+b x) := isPolyTime_comp (isPolyTime_pair ha hb) isPolyTime_addNat
theorem nlt {a b : A → ℕ} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun x => decide (a x<b x)) := by
  simpa only [← decide_not,not_le] using notP (isPolyTime_comp (isPolyTime_pair hb ha) isPolyTime_leNat)
theorem ceilingP {z : A → Input} (hz : IsPolyTime z) : IsPolyTime (fun x => ceiling (z x)) := by
  let maxRank (a : Input) := IntegerMachine.largest ((bids a).map fun e => e.2.2)
  have eqn (a : Input) : maxRank a=Finset.univ.sup (rank a) := by
    apply le_antisymm
    · apply (IntegerMachine.fold_max_le _ _ _).mpr
      refine ⟨Nat.zero_le _,?_⟩
      intro v mem
      obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp me
      exact Finset.le_sup (f:=rank a) (Finset.mem_univ i)
    · apply Finset.sup_le
      intro i _
      have upper := ((IntegerMachine.fold_max_le _ _ _).mp (le_refl (maxRank a))).2
      exact upper _ (List.mem_map.mpr ⟨(bids a).get i,List.get_mem ..,rfl⟩)
  have ranks := isPolyTime_mapCtx (readE hz) (sndP (sndP (isPolyTime_snd (α:=A) (β:=Bid))))
  have mx := isPolyTime_comp ranks IntegerMachine.largest_poly
  have result := nadd mx (isPolyTime_const 1)
  change IsPolyTime (fun x => maxRank (z x)+1) at result
  simpa only [eqn,ceiling] using result
theorem bidRowP {z : A → Input} {i : A → ℕ} (hz : IsPolyTime z) (hi : IsPolyTime i) :
    IsPolyTime (fun x => bidRow (z x) (i x)) := by
  have b := getP ((0,0,0):Bid) (readE hz) hi
  exact isPolyTime_pair (isPolyTime_pair (nadd (fstP b) (isPolyTime_const 1))
    (nadd (nadd (lenP (readB hz)) (fstP (sndP b))) (isPolyTime_const 1)))
    (isPolyTime_pair (isPolyTime_pair (sndP (sndP b)) hi) hi)
theorem outsideRowP {z : A → Input} {i : A → ℕ} (hz : IsPolyTime z) (hi : IsPolyTime i) :
    IsPolyTime (fun x => outsideRow (z x) (i x)) :=
  isPolyTime_pair (isPolyTime_pair (nadd hi (isPolyTime_const 1)) (isPolyTime_const 0))
    (isPolyTime_pair (isPolyTime_pair (ceilingP hz) (lenP (readE hz))) (nadd (lenP (readE hz)) hi))
theorem vacancyRowP {z : A → Input} {i : A → ℕ} (hz : IsPolyTime z) (hi : IsPolyTime i) :
    IsPolyTime (fun x => vacancyRow (z x) (i x)) :=
  isPolyTime_pair (isPolyTime_pair (isPolyTime_const 0) (nadd (nadd (lenP (readB hz)) hi) (isPolyTime_const 1)))
    (isPolyTime_pair (isPolyTime_pair (ceilingP hz) (lenP (readE hz))) (nadd (nadd (lenP (readE hz)) (lenP (readB hz))) hi))
theorem rowsP {z : A → Input} (hz : IsPolyTime z) : IsPolyTime (fun x => rows (z x)) :=
  catP (catP (isPolyTime_mapCtx (idsP (readE hz)) (bidRowP (left hz) isPolyTime_snd))
    (isPolyTime_mapCtx (idsP (readB hz)) (outsideRowP (left hz) isPolyTime_snd)))
    (isPolyTime_mapCtx (idsP (readS hz)) (vacancyRowP (left hz) isPolyTime_snd))
theorem anyP {xs : A → List X} {f : A × X → Bool} (hl : IsPolyTime xs) (hf : IsPolyTime f) :
    IsPolyTime (fun x => (xs x).any (fun d => f (x,d))) := by
  simpa only [List.any_eq_not_all_not] using notP (PinWalk.allP hl (notP hf))
theorem acceptP {rs : A → List Row} {xs : A → List ℚ} {e : A → Row}
    (hr : IsPolyTime rs) (hx : IsPolyTime xs) (he : IsPolyTime e) :
    IsPolyTime (fun x => acceptRow (rs x) (xs x) (e x)) := by
  have d := isPolyTime_snd (α:=A) (β:=Row)
  have test := andP (eqP (fstP (fstP d)) (left (fstP (fstP he))))
    (andP (nlt (left (fstP (fstP (sndP he)))) (fstP (fstP (sndP d))))
      (PivotMachine.ltP (isPolyTime_const 0) (getP (0:ℚ) (left hx) (sndP (sndP d)))))
  convert anyP hr test using 1
  funext x
  unfold acceptRow
  apply congrArg (fun q => (rs x).any q)
  funext d
  apply Bool.eq_iff_iff.mpr
  simp [BoundedMachine.get]
  intros
  exact decide_eq_true_iff.symm
theorem worstP {z : A → Input} {xs : A → List ℚ} {b : A → ℕ} (hz : IsPolyTime z) (hx : IsPolyTime xs) (hb : IsPolyTime b) :
    IsPolyTime (fun x => worstRow (z x) (xs x) (b x)) := by
  have d := isPolyTime_snd (α:=A) (β:=Row)
  have select := andP (eqP (fstP (fstP d)) (left (nadd hb (isPolyTime_const 1))))
    (PivotMachine.ltP (isPolyTime_const 0) (getP (0:ℚ) (left hx) (sndP (sndP d))))
  have filt : IsPolyTime (fun x => bidsFor (z x) (xs x) (b x)) := by
    convert PivotMachine.filterCtx (rowsP hz) select using 1
    funext x
    apply congrArg (fun q => (rows (z x)).filter q)
    funext d
    apply Bool.eq_iff_iff.mpr
    simp [bcode,BoundedMachine.get]
    exact decide_eq_true_iff.trans (and_congr_right fun _ => decide_eq_true_iff.symm)
  have f := isPolyTime_fst (α:=Row) (β:=Row)
  have s := isPolyTime_snd (α:=Row) (β:=Row)
  exact chooseP (nlt (fstP (fstP (sndP f))) (fstP (fstP (sndP s)))) filt (outsideRowP hz hb) default
theorem proposalP {z : A → Input} {xs : A → List ℚ} {j : A → ℕ} (hz : IsPolyTime z) (hx : IsPolyTime xs) (hj : IsPolyTime j) :
    IsPolyTime (fun x => proposedRow (z x) (xs x) (j x)) := by
  have d := isPolyTime_snd (α:=A) (β:=Row)
  have rs := rowsP hz
  have eligible := andP (andP (notP (eqP (fstP (fstP d)) (isPolyTime_const 0)))
    (eqP (sndP (fstP d)) (left (nadd (nadd (lenP (readB hz)) hj) (isPolyTime_const 1))))) (acceptP (left rs) (left hx) d)
  have filt : IsPolyTime (fun x => offersFor (z x) (xs x) (j x)) := by
    convert PivotMachine.filterCtx rs eligible using 1
    funext x
    apply congrArg (fun q => (rows (z x)).filter q)
    funext d
    apply Bool.eq_iff_iff.mpr
    simp [scode,buys]
    intro _
    exact decide_eq_true_iff
  have f := isPolyTime_fst (α:=Row) (β:=Row)
  have s := isPolyTime_snd (α:=Row) (β:=Row)
  exact chooseP (nlt (sndP (fstP (sndP s))) (sndP (fstP (sndP f)))) filt (vacancyRowP hz hj) default
theorem compileP : IsPolyTime compile := by
  have z := fstP (isPolyTime_fst (α:=Query) (β:=Snapshot))
  have xs := sndP (isPolyTime_snd (α:=Query) (β:=Snapshot))
  have i := isPolyTime_snd (α:=Stored) (β:=ℕ)
  have bs : IsPolyTime buyerPorts := isPolyTime_mapCtx (idsP (readB z))
    (isPolyTime_pair (nadd i (isPolyTime_const 1)) (worstP (left z) (left xs) i))
  have ss : IsPolyTime sitePorts := isPolyTime_mapCtx (idsP (readS z))
    (isPolyTime_pair (nadd (nadd (left (lenP (readB z))) i) (isPolyTime_const 1)) (proposalP (left z) (left xs) i))
  have e := isPolyTime_snd (α:=Stored) (β:=ℕ × Row)
  have arrows := catP (isPolyTime_mapCtx bs (sndP (fstP (sndP e)))) (isPolyTime_mapCtx ss (fstP (fstP (sndP e))))
  have ports := isPolyTime_pair (fstP e) (sndP (sndP (sndP e)))
  exact isPolyTime_pair (isPolyTime_pair arrows (isPolyTime_pair (isPolyTime_mapCtx bs (fstP e))
    (catP (fillP (readB z) (0:ℚ)) (readS z)))) (isPolyTime_pair (isPolyTime_mapCtx bs ports) (isPolyTime_mapCtx ss ports))
def update (u : Stored) := numericEvent (compile u,u.1.2,u.2)
theorem updateP : IsPolyTime update :=
  isPolyTime_comp (g:=numericEvent) (isPolyTime_pair compileP (isPolyTime_pair (sndP isPolyTime_fst) isPolyTime_snd)) numericEventP
theorem update_correct : ∀ p (h : Valid p.1), 0≤p.2 → ∀ k, k<(clock p).length →
    update (p,pack (stateAt p h k))=pack (stateAt p h (k+1)) := by
  intro p h _ k _
  unfold update
  rw [compile_correct]
  exact (numeric_correct p h (stateAt p h k)).trans (by simp only [stateAt,Function.iterate_succ_apply'])
def fixedSolve (p : Query) :=
  let budget := storageLimit p
  let initial := initialTable p
  takeBids (p,(clock p).foldl (fun s _ =>
    let next := update (p,s)
    if BoundedMachine.size1 next ≤ budget then next else initial) initial)
theorem fixedSolve_eq : fixedSolve=simulate update := by
  funext p
  simp only [fixedSolve,simulate,BoundedMachine.boundedFold,BoundedMachine.clip,storageLimit_eq]
theorem fixedSolve_spec : IsPolyTime fixedSolve ∧
    ∀ z (h : Valid z) t, 0≤t → Good h t (edgeVal (fixedSolve (z,t))) :=
  fixedSolve_eq.symm ▸ simulate_spec updateP update_correct
theorem fixed_pressure : Static := ⟨fixedSolve,fixedSolve_spec⟩
theorem quota_sweep : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H1 :=
  sweep_of_static fixed_pressure
end StaticBook
end

theorem OMA.solution : OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H1 := StaticBook.quota_sweep

end BidMarket
