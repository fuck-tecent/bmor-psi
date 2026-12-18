import Conjectures.ArxivProblems.BayesSecurity.GroupRecovery

/- Adapted for Goldbach from Open Math Agents PR 167944 by @amtamasi.
   Apache License 2.0, see LICENSE. -/

namespace BidGrouping

section
namespace Extraction
open Arxiv.BayesGames
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP)
def magnitude (g : GameInput) : ℕ := 2^(PinWalk.bits g+1)
def width (g : GameInput) (η : ℚ) : ℕ := (2*magnitude g+1)*η.den
def scale (g : GameInput) (η : ℚ) : ℚ := 1 / (width g η : ℚ)
theorem widthP : IsPolyTime (fun u : GameInput × ℚ => width u.1 u.2) := by
  have m : IsPolyTime magnitude := by
    change IsPolyTime (fun p : GameInput => 2^((bitEncode p).length+1))
    simpa only [List.length_replicate] using
      isPolyTime_comp (isPolyTime_unaryBitLenSucc (α:=GameInput)) isPolyTime_pow2Len
  have twice : IsPolyTime (fun u : GameInput × ℚ => 2*magnitude u.1) := isPolyTime_comp (g:=fun p : ℕ × ℕ => p.1*p.2) (isPolyTime_pair (isPolyTime_const 2) (isPolyTime_comp isPolyTime_fst m)) isPolyTime_mulNat
  have top := combineP twice (isPolyTime_const 1) isPolyTime_addNat
  exact combineP top (isPolyTime_comp isPolyTime_snd isPolyTime_ratDen) isPolyTime_mulNat
theorem scaleP : IsPolyTime (fun u : GameInput × ℚ => scale u.1 u.2) :=
  by
  simpa [scale] using combineP (isPolyTime_const (1:ℤ)) widthP isPolyTime_divIntRat
theorem memberSize {T : Type} [BitstringEncoding T] {a : T} {xs : List T} (h : a ∈ xs) :
    PinWalk.bits a ≤ PinWalk.bits xs := elem_bitEncode_le_list_bitEncode h
theorem abs_bound {a : ℚ} {M : ℕ} (h : a.num.natAbs ≤ M) : |a| ≤ (M:ℚ) := by
  have eqn := Rat.mul_den_eq_num a
  have prod : |a| * (a.den:ℚ) ≤ M := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) a.den),← abs_mul,eqn,← Int.cast_abs]
    have ineq := Int.ofNat_le.mpr h
    rw [Int.natCast_natAbs] at ineq
    exact_mod_cast ineq
  have den : (1:ℚ) ≤ a.den := by exact_mod_cast a.den_pos
  nlinarith [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr den)]
theorem diffBound (g : GameInput) (p : ℚ×ℚ) (h : PinWalk.bits p ≤ PinWalk.bits g) :
    p.1-p.2 ≤ 2*(magnitude g:ℚ) ∧ p.2-p.1 ≤ 2*(magnitude g:ℚ) := by
  have pair := PinWalk.pair_bits p.1 p.2
  change PinWalk.bits p = _ at pair
  have bounded (a : ℚ) (le : PinWalk.bits a ≤ PinWalk.bits g+1) : |a| ≤ (magnitude g:ℚ) :=
    abs_bound (PinWalk.height_mono (PinWalk.height_bits a) le).1
  have a := abs_le.mp (bounded p.1 (by omega))
  have b := abs_le.mp (bounded p.2 (by omega))
  constructor <;> linarith
theorem grid_parameters (g : GameInput) (valid : g.Valid) {η : ℚ} (pos : 0<η) :
    0<width g η ∧ 0<scale g η ∧ (∀ j, (model g).gain j * scale g η < 1) ∧
    (∀ i j, (model g).slope i j / width g η ≤ η) ∧ (∀ j, (model g).gain j * scale g η ≤ η) := by
  have core := PinWalk.pair_bits g.1 g.2
  have halves := PinWalk.pair_bits g.2.1 g.2.2
  change PinWalk.bits g = _ at core
  change PinWalk.bits g.2 = _ at halves
  have gain (j : Fin g.numTargets) : (model g).gain j ≤ 2*(magnitude g:ℚ) := by
    apply (diffBound g (g.defenderPayoff j) _).2
    have mem := memberSize (List.get_mem g.2.1 j)
    change PinWalk.bits (g.defenderPayoff j) ≤ PinWalk.bits g.2.1 at mem
    omega
  have slope (i : Fin g.numTypes) (j : Fin g.numTargets) : (model g).slope i j ≤ 2*(magnitude g:ℚ) := by
    apply (diffBound g (g.attackerPayoff i j) _).1
    have h := memberSize (List.get_mem g.2.2 i)
    have hp := PinWalk.pair_bits (g.prior i) (g.attackerPayoffs i)
    change PinWalk.bits (g.2.2.get i) = _ at hp
    have hj : j.val < (g.attackerPayoffs i).length := (valid.2.2.2.2 i).2.1.symm ▸ j.isLt
    have mem : g.attackerPayoff i j ∈ g.attackerPayoffs i := by
      simp only [GameInput.attackerPayoff,List.getElem?_eq_getElem hj,Option.getD_some,List.getElem_mem]
    have sz := memberSize mem
    omega
  have dpos : 0 < width g η := Nat.mul_pos (Nat.succ_pos _) η.den_pos
  have dq : (0:ℚ)< width g η := by exact_mod_cast dpos
  have ge : (1:ℚ) ≤ η.den := by exact_mod_cast η.den_pos
  have one : (1:ℚ) ≤ η*η.den := by
    rw [Rat.mul_den_eq_num]
    exact_mod_cast (show (1:ℤ) ≤ η.num from (Rat.num_pos.mpr pos))
  have top : (0:ℚ) ≤ 2*magnitude g+1 := by positivity
  have ht : 2*(magnitude g:ℚ)+1 ≤ η*(width g η:ℚ) := by
    have ineq := mul_le_mul_of_nonneg_right one top
    push_cast [width]
    linarith only [ineq,show η*(2*(magnitude g:ℚ)+1)*η.den=(η*η.den)*(2*magnitude g+1) by ring,
      show η*((2*(magnitude g:ℚ)+1)*η.den)=(η*η.den)*(2*magnitude g+1) by ring]
  have ht' : 2*(magnitude g:ℚ)+1 ≤ (width g η:ℚ) := by
    simpa [width] using mul_le_mul_of_nonneg_left ge top
  refine ⟨dpos,one_div_pos.mpr dq,?_,?_,?_⟩
  · intro j
    rw [scale,mul_one_div,div_lt_iff₀ dq,one_mul]
    linarith [gain j]
  · intro i j
    exact (div_le_iff₀ dq).mpr (by linarith [slope i j])
  · intro j
    rw [scale,mul_one_div,div_le_iff₀ dq]
    linarith [gain j]
end Extraction
end

-- TrialSweepResult
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Kintali.QuotaSweep BigOperators
open Arxiv.BayesGames
def fallback (g : GameInput) (hm : 0<g.numTargets) : Fin g.numTypes → Fin g.numTargets :=
  letI : Nonempty (Fin g.numTargets) := ⟨⟨0,hm⟩⟩
  outsideTarget (model g)
def SweepResult (g : GameInput) (η : ℚ) (G : ℕ) (W : List (ℕ × ℕ × ℕ)) (Q : Selection)
    (x : List ℚ) (B : List (List (ℕ × ℕ))) :=
  Success g η x ∨
  ((∀ i < g.numTypes, ∀ j < g.numTargets, let v := cell B i j
      v.1 ≤ v.2 ∧ v.2 ≤ G ∧ ∀ z ∈ row Q i j, ¬(v.1 ≤ z ∧ z < v.2)) ∧
   ∃ w ∈ W, let v := cell B w.1 w.2.1
            v.1 ≤ w.2.2 ∧ w.2.2 < v.2)
theorem interior_trial (g : GameInput) (η : ℚ) (valid : g.Valid) (tol : 0<η)
    (interior : ¬(model g).DirectCase) :
    let G := width g η
    let σ := scale g η
    let red := fallback g valid.1
    1 ≤ G ∧ ∃ W : List (ℕ × ℕ × ℕ), W.length ≤ g.numTypes + g.numTargets ∧
      (∀ w ∈ W, w.1 < g.numTypes ∧ w.2.1 < g.numTargets ∧ w.2.2 < G) ∧
      ∀ Q t X, Stable (G:=G) (model g) Fin.val Fin.val red (selected Q) σ t X →
        (∑ j, (holdings X).physical (model g) σ j)=g.1 →
        ∀ v : View (model g) red X, SweepResult g η G W Q
          (List.ofFn ((holdings X).physical (model g) σ)) (table v) := by
  let G := width g η
  let σ := scale g η
  let red := fallback g valid.1
  obtain ⟨grid,hs,hSmall,hSlope,hGain⟩ := grid_parameters g valid tol
  have hValid := model_valid valid
  obtain ⟨p,Y,pos,full,budget⟩ := reference_exists (model g) grid σ hs hSmall red hValid interior
  have outsideMin (i : Fin g.numTypes) (j : Fin g.numTargets) :
      Holdings.outsideCost (model g) red i ≤ (model g).cost i j (Holdings.endpoint (model g) j) := by
    let _ : Nonempty (Fin g.numTargets) := ⟨⟨0,valid.1⟩⟩
    exact outsideTarget_min _ _ _
  obtain ⟨W,size,ranges,trial⟩ := fixed_sparse_witness full grid hs pos tol.le valid outsideMin budget
    (fun i j _ => hSlope i j) hGain
  refine ⟨grid, W,size,ranges,?_⟩
  intro Q t X stable contact v
  rcases trial (selected Q) t X stable contact with success|omitted
  · exact Or.inl success
  · right
    constructor
    · intro i hi j hj
      have eqn := cell_table v (⟨i,hi⟩ : Fin g.numTypes) (⟨j,hj⟩ : Fin g.numTargets)
      change cell (table v) i j = _ at eqn
      dsimp only
      rw [eqn]
      exact avoids_selection v grid hValid.slope_nonneg stable _ _
    · obtain ⟨i,j,z,mem,eligible,_,blocker⟩ := omitted
      have below := (ranges _ mem).2.2
      let idx : Fin G := ⟨z.val,below⟩
      have same : idx.castSucc = z := Fin.ext rfl
      have inside := ((bounds_spec v grid hValid.slope_nonneg i j).2.2 idx).mpr (by rwa [same, and_iff_right eligible])
      exact ⟨(i.val,j.val,z.val),mem,by simpa only [cell_table] using inside⟩
end Extraction
end

-- DirectTrial
section
namespace Extraction
open Kintali Arxiv.BayesGames BigOperators
theorem success_of_equilibrium {g : GameInput} (valid : g.Valid) {η : ℚ} (tol : 0≤η)
    {x : Fin g.numTargets → ℚ} {a : Fin g.numTypes → Fin g.numTargets → ℚ}
    (eqm : (model g).IsBayesNash x a) : Success g η (List.ofFn x) := by
  let joint i j := (model g).prior i * a i j
  let p := (model g).pressure joint
  let openPress := insert 0 ((Finset.univ.filter (fun j => x j < 1)).image p)
  let lam := openPress.max' (Finset.insert_nonempty ..)
  have h := model_valid valid
  have nn (i j) : 0≤joint i j := mul_nonneg (h.prior_nonneg i) ((eqm.distribution i).2 j)
  have pn (j) : 0≤p j := mul_nonneg (Finset.sum_nonneg (fun i _ => nn i j)) (h.gain_nonneg j)
  have lp (j) (hx : 0<x j) : lam ≤ p j := by
    apply Finset.max'_le
    intro v mem
    rcases Finset.mem_insert.mp mem with rfl|mem
    · exact pn j
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp mem
      exact eqm.defender j l hx (Finset.mem_filter.mp hl).2
  refine ⟨joint,lam,?_⟩
  simp only [List.length_ofFn,List.getElem?_ofFn,Fin.is_lt,dite_eq_left,Option.getD_some]
  refine ⟨True.intro,eqm.coverage_sum,eqm.coverage_bounds,Finset.le_max' _ _ (Finset.mem_insert_self ..),
    fun i => ⟨?_,nn i⟩,?_,?_⟩
  · change (∑ j, (model g).prior i * a i j) = g.prior i
    rw [← Finset.mul_sum,(eqm.distribution i).1,mul_one]
    rfl
  · intro i j l positive
    have ha : 0<a i j := pos_of_mul_pos_right positive (h.prior_nonneg i)
    have best := eqm.attacker i j l ha
    rw [cost_payoff,cost_payoff] at best
    linarith only [best,tol]
  · intro j
    change (0<x j → lam ≤ p j + η) ∧ (x j<1 → p j ≤ lam+η)
    refine ⟨fun hx => (lp j hx).trans (le_add_of_nonneg_right tol),?_⟩
    intro hx
    have mem : p j ∈ openPress := Finset.mem_insert_of_mem (Finset.mem_image_of_mem p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
    exact (Finset.le_max' _ _ mem).trans (le_add_of_nonneg_right tol)
theorem direct_trial {g : GameInput} (valid : g.Valid) {η : ℚ} (tol : 0≤η)
    (direct : (model g).DirectCase) :
    Success g η (List.ofFn ((model g).earlyStrategy valid.1).coverage) :=
  success_of_equilibrium valid tol ((model g).earlyStrategy_correct _ valid.2.1
    (model_valid valid).prior_nonneg (model_valid valid).gain_nonneg direct)
end Extraction
end

-- DirectMachine
section
namespace Extraction
open Arxiv.BayesGames Kintali
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP idsP getP lenP eqP notP andP)
open BudgetPadding (left)
def active (g : GameInput) (j : ℕ) :=
  let u := g.2.1[j]?.getD (0,0)
  decide (u.1<u.2)
def sites (g : GameInput) := (List.range g.numTargets).filter (active g)
def order (g : GameInput) := sites g ++ (List.range g.numTargets).filter (fun j => !(active g j))
def isDirect (g : GameInput) := decide (g.1=0 ∨ g.1=g.numTargets ∨ (sites g).length ≤ g.1)
def early (g : GameInput) :=
  let ord := order g
  (List.range g.numTargets).map fun j =>
    if (List.range ord.length).any (fun i => decide (i < g.1) && decide (ord[i]?.getD 0 = j)) then (1:ℚ) else 0
theorem active_fin (g : GameInput) (j : Fin g.numTargets) :
    active g j.val = decide (0<(model g).gain j) := by
  simp only [active,List.getElem?_eq_getElem j.isLt,Option.getD_some,model,GameInput.defenderPayoff,sub_pos]
  rfl
theorem ids_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem <;> simp
theorem sites_eq (g : GameInput) : sites g = (model g).positiveTargets.map Fin.val := by
  simp only [sites,Game.positiveTargets,ids_eq,List.filter_map]
  congr 2
  funext j
  exact active_fin g j
theorem order_eq (g : GameInput) : order g = (model g).defenseOrder.map Fin.val := by
  simp only [order,Game.defenseOrder,sites_eq,List.map_append,ids_eq,List.filter_map]
  congr 3
  funext j
  exact congrArg Bool.not (active_fin g j)
theorem isDirect_spec (g : GameInput) : isDirect g=true ↔ (model g).DirectCase := by
  simp only [isDirect,decide_eq_true_eq,sites_eq,List.length_map,Game.DirectCase,model]
theorem early_eq (g : GameInput) (hm : 0<g.numTargets) :
    early g = List.ofFn ((model g).earlyStrategy hm).coverage := by
  apply List.ext_getElem
  · simp [early]
  · intro j hj₁ hj₂
    have hj : j<g.numTargets := by simpa using hj₂
    let site : Fin g.numTargets := ⟨j,hj⟩
    have test : (List.range (order g).length).any (fun i => decide (i < g.1) && decide ((order g)[i]?.getD 0 = j)) = true ↔
        site ∈ (model g).earlyDefense := by
      rw [List.any_eq_true,Game.earlyDefense,List.mem_toFinset,List.mem_take_iff_getElem]
      simp only [List.mem_range,Bool.and_eq_true,decide_eq_true_eq,order_eq,List.length_map]
      constructor
      · rintro ⟨a,ha,hr,hj'⟩
        refine ⟨a,lt_min hr ha,Fin.ext ?_⟩
        simpa [List.getElem?_eq_getElem (l:=((model g).defenseOrder.map Fin.val)) (by simpa using ha)] using hj'
      · rintro ⟨a,ha,he⟩
        have hl := (lt_min_iff.mp ha).2
        refine ⟨a,hl,(lt_min_iff.mp ha).1,?_⟩
        simpa [List.getElem?_eq_getElem (l:=((model g).defenseOrder.map Fin.val)) (by simpa using hl)] using congrArg Fin.val he
    simp only [early,List.getElem_map,List.getElem_range,List.getElem_ofFn,Game.earlyStrategy]
    change (if _ then (1:ℚ) else 0) = (if site ∈ _ then 1 else 0)
    simp only [test]
theorem activeP : IsPolyTime (fun u : GameInput × ℕ => active u.1 u.2) := by
  have q := getP ((0,0):PayoffPair) (fstP (sndP (isPolyTime_fst (α:=GameInput) (β:=ℕ)))) isPolyTime_snd
  exact PivotMachine.ltP (fstP q) (sndP q)
theorem sitesP : IsPolyTime sites :=
  PivotMachine.filterCtx (BudgetPadding.targetIds isPolyTime_id) activeP
theorem orderP : IsPolyTime order :=
  StaticBook.catP sitesP (PivotMachine.filterCtx (BudgetPadding.targetIds isPolyTime_id) (notP activeP))
theorem isDirectP : IsPolyTime isDirect := by
  have r := isPolyTime_fst (α:=ℕ) (β:=List PayoffPair × List (ℚ × List PayoffPair))
  have n := lenP (fstP (isPolyTime_snd (α:=ℕ) (β:=List PayoffPair × List (ℚ × List PayoffPair))))
  have le := combineP (lenP sitesP) r isPolyTime_leNat
  have tests := isPolyTime_ite (eqP r (isPolyTime_const 0)) (isPolyTime_const true)
    (isPolyTime_ite (eqP r n) (isPolyTime_const true) le)
  convert tests using 1
  funext g
  by_cases a : g.1=0 <;> by_cases b : g.1=g.numTargets <;> simp [isDirect,a,b,GameInput.numTargets] at *
theorem earlyP : IsPolyTime early := by
  have o : IsPolyTime (fun p : GameInput × ℕ => order p.1) := left orderP
  have r := BudgetPadding.left (C:=ℕ) (BudgetPadding.left (C:=ℕ) (isPolyTime_fst (α:=ℕ) (β:=List PayoffPair × List (ℚ × List PayoffPair))))
  have lt : IsPolyTime (fun u : (GameInput × ℕ) × ℕ => decide (u.2<u.1.1.1)) := by
    convert notP (combineP r isPolyTime_snd isPolyTime_leNat) using 1
    funext u
    by_cases lt : u.2<u.1.1.1 <;> simp [lt,Nat.not_le_of_lt, Nat.le_of_not_gt] at *
  have matchP := andP lt (eqP (getP 0 (left o) isPolyTime_snd) (sndP isPolyTime_fst))
  have anyP := notP (PinWalk.allP (idsP o) (notP matchP))
  have hit := isPolyTime_ite anyP (isPolyTime_const (1:ℚ)) (isPolyTime_const 0)
  convert isPolyTime_mapCtx (BudgetPadding.targetIds isPolyTime_id) hit using 1
  funext g
  simp only [early,List.any_eq_not_all_not,id_eq,BoundedMachine.get]
  rfl
end Extraction
end

-- ExtractionBridge
section
namespace Extraction
open Arxiv.BayesGames Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded
open ComplexityTheory PolyTimeLib BigOperators
open BoundedMachine (fstP sndP)
abbrev In := (GameInput × ℚ) × Selection
abbrev Out := List ℚ × List (List (ℕ × ℕ))
abbrev ExIn := In × (ℚ × List ℚ)
def FlatContact (z : QuotaMarket.Input) (t : ℚ) (a : List ℚ) :=
  let E := QuotaMarket.Edge z
  let b := QuotaMarket.buyer z
  let s := QuotaMarket.site z
  let r := QuotaMarket.rank z
  let f (i : E) := a[i.val]?.getD 0
  let bs u := ∑ i, if b i = u then f i else 0
  let ss v := ∑ i, if s i = v then f i else 0
  0 ≤ t ∧ (∀ i, 0 ≤ f i) ∧ (∀ u, bs u ≤ (QuotaMarket.buys z)[u]?.getD 0) ∧
  (∀ v, ss v ≤ t * (QuotaMarket.rates z)[v]?.getD 0) ∧
  (∑ i, if z.1 ≤ b i then f i else 0) = QuotaMarket.target z ∧
  ∀ i, (bs (b i) = (QuotaMarket.buys z)[b i]?.getD 0 ∧ ∀ j, b j = b i → r i < r j → f j = 0) ∨
       (ss (s i) = t * (QuotaMarket.rates z)[s i]?.getD 0 ∧ ∀ j, s j = s i → i < j → f j = 0)
structure InteriorCompiler (build : In → QuotaMarket.Input) (extract : ExIn → Out) : Prop where
  buildP : IsPolyTime build
  extractP : IsPolyTime extract
  valid : ∀ g η, g.Valid → 0<η → ¬(model g).DirectCase → ∀ Q, QuotaMarket.Valid (build ((g,η),Q))
  decode : ∀ g η (hg : g.Valid), 0<η → ¬(model g).DirectCase → ∀ Q t a,
    FlatContact (build ((g,η),Q)) t a →
    let G := width g η
    let red := fallback g hg.1
    let σ := scale g η
    ∃ (u : ℚ) (X : R (Fin g.numTypes) (Fin g.numTargets) G → ℚ) (v : View (model g) red X),
      Stable (model g) Fin.val Fin.val red (selected Q) σ u X ∧
      (∑ j, (holdings X).physical (model g) σ j)=g.1 ∧
      extract (((g,η),Q),t,a) = (List.ofFn ((holdings X).physical (model g) σ), table v)
def dummy : QuotaMarket.Input := (0,[2],[1],[(0,0,0)],1)
theorem dummy_valid : QuotaMarket.Valid dummy := by
  refine ⟨?_,?_,?_,?_,by decide,?_⟩
  · simp [dummy,QuotaMarket.buys]
  · simp [dummy,QuotaMarket.rates]
  · intro e; fin_cases e; decide
  · intro i j ne; exact (ne (Subsingleton.elim (α:=Fin 1) i j)).elim
  · change (1:ℚ)< ∑ i : Fin 1, _
    rw [Fin.sum_univ_one]
    decide
def buildBranch (bd : In → QuotaMarket.Input) (s : In) := if isDirect s.1.1 then dummy else bd s
def extractBranch (ex : ExIn → Out) (s : ExIn) := if isDirect s.1.1.1 then (early s.1.1.1,[]) else ex s
theorem board_of_interior_compiler {bd ex} (h : InteriorCompiler bd ex) :
    OMA.R_Arxiv_2610_08796_exists_isPolyTime_bayesNash_R3_H3_R1.H2 := by
  have gP := fstP (isPolyTime_fst (α:=GameInput × ℚ) (β:=Selection))
  have d := isPolyTime_comp gP isDirectP
  refine ⟨fun u => width u.1 u.2,buildBranch bd,extractBranch ex,widthP,
    isPolyTime_ite d (isPolyTime_const dummy) h.buildP,
    isPolyTime_ite (BudgetPadding.left d) (isPolyTime_pair (BudgetPadding.left (isPolyTime_comp gP earlyP)) (isPolyTime_const [])) h.extractP,?_⟩
  intro g η hg hη
  have go (W : List (ℕ × ℕ × ℕ)) (Q : Selection) (hv : QuotaMarket.Valid (buildBranch bd ((g,η),Q)))
      (decode : ∀ t a, FlatContact (buildBranch bd ((g,η),Q)) t a →
        let out := extractBranch ex (((g,η),Q),t,a)
        SweepResult g η (width g η) W Q out.1 out.2) :
      let (nR, bu, si, es, T) := buildBranch bd ((g, η), Q)
      let b (i : Fin es.length) := (es.get i).1; let s i := (es.get i).2.1; let r i := (es.get i).2.2
      let bv u := bu[u]?.getD 0; let sv v := si[v]?.getD 0
      (∀ v ∈ bu, 0 < v) ∧ (∀ v ∈ si, 0 < v) ∧ (∀ i, b i < bu.length ∧ s i < si.length) ∧
      (∀ i j, i ≠ j → b i = b j → r i ≠ r j ∧ b i < nR) ∧
      0 < T ∧ T < (∑ i, if nR ≤ b i then bv (b i) else 0) ∧
      ∀ t a, let f (i : Fin es.length) := a[i.val]?.getD 0
      let bs u := ∑ i, if b i = u then f i else 0; let ss v := ∑ i, if s i = v then f i else 0
      0 ≤ t → (∀ i, 0 ≤ f i) → (∀ u, bs u ≤ bv u) → (∀ v, ss v ≤ t * sv v) →
      (∑ i, if nR ≤ b i then f i else 0) = T →
      (∀ i, (bs (b i) = bv (b i) ∧ ∀ j, b j = b i → r i < r j → f j = 0) ∨
        (ss (s i) = t * sv (s i) ∧ ∀ j, s j = s i → i < j → f j = 0)) →
      let (x, B) := extractBranch ex (((g, η), Q), t, a)
      SweepResult g η (width g η) W Q x B := by
    exact ⟨hv.buys_pos,hv.sites_pos,hv.indices,hv.prefs,hv.pos,hv.high,
      fun t a ht hn hb hs hm hr => decode t a ⟨ht,hn,hb,hs,hm,hr⟩⟩
  by_cases hd : (model g).DirectCase
  · have yes := (isDirect_spec g).mpr hd
    refine ⟨(grid_parameters g hg hη).1,[],by simp,by simp,?_⟩
    intro Q
    apply go [] Q (by simpa only [buildBranch,yes,ite_true] using dummy_valid)
    intro t a _
    left
    simpa only [extractBranch,yes,ite_true,early_eq g hg.1] using direct_trial hg hη.le hd
  · have no : isDirect g = false := Bool.eq_false_iff.mpr (fun x => hd ((isDirect_spec g).mp x))
    obtain ⟨grid,W,size,ranges,trial⟩ := interior_trial g η hg hη hd
    refine ⟨grid,W,size,ranges,?_⟩
    intro Q
    apply go W Q (by simpa only [buildBranch,no,Bool.false_eq_true,ite_false] using h.valid g η hg hη hd Q)
    intro t a hit
    have ok : FlatContact (bd ((g,η),Q)) t a := by simpa only [buildBranch,no,Bool.false_eq_true,ite_false] using hit
    obtain ⟨u,X,v,st,bu,matchOut⟩ := h.decode g η hg hη hd Q t a ok
    simp only [extractBranch,no,Bool.false_eq_true,ite_false,matchOut]
    exact trial Q u X st bu v
end Extraction
end

-- EligibleMachine
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.BayesGames
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib KintaliPolyExt
open BoundedMachine (fstP sndP getP andP)
open BudgetPadding (left)
abbrev PairQuery := (GameInput × ℚ) × (ℕ × ℕ)
def costAt (g : GameInput) (i j : ℕ) (c : ℚ) :=
  let p := BudgetPadding.payAt g i j
  (-p.1) + (p.1 - p.2) * c
def eligibleTest (q : PairQuery) (z : ℕ) :=
  let (g,η) := q.1
  let (i,j) := q.2
  let b := costAt g i j ((z:ℚ) * scale g η)
  active g j && BudgetPadding.each g.numTargets (fun l =>
    decide (b ≤ costAt g i l (if active g l then 1 else 0)))
def eligibleLength (q : PairQuery) := QuoteInterval.search (eligibleTest q) (width q.1.1 q.1.2)
variable {A : Type} [BitstringEncoding A]
theorem costP {g : A → GameInput} {i j : A → ℕ} {c : A → ℚ}
    (hg : IsPolyTime g) (hi : IsPolyTime i) (hj : IsPolyTime j) (hc : IsPolyTime c) :
    IsPolyTime (fun x => costAt (g x) (i x) (j x) (c x)) := by
  have p := getP ((0,0):PayoffPair) (sndP (getP ((0,[]):ℚ × List PayoffPair) (sndP (sndP hg)) hi)) hj
  have neg := isPolyTime_comp (fstP p) isPolyTime_negRat
  have diff := combineP (fstP p) (sndP p) isPolyTime_subRat
  exact combineP neg (PinWalk.mulP diff hc) isPolyTime_addRat
theorem eligibleTestP : IsPolyTime (fun u : PairQuery × ℕ => eligibleTest u.1 u.2) := by
  have q := isPolyTime_fst (α:=PairQuery) (β:=ℕ)
  have g := fstP (fstP q)
  have i := fstP (sndP q)
  have j := sndP (sndP q)
  have quote := PinWalk.mulP (isPolyTime_comp isPolyTime_snd isPolyTime_natToRat) (isPolyTime_comp (fstP q) scaleP)
  have test {D : Type} [BitstringEncoding D] {g : D → GameInput} {j : D → ℕ}
      (a : IsPolyTime g) (b : IsPolyTime j) := combineP a b activeP
  have c := costP g i j quote
  have e := isPolyTime_ite (test (left g) isPolyTime_snd) (isPolyTime_const (1:ℚ)) (isPolyTime_const 0)
  exact andP (test g j) (BudgetPadding.eachP (BudgetPadding.targetIds g)
    (PinWalk.ratLeP (left c) (costP (left g) (left i) isPolyTime_snd e)))
theorem eligibleLengthP : IsPolyTime eligibleLength :=
  QuoteInterval.searchP eligibleTestP (isPolyTime_comp isPolyTime_fst widthP)
theorem cost_spec (g : GameInput) (i : Fin g.numTypes) (j : Fin g.numTargets) (c : ℚ) :
    costAt g i.val j.val c = (model g).cost i j c := by
  simp only [costAt,BudgetPadding.pay_eq]
  rfl
theorem eligible_quote_spec (g : GameInput) (η : ℚ) (hg : g.Valid) (i : Fin g.numTypes) (j : Fin g.numTargets)
    (z : Quote (width g η)) :
    eligibleTest ((g,η),i.val,j.val) z.val=true ↔
      Holdings.Eligible (model g) (fallback g hg.1) i j z := by
  let red := fallback g hg.1
  have best (l : Fin g.numTargets) :
      Holdings.outsideCost (model g) red i ≤ (model g).cost i l (Holdings.endpoint (model g) l) := by
    let _ : Nonempty (Fin g.numTargets) := ⟨⟨0,hg.1⟩⟩
    exact outsideTarget_min _ _ _
  simp only [eligibleTest,Bool.and_eq_true,active_fin,decide_eq_true_eq,BudgetPadding.each_iff,cost_spec]
  have price_eq : (z.val:ℚ)*scale g η = price z := by simp [scale,price,div_eq_mul_inv]
  rw [price_eq]
  refine and_congr_right fun _ => ⟨fun all => ?_,fun h l => ?_⟩
  · simpa only [active_fin,decide_eq_true_eq,Holdings.endpoint,Holdings.outsideCost,Holdings.quoteCost] using all (fallback g hg.1 i)
  · exact h.trans (best l)
theorem eligible_spec (g : GameInput) (η : ℚ) (hg : g.Valid) (i : Fin g.numTypes) (j : Fin g.numTargets)
    (z : Fin (width g η)) :
    eligibleTest ((g,η),i.val,j.val) z.val=true ↔
      Holdings.Eligible (model g) (fallback g hg.1) i j z.castSucc := eligible_quote_spec g η hg i j z.castSucc
theorem eligibleLength_eq (g : GameInput) (η : ℚ) (hg : g.Valid) (pos : 0<η)
    (i : Fin g.numTypes) (j : Fin g.numTargets) :
    eligibleLength ((g,η),i.val,j.val) = eligibleCount (model g) (fallback g hg.1) (width g η) i j := by
  let G := width g η
  let q : PairQuery := ((g,η),i.val,j.val)
  let n := eligibleCount (model g) (fallback g hg.1) G i j
  have le : n ≤ G := eligibleCount_le ..
  have test (z) (hz : z < G) : eligibleTest q z=true ↔ z<n :=
    (eligible_spec g η hg i j ⟨z,hz⟩).trans (eligible_iff_lt_count _ _ (grid_parameters g hg pos).1 _ _ ((model_valid hg).slope_nonneg i j) ⟨z,hz⟩)
  obtain ⟨ub,cut⟩ := QuoteInterval.search_spec (eligibleTest q) G (by
    intro a b ab hb hit
    exact (test a (ab.trans_lt hb)).mpr (ab.trans_lt ((test b hb).mp hit)))
  change QuoteInterval.search (eligibleTest q) G = n
  apply le_antisymm
  · by_contra! h
    have hn := (test n (h.trans_le ub)).mp ((cut n (h.trans_le ub)).mpr h)
    omega
  · by_contra! h
    have hs := (cut _ (h.trans_le le)).mp ((test _ (h.trans_le le)).mpr h)
    omega
end Extraction
end

-- RetainedQuotes
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.BayesGames
open Computability ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP getP idsP eqP notP)
open BudgetPadding (left)
def insertNew (xs : List ℕ) (z : ℕ) := if xs.any (fun w => decide (w=z)) then xs else z::xs
def unique (xs : List ℕ) := xs.foldl insertNew []
theorem unique_aux (xs acc : List ℕ) (ok : acc.Nodup) :
    (xs.foldl insertNew acc).Nodup ∧ ∀ z, z ∈ xs.foldl insertNew acc ↔ z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => simp [ok]
  | cons a xs ih =>
    rw [List.foldl_cons]
    by_cases mem : a ∈ acc
    · simp [insertNew,List.any_eq_true,mem]
      obtain ⟨n,iff⟩ := ih acc ok
      exact ⟨n,fun z => by rw [iff]; by_cases same : z=a <;> simp_all⟩
    · simp [insertNew,List.any_eq_true,mem]
      obtain ⟨n,iff⟩ := ih (a::acc) (List.nodup_cons.mpr ⟨mem,ok⟩)
      exact ⟨n,fun z => by simp only [iff,List.mem_cons]; tauto⟩
theorem unique_bits (xs acc : List ℕ) :
    PinWalk.bits (xs.foldl insertNew acc) ≤ PinWalk.bits xs+PinWalk.bits acc := by
  induction xs generalizing acc with
  | nil => simp [PinWalk.bits,bitEncode_nil]
  | cons a xs ih =>
    have h := ih (insertNew acc a)
    rw [List.foldl_cons]
    apply h.trans
    unfold insertNew PinWalk.bits
    split <;> simp only [bitEncode_cons,List.length_append,length_delimit] <;> omega
theorem uniqueP : IsPolyTime unique := by
  let step (u : (Bool × List ℕ) × ℕ) := insertNew u.1.2 u.2
  have xs := sndP (isPolyTime_fst (α:=Bool × List ℕ) (β:=ℕ))
  have z := isPolyTime_snd (α:=Bool × List ℕ) (β:=ℕ)
  have anyP := notP (PinWalk.allP xs (notP (eqP isPolyTime_snd (left z))))
  have prepend := StaticBook.catP (isPolyTime_comp z isPolyTime_singleton) xs
  have sc : IsPolyTime step := by
    convert isPolyTime_ite anyP xs prepend using 1
    funext u
    simp only [step,insertNew,List.any_eq_not_all_not,List.singleton_append]
  have fold := isPolyTime_foldlCtx (isPolyTime_const ([] : List ℕ)) sc Polynomial.X (by
    intro _ done rem
    have h := unique_bits done []
    change PinWalk.bits (done.foldl insertNew []) ≤ _
    simp only [Polynomial.eval_X]
    change _ ≤ PinWalk.bits (_,done++rem)
    simp only [PinWalk.pair_bits]
    simp only [PinWalk.bits,bitEncode_nil,List.length_nil,Nat.add_zero] at h
    unfold PinWalk.bits
    rw [bitEncode_append,List.length_append]
    omega)
  exact isPolyTime_comp (g:=fun p : Bool × List ℕ => p.2.foldl insertNew []) (isPolyTime_pair (isPolyTime_const false) isPolyTime_id) fold
abbrev RealInput := PairQuery × Selection
def pairQuotes (u : RealInput) :=
  let q := u.1
  let G := width q.1.1 q.1.2
  let zs := unique ((row u.2 q.2.1 q.2.2).filter fun z => decide (z < eligibleLength q))
  if eligibleTest q G then G::zs else zs
theorem pairQuotesP : IsPolyTime pairQuotes := by
  have q := isPolyTime_fst (α:=PairQuery) (β:=Selection)
  have G := isPolyTime_comp (fstP q) widthP
  have sel := getP ([]:List ℕ) (getP ([]:List (List ℕ)) isPolyTime_snd (fstP (sndP q))) (sndP (sndP q))
  have lt := notP (combineP (left (isPolyTime_comp q eligibleLengthP)) isPolyTime_snd isPolyTime_leNat)
  have kept := isPolyTime_comp (PivotMachine.filterCtx sel lt) uniqueP
  have capTest := combineP q G eligibleTestP
  convert isPolyTime_ite capTest (StaticBook.catP (isPolyTime_comp G isPolyTime_singleton) kept) kept using 1
  funext u
  simp [pairQuotes,row,BoundedMachine.get,← decide_not,not_le]
theorem pairQuotes_spec (g : GameInput) (η : ℚ) (hg : g.Valid) (pos : 0<η) (Q : Selection)
    (i : Fin g.numTypes) (j : Fin g.numTargets) :
    let G := width g η
    let qs := pairQuotes (((g,η),i.val,j.val),Q)
    qs.Nodup ∧ (∀ n ∈ qs, n ≤ G) ∧ ∀ z : Quote G, z.val ∈ qs ↔
      realBid i j z ∈ (book (model g) Fin.val Fin.val (fallback g hg.1) (selected Q)).retained := by
  let G := width g η
  let q : PairQuery := ((g,η),i.val,j.val)
  let zs := unique ((row Q i.val j.val).filter fun z => decide (z < eligibleLength q))
  have hz := unique_aux ((row Q i.val j.val).filter fun z => decide (z < eligibleLength q)) [] (by simp)
  have mem (x : ℕ) : x ∈ zs ↔ x ∈ row Q i.val j.val ∧ x < eligibleLength q := by
    simpa [zs,unique] using hz.2 x
  have nle : eligibleLength q ≤ G := (eligibleLength_eq g η hg pos i j).trans_le (eligibleCount_le ..)
  have absent : G ∉ zs := fun hm => (not_lt_of_ge nle) ((mem G).mp hm).2
  have capEq := eligible_quote_spec g η hg i j (cap G)
  change eligibleTest q G=true ↔ _ at capEq
  have contains (x : ℕ) : x ∈ pairQuotes (q,Q) ↔ (x=G ∧ eligibleTest q G=true) ∨ x∈zs := by
    cases eqn : eligibleTest q G <;> simp [pairQuotes,zs,q,G] at eqn ⊢ <;> simp [eqn]
  have nodup : (pairQuotes (q,Q)).Nodup := by
    change (if eligibleTest q G then G::zs else zs).Nodup
    split
    · exact List.nodup_cons.mpr ⟨absent,hz.1⟩
    · exact hz.1
  refine ⟨nodup,?_,?_⟩
  · intro x hx
    rcases (contains x).mp hx with ⟨rfl,_⟩|hm
    · rfl
    · exact ((mem x).mp hm).2.le.trans nle
  · intro z
    rw [contains,retained_real]
    by_cases eqn : z = cap G
    · subst z
      change (G=G ∧ eligibleTest q G=true ∨ G∈zs) ↔ _ ∧ (cap G=cap G ∨ _)
      simpa only [absent,or_false,true_and,eq_self,true_or,and_true] using capEq
    · have diff : z.val ≠ G := fun e => eqn (Fin.ext e)
      have lt : z.val < G := by have := z.isLt; omega
      let z' : Fin G := ⟨z.val,lt⟩
      have eq : z'.castSucc=z := Fin.ext rfl
      have hit := eligible_iff_lt_count (model g) (fallback g hg.1) (grid_parameters g hg pos).1 i j ((model_valid hg).slope_nonneg i j) z'
      rw [eq,← eligibleLength_eq g η hg pos i j] at hit
      change (_ ∧ _ ∨ _) ↔ _ ∧ (z=cap G ∨ _)
      simp only [diff,false_and,false_or,eqn,selected,decide_eq_true_eq,mem]
      exact and_comm.trans (and_congr_left fun _ => hit.symm)
end Extraction
end

-- RealBook
section
namespace Extraction
open Kintali Kintali.ExactRecovery Kintali.ExactRecovery.Expanded Arxiv.BayesGames
open ComplexityTheory BitstringEncoding PolyTimeLib PolyTimeRatLib
open BoundedMachine (fstP sndP)
open BudgetPadding (left)
def tagged {T : Type} (n : ℕ) (f : ℕ → List T) : List (ℕ×T) :=
  (List.range n).flatMap fun i => (f i).map fun a => (i,a)
theorem mem_tagged {T : Type} {n : ℕ} {f : ℕ → List T} {i : ℕ} {a : T} :
    (i,a) ∈ tagged n f ↔ i<n ∧ a∈f i := by simp [tagged]
theorem tagged_nodup {T : Type} {n : ℕ} {f : ℕ → List T}
    (h : ∀ i<n, (f i).Nodup) : (tagged n f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a mem => (h a (List.mem_range.mp mem)).map (fun _ _ eq => congrArg Prod.snd eq),?_⟩
  apply (List.nodup_range (n:=n)).imp
  intro i j ne w hi hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,_,eq⟩ := List.mem_map.mp hj
  exact ne (congrArg Prod.fst eq).symm
theorem taggedP {A T : Type} [BitstringEncoding A] [BitstringEncoding T] {n : A → ℕ}
    {f : A × ℕ → List T} (hn : IsPolyTime (fun x => List.range (n x))) (hf : IsPolyTime f) :
    IsPolyTime (fun x => tagged (n x) (fun i => f (x,i))) :=
  isPolyTime_flatMapCtx hn (isPolyTime_mapCtx hf (isPolyTime_pair (sndP isPolyTime_fst) isPolyTime_snd))
def realBook (s : In) := tagged s.1.1.numTypes (fun i => tagged s.1.1.numTargets
  (fun j => pairQuotes ((s.1,i,j),s.2)))
theorem realBookP : IsPolyTime realBook := by
  have sg := isPolyTime_fst (α:=GameInput × ℚ) (β:=Selection)
  have loc := isPolyTime_fst (α:=In × ℕ) (β:=ℕ)
  have arg := isPolyTime_pair (isPolyTime_pair (fstP (fstP loc)) (isPolyTime_pair (sndP loc) isPolyTime_snd)) (sndP (fstP loc))
  exact taggedP (BudgetPadding.typeIds (fstP sg))
    (taggedP (BudgetPadding.targetIds (left (fstP sg))) (isPolyTime_comp arg pairQuotesP))
theorem realBook_spec (g : GameInput) (η : ℚ) (valid : g.Valid) (pos : 0<η) (Q : Selection) :
    let edges := realBook ((g,η),Q)
    let G := width g η
    edges.Nodup ∧ (∀ w ∈ edges, w.1<g.numTypes ∧ w.2.1<g.numTargets ∧ w.2.2 ≤ G) ∧
      ∀ (i : Fin g.numTypes) (j : Fin g.numTargets) (z : Quote G),
        (i.val,j.val,z.val) ∈ edges ↔ realBid i j z ∈ (book (model g) Fin.val Fin.val (fallback g valid.1) (selected Q)).retained := by
  have spec := pairQuotes_spec g η valid pos Q
  refine ⟨tagged_nodup (fun i hi => tagged_nodup (fun j hj => (spec ⟨i,hi⟩ ⟨j,hj⟩).1)),?_,?_⟩
  · rintro ⟨i,j,z⟩ mem
    obtain ⟨hi,mem⟩ := mem_tagged.mp mem
    obtain ⟨hj,mem⟩ := mem_tagged.mp mem
    exact ⟨hi,hj,(spec ⟨i,hi⟩ ⟨j,hj⟩).2.1 z mem⟩
  · intro i j z
    simp only [realBook,mem_tagged,Fin.is_lt,true_and]
    exact (spec i j).2.2 z
end Extraction
end

-- Kintali.ExactRecovery.Sparse
section
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Sparse
structure Layout (I J : Type*) (G : ℕ) (A H : Type*) where
  real : A ↪ (I × (J × Quote G))
  representative : H ↪ (J × Fin G)
  size : H → ℕ
variable {I J A H : Type*} {G : ℕ}
abbrev B (I H : Type*) := I ⊕ H
abbrev E (A H : Type*) := A ⊕ H
abbrev V (I J H : Type*) := Vertex (B I H) J
abbrev R (I J A H : Type*) := Record (B I H) J (E A H)
namespace Layout
variable (L : Layout I J G A H)
def embedBuyer : B I H ↪ Expanded.Buyer I J G := (Function.Embedding.refl I).sumMap L.representative
def embedBid : E A H ↪ Expanded.Bid I J G := L.real.sumMap L.representative
def embedVertex : V I J H ↪ Expanded.V I J G :=
  L.embedBuyer.sumMap (Function.Embedding.refl J)
def embedRecord : R I J A H ↪ Expanded.R I J G := L.embedBid.sumMap L.embedVertex
def buyer : E A H → B I H
  | .inl a => .inl (L.real a).1
  | .inr h => .inr h
def site : E A H → J
  | .inl a => (L.real a).2.1
  | .inr h => (L.representative h).1
variable [DecidableEq I] [DecidableEq J] [DecidableEq H]
def ends : R I J A H → Finset (V I J H)
  | .inl e => {.inl (L.buyer e), .inr (L.site e)}
  | .inr v => {v}
theorem ends_embed (r : R I J A H) :
    Expanded.ends (L.embedRecord r) = (L.ends r).map L.embedVertex := by
  rcases r with (a | h) | v
  · change {Sum.inl (Expanded.buyer (.inl (L.real a))), Sum.inr (Expanded.site (.inl (L.real a)))} =
      ({.inl (.inl (L.real a).1), .inr (L.real a).2.1} : Finset (V I J H)).map L.embedVertex
    simp [Expanded.buyer, Expanded.site, embedVertex, embedBuyer]
  · change {Sum.inl (Expanded.buyer (.inr (L.representative h))), Sum.inr (Expanded.site (.inr (L.representative h)))} =
      ({.inl (.inr h), .inr (L.representative h).1} : Finset (V I J H)).map L.embedVertex
    simp [Expanded.buyer, Expanded.site, embedVertex, embedBuyer]
  · change {L.embedVertex v} = ({v} : Finset _).map L.embedVertex
    simp
end Layout
variable [Fintype I] [Fintype J] [Fintype A] [Fintype H]
variable [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq H]
variable [Encodable I] [Encodable J]
def rank (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H) (v : V I J H)
    (r : R I J A H) : ℕ :=
  Expanded.ordinalRank (fun f => Expanded.key g bi si (L.embedVertex v) (L.embedRecord f)) r
omit [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq H] in
theorem rank_lt_iff (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H)
    (v : V I J H) (r s : R I J A H) :
    rank g bi si L v r < rank g bi si L v s ↔
      Expanded.rank g bi si (L.embedVertex v) (L.embedRecord r) <
        Expanded.rank g bi si (L.embedVertex v) (L.embedRecord s) := by
  rw [rank, rank, Expanded.ordinalRank_lt_iff, Expanded.rank_lt_iff_key]
def market (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H) :
    Market (V I J H) (R I J A H) where
  ends := L.ends
  rank := rank g bi si L
  degree := by rintro (e | v) <;> simp [Layout.ends]
  rank_injective := by
    intro v e f _ _ equal
    apply L.embedRecord.injective
    apply Expanded.key_injective g bi si (L.embedVertex v)
    apply le_antisymm <;> apply le_of_not_gt <;> intro wrong
    · exact equal.not_gt (Expanded.ordinalRank_strict
        (fun r => Expanded.key g bi si (L.embedVertex v) (L.embedRecord r)) wrong)
    · exact equal.symm.not_gt (Expanded.ordinalRank_strict
        (fun r => Expanded.key g bi si (L.embedVertex v) (L.embedRecord r)) wrong)
  slack_last := by
    rintro (e | w) he v hv f hf hne
    · simp [Layout.ends] at he
    · have same : v = w := Finset.mem_singleton.mp hv
      subst v
      rcases f with e | u
      · exact (rank_lt_iff g bi si L w (.inl e) (.inr w)).mpr (Expanded.ordinary_before_slack ..)
      · exact (hne (congrArg Sum.inr (Finset.mem_singleton.mp hf).symm)).elim
variable [Encodable A] [Encodable H]
/-- All listed real bids are retained. A private group is retained precisely
at an active site. The layout's real embedding is supplied by the selected
eligible quotes and caps. -/
def book (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H) :
    Book (B I H) J (E A H) := by
  letI : LinearOrder (R I J A H) := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact
    { market := market g bi si L
      buyer := L.buyer
      site := L.site
      ends_bid := fun _ => rfl
      ends_outside := fun _ => rfl
      ends_vacancy := fun _ => rfl
      records := Finset.univ.sort
      complete := fun _ => by simp
      retained := Finset.univ.filter fun e => Sum.elim (fun _ => true)
        (fun h => decide (0 < g.gain (L.representative h).1)) e = true }
theorem real_retained (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H)
    (a : A) : Sum.inl a ∈ (book g bi si L).retained := by simp [book]
theorem group_retained (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (L : Layout I J G A H)
    (h : H) : Sum.inr h ∈ (book g bi si L).retained ↔ 0 < g.gain (L.representative h).1 := by
  simp [book]
def mass (g : Game I J) (σ : ℚ) (L : Layout I J G A H) : B I H → ℚ
  | .inl i => g.prior i
  | .inr h => if 0 < g.gain (L.representative h).1 then (L.size h : ℚ) * (σ / G) else 0
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.Restriction
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Restriction
variable {V A R : Type*} [DecidableEq V] [DecidableEq A] [DecidableEq R] [Fintype A]
def extend (i : A ↪ R) (x : A → ℚ) (r : R) : ℚ :=
  ∑ a, if i a = r then x a else 0
@[simp] theorem extend_image (i : A ↪ R) (x : A → ℚ) (a : A) :
    extend i x (i a) = x a := by
  simp [extend, i.injective.eq_iff]
omit [DecidableEq A] in
theorem extend_zero {i : A ↪ R} (x : A → ℚ) {r : R} (h : ∀ a, i a ≠ r) :
    extend i x r = 0 := by simp [extend, h]
theorem positive_image {i : A ↪ R} {x : A → ℚ} {r : R} (h : 0 < extend i x r) :
    ∃ a, i a = r ∧ 0 < x a := by
  by_cases hm : ∃ a, i a = r
  · obtain ⟨a, rfl⟩ := hm
    exact ⟨a, rfl, by simpa using h⟩
  · have hz := extend_zero x (fun a ha => hm ⟨a, ha⟩)
    simp [hz] at h
/-- Lift a stable restricted allocation into the same restriction expressed
inside the larger grid. This conclusion concerns the retained image bids. -/
theorem stable_extend [Fintype R] {small : Market V A} {big : Market V R}
    (i : A ↪ R) (ends : ∀ a, big.ends (i a) = small.ends a)
    (rank : ∀ v a b, v ∈ small.ends a → v ∈ small.ends b →
      big.rank v (i a) < big.rank v (i b) → small.rank v a < small.rank v b)
    {retained : Finset A} {q : V → ℚ} {x : A → ℚ} (hx : small.StableOn retained q x) :
    big.StableOn (retained.map i) q (extend i x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    exact Finset.sum_nonneg fun _ _ => by split; exact hx.nonneg _; exact le_rfl
  · intro v
    unfold extend
    rw [Book.sum_assign]
    simpa only [ends] using hx.balance v
  · intro r hcard hpos
    obtain ⟨a, rfl, ha⟩ := positive_image hpos
    exact Finset.mem_map.mpr ⟨a, hx.support a (by simpa only [ends] using hcard) ha, rfl⟩
  · intro r hr hblock
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hr
    apply hx.stable a ha
    refine ⟨by simpa only [ends] using hblock.1, ?_⟩
    intro v hv
    obtain ⟨s, hs, hlt, hp⟩ := hblock.2 v (by simpa only [ends] using hv)
    obtain ⟨b, rfl, hb⟩ := positive_image hp
    rw [ends] at hs
    exact ⟨b, hs, rank v a b hv hs hlt, hb⟩
end Kintali.QuotaSweep.Restriction
end

-- Kintali.ExactRecovery.SparseExtension
section
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Sparse
variable {I J A H : Type*} {G : ℕ}
def Layout.elementary (L : Layout I J G A H) : Layout I J G A (J × Fin G) where
  real := L.real
  representative := Function.Embedding.refl _
  size := fun _ => 1
@[simp] theorem Layout.elementary_vertex (L : Layout I J G A H) (v : Expanded.V I J G) :
    L.elementary.embedVertex v = v := by
  rcases v with (i | f) | j <;> rfl
variable [Fintype I] [Fintype J] [Fintype A] [DecidableEq I] [DecidableEq J] [DecidableEq A]
variable [Encodable I] [Encodable J] [Encodable A]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {redirect : I → J}
variable {optional : I → J → Quote G → Bool} {L : Layout I J G A H}
/-- The sparse real index contains exactly the retained grid quotes. -/
def ListsReal (L : Layout I J G A H) (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (redirect : I → J) (optional : I → J → Quote G → Bool) : Prop :=
  ∀ d : I × (J × Quote G), (∃ a, L.real a = d) ↔
    Sum.inl d ∈ (Expanded.book g bi si redirect optional).retained
theorem elementary_retained_image (listed : ListsReal L g bi si redirect optional) :
    ((book g bi si L.elementary).retainedRecords.map L.elementary.embedRecord) =
      Expanded.retained g bi si redirect optional := by
  let S := book g bi si L.elementary
  let K := Expanded.book g bi si redirect optional
  ext r
  constructor
  · rintro member
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hs
    apply K.mem_retainedRecords.mpr
    rcases b with a | ⟨j,k⟩
    · exact (listed (L.real a)).mp ⟨a,rfl⟩
    · exact (Expanded.retained_private ..).mpr ((group_retained ..).mp hb)
  · rintro member
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp member
    rcases b with d | ⟨j,k⟩
    · obtain ⟨a,rfl⟩ := (listed d).mpr hb
      exact Finset.mem_map.mpr ⟨bid (.inl a), S.mem_retainedRecords.mpr (real_retained ..), rfl⟩
    · exact Finset.mem_map.mpr ⟨bid (.inr (j,k)), S.mem_retainedRecords.mpr
        ((group_retained ..).mpr ((Expanded.retained_private ..).mp hb)), rfl⟩
theorem elementary_stable_extend (listed : ListsReal L g bi si redirect optional)
    {q : Expanded.V I J G → ℚ} {x : R I J A (J × Fin G) → ℚ}
    (stable : (book g bi si L.elementary).market.StableOn (book g bi si L.elementary).retainedRecords q x) :
    (Expanded.market g bi si).StableOn (Expanded.retained g bi si redirect optional) q
      (Restriction.extend L.elementary.embedRecord x) := by
  rw [← elementary_retained_image listed]
  apply Restriction.stable_extend L.elementary.embedRecord _ _ stable
  · intro a
    rw [show (Expanded.market g bi si).ends (L.elementary.embedRecord a) =
      (L.elementary.ends a).map L.elementary.embedVertex from L.elementary.ends_embed a]
    ext v
    simp [Layout.elementary_vertex]
    rfl
  · intro v a b _ _ better
    apply (rank_lt_iff g bi si L.elementary v a b).mpr
    rw [Layout.elementary_vertex]
    exact better
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.GroupFill
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Grouping
def fill (w p : ℚ) (k : ℕ) : ℚ := min ((k+1 : ℕ)*w) p - min ((k : ℚ)*w) p
theorem fill_nonneg {w : ℚ} (hw : 0 ≤ w) (p : ℚ) (k : ℕ) : 0 ≤ fill w p k := by
  apply sub_nonneg.mpr (min_le_min_right _ ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hw
theorem fill_le {w : ℚ} (hw : 0 ≤ w) (p : ℚ) (k : ℕ) : fill w p k ≤ w := by
  simp only [fill, Nat.cast_add, Nat.cast_one, add_mul, one_mul, min_def]
  split_ifs <;> linarith
theorem prior_full {w p : ℚ} {i j : ℕ} (hw : 0 ≤ w) (hij : i < j)
    (hpos : 0 < fill w p j) : fill w p i = w := by
  have hlow : (j : ℚ)*w < p := by
    by_contra! hn
    rw [fill, min_eq_right hn] at hpos
    exact (not_lt_of_ge (min_le_right _ _)) (sub_pos.mp hpos)
  have hnext : ((i+1 : ℕ) : ℚ)*w ≤ (j : ℚ)*w :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hw
  have hprev : (i : ℚ)*w ≤ ((i+1 : ℕ) : ℚ)*w :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hw
  rw [fill, min_eq_left (hnext.trans hlow.le), min_eq_left (hprev.trans (hnext.trans hlow.le))]
  push_cast
  ring
theorem initial_sum {w p : ℚ} (hp : 0 ≤ p) (n : ℕ) :
    (∑ k ∈ Finset.range n, fill w p k) = min ((n : ℚ)*w) p := by
  induction n with
  | zero => simp [min_eq_left hp]
  | succ n ih => rw [Finset.sum_range_succ, ih, fill]; abel
theorem group_sum {w p : ℚ} {n : ℕ} (hp : 0 ≤ p) (hn : p ≤ (n : ℚ)*w) :
    (∑ k : Fin n, fill w p k.val) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun k => fill w p k), initial_sum hp, min_eq_right hn]
theorem outside_sum {w p : ℚ} {n : ℕ} (hp : 0 ≤ p) (hn : p ≤ (n : ℚ)*w) :
    (∑ k : Fin n, (w - fill w p k.val)) = (n : ℚ)*w - p := by
  simp [Finset.sum_sub_distrib, group_sum hp hn]
/-- A finite partition with members numbered from highest to lowest
site priority. Empty groups are permitted. -/
structure Partition (F H : Type*) where
  size : H → ℕ
  enumerate : F ≃ (h : H) × Fin (size h)
namespace Partition
variable {F H : Type*} (P : Partition F H)
def group (f : F) : H := (P.enumerate f).1
def index (f : F) : ℕ := (P.enumerate f).2.val
/-- Sum any function on the fine records by grouped buyer and rank. -/
theorem sum_fibers {A : Type*} [AddCommMonoid A] [Fintype F] [Fintype H] (f : F → A) :
    (∑ u, f u) = ∑ h : H, ∑ k : Fin (P.size h), f (P.enumerate.symm ⟨h,k⟩) := by
  calc
    _ = ∑ a : (h : H) × Fin (P.size h), f (P.enumerate.symm a) := (P.enumerate.symm.sum_comp f).symm
    _ = _ := Fintype.sum_sigma _
@[simp] theorem group_symm (h : H) (k : Fin (P.size h)) :
    P.group (P.enumerate.symm ⟨h,k⟩) = h := by simp [group]
@[simp] theorem index_symm (h : H) (k : Fin (P.size h)) :
    P.index (P.enumerate.symm ⟨h,k⟩) = k.val := by unfold index; rw [P.enumerate.apply_symm_apply]
end Partition
end Kintali.QuotaSweep.Grouping
end

-- Kintali.QuotaSweep.GroupLayout
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Grouping
abbrev PrivateBook (I S R F : Type*) [DecidableEq I] [DecidableEq S] [DecidableEq R]
    [DecidableEq F] := Book (I ⊕ F) S (R ⊕ F)
abbrev PrivateRecord (I S R F : Type*) := Record (I ⊕ F) S (R ⊕ F)
namespace Partition
variable {I S R F H : Type*} (P : Partition F H)
def buyer : I ⊕ F → I ⊕ H := Sum.map id P.group
def edge : R ⊕ F → R ⊕ H := Sum.map id P.group
def record : PrivateRecord I S R F → PrivateRecord I S R H :=
  Sum.map P.edge (Sum.map P.buyer id)
def coarseMass (realMass : I → ℚ) (unit : H → ℚ) : I ⊕ H → ℚ :=
  Sum.elim realMass (fun h => (P.size h : ℚ) * unit h)
def fineMass (realMass : I → ℚ) (unit : H → ℚ) : I ⊕ F → ℚ :=
  Sum.elim realMass (fun f => unit (P.group f))
/-- Keep real records and vacancies fixed and fill each private group from
highest rank down; assign each fine buyer the remaining outside balance. -/
def expand (unit : H → ℚ) (x : PrivateRecord I S R H → ℚ) : PrivateRecord I S R F → ℚ
  | .inl (.inl e) => x (bid (.inl e))
  | .inl (.inr f) => fill (unit (P.group f)) (x (bid (.inr (P.group f)))) (P.index f)
  | .inr (.inl (.inl i)) => x (outside (.inl i))
  | .inr (.inl (.inr f)) => unit (P.group f) -
      fill (unit (P.group f)) (x (bid (.inr (P.group f)))) (P.index f)
  | .inr (.inr s) => x (vacancy s)
end Partition
variable {I S R F H : Type*} [DecidableEq I] [DecidableEq S] [DecidableEq R]
variable [DecidableEq F] [DecidableEq H]
variable {P : Partition F H} {C : PrivateBook I S R H} {L : PrivateBook I S R F}
/-- Structural data for splitting private groups while preserving the retained
real bids and every strict comparison between distinct coarse records. -/
structure Refinement (P : Partition F H) (C : PrivateBook I S R H) (L : PrivateBook I S R F) where
  realOwner : R → I
  coarse_real : ∀ e, C.buyer (.inl e) = .inl (realOwner e)
  fine_real : ∀ e, L.buyer (.inl e) = .inl (realOwner e)
  coarse_private : ∀ h, C.buyer (.inr h) = .inr h
  fine_private : ∀ f, L.buyer (.inr f) = .inr f
  sites : ∀ e, L.site e = C.site (P.edge e)
  retained : ∀ e, e ∈ L.retained ↔ P.edge e ∈ C.retained
  buyer_rank : ∀ b e f, Sum.inl b ∈ L.market.ends e → Sum.inl b ∈ L.market.ends f →
    L.market.rank (.inl b) e < L.market.rank (.inl b) f →
    C.market.rank (.inl (P.buyer b)) (P.record e) < C.market.rank (.inl (P.buyer b)) (P.record f)
  site_rank : ∀ s e f, Sum.inr s ∈ L.market.ends e → Sum.inr s ∈ L.market.ends f →
    P.record e ≠ P.record f → L.market.rank (.inr s) e < L.market.rank (.inr s) f →
    C.market.rank (.inr s) (P.record e) < C.market.rank (.inr s) (P.record f)
  internal_rank : ∀ f g, P.group f = P.group g →
    L.market.rank (.inr (L.site (.inr f))) (bid (.inr f)) <
      L.market.rank (.inr (L.site (.inr f))) (bid (.inr g)) → P.index f < P.index g
namespace Refinement
variable (A : Refinement P C L)
include A
theorem owners (e : R ⊕ F) : P.buyer (L.buyer e) = C.buyer (P.edge e) := by
  cases e <;> simp [Partition.buyer, Partition.edge, A.coarse_real, A.fine_real,
    A.coarse_private, A.fine_private]
theorem maps_buyer {b : I ⊕ F} {e : PrivateRecord I S R F} (h : Sum.inl b ∈ L.market.ends e) :
    Sum.inl (P.buyer b) ∈ C.market.ends (P.record e) := by
  rcases e with e | b' | s
  · change Sum.inl (P.buyer b) ∈ C.market.ends (bid (P.edge e))
    exact (C.buyer_mem_bid _ _).mpr
      ((congrArg P.buyer ((L.buyer_mem_bid _ _).mp h)).trans (A.owners e))
  · change Sum.inl b ∈ L.market.ends (outside b') at h
    change Sum.inl (P.buyer b) ∈ C.market.ends (outside (P.buyer b'))
    simp [L.ends_outside] at h
    simp [h, C.ends_outside]
  · change Sum.inl b ∈ L.market.ends (vacancy s) at h
    simp [L.ends_vacancy] at h
theorem maps_site {s : S} {e : PrivateRecord I S R F} (h : Sum.inr s ∈ L.market.ends e) :
    Sum.inr s ∈ C.market.ends (P.record e) := by
  rcases e with e | b | t
  · change Sum.inr s ∈ C.market.ends (bid (P.edge e))
    exact (C.site_mem_bid _ _).mpr (((L.site_mem_bid _ _).mp h).trans (A.sites e))
  · change Sum.inr s ∈ L.market.ends (outside b) at h
    simp [L.ends_outside] at h
  · change Sum.inr s ∈ L.market.ends (vacancy t) at h
    change Sum.inr s ∈ C.market.ends (vacancy t)
    simpa [L.ends_vacancy, C.ends_vacancy] using h
/-- A fine private buyer can accept its unique ordinary bid only by
surrendering positive outside mass. -/
theorem private_accepts {y : PrivateRecord I S R F → ℚ} {f : F}
    (ha : L.market.Accepts y (.inl (.inr f)) (bid (.inr f))) :
    0 < y (outside (.inr f)) := by
  obtain ⟨r, hi, hr, hp⟩ := ha
  rcases r with (e | g) | b | s
  · have h := (L.buyer_mem_bid _ _).mp hi
    simp [A.fine_real] at h
  · have h := (L.buyer_mem_bid _ _).mp hi
    simp [A.fine_private] at h
    subst g
    exact False.elim ((lt_irrefl _) hr)
  · change Sum.inl (Sum.inr f) ∈ L.market.ends (outside b) at hi
    simp [L.ends_outside] at hi
    exact hi.symm ▸ hp
  · change Sum.inl (Sum.inr f) ∈ L.market.ends (vacancy s) at hi
    simp [L.ends_vacancy] at hi
variable [Fintype I] [Fintype S] [Fintype R] [Fintype H]
theorem private_row {x : PrivateRecord I S R H → ℚ} {rate : S → ℚ} {mass : I → ℚ}
    {unit : H → ℚ} {t : ℚ}
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    (h : H) :
    x (bid (.inr h)) + x (outside (.inr h)) = (P.size h : ℚ)*unit h := by
  simpa [Fintype.sum_sum_type, A.coarse_real, A.coarse_private, Partition.coarseMass] using
    C.buyer_balance hx (.inr h)
theorem outside_fiber {x : PrivateRecord I S R H → ℚ} {rate : S → ℚ} {mass : I → ℚ}
    {unit : H → ℚ} {t : ℚ}
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    (h : H) :
    (∑ k : Fin (P.size h), P.expand unit x
      (outside (.inr (P.enumerate.symm ⟨h, k⟩)))) = x (outside (.inr h)) := by
  have hrow := A.private_row hx h
  have hcap : x (bid (.inr h)) ≤ (P.size h : ℚ)*unit h := by linarith [hx.nonneg (outside (.inr h))]
  simp only [Partition.expand, Partition.group_symm, Partition.index_symm]
  rw [outside_sum (hx.nonneg _) hcap]
  linarith
theorem positive_coarse {x : PrivateRecord I S R H → ℚ} {rate : S → ℚ} {mass : I → ℚ}
    {unit : H → ℚ} {t : ℚ} (hw : ∀ h, 0 ≤ unit h)
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    {e : PrivateRecord I S R F} (hp : 0 < P.expand unit x e) : 0 < x (P.record e) := by
  rcases e with (e | f) | (i | f) | s
  · exact hp
  · change 0 < x (bid (.inr (P.group f)))
    by_contra! hz
    have he := le_antisymm hz (hx.nonneg _)
    change 0 < fill _ _ _ at hp
    simp [fill, he, min_eq_right (mul_nonneg (Nat.cast_nonneg _) (hw _))] at hp
  · exact hp
  · let h := P.group f
    change 0 < x (outside (.inr h))
    have hrow := A.private_row hx h
    by_contra! hz
    have hzero := le_antisymm hz (hx.nonneg _)
    have hcap : x (bid (.inr h)) = (P.size h : ℚ)*unit h := by linarith
    have hk : P.index f + 1 ≤ P.size h := (P.enumerate f).2.isLt
    have h₁ := mul_le_mul_of_nonneg_right (show ((P.index f+1 : ℕ) : ℚ) ≤ (P.size h : ℚ)
      by exact_mod_cast hk) (hw h)
    have h₂ := mul_le_mul_of_nonneg_right (show (P.index f : ℚ) ≤ (P.size h : ℚ)
      by exact_mod_cast (Nat.le_of_succ_le hk)) (hw h)
    change 0 < unit h - fill (unit h) (x (bid (.inr h))) (P.index f) at hp
    rw [fill, hcap, min_eq_left h₁, min_eq_left h₂] at hp
    push_cast at hp
    linarith
  · exact hp
end Refinement
end Kintali.QuotaSweep.Grouping
end

-- Kintali.ExactRecovery.Geometry
section
namespace Kintali.ExactRecovery.Sparse
variable {I J A H : Type*} {G : ℕ}
structure Geometry (L : Layout I J G A H) (P : QuotaSweep.Grouping.Partition (J × Fin G) H) : Prop where
  size_eq : ∀ h, P.size h = L.size h
  same_site : ∀ f, (L.representative (P.group f)).1 = f.1
  quote_side : ∀ (a : A) (f : J × Fin G), (L.real a).2.1 = f.1 →
    ((L.real a).2.2.val ≤ f.2.val ↔ (L.real a).2.2.val ≤ (L.representative (P.group f)).2.val)
  group_order : ∀ (f u : J × Fin G), f.1 = u.1 → P.group f ≠ P.group u → f.2.val < u.2.val →
    (L.representative (P.group f)).2.val < (L.representative (P.group u)).2.val
  internal_order : ∀ (f u : J × Fin G), P.group f = P.group u → u.2.val < f.2.val →
    P.index f < P.index u
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.Grouping
section
open scoped BigOperators
namespace Kintali.QuotaSweep.Grouping.Refinement
variable {I S R F H : Type*} [DecidableEq I] [DecidableEq S] [DecidableEq R]
variable [DecidableEq F] [DecidableEq H]
variable {P : Partition F H} {C : PrivateBook I S R H} {L : PrivateBook I S R F}
variable (A : Refinement P C L)
include A
theorem same_group_impossible {unit : H → ℚ} (hw : ∀ h, 0 ≤ unit h)
    {x : PrivateRecord I S R H → ℚ} {e : R ⊕ F} {r : PrivateRecord I S R F}
    (heq : P.record (bid e) = P.record r)
    (ha : L.market.Accepts (P.expand unit x) (.inl (L.buyer e)) (bid e))
    (hlt : L.market.rank (.inr (L.site e)) (bid e) < L.market.rank (.inr (L.site e)) r)
    (hp : 0 < P.expand unit x r) : False := by
  rcases e with a | f <;> rcases r with (b | g) | v <;>
    simp only [Partition.record, Partition.edge, Sum.map_inl, Sum.map_inr, id_eq,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at heq
  · subst b
    exact (lt_irrefl _) hlt
  · have horder := A.internal_rank f g heq hlt
    have hpa := A.private_accepts (by simpa [A.fine_private] using ha)
    change 0 < fill (unit (P.group g)) (x (bid (.inr (P.group g)))) (P.index g) at hp
    change 0 < unit (P.group f) -
      fill (unit (P.group f)) (x (bid (.inr (P.group f)))) (P.index f) at hpa
    rw [heq, prior_full (hw _) horder hp, sub_self] at hpa
    exact (lt_irrefl _) hpa
variable [Fintype I] [Fintype S] [Fintype R] [Fintype H]
variable {rate : S → ℚ} {mass : I → ℚ} {unit : H → ℚ} {t : ℚ}
variable {x : PrivateRecord I S R H → ℚ}
theorem block_projects (hw : ∀ h, 0 ≤ unit h)
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    {e : R ⊕ F} (hb : L.market.Blocks (P.expand unit x) (bid e)) :
    C.market.Blocks x (bid (P.edge e)) := by
  have hbi : Sum.inl (L.buyer e) ∈ L.market.ends (bid e) := by simp
  have hsi : Sum.inr (L.site e) ∈ L.market.ends (bid e) := by simp
  have ha := hb.2 (.inl (L.buyer e)) hbi
  obtain ⟨rb, hincb, hltb, hpb⟩ := ha
  obtain ⟨rs, hincs, hlts, hps⟩ := hb.2 (.inr (L.site e)) hsi
  have hne : P.record (bid e) ≠ P.record rs :=
    fun h => A.same_group_impossible hw h (hb.2 _ hbi) hlts hps
  refine ⟨C.bid_degree _, ?_⟩
  intro v hv
  simp only [C.ends_bid, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · rw [← A.owners]
    exact ⟨P.record rb, A.maps_buyer hincb, A.buyer_rank _ _ _ hbi hincb hltb,
      A.positive_coarse hw hx hpb⟩
  · rw [← A.sites]
    exact ⟨P.record rs, A.maps_site hincs, A.site_rank _ _ _ hsi hincs hne hlts,
      A.positive_coarse hw hx hps⟩
variable [Fintype F]
theorem fine_buyer_balance
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    (b : I ⊕ F) :
    (∑ r, if Sum.inl b ∈ L.market.ends r then P.expand unit x r else 0) =
      (P.fineMass mass unit) b := by
  cases b with
  | inl i =>
    have h := C.buyer_balance hx (.inl i)
    simpa [Fintype.sum_sum_type, L.ends_bid, L.ends_outside, L.ends_vacancy,
      A.coarse_real, A.coarse_private, A.fine_real, A.fine_private,
      Partition.expand, Partition.coarseMass, Partition.fineMass, eq_comm] using h
  | inr f =>
    simp [Fintype.sum_sum_type, L.ends_bid, L.ends_outside, L.ends_vacancy, A.fine_real,
      A.fine_private, Partition.expand, Partition.fineMass]
theorem fine_site_balance
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x)
    (s : S) :
    (∑ r, if Sum.inr s ∈ L.market.ends r then P.expand unit x r else 0) = rate s*t := by
  have hg (h : H) : (∑ k : Fin (P.size h), fill (unit h) (x (bid (.inr h))) k.val) =
      x (bid (.inr h)) := by
    apply group_sum (hx.nonneg _)
    have hr := A.private_row hx h
    linarith [hx.nonneg (outside (.inr h))]
  have hpriv : (∑ f : F, if s = C.site (.inr (P.group f)) then
      fill (unit (P.group f)) (x (bid (.inr (P.group f)))) (P.index f) else 0) =
      ∑ h : H, if s = C.site (.inr h) then x (bid (.inr h)) else 0 := by
    rw [P.sum_fibers]
    simp [hg]
  have hcoarse := C.vacancy_balance hx s
  simp [Fintype.sum_sum_type, L.ends_bid, L.ends_outside, L.ends_vacancy, Book.sitePurchases,
    A.sites, Partition.edge, Partition.expand, eq_comm] at hcoarse ⊢
  erw [hpriv]
  exact hcoarse
/-- The expansion conserves individual buyer balances and site quotas, uses
only retained ordinary bids and is stable in the full elementary private
book. Real purchases and vacant masses are definitionally the original ones. -/
theorem stable_expand (hw : ∀ h, 0 ≤ unit h)
    (hx : C.market.StableOn C.retainedRecords (Book.quota rate (P.coarseMass mass unit) t) x) :
    L.market.StableOn L.retainedRecords (Book.quota rate (P.fineMass mass unit) t)
      (P.expand unit x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ((r | f) | (i | g) | s)
    · exact hx.nonneg _
    · exact fill_nonneg (hw _) _ _
    · exact hx.nonneg _
    · exact sub_nonneg.mpr (fill_le (hw _) _ _)
    · exact hx.nonneg _
  · rintro (b | s)
    · exact A.fine_buyer_balance hx b
    · exact A.fine_site_balance hx s
  · rintro (e | b | s) hc hp
    · apply L.mem_retainedRecords.mpr ((A.retained e).mpr ?_)
      exact C.mem_retainedRecords.mp
        (hx.support (bid (P.edge e)) (C.bid_degree _) (A.positive_coarse hw hx hp))
    · change (L.market.ends (outside b)).card = 2 at hc
      simp [L.ends_outside] at hc
    · change (L.market.ends (vacancy s)).card = 2 at hc
      simp [L.ends_vacancy] at hc
  · intro r hr hb
    obtain ⟨e, hm, rfl⟩ := Finset.mem_map.mp hr
    exact hx.stable (bid (P.edge e)) (C.mem_retainedRecords.mpr ((A.retained e).mp hm))
      (A.block_projects hw hx hb)
end Kintali.QuotaSweep.Grouping.Refinement
end

-- Kintali.QuotaSweep.Expansion
section
open scoped BigOperators
namespace Kintali.ExactRecovery.Sparse
open Kintali.QuotaSweep
variable {I J A H : Type*} {G : ℕ}
def groupUnit (g : Game I J) (σ : ℚ) (L : Layout I J G A H) (h : H) : ℚ :=
  if 0 < g.gain (L.representative h).1 then σ / G else 0
def siteOutside [Fintype H] [DecidableEq J] (L : Layout I J G A H) (x : R I J A H → ℚ)
    (j : J) : ℚ :=
  ∑ h, if (L.representative h).1 = j then x (outside (.inr h)) else 0
def siteCoverage [Fintype H] [DecidableEq J] (g : Game I J) (σ : ℚ) (L : Layout I J G A H)
    (x : R I J A H → ℚ) (j : J) : ℚ :=
  if 0 < g.gain j then siteOutside L x j / σ else 0
variable {L : Layout I J G A H} {P : Grouping.Partition (J × Fin G) H}
theorem coarseMass_eq (g : Game I J) (σ : ℚ) (geo : Geometry L P) :
    P.coarseMass g.prior (groupUnit g σ L) = mass g σ L := by
  funext b
  rcases b with i | h
  · rfl
  · by_cases ha : 0 < g.gain (L.representative h).1 <;>
      simp [Grouping.Partition.coarseMass, groupUnit, mass, ha, geo.size_eq]
theorem fineMass_eq (g : Game I J) (σ : ℚ) (geo : Geometry L P) :
    P.fineMass g.prior (groupUnit g σ L) = Expanded.buyerMass (G := G) g σ := by
  funext b
  rcases b with i | ⟨j,k⟩
  · rfl
  · simp [Grouping.Partition.fineMass, groupUnit, geo.same_site, Expanded.buyerMass]
variable [Fintype I] [Fintype J] [Fintype A]
variable [DecidableEq I] [DecidableEq J] [DecidableEq A]
/-- Expand the grouped private buyers and extend unlisted real records by zero. -/
def expandedAllocation (g : Game I J) (σ : ℚ) (L : Layout I J G A H)
    (P : Grouping.Partition (J × Fin G) H) (x : R I J A H → ℚ) : Expanded.R I J G → ℚ :=
  Restriction.extend L.elementary.embedRecord (P.expand (groupUnit g σ L) x)
@[simp] theorem expanded_outside (g : Game I J) (σ : ℚ) (L : Layout I J G A H)
    (P : Grouping.Partition (J × Fin G) H) (x : R I J A H → ℚ) (f : J × Fin G) :
    expandedAllocation g σ L P x (outside (.inr f)) =
      P.expand (groupUnit g σ L) x (outside (.inr f)) :=
  Restriction.extend_image L.elementary.embedRecord _ (outside (.inr f))
variable [Fintype H] [DecidableEq H] [Encodable I] [Encodable J] [Encodable A] [Encodable H]
variable {g : Game I J} {bi : I → ℕ} {si : J → ℕ} {σ t : ℚ} {x : R I J A H → ℚ}
theorem siteOutside_eq (geo : Geometry L P)
    (refines : Grouping.Refinement P (book g bi si L) (book g bi si L.elementary))
    (hs : (book g bi si L).market.StableOn (book g bi si L).retainedRecords
      (Book.quota (Expanded.siteRate g) (mass g σ L) t) x) (j : J) :
    (∑ k : Fin G, expandedAllocation g σ L P x (outside (.inr (j,k)))) = siteOutside L x j := by
  rw [← coarseMass_eq g σ geo] at hs
  let y := P.expand (groupUnit g σ L) x
  have rows (h : H) := refines.outside_fiber hs h
  have hsite (h : H) (k : Fin (P.size h)) :
      (P.enumerate.symm ⟨h,k⟩).1 = (L.representative h).1 := by
    simpa only [P.group_symm] using (geo.same_site (P.enumerate.symm ⟨h,k⟩)).symm
  calc
    _ = ∑ f : J × Fin G, if f.1 = j then y (outside (.inr f)) else 0 := by
      rw [Fintype.sum_prod_type]
      simp [y]
    _ = _ := by
      rw [P.sum_fibers]
      simp only [hsite, Finset.sum_ite_irrel, Finset.sum_const_zero]
      exact Finset.sum_congr rfl fun h _ => by by_cases e : (L.representative h).1 = j <;> simp [e, y, rows]
end Kintali.ExactRecovery.Sparse
end

-- Kintali.ExactRecovery.SparseGrouping
section
open Kintali.QuotaSweep
namespace Kintali.ExactRecovery.Sparse
variable {I J A H : Type*} {G : ℕ} [Fintype I] [Fintype J] [Encodable I] [Encodable J]
theorem low_gap (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (s : J)
    (d : I × (J × Quote G)) (f : J × Fin G) (lower : f.2.val < d.2.2.val) :
    Expanded.rank g bi si (.inr s) (bid (.inl d)) < Expanded.rank g bi si (.inr s) (bid (.inr f)) := by
  apply Expanded.rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (d.2.2.val : ℚ)) < -(2 * (f.2.val : ℚ) + 1)
  have step : (f.2.val : ℚ) + 1 ≤ d.2.2.val := by exact_mod_cast lower
  linarith
theorem high_gap (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (s : J)
    (d : I × (J × Quote G)) (f : J × Fin G) (higher : d.2.2.val ≤ f.2.val) :
    Expanded.rank g bi si (.inr s) (bid (.inr f)) < Expanded.rank g bi si (.inr s) (bid (.inl d)) := by
  apply Expanded.rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (f.2.val : ℚ) + 1) < -(2 * (d.2.2.val : ℚ))
  have step : (d.2.2.val : ℚ) ≤ f.2.val := by exact_mod_cast higher
  linarith
theorem gap_order (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (s : J)
    (f u : J × Fin G) (order : u.2.val < f.2.val) :
    Expanded.rank g bi si (.inr s) (bid (.inr f)) < Expanded.rank g bi si (.inr s) (bid (.inr u)) := by
  apply Expanded.rank_lt_of_primary
  apply WithTop.coe_lt_coe.mpr
  change -(2 * (f.2.val : ℚ) + 1) < -(2 * (u.2.val : ℚ) + 1)
  have step : (u.2.val : ℚ) < f.2.val := by exact_mod_cast order
  linarith
theorem gap_index_of_better (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (s : J)
    (f u : J × Fin G) (sameSite : f.1 = u.1)
    (better : Expanded.rank g bi si (.inr s) (bid (.inr f)) <
      Expanded.rank g bi si (.inr s) (bid (.inr u))) : u.2.val < f.2.val := by
  rcases lt_trichotomy u.2.val f.2.val with lt | eq | gt
  · exact lt
  · have eqF : f = u := Prod.ext sameSite (Fin.ext eq.symm)
    subst u
    exact (lt_irrefl _ better).elim
  · exact (lt_asymm better (gap_order g bi si s u f gt)).elim
variable [DecidableEq I] [DecidableEq J]
variable {P : Grouping.Partition (J × Fin G) H} {L : Layout I J G A H}
section
omit [Fintype I] [Fintype J] [Encodable I] [Encodable J] in
theorem record_at_real_buyer {i : I} {e : R I J A (J × Fin G)}
    (inc : Sum.inl (.inl i) ∈ L.elementary.ends e) :
    L.embedRecord (P.record e) = L.elementary.embedRecord e := by
  rcases e with (a | f) | ((b | u) | s)
  · rfl
  · simp [Layout.ends, Layout.buyer] at inc
  · rfl
  · simp [Layout.ends] at inc
  · rfl
omit [Fintype I] [Fintype J] [Encodable I] [Encodable J] in
theorem record_at_private_buyer {f : J × Fin G} {e : R I J A (J × Fin G)}
    (inc : Sum.inl (.inr f) ∈ L.elementary.ends e) :
    e = bid (.inr f) ∨ e = outside (.inr f) := by
  rcases e with (a | u) | ((b | u) | s) <;>
    simp [Layout.ends, Layout.buyer, eq_comm] at inc <;> simp [inc]
omit [Fintype I] [Fintype J] [Encodable I] [Encodable J] in
theorem records_at_site (s : J) {e : R I J A (J × Fin G)}
    (inc : Sum.inr s ∈ L.elementary.ends e) :
    (∃ a, e = bid (.inl a) ∧ s = (L.real a).2.1) ∨
    (∃ f : J × Fin G, e = bid (.inr f) ∧ s = f.1) ∨ e = vacancy s := by
  rcases e with (a | f) | (b | j)
  · exact Or.inl ⟨a,rfl,by simpa [Layout.ends, Layout.site, Layout.elementary] using inc⟩
  · exact Or.inr (Or.inl ⟨f,rfl,by simpa [Layout.ends, Layout.site, Layout.elementary] using inc⟩)
  · simp [Layout.ends] at inc
  · have eq : s = j := by simpa [Layout.ends] using inc
    exact Or.inr (Or.inr (congrArg vacancy eq.symm))
end
variable [Fintype A] [Fintype H]
theorem buyer_rank_reflect (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (b : I ⊕ (J × Fin G)) (e f : R I J A (J × Fin G))
    (he : Sum.inl b ∈ L.elementary.ends e) (hf : Sum.inl b ∈ L.elementary.ends f)
    (better : rank g bi si L.elementary (.inl b) e < rank g bi si L.elementary (.inl b) f) :
    rank g bi si L (.inl (P.buyer b)) (P.record e) < rank g bi si L (.inl (P.buyer b)) (P.record f) := by
  have expBetter := (rank_lt_iff g bi si L.elementary (.inl b) e f).mp better
  apply (rank_lt_iff ..).mpr
  rcases b with i | gap
  · rw [record_at_real_buyer he, record_at_real_buyer hf]
    exact expBetter
  · rcases record_at_private_buyer he with rfl | rfl <;>
      rcases record_at_private_buyer hf with rfl | rfl
    · exact (lt_irrefl _ better).elim
    · exact Expanded.ordinary_before_slack ..
    · exact (lt_asymm expBetter (Expanded.ordinary_before_slack ..)).elim
    · exact (lt_irrefl _ better).elim
theorem site_rank_reflect (geo : Geometry L P) (g : Game I J) (bi : I → ℕ) (si : J → ℕ)
    (s : J) (e f : R I J A (J × Fin G))
    (he : Sum.inr s ∈ L.elementary.ends e) (hf : Sum.inr s ∈ L.elementary.ends f)
    (distinct : P.record e ≠ P.record f)
    (better : rank g bi si L.elementary (.inr s) e < rank g bi si L.elementary (.inr s) f) :
    rank g bi si L (.inr s) (P.record e) < rank g bi si L (.inr s) (P.record f) := by
  have expBetter := (rank_lt_iff g bi si L.elementary (.inr s) e f).mp better
  apply (rank_lt_iff ..).mpr
  rcases records_at_site s he with ⟨a,rfl,sa⟩ | ⟨v,rfl,sv⟩ | rfl
  · rcases records_at_site s hf with ⟨c,rfl,_⟩ | ⟨w,rfl,sw⟩ | rfl
    · exact expBetter
    · apply low_gap
      apply lt_of_not_ge
      intro no
      have wrong := (geo.quote_side a w (sa.symm.trans sw)).mpr no
      exact lt_asymm expBetter (high_gap g bi si s (L.real a) w wrong)
    · exact Expanded.ordinary_before_slack ..
  · rcases records_at_site s hf with ⟨c,rfl,sc⟩ | ⟨w,rfl,sw⟩ | rfl
    · apply high_gap
      apply (geo.quote_side c v (sc.symm.trans sv)).mp
      exact le_of_not_gt (fun wrong => lt_asymm expBetter (low_gap g bi si s (L.real c) v wrong))
    · apply gap_order
      have groups : P.group w ≠ P.group v := by
        intro eq
        apply distinct
        change (bid (.inr (P.group v)) : R I J A H) = bid (.inr (P.group w))
        rw [eq]
      exact geo.group_order w v (sw.symm.trans sv) groups
        (gap_index_of_better g bi si s v w (sv.symm.trans sw) expBetter)
    · exact Expanded.ordinary_before_slack ..
  · rcases records_at_site s hf with ⟨c,rfl,_⟩ | ⟨w,rfl,_⟩ | rfl
    · exact (lt_asymm expBetter (Expanded.ordinary_before_slack ..)).elim
    · exact (lt_asymm expBetter (Expanded.ordinary_before_slack ..)).elim
    · exact (lt_irrefl _ better).elim
variable [DecidableEq A] [DecidableEq H] [Encodable A] [Encodable H]
/-- The arithmetic cut positions imply every abstract comparison required by
the stable expansion of consecutive private groups. -/
def refinement (g : Game I J) (bi : I → ℕ) (si : J → ℕ) (geo : Geometry L P) :
    Grouping.Refinement P (book g bi si L) (book g bi si L.elementary) where
  realOwner a := (L.real a).1
  coarse_real _ := rfl
  fine_real _ := rfl
  coarse_private _ := rfl
  fine_private _ := rfl
  sites e := by
    rcases e with a | f
    · rfl
    · exact (geo.same_site f).symm
  retained e := by
    rcases e with a | f
    · exact iff_of_true (real_retained ..) (real_retained ..)
    · change Sum.inr f ∈ (book g bi si L.elementary).retained ↔ Sum.inr (P.group f) ∈ (book g bi si L).retained
      rw [group_retained, group_retained, geo.same_site]
      rfl
  buyer_rank := buyer_rank_reflect g bi si
  site_rank := site_rank_reflect geo g bi si
  internal_rank f u group better := by
    have same := (geo.same_site f).symm.trans ((congrArg (fun h => (L.representative h).1) group).trans
      (geo.same_site u))
    apply geo.internal_order f u group
    apply gap_index_of_better g bi si f.1 f u same
    exact (rank_lt_iff g bi si L.elementary (.inr f.1) (bid (.inr f)) (bid (.inr u))).mp better
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.SparseContact
section
open scoped BigOperators
namespace Kintali.ExactRecovery.Sparse
open Kintali.QuotaSweep
section General
variable {I J A H : Type*} {G : ℕ}
variable [Fintype I] [Fintype J] [Fintype A] [Fintype H]
variable [DecidableEq I] [DecidableEq J] [DecidableEq A] [DecidableEq H]
variable [Encodable I] [Encodable J] [Encodable A] [Encodable H]
variable {g : Game I J} {L : Layout I J G A H} {P : Grouping.Partition (J × Fin G) H}
variable {bi : I → ℕ} {si : J → ℕ} {σ t : ℚ} {x : R I J A H → ℚ}
variable {redirect : I → J} {optional : I → J → Quote G → Bool}
theorem expanded_stable (geo : Geometry L P) (listed : ListsReal L g bi si redirect optional)
    (hσ : 0 ≤ σ) (hs : (book g bi si L).market.StableOn (book g bi si L).retainedRecords
      (Book.quota (Expanded.siteRate g) (mass g σ L) t) x) :
    Expanded.Stable g bi si redirect optional σ t (expandedAllocation g σ L P x) := by
  rw [← coarseMass_eq g σ geo] at hs
  have hw (h : H) : 0 ≤ groupUnit g σ L h := by
    unfold groupUnit
    split
    · exact div_nonneg hσ (Nat.cast_nonneg _)
    · exact le_rfl
  have h := (refinement g bi si geo).stable_expand hw hs
  rw [fineMass_eq g σ geo, ← Expanded.quota_eq_sweep] at h
  exact elementary_stable_extend listed h
theorem siteCoverage_eq_physical (geo : Geometry L P) (listed : ListsReal L g bi si redirect optional)
    (hG : 0 < G) (hσ : 0 < σ)
    (hs : (book g bi si L).market.StableOn (book g bi si L).retainedRecords
      (Book.quota (Expanded.siteRate g) (mass g σ L) t) x) (j : J) :
    siteCoverage g σ L x j = (Expanded.holdings (expandedAllocation g σ L P x)).physical g σ j := by
  rw [← Expanded.coverage_eq_physical (expanded_stable geo listed hσ.le hs) hσ hG j]
  by_cases ha : 0 < g.gain j
  · have hi : Function.Injective (fun k : Fin G => (outside (.inr (j,k)) : Expanded.R I J G)) := by
      intro k l h
      simpa using h
    simp only [siteCoverage, ha, ↓reduceIte, Market.coverage, Expanded.privateOutsideSet,
      Finset.sum_image hi.injOn]
    rw [siteOutside_eq geo (refinement g bi si geo) hs]
  · simp [siteCoverage, ha, Market.coverage, Expanded.privateOutsideSet]
end General
end Kintali.ExactRecovery.Sparse
end

-- Kintali.QuotaSweep.QuotePartitions
section
namespace Kintali.QuotaSweep
structure QuotePartition (G : ℕ) where
  groups : ℕ
  cut : Fin (groups + 1) → ℕ
  increasing : StrictMono cut
  first : cut 0 = 0
  last : cut (Fin.last groups) = G
namespace QuotePartition
variable {G : ℕ} (D : QuotePartition G)
def lo (h : Fin D.groups) : ℕ := D.cut h.castSucc
def hi (h : Fin D.groups) : ℕ := D.cut h.succ
def size (h : Fin D.groups) : ℕ := D.hi h - D.lo h
theorem lo_lt_hi (h : Fin D.groups) : D.lo h < D.hi h :=
  D.increasing (show h.val < h.val + 1 from Nat.lt_succ_self _)
theorem hi_le_end (h : Fin D.groups) : D.hi h ≤ G := by
  exact (D.increasing.monotone
    (show h.succ ≤ Fin.last D.groups from h.isLt)).trans_eq D.last
theorem separated {i j : Fin D.groups} (h : i < j) : D.hi i ≤ D.lo j :=
  D.increasing.monotone (show i.val + 1 ≤ j.val from h)
/-- List the elementary gaps in one group from highest quote to lowest. -/
def gapAt (p : Σ h : Fin D.groups, Fin (D.size h)) : Fin G :=
  ⟨D.hi p.1 - 1 - p.2.val, by
    have hPos := D.lo_lt_hi p.1
    have hEnd := D.hi_le_end p.1
    omega⟩
theorem gapAt_bounds (p : Σ h : Fin D.groups, Fin (D.size h)) :
    D.lo p.1 ≤ (D.gapAt p).val ∧ (D.gapAt p).val < D.hi p.1 := by
  have h := p.2.isLt
  dsimp only [size] at h
  change D.lo p.1 ≤ D.hi p.1 - 1 - p.2.val ∧ _
  constructor <;> first | omega | (change D.hi p.1 - 1 - p.2.val < _; omega)
theorem gapAt_injective : Function.Injective D.gapAt := by
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  have ha := D.gapAt_bounds ⟨i, a⟩
  have hb := D.gapAt_bounds ⟨j, b⟩
  change D.lo i ≤ (D.gapAt ⟨i, a⟩).val ∧ (D.gapAt ⟨i, a⟩).val < D.hi i at ha
  change D.lo j ≤ (D.gapAt ⟨j, b⟩).val ∧ (D.gapAt ⟨j, b⟩).val < D.hi j at hb
  rcases lt_trichotomy i j with h | rfl | h
  · have hs := D.separated h
    rw [eq] at ha
    omega
  · congr 1
    apply Fin.ext
    have haa := a.isLt
    have hbb := b.isLt
    dsimp only [size] at haa hbb
    have he := congrArg Fin.val eq
    change D.hi i - 1 - a.val = D.hi i - 1 - b.val at he
    omega
  · have hs := D.separated h
    rw [eq] at ha
    omega
theorem gapAt_surjective : Function.Surjective D.gapAt := by
  intro a
  let above := Finset.univ.filter fun i : Fin (D.groups + 1) => a.val < D.cut i
  have hLast : Fin.last D.groups ∈ above := by simp [above, D.last, a.isLt]
  let upper := above.min' ⟨_, hLast⟩
  have hUpper : a.val < D.cut upper := (Finset.mem_filter.mp (above.min'_mem _)).2
  have hNZ : 0 < upper.val := by
    by_contra! h
    have hZero : upper = 0 := Fin.ext (by simpa using h)
    simp [hZero, D.first] at hUpper
  let seg : Fin D.groups := ⟨upper.val - 1, by have hu := upper.isLt; omega⟩
  have hNext : seg.succ = upper := Fin.ext (by dsimp [seg]; omega)
  have hh : a.val < D.hi seg := by simpa [hi, hNext] using hUpper
  have hl : D.lo seg ≤ a.val := by
    by_contra! less
    have hm : seg.castSucc ∈ above := by simp [above, lo] at less ⊢; exact less
    have hmin := Finset.min'_le above seg.castSucc hm
    change upper.val ≤ seg.val at hmin
    dsimp [seg] at hmin
    omega
  refine ⟨⟨seg, ⟨D.hi seg - 1 - a.val, by unfold size; omega⟩⟩, Fin.ext ?_⟩
  change D.hi seg - 1 - (D.hi seg - 1 - a.val) = _
  omega
noncomputable def equivalence : (Σ h : Fin D.groups, Fin (D.size h)) ≃ Fin G :=
  Equiv.ofBijective D.gapAt ⟨D.gapAt_injective, D.gapAt_surjective⟩
def representative (h : Fin D.groups) : Fin G :=
  D.gapAt ⟨h, ⟨0, Nat.sub_pos_of_lt (D.lo_lt_hi h)⟩⟩
theorem representative_injective : Function.Injective D.representative := by
  intro i j h
  exact congrArg Sigma.fst (D.gapAt_injective h)
theorem cut_outside_open (h : Fin D.groups) (j : Fin (D.groups + 1)) :
    D.cut j ≤ D.lo h ∨ D.hi h ≤ D.cut j := by
  by_cases hc : j.val ≤ h.val
  · exact Or.inl (D.increasing.monotone (show j ≤ h.castSucc from hc))
  · exact Or.inr (D.increasing.monotone (show h.succ ≤ j from Nat.lt_of_not_ge hc))
theorem size_sum : (∑ h : Fin D.groups, D.size h) = G := by
  let c (i : Fin (D.groups + 1)) : ℤ := D.cut i
  have hs := Fin.sum_univ_succ c
  have ht := Fin.sum_univ_castSucc c
  have h := show (∑ i : Fin D.groups, ((D.size i : ℕ) : ℤ)) = (G : ℤ) by
    have hdiff (i : Fin D.groups) : (D.size i : ℤ) = c i.succ - c i.castSucc := by
      exact Int.ofNat_sub (D.lo_lt_hi i).le
    simp_rw [hdiff]
    rw [Finset.sum_sub_distrib]
    have hfirst : c 0 = 0 := by simp [c, D.first]
    have hlast : c (Fin.last D.groups) = G := by simp [c, D.last]
    linarith
  exact_mod_cast h
/-- Construct interval endpoints from an explicit set of retained
quotes containing the boundary levels. -/
def ofCuts (cuts : Finset ℕ) (hz : 0 ∈ cuts) (hg : G ∈ cuts) (hb : ∀ j ∈ cuts, j ≤ G) :
    QuotePartition G := by
  let levels := cuts.sort
  have hpos : 0 < levels.length := by
    have h : 0 ∈ levels := by simpa [levels] using hz
    exact List.length_pos_of_mem h
  let n := levels.length - 1
  have hlen : n + 1 = levels.length := by dsimp [n]; omega
  let index := finCongr hlen
  have hsort : levels.SortedLT := cuts.sortedLT_sort
  let atLevel := fun i => levels.get (index i)
  have hMono : StrictMono atLevel := fun _ _ h => hsort.strictMono_get h
  have hFirst : atLevel 0 = 0 := by
    obtain ⟨j, hj, hv⟩ := List.getElem_of_mem (show 0 ∈ levels by simpa [levels] using hz)
    let v : Fin (n + 1) := index.symm ⟨j, hj⟩
    have hValue : atLevel v = 0 := by simpa [atLevel, v] using hv
    exact Nat.le_zero.mp ((hMono.monotone (Fin.zero_le v)).trans_eq hValue)
  have hLast : atLevel (Fin.last n) = G := by
    obtain ⟨j, hj, hv⟩ := List.getElem_of_mem (show G ∈ levels by simpa [levels] using hg)
    let v : Fin (n + 1) := index.symm ⟨j, hj⟩
    have hValue : atLevel v = G := by simpa [atLevel, v] using hv
    have hlower : G ≤ atLevel (Fin.last n) := hValue ▸ hMono.monotone (Fin.le_last v)
    have hm : atLevel (Fin.last n) ∈ levels := List.get_mem ..
    exact le_antisymm (hb _ (by simpa [levels] using hm)) hlower
  exact ⟨n, atLevel, hMono, hFirst, hLast⟩
theorem exists_cut_of_mem (cuts : Finset ℕ) (hz : 0 ∈ cuts) (hg : G ∈ cuts)
    (hb : ∀ j ∈ cuts, j ≤ G) {j : ℕ} (hj : j ∈ cuts) :
    ∃ i, (ofCuts cuts hz hg hb).cut i = j := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem (show j ∈ cuts.sort by simpa using hj)
  refine ⟨⟨i, by change i < (cuts.sort.length - 1) + 1; omega⟩, ?_⟩
  exact he
end QuotePartition
end Kintali.QuotaSweep
end

-- Kintali.QuotaSweep.IntervalGroups

end BidGrouping
