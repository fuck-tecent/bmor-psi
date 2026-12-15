import Conjectures.Erdos.P1156.Bounds
import Conjectures.Erdos.P1156.Encoding
import Conjectures.Erdos.P1156.OverlapSums
import Conjectures.Erdos.P1156.Plant

-- Adapted from lefttosolve2/open-math-agents PR #282481 (Apache-2.0),
-- commit 75e5643db769f895498610f91d154f9da51101fc.

namespace OMA.S_erdos_1156
open Filter Finset Classical
open scoped Topology
noncomputable section

variable {n b : ℕ} {x : ℝ}

def missed (b : ℕ) (x : ℝ) (graph : Graph n) :=
  ∃ k, Hot b x k (family b graph) ∧ k < chi graph

lemma missed_bound : Reg fun n b x => pr n (missed b x) ≤ 8*ε := by
  filter_upwards [retain Admissibility_holds, PlantCalc.Plant_holds, Overlaps_holds] with n sz pl ov
  intro b x h
  unfold pr
  rw [← Finset.card_univ]
  refine disintegrate Finset.univ (family b) _ (by norm_num [ε]) ?_
  intro H graphs nonempty
  by_cases available : ∃ k, Hot b x k H
  · let k := Nat.find available
    obtain ⟨T, routeT⟩ := Nat.find_spec available
    obtain ⟨valid, costs⟩ := routeOK routeT
    obtain ⟨norm, cap⟩ := routeMass h routeT
    obtain ⟨single, pair⟩ := pl b x h k H T routeT
    have loss : 0 < T.loss := by
      rcases routeT.2.2.2 with ⟨_,j,r,_,rfl⟩|⟨_,M,K,r,_,rfl⟩ <;> exact Real.exp_pos _
    have pos : 0 ≤ T.cap := by
      rcases routeT.2.2.2 with ⟨_,j,r,_,rfl⟩|⟨_,M,K,r,_,rfl⟩ <;> exact (Real.exp_pos _).le
    have scale : T.ScaleOK := ⟨norm, loss.le, pos, cap, sz b x h k H T routeT⟩
    obtain ⟨first, far⟩ := useForcing nonempty costs loss single pair
    obtain ⟨farSum, closeSum⟩ := ov b x h k H T routeT
    refine trialMiss b H T nonempty _ ?_ scale first far farSum costs closeSum
    rintro graph member ⟨other, hot, above⟩
    have ident : family b graph = H := (mem_filter.mp member).2
    rw [ident] at hot
    exact valid graph member (lt_of_le_of_lt (Nat.find_min' available hot) above)
  rw [mass, L7, Finset.sum_eq_zero, zero_div]
  · norm_num [ε]
  intro graph member
  apply if_neg
  rintro ⟨other, hot, _⟩
  have ident : family b graph = H := (mem_filter.mp member).2
  rw [ident] at hot
  exact available ⟨other, hot⟩

def obstruction (b : ℕ) (x : ℝ) (k : ℕ) (graph : Graph n) :=
  Base n k ∧ ((996/1000 < x ∧ ¬HalfGood b k (x-1) (family b graph)) ∨
    (Typical b x k (family b graph) ∧
      -2*threshold n x ≤ score b x k (family b graph) ∧
      score b x k (family b graph) < threshold n x))

lemma obstruction_bound (h : RangeOK n b x) (k : ℕ) :
    pr n (obstruction b x k) ≤ 5 / tiny n := by
  have positive : 0 < tiny n := by linarith only [h.small.2.2.2]
  by_cases base : Base n k
  · by_cases sparse : x ≤ 996/1000
    · refine le_trans (prMono (B := fun graph => Middle b k (family b graph)) ?_)
        ((thinWindow h sparse base (variance h sparse)).trans
          (div_le_div_of_nonneg_right (by norm_num) positive.le))
      rintro graph ⟨_, ⟨large,_⟩ | band⟩
      · exact (not_lt.mpr sparse large).elim
      simpa only [Middle, Typical, threshold, score, if_pos sparse] using band
    have large := lt_of_not_ge sparse
    refine le_trans (prMono ?_) ((unionPr _ _).trans
      ((add_le_add (DX.halfWindow h k (x-1)) (Nw.denseWindow n b x h large k base)).trans ?_))
    · rintro graph ⟨_, ⟨_, bad⟩ | band⟩
      · exact Or.inl bad
      exact Or.inr (by simpa only [threshold, if_neg sparse] using band)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) positive.le
  have empty : (univ.filter (obstruction (n := n) b x k)) = ∅ :=
    filter_eq_empty_iff.mpr (fun _ _ bad => base bad.1)
  rw [pr, empty, card_empty, Nat.cast_zero, zero_div]
  positivity

lemma available_hot : Reg fun n b x => ∀ k, Base n k → ∀ graph : Graph n,
    Typical b x k (family b graph) → threshold n x ≤ score b x k (family b graph) →
    Hot b x k (family b graph) := by
  filter_upwards [profiles_large, eventually_ge_atTop 4] with n prof hn
  intro b x hx k hk graph typ hs
  let H := family b graph
  have hf : (fibers b H).Nonempty := ⟨graph, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hb := (nuSize hx).2.1
  by_cases small : x ≤ 996/1000
  · rw [Typical, if_pos small] at typ
    obtain ⟨j, hm, he, size⟩ := bestMatching hx small hk typ
    have params := afterSparse hx small (fromBase hk) typ hm
    obtain ⟨r, hr⟩ := prof _ _ _ params
    simp only [score, threshold, if_pos small] at hs
    have := params.2.2.1
    exact ⟨_,hb,hk,hf,Or.inl ⟨small,j,r,⟨by omega,hm,typ,hs.trans_eq he.symm,he,size,hr⟩,rfl⟩⟩
  rw [Typical, if_neg small] at typ
  simp only [score, threshold, if_neg small] at hs
  have params : ∀ P ∈ chosen b k (x-1) H, Params n (leftV P).card (k-P.card) (b-1) :=
    fun _ member => afterDense hx (fromBase hk) typ.1.2.1 rfl (mem_filter.mp member).1
  obtain ⟨M,K,lower,valid,bound⟩ := largeClass hn hk typ.1.2.2 params hs
  obtain ⟨r, hr⟩ := prof _ _ _ valid
  exact ⟨_,hb,hk,hf,Or.inr ⟨lt_of_not_ge small,M,K,r,⟨typ.1,typ.2,lower,valid,bound,hr⟩,rfl⟩⟩

lemma finite_bound : Reg fun n b x => ∀ values : Finset ℕ,
    pr n (fun graph => chi graph ∈ values) ≤ 1/4 + values.card * (5/tiny n) := by
  have reg := denseReg DenseRegular_holds
  filter_upwards [reg, clipped (lowOf reg Scarce_holds), available_hot, missed_bound]
    with n regularAt clipAt hotAt missAt
  intro b x h values
  obtain ⟨cutoff, noise⟩ := clipAt b x h
  obtain ⟨index, win, _⟩ := upperK h
  have base : Base n (index-1) := by
    have := win.1
    unfold Base
    rwa [show index - 1 + 1 = index by omega]
  let unusual := fun graph : Graph n => ¬Typical b x (index-1) (family b graph)
  let bad := fun value : ℕ => fun graph : Graph n => obstruction b x (min value cutoff - 1) graph
  let someBad := fun graph : Graph n => ∃ value ∈ values, bad value graph
  have tail : pr n someBad ≤ values.card * (5/tiny n) := by
    refine (coverPr values someBad bad (fun _ witness => witness)).trans ?_
    refine (sum_le_sum (g := fun _ => 5/tiny n) (fun value _ =>
      obstruction_bound h (min value cutoff - 1))).trans ?_
    rw [sum_const, nsmul_eq_mul]
  have cover : ∀ graph : Graph n, chi graph ∈ values →
      Noise n b x cutoff graph ∨ unusual graph ∨ missed b x graph ∨ someBad graph := by
    intro graph member
    by_cases low : Noise n b x cutoff graph
    · exact Or.inl low
    by_cases atypical : unusual graph
    · exact Or.inr (.inl atypical)
    right
    right
    by_cases exceptional : someBad graph
    · exact Or.inr exceptional
    left
    unfold Noise at low
    push Not at low
    let val := min (chi graph) cutoff
    let k := val-1
    have large : 2 ≤ val := low.1.1
    have succ : k + 1 = val := by unfold k; omega
    have bk : Base n k := by unfold Base; rw [succ]; exact low.1
    have short : Short n k val := by
      refine ⟨low.1,by omega,?_⟩
      rw [← succ, Nat.cast_add, Nat.cast_one]
      exact le_add_of_nonneg_right (by unfold powN; positivity)
    have good : Typical b x k (family b graph) := by
      have initial : Typical b x (index-1) (family b graph) := not_not.mp atypical
      unfold Typical at initial ⊢
      split_ifs at initial ⊢ with small
      · exact initial
      refine ⟨⟨initial.1.1,initial.1.2.1,?_⟩,initial.2⟩
      by_contra failure
      exact exceptional ⟨chi graph, member, bk, Or.inl ⟨lt_of_not_ge small, failure⟩⟩
    have high : threshold n x ≤ score b x k (family b graph) := by
      by_contra! below
      apply exceptional
      refine ⟨chi graph,member,bk,Or.inr ⟨good,?_,below⟩⟩
      have lower : -threshold n x ≤ score b x val (family b graph) := low.2
      linarith only [stable h bk short good, lower]
    exact ⟨k, hotAt b x h k bk graph good high, short.2.1.trans_le (min_le_left _ _)⟩
  refine (prMono cover).trans ((unionPr _ _).trans ?_)
  have uncommon : pr n unusual ≤ 1/80 := regularAt b x h _ base
  have miss := missAt b x h
  unfold ε at miss
  linarith only [noise, uncommon, miss, tail, unionPr unusual (fun graph => missed b x graph ∨ someBad graph),
    unionPr (missed b x) someBad]

theorem both :
    (¬ ∃ (C : ℕ) (S : ℕ → Finset ℕ), (∀ n, (S n).card ≤ C) ∧
      Tendsto (fun n : ℕ => sampleProb1156 n (fun k => k ∈ S n)) atTop (𝓝 1)) ∧
    ∃ ω : ℕ → ℝ, Tendsto ω atTop atTop ∧ ∀ f : ℕ → ℝ, ∀ᶠ n : ℕ in atTop,
      sampleProb1156 n (fun k => |(k : ℝ) - f n| < ω n) < 1/2 := by
  constructor
  · rintro ⟨C, S, size, tend⟩
    have growth : Tendsto tiny atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, rangeAt, boundAt, big, high⟩ := (splitRange.and (finite_bound.and
      ((growth.eventually (eventually_ge_atTop (100*(C:ℝ)+1))).and
        (tend.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))))).exists
    obtain ⟨b,x,h⟩ := rangeAt
    have pos : 0 < tiny n := by linarith only [h.small.2.2.2]
    have count : ((S n).card:ℝ) ≤ C := by exact_mod_cast size n
    have tail : ((S n).card:ℝ) * (5/tiny n) ≤ 1/10 := by
      rw [← mul_div_assoc, div_le_iff₀ pos]
      linarith
    change 1/2 < sampleProb1156 n (fun k => k ∈ S n) at high
    rw [sampleProb1156_eq] at high
    linarith only [high, tail, boundAt b x h (S n)]
  obtain ⟨ω, growth, bound⟩ := main_of_lemmas Scarce_holds Narrow_holds DenseRegular_holds
    Admissibility_holds PlantCalc.Plant_holds Overlaps_holds
  refine ⟨ω, growth, fun center => ?_⟩
  filter_upwards [bound center] with n small
  rw [sampleProb1156_eq]
  exact small

end
end OMA.S_erdos_1156
