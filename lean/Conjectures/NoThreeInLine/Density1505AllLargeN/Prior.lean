import Conjectures.NoThreeInLine.Density1505AllLargeN.Grid
import Conjectures.NoThreeInLine.Density1505AllLargeN.Groups

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- JointScanEarlierPairs -/
namespace Radial1505
namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

def before (v : Point) : List Point → List Point
  | [] => []
  | x :: t => if x = v then [] else x :: before v t

noncomputable def orderedPairs (v : Point) : List Point → Finset (Point × Point)
  | [] => ∅
  | j :: t => ({j} ×ˢ t.toFinset.filter (col v j)) ∪ orderedPairs v t

noncomputable def priorPairs (l : List Point) (v : Point) := orderedPairs v (before v l)

theorem before_of_notMem {v : Point} {l : List Point} (h : v ∉ l) : before v l = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have hn : x ≠ v := fun e => h (by simp [e])
    simp [before,hn,ih (fun hv => h (List.mem_cons_of_mem _ hv))]

theorem before_append_of_mem {v : Point} {l : List Point} (h : v ∈ l) (t : List Point) :
    before v (l++t) = before v l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases hn : x = v
    · simp [before,hn]
    · simp [before,hn,ih ((List.mem_cons.mp h).resolve_left (Ne.symm hn))]

theorem before_split {v : Point} {l : List Point} (h : v ∉ l) (tail : List Point) :
    before v (l++v::tail) = l := by
  induction l with
  | nil => simp [before]
  | cons x l ih =>
    have hn : x ≠ v := fun e => h (by simp [e])
    simp [before,hn,ih (fun hh => h (List.mem_cons_of_mem _ hh))]

private theorem mem_before {v x : Point} {l : List Point} (h : x ∈ before v l) : x ∈ l := by
  induction l with
  | nil => simp [before] at h
  | cons a t ih =>
    by_cases ha : a = v
    · simp [before,ha] at h
    · simp only [before,ha,ite_false,List.mem_cons] at h
      exact h.elim (fun h => h ▸ List.mem_cons_self ..) (fun h => List.mem_cons_of_mem _ (ih h))

theorem ordered_endpoints (v : Point) (l : List Point) (a b : Point)
    (h : (a,b) ∈ orderedPairs v l) : a ∈ l ∧ b ∈ l ∧ col v a b := by
  induction l with
  | nil => simp [orderedPairs] at h
  | cons x t ih =>
    rcases mem_union.mp h with hg | hg
    · obtain ⟨ha,hb⟩ := mem_product.mp hg
      obtain rfl : a = x := mem_singleton.mp ha
      have hy := mem_filter.mp hb
      exact ⟨List.mem_cons_self ..,List.mem_cons_of_mem _ (List.mem_toFinset.mp hy.1),hy.2⟩
    · obtain ⟨ha,hb,hc⟩ := ih hg
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hc⟩

theorem prior_endpoints (l : List Point) (v a b : Point) (h : (a,b) ∈ priorPairs l v) :
    a ∈ l ∧ b ∈ l ∧ col v a b := by
  obtain ⟨ha,hb,hc⟩ := ordered_endpoints v _ a b h
  exact ⟨mem_before ha,mem_before hb,hc⟩

theorem before_eq_take (v : Point) (l : List Point) : before v l = l.take (l.idxOf v) := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    by_cases h : x = v
    · subst x; simp [before]
    · simp [before,h,List.idxOf_cons_ne t h,ih]

theorem ordered_indices (v : Point) (l : List Point) (hn : l.Nodup) {a b : Point}
    (h : (a,b) ∈ orderedPairs v l) : l.idxOf a < l.idxOf b := by
  induction l with
  | nil => simp [orderedPairs] at h
  | cons x t ih =>
    have hnot := (List.nodup_cons.mp hn).1
    rcases mem_union.mp h with hg|hg
    · obtain ⟨hx,hy⟩ := mem_product.mp hg
      obtain rfl : a = x := mem_singleton.mp hx
      have hb := List.mem_toFinset.mp (mem_filter.mp hy).1
      have hxb : a ≠ b := fun he => hnot (he ▸ hb)
      simp [List.idxOf_cons_ne t hxb]
    · have he := ordered_endpoints v t a b hg
      have hxa : x ≠ a := fun h => hnot (h ▸ he.1)
      have hxb : x ≠ b := fun h => hnot (h ▸ he.2.1)
      simpa only [List.idxOf_cons_ne t hxa,List.idxOf_cons_ne t hxb,Nat.succ_lt_succ_iff]
        using ih hn.of_cons hg

theorem prior_indices (v : Point) (l : List Point) (hn : l.Nodup) {a b : Point}
    (h : (a,b) ∈ priorPairs l v) : l.idxOf a < l.idxOf b ∧ l.idxOf b < l.idxOf v := by
  have hi := ordered_endpoints v (before v l) a b h
  have hh : before v l <+: l := by rw [before_eq_take];exact List.take_prefix ..
  have hlen : (before v l).length = l.idxOf v := by
    rw [before_eq_take,List.length_take,Nat.min_eq_left List.idxOf_le_length]
  have ho := ordered_indices v (before v l) (hn.sublist hh.sublist) h
  rw [← hh.idxOf_eq_of_mem hi.1, ← hh.idxOf_eq_of_mem hi.2.1]
  exact ⟨ho,hlen ▸ List.idxOf_lt_length_of_mem hi.2.1⟩

theorem prior_distinct (v : Point) (l : List Point) (hn : l.Nodup) {a b : Point}
    (h : (a,b) ∈ priorPairs l v) : a ≠ b ∧ a ≠ v ∧ b ≠ v := by
  obtain ⟨h₁,h₂⟩ := prior_indices v l hn h
  exact ⟨fun h => h₁.ne (congrArg (fun x => l.idxOf x) h),fun h => (h₁.trans h₂).ne (congrArg (fun x => l.idxOf x) h),
    fun h => h₂.ne (congrArg (fun x => l.idxOf x) h)⟩

theorem ordered_snoc (v x : Point) (l : List Point) :
    orderedPairs v (l++[x]) = orderedPairs v l ∪
      ((l.toFinset.filter (fun j => col v j x)) ×ˢ {x}) := by
  induction l with
  | nil => simp [orderedPairs]
  | cons j t ih =>
    ext ⟨a,b⟩
    simp only [List.cons_append,orderedPairs,ih,mem_union,mem_product,mem_singleton,
      mem_filter,List.mem_toFinset,List.mem_append,List.mem_cons]
    by_cases h : a = j <;> by_cases h' : b = x <;> simp_all
    tauto

theorem prior_snoc (v x : Point) (l : List Point) : priorPairs (l++[x]) v = priorPairs l v ∪
    (if x ≠ v ∧ v ∉ l then (l.toFinset.filter (fun j => col v j x)) ×ˢ {x} else ∅) := by
  unfold priorPairs
  by_cases hv : v ∈ l
  · simp [before_append_of_mem hv,hv]
  · by_cases hx : x = v
    · subst x
      simp [before_split hv,before_of_notMem hv]
    · have hnot : v ∉ l++[x] := by simp [hv,Ne.symm hx]
      simp [hv,hx,before_of_notMem hnot,before_of_notMem hv,ordered_snoc]

theorem ordered_mass (m : Point → ℝ) (v : Point) (l : List Point) (hn : l.Nodup) :
    (∑ e ∈ orderedPairs v l, m e.1*m e.2) = PairFamilyBound.pairMass v m l := by
  induction l with
  | nil => simp [orderedPairs,PairFamilyBound.pairMass]
  | cons x t ih =>
    have hf := (List.nodup_cons.mp hn).1
    have hd : Disjoint ({x} ×ˢ t.toFinset.filter (col v x)) (orderedPairs v t) := by
      rw [disjoint_left]
      rintro ⟨a,b⟩ ha hb
      exact hf ((mem_singleton.mp (mem_product.mp ha).1) ▸ (ordered_endpoints v t a b hb).1)
    rw [orderedPairs,sum_union hd,ih hn.of_cons,PairFamilyBound.pairMass,sum_product]
    simp only [sum_singleton]
    rw [← mul_sum]
    congr 2
    unfold PairFamilyBound.partners
    rw [←List.sum_toFinset _ hn.of_cons,sum_filter]

theorem prior_mass_eq {m : Point → ℝ} {v : Point} {l tail : List Point}
    (hn : (l++v::tail).Nodup) :
    (∑ e ∈ priorPairs (l++v::tail) v, m e.1*m e.2) = PairFamilyBound.pairMass v m l := by
  have hl := List.nodup_append.mp hn
  have hv : v ∉ l := fun h => hl.2.2 _ h _ (by simp) rfl
  simpa only [priorPairs,before_split hv] using ordered_mass m v l hl.1

private theorem selected_seen {x : Point} {past : List Visit} (hx : x ∈ selected past) :
    x ∈ past.map Visit.point := by
  induction past with
  | nil => simp [selected] at hx
  | cons e past ih =>
    by_cases he : e.result = .success
    · rw [selected,ite_eq_left he] at hx
      exact List.mem_cons.mpr ((mem_insert.mp hx).imp_right ih)
    · rw [selected,ite_eq_right he] at hx
      exact List.mem_cons_of_mem _ (ih hx)

private theorem chance_zero {x : Point} {past : List Visit} (hx : x ∉ past.map Visit.point) :
    chances x past = 0 := by
  unfold chances
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  have hne : x ≠ e.point := fun h => hx (h ▸ List.mem_map_of_mem (f:=Visit.point) he)
  exact ite_eq_right hne

def skippedZero (past : List Visit) : Prop := ∀ e ∈ past, e.result = .skipped → e.chance = 0

private noncomputable def term (past : List Visit) (e : Point × Point) : ℝ :=
  (if e.1 ∈ selected past then 1 else 0)*chances e.2 past

private theorem same_term (e : Visit) (past : List Visit) (a b : Point)
    (ha : a ≠ e.point) (hb : b ≠ e.point) : term (e::past) (a,b) = term past (a,b) := by
  by_cases he : e.result = .success <;> simp [term,selected,chances,he,ha,hb]

private theorem incoming_sum (v : Point) (e : Visit) (past : List Visit)
    (hx : e.point ∉ past.map Visit.point) :
    (∑ q ∈ (((past.map Visit.point).toFinset.filter (fun j => col v j e.point)) ×ˢ {e.point}),
      term (e::past) q) = e.chance*(occupation v e.point past : ℝ) := by
  classical
  let S := (past.map Visit.point).toFinset.filter (fun j => col v j e.point)
  have hcnt : S.filter (fun j => j ∈ selected past) = (selected past).filter (col v e.point) := by
    ext j
    simp only [S,mem_filter,List.mem_toFinset]
    exact ⟨fun h => ⟨h.2,col_swap h.1.2⟩,fun h => ⟨⟨selected_seen h.1,col_swap h.2⟩,h.1⟩⟩
  rw [sum_product]
  simp only [sum_singleton]
  calc
    _ = ∑ j ∈ S, (if j ∈ selected past then 1 else 0)*e.chance := by
      apply sum_congr rfl
      intro j hj
      have hne : j ≠ e.point := fun h => hx (h ▸ (List.mem_toFinset.mp (mem_filter.mp hj).1))
      have hcx : chances e.point (e::past) = e.chance := by
        simp only [chances,List.map_cons,List.sum_cons,ite_true]
        change e.chance + chances e.point past = e.chance
        rw [chance_zero hx,add_zero]
      by_cases he : e.result = .success <;> simp [term,hcx,selected,he,hne]
    _ = _ := by
      rw [←sum_mul,mul_comm]
      congr 1
      unfold occupation
      rw [←hcnt]
      simp only [←Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem risk_history_pairs (v : Point) (past : List Visit)
    (hn : (past.map Visit.point).Nodup) (hz : skippedZero past) :
    riskAt v past = ∑ q ∈ priorPairs (past.map Visit.point).reverse v, term past q := by
  induction past with
  | nil => simp [riskAt,Mixed.total,priorPairs,before,orderedPairs]
  | cons e past ih =>
    have hx : e.point ∉ past.map Visit.point := (List.nodup_cons.mp hn).1
    have hi := ih hn.of_cons (fun d hd => hz d (List.mem_cons_of_mem _ hd))
    let l := (past.map Visit.point).reverse
    have hold : (∑ q ∈ priorPairs l v, term (e::past) q) = riskAt v past := by
      rw [hi]
      apply sum_congr rfl
      rintro ⟨a,b⟩ hq
      have he := prior_endpoints l v a b hq
      exact same_term _ _ _ _ (fun h => hx (h ▸ (List.mem_reverse.mp he.1)))
        (fun h => hx (h ▸ (List.mem_reverse.mp he.2.1)))
    simp only [List.map_cons,List.reverse_cons,prior_snoc]
    change _ = ∑ q ∈ priorPairs l v ∪ _, term (e::past) q
    by_cases h : e.point ≠ v ∧ v ∉ l
    · rw [ite_eq_left h]
      have hd : Disjoint (priorPairs l v) ((l.toFinset.filter (fun j => col v j e.point)) ×ˢ {e.point}) := by
        rw [disjoint_left]
        rintro ⟨a,b⟩ h₁ h₂
        have he := mem_singleton.mp (mem_product.mp h₂).2
        exact hx (he ▸ (List.mem_reverse.mp (prior_endpoints l v a b h₁).2.1))
      rw [sum_union hd,hold]
      have hv : v ∉ past.map Visit.point := by simpa [l] using h.2
      have hnew := incoming_sum v e past hx
      simp only [l,List.toFinset_reverse] at *
      rw [hnew]
      by_cases hsk : e.result = .skipped
      · simp [riskAt,Mixed.total,hsk,hz e (List.mem_cons_self ..) hsk]
      · simp [riskAt,Mixed.total,hsk,pairRiskCharge,h.1,hv]
    · rw [ite_eq_right h,union_empty,hold]
      have hg : ¬(e.point ≠ v ∧ v ∉ past.map Visit.point) := by simpa [l] using h
      have he : pairRiskCharge v past e.point e.chance = 0 := by rw [pairRiskCharge,ite_eq_right hg]
      simp [riskAt,Mixed.total,he]

theorem risk_on_path {n : ℕ} (rule : Rule n) (v : Point) (order : List Point)
    (hn : order.Nodup) (o : State n) (path : Path rule order (initial n) o) :
    riskAt v o.history = ∑ q ∈ priorPairs order v, (if q.1 ∈ o.sites then (1:ℝ) else 0)*chances q.2 o.history := by
  have hpts : o.history.map Visit.point = order.reverse := by simpa [initial] using path.history_points
  have hi : skippedZero o.history ∧ o.sites = selected o.history := by
    apply path.invariant (P:=fun s => skippedZero s.history ∧ s.sites = selected s.history)
      (by simp [skippedZero,initial,selected])
    intro x s s' he hs
    cases he with
    | skip | failure | success =>
      constructor
      · simpa [skippedZero] using hs.1
      · simp [selected,hs.2]
  have hh := risk_history_pairs v o.history (by simpa [hpts] using hn) hi.1
  simpa [hpts,term,hi.2] using hh

end Wavefront.JointScan.Paper
end Radial1505

/- JointScanRootedWord -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

def newTags : Finset Point → List Tag → List Tag
  | _, [] => []
  | old, t::ts => if t.site ∈ old then newTags old ts else t :: newTags (insert t.site old) ts

theorem newTags_mem {l : List Tag} {old : Finset Point} {t : Tag} (h : t ∈ newTags old l) :
    t ∈ l ∧ t.site ∉ old := by
  induction l generalizing old with
  | nil => simp [newTags] at h
  | cons u us ih =>
    rw [newTags] at h
    split at h
    next hh =>
      have he := ih h
      exact ⟨List.mem_cons_of_mem _ he.1,he.2⟩
    next hh =>
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨List.mem_cons_self ..,hh⟩
      · have he := ih h
        exact ⟨List.mem_cons_of_mem _ he.1,fun hz => he.2 (mem_insert_of_mem hz)⟩

theorem newTags_nodup (l : List Tag) (old : Finset Point) : (ids (newTags old l)).Nodup := by
  induction l generalizing old with
  | nil => simp [newTags,ids]
  | cons t ts ih =>
    rw [newTags]
    split
    · exact ih _
    · apply List.nodup_cons.mpr
      refine ⟨?_,ih _⟩
      intro ht
      obtain ⟨z,hz,he⟩ := List.mem_map.mp ht
      exact (newTags_mem hz).2 (he ▸ mem_insert_self ..)

theorem newTags_length (l : List Tag) (old : Finset Point) : (newTags old l).length ≤ l.length := by
  induction l generalizing old with
  | nil => rfl
  | cons t ts ih =>
    rw [newTags]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

theorem newTags_mass (m : Point → ℝ) (l : List Tag) (old : Finset Point) :
    extension (fun _ => 1) m old l = eval (fun t => m t.site) (newTags old l) := by
  induction l generalizing old with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.site ∈ old <;> simp [extension,newTags,h,ih,eval]

theorem newTags_product (m : Point → ℝ) (l : List Tag) (old : Finset Point) :
    extension (fun _ => 1) m old l = ∏ i ∈ (ids l).toFinset \ old, m i := by
  induction l generalizing old with
  | nil => simp [extension,ids]
  | cons t ts ih =>
    by_cases ht : t.site ∈ old
    · have he : (ids (t::ts)).toFinset \ old = (ids ts).toFinset \ old := by
        ext x; by_cases h : x=t.site <;> simp [ids,h,ht]
      simp [extension,ht,he,ih]
    · have he : (ids (t::ts)).toFinset \ old = insert t.site ((ids ts).toFinset \ insert t.site old) := by
        ext x; by_cases h : x=t.site <;> simp [ids,h,ht]
      simp [extension,ht,he,ih]

private theorem eval_nn (f : Tag → ℝ) (l : List Tag) (h : ∀ t ∈ l, 0 ≤ f t) : 0 ≤ eval f l := by
  induction l with
  | nil => exact zero_le_one
  | cons t ts ih => exact mul_nonneg (h _ (List.mem_cons_self ..)) (ih fun u hu => h _ (List.mem_cons_of_mem _ hu))

theorem eval_le_newTags (f : Tag → ℝ) (l : List Tag) (old : Finset Point)
    (h : ∀ t ∈ l, 0 ≤ f t ∧ f t ≤ 1) : eval f l ≤ eval f (newTags old l) := by
  induction l generalizing old with
  | nil => exact le_rfl
  | cons t ts ih =>
    have ht := h t (List.mem_cons_self ..)
    have htail (u) (hu : u ∈ ts) := h u (List.mem_cons_of_mem _ hu)
    rw [newTags,eval]
    split
    · have hn := eval_nn f ts (fun u hu => (htail u hu).1)
      simpa only [one_mul] using mul_le_mul ht.2 (ih old htail) hn zero_le_one
    · exact mul_le_mul_of_nonneg_left (ih _ htail) ht.1

noncomputable def rootedPay {n : ℕ} (P : Paper.Policy) (v : Point) (l : List Tag) (o : State n) : ℝ :=
  (Paper.ledger P v o.history).weight * eval (amplitude o.history) l

/-- Mixed-moment estimate with the extra unmasked, unretired factor Z_v.
Every site in the label list is distinct and different from v. -/
theorem rooted_distinct {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (v : Point) (hv : v ∈ board n) (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n)
    (hne : v ∉ ids l) (hnd : (ids l).Nodup) (r : ℕ) (hk : l.length ≤ r)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n)
    (β B : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hB : 0 ≤ B)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (hline : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
      ∀ o : State n, Path (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o →
        total (lineChance a b) o.history ≤ B) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (rootedPay (Paper.criterion n ε m) v l) ≤
      Real.exp (4*((r+1).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β+B)) * eval (fun t => m t.site) l := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let U := SiteSet l
  let V := Taken l
  have hr : v ∉ U := fun h => hne (List.mem_toFinset.mp h)
  have hU : U ⊆ board n := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hl t ht
  have hVU : V ⊆ U := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mp ht).1)
  by_cases hpos : ∀ t ∈ l, 0 < m t.site
  · have noMask : masked P (fun _ _ => false) = Paper.raw P := by funext i h x; simp [masked]
    have cor := criterion_moment ε m small hm (insert v U) U V (insert_subset hv hU)
      (fun i hi => by
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hVU hi))
        exact hpos t ht) (fun _ _ => false) (by simp) order hb β hβ.1 hβ.2 hcap
      (fun _ => true) (fun _ => B) (by simp) (fun a ha b hb' hn _ => hline a ha b hb' hn)
    change T.expect _ ≤ _
    have hcard : (insert v U).card ≤ r+1 := by
      rw [card_insert_of_notMem hr]
      have he : U.card = l.length := by
        change (ids l).toFinset.card = l.length
        rw [List.toFinset_card_of_nodup hnd];exact List.length_map _
      omega
    have hd := Nat.choose_le_choose 2 hcard
    have cc : 0 ≤ (n:ℝ)^(-ε/2)+β+B := add_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _) hβ.1) hB
    have hc : T.expect (fun o => terminal (insert v U) U V m (Paper.raw P) o.history) ≤
        Real.exp (4*((r+1).choose 2:ℝ)*((n:ℝ)^(-ε/2)+β+B)) := by
      rw [←noMask]
      apply cor.trans (Real.exp_le_exp.mpr ?_)
      simp only [ite_true,sum_const,card_powersetCard,nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right
        (show (((insert v U).card.choose 2:ℕ):ℝ) ≤ (r+1).choose 2 by exact_mod_cast hd) cc
      linarith
    have hw : 0 ≤ eval (fun t => m t.site) l := by
      rw [eval_sites _ m hnd];exact prod_nonneg fun i _ => hm i
    calc
      _ ≤ T.expect (fun o => terminal (insert v U) U V m (Paper.raw P) o.history * eval (fun t => m t.site) l) := by
        apply expect_mono_support
        intro o ho
        apply le_of_eq
        have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
        let F := fun i => terminalObs U V m (Paper.raw P) i o.history
        have hf (t : Tag) (ht : t ∈ l) : amplitude o.history t = F t.site * m t.site := by
          have hmem : t.site ∈ U := List.mem_toFinset.mpr (List.mem_map_of_mem ht)
          have hiff := taken_iff hnd ht
          have hmne := (hpos t ht).ne'
          cases hp : t.pick
          · have hnot : t.site ∉ V := fun hh => (by simpa [hp] using hiff.mp hh : False)
            simp [amplitude,hp,F,terminal_chance (Paper.enabled P m) m (Paper.raw P) U V t.site
              hmem hnot hmne order o path,hmne]
          · simp [amplitude,hp,F,terminal_selection U V m (Paper.raw P) t.site (hiff.mpr hp),ite_mul,hmne]
        have hroot : terminalObs U V m (Paper.raw P) v o.history = (Paper.ledger P v o.history).weight := by
          have hnV : v ∉ V := fun h => hr (hVU h)
          simp [terminalObs,observable,hr,hnV,Paper.weight_eq]
        unfold rootedPay terminal
        rw [eval_congr _ _ _ hf,eval_mul,eval_sites _ F hnd,prod_insert hr,hroot]
        exact (mul_assoc ..).symm
      _ = T.expect (fun o => terminal (insert v U) U V m (Paper.raw P) o.history) * eval (fun t => m t.site) l :=
        T.expect_scale _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hw
  · push Not at hpos
    obtain ⟨t,ht,hz⟩ := hpos
    have hm0 := le_antisymm hz (hm t.site)
    rw [eval_zero _ ht hm0,mul_zero]
    let f := fun o : State n => if t.site ∈ o.sites then (1:ℝ) else 0
    have hz : T.expect f = 0 := by
      change (scan (Paper.paperRule P m) order (initial n)).expect
        (fun o => if t.site ∈ o.sites then 1 else 0) = 0
      rw [←marginal_as_expect]
      change marginal (boardLaw (compensatedRule (Paper.enabled P m) m (Paper.raw P)) order) t.site = _
      rw [compensated_marginal];simp [hm0,Tree.expect_const]
    apply le_of_eq (null_payoff T f _ (fun o => by simp [f];split <;> norm_num) hz ?_)
    intro o ho hf
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    have hh := balance_on_path (Paper.enabled P m) m (Paper.raw P) t.site order o path
    have hnot : t.site ∉ o.sites := by simpa [f] using hf
    have hns : t.site ∉ Paper.selected o.history :=
      fun h => hnot ((Paper.terminal_coherent P m small order o path).selected_eq ▸ h)
    simp [hm0] at hh
    have he := eval_zero (amplitude o.history) ht (by simp [amplitude,hns,hh])
    simp [rootedPay,he]

theorem rooted_word {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (v : Point) (hv : v ∈ board n) (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n)
    (hne : v ∉ ids l) (r : ℕ) (hk : l.length ≤ r)
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board n)
    (β B : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hB : 0 ≤ B)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (hline : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
      ∀ o : State n, Path (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o →
        total (lineChance a b) o.history ≤ B) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (rootedPay (Paper.criterion n ε m) v l) ≤
      Real.exp (4*((r+1).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β+B)) * extension (fun _ => 1) m ∅ l := by
  let l' := newTags ∅ l
  have hi : SiteSet l' ⊆ SiteSet l := by
    rintro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (newTags_mem ht).1)
  have hz : v ∉ ids l' := fun hh => hne (List.mem_toFinset.mp (hi (List.mem_toFinset.mpr hh)))
  have hs := Finset.insert_subset_insert v hi
  have hd := rooted_distinct ε m small hm v hv l' (fun t ht => hl t (newTags_mem ht).1) hz
    (newTags_nodup l ∅) r ((newTags_length l ∅).trans hk) order hb β B hβ hB hcap
    (fun a ha b hb' => hline a (hs ha) b (hs hb'))
  rw [newTags_mass]
  apply le_trans _ hd
  apply expect_mono_support
  intro o ho
  have path := path_of_support (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o ho
  apply mul_le_mul_of_nonneg_left (eval_le_newTags _ _ _ ?_)
    (Paper.weight_nonneg _ _ _ (Paper.terminal_coherent _ _ small _ _ path).valid)
  intro t ht
  by_cases hp : t.pick = true
  · simp [amplitude,hp]; split <;> norm_num
  · have hh := probability_cap (Paper.criterion n ε m) m t.site β hβ.1 small.1
      ⟨hm _,hcap _ (hl t ht)⟩ order o path
    simpa [amplitude,hp] using And.intro hh.1 (hh.2.trans (by linarith [hβ.2] : β ≤ 1))

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- JointScanActualWord -/
namespace Radial1505
namespace Wavefront.SweepApplication

open JointScan JointScan.Paper JointScan.Mixed JointScan.Mixed.Groups Finset Filter
open scoped Topology Classical

def SeparatedWord (D : ℕ) (v : Point) (l : List Tag) : Prop :=
  ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b → D < lineHeight a b

noncomputable def noise (k : ℕ) : ℝ := (6*(k:ℝ))^(-margin/2)
noncomputable def farCost (D k : ℕ) : ℝ := 400*((311/50)/(D:ℝ)+1/logSide k+2*trialCap k)
noncomputable def farLimit (D : ℕ) : ℝ := 400*((311/50)/(D:ℝ))

private theorem noise_zero : Tendsto noise atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num [margin] : 0 < margin/2)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6))
  change Tendsto (fun k : ℕ => (6*(k:ℝ))^(-margin/2)) atTop (𝓝 0)
  simpa [Function.comp_def,neg_div] using h

private theorem far_cost_limit (D : ℕ) : Tendsto (farCost D) atTop (𝓝 (farLimit D)) := by
  have hlog : Tendsto (fun k : ℕ => 1/logSide k) atTop (𝓝 0) := by
    simpa [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp logSide_atTop
  have h := ((hlog.const_add ((311/50)/(D:ℝ))).add (trialCap_zero.const_mul 2)).const_mul 400
  change Tendsto (fun k : ℕ => 400*((311/50)/(D:ℝ)+1/logSide k+2*trialCap k)) atTop _
  simpa [farLimit] using h

private theorem far_limit_zero : Tendsto farLimit atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  change Tendsto (fun D : ℕ => 400*((311/50)/(D:ℝ))) atTop (𝓝 0)
  simpa [Function.comp_def,div_eq_mul_inv] using (hi.const_mul ((311:ℝ)/50)).const_mul 400

/-- Fixed-word input to the kth-moment expansion, including repeated
sites and zero masses. The cutoff is independent of board size.
The first occurrence of every site pays its mass, every later one pays one. -/
theorem rooted_word_bounds (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    ∀ v ∈ board (6*k), ∀ l : List Tag, (∀ t ∈ l, t.site ∈ board (6*k)) →
      v ∉ ids l → l.length ≤ r →
      (tree k).expect (rootedPay (policy k) v l) ≤ C * extension (fun _ => 1) (weight k) ∅ l ∧
      (SeparatedWord D v l → (tree k).expect (rootedPay (policy k) v l) ≤
        (1+η)*extension (fun _ => 1) (weight k) ∅ l) := by
  let B : ℝ := 4*((r+1).choose 2)
  have hB : 0 ≤ B := by dsimp [B];positivity
  have hDlim : Tendsto (fun D : ℕ => Real.exp (B*farLimit D)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto (B*0)).comp (far_limit_zero.const_mul B)
  obtain ⟨D,hD,heD⟩ := ((eventually_gt_atTop 0).and
    (hDlim.eventually_lt_const (show 1 < 1+η by linarith))).exists
  have hcoeff : Tendsto (fun k : ℕ => Real.exp (B*(noise k+trialCap k+farCost D k))) atTop
      (𝓝 (Real.exp (B*farLimit D))) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
      (((noise_zero.add trialCap_zero).add (far_cost_limit D)).const_mul B)
  refine ⟨D,hD,Real.exp (B*1202),Real.exp_pos _,?_⟩
  filter_upwards [hcoeff.eventually_lt_const heD,eventual_line_budget,eventually_half,
      (trialCap_zero.eventually_le_const (by norm_num : (0:ℝ)<1/2)),
      (noise_zero.eventually_le_const zero_lt_one),(tendsto_atTop.1 logSide_atTop 1),
      eventually_gt_atTop 0] with k he hlines hh hcap hnoise hlog hk
  intro v hv l hl hne hklen
  have hsmall : Small (policy k) (weight k) (6*k) :=
    ⟨hh.1,fun v hv => ⟨(hh.2 v hv).1,((hh.2 v hv).2).trans_lt (by norm_num)⟩⟩
  have hsub : insert v (SiteSet l) ⊆ board (6*k) := by
    apply insert_subset hv
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hl _ ht
  have hbd (x : Point) (hx : x ∈ radialOrder (6*k)) : x ∈ board (6*k) := by
    simpa [board] using (mem_radialOrder _ _).mp hx
  have hβ : 0 ≤ trialCap k := by unfold trialCap;positivity
  have hmass : 0 ≤ extension (fun _ => 1) (weight k) ∅ l := by
    rw [newTags_product];exact prod_nonneg fun i _ => weight_nonneg k i
  have hN : (((6*k:ℕ):ℝ)^(-margin/2)) = noise k := by simp [noise]
  have hb (L : ℝ) (hL : 0 ≤ L)
      (hbound : ∀ a ∈ insert v (SiteSet l), ∀ b ∈ insert v (SiteSet l), a ≠ b →
        ∀ o : State (6*k), Path (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o →
          total (lineChance a b) o.history ≤ L) :
      (tree k).expect (rootedPay (policy k) v l) ≤ Real.exp (B*(noise k+trialCap k+L)) *
        extension (fun _ => 1) (weight k) ∅ l := by
    simpa only [hN,B,tree,policy] using rooted_word margin (weight k) hsmall (weight_nonneg k) v hv l
      hl hne r hklen (radialOrder (6*k)) hbd (trialCap k) L ⟨hβ,hcap⟩ hL
      (fun x _ => trialCap_covers k hk x) hbound
  constructor
  · refine (hb 1200 (by norm_num) (fun a ha b hb' hn o hp => (hlines _ (hsub ha) _ (hsub hb') hn o hp).2)).trans ?_
    apply mul_le_mul_of_nonneg_right _ hmass
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hB
    linarith
  · intro hsep
    have hlog' : 0 ≤ 1/logSide k := div_nonneg zero_le_one (by linarith)
    have hL : 0 ≤ farCost D k := by unfold farCost; positivity
    apply (hb (farCost D k) hL ?_).trans (mul_le_mul_of_nonneg_right he.le hmass)
    intro a ha b hb' hn o hp
    apply (hlines _ (hsub ha) _ (hsub hb') hn o hp).1.trans
    have hH : (D:ℝ) ≤ lineHeight a b := by exact_mod_cast (hsep a ha b hb' hn).le
    have hdiv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 311/50)
      (by exact_mod_cast hD : 0 < (D:ℝ)) hH
    unfold farCost
    linarith

end Wavefront.SweepApplication
end Radial1505

/- ExceptionalPairMass -/
namespace Radial1505
/-! Deterministic cost of exceptional pairs in the fixed-order moment
expansion. An endpoint already used in a monomial has unit cost. -/
namespace Wavefront.ExceptionalPairMass
open JointScan JointScan.Paper JointScan.Paper.Pencils SweepApplication Finset
open scoped Classical

noncomputable def cost (k : ℕ) (old : Finset Point) (x : Point) : ℝ :=
  if x ∈ old then 1 else weight k x

theorem cost_nonneg (k : ℕ) (old : Finset Point) (x : Point) : 0 ≤ cost k old x := by
  unfold cost; split_ifs
  · norm_num
  · exact weight_nonneg k x

theorem cost_sum (k : ℕ) (old S : Finset Point) :
    (∑ x ∈ S, cost k old x) ≤ (∑ x ∈ S, weight k x)+old.card := by
  calc
    _ ≤ ∑ x ∈ S, (weight k x + if x ∈ old then (1:ℝ) else 0) := by
      apply sum_le_sum; intro x _
      unfold cost
      split_ifs <;> linarith [weight_nonneg k x]
    _ = (∑ x ∈ S, weight k x) + ((S ∩ old).card:ℝ) := by simp [sum_add_distrib]
    _ ≤ _ := by
      gcongr
      exact inter_subset_right

private theorem bounded_line {k : ℕ} (hk : 0 < k) (v x : Point) (h : v ≠ x) (old : Finset Point) :
    (∑ y ∈ (board (6*k)).filter (col v x), cost k old y) ≤ 2+old.card := by
  apply (cost_sum ..).trans (add_le_add_left _ _)
  exact (all_line_mass k hk v x h).le.trans (by norm_num)

def bad (old : Finset Point) (v x : Point) (D : ℕ) : Prop :=
  x ∈ old ∨ ∃ a ∈ insert v old, a ≠ x ∧ lineHeight a x ≤ D

private theorem low_card (k D : ℕ) (a : Point) (ha : a ∈ board (6*k)) :
    ((board (6*k)).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)).card ≤
      (2*D+1)^2*(6*k+1) := by
  have he := exceptional_count (6*k) a ha (square D)
  apply (card_le_card (t := (board (6*k)).filter (fun x => Pencils.prim a x ∈ square D)) _).trans
  · simpa only [square,card_product,side_card,pow_two] using he
  · intro x hx
    obtain ⟨hb,hax,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb,mem_square ((height_eq hax).symm.trans_le hd)⟩

private theorem low_mass {k : ℕ} (hk : 0 < k) (D : ℕ) (a : Point) (ha : a ∈ board (6*k)) :
    (∑ x ∈ (board (6*k)).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D), weight k x)
      ≤ 8*(2*(D:ℝ)+1)^2 := by
  let S := (board (6*k)).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)
  have hc : (S.card:ℝ) ≤ (2*(D:ℝ)+1)^2*(6*(k:ℝ)+1) := by exact_mod_cast low_card k D a ha
  have hpos : (0:ℝ) < 6*k := by positivity
  calc
    _ ≤ ∑ x ∈ S, 4/(6*(k:ℝ)) := sum_le_sum (fun x _ => weight_cap k x)
    _ = (S.card:ℝ)*(4/(6*(k:ℝ))) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hpos).2
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have h := mul_nonneg (sq_nonneg (2*(D:ℝ)+1)) (show (0:ℝ) ≤ 6*k-1 by linarith)
      nlinarith only [h]

private theorem union_bound {α : Type*} [DecidableEq α] (S T : Finset α) (m : α → ℝ)
    (hm : ∀ a, 0 ≤ m a) : (∑ a ∈ S ∪ T, m a) ≤ (∑ a ∈ S, m a) + ∑ a ∈ T, m a := by
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := m)
  linarith [sum_nonneg (s := S ∩ T) (fun a _ => hm a)]

private theorem cover_bound {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (L : α → Finset β) (m : β → ℝ) (hm : ∀ b, 0 ≤ m b) :
    (∑ b ∈ A.biUnion L, m b) ≤ ∑ a ∈ A, ∑ b ∈ L a, m b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (union_bound _ _ m hm).trans (add_le_add_right ih _)

theorem bad_mass {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k)) (old : Finset Point)
    (ho : old ⊆ board (6*k)) (D : ℕ) :
    (∑ x ∈ (board (6*k)).filter (fun x => bad old v x D), cost k old x) ≤
      2*old.card+(old.card+1)*(8*(2*(D:ℝ)+1)^2) := by
  classical
  let B := board (6*k)
  let anchors := insert v old
  let L (a : Point) := B.filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)
  let G := B.filter (fun x => bad old v x D)
  have hsub : G ⊆ old ∪ anchors.biUnion L := by
    intro x hx
    obtain ⟨hb,hh⟩ := mem_filter.mp hx
    rcases hh with h | ⟨a,ha,hh⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hb,hh⟩⟩)
  have hu : (∑ x ∈ G, weight k x) ≤
      (∑ x ∈ old, weight k x) + ∑ a ∈ anchors, ∑ x ∈ L a, weight k x := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => weight_nonneg k x)).trans
    exact (union_bound _ _ _ (weight_nonneg k)).trans
      (add_le_add_right (cover_bound anchors L _ (weight_nonneg k)) _)
  have ho' : (∑ x ∈ old, weight k x) ≤ old.card := by
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun x _ => (weight_cap k x).trans ?_)).trans_eq (by simp)
    apply (div_le_iff₀ (by positivity : 0 < 6*(k:ℝ))).2
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hL : (∑ a ∈ anchors, ∑ x ∈ L a, weight k x) ≤
      (old.card+1)*(8*(2*(D:ℝ)+1)^2) := by
    apply (sum_le_sum (g := fun _ => 8*(2*(D:ℝ)+1)^2) (fun a ha => low_mass hk D a
      ((mem_insert.mp ha).elim (fun h => h ▸ hv) (fun h => ho h)))).trans
    rw [sum_const,nsmul_eq_mul]
    gcongr
    exact_mod_cast card_insert_le v old
  have ht := cost_sum k old G
  linarith

end Wavefront.ExceptionalPairMass
end Radial1505

/- ExceptionalExtensions -/
namespace Radial1505
/-! Fixed-moment extension estimate for the actual grid pair geometry.
Each exceptional pair has a previous endpoint or a short join. -/
namespace Wavefront.ExceptionalPairMass
open JointScan JointScan.Paper SweepApplication Finset
open scoped Classical

noncomputable def exceptionalBudget (M D : ℕ) : ℝ :=
  2*(2+M)*(2*(M:ℝ)+(M+1)*(8*(2*(D:ℝ)+1)^2))

noncomputable def productCost (k : ℕ) (old : Finset Point) (p : Point × Point) :=
  cost k old p.1 * cost k old p.2

private theorem line_bound {k : ℕ} (hk : 0 < k) (v x : Point) (h : v ≠ x) (old : Finset Point) :
    (∑ y ∈ (board (6*k)).filter (col v x), cost k old y) ≤ 2+old.card := by
  apply (cost_sum ..).trans (add_le_add_left _ _)
  exact (all_line_mass k hk v x h).le.trans (by norm_num)

private theorem first_bad {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k))
    (old : Finset Point) (ho : old ⊆ board (6*k)) (D : ℕ) (A : Finset (Point × Point))
    (hA : ∀ q ∈ A, q.1 ∈ board (6*k) ∧ q.2 ∈ board (6*k) ∧ v ≠ q.1 ∧ col v q.1 q.2) :
    (∑ q ∈ A.filter (fun q => bad old v q.1 D), productCost k old q) ≤
      (2+old.card)*(2*old.card+(old.card+1)*(8*(2*(D:ℝ)+1)^2)) := by
  let B := board (6*k)
  let G := B.filter (fun x => bad old v x D ∧ v ≠ x)
  let T := (G ×ˢ B).filter (fun q => col v q.1 q.2)
  have hsub : A.filter (fun q => bad old v q.1 D) ⊆ T := by
    intro q hq
    obtain ⟨h,hb⟩ := mem_filter.mp hq
    obtain ⟨hx,hy,hn,hc⟩ := hA q h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,hb,hn⟩,hy⟩,hc⟩
  have hcheap : (∑ q ∈ T, productCost k old q) =
      ∑ x ∈ G, cost k old x * ∑ y ∈ B.filter (col v x), cost k old y := by
    simp only [T,sum_filter,sum_product,productCost,mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp
  have hnon := cost_nonneg k old
  have hG : G ⊆ B.filter (fun x => bad old v x D) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  calc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => mul_nonneg (hnon q.1) (hnon q.2))
    _ = _ := hcheap
    _ ≤ ∑ x ∈ G, cost k old x * (2+old.card) := sum_le_sum (fun x hx =>
      mul_le_mul_of_nonneg_left (line_bound hk v x (mem_filter.mp hx).2.2 old) (hnon x))
    _ = (2+old.card)*(∑ x ∈ G, cost k old x) := by rw [←sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hG (fun x _ _ => hnon x)).trans (bad_mass hk v hv old ho D))
      (by positivity)

theorem exceptional_extension {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k))
    (old : Finset Point) (ho : old ⊆ board (6*k)) (D : ℕ) (A : Finset (Point × Point))
    (hA : ∀ q ∈ A, q.1 ∈ board (6*k) ∧ q.2 ∈ board (6*k) ∧
      v ≠ q.1 ∧ v ≠ q.2 ∧ col v q.1 q.2) :
    (∑ q ∈ A.filter (fun q => bad old v q.1 D ∨ bad old v q.2 D), productCost k old q) ≤
      exceptionalBudget old.card D := by
  let R := A.filter (fun q => bad old v q.1 D)
  let S := A.filter (fun q => bad old v q.2 D)
  have hr := first_bad hk v hv old ho D A (fun q h =>
    ⟨(hA q h).1,(hA q h).2.1,(hA q h).2.2.1,(hA q h).2.2.2.2⟩)
  have hs := first_bad hk v hv old ho D (A.image Prod.swap) (by
    intro r hr'
    obtain ⟨z,hz,he⟩ := mem_image.mp hr'
    subst r
    exact ⟨(hA z hz).2.1,(hA z hz).1,(hA z hz).2.2.2.1,col_swap (hA z hz).2.2.2.2⟩)
  have he : (A.image Prod.swap).filter (fun q => bad old v q.1 D) = S.image Prod.swap := by
    ext q
    simp only [S,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hb⟩
      exact ⟨t,⟨ht,hb⟩,rfl⟩
    · rintro ⟨t,⟨ht,hb⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,hb⟩
  have hinj : ∀ x ∈ S, ∀ y ∈ S, Prod.swap x = Prod.swap y → x = y :=
    fun _ _ _ _ he => Prod.swap_injective he
  rw [he,sum_image hinj] at hs
  have hsym (q : Point × Point) : productCost k old q.swap = productCost k old q := mul_comm _ _
  simp_rw [hsym] at hs
  have hu : A.filter (fun q => bad old v q.1 D ∨ bad old v q.2 D) = R ∪ S := by
    ext q
    simp [R,S,and_or_left]
  rw [hu]
  have hI := sum_union_inter (s₁ := R) (s₂ := S) (f := productCost k old)
  have h0 := sum_nonneg (s := R ∩ S) (fun q _ =>
    mul_nonneg (cost_nonneg k old q.1) (cost_nonneg k old q.2))
  change (∑ q ∈ R, productCost k old q) ≤ _ at hr
  change 0 ≤ ∑ q ∈ R ∩ S, productCost k old q at h0
  calc
    _ ≤ (∑ q ∈ R, productCost k old q) + ∑ q ∈ S, productCost k old q := by linarith only [hI,h0]
    _ ≤ _ := add_le_add hr hs
    _ = _ := by unfold exceptionalBudget; ring

end Wavefront.ExceptionalPairMass
end Radial1505

/- SplitMomentSum -/
namespace Radial1505
/-! Separate finitely many exceptional extensions when applying a
joint moment estimate to an ordered word of pairs. -/
namespace Wavefront.SplitMomentSum
open Finset JointScan
open scoped Classical

variable {ι Ω : Type}

def admissible (A : Finset ι) (l : List ι) := ∀ i ∈ l, i ∈ A

def dirty (bad : List ι → ι → Prop) : List ι → Prop
  | [] => False
  | i::l => dirty bad l ∨ bad l i

noncomputable def price (w : List ι → ι → ℝ) : List ι → ℝ
  | [] => 1
  | i::l => w l i * price w l

noncomputable def payoff (v : ι → Ω → ℝ) : List ι → Ω → ℝ
  | [],_ => 1
  | i::l,o => v i o * payoff v l o

private theorem adm_cons {A : Finset ι} {l : List ι} (h : admissible A l) {i : ι} (hi : i ∈ A) :
    admissible A (i::l) := by simpa [admissible] using And.intro hi h

private theorem price_nonneg (w : List ι → ι → ℝ) (hw : ∀ l i, 0 ≤ w l i) (l : List ι) :
    0 ≤ price w l := by
  induction l with
  | nil => exact zero_le_one
  | cons i l ih => exact mul_nonneg (hw l i) ih

noncomputable def allowance (J C R G : ℝ) (r : ℕ) (b : Prop) : ℝ :=
  if b then C*G^r else J*R^r+C*(G^r-R^r)

theorem moment (T : JointScan.Tree Ω) (A : Finset ι) (v : ι → Ω → ℝ) (Z : Ω → ℝ)
    (w : List ι → ι → ℝ) (bad : List ι → ι → Prop) (k : ℕ) (J C R B : ℝ)
    (hJ : 0 ≤ J) (hC : 0 ≤ C) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hw : ∀ l i, 0 ≤ w l i)
    (base : ∀ l : List ι, admissible A l → l.length = k →
      T.expect (fun o => Z o * payoff v l o) ≤ price w l * (if dirty bad l then C else J))
    (regular : ∀ l : List ι, admissible A l → l.length < k →
      (∑ i ∈ A.filter (fun i => ¬bad l i), w l i) ≤ R)
    (exceptional : ∀ l : List ι, admissible A l → l.length < k →
      (∑ i ∈ A.filter (bad l), w l i) ≤ B) :
    T.expect (fun o => Z o * (∑ i ∈ A, v i o)^k) ≤ J*R^k+C*((R+B)^k-R^k) := by
  classical
  let G := R+B
  have hg : 0 ≤ G := add_nonneg hR hB
  have hdom : R ≤ G := le_add_of_nonneg_right hB
  let y (o : Ω) := ∑ i ∈ A, v i o
  have bound (r : ℕ) (l : List ι) (hl : admissible A l) (hlen : l.length+r=k) :
      T.expect (fun o => Z o * payoff v l o * (y o)^r) ≤
        price w l * allowance J C R G r (dirty bad l) := by
    induction r generalizing l with
    | zero =>
      have h := base l hl (by omega)
      by_cases hbad : dirty bad l <;> simpa [allowance,hbad] using h
    | succ r ih =>
      have hg0 : 0 ≤ J*R^r+C*(G^r-R^r) := by
        exact add_nonneg (mul_nonneg hJ (pow_nonneg hR _))
          (mul_nonneg hC (sub_nonneg.mpr (pow_le_pow_left₀ hR hdom _)))
      have hb0 : 0 ≤ C*G^r := mul_nonneg hC (pow_nonneg hg _)
      have heq : (fun o => Z o * payoff v l o * (y o)^(r+1)) =
          fun o => ∑ i ∈ A, Z o * payoff v (i::l) o * (y o)^r := by
        funext o
        simp only [payoff,pow_succ,y]
        calc
          _ = (Z o * payoff v l o * (∑ i ∈ A, v i o)^r) * ∑ i ∈ A, v i o := by ring
          _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [heq,Tree.expect_sum]
      apply (sum_le_sum (fun i hi => ih (i::l) (adm_cons hl hi) (by simp; omega))).trans
      let a := fun i => price w (i::l) * allowance J C R G r (dirty bad (i::l))
      change (∑ i ∈ A, a i) ≤ _
      rw [← sum_filter_add_sum_filter_not A (bad l) a]
      have hx := exceptional l hl (by omega)
      have hgood := regular l hl (by omega)
      have hpre := price_nonneg w hw l
      have first : (∑ i ∈ A.filter (bad l), a i) ≤ B * (price w l * (C*G^r)) := by
        calc
          _ = ∑ i ∈ A.filter (bad l), w l i*(price w l*(C*G^r)) := by
            apply sum_congr rfl
            intro i hi
            dsimp only [a,price,dirty]
            simp [allowance,(mem_filter.mp hi).2,mul_assoc]
          _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hx (mul_nonneg hpre hb0)
      by_cases hbad : dirty bad l
      · have second : (∑ i ∈ A.filter (fun i => ¬bad l i), a i) ≤ R * (price w l * (C*G^r)) := by
          calc
            _ = ∑ i ∈ A.filter (fun i => ¬bad l i), w l i*(price w l*(C*G^r)) := by
              apply sum_congr rfl
              intro i _
              simp [a,dirty,price,allowance,hbad,mul_assoc]
            _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hgood (mul_nonneg hpre hb0)
        apply (add_le_add first second).trans_eq
        simp only [allowance,ite_eq_left hbad,pow_succ,G]
        ring
      · have second : (∑ i ∈ A.filter (fun i => ¬bad l i), a i) ≤
            R*(price w l*(J*R^r+C*(G^r-R^r))) := by
          calc
            _ = ∑ i ∈ A.filter (fun i => ¬bad l i), w l i*(price w l*(J*R^r+C*(G^r-R^r))) := by
              apply sum_congr rfl
              intro i hi
              simp [a,dirty,price,allowance,hbad,(mem_filter.mp hi).2,mul_assoc]
            _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hgood (mul_nonneg hpre hg0)
        apply (add_le_add first second).trans_eq
        simp only [allowance,ite_eq_right hbad,pow_succ,G]
        ring
  simpa [price,payoff,allowance,dirty,y,G] using bound k [] (by simp [admissible]) (by simp)

end Wavefront.SplitMomentSum
end Radial1505

/- PairWords -/
namespace Radial1505
/-! Site sets, masses and random monomials of words of earlier pairs. -/
namespace Wavefront.PairWords
open JointScan JointScan.Paper JointScan.Mixed.Groups ExceptionalPairMass Finset SweepApplication
open scoped Classical

abbrev Pair := Point × Point

def seen : List Pair → Finset Point
  | [] => ∅
  | q::l => insert q.1 (insert q.2 (seen l))

def flag (v : Point) (D : ℕ) (l : List Pair) (q : Pair) : Prop :=
  bad (seen l) v q.1 D ∨ bad (seen l) v q.2 D

noncomputable def fee (k : ℕ) (l : List Pair) (q : Pair) : ℝ :=
  cost k (seen l) q.1 * cost k (seen l) q.2

def tags : List Pair → List Tag
  | [] => []
  | q::l => ⟨q.1,true⟩ :: ⟨q.2,false⟩ :: tags l

@[simp] theorem tags_length (l : List Pair) : (tags l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [tags,ih]; omega

theorem tag_sites (l : List Pair) : (ids (tags l)).toFinset = seen l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [tags,ids,seen,←ih]

theorem seen_card (l : List Pair) : (seen l).card ≤ 2*l.length := by
  induction l with
  | nil => simp [seen]
  | cons q l ih =>
    have h₁ := card_insert_le q.1 (insert q.2 (seen l))
    have h₂ := card_insert_le q.2 (seen l)
    simp only [seen,List.length_cons]
    omega

theorem seen_subset {A : Finset Point} (l : List Pair) (h : ∀ q ∈ l, q.1 ∈ A ∧ q.2 ∈ A) :
    seen l ⊆ A := by
  induction l with
  | nil => simp [seen]
  | cons q l ih =>
    exact insert_subset (h q (by simp)).1 (insert_subset (h q (by simp)).2 (ih (fun t ht => h t (by simp [ht]))))

theorem mass_word (k : ℕ) (l : List Pair) (hne : ∀ q ∈ l, q.1 ≠ q.2) :
    SplitMomentSum.price (fee k) l = ∏ z ∈ seen l, weight k z := by
  induction l with
  | nil => simp [seen,SplitMomentSum.price]
  | cons q l ih =>
    have hq := hne q (by simp)
    rw [SplitMomentSum.price,ih (fun t ht => hne t (by simp [ht]))]
    by_cases h1 : q.1 ∈ seen l <;> by_cases h2 : q.2 ∈ seen l <;>
      simp [seen,fee,cost,h1,h2,hq,mul_assoc]

noncomputable def randomTerm (k : ℕ) (q : Pair) (o : State (6*k)) : ℝ :=
  amplitude o.history ⟨q.1,true⟩ * amplitude o.history ⟨q.2,false⟩

theorem payoff_tags (k : ℕ) (l : List Pair) (o : State (6*k)) :
    SplitMomentSum.payoff (randomTerm k) l o = eval (amplitude o.history) (tags l) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [SplitMomentSum.payoff,tags,eval,randomTerm,ih,mul_assoc]

structure AdmissiblePair (n : ℕ) (v : Point) (q : Pair) : Prop where
  board_left : q.1 ∈ board n
  board_right : q.2 ∈ board n
  root_left : v ≠ q.1
  root_right : v ≠ q.2
  distinct : q.1 ≠ q.2
  line : col v q.1 q.2

theorem admissible_prior {n : ℕ} (v : Point)
    {q : Pair} (h : q ∈ priorPairs (radialOrder n) v) : AdmissiblePair n v q := by
  have ⟨ha,hb,hc⟩ := prior_endpoints (radialOrder n) v q.1 q.2 h
  have ⟨hab,hav,hbv⟩ := prior_distinct v (radialOrder n) (radialOrder_nodup n) h
  have hb' (x : Point) (hx : x ∈ radialOrder n) : x ∈ board n := by
    simpa [board] using (mem_radialOrder n x).1 hx
  exact ⟨hb' _ ha,hb' _ hb,hav.symm,hbv.symm,hab,hc⟩

end Wavefront.PairWords
end Radial1505

/- PairWordGeometry -/
namespace Radial1505
/-! Every join between distinct labels of a clean word has large primitive
height, including the join within a newly inserted collinear pair. -/
namespace Wavefront.PairWords

open JointScan JointScan.Paper Finset

theorem height_symmetric (a b : Point) : lineHeight a b = lineHeight b a := by
  have swap (m n : ℕ) : ((m:ℤ)-n).natAbs = ((n:ℤ)-m).natAbs := by
    rw [← Int.natAbs_neg ((m:ℤ)-n),neg_sub]
  simp only [lineHeight,swap a.1 b.1,swap a.2 b.2]

private def longJoins (D : ℕ) (S : Finset Point) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D < lineHeight a b

private theorem insert_long {D : ℕ} {S : Finset Point} {a : Point}
    (hS : longJoins D S) (h : ∀ b ∈ S, b ≠ a → D < lineHeight b a) :
    longJoins D (insert a S) := by
  intro x hx y hy hxy
  by_cases hxa : x = a
  · subst x
    have hym : y ∈ S := (mem_insert.mp hy).resolve_left hxy.symm
    rw [height_symmetric]
    exact h _ hym hxy.symm
  have hxm : x ∈ S := (mem_insert.mp hx).resolve_left hxa
  by_cases hya : y = a
  · subst y
    exact h _ hxm hxy
  exact hS _ hxm _ ((mem_insert.mp hy).resolve_left hya) hxy

private theorem fresh_long {D : ℕ} {S : Finset Point} {v a : Point}
    (hn : ¬ExceptionalPairMass.bad S v a D) :
    ∀ x ∈ insert v S, x ≠ a → D < lineHeight x a := by
  intro x hx hxa
  exact lt_of_not_ge (fun h => hn (Or.inr ⟨x,hx,hxa,h⟩))

private theorem add_pair {D : ℕ} {S : Finset Point} {v a b : Point} (h : longJoins D (insert v S))
    (hva : v ≠ a) (hab : a ≠ b) (hc : col v a b)
    (ha : ¬ExceptionalPairMass.bad S v a D) (hb : ¬ExceptionalPairMass.bad S v b D) :
    longJoins D (insert b (insert a (insert v S))) := by
  apply insert_long (insert_long h (fresh_long ha))
  intro x hx hxb
  rcases mem_insert.mp hx with rfl|hx
  · rw [Mixed.carrier_height hva hab (by simp [col,mul_comm]) hc]
    exact fresh_long ha _ (mem_insert_self ..) hva
  · exact fresh_long hb _ hx hxb

/-- The hypothesis only needs the first endpoint to differ from the root,
and the two endpoints to be distinct. -/
theorem clean_heights (v : Point) (D : ℕ) (l : List (Point × Point))
    (hp : ∀ q ∈ l, v ≠ q.1 ∧ q.1 ≠ q.2 ∧ col v q.1 q.2)
    (hc : ¬ SplitMomentSum.dirty (flag v D) l) :
    ∀ a ∈ insert v (seen l), ∀ b ∈ insert v (seen l), a ≠ b → D < lineHeight a b := by
  change longJoins D (insert v (seen l))
  induction l with
  | nil =>
    intro a ha b hb hab
    simp only [seen,mem_insert,notMem_empty,or_false] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  | cons q l ih =>
    have hclean : ¬SplitMomentSum.dirty (flag v D) l := fun h => hc (Or.inl h)
    have hflag : ¬flag v D l q := fun h => hc (Or.inr h)
    obtain ⟨hva,hab,hcol⟩ := hp q (List.mem_cons_self ..)
    have ht := ih (fun p h => hp p (List.mem_cons_of_mem _ h)) hclean
    have he : insert v (seen (q::l)) = insert q.2 (insert q.1 (insert v (seen l))) := by
      ext x
      simp only [seen,mem_insert]
      tauto
    rw [he]
    exact add_pair ht hva hab hcol (fun h => hflag (Or.inl h)) (fun h => hflag (Or.inr h))

end Wavefront.PairWords
end Radial1505

/- RiskMomentAssembly -/
namespace Radial1505
/-! Closing the fixed-order retirement moment from a mixed-moment
estimate for complete words and the actual directional certificate. -/
namespace Wavefront.RiskMomentAssembly
open JointScan JointScan.Paper JointScan.Mixed.Groups SweepApplication ProfileCap
  PairWords ExceptionalPairMass SplitMomentSum Finset Filter
open scoped Classical Topology

noncomputable def pairs (k : ℕ) (v : Point) := priorPairs (radialOrder (6*k)) v
noncomputable def saved (k : ℕ) (v : Point) (o : State (6*k)) := (ledger (policy k) v o.history).weight
noncomputable def rate : ℝ := 1-2*margin

theorem rate_pos : 0 < rate := by norm_num [rate,margin]

def Baseline : Prop := ∀ r : ℕ, 0 < r → ∀ η : ℝ, 0 < η →
  ∃ (D : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop, ∀ v ∈ board (6*k),
    ∀ l : List Pair, admissible (pairs k v) l → l.length = r →
      (tree k).expect (fun o => saved k v o * payoff (randomTerm k) l o) ≤
        price (fee k) l * (if dirty (flag v D) l then C else (1+η))

private theorem risk_expansion {k : ℕ} (hsmall : Small (policy k) (weight k) (6*k))
    (v : Point) (o : State (6*k)) (ho : o ∈ (tree k).support id) :
    riskAt v o.history = ∑ q ∈ pairs k v, randomTerm k q o := by
  have h := path_of_support (paperRule (policy k) (weight k)) (radialOrder (6*k)) (initial (6*k)) o ho
  have he := (terminal_coherent (policy k) (weight k) hsmall _ o h).selected_eq
  rw [risk_on_path _ v _ (radialOrder_nodup _) o h,he]
  rfl

private theorem regular_sum (k : ℕ) (v : Point) (D : ℕ) (l : List Pair) :
    (∑ q ∈ (pairs k v).filter (fun q => ¬flag v D l q), fee k l q) ≤
      ∑ q ∈ pairs k v, weight k q.1*weight k q.2 := by
  calc
    _ = ∑ q ∈ (pairs k v).filter (fun q => ¬flag v D l q), weight k q.1*weight k q.2 := by
      apply sum_congr rfl
      intro q hq
      have h := (mem_filter.mp hq).2
      have h₁ : q.1 ∉ seen l := fun he => h (Or.inl (Or.inl he))
      have h₂ : q.2 ∉ seen l := fun he => h (Or.inr (Or.inl he))
      simp [fee,cost,h₁,h₂]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun q _ _ =>
      mul_nonneg (weight_nonneg k q.1) (weight_nonneg k q.2))

private theorem total_prior {k : ℕ} {v : Point} (hv : v ∈ board (6*k)) (h : ∀ p l t,
    radialOrder (6*k) = l++p::t → PairFamilyBound.pairMass p (weight k) l ≤ rate*logSide k) :
    (∑ q ∈ pairs k v, weight k q.1*weight k q.2) ≤ rate*logSide k := by
  obtain ⟨l,t,he⟩ := List.append_of_mem ((mem_radialOrder (6*k) v).2 (by simpa [board] using hv))
  have hh := h v l t he
  have hn := radialOrder_nodup (6*k)
  rw [he] at hn
  simpa only [pairs,he,prior_mass_eq hn] using hh

private theorem budget_mono (D : ℕ) {a b : ℕ} (h : a ≤ b) :
    exceptionalBudget a D ≤ exceptionalBudget b D := by
  unfold exceptionalBudget
  gcongr

private theorem bad_sum {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k))
    (D r : ℕ) (l : List Pair) (hl : admissible (pairs k v) l) (hlen : l.length ≤ r) :
    (∑ q ∈ (pairs k v).filter (flag v D l), fee k l q) ≤ exceptionalBudget (2*r) D := by
  have hs : seen l ⊆ board (6*k) := seen_subset l (fun q h =>
    ⟨(admissible_prior v (hl q h)).board_left,(admissible_prior v (hl q h)).board_right⟩)
  have h := exceptional_extension hk v hv (seen l) hs D (pairs k v) (fun q h => by
    have a := admissible_prior v h
    exact ⟨a.board_left,a.board_right,a.root_left,a.root_right,a.line⟩)
  apply le_trans _ (h.trans (budget_mono D ((seen_card l).trans (Nat.mul_le_mul_left 2 hlen))))
  apply le_of_eq (sum_congr _ (fun _ _ => rfl))
  ext q
  simp [flag]

private theorem finite_moment {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k))
    (hsmall : Small (policy k) (weight k) (6*k)) (D r : ℕ) (η C R : ℝ)
    (hη : 0 < η) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hprior : (∑ q ∈ pairs k v, weight k q.1*weight k q.2) ≤ R)
    (base : ∀ l : List Pair, admissible (pairs k v) l → l.length = r →
      (tree k).expect (fun o => saved k v o * payoff (randomTerm k) l o) ≤
        price (fee k) l * (if dirty (flag v D) l then C else (1+η))) :
    (tree k).expect (fun o => saved k v o*(riskAt v o.history)^r) ≤
      (1+η)*R^r+C*((R+exceptionalBudget (2*r) D)^r-R^r) := by
  have h := moment (tree k) (pairs k v) (randomTerm k) (saved k v) (fee k) (flag v D) r
    (1+η) C R (exceptionalBudget (2*r) D) (by linarith) hC hR (by unfold exceptionalBudget; positivity)
    (fun l q => mul_nonneg (cost_nonneg k _ _) (cost_nonneg k _ _)) base
    (fun l _ _ => (regular_sum k v D l).trans hprior)
    (fun l hl hh => bad_sum hk v hv D r l hl hh.le)
  apply le_trans _ h
  apply expect_le_of_support
  intro o ho
  exact le_of_eq (by rw [risk_expansion hsmall v o ho])

theorem risk_moments (certificate : ∀ x ∈ Set.Icc (0:ℝ) 1,
    ∀ y ∈ Set.Icc (0:ℝ) 1, energy x y ≤ 328014/100000) (baseline : Baseline) : RiskMoments := by
  intro r hr d hd
  let η := d/(2*(rate^r+1))
  have hc := rate_pos
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D,C,hC,hbase⟩ := baseline r hr η hη
  let B := exceptionalBudget (2*r) D
  have h0 : Tendsto (fun k : ℕ => B/logSide k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp logSide_atTop).const_mul B
  have hlim : Tendsto (fun k : ℕ => (1+η)*rate^r+C*((rate+B/logSide k)^r-rate^r)) atTop
      (𝓝 ((1+η)*rate^r)) := by
    simpa using (tendsto_const_nhds (x := (1+η)*rate^r)).add
      ((((tendsto_const_nhds (x := rate)).add h0).pow r).sub_const (rate^r) |>.const_mul C)
  have hstrict : (1+η)*rate^r < rate^r+d := by
    have hh : η*(2*(rate^r+1)) = d := by dsimp [η]; field_simp
    nlinarith [mul_nonneg hη.le (pow_nonneg hc.le r)]
  filter_upwards [hlim.eventually_lt_const hstrict,ActualPairRisk.eventually_risk certificate,hbase,
    eventually_half,eventually_gt_atTop 0,tendsto_atTop.1 logSide_atTop 1] with k happ hrisk hbase hs hk hlog
  intro v hv
  have hpr := total_prior hv hrisk
  have hsmall : Small (policy k) (weight k) (6*k) := ⟨hs.1,fun v hv =>
    ⟨(hs.2 v hv).1,((hs.2 v hv).2).trans_lt (by norm_num)⟩⟩
  have hL : 0 < logSide k := by linarith
  have hf := finite_moment hk v hv hsmall D r η C (rate*logSide k) hη hC
    (mul_nonneg hc.le hL.le) hpr (hbase v hv)
  apply hf.trans
  have hh := mul_le_mul_of_nonneg_right happ.le (pow_nonneg hL.le r)
  have he : rate*logSide k+B = (rate+B/logSide k)*logSide k := by field_simp
  change _ ≤ (rate*logSide k)^r + d*(logSide k)^r
  change (1+η)*(rate*logSide k)^r+C*((rate*logSide k+B)^r-(rate*logSide k)^r) ≤ _
  rw [he,mul_pow,mul_pow]
  linarith only [hh]

end Wavefront.RiskMomentAssembly
end Radial1505

/- JointScanBaseline -/
namespace Radial1505
namespace Wavefront.RiskMomentAssembly

open JointScan JointScan.Paper JointScan.Mixed.Groups SweepApplication PairWords SplitMomentSum Finset Filter
open scoped Classical Topology

/-- Every admissible word of r ordered pairs has a bounded mixed moment;
for words whose joins all have large height the constant tends to one.
This discharges the complete probabilistic input to the retirement moment. -/
theorem actual_baseline : Baseline := by
  intro r _ η hη
  obtain ⟨D,_,C,hC,hb⟩ := rooted_word_bounds (2*r) hη
  refine ⟨D,C,hC.le,?_⟩
  filter_upwards [hb] with k hb
  intro v hv l hl hlen
  have hpair (q) (hq : q ∈ l) : AdmissiblePair (6*k) v q := admissible_prior v (hl q hq)
  have hseen : seen l ⊆ (board (6*k)).erase v := seen_subset l (fun q h =>
    ⟨mem_erase.mpr ⟨(hpair q h).root_left.symm,(hpair q h).board_left⟩,
     mem_erase.mpr ⟨(hpair q h).root_right.symm,(hpair q h).board_right⟩⟩)
  have hsite (t : Tag) (ht : t ∈ tags l) : t.site ∈ board (6*k) := by
    apply (erase_subset _ _).trans' hseen
    rw [←tag_sites]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem ht)
  have hnot : v ∉ ids (tags l) := by
    intro h
    have hs : v ∈ seen l := by rw [←tag_sites];exact List.mem_toFinset.mpr h
    exact notMem_erase v _ (hseen hs)
  have he := hb v hv (tags l) hsite hnot (by rw [tags_length,hlen])
  have hprice : extension (fun _ => 1) (weight k) ∅ (tags l) = price (fee k) l := by
    rw [newTags_product,sdiff_empty,tag_sites,mass_word k l (fun q h => (hpair q h).distinct)]
  have hpay : (fun o => saved k v o*payoff (randomTerm k) l o) = rootedPay (policy k) v (tags l) := by
    funext o
    rw [payoff_tags];rfl
  rw [hpay]
  rw [hprice] at he
  by_cases hd : dirty (flag v D) l
  · rw [ite_eq_left hd,mul_comm (price (fee k) l) C]
    exact he.1
  · rw [ite_eq_right hd,mul_comm (price (fee k) l) (1+η)]
    apply he.2
    change ∀ a ∈ insert v (ids (tags l)).toFinset, ∀ b ∈ insert v (ids (tags l)).toFinset, a ≠ b → _
    rw [tag_sites]
    exact clean_heights v D l (fun q h => ⟨(hpair q h).root_left,(hpair q h).distinct,(hpair q h).line⟩) hd

/-- The angular certificate alone now supplies the full retirement tail. -/
theorem retirement_from_angular (certificate : ∀ x ∈ Set.Icc (0:ℝ) 1,
    ∀ y ∈ Set.Icc (0:ℝ) 1, ProfileCap.energy x y ≤ 328014/100000) :
    Tendsto (fun k : ℕ => retired k/(6*(k:ℝ))) atTop (𝓝 0) :=
  retired_tends_zero_of_risk_moments (risk_moments certificate actual_baseline)

end Wavefront.RiskMomentAssembly
end Radial1505
