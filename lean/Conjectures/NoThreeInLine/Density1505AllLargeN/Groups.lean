import Conjectures.NoThreeInLine.Density1505AllLargeN.Lines

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- JointScanWitnesses -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset
open scoped Classical

noncomputable def witnessSites (n : ℕ) (u w i : Point) : Finset Point := by
  classical exact (board n).filter (fun j => j ≠ u ∧ j ≠ w ∧ j ≠ i ∧ Paper.col u i j)

noncomputable def choices (n H : ℕ) (u w i : Point) : Finset (Option Point) :=
  if Paper.lineHeight u i ≤ H then {none} else (witnessSites n u w i).image some

noncomputable def bit (X : Finset Point) : Option Point → ℝ
  | none => 1
  | some j => if j ∈ X then 1 else 0

noncomputable def witnesses (n H : ℕ) (u w i : Point) (X : Finset Point) : ℝ :=
  ∑ j ∈ choices n H u w i, bit X j

noncomputable def offLine (n : ℕ) (u w : Point) : Finset Point := by
  classical exact (board n).filter (fun i => ¬ Paper.col u w i)

noncomputable def witnessPoly (n H : ℕ) (u w : Point) (h : List Visit) (X : Finset Point) : ℝ :=
  ∑ i ∈ offLine n u w, chances i h * (witnesses n H u w i X * witnesses n H w u i X)

theorem selected_seen {x : Point} {h : List Visit} (hx : x ∈ Paper.selected h) :
    x ∈ h.map Visit.point := by
  induction h with
  | nil => simp [Paper.selected] at hx
  | cons e past ih =>
    by_cases he : e.result = .success
    · simp [Paper.selected,he] at hx
      rcases hx with rfl| hx
      · simp
      · exact List.mem_cons_of_mem _ (ih hx)
    · exact List.mem_cons_of_mem _ (ih (by simpa [Paper.selected,he] using hx))

theorem selected_subset_path {n : ℕ} {rule : Rule n} {order : List Point} {s o : State n}
    (path : Path rule order s o) : Paper.selected s.history ⊆ Paper.selected o.history := by
  induction path with
  | nil => exact fun _ h => h
  | cons step _ ih =>
    apply Subset.trans _ ih
    cases step <;> simp [Paper.selected]

theorem witnesses_nonneg (n H : ℕ) (u w i : Point) (X : Finset Point) :
    0 ≤ witnesses n H u w i X := by
  apply sum_nonneg
  intro j _
  cases j <;> simp [bit]; split <;> norm_num

private theorem witnesses_ge_one {n H : ℕ} {u w i : Point} {h : List Visit} {X : Finset Point}
    (hw : Paper.selected h ⊆ X) (hboard : Paper.selected h ⊆ board n)
    (hu : u ∉ h.map Visit.point) (hw' : w ∉ h.map Visit.point) (hi : tried i h = false)
    (hg : 0 < Paper.geom H u h i) : 1 ≤ witnesses n H u w i X := by
  classical
  by_cases hs : Paper.lineHeight u i ≤ H
  · simp [witnesses,choices,hs,bit]
  · have ho : Paper.occupied u i h := by
      by_contra hn
      simp [Paper.geom,hs,hn] at hg
    obtain ⟨j,hj,hcol⟩ := ho
    have mem : j ∈ witnessSites n u w i := by
      refine mem_filter.mpr ⟨hboard hj,?_,?_,?_,hcol⟩
      · rintro rfl; exact hu (selected_seen hj)
      · rintro rfl; exact hw' (selected_seen hj)
      · rintro rfl; have H := Paper.tried_of_mem_selected hj; simp [hi] at H
    have one : bit X (some j) = 1 := by simp [bit,hw hj]
    rw [←one]
    apply single_le_sum _ (show some j ∈ choices n H u w i by simp [choices,hs,mem])
    intro j _
    cases j <;> simp [bit]; split <;> norm_num

private theorem poly_cons (n H : ℕ) (u w : Point) (h : List Visit) (e : Visit) (X : Finset Point) :
    witnessPoly n H u w (e::h) X = witnessPoly n H u w h X +
      if e.point ∈ offLine n u w then e.chance*(witnesses n H u w e.point X * witnesses n H w u e.point X) else 0 := by
  classical
  unfold witnessPoly
  simp only [chances,List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ite_mul,zero_mul]
  rw [sum_ite_eq']
  ring

/-- Each qualifying long direction has a distinct selected witness away
from both roots and the current trial. The terminal polynomial dominates
the actual off-line counter on every path of the stopped scan. -/
theorem witness_domination {n : ℕ} (P : Paper.Policy) (m : Point → ℝ)
    (small : Paper.Small P m n) (u w : Point) (order : List Point)
    (hboard : ∀ x ∈ order, x ∈ board n) (o : State n) (path : Path (Paper.paperRule P m) order (initial n) o) :
    Paper.pairTrace P u w o.history ≤ witnessPoly n P.H u w o.history (Paper.selected o.history) := by
  classical
  let X := Paper.selected o.history
  have run (order : List Point) (s z : State n) (p : Path (Paper.paperRule P m) order s z)
      (hx : ∀ x ∈ order, x ∈ board n) (hend : Paper.selected z.history ⊆ X)
      (coh : Paper.Coherent P s) (hinit : Paper.pairTrace P u w s.history ≤ witnessPoly n P.H u w s.history X) :
      Paper.pairTrace P u w z.history ≤ witnessPoly n P.H u w z.history X := by
    induction p with
    | nil => exact hinit
    | @cons x tail s s' z he rest ih =>
      apply ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)) hend (Paper.coherent_step small x s s' he coh)
      have hbefore := (selected_subset_path (Path.cons he rest)).trans hend
      have hb : Paper.selected s.history ⊆ board n := by
        rw [←coh.selected_eq]
        intro y hy
        simpa [board] using s.legal.1 y hy
      have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p) :
          Paper.pairTrace P u w (⟨x,p.val,d⟩::s.history) ≤
            witnessPoly n P.H u w (⟨x,p.val,d⟩::s.history) X := by
        rw [poly_cons,Paper.pairTrace]
        apply add_le_add hinit
        unfold Paper.pairIncrement
        split
        next hg =>
          obtain ⟨_,hc,hu,hw,_,_,hgu,hgw⟩ := hg
          have hx' : x ∈ offLine n u w := mem_filter.mpr ⟨hx x (List.mem_cons_self ..),hc⟩
          have ht := (compensatedRule_some (Paper.enabled P m) m (Paper.raw P) hp).1
          have h1 := witnesses_ge_one hbefore hb hu hw ht hgu
          have h2 := witnesses_ge_one hbefore hb hw hu ht hgw
          simp only [hx',ite_true]
          exact le_mul_of_one_le_right p.property.1 (one_le_mul_of_one_le_of_one_le h1 h2)
        next =>
          split
          · exact mul_nonneg p.property.1 (mul_nonneg (witnesses_nonneg ..) (witnesses_nonneg ..))
          · exact le_rfl
      cases he with
      | skip he => simpa [poly_cons,Paper.pairTrace,Paper.pairIncrement] using hinit
      | failure p hp => exact branch p .failure (by decide) hp
      | success p hp _ => exact branch p .success (by decide) hp
  exact run order (initial n) o path hboard (fun _ h => h)
    ⟨rfl,by simp [initial,Paper.valid],by simp [Paper.Traced,initial]⟩
    (by simp [initial,Paper.pairTrace,witnessPoly,chances])

end Wavefront.JointScan.Mixed
end Radial1505

/- JointScanGroupedMoment -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

structure Tag where
  site : Point
  pick : Bool
  deriving DecidableEq

def ids (l : List Tag) := l.map Tag.site

noncomputable def eval (f : Tag → ℝ) : List Tag → ℝ
  | [] => 1
  | t::ts => f t * eval f ts

/-- Labels are read in their fixed within-group order, so only the first
occurrence of a site is charged its mass. Later trials use their chance
bound, later indicators use one. -/
noncomputable def extension (cap : Tag → ℝ) (mass : Point → ℝ) : Finset Point → List Tag → ℝ
  | _, [] => 1
  | old, t::ts => (if t.site ∈ old then cap t else mass t.site) *
      extension cap mass (insert t.site old) ts

private theorem eval_nonneg (f : Tag → ℝ) (l : List Tag) (h : ∀ t ∈ l, 0 ≤ f t) :
    0 ≤ eval f l := by
  induction l with
  | nil => exact zero_le_one
  | cons t ts ih =>
    exact mul_nonneg (h t (List.mem_cons_self ..)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- High moment of a sum of groups, with any mixture of probability and
selected-site labels, and old sites allowed across and within groups.
The only combinatorial input is a deterministic next-group cost bound. -/
theorem grouped_moment {A I : Type} [DecidableEq A] (T : Tree A) (D : Finset I)
    (ls : I → List Tag) (sites : Finset Point) (f : Tag → A → ℝ) (mass : Point → ℝ)
    (cap : Tag → ℝ) (k width : ℕ) {J G : ℝ} (hJ : 0 ≤ J) (hG : 0 ≤ G)
    (hsite : ∀ i ∈ D, ∀ t ∈ ls i, t.site ∈ sites)
    (hlen : ∀ i ∈ D, (ls i).length ≤ width) (hm : ∀ x ∈ sites, 0 ≤ mass x)
    (hcap : ∀ t, t.site ∈ sites → 0 ≤ cap t)
    (hf : ∀ o ∈ T.support id, ∀ t, t.site ∈ sites → 0 ≤ f t o ∧ f t o ≤ cap t)
    (base : ∀ l : List Tag, (∀ t ∈ l, t.site ∈ sites) → (ids l).Nodup → l.length ≤ width*k →
      T.expect (fun o => eval (fun t => f t o) l) ≤ J * eval (fun t => mass t.site) l)
    (cost : ∀ old ⊆ sites, old.card ≤ width*k →
      ∑ i ∈ D, extension cap mass old (ls i) ≤ G) :
    T.expect (fun o => (∑ i ∈ D, eval (fun t => f t o) (ls i))^k) ≤ J*G^k := by
  classical
  let y := fun o => ∑ i ∈ D, eval (fun t => f t o) (ls i)
  let data := fun o => eval (fun t => f t o)
  let weight := eval (fun t => mass t.site)
  have extend (r : ℕ) (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ sites) (hnd : (ids l).Nodup)
      (hk : l.length + width*r ≤ width*k) :
      T.expect (fun o => data o l * y o ^ r) ≤ (J*weight l)*G^r := by
    induction r generalizing l with
    | zero => simpa [data,weight] using base l hl hnd (by omega)
    | succ r ih =>
      have branch (ts l : List Tag) (hts : ∀ t ∈ ts, t.site ∈ sites)
          (hl : ∀ t ∈ l, t.site ∈ sites) (hnd : (ids l).Nodup)
          (hsize : l.length+ts.length+width*r ≤ width*k) :
          T.expect (fun o => data o l * data o ts * y o ^ r) ≤
            (J*weight l)*G^r * extension cap mass (ids l).toFinset ts := by
        induction ts generalizing l with
        | nil =>
          simpa [data,eval,extension] using ih l hl hnd (by simpa using hsize)
        | cons t ts inner =>
          have ht := hts t (List.mem_cons_self ..)
          have htail (u) (hu : u ∈ ts) := hts u (List.mem_cons_of_mem _ hu)
          by_cases hold : t.site ∈ (ids l).toFinset
          · have hh := inner l htail hl hnd (by simp at hsize; omega)
            have ho := hcap t ht
            have hb : ∀ o ∈ T.support id, 0 ≤ data o l * data o ts * y o ^ r := by
              intro o oin
              have hn (l : List Tag) (h : ∀ t ∈ l, t.site ∈ sites) :
                  0 ≤ data o l := eval_nonneg _ _ fun t ht => (hf o oin t (h t ht)).1
              exact mul_nonneg (mul_nonneg (hn l hl) (hn ts htail))
                (pow_nonneg (sum_nonneg fun i hi => hn _ (hsite i hi)) _)
            calc
              _ ≤ T.expect (fun o => (data o l * data o ts * y o ^ r)*cap t) := by
                apply expect_mono_support
                intro o ho'
                change data o l * (f t o * data o ts) * y o ^ r ≤ _
                calc
                  _ = (data o l*data o ts*y o ^r) * f t o := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left (hf o ho' t ht).2 (hb o ho')
              _ = T.expect (fun o => data o l * data o ts * y o ^ r)*cap t := T.expect_scale _ _
              _ ≤ _ := (mul_le_mul_of_nonneg_right hh ho).trans_eq (by simp [extension,hold]; ring)
          · have hnot : t.site ∉ ids l := by simpa using hold
            have nd : (ids (t::l)).Nodup := List.nodup_cons.mpr ⟨hnot,hnd⟩
            have hnew (u) (hx : u ∈ t::l) : u.site ∈ sites := by
              rcases List.mem_cons.mp hx with rfl|hx
              · exact ht
              · exact hl u hx
            have hh := inner (t::l) htail hnew nd (by simp at hsize ⊢; omega)
            have eqn : (fun o => data o l * data o (t::ts) * y o^r) =
                (fun o => data o (t::l)*data o ts*y o^r) := by
              funext o
              simp only [data,eval]; ring
            rw [eqn]
            refine hh.trans_eq ?_
            change t.site ∉ (l.map Tag.site).toFinset at hold
            simp only [extension,hold,ite_false,weight,eval,ids,List.map_cons,List.toFinset_cons]
            ring
      have hsum : (fun o => data o l*y o^(r+1)) =
          (fun o => ∑ i ∈ D, data o l * data o (ls i) * y o ^ r) := by
        funext o
        simp only [← sum_mul,← mul_sum,y,data,pow_succ]; ring
      rw [hsum,Tree.expect_sum]
      apply (sum_le_sum (fun i hi => branch (ls i) l (hsite i hi) hl hnd (by
        rw [Nat.mul_succ] at hk; have := hlen i hi; omega))).trans
      rw [←mul_sum]
      have hsub : (ids l).toFinset ⊆ sites := by
        intro x hx
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact hl t ht
      have hcard : (ids l).toFinset.card ≤ width*k := by
        have hlength : (ids l).length = l.length := List.length_map _
        rw [List.toFinset_card_of_nodup hnd,hlength]
        omega
      have hD : 0 ≤ (J*weight l)*G^r := mul_nonneg
        (mul_nonneg hJ (eval_nonneg _ _ fun x hx => hm x.site (hl x hx))) (pow_nonneg hG _)
      exact (mul_le_mul_of_nonneg_left (cost _ hsub hcard) hD).trans_eq (by
        rw [pow_succ]; ring)
  simpa [data,y,weight,eval] using extend k [] (by simp) (by simp [ids]) (by simp)

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- JointScanWitnessGroups -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

abbrev Atom := Σ _ : Point, Option Point × Option Point

noncomputable def atoms (n H : ℕ) (u w : Point) : Finset Atom :=
  (offLine n u w).sigma (fun i => (choices n H u w i) ×ˢ (choices n H w u i))

def mark : Option Point → List Tag
  | none => []
  | some i => [⟨i,true⟩]

def labels (g : Atom) : List Tag := ⟨g.1,false⟩ :: (mark g.2.1 ++ mark g.2.2)

noncomputable def cap (β : ℝ) (t : Tag) : ℝ := if t.pick then 1 else β

noncomputable def amplitude (h : List Visit) (t : Tag) : ℝ :=
  if t.pick then (if t.site ∈ Paper.selected h then 1 else 0) else chances t.site h

theorem labels_length (g : Atom) : (labels g).length ≤ 3 := by
  obtain ⟨i,j,k⟩ := g
  cases j <;> cases k <;> norm_num [labels,mark]

theorem labels_sites {n H : ℕ} {u w : Point} {g : Atom} (hg : g ∈ atoms n H u w)
    (t : Tag) (ht : t ∈ labels g) : t.site ∈ board n := by
  classical
  obtain ⟨i,j,k⟩ := g
  obtain ⟨hi,hjk⟩ := mem_sigma.mp hg
  obtain ⟨hj,hk⟩ := mem_product.mp hjk
  have unit (u w : Point) (j : Option Point) (h : j ∈ choices n H u w i)
      (t : Tag) (ht : t ∈ mark j) : t.site ∈ board n := by
    cases j with
    | none => simp [mark] at ht
    | some j =>
      simp [mark] at ht
      subst t
      by_cases sh : Paper.lineHeight u i ≤ H
      · simp [choices,sh] at h
      · simpa [choices,sh,witnessSites] using (show j ∈ board n by
          have hh : j ∈ witnessSites n u w i := by simpa [choices,sh] using h
          exact (mem_filter.mp hh).1)
  rcases List.mem_cons.mp ht with rfl|ht
  · exact (mem_filter.mp hi).1
  · rcases List.mem_append.mp ht with h|h
    · exact unit _ _ _ hj _ h
    · exact unit _ _ _ hk _ h

theorem witness_expansion (n H : ℕ) (u w : Point) (h : List Visit) :
    witnessPoly n H u w h (Paper.selected h) =
      ∑ g ∈ atoms n H u w, eval (amplitude h) (labels g) := by
  classical
  rw [atoms,sum_sigma]
  apply sum_congr rfl
  intro i hi
  rw [sum_product]
  change chances i h * ((∑ j ∈ choices n H u w i, bit (Paper.selected h) j)*
      (∑ k ∈ choices n H w u i, bit (Paper.selected h) k)) = _
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  cases j <;> cases k <;> simp [labels,mark,eval,amplitude,bit]

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- JointScanDistinct -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

def SiteSet (l : List Tag) := (ids l).toFinset
def Taken (l : List Tag) := ((l.filter Tag.pick).map Tag.site).toFinset

theorem taken_iff {l : List Tag} (hd : (ids l).Nodup) {t : Tag} (ht : t ∈ l) :
    t.site ∈ Taken l ↔ t.pick = true := by
  simp only [Taken,List.mem_toFinset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨u,⟨hu,hu'⟩,he⟩
    have hu'' := List.inj_on_of_nodup_map hd hu ht he
    simpa [hu''] using hu'
  · exact fun h => ⟨t,⟨ht,h⟩,rfl⟩

theorem eval_sites (l : List Tag) (f : Point → ℝ) (hd : (ids l).Nodup) :
    eval (fun t => f t.site) l = ∏ i ∈ SiteSet l, f i := by
  induction l with
  | nil => simp [eval,SiteSet,ids]
  | cons t ts ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hh : t.site ∉ SiteSet ts := by exact fun h => hn (List.mem_toFinset.mp h)
    simp only [eval, ih hd,show SiteSet (t::ts)=insert t.site (SiteSet ts) from (by simp [SiteSet,ids]),prod_insert hh]

theorem eval_congr (l : List Tag) (f g : Tag → ℝ) (he : ∀ t ∈ l, f t = g t) :
    eval f l = eval g l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [eval,eval,he t (List.mem_cons_self ..),ih (fun u hu => he u (List.mem_cons_of_mem _ hu))]

theorem eval_mul (l : List Tag) (f g : Tag → ℝ) :
    eval (fun t => f t*g t) l = eval f l * eval g l := by
  induction l with
  | nil => simp [eval]
  | cons t ts ih => simp only [eval,ih]; ring

/-- Uniform fixed-order mixed moment for any ordered list of distinct
trial probabilities and selected-site indicators on the actual scan. -/
private theorem distinct_positive {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (order : List Point) (hb : ∀ i ∈ order, i ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (tol : (n:ℝ)^(-ε/2) ≤ 1)
    (hC : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → Paper.lineHeight v w ≤ 3 →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 3 < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n) (hnd : (ids l).Nodup) (K : ℕ) (hk : l.length ≤ K)
    (hpos : ∀ t ∈ l, 0 < m t.site) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => eval (amplitude o.history) l) ≤
        Real.exp (4*(K.choose 2:ℝ)*(2+6/δ)) * eval (fun t => m t.site) l := by
  classical
  let P := Paper.criterion n ε m
  let U := SiteSet l
  let V := Taken l
  let T := scan (Paper.paperRule P m) order (initial n)
  have hU : U ⊆ board n := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hl t ht
  have hVU : V ⊆ U := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mp ht).1)
  have noMask : masked P (fun _ _ => false) = Paper.raw P := by
    funext i h x; simp [masked]
  have cor := finite_lemma_three ε m small hm U U V hU (fun i hi => by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hVU hi))
      exact hpos t ht)
    (fun _ _ => false) (by simp) order hb β δ hβ hd hcap
    (fun v hv w hw => hC v (hU hv) w (hU hw))
    (fun v hv w hw => short v (hU hv) w (hU hw)) (fun v hv w hw => long v (hU hv) w (hU hw))
  have top : T.expect (fun o => terminal U U V m (Paper.raw P) o.history) ≤
      Real.exp (4*(K.choose 2:ℝ)*(2+6/δ)) := by
    rw [←noMask]
    apply cor.trans (Real.exp_le_exp.mpr ?_)
    have each (z : Finset Point) (hz : z ∈ U.powersetCard 2) :
        (n:ℝ)^(-ε/2)+β + (if paysLine (fun _ _ => false) z then
          (2/δ)*(joinMass n m z+1/Real.log n+2*β) else 0) ≤ 2+6/δ := by
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hz
      obtain ⟨v,w,hn,rfl⟩ := card_eq_two.mp card
      have hv : v ∈ board n := hU (sub (by simp))
      have hw : w ∈ board n := hU (sub (by simp))
      have hmass : Paper.lineMass n m v w+1/Real.log n ≤ 2 := by
        by_cases h : Paper.lineHeight v w ≤ 3
        · linarith [short v hv w hw hn h]
        · linarith [long v hv w hw hn (by omega)]
      rw [joinMass_pair n m hn]
      have hnon : 0 ≤ 2/δ := by positivity
      have hle := mul_le_mul_of_nonneg_left (show Paper.lineMass n m v w+1/Real.log n+2*β ≤ 3 by
        linarith [hβ.2]) hnon
      have heq : 2/δ*3 = 6/δ := by ring
      rw [heq] at hle
      split <;> linarith [hβ.2,show 0 ≤ 6/δ by positivity]
    have hsum := sum_le_sum each
    have hcard : U.card = l.length := by
      show (ids l).toFinset.card = l.length
      rw [List.toFinset_card_of_nodup hnd]; exact List.length_map _
    have hchoose : (U.card.choose 2:ℝ) ≤ K.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 (hcard ▸ hk)
    simp only [sum_const,card_powersetCard,nsmul_eq_mul] at hsum
    have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hchoose (by positivity))
    linarith

  have hW : 0 ≤ eval (fun t => m t.site) l := by
    rw [eval_sites _ m hnd]
    exact prod_nonneg fun i _ => hm i
  calc
    _ ≤ T.expect (fun o => terminal U U V m (Paper.raw P) o.history * eval (fun t => m t.site) l) := by
      apply expect_mono_support
      intro o ho
      have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
      apply le_of_eq
      let F := fun i => terminalObs U V m (Paper.raw P) i o.history
      have hF (t : Tag) (ht : t ∈ l) : amplitude o.history t = F t.site * m t.site := by
        have hmem : t.site ∈ U := List.mem_toFinset.mpr (List.mem_map_of_mem ht)
        have hiff := taken_iff hnd ht
        have hmne := (hpos t ht).ne'
        cases hp : t.pick
        · have hv : t.site ∉ V := fun hh => (by simpa [hp] using hiff.mp hh : False)
          simp [amplitude,hp,F,terminal_chance (Paper.enabled P m) m (Paper.raw P) U V t.site
            hmem hv hmne order o path,hmne]
        · have hv : t.site ∈ V := hiff.mpr hp
          simp [amplitude,hp,F,terminal_selection U V m (Paper.raw P) t.site hv,ite_mul,hmne]
      rw [eval_congr _ _ _ hF,eval_mul,eval_sites _ F hnd]
      rfl
    _ = T.expect (fun o => terminal U U V m (Paper.raw P) o.history) * eval (fun t => m t.site) l :=
      T.expect_scale _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right top hW




theorem eval_zero {l : List Tag} (f : Tag → ℝ) {t : Tag} (ht : t ∈ l) (hz : f t = 0) :
    eval f l = 0 := by
  induction l with
  | nil => simp at ht
  | cons u us ih =>
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [eval,hz]
    · simp [eval,ih ht]

/-- Zero-probability branches of the ordinary combinatorial support may
have nonzero terminal values. A null indicator still annihilates all
payoffs supported where it equals one. -/
theorem null_payoff {A : Type} [DecidableEq A] (T : Tree A) (f g : A → ℝ)
    (hn : ∀ o, 0 ≤ f o) (hf : T.expect f = 0)
    (hz : ∀ o ∈ T.support id, f o = 0 → g o = 0) : T.expect g = 0 := by
  induction T with
  | leaf s => exact hz s (mem_singleton_self _) hf
  | trial p l r hl hr =>
    have hL := l.expect_nonneg hn
    have hR := r.expect_nonneg hn
    have hcoef := sub_nonneg.mpr p.property.2
    have H := (add_eq_zero_iff_of_nonneg (mul_nonneg hcoef hL) (mul_nonneg p.property.1 hR)).mp hf
    have left : (1-p.val)*l.expect g = 0 := by
      rcases mul_eq_zero.mp H.1 with h|h
      · simp [h]
      · simp [hl h (fun o ho => hz o (mem_union_left _ ho))]
    have right : p.val*r.expect g = 0 := by
      rcases mul_eq_zero.mp H.2 with h|h
      · simp [h]
      · simp [hr h (fun o ho => hz o (mem_union_right _ ho))]
    simp only [Tree.expect,left,right,add_zero]

/-- Uniform fixed-degree bound, including the zero entries of the
actual 6 by 6 profile. Selection on a zero-mass trial has null law. -/
theorem distinct_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (order : List Point) (hb : ∀ i ∈ order, i ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (tol : (n:ℝ)^(-ε/2) ≤ 1)
    (hC : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → Paper.lineHeight v w ≤ 3 →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 3 < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n) (hnd : (ids l).Nodup) (K : ℕ) (hk : l.length ≤ K) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => eval (amplitude o.history) l) ≤
        Real.exp (4*(K.choose 2:ℝ)*(2+6/δ)) * eval (fun t => m t.site) l := by
  classical
  by_cases hp : ∀ t ∈ l, 0 < m t.site
  · exact distinct_positive ε m small hm order hb β δ hβ hd hcap tol hC short long l hl hnd K hk hp
  push Not at hp
  obtain ⟨t,ht,hz⟩ := hp
  have hm0 := le_antisymm hz (hm t.site)
  rw [eval_zero _ ht hm0,mul_zero]
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let f := fun o : State n => if t.site ∈ o.sites then (1:ℝ) else 0
  have hmean : T.expect f = 0 := by
    change (scan (Paper.paperRule P m) order (initial n)).expect
      (fun o => if t.site ∈ o.sites then 1 else 0) = 0
    rw [←marginal_as_expect]
    change marginal (boardLaw (compensatedRule (Paper.enabled P m) m (Paper.raw P)) order) t.site = _
    rw [compensated_marginal]
    simp [hm0,Tree.expect_const]
  apply le_of_eq (null_payoff T f _ (fun o => by simp [f]; split <;> norm_num) hmean ?_)
  intro o ho hz
  have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
  have hnot : t.site ∉ o.sites := by simpa [f] using hz
  have hns : t.site ∉ Paper.selected o.history :=
    fun h => hnot ((Paper.terminal_coherent P m small order o path).selected_eq ▸ h)
  apply eval_zero _ ht
  have hc := balance_on_path (Paper.enabled P m) m (Paper.raw P) t.site order o path
  simp [hm0] at hc
  simp [amplitude,hns,hc]

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- JointScanPairMoment -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

theorem probability_cap {n : ℕ} (P : Paper.Policy) (m : Point → ℝ) (v : Point)
    (β : ℝ) (hβ : 0 ≤ β) (hK : 1 < P.limit) (hm : 0 ≤ m v ∧ m v * P.limit ≤ β)
    (order : List Point) (o : State n) (path : Path (Paper.paperRule P m) order (initial n) o) :
    0 ≤ chances v o.history ∧ chances v o.history ≤ β := by
  let I := fun s : State n => (0 ≤ chances v s.history ∧ chances v s.history ≤ β) ∧
      (tried v s.history = false → chances v s.history = 0)
  have init : I (initial n) := by simp [I,initial,chances,hβ]
  apply (path.invariant init ?_).1
  intro x s o step hs
  have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p) :
      let h := (⟨x,p.val,d⟩ : Visit)::s.history
      (0 ≤ chances v h ∧ chances v h ≤ β) ∧ (tried v h = false → chances v h = 0) := by
    by_cases h : v = x
    · subst v
      have ht := (compensatedRule_some (Paper.enabled P m) m (Paper.raw P) hp).1
      have hzero := hs.2 ht
      have hsum : chances x (⟨x,p.val,d⟩::s.history) = p.val := by
        change (if x=x then p.val else 0)+chances x s.history = _
        simp [hzero]
      simp only [hsum,tried,decide_true,decide_eq_true hd,Bool.true_and,Bool.true_or,
        Bool.true_eq_false,false_implies,and_true]
      exact ⟨p.property.1,(Paper.trial_chance_le P m hK hm.1 hp).trans hm.2⟩
    · simpa [I,chances,tried,h] using hs
  cases step with
  | skip he => simpa [I,chances,tried] using hs
  | failure p hp => exact branch p .failure (by decide) hp
  | success p hp _ => exact branch p .success (by decide) hp

theorem trace_nonneg (P : Paper.Policy) (u w : Point) (h : List Visit) (hh : Paper.Half h) :
    0 ≤ Paper.pairTrace P u w h := by
  induction h with
  | nil => exact le_rfl
  | cons e past ih =>
    obtain ⟨he,hp⟩ := (Paper.half_cons _ _).mp hh
    apply add_nonneg (ih hp)
    unfold Paper.pairIncrement
    split
    · exact he.1
    · exact le_rfl

/-- All probabilistic estimates for the pair cancellation test are reduced
to the explicit finite sum of old/new site prices for a single witness
group. In particular its bound is never conditioned on preceding trials. -/
theorem pair_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (order : List Point) (hb : ∀ i ∈ order, i ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (tol : (n:ℝ)^(-ε/2) ≤ 1)
    (hC : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → Paper.lineHeight v w ≤ 3 →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 3 < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (u w : Point) (k : ℕ) {G : ℝ} (hG : 0 ≤ G)
    (cost : ∀ old ⊆ board n, old.card ≤ 3*k →
      ∑ g ∈ atoms n 3 u w, extension (cap β) m old (labels g) ≤ G) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => (Paper.pairTrace (Paper.criterion n ε m) u w o.history)^k) ≤
        Real.exp (4*((3*k).choose 2:ℝ)*(2+6/δ)) * G^k := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  have high := grouped_moment T (atoms n 3 u w) labels (board n) (fun t o => amplitude o.history t)
    m (cap β) k 3 (J := Real.exp (4*((3*k).choose 2:ℝ)*(2+6/δ)))
    (Real.exp_pos _).le hG (fun _ hg => labels_sites hg) (fun g _ => labels_length g)
    (fun i _ => hm i) (fun t _ => by cases h : t.pick <;> simp [cap,h,hβ.1]) ?_ ?_ cost
  · apply le_trans (expect_mono_support T ?_) high
    intro o ho
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    have hf := Paper.path_half small.1 (fun i hi => ⟨hm i,(hcap i hi).trans hβ.2⟩) path hb
      (by simp [initial,Paper.Half])
    have hn := trace_nonneg P u w o.history hf
    have h := witness_domination P m small u w order hb o path
    rw [witness_expansion] at h
    exact pow_le_pow_left₀ hn h k
  · intro o ho t ht
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    cases h : t.pick
    · simpa [amplitude,cap,h] using probability_cap P m t.site β hβ.1 small.1
        ⟨hm t.site,hcap t.site ht⟩ order o path
    · simp [amplitude,cap,h]
      split <;> norm_num
  · intro l hl hn hk
    exact distinct_moment ε m small hm order hb β δ hβ hd hcap tol hC short long l hl hn (3*k) hk

end Wavefront.JointScan.Mixed.Groups
end Radial1505

/- JointScanLineTail -/
namespace Radial1505
namespace Wavefront.JointScan.Mixed

open Finset Filter Topology
open scoped Classical

private theorem log_six_decay {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.log (n:ℝ)^6 * (n:ℝ)^(-d)) atTop (𝓝 0) := by
  have H := (isLittleO_log_rpow_rpow_atTop (6:ℝ) hd).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change Real.log (n:ℝ)^(6:ℝ) / (n:ℝ)^d = _
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.rpow_natCast]
  rfl

private theorem choose_two_bound (j : ℕ) : (j.choose 2 : ℝ) ≤ (j:ℝ)^2 := by
  exact_mod_cast (show j.choose 2 ≤ j^2 by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left j (Nat.sub_le _ _)))

private theorem small_ratio {L M j β : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M ∧ M ≤ 2)
    (hj : 0 ≤ j) (hβ : 0 ≤ β) (hsmall : 4*j*β*L ≤ 1) :
    0 ≤ (M+j*(2*β))/(M+1/L) ∧ (M+j*(2*β))/(M+1/L) ≤ Real.exp (-(1/(6*L))) := by
  have hLp : 0 < L := by linarith
  have hM0 := hM.1
  have ht : 0 < M+1/L := by positivity
  have hstep : j*(2*β) ≤ 1/(2*L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ht3 : M+1/L ≤ 3 := by
    have := (div_le_one hLp).mpr hL
    linarith [hM.2]
  have hgap : (1/(6*L))*(M+1/L) ≤ 1/(2*L) := by
    calc
      _ ≤ (1/(6*L))*3 := mul_le_mul_of_nonneg_left ht3 (by positivity)
      _ = _ := by field_simp; ring
  refine ⟨div_nonneg (by positivity) ht.le,le_trans ?_ (Real.add_one_le_exp (-(1/(6*L))))⟩
  apply (div_le_iff₀ ht).mpr
  have htwo : 1/L = 2*(1/(2*L)) := by field_simp
  nlinarith only [hgap,hstep,htwo]

private theorem powers_scale {L M d β A : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hLA : 6*(A+1) ≤ L) (hM : 0 ≤ M ∧ M ≤ 2)
    (hδ : 0 ≤ d) (hβ : 0 ≤ β) (hcost : L^6*(d+β) ≤ 1/128) :
    let k := ⌈L^3⌉₊
    Real.exp (4*((2*k).choose 2 : ℝ)*(d+β))*((M+(2*k:ℕ)*(2*β))/(M+1/L))^(2*k) ≤
      Real.exp (L * (-A)) := by
  let k := ⌈L^3⌉₊
  let j := 2*k
  change Real.exp (4*(j.choose 2 : ℝ)*(d+β))*((M+(j:ℝ)*(2*β))/(M+1/L))^j ≤ _
  have hLp : 0 < L := by linarith
  have hcube : 1 ≤ L^3 := one_le_pow₀ hL
  have hk₁ : L^3 ≤ (k:ℝ) := Nat.le_ceil _
  have hk₂ : (k:ℝ) < L^3+1 := Nat.ceil_lt_add_one (by positivity)
  have hj : 2*L^3 ≤ (j:ℝ) ∧ (j:ℝ) ≤ 4*L^3 := by
    simp only [j,Nat.cast_mul,Nat.cast_ofNat]; constructor <;> linarith
  have hδβ := add_nonneg hδ hβ
  have hj2 : (j:ℝ)^2 ≤ (4*L^3)^2 := by gcongr; exact hj.2
  have hcoeff : 4*(j.choose 2:ℝ)*(d+β) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right ((choose_two_bound j).trans hj2) hδβ
    nlinarith only [h,hcost]
  have hL₄ : L^4 ≤ L^6 := pow_le_pow_right₀ hL (by omega)
  have hcβ : L^4*β ≤ 1/128 :=
    (mul_le_mul hL₄ (le_add_of_nonneg_left hδ) hβ (by positivity)).trans hcost
  have hsmall : 4*(j:ℝ)*β*L ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hj.2 (mul_nonneg hβ hLp.le)
    nlinarith only [h,hcβ]
  have hratio := small_ratio hL hM (Nat.cast_nonneg j) hβ hsmall
  have hpow := pow_le_pow_left₀ hratio.1 hratio.2 j
  rw [←Real.exp_nat_mul] at hpow
  have hscale : 1 + (j:ℝ)*(-(1/(6*L))) ≤ L*(-A) := by
    have hlarge := mul_le_mul_of_nonneg_right hLA (show 0 ≤ L^2 by positivity)
    have hlinear := mul_nonneg (sub_nonneg.mpr hL) hLp.le
    have hdivide : 1+A*L ≤ (j:ℝ)/(6*L) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hj.1,hlarge,hlinear,hcube]
    calc
      _ = 1 - (j:ℝ)/(6*L) := by ring
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.exp 1 * Real.exp ((j:ℝ)*(-(1/(6*L)))) :=
      mul_le_mul (Real.exp_le_exp.mpr hcoeff) hpow (pow_nonneg hratio.1 _) (Real.exp_pos _).le
    _ ≤ _ := by rw [←Real.exp_add]; exact Real.exp_le_exp.mpr hscale




/-- Uniform superpolynomial probability of exceeding a single line's
cancellation threshold. The threshold on n depends only on ε, C and A,
and the law may vary arbitrarily with n subject to its deterministic
site-probability and line-mass limits. -/
theorem line_failure_superpoly (ε C A : ℝ) (he : 0 < ε) (_hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ)
      (_ : Paper.Small (Paper.criterion n ε m) m n) (_ : ∀ i, 0 ≤ m i)
      (a b : Point) (_ : a ≠ b) (_ : Paper.lineMass n m a b ≤ 2)
      (order : List Point) (_ : ∀ x ∈ order, x ∈ board n)
      (β : ℝ) (_ : 0 ≤ β) (_ : β ≤ 1/2) (_ : β ≤ C*(n:ℝ)^(-ε))
      (_ : ∀ x ∈ board n, m x*(Paper.criterion n ε m).limit ≤ β),
      (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
        (fun o => if Paper.lineMass n m a b + 1/Real.log n <
          (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S then (1:ℝ) else 0) ≤
        (n:ℝ)^(-A) := by
  classical
  have hn := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd := log_six_decay (show 0 < ε/2 by linarith)
  have he' := (log_six_decay he).const_mul C
  have hboth := hd.add he'
  have hc : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ)^6 * (n:ℝ)^(-(ε/2)) +
        C*(Real.log (n:ℝ)^6*(n:ℝ)^(-ε)) < 1/128 :=
    hboth.eventually_lt_const (by norm_num)
  filter_upwards [hn.eventually_ge_atTop 1,hn.eventually_ge_atTop (6*(A+1)),hc,
    eventually_gt_atTop (0:ℕ)] with n hL hLA hc hn
  change 1 ≤ Real.log (n:ℝ) at hL
  change 6*(A+1) ≤ Real.log (n:ℝ) at hLA
  intro m small hm a b hab hm2 order hb β hβ hh hu hcap
  let L := Real.log (n:ℝ)
  let M := Paper.lineMass n m a b
  have hm0 : 0 ≤ M := sum_nonneg fun i _ => hm i
  have hcost : L^6 * ((n:ℝ)^(-ε/2)+β) ≤ 1/128 := by
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ L^6 by positivity)
    dsimp [L] at hu' ⊢
    rw [neg_div]
    nlinarith only [hc,hu']
  have ht : 0 < M+1/L := by
    have hpos : 0 < L := by linarith
    positivity
  have h := lineTrace_tail ε m small hm a b hab order hb β hβ hh hcap ⌈L^3⌉₊ (M+1/L) ht
  apply h.trans
  refine (powers_scale hA hL hLA ⟨hm0,hm2⟩ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ hcost).trans_eq ?_
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]

end Wavefront.JointScan.Mixed
end Radial1505

/- PencilCounts -/
namespace Radial1505
/-! Primitive oriented directions for one or two pencils of determinant
lines. Coordinates and heights are those of the attempted point process. -/
namespace Wavefront.JointScan.Paper.Pencils

open Finset
open scoped Classical

def delta (v x : Point) : ℤ × ℤ := ((v.1:ℤ)-x.1,(v.2:ℤ)-x.2)
def stretch (v x : Point) := Int.gcd (delta v x).1 (delta v x).2
def prim (v x : Point) : ℤ × ℤ :=
  ((delta v x).1 / stretch v x,(delta v x).2 / stretch v x)
def magnitude (p : ℤ × ℤ) := max p.1.natAbs p.2.natAbs

theorem expand_x (v x : Point) : (prim v x).1 * stretch v x = (delta v x).1 :=
  Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)

theorem expand_y (v x : Point) : (prim v x).2 * stretch v x = (delta v x).2 :=
  Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)

theorem stretch_pos {v x : Point} (hx : v ≠ x) : 0 < stretch v x := by
  by_contra! h
  have hg : Int.gcd (delta v x).1 (delta v x).2 = 0 := by simpa [stretch] using h
  obtain ⟨h₁,h₂⟩ := Int.gcd_eq_zero_iff.mp hg
  exact hx (Prod.ext (by dsimp [delta] at h₁; omega) (by dsimp [delta] at h₂; omega))

theorem expand_magnitude (v x : Point) :
    magnitude (delta v x) = stretch v x * magnitude (prim v x) := by
  unfold magnitude
  rw [← expand_x v x,← expand_y v x,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
    Nat.mul_comm _ (stretch v x),Nat.mul_comm _ (stretch v x),Nat.mul_max_mul_left]

theorem height_eq {v x : Point} (hx : v ≠ x) : lineHeight v x = magnitude (prim v x) := by
  change magnitude (delta v x) / stretch v x = _
  rw [expand_magnitude,Nat.mul_div_cancel_left _ (stretch_pos hx)]

theorem same_prim_col {v x y : Point} (h : prim v x = prim v y) : col v x y := by
  have he : (delta v x).1*(delta v y).2 = (delta v x).2*(delta v y).1 := by
    rw [←expand_x v x,←expand_y v x,←expand_x v y,←expand_y v y,h]
    ring
  unfold col
  dsimp [delta] at he
  linear_combination he

theorem prim_stretch_injective (v : Point) : Function.Injective (fun x => (prim v x,stretch v x)) := by
  intro x y he
  obtain ⟨hp,hg⟩ := Prod.mk.inj he
  have ex := expand_x v x
  have ey := expand_y v x
  rw [hp,hg,expand_x] at ex
  rw [hp,hg,expand_y] at ey
  exact Prod.ext (by dsimp [delta] at ex;omega) (by dsimp [delta] at ey;omega)

def side (h : ℕ) := Finset.Icc (-(h:ℤ)) (h:ℤ)
def square (h : ℕ) := side h ×ˢ side h
def boundary (h : ℕ) :=
  ({-(h:ℤ),(h:ℤ)} ×ˢ side h) ∪ (side h ×ˢ {-(h:ℤ),(h:ℤ)})

theorem side_card (h : ℕ) : (side h).card = 2*h+1 := by
  rw [side,Int.card_Icc]
  omega

theorem mem_square {u : ℤ × ℤ} {D : ℕ} (h : magnitude u ≤ D) : u ∈ square D := by
  change max u.1.natAbs u.2.natAbs ≤ D at h
  simp only [square,side,mem_product,mem_Icc]
  omega

theorem mem_boundary (u : ℤ × ℤ) : u ∈ boundary (magnitude u) := by
  let h := magnitude u
  have hb : u ∈ square h := mem_square (le_refl _)
  have he : u.1.natAbs = h ∨ u.2.natAbs = h := by dsimp [h,magnitude]; omega
  simp only [square,side,mem_product,mem_Icc] at hb
  change u ∈ boundary h
  simp only [boundary,side,mem_union,mem_product,mem_insert,mem_singleton,mem_Icc]
  omega

theorem boundary_card (h : ℕ) : (boundary h).card ≤ 4*(2*h+1) := by
  have hpair : ({-(h:ℤ),(h:ℤ)} : Finset ℤ).card ≤ 2 := by
    have := card_insert_le (-(h:ℤ)) ({(h:ℤ)} : Finset ℤ)
    simpa using this
  have h₁ := Nat.mul_le_mul_right (2*h+1) hpair
  have h₂ := Nat.mul_le_mul_left (2*h+1) hpair
  have hb := Finset.card_union_le ({-(h:ℤ),(h:ℤ)} ×ˢ side h) (side h ×ˢ {-(h:ℤ),(h:ℤ)})
  simp only [card_product,side_card] at hb
  exact hb.trans (by omega)

theorem common_injective {v w : Point} :
    Set.InjOn (fun x : Point => (prim v x,prim w x)) {x | ¬ col v w x} := by
  intro x hx y _ he
  by_contra hxy
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact hx (col_of_same hxy (col_cycle (same_prim_col h₁)) (col_cycle (same_prim_col h₂))
    (by simp [col]))

theorem low_low_count (n D : ℕ) (v w : Point) :
    ((board n).filter (fun x => ¬ col v w x ∧ lineHeight v x ≤ D ∧ lineHeight w x ≤ D)).card
      ≤ (2*D+1)^4 := by
  let S := (board n).filter (fun x => ¬ col v w x ∧ lineHeight v x ≤ D ∧ lineHeight w x ≤ D)
  let f (x : Point) := (prim v x,prim w x)
  let T : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := square D ×ˢ square D
  have maps : Set.MapsTo f S T := by
    intro x hx
    obtain ⟨hc,hl,hr⟩ := (mem_filter.mp hx).2
    have hv : v ≠ x := by rintro rfl; exact hc (by simp [col])
    have hw : w ≠ x := by rintro rfl; exact hc (by simp [col,mul_comm])
    change (prim v x,prim w x) ∈ (square D ×ˢ square D : Finset _)
    exact mem_product.mpr ⟨mem_square ((height_eq hv).symm.trans_le hl),
      mem_square ((height_eq hw).symm.trans_le hr)⟩
  have inj : Set.InjOn f S := fun x hx y hy => common_injective (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
  have hh := card_le_card_of_injOn f maps inj
  simpa only [T,square,card_product,side_card,pow_succ,pow_zero,one_mul,mul_assoc] using hh

theorem height_layer (n h : ℕ) (v : Point) (hv : v ∈ board n) (hh : 0 < h) :
    ((board n).filter (fun x => lineHeight v x = h)).card ≤ 12*n := by
  let S := (board n).filter (fun x => lineHeight v x = h)
  let T := boundary h ×ˢ Icc 1 (n/h)
  have maps : Set.MapsTo (fun x => (prim v x,stretch v x)) S T := by
    intro x hx
    obtain ⟨hx',he⟩ := mem_filter.mp hx
    have hn : v ≠ x := by rintro rfl; simp [lineHeight] at he; omega
    have hm := (height_eq hn).symm.trans he
    have hv' : v.1 < n ∧ v.2 < n := by simpa [board] using hv
    have hx'' : x.1 < n ∧ x.2 < n := by simpa [board] using hx'
    have hmag : magnitude (delta v x) ≤ n := by dsimp [magnitude,delta];omega
    rw [expand_magnitude,hm] at hmag
    exact mem_product.mpr ⟨hm ▸ mem_boundary (prim v x),
      mem_Icc.mpr ⟨stretch_pos hn,(Nat.le_div_iff_mul_le hh).2 hmag⟩⟩
  have hcount := card_le_card_of_injOn _ maps (prim_stretch_injective v).injOn
  change S.card ≤ 12*n
  apply hcount.trans
  change (boundary h ×ˢ Icc 1 (n/h)).card ≤ _
  rw [card_product,Nat.card_Icc]
  have hcard : (boundary h).card ≤ 12*h := (boundary_card h).trans (by omega)
  have hmul := Nat.mul_le_mul_right (n/h) hcard
  have hd := Nat.div_mul_le_self n h
  simpa only [Nat.succ_sub_one,Nat.mul_assoc,Nat.mul_comm h (n/h)] using
    hmul.trans (show 12*h*(n/h) ≤ 12*n by rw [Nat.mul_assoc,Nat.mul_comm h];omega)

end Wavefront.JointScan.Paper.Pencils
end Radial1505

/- PencilOverlap -/
namespace Radial1505
/-! Reciprocal line heights, with a finite set of exceptional oriented
directions charged at unit cost. -/
namespace Wavefront.JointScan.Paper.Pencils

open Finset
open scoped Classical

noncomputable def invHeight (v x : Point) : ℝ := ((lineHeight v x : ℕ):ℝ)⁻¹
noncomputable def charge (V : Finset (ℤ × ℤ)) (v x : Point) : ℝ :=
  if prim v x ∈ V then 1 else invHeight v x

def low (V : Finset (ℤ × ℤ)) (v x : Point) (D : ℕ) : Prop :=
  prim v x ∈ V ∨ lineHeight v x ≤ D

theorem height_le_board {n : ℕ} (v x : Point) (hv : v ∈ board n) (hx : x ∈ board n) :
    lineHeight v x ≤ n := by
  have hv' : v.1 < n ∧ v.2 < n := by simpa [board] using hv
  have hx' : x.1 < n ∧ x.2 < n := by simpa [board] using hx
  apply (Nat.div_le_self _ _).trans
  omega

theorem sum_invHeight (n : ℕ) (v : Point) (hv : v ∈ board n) :
    ∑ x ∈ board n, invHeight v x ≤ 12*(n:ℝ)*(harmonic n:ℝ) := by
  let H := Icc 1 n
  have remove : ∑ x ∈ (board n).filter (fun x => lineHeight v x ∈ H), invHeight v x =
      ∑ x ∈ board n, invHeight v x := by
    apply sum_subset (filter_subset _ _)
    intro x hx hh
    have hn := height_le_board v x hv hx
    simp only [mem_filter,hx,true_and,H,mem_Icc] at hh
    have hzero : lineHeight v x = 0 := by omega
    simp [invHeight,hzero]
  rw [← remove,← sum_fiberwise_eq_sum_filter (board n) H]
  have hsum (h : ℕ) (hh : h ∈ H) :
      ∑ x ∈ (board n).filter (fun x => lineHeight v x = h), invHeight v x ≤ 12*(n:ℝ)*(h:ℝ)⁻¹ := by
    let F := (board n).filter (fun x => lineHeight v x = h)
    have he : ∑ x ∈ F, invHeight v x = ∑ _x ∈ F, (h:ℝ)⁻¹ :=
      sum_congr rfl (fun x hx => by rw [invHeight,(mem_filter.mp hx).2])
    change (∑ x ∈ F, invHeight v x) ≤ _
    rw [he,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast height_layer n h v hv (mem_Icc.mp hh).1
  apply (sum_le_sum hsum).trans_eq
  rw [← mul_sum,harmonic_eq_sum_Icc]
  push_cast
  rfl

theorem stretch_le_board {n : ℕ} (v x : Point) (hv : v ∈ board n) (hx : x ∈ board n) :
    stretch v x ≤ n := by
  have hv' : v.1 < n ∧ v.2 < n := by simpa [board] using hv
  have hx' : x.1 < n ∧ x.2 < n := by simpa [board] using hx
  change (((v.1:ℤ)-x.1).natAbs).gcd (((v.2:ℤ)-x.2).natAbs) ≤ n
  by_cases h : (((v.1:ℤ)-x.1).natAbs) = 0
  · rw [h,Nat.gcd_zero_left]; omega
  · exact (Nat.gcd_le_left _ (Nat.pos_of_ne_zero h)).trans (by omega)

theorem exceptional_count (n : ℕ) (v : Point) (hv : v ∈ board n) (V : Finset (ℤ × ℤ)) :
    ((board n).filter (fun x => prim v x ∈ V)).card ≤ V.card*(n+1) := by
  let A := (board n).filter (fun x => prim v x ∈ V)
  let T := V ×ˢ range (n+1)
  have maps : Set.MapsTo (fun x => (prim v x,stretch v x)) A T := by
    intro x hx
    obtain ⟨hb,hk⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨hk,mem_range.mpr (Nat.lt_succ_of_le (stretch_le_board v x hv hb))⟩
  simpa only [T,card_product,card_range] using
    card_le_card_of_injOn _ maps (prim_stretch_injective v).injOn

theorem charge_bounds (V : Finset (ℤ × ℤ)) (v x : Point) :
    0 ≤ charge V v x ∧ charge V v x ≤ 1 := by
  unfold charge invHeight
  split
  · norm_num
  · by_cases h : lineHeight v x = 0
    · simp [h]
    · have h₁ : 1 ≤ (lineHeight v x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      exact ⟨by positivity, inv_le_one_of_one_le₀ h₁⟩

theorem charge_sum (n : ℕ) (v : Point) (hv : v ∈ board n) (V : Finset (ℤ × ℤ)) :
    ∑ x ∈ board n, charge V v x ≤ 12*(n:ℝ)*(harmonic n:ℝ) + V.card*((n:ℝ)+1) := by
  have h₁ (x : Point) : charge V v x ≤ invHeight v x + (if prim v x ∈ V then (1:ℝ) else 0) := by
    unfold charge
    split_ifs
    · have : 0 ≤ invHeight v x := by unfold invHeight; positivity
      linarith
    · simp
  apply (sum_le_sum (fun x _ => h₁ x)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (sum_invHeight n v hv) (by exact_mod_cast exceptional_count n v hv V)

theorem exceptional_low_count (n D : ℕ) (v w : Point) (V W : Finset (ℤ × ℤ)) :
    ((board n).filter (fun x => ¬ col v w x ∧ low V v x D ∧ low W w x D)).card
      ≤ ((2*D+1)^2+V.card)*((2*D+1)^2+W.card) := by
  let S := (board n).filter (fun x => ¬ col v w x ∧ low V v x D ∧ low W w x D)
  let T := (square D ∪ V) ×ˢ (square D ∪ W)
  let f (x : Point) := (prim v x,prim w x)
  have hm (u x : Point) (E : Finset (ℤ × ℤ)) (hne : u ≠ x) (h : low E u x D) :
      prim u x ∈ square D ∪ E := by
    rcases h with he|hg
    · exact mem_union.mpr (Or.inr he)
    · exact mem_union.mpr (Or.inl (mem_square ((height_eq hne).symm.trans_le hg)))
  have maps : Set.MapsTo f S T := by
    intro x hx
    obtain ⟨h,hv,hw⟩ := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨hm _ _ _ (by rintro rfl; exact h (by simp [col])) hv,
      hm _ _ _ (by rintro rfl; exact h (by simp [col,mul_comm])) hw⟩
  have inj : Set.InjOn f S := fun x hx y hy => common_injective (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1
  apply (card_le_card_of_injOn f maps inj).trans
  simp only [T,card_product]
  have cardU (E : Finset (ℤ × ℤ)) : (square D ∪ E).card ≤ (2*D+1)^2+E.card := by
    simpa only [square,card_product,side_card,pow_two] using card_union_le (square D) E
  exact Nat.mul_le_mul (cardU V) (cardU W)

noncomputable def offLine (n : ℕ) (v w : Point) := (board n).filter (fun x => ¬ col v w x)

theorem overlap (n D : ℕ) (hD : 0 < D) (v w : Point) (hv : v ∈ board n) (hw : w ∈ board n)
    (V W : Finset (ℤ × ℤ)) :
    ∑ x ∈ offLine n v w, charge V v x * charge W w x ≤
      (((2*D+1)^2+V.card)*((2*D+1)^2+W.card):ℕ) +
        (24*(n:ℝ)*(harmonic n:ℝ)+(V.card+W.card:ℕ)*((n:ℝ)+1))/D := by
  let S := offLine n v w
  let good := fun x => low V v x D ∧ low W w x D
  have bound (u x : Point) (E : Finset (ℤ × ℤ)) (hh : ¬ low E u x D) :
      charge E u x ≤ (D:ℝ)⁻¹ := by
    have he : prim u x ∉ E := fun h => hh (Or.inl h)
    have hf : D ≤ lineHeight u x := le_of_lt (lt_of_not_ge (fun h => hh (Or.inr h)))
    simp only [charge,ite_eq_right he,invHeight]
    exact inv_anti₀ (by exact_mod_cast hD) (by exact_mod_cast hf)
  have single (x : Point) : charge V v x * charge W w x ≤
      (if good x then (1:ℝ) else 0) + (charge V v x + charge W w x)/D := by
    obtain ⟨hv₀,hv₁⟩ := charge_bounds V v x
    obtain ⟨hw₀,hw₁⟩ := charge_bounds W w x
    by_cases h : good x
    · rw [ite_eq_left h]
      have hcap := mul_le_mul hv₁ hw₁ hw₀ (zero_le_one' ℝ)
      have hpos : 0 ≤ (charge V v x+charge W w x)/D := by positivity
      linarith
    · rw [ite_eq_right h,zero_add,div_eq_mul_inv,add_mul]
      have hd : 0 ≤ (D:ℝ)⁻¹ := by positivity
      by_cases hl : low V v x D
      · exact (mul_le_mul_of_nonneg_left (bound w x W (fun q => h ⟨hl,q⟩)) hv₀).trans
          (le_add_of_nonneg_right (mul_nonneg hw₀ hd))
      · rw [mul_comm (charge V v x)]
        exact (mul_le_mul_of_nonneg_left (bound v x V hl) hw₀).trans
          (le_add_of_nonneg_left (mul_nonneg hv₀ hd))
  apply (sum_le_sum (s:=S) (fun x _ => single x)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← sum_div,sum_add_distrib]
  apply add_le_add
  · have eq : S.filter good = (board n).filter (fun x => ¬ col v w x ∧ low V v x D ∧ low W w x D) := by
      ext x
      simp [S,offLine,good,and_assoc]
    rw [eq]
    exact_mod_cast exceptional_low_count n D v w V W
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have mono (u : Point) (E : Finset (ℤ × ℤ)) :
        ∑ x ∈ S, charge E u x ≤ ∑ x ∈ board n, charge E u x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x _ _ => (charge_bounds E u x).1)
    have h₁ := (mono v V).trans (charge_sum n v hv V)
    have h₂ := (mono w W).trans (charge_sum n w hw W)
    push_cast
    linarith

end Wavefront.JointScan.Paper.Pencils
end Radial1505

/- PencilDecay -/
namespace Radial1505
/-! A uniform power saving for the deterministic overlap of distinct
pencils, valid also for the finitely many old-label exceptions. -/
namespace Wavefront.JointScan.Paper.Pencils

open Finset

def overlapConstant (K : ℕ) : ℝ := (9+(K:ℝ))^2+480+8*K

theorem overlap_power (n K : ℕ) (hn : 0 < n) (v w : Point) (hv : v ∈ board n)
    (hw : w ∈ board n) (V W : Finset (ℤ × ℤ)) (hV : V.card ≤ K) (hW : W.card ≤ K) :
    (∑ x ∈ offLine n v w, charge V v x * charge W w x)/(n:ℝ) ≤
      overlapConstant K * (n:ℝ)^(-(1/10:ℝ)) := by
  let t := (n:ℝ)^(1/10:ℝ)
  let D := ⌊t^2⌋₊
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht : 1 ≤ t := Real.one_le_rpow hn' (by norm_num)
  have ht0 : 0 < t := by linarith
  have ht2 : 1 ≤ t^2 := one_le_pow₀ ht
  have ht4 : 1 ≤ t^4 := one_le_pow₀ ht
  have hDle : (D:ℝ) ≤ t^2 := Nat.floor_le (sq_nonneg _)
  have hDpos : 0 < D := Nat.floor_pos.mpr ht2
  have hD1 : 1 ≤ (D:ℝ) := by exact_mod_cast hDpos
  have hDlow : t^2 ≤ 2*(D:ℝ) := by linarith [Nat.lt_floor_add_one (t^2)]
  have hten : t^10 = (n:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hp.le]
    norm_num
  have hlog := Real.log_le_sub_one_of_pos ht0
  change Real.log ((n:ℝ)^(1/10:ℝ)) ≤ t-1 at hlog
  rw [Real.log_rpow hp] at hlog
  have hH : (harmonic n:ℝ) ≤ 10*t := by linarith [harmonic_le_one_add_log n]
  have vK : (V.card:ℝ) ≤ K := by exact_mod_cast hV
  have wK : (W.card:ℝ) ≤ K := by exact_mod_cast hW
  have factor (U : Finset (ℤ × ℤ)) (hk : (U.card:ℝ) ≤ K) :
      (2*(D:ℝ)+1)^2+U.card ≤ (9+(K:ℝ))*t^4 := by
    have hs : 2*(D:ℝ)+1 ≤ 3*t^2 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) hs 2
    have hm := mul_le_mul_of_nonneg_left ht4 (Nat.cast_nonneg K : 0 ≤ (K:ℝ))
    nlinarith
  have hfirst := mul_le_mul (factor V vK) (factor W wK) (by positivity) (by positivity)
  have hs : ((V.card:ℝ)+W.card)*((n:ℝ)+1) ≤ 4*K*((n:ℝ)*t) := by
    have hk : (V.card:ℝ)+W.card ≤ 2*K := by linarith
    have hb := mul_le_mul hk (show (n:ℝ)+1 ≤ 2*n by linarith) (by positivity) (by positivity)
    have hnt : (n:ℝ) ≤ n*t := le_mul_of_one_le_right hp.le ht
    nlinarith [mul_le_mul_of_nonneg_left hnt (by positivity : 0 ≤ 4*(K:ℝ))]
  have hsecond : (24*(n:ℝ)*(harmonic n:ℝ)+((V.card:ℝ)+W.card)*((n:ℝ)+1))/(D:ℝ)
      ≤ (480+8*(K:ℝ))*t^9 := by
    apply (div_le_iff₀ (by exact_mod_cast hDpos : (0:ℝ)<D)).2
    have hHn := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 24*(n:ℝ))
    have hc := mul_le_mul_of_nonneg_left hDlow (by positivity : 0 ≤ (240+4*(K:ℝ))*t^9)
    rw [←hten] at hs hHn
    nlinarith
  have hmain := overlap n D hDpos v w hv hw V W
  push_cast at hmain
  have hs1 : ((2*(D:ℝ)+1)^2+V.card)*((2*(D:ℝ)+1)^2+W.card) ≤
      (9+(K:ℝ))^2*t^9 := by
    apply hfirst.trans
    have hpow : t^8 ≤ t^9 := pow_le_pow_right₀ ht (by omega)
    nlinarith [mul_le_mul_of_nonneg_left hpow (sq_nonneg (9+(K:ℝ)))]
  rw [Real.rpow_neg hp.le]
  change _ ≤ overlapConstant K * t⁻¹
  apply (div_le_iff₀ hp).2
  apply hmain.trans
  apply (add_le_add hs1 hsecond).trans
  rw [←hten,show t^10=t^9*t from pow_succ _ _,overlapConstant]
  field_simp
  nlinarith

end Wavefront.JointScan.Paper.Pencils
end Radial1505
