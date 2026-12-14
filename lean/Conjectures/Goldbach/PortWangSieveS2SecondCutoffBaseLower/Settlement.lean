import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Exceptions
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Profiles
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Products
import Conjectures.Goldbach.PortWangSieveS2SecondCutoffBaseLower.Weights

section

/-! The three- and five-prime rows use at most .009027. The rest
may be supplied as any finite family. -/
noncomputable section
namespace WangS2.Regions
open WangS2.Repair WangS2.Save
open Goldbach.Dyadic2k.HighModulus

variable {ι : Type*}

def Joined (T : ι → Band) : Fin 10 ⊕ ι → Band := Sum.elim short T

def Solved (T : ι → Band) :=
  Resolves (α := fun i => (T i).n) (5824/10000) (fun i => (T i).area)

theorem assemble_bands [Fintype ι] (hgrh : DirichletGRH) (T : ι → Band)
    (hg : Solved T) (hc : (∑ i, (T i).cost) ≤ 144016/10000000) : SiftedLower := by
  apply WangS2.Save.assemble_5824 (α := fun i => (T i).n) (A := fun i => (T i).area)
    (X := fun i => (T i).scale) (M := fun i => (T i).cap) (U := fun i => (T i).credit)
    hgrh (fun i => (T i).odd) hg (fun i => (T i).fit) _ (fun i => (T i).valid) hc
  intro i
  rcases (T i).price with h | h
  · exact Or.inl h
  exact Or.inr fun v hv => h v hv.1

theorem avoid_left {T : ι → Band} {r : ℕ} {v : Fin r → ℝ}
    (h : Avoid (Joined T) v) : Avoid short v := fun i => h (Sum.inl i)

theorem avoid_right {T : ι → Band} {r : ℕ} {v : Fin r → ℝ}
    (h : Avoid (Joined T) v) : Avoid T v := fun i => h (Sum.inr i)

theorem assemble_tail [Fintype ι] (hgrh : DirichletGRH) (T : ι → Band)
    (hg : Solved (Joined T)) (hc : (∑ i, (T i).cost) ≤ 53746/10000000) :
    SiftedLower := by
  apply assemble_bands hgrh (Joined T) hg
  rw [Fintype.sum_sum_type]
  exact (add_le_add short_cost hc).trans (by norm_num)

end WangS2.Regions
end

end

section

/-! The suffix below .00244 is free. At ordinary failure the terminal
square bound forces at most 237 factors above that threshold. The
auxiliary predicates below ensure that any charged bundle also has an
ordinary packing of its preceding factors. -/
noncomputable section
namespace WangS2.Regions
open Finset WangS2.Repair WangS2.Save WangS3.Geometry
open WangS1.Split (term term_fin acc acc_succ acc_zero)
open Goldbach.Dyadic2k.HighModulus

variable {ι : Type*} {T : ι → Band} {n r : ℕ} {ν : ℝ}

def Large (v : Fin r → ℝ) : Prop := ∀ i, 244/100000 < v i

def active (T : ι → Band) (i : ι) (v : Fin (T i).n → ℝ) : Prop := (T i).area v ∧ Large v

def Tough (T : ι → Band) : Prop :=
  ∀ {i : ℕ}, 2 ≤ i → Even i → i ≤ 236 → ∀ (v : Fin (i+1) → ℝ) (ν : ℝ),
    333/1000 ≤ ν → ν ≤ 1/2 →
    Bins.Profile (5824/10000+1/100000) v (List.finRange (i+1)) → Avoid T v →
    Large v → Obstruction v (List.finRange (i+1)) 0 i →
    Packed v ((List.finRange (i+1)).take i) 0 ν → Packed v (List.finRange (i+1)) 0 ν

theorem active_avoid {v : Fin n → ℝ} (h : safe (α := fun i => (T i).n) (active T) v)
    (hl : Large v) : Avoid T v := by
  intro i hi ha
  refine h i hi ⟨ha,?_⟩
  intro j
  simp only [term_fin (j.isLt.trans_le hi)]
  exact hl _

theorem large_bound {v : Fin (r+1) → ℝ}
    (hp : Bins.Profile (5824/10000 + 1/100000) v (List.finRange (r+1)))
    (hl : Large v) : r ≤ 236 := by
  have hsum : (r+1 : ℝ) * (244/100000) ≤ (∑ i,v i) := by
    simpa using sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (r+1)))) => (hl i).le)
  have hsq := hp.square r
  rw [term_fin (Nat.lt_succ_self r)] at hsq
  have he : (∑ i,v i) = acc v (List.finRange (r+1)) r + v (Fin.last r) := by
    rw [← row_mass]
    calc
      _ = acc v (List.finRange (r+1)) (r+1) := by rw [acc,List.take_of_length_le (by simp)]
      _ = _ := by rw [acc_succ,term_fin (Nat.lt_succ_self r)]; rfl
  change _ + 2*v (Fin.last r) ≤ _ at hsq
  have ht : (r:ℝ) < 237 := by linarith only [hsum,he,hsq,hl (Fin.last r)]
  exact Nat.le_of_lt_succ (by exact_mod_cast ht)

theorem Tough.ordinary (h : Tough T) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    {v : Fin r → ℝ} (hp : Bins.Profile (5824/10000+1/100000) v (List.finRange r))
    (hs : safe (α := fun i => (T i).n) (active T) v) (hl : Large v) :
    Packed v (List.finRange r) 0 ν := by
  induction r with
  | zero =>
    rw [List.finRange_zero]
    exact ⟨[],[],[],[],List.Perm.nil,by rw [WangS1.Split.mass_nil]; linarith only [hν],
      by rw [WangS1.Split.mass_nil]; norm_num,by simp⟩
  | succ r ih =>
    have hb := cut_packed (ih (cut_profile hp) (cut_safe hs) (fun j => hl j.castSucc))
    by_cases hz : Obstruction v (List.finRange (r+1)) 0 r
    · obtain ⟨hr,he,_⟩ := odd_only (by norm_num) hp hz
      exact h hr he (large_bound hp hl) v ν hν hν' hp (active_avoid hs hl) hl hz hb
    have hn := le_of_not_gt (show ¬ (582885/1000000:ℝ) <
      0 + acc v (List.finRange (r+1)) r + 5/2*term v (List.finRange (r+1)) r from hz)
    rw [term_fin (Nat.lt_succ_self r)] at hn
    rw [fin_last r]
    exact hb.step hn

theorem elastic_cut {v : Fin (r+1) → ℝ} {H : ℝ}
    (h : Elastic (cut v) (List.finRange r) 0 ν H) :
    Elastic v ((List.finRange (r+1)).take r) 0 ν H := by
  rw [take_succ_fin]
  obtain ⟨q,w,t,u,hp,hq,hc,he⟩ := h
  refine ⟨q.map Fin.castSucc,w.map Fin.castSucc,t.map Fin.castSucc,u.map Fin.castSucc,
    by simpa only [List.map_append] using hp.map (Fin.castSucc (n:=r)),?_,?_,?_⟩
  · rw [mass_push]
    exact hq
  · rw [mass_push,mass_push]
    exact hc
  simp only [mass_push]
  exact he

theorem Tough.elastic (h : Tough T) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    {v : Fin r → ℝ} (hp : Bins.Profile (5824/10000+1/100000) v (List.finRange r))
    (hs : safe (α := fun i => (T i).n) (active T) v) :
    Elastic v (List.finRange r) 0 ν (5824/10000+1/100000) := by
  induction r with
  | zero =>
    exact (h.ordinary hν hν' hp hs (fun j => Fin.elim0 j)).elastic _
  | succ r ih =>
    by_cases hl : Large v
    · exact (h.ordinary hν hν' hp hs hl).elastic _
    have ht : v (Fin.last r) ≤ 244/100000 := by
      by_contra! hn
      apply hl
      intro j
      have hg := hp.mono (show j.val ≤ r from Nat.le_of_lt_succ j.isLt)
      rw [term_fin j.isLt,term_fin (Nat.lt_succ_self r)] at hg
      exact hn.trans_le hg
    have hq := hp.square r
    rw [term_fin (Nat.lt_succ_self r)] at hq
    have hb := elastic_cut (ih (cut_profile hp) (cut_safe hs))
    rw [fin_last r]
    exact hb.step (by rw [zero_add]; exact hq) (by norm_num)
      (by linarith only [ht]) (by linarith only [ht])

theorem Tough.geometry (h : Tough T) :
    Bins.SafeGeometry (5824/10000) Bins.wideGate
      (safe (trim (α := fun i => (T i).n) (5824/10000) (active T))) := by
  intro n v ν hν hν' hp hs _
  exact flexible_wide (profile_nonneg hp) hν' ((profile_total hp).trans (by norm_num))
    ((h.elastic hν hν' hp (safe_trim hs hp)).flexible (by rw [zero_add]; exact profile_total hp))

theorem Tough.pack (h : Tough T)
    {v : Fin n → ℝ} {x : Scale} (hn : 0 < n)
    (hp : Bins.Profile (5824/10000+1/100000) v (List.finRange n))
    (he : Earlier (α := fun i => (T i).n) (active T) v) (hl : Large v)
    (hb : Bundle v x.b ∨ Explicit v x.b) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Bins.Packed Bins.wideGate (Fin.snoc (α := fun _ => ℝ) v x.b) (List.finRange (n+1)) ν := by
  rcases hb with hb | hb
  · cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ hn)
    | succ n =>
      apply bundle_pack (by norm_num) hp hν' hb
      exact cut_packed (h.ordinary hν hν' (cut_profile hp) (earlier_cut.mp he)
        (fun j => hl j.castSucc))
  exact explicit_wide (profile_nonneg hp) hν hν' hb

theorem Tough.price (h : Tough T) (i : ι) :
    Low (T i).scale ∨ Pack Bins.wideGate (T i).scale
      (trim (α := fun i => (T i).n) (5824/10000) (active T) i) := by
  rcases (T i).price with hl | hp
  · exact Or.inl hl
  right
  intro v hv ν hν hν' _
  exact h.pack (T i).odd.pos hv.2.1 hv.2.2 hv.1.2 (hp v hv.1.1) hν hν'

theorem assemble_tough [Fintype ι] (hgrh : DirichletGRH) (T : ι → Band)
    (hg : Tough T) (hc : (∑ i, (T i).cost) ≤ 144016/10000000) : SiftedLower := by
  have hf (i) : Fit (row (active T i)) (T i).scale (T i).cap := by
    apply (T i).fit.subset
    rintro k s ⟨x,hx,hs,ha⟩
    exact ⟨x,hx,hs,ha.1⟩
  have hv (i) : Valid (5824/10000) (active T i) (T i).scale (T i).credit :=
    ⟨(T i).valid.1,fun h v ha => (T i).valid.2 h v ha.1⟩
  exact WangS2.Save.finish (by norm_num) (by norm_num) ((add_le_add le_rfl hc).trans margin_5824)
    hg.geometry (fun i => (T i).odd) (Bins.uniform hgrh WangS7.hybrid_square WangS7.hybrid_stable)
    (WangS2.Save.paid (by norm_num) (by norm_num) (fun i => (T i).odd)
      hf hg.price hv (WangS7.hybrid_lower hgrh))

theorem assemble_tough_tail [Fintype ι] (hgrh : DirichletGRH) (T : ι → Band)
    (hg : Tough (Joined T)) (hc : (∑ i, (T i).cost) ≤ 53746/10000000) :
    SiftedLower := by
  apply assemble_tough hgrh (Joined T) hg
  rw [Fintype.sum_sum_type]
  exact (add_le_add short_cost hc).trans (by norm_num)

end WangS2.Regions
end

end

section

/-! Interface for the common long-initial segment bound. Only the exceptional
odd lengths remain. P is the sum of the tags, x the last tag, and R
the unused level. κ/R is the main-term credit available before rounding. -/
noncomputable section
namespace WangS2.Tail
open Finset Filter WangSieve
open WangS2.Regions (Large)
open scoped Classical

def D : ℝ := 58241/100000
def R (P : ℝ) : ℝ := D - P
def B (r x : ℝ) : ℝ :=
  min r (min (9473/10000*r+38/100000)
    (min (3/2*r-3/4*x+61/100000) (6*(r-x)+244/100000)))
def J (κ r x : ℝ) : ℝ := 4/B r x - (κ-2/10000)/r

def last {n : ℕ} (v : Fin n → ℝ) := WangS1.Split.term v (List.finRange n) (n-1)
def total {n : ℕ} (v : Fin n → ℝ) := ∑ i, v i

def Hard {n : ℕ} (v : Fin n → ℝ) : Prop :=
  Bins.Profile D v (List.finRange n) ∧ Large v ∧ 582885/1000000 < total v + 3/2*last v

def tags {n : ℕ} (k : ℕ) (p : Fin n → ℕ) : Fin n → ℝ := fun i => Bins.bin k (p i)

def tuples (n k N : ℕ) (η : ℝ) :=
  (Fintype.piFinset fun _ : Fin n => Q η N).filter fun p =>
    StrictAnti p ∧ Hard (tags k p)

def cost (κ : ℝ) (n k N : ℕ) (η : ℝ) :=
  ∑ p ∈ tuples n k N η,
    J κ (R (total (tags k p))) (last (tags k p)) * ∏ j, phiWeight (p j)

def lengths := (Icc 7 237).filter Odd

def Prices (κ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
    ∀ η : ℝ, 0 < η → (∑ n ∈ lengths, cost κ n k N η) ≤ 53746/10000000 + δ

end WangS2.Tail
end

end

section

/-! Finer logarithmic slack on the auxiliary upper sieve. Adapted
from Wang S4 split.Budget and pack4.Data, Apache-2.0. -/
noncomputable section
namespace WangS2.Tail
open Finset WangSieve Dyadic2k.RI
open WangS1.Split
open WangS1 (bin)
open WangS3.Geometry
open WangS4.Pack (UpperData)
open scoped Classical

abbrev gap : ℝ := 1/1000000000000

variable {r k D : ℕ} {j x : Fin r → ℕ} {A : ℝ} {P : Finset ℕ}

theorem fine_log {δ : ℝ} (hk : (r+2)*1000000000000 ≤ k) (hp : ∀ j, 0 < x j)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^δ)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ δ + 1/1000000000000 := by
  have hk0 : 0 < k := by omega
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k : ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ (1/1000000000000:ℝ) * Real.log (2^k:ℝ) := by
    have h₀ := (Nat.mul_le_mul_right 1000000000000 (Nat.add_le_add_right hc 2)).trans hk
    have h' : ((I.card:ℝ)+2)*1000000000000 ≤ (k:ℝ) := by exact_mod_cast h₀
    rw [Real.log_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) h2.le
  have hprod : 0 < (∏ i∈I,x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0 : ℝ) < (((∏ i∈I,x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'),Real.log_pow,Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum (fun i (_ : i ∈ I) => bin_log hk0 (hp i))
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h,hh,hδ,bin_log hk0 (hp j)]

theorem fine_data (hk : (r+2)*1000000000000 ≤ k) (hp : ∀ t, 0 < x t)
    (hA : 0 ≤ A) (hD : (D:ℝ) ≤ (2^k:ℝ)^A) (h : tupleRosserCut D true x) :
    UpperData (A+1/1000000000000) (fun t => bin k (x t)) (List.finRange r) := by
  have hpos (a : ℕ) : 0 ≤ term (fun t => bin k (x t)) (List.finRange r) a := by
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_nonneg _ _
    rw [term_out (le_of_not_gt ha)]
  refine UpperData.of_cube (by linarith) hpos ?_ ?_ ?_
  · intro a
    by_cases ha : a < r
    · rw [term_fin ha]; exact bin_le _ _
    rw [term_out (le_of_not_gt ha)]; norm_num
  · intro a b hab
    by_cases hb : b < r
    · rw [term_fin hb,term_fin (hab.trans_lt hb)]
      exact WangS1.Split.bin_mono _ (h.1.antitone hab)
    rw [term_out (le_of_not_gt hb)]
    exact hpos a
  intro a ha he
  let t : Fin r := ⟨a,ha⟩
  have ht := h.2.2 t (by simpa [t,Nat.even_add_one])
  have hs : Iic t = initial r (a+1) := by
    ext u
    rw [mem_Iic,mem_initial]
    exact (Nat.lt_succ_iff (m := u.val) (n := a)).symm
  rw [hs] at ht
  have hh := fine_log hk hp hD _ _ ht
  rw [← acc_fin (show a+1 ≤ r by omega),acc_succ,term_fin ha] at hh
  rw [term_fin ha]
  change acc _ _ _ + 3 * bin k (x t) ≤ _
  linarith

theorem fine_box (hk : (r+2)*1000000000000 ≤ k) (hP : ∀ p ∈ P, p.Prime)
    (hA : 0 ≤ A) (hD : (D:ℝ) ≤ (2^k:ℝ)^A)
    (hj : j ∈ boxProfiles P (2^k) r D true) :
    UpperData (A+1/1000000000000) (fun t => tagWeight k (j t)) (List.finRange r) := by
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  rw [← WangS4.Pack.weight_eq hx]
  exact fine_data hk (fun t => (hP _ (mem_filter.mp (Fintype.mem_piFinset.mp hx t)).1).pos)
    hA hD ht

theorem map_upper {α β : Type*} {xs : List α} {v : α → ℝ} {u : β → ℝ}
    {f : α → β} (he : u ∘ f = v) (hp : UpperData A v xs) :
    UpperData A u (xs.map f) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [WangS4.Pack.term_map he]; exact hp.pos
  · simp only [WangS4.Pack.term_map he]; exact hp.cap
  · intro a b hab
    rw [WangS4.Pack.term_map he,WangS4.Pack.term_map he]
    exact hp.mono hab
  · intro i hi
    rw [WangS4.Pack.term_map he,acc,← List.map_take,mass,List.map_map,he]
    exact hp.cube i hi
  simpa [mass,he] using hp.total

theorem map_elastic {α β : Type*} {xs : List α} {v : α → ℝ} {u : β → ℝ}
    {f : α → β} {ν H : ℝ} (he : u ∘ f = v) (hp : Elastic v xs 0 ν H) :
    Elastic u (xs.map f) 0 ν H := by
  obtain ⟨q,w,t,z,hp,hq,hc,hg⟩ := hp
  exact ⟨q.map f,w.map f,t.map f,z.map f,by simpa only [List.map_append] using hp.map f,
    by simpa [mass,he] using hq,by simpa [mass,he] using hc,
    by simpa [mass,he] using hg⟩

def Attach {n : ℕ} (v : Fin n → ℝ) (b : ℝ) (ν : ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ b+gap ≤ 15/100 ∧
  total v + (b+gap) ≤ 58249/100000 ∧
  3*(total v + (b+gap)) + (b+gap)/6 ≤ 174845/100000 ∧
  Elastic v (List.finRange n) 0 ν (total v+(b+gap))

theorem attach {n t : ℕ} {v : Fin n → ℝ} {u : Fin t → ℝ} {b ν : ℝ}
    (hv : Attach v b ν) (hu : UpperData (b+gap) u (List.finRange t)) (hν : ν ≤ 1/2) :
    Bins.Packed Bins.wideGate (Sum.elim v u)
      (((List.finRange n).map (Sum.inl : Fin n → Fin n ⊕ Fin t)) ++
        ((List.finRange t).map Sum.inr)) ν := by
  let V := Sum.elim v u
  let xs := (List.finRange n).map (Sum.inl : Fin n → Fin n ⊕ Fin t)
  let ys := (List.finRange t).map (Sum.inr : Fin t → Fin n ⊕ Fin t)
  obtain ⟨hn,hb,ht,hc,he⟩ := hv
  have h₁ : Elastic V xs 0 ν (total v + (b+gap)) := map_elastic rfl he
  have h₂ : UpperData (b+gap) V ys := map_upper rfl hu
  have h₃ : mass V xs = total v := by
    unfold xs
    rw [WangS2.Repair.mass_push]
    exact WangS2.Repair.row_mass v
  have hpos (i : Fin n ⊕ Fin t) : 0 ≤ V i := by
    rcases i with i|j
    · exact hn i
    have h := hu.pos j.val
    rw [term_fin j.isLt] at h
    exact h
  have hmax : ∀ i ∈ ys, V i ≤ 5/100 := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := List.getElem_of_mem hi
    have hm := h₂.mono (Nat.zero_le l)
    rw [term_eq hl] at hm
    have h₀ := h₂.cube 0 (by decide)
    rw [acc_zero] at h₀
    apply hm.trans
    rw [zero_add] at h₀
    apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<3)
    exact (h₀.trans hb).trans (by norm_num)
  refine WangS2.Repair.flexible_wide hpos hν ?_
    (h₁.attach h₂ (by linarith only [ht]) (by rw [h₃,zero_add]) hmax hc)
  rw [mass_append,h₃]
  exact (add_le_add le_rfl h₂.total).trans ht

end WangS2.Tail
end

end

section

/-! Elastic placement of a failing terminal prime. The two inequalities
for H are what determines the last two affine pieces of B. Adapted
from bgeo.Elastic and bgeo.Repair (Wang S3, Apache-2.0). -/
noncomputable section
namespace WangS2.Tail
open WangS1.Split WangS3.Geometry
open WangS2.Repair (profile_nonneg row_mass fin_last)

variable {α : Type*} {v : α → ℝ} {xs : List α} {x : α} {P b ν : ℝ}

theorem insert_elastic {q w t u : List α}
    (hp : (xs ++ [x]).Perm (q ++ (w ++ (t ++ u))))
    (hq : 0 + mass v q ≤ ν - 135/1000000)
    (hc : mass v w + mass v t/2 ≤ max 0 (49997/100000 - ν))
    (hr : ν + (mass v w + mass v t + mass v u) ≤ P+v x+135/1000000)
    (he : mass v u + mass v t/2 ≤ P - 499835/1000000 + 3/2*v x)
    (hs : P+v x ≤ D) (hx : v x ≤ 7281/100000)
    (hb : b ≤ B (R P) (v x)) :
    Elastic v (xs ++ [x]) 0 ν (P+b) := by
  simp only [B,le_min_iff,R,D] at hb
  unfold D at hs
  exact ⟨q,w,t,u,hp,hq,hc,Or.inr ⟨by linarith only [hs,hr],by linarith only [hs,he,hx],
    by linarith only [he,hb.2.2.1],by linarith only [he,hr,hb.2.2.2]⟩⟩

theorem repair_elastic (hp : Packed v xs 0 ν)
    (hP : P = mass v xs + v x)
    (hs : P+v x ≤ D) (hx : v x ≤ 7281/100000)
    (hb : b ≤ B (R P) (v x)) :
    Elastic v (xs ++ [x]) 0 ν (P+b) := by
  by_cases h : Packed v (xs ++ [x]) 0 ν
  · exact h.elastic _
  obtain ⟨q,w,t,u,hp,hq,hg,hc⟩ := hp
  have hsum : mass v xs = mass v q + (mass v w + (mass v t + mass v u)) := by
    have he : mass v xs = mass v (q ++ (w ++ (t ++ u))) := (hp.map v).sum_eq
    simpa only [mass_append] using he
  have hp' : (xs ++ [x]).Perm (x :: (q ++ (w ++ (t ++ u)))) :=
    List.perm_append_comm.trans (hp.append_left [x])
  have hbL := le_max_right 0 (49997/100000 - ν)
  have hA : ν - 135/1000000 < 0 + mass v q + v x := by
    by_contra! hh
    exact h ⟨x::q,w,t,u,hp',by rw [mass_cons]; linarith only [hh],hg,hc⟩
  have hC : max 0 (49997/100000 - ν) < mass v w + mass v t/2 + v x := by
    by_contra! hh
    exact h ⟨q,x::w,t,u,hp'.trans List.perm_middle.symm,hq,hg,
      by rw [mass_cons]; linarith only [hh]⟩
  by_cases hT : mass v w + mass v t/2 + v x/2 ≤ max 0 (49997/100000 - ν)
  · have ht : (xs ++ [x]).Perm (q ++ (w ++ ((x::t) ++ u))) := by
      apply hp'.trans
      simpa only [List.append_assoc,List.cons_append] using
        (List.perm_middle (a:=x) (l₁:=q++w) (l₂:=t++u)).symm
    refine insert_elastic ht hq ?_ ?_ ?_ hs hx hb
    · rw [mass_cons]
      linarith only [hT]
    · rw [mass_cons]
      linarith only [hP,hsum,hA]
    rw [mass_cons]
    linarith only [hP,hsum,hC,hbL,hA]
  have ht : (xs ++ [x]).Perm (q ++ (w ++ (t ++ (x::u)))) := by
    apply hp'.trans
    simpa only [List.append_assoc] using
      (List.perm_middle (a:=x) (l₁:=q++w++t) (l₂:=u)).symm
  refine insert_elastic ht hq hc ?_ ?_ hs hx hb
  · rw [mass_cons]
    linarith only [hP,hsum,hA]
  rw [mass_cons]
  linarith only [hP,hsum,hT,hbL,hA]

variable {r : ℕ} {w : Fin (r+1) → ℝ}

theorem last_eq (w : Fin (r+1) → ℝ) : last w = w (Fin.last r) := by
  rw [last,Nat.add_sub_cancel,term_fin (Nat.lt_succ_self r)]
  rfl

theorem total_eq (w : Fin (r+1) → ℝ) :
    total w = acc w (List.finRange (r+1)) r + w (Fin.last r) := by
  unfold total
  rw [← row_mass]
  calc
    _ = acc w (List.finRange (r+1)) (r+1) := by rw [acc,List.take_of_length_le (by simp)]
    _ = _ := by rw [acc_succ,term_fin (Nat.lt_succ_self r)]; rfl

theorem hard_gap (hw : Hard w) : total w + last w ≤ D := by
  have h := hw.1.square r
  rw [term_fin (Nat.lt_succ_self r)] at h
  rw [last_eq,total_eq]
  change _ + 2*w (Fin.last r) ≤ D at h
  linarith only [h]

theorem hard_min (hw : Hard w) (j : Fin (r+1)) : last w ≤ w j := by
  have h := hw.1.mono (Nat.le_of_lt_succ j.isLt)
  rw [term_fin j.isLt] at h
  exact h

theorem hard_max (hr : 7 ≤ r+1) (hw : Hard w) : last w ≤ 7281/100000 := by
  have hs : ((r:ℝ)+1) * last w ≤ total w := by
    simpa [total] using Finset.sum_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin (r+1)))) => hard_min hw j)
  have hp : 0 ≤ last w := hw.1.pos _
  have hr' : (7:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hr
  have h := hard_gap hw
  unfold D at h
  linarith only [hs,h,mul_le_mul_of_nonneg_right hr' hp]

theorem hard_attach (hr : 7 ≤ r+1) (hw : Hard w)
    (hb : b+gap ≤ B (R (total w)) (last w))
    (hp : Packed w ((List.finRange (r+1)).take r) 0 ν) :
    Attach w b ν := by
  have hx := hard_max hr hw
  have hs := hard_gap hw
  have he := hw.2.2
  have hP : total w ≤ 58241/100000 := by
    unfold D at hs
    have h₀ : 0 ≤ last w := hw.1.pos _
    linarith only [h₀,hs]
  have hb' := hb
  simp only [B,le_min_iff,R,D] at hb'
  refine ⟨profile_nonneg hw.1,by linarith only [hx,he,hb'.1],by linarith only [hb'.1],
    by linarith only [hb'.2.1,hP],?_⟩
  rw [last_eq] at hx hs hb
  have h := repair_elastic hp (total_eq w) hs hx hb
  rwa [← fin_last r] at h

end WangS2.Tail
end

end

section

/-! Tensor the marked Fourier expansion with the auxiliary sieve
expansion. This is the S2 form of Wang S4 pack4.Joined, Apache-2.0. -/
noncomputable section
namespace WangS2.Tail
open Finset Dyadic2k.RI WangSieve Goldbach.Dyadic2k.HighModulus
open WangS4.Pack (Rows Series Bounded Length combine combine_sum expansion_nonneg
  Frame liftSeed plain_rank series_of_boxes combine_ranks)
open WangS2.Bins (Expansion Realizes wideGate)
open WangS7 (hybridShape)

variable {k J r t : ℕ} {b ν : ℝ} {s : ArithmeticFunction ℂ}
  {v : Fin r → ℝ} {u : Fin t → ℝ}
  {g : Fin r → ArithmeticFunction ℂ} {h : Fin t → ArithmeticFunction ℂ}

theorem joint_packet (hr : Realizes hybridShape wideGate k)
    (hg : Rows k v g) (hh : Rows k u h)
    (hv : Attach v b ν) (hu : WangS4.Pack.UpperData (b+gap) u (List.finRange t))
    (hs : Bounded 1 s) (hl : Length k (1/100000) s)
    (hν' : ν ≤ 1/2) (hJ : 4*(r+t+2)+3 ≤ J) (z : ℂ) :
    Expansion hybridShape k J ν (fun n => (z * (s * ((∏ a, g a) * ∏ b, h b)) n).re)
      (16*‖z‖) := by
  let xs := (List.finRange r).map (Sum.inl : Fin r → Fin r ⊕ Fin t)
  let ys := (List.finRange t).map (Sum.inr : Fin t → Fin r ⊕ Fin t)
  let V := Sum.elim v u
  let G := Sum.elim g h
  have hG : Rows k V G := by
    constructor
    · rintro (a|b)
      · exact hg.bounded a
      exact hh.bounded b
    · rintro (a|b)
      · exact hg.size a
      exact hh.size b
    rintro (a|b)
    · exact hg.rough a
    exact hh.rough b
  have hw := Bins.allocated (J := J) hr hG hs hl (fun _ => attach hv hu hν')
    (by simpa [xs,ys] using hJ) z
  have he : ((xs++ys).map G).prod = (∏ a, g a) * ∏ b, h b := by
    simp only [xs,ys,List.map_append,List.prod_append,List.map_map,Fin.prod_univ_def]
    rfl
  rwa [he] at hw

theorem joint_series {a c : ℕ → ℂ} (hr : Realizes hybridShape wideGate k)
    (ha : Series k r (fun v => Attach v b ν) a)
    (hb : Series k t (fun u => WangS4.Pack.UpperData (b+gap) u (List.finRange t)) c)
    (hs : Bounded 1 s) (hl : Length k (1/100000) s)
    (hν' : ν ≤ 1/2) (hJ : 4*(r+t+2)+3 ≤ J) :
    Expansion hybridShape k J ν (combine s a c)
      (16 * rosserExpansionCost (2^k) r * rosserExpansionCost (2^k) t) := by
  obtain ⟨ι,hι,w,v,g,hw,hg,he⟩ := ha
  obtain ⟨κ,hκ,z,u,h,hz,hh,hd⟩ := hb
  have hp (c : ι × κ) := joint_packet hr (hg c.1).1 (hh c.2).1 (hg c.1).2 (hh c.2).2
    hs hl hν' hJ (w c.1 * z c.2)
  apply (Expansion.sum _ _ hp).transfer
  · rw [Fintype.sum_prod_type,mul_assoc]
    simp_rw [norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hw hz (by positivity) (expansion_nonneg k r))
      (by norm_num)
  intro n _
  exact combine_sum (s := s) (f := fun j => ∏ b, g j b) (g := fun l => ∏ b, h l b) he hd n


variable {E R : ℕ} {η : ℝ} {P : Finset ℕ}

theorem aux_expansion (f : Frame k E P) (hr : Realizes hybridShape wideGate k)
    (hb : 0 ≤ b) (hD : (E:ℝ) ≤ (2^k:ℝ)^b)
    (hk : (R+2)*1000000000000 ≤ k) (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R)
    (hp : ∀ p ∈ P, ((2^k:ℕ):ℝ)^η ≤ p) (hrp : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : 4*(r+R+2)+3 ≤ J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 1 (liftSeed s))
    (hl : Length k (1/100000) (liftSeed s)) (hν' : ν ≤ 1/2)
    (M : ArithmeticFunction ℝ)
    (ha : Series k r (fun v => Attach v b ν) (fun n => (M n : ℂ))) :
    Expansion hybridShape k J ν (↑(s * (M * rosserArithmeticWeight P E true)) : ℕ → ℝ)
      (∑ t : Fin (R+1), 16 * rosserExpansionCost (2^k) r *
        rosserExpansionCost (2^k) t.val) := by
  let u (t : Fin (R+1)) (n : ℕ) :=
    ∑ j ∈ boxProfiles P (2^k) t.val E true, rosserBoxCount P j E true n
  have hk' : 0 < k := by omega
  have hh (t : Fin (R+1)) :
      Series k t.val (fun v => WangS4.Pack.UpperData (b+gap) v (List.finRange _)) (u t) := by
    refine series_of_boxes f hk' f.level₂ f.level_cap hrp (Subset.refl _) ?_
    have hk'' : (t.val + 2)*1000000000000 ≤ k :=
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_of_lt_succ t.isLt) _)).trans hk
    exact fun _ hj => fine_box hk'' f.prime hb hD hj
  let c (t : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^t.val * combine (liftSeed s) (fun i => (M i : ℂ)) (u t) n
  have he (t : Fin (R+1)) : Expansion hybridShape k J ν (c t)
      (16 * rosserExpansionCost (2^k) r * rosserExpansionCost (2^k) t.val) :=
    (joint_series hr ha (hh t) hs hl hν' (show 4*(r+t.val+2)+3 ≤ J by omega)).scale _
      (by simp [abs_pow])
  apply (Expansion.sum c _ he).transfer le_rfl
  intro n _
  exact combine_ranks (M := M) (U := rosserArithmeticWeight P E true)
    (a := fun i => (M i : ℂ)) (b := u) s (fun _ => rfl)
    (fun _ => rfl) (plain_rank f hη hR hp) n

end WangS2.Tail
end

end

section

/-! A fixed finite grid for the variable level and the parity credit.
The number of cells is irrelevant: their sieve errors can be made
arbitrarily small once the mesh has been chosen. -/
noncomputable section
namespace WangS2.Tail
open Finset Filter WangSieve WangS2.Repair
open WangS2.Save (Credit Valid)
open scoped Classical

abbrev bonus : ℝ := 399/100
abbrev Coord := Fin (1000000000000+1)
def left (i : Coord) := (i.val:ℝ) * gap
abbrev Cell := {p : Coord × Coord //
    24/10000 ≤ left p.2 ∧ left p.2 ≤ left p.1+gap ∧ left p.1+gap ≤ 12/100}

namespace Cell

def top (c : Cell) := left c.val.1+gap
def cut (c : Cell) := left c.val.2

theorem bounds (c : Cell) : 24/10000 ≤ c.cut ∧ c.cut ≤ c.top ∧ c.top ≤ 12/100 :=
  c.property

theorem major (c : Cell) : 24/10000 ≤ c.top ∧ c.top ≤ 12/100 :=
  ⟨c.bounds.1.trans c.bounds.2.1,c.bounds.2.2⟩

def scale (c : Cell) : Scale where
  t := D - c.cut
  u := (c.cut - 2*gap)/3
  b := c.cut-gap
  ht := by unfold D; linarith only [c.bounds.2.1,c.bounds.2.2]
  hu := by linarith only [c.bounds.1]
  hz := by unfold z; linarith only [c.bounds.2.1,c.bounds.2.2]
  hg := by linarith
  fit := by unfold D WangS7.limit; linarith

theorem scale_u (c : Cell) : c.scale.u ≤ 9/100 := by
  change (c.cut - 2*gap)/3 ≤ _
  linarith only [c.bounds.2.1,c.bounds.2.2]

theorem scale_b (c : Cell) : c.scale.b ≤ 1 := by
  change c.cut-gap ≤ _
  unfold gap
  linarith only [c.bounds.2.1,c.bounds.2.2]

def gain (c : Cell) := bonus / c.top
def net (c : Cell) := 4/(3*c.scale.u) - c.gain

theorem net_large (c : Cell) : 1/100 ≤ c.net := by
  have ht : 0 < c.top := by linarith only [c.major.1]
  have hu := c.scale.hu
  have hh : 3*c.scale.u ≤ c.top := by
    change 3*((c.cut - 2*gap)/3) ≤ _
    linarith only [c.bounds.2.1]
  have hj := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4)
    (show 0 < 3*c.scale.u from by positivity) hh
  refine le_trans ?_ (sub_le_sub hj (le_refl c.gain))
  unfold gain
  rw [← sub_div,le_div_iff₀ ht]
  linarith only [c.major.2]

theorem gain_le (c : Cell) : c.gain ≤ 4/(3*c.scale.u) :=
  sub_nonneg.mp ((by norm_num : (0:ℝ) ≤ 1/100).trans c.net_large)

def reserve (c : Cell) : Credit where
  c := c.top/3
  g := 1
  hc := by linarith only [c.major.1]
  hc' := by unfold z; linarith only [c.major.2]
  hg := zero_le_one
  hgc := by linarith only [c.major.2]

def area (c : Cell) {n : ℕ} (v : Fin n → ℝ) : Prop :=
  Hard v ∧ R (total v) ≤ c.top ∧ c.top ≤ R (total v)+gap ∧
    c.cut ≤ B (R (total v)) (last v) ∧ B (R (total v)) (last v) ≤ c.cut+gap

variable {c : Cell} {n : ℕ} {v : Fin n → ℝ}

theorem support (h : c.area v) :
    total v ≤ c.scale.t ∧ ∀ i, c.top/3 + 1/1000000 ≤ v i := by
  have hh : c.cut ≤ R (total v) :=
    h.2.2.2.1.trans (min_le_left _ _)
  refine ⟨?_,?_⟩
  · change total v ≤ D - c.cut
    unfold R at hh
    linarith only [hh]
  intro i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have ht := h.2.2.1
    unfold R D at ht
    linarith only [ht,h.1.2.2,h.1.2.1 i,hard_min h.1 i]

theorem legal (h : c.area v) (i) : c.scale.u + 1/1000000 ≤ v i := by
  refine le_trans ?_ ((support h).2 i)
  change (c.cut - 2*gap)/3 + _ ≤ _
  linarith only [c.bounds.2.1]

theorem valid (c : Cell) (n : ℕ) :
    Valid (5824/10000) (@area c n) c.scale c.reserve := by
  refine ⟨?_,fun _ v hv => ⟨?_,?_⟩⟩
  · change (1:ℝ) ≤ _
    rw [le_div_iff₀ (mul_pos (by norm_num) c.scale.hu)]
    linarith only [c.scale_u]
  · change (5824/10000:ℝ)+1/10000000 ≤ total v + 3*(c.top/3)
    have h := hv.2.1
    unfold R D at h
    linarith only [h]
  intro i
  change c.top/3 + 1/10000000 ≤ _
  linarith only [(support hv).2 i]

end Cell

theorem locate {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1) :
    ∃ i : Coord, left i ≤ x ∧ x ≤ left i + gap := by
  have hg : 0 < gap := by norm_num
  have hl : ⌊x/gap⌋₊ ≤ 1000000000000 := Nat.floor_le_of_le (by
    rw [div_le_iff₀ hg]
    push_cast
    unfold gap
    linarith only [hh])
  refine ⟨⟨⌊x/gap⌋₊,Nat.lt_succ_of_le hl⟩,?_,?_⟩
  · exact (le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg hx hg.le))
  have ha := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one (x/gap))
  rw [add_mul,one_mul] at ha
  exact ha.le

theorem cover {n : ℕ} {v : Fin n → ℝ} (hn : 7 ≤ n) (h : Hard v) : ∃ c : Cell, c.area v := by
  cases n with
  | zero => omega
  | succ n =>
    have h₁ : last v ≤ R (total v) := by unfold R; linarith only [hard_gap h]
    have h₂ : R (total v) ≤ 11/100 := by
      unfold R D
      linarith only [h.2.2,hard_max hn h]
    have h₃ : 244/100000 < last v := by rw [last_eq]; exact h.2.1 _
    have h₄ : 244/100000 ≤ B (R (total v)) (last v) := by
      simp only [B,le_min_iff]
      refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h₁,h₃]
    have h₅ : B (R (total v)) (last v) ≤ R (total v) := min_le_left _ _
    obtain ⟨i,hi,hi'⟩ := locate (show 0 ≤ R (total v) by linarith only [h₁,h₃])
      (by linarith only [h₂])
    obtain ⟨j,hj,hj'⟩ := locate (show 0 ≤ B (R (total v)) (last v) by linarith only [h₄])
      (by linarith only [h₂,h₅])
    have hh : 24/10000 ≤ left j ∧ left j ≤ left i+gap ∧ left i+gap ≤ 12/100 :=
      ⟨by unfold gap at hj'; linarith only [hj',h₄],hj.trans (h₅.trans hi'),by unfold gap; linarith only [hi,h₂]⟩
    exact ⟨⟨(i,j),hh⟩,h,hi',add_le_add hi le_rfl,hj,hj'⟩

end WangS2.Tail
end

end

section

/-! Auxiliary upper-sieve rows whose prime factors are allocated separately. -/
noncomputable section
namespace WangS2.Tail
open Finset Filter WangSieve Dyadic2k.RI WangS2.Repair
open WangS4.Pack (expansion_nonneg block_half rough_cut Series Frame lift_bound)
open Goldbach.Dyadic2k.HighModulus
open WangS7 (hybridShape)
open WangS2.Save (Dynamic live)

variable {X : Scale} {k N n R' J L : ℕ} {η d : ℝ}

theorem aux_frame (hu : N ≤ 2^k) (h2 : 2 ≤ N)
    (hu' : X.u ≤ 9/100) (hb : X.b ≤ 1) (hD : 2 ≤ level X.b N) :
    Frame k (level X.b N) (band η X.u N) := by
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs {a : ℝ} (ha : a ≤ 1) : (N:ℝ)^a ≤ N :=
    (Real.rpow_le_rpow_of_exponent_le h1 ha).trans_eq (Real.rpow_one _)
  have hdn : level X.b N ≤ N := Nat.floor_le_of_le (hs hb)
  refine ⟨hD,hdn.trans hu,fun p h => (band_info h).1,fun p h => (band_info h).2,?_,?_⟩
  · exact fun p h => (band_mem.mp h).2.2.2.2.trans
      ((Real.rpow_le_rpow_of_exponent_le h1 hu').trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  intro p hp
  exact (Nat.cast_le (α := ℝ) |>.mp
    ((band_mem.mp hp).2.2.2.2.trans (hs (by linarith)))).trans hu

set_option maxHeartbeats 600000 in
theorem aux_cost (h : Bins.fee n k ≤ (1+(k:ℝ))^J)
    (h' : Bins.fee R' k ≤ (1+(k:ℝ))^L) :
    (∑ t : Fin (R'+1), 16 * rosserExpansionCost (2^k) n *
        rosserExpansionCost (2^k) t.val) ≤ (1+(k:ℝ))^(J+L) := by
  have h₁ : 16 * rosserExpansionCost (2^k) n ≤ Bins.fee n k := by
    have hh := single_le_sum (f := fun i : Fin (n+1) => 16 * rosserExpansionCost (2^k) i.val)
      (fun i _ => mul_nonneg (by norm_num) (expansion_nonneg k i.val)) (mem_univ (Fin.last n))
    exact hh
  have h₂ : (∑ t : Fin (R'+1), rosserExpansionCost (2^k) t.val) ≤ Bins.fee R' k := by
    unfold Bins.fee
    apply sum_le_sum
    intro t _
    exact le_mul_of_one_le_left (expansion_nonneg k _) (by norm_num)
  rw [← mul_sum,pow_add]
  exact mul_le_mul (h₁.trans h) (h₂.trans h') (sum_nonneg fun _ _ => expansion_nonneg k _)
    (by positivity)

def Eligible {n : ℕ} (A : (Fin n → ℝ) → Prop) (X : Scale) : Prop :=
  ∀ v, A v → ∀ ν : ℝ, 333/1000 ≤ ν → ν ≤ 1/2 → Attach v X.b ν

set_option maxHeartbeats 900000 in
theorem dynamic_aux {A : (Fin n → ℝ) → Prop} (hd : z < d) (hu₁ : d ≤ 1)
    (hu' : X.u ≤ 9/100) (hb : X.b ≤ 1) (hg : Eligible A X) :
    Dynamic d hybridShape (row A) X := by
  intro η hη _ _
  let R' := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hc⟩ := Bins.fee_le n
  obtain ⟨L,hL,hl⟩ := Bins.fee_le R'
  refine ⟨J+L,?_⟩
  filter_upwards [eventually_on_block (eventual_cut hd),Bins.eventual_wide,hc,hl,
    rough_cut (half_pos hη),eventually_on_block (eventually_ge_atTop 2),
    eventually_ge_atTop ((R'+2)*1000000000000),eventually_gt_atTop 0,
    eventually_on_block ((floor_power_tendsto X.b_pos).eventually_ge_atTop 2)]
    with k hd' hr hc' hl' hp hn hk' hk hE N _ h₀ hu seed hs ν hν hν'
  have h2 := hn N h₀
  have hN : 1 ≤ N := by omega
  have hgt (p : ℕ) (h₁ : p ∈ Q η N) : ((2^k:ℕ):ℝ)^(η/2) < p :=
    (block_half h2 h₀ hη.le).trans_lt (band_mem.mp h₁).2.2.2.1
  have hrp (p : ℕ) (h₁ : p ∈ Q η N) (h₂ : p ∈ r3Primes (2^k)) : False :=
    (hp.trans_lt (hgt p h₁)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp h₂).1)
  let M := marks (live (level d N) (row A)) k N η
  have ha : Series k n (fun v => Attach v X.b ν) (fun j => (M j : ℂ)) := by
    obtain ⟨ι,hι,w,v,g,hw,hg',he⟩ := Save.marks_series
      (Bins.frame h2 hu hu₁ (hd' N h₀).1) (row_fixed A) (row_tagged A) hk hrp
    exact ⟨ι,hι,w,v,g,hw,fun i => ⟨(hg' i).1,hg _ (hg' i).2 ν hν hν'⟩,he⟩
  have he : (level X.b N:ℝ) ≤ (2^k:ℝ)^X.b := (Nat.floor_le (by positivity)).trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) X.b_pos.le)
  have hsub := short_sub (X := X) (η := η) hN
  obtain ⟨l,c,α,β,hc₁,hα,hβ⟩ := aux_expansion (aux_frame hu h2 hu' hb (hE N h₀))
    hr X.b_pos.le he hk' (half_pos hη) (le_refl R')
    (fun p h => (hgt p (hsub h)).le) (fun p h => hrp p (hsub h))
    (show 4*(n+R'+2)+3 ≤ J+L by omega) seed ((lift_bound hs.bounded).mono (by decide))
    (Bins.seed_length hu hs) hν' M ha
  exact ⟨l,c,α,β,hc₁.trans (aux_cost hc' hl'),hα,hβ⟩

end WangS2.Tail
end

end

section

/-! Rounding remains within the 0.0002/r allowance in the long-row fee. -/
noncomputable section
namespace WangS2.Tail
open scoped Classical
open Finset Filter WangSieve WangS2.Repair

theorem quotient_gap {a x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 4)
    (hx : 2/1000 ≤ x) (hy : 2/1000 ≤ y) (hd : y ≤ x+4*gap) :
    a/x - a/y ≤ 1/100000 := by
  have hx' : 0 < x := by linarith only [hx]
  have hy' : 0 < y := by linarith only [hy]
  have hp := mul_le_mul hx hy (by norm_num) hx'.le
  have ht := mul_le_mul_of_nonneg_left hd ha
  field_simp
  unfold gap at ht
  linarith only [ht,hp,ha']

variable {n k N : ℕ} {η : ℝ} {p : Fin n → ℕ} {c : Cell} {v : Fin n → ℝ}

theorem Cell.net_le (h : c.area v) :
    c.net ≤ J bonus (R (total v)) (last v) := by
  let y := B (R (total v)) (last v)
  let r := R (total v)
  have hB : y ≤ r := min_le_left _ _
  have hb : 2/1000 ≤ y := by
    exact le_trans (by norm_num) (c.bounds.1.trans h.2.2.2.1)
  have hr := hb.trans hB
  have hr' : 0 < r := by linarith only [hr]
  have ht : r ≤ 1 := h.2.1.trans (c.major.2.trans (by norm_num))
  have hu : 2/1000 ≤ 3*c.scale.u := by
    change _ ≤ 3*((c.cut-2*gap)/3)
    unfold gap
    linarith only [c.bounds.1]
  have hu' : y ≤ 3*c.scale.u + 4*gap := by
    refine h.2.2.2.2.trans ?_
    change c.cut + gap ≤ 3*((c.cut-2*gap)/3) + 4*gap
    unfold gap
    linarith
  have hm : c.top ≤ r + 4*gap := h.2.2.1.trans (by unfold gap; linarith)
  have h₁ := quotient_gap (a := 4) (by norm_num) le_rfl hu hb hu'
  have h₂ := quotient_gap (a := bonus) (by norm_num) (by norm_num) hr
    ((by norm_num : (2:ℝ)/1000 ≤ 24/10000).trans c.major.1) hm
  have h₃ : 2/10000 ≤ 2/10000/r := by
    rw [le_div_iff₀ hr']
    linarith only [ht]
  change 4/(3*c.scale.u) - bonus/c.top ≤ 4/y - (bonus-2/10000)/r
  rw [sub_div bonus]
  linarith only [h₁,h₂,h₃]

theorem tuple_nn (hn : 7 ≤ n) (hp : p ∈ tuples n k N η) :
    0 ≤ J bonus (R (total (tags k p))) (last (tags k p)) * ∏ j, phiWeight (p j) := by
  obtain ⟨hQ,_,hh⟩ := mem_filter.mp hp
  obtain ⟨c,hc⟩ := cover hn hh
  have h₁ : 0 ≤ c.net := (by norm_num : (0:ℝ) ≤ 1/100).trans c.net_large
  apply mul_nonneg (h₁.trans (Cell.net_le hc))
  exact prod_nonneg fun i _ => (phiWeight_bounds (band_gt (Fintype.mem_piFinset.mp hQ i)).2).1

theorem cost_nn (hn : n ∈ lengths) : 0 ≤ cost bonus n k N η :=
  sum_nonneg fun _ hp => tuple_nn (mem_Icc.mp (mem_filter.mp hn).1).1 hp

theorem aggregate {ι : Type*} [Fintype ι] (K : ι → Finset (Finset ℕ)) (C : ι → Cell)
    (hn : 7 ≤ n)
    (hm : ∀ i, ∀ s ∈ K i, ∃ p : Fin n → ℕ,
      p ∈ tuples n k N η ∧ s = univ.image p ∧ (C i).area (tags k p))
    (hi : ∀ i j, ∀ s ∈ K i, s ∈ K j → i = j) :
    (∑ i,(C i).net * ∑ s ∈ K i, ∏ q ∈ s, phiWeight q) ≤ cost bonus n k N η := by
  classical
  let U : Finset (Σ _ : ι, Finset ℕ) := univ.sigma K
  let F (p : Fin n → ℕ) :=
    J bonus (R (total (tags k p))) (last (tags k p)) * ∏ j, phiWeight (p j)
  have hl (j) (hj : j ∈ U) : ∃ p : Fin n → ℕ,
      p ∈ tuples n k N η ∧ j.2 = univ.image p ∧ (C j.1).area (tags k p) :=
    hm j.1 j.2 (mem_sigma.mp hj).2
  choose! f hf using hl
  have hinj : Set.InjOn f (↑U) := by
    rintro ⟨i,s⟩ ha ⟨j,t⟩ hb he
    have h₀ : s=t := (hf _ ha).2.1.trans ((congrArg (fun p => univ.image p) he).trans
      (hf _ hb).2.1.symm)
    subst t
    have hx := hi i j s (mem_sigma.mp ha).2 (mem_sigma.mp hb).2
    subst j
    rfl
  have hsub : U.image f ⊆ tuples n k N η := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact (hf j hj).1
  have hsum : (∑ p ∈ U.image f, F p) ≤ cost bonus n k N η :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ hp _ => tuple_nn hn hp
  rw [sum_image hinj] at hsum
  refine le_trans ?_ hsum
  unfold U
  rw [sum_sigma]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  obtain ⟨hp,he,hc⟩ := hf ⟨i,s⟩ (mem_sigma.mpr ⟨mem_univ _,hs⟩)
  let p := f ⟨i,s⟩
  have ha : StrictAnti p := (mem_filter.mp hp).2.1
  have hQ : ∀ j, p j ∈ Q η N := Fintype.mem_piFinset.mp (mem_filter.mp hp).1
  have he' : (∏ q ∈ s, phiWeight q) = ∏ j, phiWeight (p j) := by
    rw [show s = univ.image p from he,prod_image ha.injective.injOn]
  rw [he']
  exact mul_le_mul_of_nonneg_right (Cell.net_le hc)
    (prod_nonneg fun j _ => (phiWeight_bounds (band_gt (hQ j)).2).1)

end WangS2.Tail
end

end

section

/-! Full long-initial segment family: the first two nontrivial odd lengths
use the ten Regions.short rows; every subsequent obstruction fits a single
auxiliary level chosen on a finite mesh. -/
noncomputable section
namespace WangS2.Tail
open Finset WangS2.Repair WangS2.Save WangS3.Geometry
open WangS2.Regions (active Large active_avoid large_bound elastic_cut pack3 pack5)
open WangS1.Split (term term_fin acc acc_succ acc_zero)
open scoped Classical

abbrev Slot := Fin 10 ⊕ (↥lengths × Cell)
def size : Slot → ℕ
  | .inl i => (Regions.short i).n
  | .inr (n,_) => n.val

def areas : ∀ i, (Fin (size i) → ℝ) → Prop
  | .inl i => active Regions.short i
  | .inr (_,c) => c.area

def levels : Slot → Scale
  | .inl i => (Regions.short i).scale
  | .inr (_,c) => c.scale

def grants : Slot → Credit
  | .inl i => (Regions.short i).credit
  | .inr (_,c) => c.reserve

def gains : Slot → ℝ
  | .inl i => (Regions.short i).credit.g
  | .inr (_,c) => c.gain

def caps : Slot → ℝ
  | .inl i => (Regions.short i).cap
  | .inr _ => 1

theorem sizes_odd (i : Slot) : Odd (size i) := by
  rcases i with i|⟨n,c⟩
  · exact (Regions.short i).odd
  exact (mem_filter.mp n.property).2

theorem valid (i : Slot) : Valid (5824/10000) (areas i) (levels i) (grants i) := by
  rcases i with i|⟨n,c⟩
  · exact ⟨(Regions.short i).valid.1,fun h v ha => (Regions.short i).valid.2 h v ha.1⟩
  exact c.valid _

theorem gain_bound (i : Slot) : gains i ≤ 4/(3*(levels i).u) := by
  rcases i with i|⟨n,c⟩
  · exact (Regions.short i).valid.1
  exact c.gain_le

variable {r n : ℕ} {ν : ℝ}

theorem short_safe {v : Fin r → ℝ} (hs : safe areas v) :
    safe (α := fun i => (Regions.short i).n) (active Regions.short) v :=
  fun i hi => hs (.inl i) hi

theorem exclude {v : Fin (r+1) → ℝ} (hr : 7 ≤ r+1) (he : Even r)
    (hp : Bins.Profile (5824/10000+1/100000) v (List.finRange (r+1)))
    (hs : safe areas v) (hl : Large v) (hz : Obstruction v (List.finRange (r+1)) 0 r) :
    False := by
  have hH : Hard v := by
    refine ⟨by rwa [show D=(5824/10000:ℝ)+1/100000 by norm_num [D]],hl,?_⟩
    unfold Obstruction at hz
    rw [term_fin (Nat.lt_succ_self r)] at hz
    rw [total_eq,last_eq]
    change (582885/1000000:ℝ) < 0 + acc v (List.finRange (r+1)) r + 5/2*v (Fin.last r) at hz
    linarith only [hz]
  obtain ⟨c,hc⟩ := cover hr hH
  have hm : r+1 ∈ lengths := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hr,Nat.succ_le_succ (large_bound hp hl)⟩,he.add_one⟩
  have hv : (fun j : Fin (r+1) => term v (List.finRange (r+1)) j.val) = v :=
    funext fun j => term_fin j.isLt
  apply hs (.inr (⟨r+1,hm⟩,c)) (le_refl _)
  change c.area (fun j : Fin (r+1) => term v (List.finRange (r+1)) j.val)
  rwa [hv]

theorem ordinary (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    {v : Fin r → ℝ} (hp : Bins.Profile (5824/10000+1/100000) v (List.finRange r))
    (hs : safe areas v) (hl : Large v) : Packed v (List.finRange r) 0 ν := by
  induction r with
  | zero =>
    rw [List.finRange_zero]
    exact ⟨[],[],[],[],List.Perm.nil,by rw [WangS1.Split.mass_nil]; linarith only [hν],
      by rw [WangS1.Split.mass_nil]; norm_num,by simp⟩
  | succ r ih =>
    have hb := cut_packed (ih (cut_profile hp) (cut_safe hs) (fun j => hl j.castSucc))
    by_cases hz : Obstruction v (List.finRange (r+1)) 0 r
    · obtain ⟨hr,he,_⟩ := odd_only (by norm_num) hp hz
      obtain hr'|hr'|hr' : r = 2 ∨ r = 4 ∨ 7 ≤ r+1 := by
        obtain ⟨a,ha⟩ := he
        omega
      · subst r; exact pack3 hν hν' hp (active_avoid (short_safe hs) hl) hz
      · subst r; exact pack5 hν hν' hp (active_avoid (short_safe hs) hl) hz
      exact (exclude hr' he hp hs hl hz).elim
    have hn := le_of_not_gt (show ¬ (582885/1000000:ℝ) <
      0 + acc v (List.finRange (r+1)) r + 5/2*term v (List.finRange (r+1)) r from hz)
    rw [term_fin (Nat.lt_succ_self r)] at hn
    rw [fin_last r]
    exact hb.step hn

theorem elastic (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2)
    {v : Fin r → ℝ} (hp : Bins.Profile (5824/10000+1/100000) v (List.finRange r))
    (hs : safe areas v) :
    Elastic v (List.finRange r) 0 ν (5824/10000+1/100000) := by
  induction r with
  | zero =>
    exact (ordinary hν hν' hp hs (fun j => Fin.elim0 j)).elastic _
  | succ r ih =>
    by_cases hl : Large v
    · exact (ordinary hν hν' hp hs hl).elastic _
    have ht : v (Fin.last r) ≤ 244/100000 := by
      by_contra! hn
      apply hl
      intro j
      have hg := hp.mono (show j.val ≤ r from Nat.le_of_lt_succ j.isLt)
      rw [term_fin j.isLt,term_fin (Nat.lt_succ_self r)] at hg
      exact hn.trans_le hg
    have hq := hp.square r
    rw [term_fin (Nat.lt_succ_self r)] at hq
    have hb := elastic_cut (ih (cut_profile hp) (cut_safe hs))
    rw [fin_last r]
    exact hb.step (by rw [zero_add]; exact hq) (by norm_num)
      (by linarith only [ht]) (by linarith only [ht])

theorem geometry :
    Bins.SafeGeometry (5824/10000) Bins.wideGate
      (safe (trim (5824/10000) areas)) := by
  intro n v ν hν hν' hp hs _
  exact flexible_wide (profile_nonneg hp) hν' ((profile_total hp).trans (by norm_num))
    ((elastic hν hν' hp (safe_trim hs hp)).flexible (by rw [zero_add]; exact profile_total hp))

theorem pack
    {v : Fin n → ℝ} {x : Scale} (hn : 0 < n)
    (hp : Bins.Profile (5824/10000+1/100000) v (List.finRange n))
    (he : Earlier areas v) (hl : Large v)
    (hb : Bundle v x.b ∨ Explicit v x.b) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Bins.Packed Bins.wideGate (Fin.snoc (α := fun _ => ℝ) v x.b) (List.finRange (n+1)) ν := by
  rcases hb with hb | hb
  · cases n with
    | zero => exact False.elim (Nat.lt_irrefl _ hn)
    | succ n =>
      apply bundle_pack (by norm_num) hp hν' hb
      exact cut_packed (ordinary hν hν' (cut_profile hp) (earlier_cut.mp he)
        (fun j => hl j.castSucc))
  exact explicit_wide (profile_nonneg hp) hν hν' hb


theorem eligible {n : ℕ} {v : Fin n → ℝ} {c : Cell}
    (hn : 7 ≤ n) (ha : c.area v)
    (hp : Bins.Profile (5824/10000+1/100000) v (List.finRange n))
    (he : Earlier areas v) (hν : 333/1000 ≤ ν) (hν' : ν ≤ 1/2) :
    Attach v c.scale.b ν := by
  cases n with
  | zero => omega
  | succ n =>
    apply hard_attach hn ha.1
    · change c.cut - gap + gap ≤ _
      rw [sub_add_cancel]
      exact ha.2.2.2.1
    exact cut_packed (ordinary hν hν' (cut_profile hp) (earlier_cut.mp he)
      (fun j => ha.1.2.1 j.castSucc))

theorem route (i : Slot) (hf : Fit (row (areas i)) (levels i) (caps i)) :
    Dynamic (5824/10000) WangS7.hybridShape (row (chosen (5824/10000) areas i)) (levels i) := by
  rcases i with i|⟨n,c⟩
  · apply dynamic (by norm_num [z]) (by norm_num) (chosen_fit hf)
    rcases (Regions.short i).price with hl | hp
    · exact Or.inl hl
    right
    intro v hv ν hν hν' _
    exact pack (x := (Regions.short i).scale) (Regions.short i).odd.pos hv.1.2.1 hv.1.2.2 hv.1.1.2
      (hp v hv.1.1.1) hν hν'
  apply dynamic_aux (by norm_num [z]) (by norm_num) c.scale_u c.scale_b
  intro v hv ν hν hν'
  exact eligible (mem_Icc.mp (mem_filter.mp n.property).1).1 hv.1.1 hv.1.2.1 hv.1.2.2 hν hν'

end WangS2.Tail
end

end

section

/-! The weighted tariff is bounded on actual disjoint families. It does
not require a separate integral or numerical certificate for each cell. -/
noncomputable section
namespace WangS2.Tail
open Finset Filter WangSieve WangS2.Repair WangS2.Save
open WangS2.Regions (short_cost)
open scoped Classical

variable {n k N : ℕ} {η : ℝ} {c : Cell} {s : Finset ℕ}

theorem to_tuple (hs : s ⊆ Q η N) (ha : row (@Cell.area c n) k s) :
    ∃ p : Fin n → ℕ, p ∈ tuples n k N η ∧ s = univ.image p ∧ c.area (tags k p) := by
  obtain ⟨p,hp,rfl,h⟩ := ha
  exact ⟨p,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
    (fun j => hs (mem_image_of_mem _ (mem_univ j))),hp,h.1⟩,rfl,h⟩

theorem cell_fit (h : Prices bonus) (c : Cell) (hn : n ∈ lengths) :
    Fit (row (@Cell.area c n)) c.scale 1 := by
  filter_upwards [h (1/1000) (by norm_num),eventually_gt_atTop 1000000]
    with k hp hk N hl hu η
  have hδ : (1:ℝ) < 1/1000000 * k := by
    have hk' : (1000000:ℝ) < k := by exact_mod_cast hk
    linarith only [hk']
  have he : Legal (row (@Cell.area c n)) c.scale k N η :=
    row_legal (by omega) hδ hu (fun _ ha => Cell.legal ha)
      (fun _ ha => (Cell.support ha).1)
  refine ⟨he,?_⟩
  let K (_ : Unit) := sets (row (@Cell.area c n)) k N η
  have hsub (s) (hs : s ∈ K ()) : s ⊆ Q c.scale.u N := by
    intro p hq
    obtain ⟨h₁,h₂,h₃,_,h₄⟩ := band_mem.mp ((mem_badSets.mp hs).1 hq)
    exact band_mem.mpr ⟨h₁,h₂,h₃,(he s hs).2 p hq,h₄⟩
  have ht := aggregate (N := N) (k := k) (η := c.scale.u) K (fun _ => c)
    (mem_Icc.mp (mem_filter.mp hn).1).1
    (fun _ s hs => to_tuple (hsub s hs) (mem_badSets.mp hs).2)
    (fun _ _ _ _ _ => Subsingleton.elim ..)
  have ht' : c.net * mass (row (@Cell.area c n)) k N η ≤ cost bonus n k N c.scale.u := by
    simpa only [K,mass,Fintype.sum_unique] using ht
  have hl' := single_le_sum (f := fun n => cost bonus n k N c.scale.u)
    (fun _ ha => cost_nn ha) hn
  have hx := ht'.trans (hl'.trans (hp N hl hu c.scale.u c.scale.hu))
  have hm := mul_le_mul_of_nonneg_right c.net_large (mass_nonneg (row (@Cell.area c n)) k N η)
  linarith only [hm,hx]

theorem all_fit (h : Prices bonus) (i : Slot) : Fit (row (areas i)) (levels i) (caps i) := by
  rcases i with i|⟨n,c⟩
  · apply (Regions.short i).fit.subset
    rintro k s ⟨p,hp,he,ha⟩
    exact ⟨p,hp,he,ha.1⟩
  exact cell_fit h c n.property

def actual (k N : ℕ) (η : ℝ) (i : Slot) :=
  mass (used (5824/10000) areas N i) k N η

theorem long_bound (n : ↥lengths) :
    (∑ c : Cell, c.net * actual k N η (.inr (n,c))) ≤ cost bonus n.val k N η := by
  let K (c : Cell) := sets (used (5824/10000) areas N (.inr (n,c))) k N η
  refine aggregate K id (mem_Icc.mp (mem_filter.mp n.property).1).1 ?_ ?_
  · intro c s hs
    obtain ⟨hsub,hs',_⟩ := mem_badSets.mp hs
    obtain ⟨p,hp,hp',ha⟩ := hs'
    exact to_tuple hsub ⟨p,hp,hp',ha.1.1⟩
  intro a b s ha hb
  have he := chosen_unique (mem_badSets.mp ha).2.1 (mem_badSets.mp hb).2.1
  exact (Prod.mk.inj (Sum.inr.inj he)).2

def price (i : Slot) := 4/(3*(levels i).u) - gains i

theorem total_bound (hm : ∀ i, actual k N η i ≤ caps i) :
    (∑ i, price i * actual k N η i) ≤
      9027/1000000 + ∑ n ∈ lengths, cost bonus n k N η := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  apply add_le_add
  · refine le_trans ?_ short_cost
    apply sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hm (.inl i)) (sub_nonneg.mpr (gain_bound (.inl i)))
  rw [← sum_attach lengths (fun n => cost bonus n k N η)]
  exact sum_le_sum fun n _ => long_bound n

end WangS2.Tail
end

end

section

/-! A common small-prime cutoff allows the parity comparison for every
long row simultaneously. The three- and five-prime rows keep their
previous density credits. -/
noncomputable section
namespace WangS2.Tail
open Finset Filter WangSieve WangS2.Repair WangS2.Save
open Dyadic2k.RI
open WangS3.Parity (K K_pos κ κ_pos)
open scoped Classical

def factor : Slot → ℝ
  | .inl _ => 1
  | .inr _ => K

theorem factor_nn (i : Slot) : 0 ≤ factor i := by
  rcases i with i | ⟨n,c⟩
  · exact zero_le_one
  exact K_pos.le

theorem gain_zero (i : Slot) (hz : ¬0 < (grants i).g) : gains i = 0 := by
  rcases i with i | ⟨n,c⟩
  · exact le_antisymm (le_of_not_gt hz) (grants (.inl i)).hg
  exact False.elim (hz zero_lt_one)

theorem Cell.gain_lt (c : Cell) : c.gain < K * densityLimit c.reserve.c := by
  have ht : 0 < c.top := by linarith only [c.major.1]
  have hk := κ_pos
  change (399/100) / c.top < ((3995/1000)/(3*κ)) * (κ/(c.top/3))
  field_simp
  linarith only [hk,ht]

theorem gain_ev (i : Slot) : ∀ᶠ N : ℕ in atTop,
    gains i ≤ factor i * densityRatio (grants i).c N := by
  rcases i with i|⟨n,c⟩
  · change ∀ᶠ N : ℕ in atTop, (Regions.short i).credit.g ≤
      1 * densityRatio (Regions.short i).credit.c N
    simpa only [one_mul] using (Regions.short i).credit.eventual
  have ht := (div_lt_iff₀ K_pos).mpr (show c.gain < densityLimit c.reserve.c * K by
    rw [mul_comm]; exact c.gain_lt)
  filter_upwards [densityRatio_bounds c.reserve.hc (c.reserve.hc'.trans (by norm_num [z]))
    (sub_pos.mpr ht)] with N h
  change c.gain ≤ K * densityRatio c.reserve.c N
  rw [mul_comm,← div_le_iff₀ K_pos]
  linarith only [h.1]

def Offers (η : ℝ) (N : ℕ) := ∀ i, factor i = 1 ∨
  factor i = K ∧ Strong η (grants i).c N

theorem offers_ev :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ → ∀ᶠ N : ℕ in atTop, Offers η N := by
  obtain ⟨η₀,h₀,h⟩ := strong
  refine ⟨η₀,h₀,?_⟩
  intro η hη hu
  unfold Offers
  apply eventually_all.mpr
  rintro (i|⟨n,c⟩)
  · exact Eventually.of_forall (fun _ => Or.inl rfl)
  have hc : 1/100000 ≤ c.reserve.c := by
    change _ ≤ c.top/3
    linarith only [c.major.1]
  have hb : c.reserve.c ≤ 9/100 := by
    change c.top/3 ≤ _
    linarith only [c.major.2]
  filter_upwards [h η hη hu c.reserve.c hc hb] with N hN
  exact Or.inr ⟨rfl,hN⟩

variable {η : ℝ} {k N : ℕ} {seed : ArithmeticFunction ℝ}

abbrev d₀ : ℝ := 5824/10000

theorem recovered (hN : 1 < N) (hu : N ≤ 2^k)
    (hk : ∀ i, (size i+1)*10000000 ≤ k) (hη : ∀ i, η ≤ (grants i).c)
    (hr : ∀ i, gains i ≤ factor i * densityRatio (grants i).c N)
    (hoff : Offers η N)
    (hs : rosserDensityProduct (primeSet η N) ≤ oddTotientMass (smallLevel N) seed)
    (hD : ∀ p ∈ Q η N, p < level d₀ N) :
    (∑ i,gains i * actual k N η i) * base N ≤
      ((N:ℝ)*oddTotientMass (smallLevel N) seed) *
      (oddTotientMass (level d₀ N) (basic d₀ areas k N η) -
        oddTotientMass (level d₀ N) (lo d₀ η N)) := by
  have hd : (49/100:ℝ) ≤ d₀ := by norm_num
  have hm := reserves (η := η) hd hN.le hu hk sizes_odd valid
  let Z (i : Slot) := factor i * rosserDensityProduct (band η (grants i).c N) *
    (∑ s ∈ saved d₀ areas k N η i (grants i), ∏ p ∈ s, phiWeight p)
  have hg := hm.extra_mass Z
    (fun i => reclaim hd hN.le hu (hk i) (sizes_odd i) (valid i) (hm.row i) hD (hoff i))
    (fun _ hp => band_info hp) hD (bad_odd _ sizes_odd k)
  rw [add_comm,← le_sub_iff_add_le] at hg
  have hpos := mul_nonneg (Nat.cast_nonneg N) ((density_nonneg _ _).trans hs)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hpos)
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun i _ => boost_grant (i := i) (A := areas) (k := k) (d := d₀)
    hN (hη i) (factor_nn i) (hr i) (gain_zero i) hs

end WangS2.Tail
end

end

section

/-! Closing the lower bound. The continuity error uses the coarse
uniform mass caps, whereas the net price uses the disjoint actual
mass on each row. -/
noncomputable section
namespace WangS2.Tail
open Finset Filter WangSieve WangS2.Repair WangS2.Save
open Dyadic2k.RI hiding DirichletGRH
open Goldbach.Dyadic2k.HighModulus
open WangS7 (hybridShape hybrid_square hybrid_stable)
open FIGold (upperSum)
open scoped Classical

variable {e η δ : ℝ} {k N : ℕ} {seed : ArithmeticFunction ℝ}

def surcharge (e : ℝ) (i : Slot) :=
  WangS2.Repair.rate (levels i) (caps i) e + e - 4/(3*(levels i).u)*caps i

theorem choose_error (hδ : 0 < δ) : ∃ e : ℝ, 0 < e ∧ ∑ i, surcharge e i ≤ δ := by
  obtain ⟨e,he,h⟩ := small_cost (X := levels) (M := caps) hδ le_rfl
  refine ⟨e,he,?_⟩
  rw [show (∑ i,surcharge e i) =
      (∑ i,(WangS2.Repair.rate (levels i) (caps i) e + e)) -
        ∑ i,4/(3*(levels i).u)*caps i by simp only [surcharge,sum_sub_distrib]]
  linarith only [h]

theorem net_upper (he : 0 < e) (hN : 1 < N) (hs : CapSeed η e N seed)
    (hm : ∀ i, actual k N η i ≤ caps i)
    (hb : ∀ i, upperSum N (full (used d₀ areas N i) (levels i) k N η seed) ≤
      (WangS2.Repair.rate (levels i) (actual k N η i) e + e)*base N) :
    charge N seed (WangS2.Repair.defect (used d₀ areas N) levels k N η) -
      (∑ i, gains i * actual k N η i) * base N ≤
      ((∑ i, price i * actual k N η i) + ∑ i, surcharge e i) * base N := by
  rw [charge_eq hN.le hs.seed,← sum_add_distrib,sum_mul,sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  refine (sub_le_sub (hb i) le_rfl).trans ?_
  rw [← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (base_pos universal_half hN).le
  have ht := rate_mono (X := levels i) he.le (hm i) le_rfl
  unfold price surcharge
  rw [sub_mul]
  linarith only [ht]

set_option maxHeartbeats 1000000 in
theorem allowed (hp : Prices bonus) (hpr : Progressions hybridShape) :
    WangS2.Save.Paid d₀ (144016/10000000) areas := by
  intro δ hδ
  obtain ⟨e,he,he'⟩ := choose_error (half_pos hδ)
  obtain ⟨x,hx,hx'⟩ := common_cut levels
  obtain ⟨y,hy,hy'⟩ := common grants
  obtain ⟨z',hz',hz⟩ := offers_ev
  refine ⟨e,min (min x y) z',he,lt_min (lt_min hx hy) hz',?_⟩
  intro η hη hl hη'
  obtain ⟨hxy,hyz⟩ := lt_min_iff.mp hl
  have hu (i) := ((lt_min_iff.mp hxy).1.trans (hx' i))
  have hc (i) := ((lt_min_iff.mp hxy).2.trans (hy' i)).le
  have hd₀ : z < d₀ := by norm_num [z]
  have hpay := eventually_all.mpr fun i =>
    charge_row he hη (hu i) hη' hpr (chosen_fit (all_fit hp i)) (route i (all_fit hp i))
  have hshort := eventually_all.mpr fun i => eventual_short (levels i)
  have hlarge := eventually_all.mpr fun i => eventually_ge_atTop ((size i+1)*10000000)
  have hrate := eventually_all.mpr gain_ev
  filter_upwards [hpay,hlarge,eventually_on_block hshort,eventually_on_block hrate,
    eventually_on_block (eventual_cut hd₀),eventually_on_block (eventually_gt_atTop 1),
    eventually_on_block (hz η hη hyz),hp (δ/2) (half_pos hδ)]
    with k hp' hk hu' hr hcut hn hoff hv N hev hL hU a hs hma
  have hN := hn N hL
  have hlv (i) := hp' i N hev hL hU
  have hD := (hcut N hL).2 η
  refine ⟨WangS2.Repair.defect (used d₀ areas N) levels k N η,
    fun _ hm => pay_live hN.le (bad_odd (trim d₀ areas) sizes_odd k)
      (fun i _ => live_cover i) (fun i => (hlv i).1) hD (fun i => hu' N hL i η) hm,?_⟩
  have hg := recovered hN hU hk hc (hr N hL) (hoff N hL) hma hD
  have hm (i) : actual k N η i ≤ caps i := (hlv i).2.1
  have hj := net_upper he hN hs hm (fun i => (hlv i).2.2 _ hs)
  have hcost : (∑ i,price i * actual k N η i) + (∑ i,surcharge e i) ≤
      144016/10000000 + δ := by
    have h := total_bound hm
    have hh := hv N hL hU η hη
    linarith only [hh,h,he']
  have hh := hj.trans (mul_le_mul_of_nonneg_right hcost (base_pos universal_half hN).le)
  exact (sub_le_iff_le_add.mp hh).trans (add_le_add le_rfl hg)

theorem conclude (hgrh : DirichletGRH) (hprices : Prices (399/100)) : SiftedLower :=
  WangS2.Save.finish (by norm_num) (by norm_num) margin_5824 geometry sizes_odd
    (Bins.uniform hgrh hybrid_square hybrid_stable)
    (allowed hprices (WangS7.hybrid_lower hgrh))

end WangS2.Tail
end

end
