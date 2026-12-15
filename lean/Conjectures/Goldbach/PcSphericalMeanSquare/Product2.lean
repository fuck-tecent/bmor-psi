import Conjectures.Goldbach.PcSphericalMeanSquare.Product1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseFixedShiftApDistribution2
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseUniformShiftMoments

namespace SphMS
open Finset CarryGap
noncomputable section
namespace SpherePC.Cfg

variable {h : ℕ} (a : Cfg h)

theorem same_tag {U : Finset (Fin h)} {g} (hg : a.mdl.whole U g)
    (σ r) {z} (hz : z ∈ grid (a.mdl.pairs r)) {x y}
    (hx : x ∈ a.twoBox σ r Uᶜ z) (hy : y ∈ a.twoBox σ r Uᶜ z)
    (he : tag a.d Uᶜ x = tag a.d Uᶜ y) :
    g (a.ofTwo σ x) = g (a.ofTwo σ y) := by
  obtain ⟨hx,_,h1⟩ := a.ofTwo_ok _ _ _ hz hx
  obtain ⟨hy,_,h2⟩ := a.ofTwo_ok _ _ _ hz hy
  obtain ⟨hx,hx'⟩ := (a.cut_spec _ _ hz _).mp hx
  obtain ⟨hy,hy'⟩ := (a.cut_spec _ _ hz _).mp hy
  refine Model.fixed_eq hg (a.mdl.pairs_sub _ hy) (a.mdl.pairs_sub _ hx) ?_
    (fun i hi => (hx' i (mem_compl.mpr hi)).trans (hy' i (mem_compl.mpr hi)).symm)
  intro i hi
  have ht := congrFun he i
  simp only [tag,mem_compl,hi,not_true_eq_false,ite_false,Prod.mk.injEq] at ht
  exact mem_filter.mpr ⟨mem.mp (a.mdl.pairs_sub _ hx) i,
    reflPt_key (s := σ i) (x := (x.1 i,x.2 i)) (y := (y.1 i,y.2 i))
      a.hd (h1 i) (h2 i) ht.1 ht.2.1⟩

theorem frozen_bound {M} (hd : DD a.b a.d h M)
    {F} (hf : Flat (a.b^h) F) (σ) {U : Finset (Fin h)} (hu : Uᶜ.card ≤ h/20000)
    {g} (hg : a.mdl.whole U g) {r} (hr : r ∈ grid a.mdl.plans)
    {z} (hz : z ∈ grid (a.mdl.pairs r)) :
    let t := grid (Model.cut (a.mdl.pairs r) Uᶜ z)
    ∑ w ∈ t, (2 * a.both σ F w * g w - g w^2) ≤ (t.card:ℝ) * M := by
  intro t
  let T := a.twoBox σ r Uᶜ z
  have h1 (w) (hw : w ∈ t) := a.toTwo_ok σ r Uᶜ hz hw
  have h2 (x) (hx : x ∈ T) := a.ofTwo_ok σ r Uᶜ hz hx
  have hcard : t.card = T.card :=
    card_bij' (fun w _ => a.toTwo σ w) (fun x _ => a.ofTwo σ x)
      (fun w hw => (h1 w hw).1) (fun x hx => (h2 x hx).1)
      (fun w hw => (h1 w hw).2) (fun x hx => (h2 x hx).2.1)
  have h0 (i) : (a.toTwo σ z).1 i < a.b ∧ (a.toTwo σ z).2 i < a.b := by
    have hh := a.pair_lt (a.mdl.pairs_sub _ hz) i
    exact ⟨orient_lt _ hh.1,orient_lt _ hh.2⟩
  have hs (i) : a.begins σ r i + a.len r i ≤ a.b := by
    have := a.len_le r i
    unfold begins start
    split <;> omega
  rw [hcard]
  refine le_trans (le_of_eq ?_) (hd Uᶜ _ _ (a.begins σ r) (a.len r) F hu (fun i _ => h0 i)
    (fun i _ => ⟨hs i,a.fits hr i⟩) hf (fun x => g (a.ofTwo σ x))
    (fun _ hx _ hy he => a.same_tag hg σ r hz hx hy he))
  exact sum_bij' (fun w _ => a.toTwo σ w) (fun x _ => a.ofTwo σ x)
    (fun w hw => (h1 w hw).1) (fun x hx => (h2 x hx).1)
    (fun w hw => (h1 w hw).2) (fun x hx => (h2 x hx).2.1)
    (fun w hw => by rw [(h1 w hw).2]; rfl)

theorem projected {M} (hd : DD a.b a.d h M)
    {F} (hf : Flat (a.b^h) F) (σ) {U : Finset (Fin h)} (hu : Uᶜ.card ≤ h/20000)
    {g} (hg : a.mdl.whole U g) : a.mdl.test (a.both σ F) g ≤ M := by
  unfold Model.test
  rw [← a.mdl.marginal]
  apply a.mdl.joint_bound
  intro r hr
  rw [mean,inv_mul_le_iff₀ (Nat.cast_pos.mpr (a.mdl.pairs_ne hr).card_pos)]
  apply partition_bound _ (Model.restrict Uᶜ)
  intro z hz
  rw [Model.cut_eq Uᶜ hz]
  exact a.frozen_bound hd hf σ hu hg hr hz

end SpherePC.Cfg
end
end SphMS

namespace SphMS
open Finset Function CarryGap
noncomputable section
namespace SpherePC.Model

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : Model ι)

omit [Fintype ι] in
theorem turn_off {S : Finset ι} {i : ι} (hi : i ∉ S) (r z a) :
    m.turn S (update r i a) z = m.turn S r z := by
  funext j
  by_cases h : j = i
  · subst j; simp [turn,hi]
  · simp [turn,update_of_ne h]

omit [Fintype ι] in
theorem turn_on (S : Finset ι) (i : ι) (r z a) :
    m.turn (insert i S) (update r i a) z =
      update (m.turn S r z) i ((m.s i).flip a (z i)) := by
  funext j
  by_cases h : j = i
  · subst j; simp [turn]
  · simp [turn,h]

theorem mix {i : ι} (hi : i ∈ m.J) {z : Pair ι} (hz : z ∈ grid m.states)
    (f : Pt → ℝ) :
    (∑ a ∈ m.plans i, m.eW z i a * f ((m.s i).flip a (z i))) =
      m.mu i (z i) * (m.s i).trans f (z i) := by
  rw [m.mu_active hi,← (m.s i).mixed f (mem.mp hz i)]
  simp only [eW,edge,prob,hi,ite_true,plans,Params.w,ite_mul,zero_mul]

theorem one_step {S : Finset ι} {i : ι} (hi : i ∈ m.J) (hs : i ∉ S) (f)
    {H : Plan ι → Pair ι → ℝ} (hH : ∀ r z a, H (update r i a) z = H r z) :
    m.joint (fun r z => H r z * f (m.turn (insert i S) r z)) =
      m.joint (fun r z => H r z * m.K i f (m.turn S r z)) := by
  rw [m.joint_alt,m.joint_alt]
  refine sum_congr rfl ?_
  intro z hz
  have hn : (∑ a ∈ m.plans i, m.eW z i a) ≠ 0 := by
    change m.mu i (z i) ≠ 0
    rw [m.mu_active hi]
    exact ((m.s i).mass_pos (mem.mp hz i)).ne'
  apply mul_left_cancel₀ hn
  rw [← raw_resample,← raw_resample]
  unfold av
  refine sum_congr rfl fun r _ => ?_
  congr 1
  simp only [hH,m.turn_on,m.turn_off hs,← sum_mul]
  rw [show (∑ a ∈ m.plans i, m.eW z i a) = m.mu i (z i) from rfl]
  simp only [mul_left_comm (m.eW z i _) (H r z),← mul_sum]
  rw [m.mix hi hz (fun u => f (update (m.turn S r z) i u))]
  have he : m.turn S r z i = z i := ite_eq_right hs
  rw [K,he]
  ring

theorem reveal {l : List ι} (hl : ∀ i ∈ l, i ∈ m.J) (hn : l.Nodup) (f)
    {H : Plan ι → Pair ι → ℝ} (hH : ∀ i ∈ l, ∀ r z a, H (update r i a) z = H r z) :
    m.joint (fun r z => H r z * f (m.turn l.toFinset r z)) =
      m.joint (fun r z => H r z * m.walk l.reverse f z) := by
  induction l generalizing f with
  | nil =>
    have he (r z) : m.turn ∅ r z = z := by ext <;> simp [turn]
    simp only [List.toFinset_nil,he,List.reverse_nil,walk]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hi',hn⟩ := List.nodup_cons.mp hn
    obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp hH
    have he (k : List ι) : m.walk (k ++ [i]) f = m.walk k (m.K i f) := by
      induction k with
      | nil => rfl
      | cons j k h => rw [List.cons_append,walk,walk,h]
    rw [List.toFinset_cons,List.reverse_cons,he,m.one_step hi
      (show i ∉ l.toFinset by simpa using hi') f h1,ih hl hn (m.K i f) h2]

theorem correlate {S : Finset ι} (hs : S ⊆ m.J) (g f : Pair ι → ℝ) :
    m.joint (fun r z => g z * f (m.flip r z)) =
      m.joint (fun r z => g (m.turn Sᶜ r z) * m.walk S.toList.reverse f z) := by
  have hr := m.reveal (l := S.toList)
    (fun i hi => hs (mem_toList.mp hi)) (nodup_toList _) f
    (H := fun r z => g (m.turn Sᶜ r z)) (fun i hi r z a =>
      congrArg g (m.turn_off (show i ∉ Sᶜ by simpa using hi) r z a))
  rw [toList_toFinset] at hr
  rw [← hr,m.joint_turn Sᶜ]
  refine sum_congr rfl fun r _ => congrArg (m.dens r * ·) (sum_congr rfl fun z hz => ?_)
  dsimp only
  rw [m.flip_turn _ _ hz,compl_compl]

theorem K_bound {i : ι} (hi : i ∈ m.J) {f : Pair ι → ℝ}
    (hf : ∀ z ∈ grid m.states, |f z| ≤ 1) (z) (hz : z ∈ grid m.states) :
    |m.K i f z| ≤ 1 := by
  have hp : 0 < m.mu i (z i) := by
    rw [m.mu_active hi]
    exact (m.s i).mass_pos (mem.mp hz i)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_one,← abs_of_pos hp,← abs_mul,K,← m.mix hi hz]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [abs_of_pos hp]
  refine sum_le_sum ?_
  intro a _
  rw [abs_mul,eW,abs_of_nonneg (m.edge_nn ..)]
  by_cases h : (m.s i).ok a (z i)
  · exact mul_le_of_le_one_right (m.edge_nn ..) (hf _
      (upd hz ((m.s i).sqr_subset a ((m.s i).flip_mem (((m.s i).mem_sqr _ a).mpr h)))))
  · simp [edge,h]

theorem walk_bound {l : List ι} (hl : ∀ i ∈ l, i ∈ m.J) {f : Pair ι → ℝ}
    (hf : ∀ z ∈ grid m.states, |f z| ≤ 1) :
    ∀ z ∈ grid m.states, |m.walk l f z| ≤ 1 := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.forall_mem_cons.mp hl
    exact m.K_bound hi (ih hl)

end SpherePC.Model
end
end SphMS

namespace SphMS
open Finset Real PCDist
noncomputable section
namespace SpherePC

variable {h b : ℕ}

def Regular (b : ℕ) (t : Fin h → Finset ℕ) :=
  ∀ i, (∃ l u, t i = Icc l u ∧ u < b) ∧ Allowed b (t i).card ∧ 24*b ≤ 25*(t i).card

theorem Regular.lt {t : Fin h → Finset ℕ} (ht : Regular b t)
    {x} (hx : x ∈ grid t) (i) : x i < b := by
  obtain ⟨l,u,e,hu⟩ := (ht i).1
  have h := mem.mp hx i
  rw [e,mem_Icc] at h
  exact h.2.trans_lt hu

theorem Regular.le {t : Fin h → Finset ℕ} (ht : Regular b t) (i) : (t i).card ≤ b := by
  obtain ⟨l,u,e,hu⟩ := (ht i).1
  rw [e,Nat.card_Icc]
  omega

theorem val_mod (hp : 0 < h) (x : Fin h → ℕ) (hx : ∀ i, x i < b) :
    value b x % b = x ⟨0,hp⟩ := by
  cases h with
  | zero => omega
  | succ h =>
    rw [value_step,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx _)]
    rfl

theorem val_inj (hb : 0 < b) {x y : Fin h → ℕ} (hx : ∀ i, x i < b)
    (hy : ∀ i, y i < b) (he : value b x = value b y) : x = y := by
  induction h with
  | zero => exact Subsingleton.elim _ _
  | succ h ih =>
    have e : x 0 = y 0 := (val_mod (Nat.succ_pos h) x hx).symm.trans
      ((congrArg (· % b) he).trans (val_mod (Nat.succ_pos h) y hy))
    rw [value_step,value_step,e] at he
    have ht := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => hx _) (fun i => hy _) (Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he))
    exact funext fun j => Fin.cases e (fun i => congrFun ht i) j

/- Adapted from the length comparison in Pc4, for arbitrary translated intervals. -/
theorem length_power {m : ℕ} (hb : 100 ≤ b) (hm : 24*b ≤ 25*m) :
    (b:ℝ)^(99/100:ℝ) ≤ (m:ℝ) := by
  have hb' : (100:ℝ) ≤ b := by exact_mod_cast hb
  have hm' : (24:ℝ) * b ≤ 25*m := by exact_mod_cast hm
  refine le_trans ?_ (show (24:ℝ)/25 * b ≤ m by linarith)
  apply le_of_pow_le_pow_left₀ (by decide : (100:ℕ) ≠ 0) (by positivity)
  rw [← Real.rpow_mul_natCast (by positivity),
    show (99/100:ℝ)*↑(100:ℕ) = ↑(99:ℕ) by norm_num, Real.rpow_natCast, mul_pow]
  have ha : (1:ℝ) ≤ (24/25:ℝ)^100 * b :=
    (show (1:ℝ) ≤ (24/25:ℝ)^100 * 100 by norm_num).trans
      (mul_le_mul_of_nonneg_left hb' (by positivity))
  simpa only [one_mul,mul_assoc,← pow_succ'] using
    mul_le_mul_of_nonneg_right ha (show 0 ≤ (b:ℝ)^99 by positivity)

theorem Regular.size {t : Fin h → Finset ℕ} (ht : Regular b t) (hb : 100 ≤ b) :
    ((b^h:ℕ):ℝ)^(99/100:ℝ) ≤ ((grid t).card:ℝ) ∧ (grid t).card ≤ b^h := by
  rw [grid,Fintype.card_piFinset,Nat.cast_prod]
  constructor
  · calc
      _ = ∏ _j : Fin h, (b:ℝ)^(99/100:ℝ) := by
        simp only [prod_const,card_univ,Fintype.card_fin,Real.rpow_pow_comm (Nat.cast_nonneg _),
          Nat.cast_pow]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => length_power hb (ht i).2.2)
  · exact (prod_le_prod (fun i _ => ht.le i)).trans_eq (by simp)

def slice (t : Fin h → Finset ℕ) (j : Fin h) (u : ℕ) :=
  grid (fun i => if i = j then {u} else t i)

theorem slice_eq (t : Fin h → Finset ℕ) (j : Fin h) {u : ℕ} (hu : u ∈ t j) :
    slice t j u = (grid t).filter fun x => x j = u := by
  ext x
  rw [slice,mem,mem_filter,mem]
  constructor
  · intro h
    have he : x j = u := by simpa using h j
    refine ⟨fun i => ?_,he⟩
    by_cases hi : i = j
    · rw [hi,he]; exact hu
    · simpa [hi] using h i
  · rintro ⟨h,e⟩ i
    by_cases hi : i = j
    · simp [hi,e]
    · simpa [hi] using h i

end SpherePC
end
end SphMS

namespace SphMS
open Finset CarryGap PCDist
noncomputable section
namespace SpherePC.Cfg
variable {h : ℕ} (a : Cfg h)
def move (σ : Fin h → ℤ) (r w : Fin h → ℕ) (i : Fin h) :=
  orient a.b (σ i) (a.len r i - 1 - w i)

def dest (σ r w) := value a.b (a.move σ r w)

theorem move_lt {r w} (σ) (hw : w ∈ grid (a.mdl.digits r)) (i) :
    a.move σ r w i < a.b := by
  have h1 : w i < a.len r i := mem_range.mp (mem.mp hw i)
  have h2 := a.len_le r i
  exact orient_lt _ (by omega)

theorem dest_lt {r w} (σ) (hw : w ∈ grid (a.mdl.digits r)) : a.dest σ r w < a.b^h :=
  value_lt _ _ (a.move_lt σ hw)

theorem zero_mem {r} (hr : r ∈ grid a.mdl.plans) :
    (fun _ => 0) ∈ grid (a.mdl.digits r) :=
  mem.mpr fun i => mem_range.mpr (a.len_pos hr i)

theorem dest_inj (σ) {r r'} (hr : r ∈ grid a.mdl.plans) (hs : r' ∈ grid a.mdl.plans)
    (e : a.dest σ r (fun _ => 0) = a.dest σ r' (fun _ => 0)) : r = r' := by
  have hv := val_inj (by have := a.hb; omega : 0 < a.b)
    (a.move_lt σ (a.zero_mem hr)) (a.move_lt σ (a.zero_mem hs)) e
  funext i
  have he := congrFun hv i
  dsimp only [move,orient] at he
  have h1 := a.len_pos hr i
  have h2 := a.len_pos hs i
  unfold len at *
  rcases a.hd with hd|hd <;> rw [hd] at he h1 h2 <;> split at he <;> omega

end SpherePC.Cfg
end
end SphMS

namespace SphMS
open Finset CarryGap PCDist
noncomputable section
namespace SpherePC

def win (b : ℕ) (s : ℤ) (m l : ℕ) :=
  if s = 1 then Icc (b-m) (b-m+l-1) else Icc (m-l) (m-1)

theorem win_size {b m l} (s) (hm : m ≤ b) (hl : l ≤ m) (hp : 0 < l) :
    (∃ n k, win b s m l = Icc n k ∧ k < b) ∧ (win b s m l).card = l := by
  unfold win
  split <;> rw [Nat.card_Icc] <;> exact ⟨⟨_,_,rfl,by omega⟩,by omega⟩

theorem win_unit {b m : ℕ} (s) (hm : m ≤ b) (hp : 2 ≤ m) :
    ∃ u ∈ win b s m m, u.Coprime b := by
  unfold win
  split
  · exact ⟨b-1,mem_Icc.mpr ⟨by omega,by omega⟩,
      (Nat.coprime_self_sub_left (by omega : 1 ≤ b)).mpr (Nat.coprime_one_left _)⟩
  · exact ⟨1,mem_Icc.mpr ⟨by omega,by omega⟩,Nat.coprime_one_left _⟩

theorem win_in {b m l : ℕ} (s) (hm : m ≤ b) (hl : l ≤ m)
    {w : ℕ} (hw : w < l) : orient b s (m-1-w) ∈ win b s m l ∧
      m-1-orient b s (orient b s (m-1-w)) = w := by
  unfold win orient
  split <;> rw [mem_Icc] <;> omega

theorem win_out {b m l : ℕ} (s) (hm : m ≤ b) (hl : l ≤ m) (hp : 0 < l)
    {x : ℕ} (hx : x ∈ win b s m l) :
    m-1-orient b s x < l ∧ orient b s (m-1-(m-1-orient b s x)) = x := by
  unfold win at hx
  unfold orient
  split at hx <;> rw [mem_Icc] at hx <;> split <;> omega

variable {h : ℕ}

def topPlan (r s t : Fin h → ℕ) (i : Fin h) := max (r i) (max (s i) (t i))

namespace Cfg

variable (a : Cfg h)

theorem top_ok {r s t} (hr : r ∈ grid a.mdl.plans) (hs : s ∈ grid a.mdl.plans)
    (ht : t ∈ grid a.mdl.plans) : topPlan r s t ∈ grid a.mdl.plans :=
  a.valid_iff.mpr fun i => max_le (a.valid hr i) (max_le (a.valid hs i) (a.valid ht i))

theorem len_anti {i r s} (he : r i ≤ s i) : a.len s i ≤ a.len r i :=
  Nat.sub_le_sub_left (Nat.mul_le_mul_left a.d (Nat.add_le_add_left he _)) _

theorem top_min (r s t i) :
    a.len (topPlan r s t) i = min (a.len r i) (min (a.len s i) (a.len t i)) := by
  have e (x y : ℕ) : a.d * (a.l i + max x y) =
      max (a.d * (a.l i+x)) (a.d * (a.l i+y)) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left a.d (Nat.add_le_add_left h _))]
    · rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left a.d (Nat.add_le_add_left h _))]
  unfold len topPlan
  rw [e,e]; omega

theorem top_mem {w r s t} : w ∈ grid (a.mdl.digits (topPlan r s t)) ↔
    w ∈ grid (a.mdl.digits r) ∧ w ∈ grid (a.mdl.digits s) ∧ w ∈ grid (a.mdl.digits t) := by
  have eq (u) : w ∈ grid (a.mdl.digits u) ↔ ∀ i, w i < a.len u i := by
    simp only [mem,Model.digits,mem_range]
    rfl
  simp only [eq,a.top_min,lt_min_iff,forall_and]

theorem top_pairs {z r s t} : z ∈ grid (a.mdl.pairs (topPlan r s t)) ↔
    z ∈ grid (a.mdl.pairs r) ∧ z ∈ grid (a.mdl.pairs s) ∧ z ∈ grid (a.mdl.pairs t) := by
  have eq (u) : z ∈ grid (a.mdl.pairs u) ↔
      (fun i => (z i).1) ∈ grid (a.mdl.digits u) ∧
      (fun i => (z i).2) ∈ grid (a.mdl.digits u) := by
    simp only [mem,Model.pairs,Params.sqr,mem_product,forall_and,Model.digits]
  simp only [eq,a.top_mem]
  tauto

def window (σ : Fin h → ℤ) (s R : Fin h → ℕ) (i : Fin h) :=
  win a.b (σ i) (a.len s i) (a.len R i)

def undo (σ : Fin h → ℤ) (s x : Fin h → ℕ) (i : Fin h) :=
  a.len s i - 1 - orient a.b (σ i) (x i)

theorem regular_window (σ) {s R} (hr : R ∈ grid a.mdl.plans) (hle : s ≤ R) :
    Regular a.b (a.window σ s R) := by
  intro i
  obtain ⟨hi,he⟩ := win_size (σ i) (a.len_le s i) (a.len_anti (hle i)) (a.len_pos hr i)
  exact ⟨hi,he.symm ▸ a.allowed hr i,he.symm ▸ a.length_lb hr i⟩

theorem window_bij (σ) {s R : Fin h → ℕ} (hr : R ∈ grid a.mdl.plans) (hle : s ≤ R) :
    (∀ w ∈ grid (a.mdl.digits R), a.move σ s w ∈ grid (a.window σ s R) ∧
      a.undo σ s (a.move σ s w) = w) ∧
    (∀ x ∈ grid (a.window σ s R), a.undo σ s x ∈ grid (a.mdl.digits R) ∧
      a.move σ s (a.undo σ s x) = x) := by
  constructor
  · intro w hw
    have hh (i) := win_in (σ i) (a.len_le s i) (a.len_anti (hle i))
      (mem_range.mp (mem.mp hw i))
    exact ⟨mem.mpr fun i => (hh i).1,funext fun i => (hh i).2⟩
  · intro x hx
    have hh (i) := win_out (σ i) (a.len_le s i) (a.len_anti (hle i))
      (a.len_pos hr i) (mem.mp hx i)
    exact ⟨mem.mpr fun i => mem_range.mpr (hh i).1,funext fun i => (hh i).2⟩

theorem window_sum (σ) {s R : Fin h → ℕ} (hr : R ∈ grid a.mdl.plans) (hle : s ≤ R)
    (f : (Fin h → ℕ) → ℝ) :
    (∑ w ∈ grid (a.mdl.digits R), f w) =
    ∑ x ∈ grid (a.window σ s R), f (a.undo σ s x) := by
  obtain ⟨hu,hv⟩ := a.window_bij σ hr hle
  exact sum_bij' (fun w _ => a.move σ s w) (fun x _ => a.undo σ s x)
    (fun _ h => (hu _ h).1) (fun _ h => (hv _ h).1)
    (fun _ h => (hu _ h).2) (fun _ h => (hv _ h).2)
    (fun _ h => congrArg f (hu _ h).2.symm)

theorem window_card (σ) {s R : Fin h → ℕ} (hr : R ∈ grid a.mdl.plans) (hle : s ≤ R) :
    (grid (a.window σ s R)).card = (grid (a.mdl.digits R)).card := by
  obtain ⟨hu,hv⟩ := a.window_bij σ hr hle
  exact (card_bij' (fun w _ => a.move σ s w) (fun x _ => a.undo σ s x)
    (fun _ h => (hu _ h).1) (fun _ h => (hv _ h).1)
    (fun _ h => (hu _ h).2) (fun _ h => (hv _ h).2)).symm

end Cfg
end SpherePC
end
end SphMS

