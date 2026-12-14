import Conjectures.Goldbach.ZwsSpectral.BoxDataGroup
import Conjectures.Goldbach.ZwsSpectral.SamplingSectionsGroup
import Conjectures.Goldbach.ZwsSpectral.PrimeLawFactorsGroup
import Mathlib.MeasureTheory.Integral.DominatedConvergence

-- Adapted and regrouped from Zhe Wei (nabla), Higgsinos/goldbach, commit
-- 8e970333c7954715e4d7825edcc587d08663c950, chen-spectral/lean/SpectralChen.
-- Apache License 2.0. This port uses local options and explicit proof steps.

-- ShapeBoxMark.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes Finset Real
open scoped Classical

def δ (i : ℕ) := 1/((i:ℝ)+2)
theorem δ_pos (i : ℕ) : 0 < δ i := by unfold δ; positivity
theorem δ_le (i : ℕ) : δ i ≤ 4/5 := by
  rw [δ,div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) i]

variable {i N m p u : ℕ} {F : Form} {C : ℝ}

theorem rough (hN : 2 ≤ N) (hp : 0 < p) :
    δ i ≤ len N p ↔ (N:ℝ) ^ δ i ≤ p := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hq : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [len,le_div_iff₀ (log_pos hn),mul_comm,rpow_def_of_pos (by linarith),← log_le_log_iff (exp_pos _) hq,log_exp]

def Good (i N u : ℕ) : Prop :=
  u.primeFactorsList.Nodup ∧ 1 ≤ u.primeFactorsList.length ∧
    u.primeFactorsList.length ≤ i ∧ ∀ p ∈ u.primeFactorsList, δ i ≤ len N p

def coeff (i N : ℕ) (F : Form) (x : ℝ) (u : ℕ) :=
  if Good i N u then F (x :: lengths N u) / ((u.primeFactorsList.length:ℝ)+1) else 0

def Bad (i N m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (N:ℝ)^δ i ≤ p ∧ p^2 ∣ m

theorem coeff_size (hf : Control F (i+1) C) {x : ℝ} (hx : 0 ≤ x) (u : ℕ) :
    |coeff i N F x u| ≤ C := by
  unfold coeff
  split
  next h =>
    have hn : (x::lengths N u).length ≤ i+1 := by
      rw [List.length_cons]
      exact Nat.succ_le_succ ((lengths_size N u).trans h.2.2.1)
    have hp : ∀ t ∈ x::lengths N u, 0 ≤ t := by
      rw [List.forall_mem_cons]
      exact ⟨hx,lengths_nonneg⟩
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < u.primeFactorsList.length+1)]
    exact (div_le_self (abs_nonneg _) (by simp)).trans (hf.size _ hn hp)
  simpa using zero_le_one.trans hf.pos

theorem coeff_good {x : ℝ} (h : coeff i N F x u ≠ 0) : Good i N u := by
  by_contra he
  exact h (by simp [coeff,he])

theorem Good.large (h : Good i N u) (hN : 2 ≤ N) : (N:ℝ)^δ i ≤ u := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h.2.1)
  have hu : u ≠ 0 := by rintro rfl; simp at hp
  have hq := (Nat.mem_primeFactorsList hu).mp hp
  exact ((rough hN hq.1.pos).mp (h.2.2.2 p hp)).trans
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hu) hq.2))

theorem mark (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m) :
    m.primeFactorsList.Perm (p :: (m/p).primeFactorsList) := by
  have hq := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
  simpa only [Nat.mul_div_cancel' hd,Nat.primeFactorsList_prime hp,List.singleton_append]
    using Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne'

theorem active_row (hN : 2 ≤ N) (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m)
    (hr : δ i ≤ len N p) (hu : Good i N (m/p)) :
    m.primeFactorsList.length ≤ i+1 ∧
    (∀ q ∈ m.primeFactorsList, δ i ≤ len N q) ∧
    (compactRow i N m ∧ ¬m.Prime ∨ Bad i N m) := by
  have he := mark hm hp hd
  have hl : m.primeFactorsList.length = (m/p).primeFactorsList.length + 1 := he.length_eq
  have hk := hu.2.2.1
  have ht := hu.2.1
  have hy : m.primeFactorsList.length ≤ i+1 := by omega
  have hs (q) (hq : q ∈ m.primeFactorsList) : δ i ≤ len N q := by
    rcases List.mem_cons.mp (he.mem_iff.mp hq) with rfl|h
    · exact hr
    exact hu.2.2.2 _ h
  refine ⟨hy,hs,?_⟩
  by_cases hx : p ∈ (m/p).primeFactorsList
  · right
    have hq := Nat.div_pos (Nat.le_of_dvd hm hd) hp.pos
    obtain ⟨a,ha⟩ := ((Nat.mem_primeFactorsList hq.ne').mp hx).2
    refine ⟨p,hp,(rough hN hp.pos).mp hr,a,?_⟩
    rw [sq,mul_assoc,← ha,Nat.mul_div_cancel' hd]
  · left
    refine ⟨⟨he.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx,hu.1⟩),hy,hs⟩,?_⟩
    rw [prime_iff_length]
    omega

theorem marked_row (hm : 0 < m) (hc : compactRow i N m) (hn : ¬m.Prime)
    (hp : p.Prime) (hd : p ∣ m) :
    Good i N (m/p) ∧ (len N p :: lengths N (m/p)).Perm (lengths N m) := by
  have he := mark hm hp hd
  have hl : m.primeFactorsList.length = (m/p).primeFactorsList.length + 1 := he.length_eq
  have hu := (List.nodup_cons.mp (he.nodup_iff.mp hc.1)).2
  have ht := hc.2.1
  rw [prime_iff_length] at hn
  refine ⟨⟨hu,by omega,by omega,fun q hq =>
    hc.2.2 q (he.mem_iff.mpr (List.mem_cons_of_mem _ hq))⟩,?_⟩
  simp only [lengths,hc.1.dedup,hu.dedup]
  exact (he.map _).symm

theorem primes_compact (hN : 1024 ≤ N) (hm : m ∈ center N) (hp : m.Prime) :
    compactRow i N m := by
  unfold compactRow
  rw [Nat.primeFactorsList_prime hp]
  simp only [List.nodup_singleton,List.length_singleton,List.mem_singleton,true_and]
  exact ⟨by omega,fun _ h => h ▸ (δ_le i).trans (center_log hN hm)⟩

end SpectralChen.ShapeBox
end
end

-- ShapeBoxGrid.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes Finset Real
open scoped Classical

def index (N L p : ℕ) := ⌊len N p * L⌋₊
def value (L k : ℕ) : ℝ := (k:ℝ)/L

def slice (i N L k : ℕ) :=
  (Icc 1 N).filter fun p => δ i ≤ len N p ∧ index N L p = k

variable {i N L k p q m : ℕ} {F : Form} {C : ℝ}

theorem len_mono (N : ℕ) (hp : 1 ≤ p) (h : p ≤ q) : len N p ≤ len N q :=
  div_le_div_of_nonneg_right
    (log_le_log (by exact_mod_cast hp : (0:ℝ) < p) (by exact_mod_cast h))
    (log_natCast_nonneg _)

theorem index_mono (N L : ℕ) (hp : 1 ≤ p) (h : p ≤ q) :
    index N L p ≤ index N L q :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right (len_mono N hp h) (Nat.cast_nonneg L))

theorem index_le (L : ℕ) (hN : 2 ≤ N) (hp : 1 ≤ p) (h : p ≤ N) :
    index N L p ≤ L := by
  have hl := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
  refine (index_mono N L hp h).trans ?_
  simp [index,len,div_self hl.ne']

theorem value_nonneg (L k : ℕ) : 0 ≤ value L k := by unfold value; positivity

theorem close (N p : ℕ) (hL : 0 < L) :
    |value L (index N L p) - len N p| ≤ 1 / (L:ℝ) := by
  have hp : (0:ℝ) < L := by exact_mod_cast hL
  have ht := Nat.floor_le (mul_nonneg (len_nonneg N p) (Nat.cast_nonneg L))
  rw [value,index,abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).mpr ht)),
    neg_sub,sub_le_iff_le_add,← add_div,le_div_iff₀ hp,add_comm]
  exact (Nat.lt_floor_add_one _).le

theorem interval (hN : 2 ≤ N) (h : (slice i N L k).Nonempty) :
    ∃ x y, x ≤ y ∧ y ≤ N ∧ (N:ℝ)^δ i ≤ (x:ℝ)+1 ∧ slice i N L k = Ioc x y := by
  let s := slice i N L k
  let a := s.min' h
  let b := s.max' h
  have ha : a ∈ slice i N L k := min'_mem _ h
  have hb : b ∈ slice i N L k := max'_mem _ h
  have hab : a ≤ b := min'_le _ _ hb
  obtain ⟨ha₁,ha₂,ha₃⟩ := mem_filter.mp ha
  obtain ⟨hb₁,_,hb₃⟩ := mem_filter.mp hb
  have hap := (mem_Icc.mp ha₁).1
  have hbn := (mem_Icc.mp hb₁).2
  refine ⟨a-1,b,by omega,hbn,?_,?_⟩
  · rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel hap]
    exact (rough hN hap).mp ha₂
  ext p
  rw [mem_Ioc]
  constructor
  · intro hp
    have ha' : a ≤ p := min'_le _ _ hp
    have hb' : p ≤ b := le_max' _ _ hp
    omega
  intro hp
  have hp' : a ≤ p := by omega
  have hpp : 1 ≤ p := hap.trans hp'
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpp,hp.2.trans hbn⟩,ha₂.trans (len_mono _ hap hp'),?_⟩
  exact le_antisymm ((index_mono N L hpp hp.2).trans_eq hb₃)
    (ha₃.symm.le.trans (index_mono N L hap hp'))

def piece (i N L k : ℕ) (F : Form) (m : ℕ) :=
  ∑ p ∈ m.primeFactors, if p ∈ slice i N L k then coeff i N F (value L k) (m/p) else 0

def total (i N L : ℕ) (F : Form) (m : ℕ) :=
  ∑ p ∈ m.primeFactors, if δ i ≤ len N p then
    coeff i N F (value L (index N L p)) (m/p) else 0

theorem total_eq (i L : ℕ) (F : Form) (hN : 2 ≤ N) (hm : m ∈ center N) :
    total i N L F m = ∑ k ∈ range (L+1), piece i N L k F m := by
  unfold total piece
  rw [sum_comm (s:=range _)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hp,hd,hm'⟩ := Nat.mem_primeFactors.mp hp
  have hpn := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm') hd).trans (mem_center.mp hm).1.le
  have hs : index N L p ∈ range (L+1) := mem_range.mpr (Nat.lt_succ_of_le (index_le L hN hp.pos hpn))
  rw [sum_eq_single_of_mem _ hs]
  · simp only [slice,mem_filter,mem_Icc,show 1 ≤ p from hp.pos,hpn,true_and,and_true]
  intro j _ hj
  simp [slice,Ne.symm hj]

end SpectralChen.ShapeBox
end
end

-- ShapeBoxFamily.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes Finset Real
open scoped Classical

variable {i N L k p q m : ℕ} {F : Form} {C : ℝ}

def budget (i : ℕ) (C : ℝ) := ((i:ℝ)+1)*C

theorem budget_ge (i : ℕ) (h : 1 ≤ C) : C ≤ budget i C :=
  le_mul_of_one_le_left (by linarith) (by simp)

theorem card_le (h : m.primeFactorsList.length ≤ i+1) :
    (m.primeFactors.card:ℝ) ≤ (i:ℝ)+1 := by
  have ha := (List.toFinset_card_le (l:=m.primeFactorsList)).trans h
  rw [Nat.toFinset_factors] at ha
  exact_mod_cast ha

theorem sum_bound (hf : Control F (i+1) C) (hN : 2 ≤ N)
    (x : ℕ → ℝ) (hx : ∀ p, 0 ≤ x p)
    (P : ℕ → Prop) [DecidablePred P] (hr : ∀ p, P p → δ i ≤ len N p)
    (m : ℕ) :
    |∑ p ∈ m.primeFactors, if P p then coeff i N F (x p) (m/p) else 0| ≤ budget i C ∧
    ((∑ p ∈ m.primeFactors, if P p then coeff i N F (x p) (m/p) else 0) ≠ 0 →
      (∀ q : ℕ, q.Prime → q ∣ m → (N:ℝ)^δ i ≤ q) ∧
      (compactRow i N m ∧ ¬m.Prime ∨ Bad i N m)) := by
  have hn := zero_le_one.trans hf.pos
  by_cases he : (∑ p ∈ m.primeFactors, if P p then coeff i N F (x p) (m/p) else 0) = 0
  · rw [he]
    exact ⟨by rw [abs_zero]; exact hn.trans (budget_ge _ hf.pos),fun h => (h rfl).elim⟩
  obtain ⟨p,hp,hc⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨hp,hd,hm⟩ := Nat.mem_primeFactors.mp hp
  split at hc
  next ht =>
    obtain ⟨h₁,h₂,h₃⟩ := active_row hN (Nat.pos_of_ne_zero hm) hp hd (hr p ht) (coeff_good hc)
    refine ⟨(abs_sum_le_sum_abs _ _).trans ?_,fun _ => ⟨fun q hq hu =>
      (rough hN hq.pos).mp (h₂ q ((Nat.mem_primeFactorsList hm).mpr ⟨hq,hu⟩)),h₃⟩⟩
    refine (sum_le_sum (g:=fun _ => C) fun t _ => ?_).trans ?_
    · split
      · exact coeff_size hf (hx t) _
      · simpa using hn
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_le h₁) hn
  exact (hc rfl).elim

theorem piece_shape (hN : 2 ≤ N) (hf : Control F (i+1) C) (k L : ℕ) :
    IsBox N (δ i) (budget i C) (piece i N L k F) := by
  have h := sum_bound hf hN (fun _ => value L k) (fun _ => value_nonneg _ _)
    (fun p => p ∈ slice i N L k) (fun _ h => (mem_filter.mp h).2.1)
  refine ⟨fun m _ => (h m).1,fun m _ hm => ((h m).2 hm).1,?_⟩
  by_cases he : (slice i N L k).Nonempty
  · right
    obtain ⟨x,y,hx,hy,hz,hs⟩ := interval hN he
    refine ⟨x,y,coeff i N F (value L k),hx,hy,hz,fun u _ =>
      ⟨(coeff_size hf (value_nonneg _ _) _).trans (budget_ge i hf.pos),
        fun hu => (coeff_good hu).large hN⟩,?_⟩
    intro m hm
    have hm' : m ≠ 0 := by
      intro he
      have := (mem_center.mp hm).2.1
      omega
    rw [piece,← sum_filter,rectangle,hs]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [mem_filter,Nat.mem_primeFactors,hm',ne_eq,not_false_eq_true,true_and,and_comm]
  left
  refine ⟨0,0,le_rfl,Nat.zero_le _,fun m _ => ?_⟩
  simp [piece,not_nonempty_iff_eq_empty.mp he,single]

theorem prime_box (hN : 1024 ≤ N) (i : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    IsBox N (δ i) B (single 0 N) := by
  refine ⟨fun m _ => ?_,fun m hm he p hp hd => ?_,
    Or.inl ⟨0,N,Nat.zero_le _,le_rfl,fun _ _ => rfl⟩⟩
  · unfold single
    split
    · rwa [abs_one]
    · rw [abs_zero]; exact zero_le_one.trans hB
  unfold single at he
  split at he
  next h =>
    have ht := (primes_compact (i:=i) hN hm h.2).2.2
    exact (rough (by omega) hp.pos).mp (ht p ((Nat.mem_primeFactorsList h.2.ne_zero).mpr ⟨hp,hd⟩))
  exact (he rfl).elim

end SpectralChen.ShapeBox
end
end

-- ShapeBoxApprox.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes Finset Real
open scoped Classical

variable {i N L m : ℕ} {F : Form} {C : ℝ}

def approximation (i N L : ℕ) (F : Form) (m : ℕ) :=
  F [1] * single 0 N m + total i N L F m

theorem on_row (hf : Stable F) (hc : Control F (i+1) C)
    (hL : 0 < L) (hm : 1 < m) (hr : compactRow i N m) (hn : ¬m.Prime) :
    |F (lengths N m) - total i N L F m| ≤ C / L := by
  let n : ℝ := m.primeFactorsList.length
  have he : (m.primeFactors.card:ℝ) = n := by
    rw [← Nat.toFinset_factors,List.toFinset_card_of_nodup hr.1]
  have hp : 0 < n := by
    unfold n
    exact_mod_cast (List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr hm))
  have hs (x : ℝ) : (∑ _p ∈ m.primeFactors, x/n) = x := by
    rw [sum_const,nsmul_eq_mul,he,mul_div_cancel₀ _ hp.ne']
  rw [total,← hs (F _),← hs (C / L),← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro p h
  obtain ⟨h₁,h₂,h₃⟩ := Nat.mem_primeFactors.mp h
  have ht : δ i ≤ len N p := hr.2.2 p ((Nat.mem_primeFactorsList h₃).mpr ⟨h₁,h₂⟩)
  obtain ⟨hu,hl⟩ := marked_row (by omega) hr hn h₁ h₂
  have hn' : ((m/p).primeFactorsList.length:ℝ)+1 = n := by
    unfold n
    exact_mod_cast ((mark (by omega) h₁ h₂).length_eq.symm :
      (m/p).primeFactorsList.length+1 = m.primeFactorsList.length)
  simp only [ht,ite_true,coeff,hu,hn',← hf.perm hl]
  rw [← sub_div,abs_div,abs_of_pos hp,abs_sub_comm]
  have hl' : (lengths N (m/p)).length < i+1 :=
    Nat.lt_succ_of_le ((lengths_size _ _).trans hu.2.2.1)
  refine div_le_div_of_nonneg_right ((hc.change _ hl' lengths_nonneg _ _ (value_nonneg _ _)
    (len_nonneg _ _)).trans ?_) hp.le
  exact (mul_le_mul_of_nonneg_left (close _ _ hL) (zero_le_one.trans hc.pos)).trans_eq
    (by ring)

theorem approximation_error (hf : Stable F) (hc : Control F (i+1) C)
    (hL : 0 < L) (hN : 1024 ≤ N) (hm : m ∈ center N) :
    |sample i F N m - approximation i N L F m| ≤
      C / L + if Bad i N m then budget i C else 0 := by
  have hn := center_gt_one (by omega) hm
  have hp : 0 < m := by omega
  have hu := sum_bound hc (show 2 ≤ N by omega)
    (fun p => value L (index N L p)) (fun _ => value_nonneg _ _)
    (fun p => δ i ≤ len N p) (fun _ h => h) m
  have hb := zero_le_one.trans hc.pos
  have hb' := hb.trans (budget_ge i hc.pos)
  have hc' : 0 ≤ C / (L:ℝ) := by positivity
  have hd : 0 ≤ if Bad i N m then budget i C else 0 := by split; exact hb'; exact le_rfl
  have ho : m ∈ Ioc 0 N := mem_Ioc.mpr ⟨hp,(mem_center.mp hm).1.le⟩
  by_cases h : m.Prime
  · have ht : total i N L F m = 0 := by
      refine sum_eq_zero fun p hq => ?_
      obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hq
      have he : p = m := (Nat.dvd_prime h).mp h₂ |>.resolve_left h₁.ne_one
      have h₀ : ¬Good i N 1 := by simp [Good]
      simp [he,Nat.div_self hp,coeff,h₀]
    simp only [sample,restrictTo,primes_compact (i:=i) hN hm h,ite_true,lengths_prime h,
      hf.prime _ (center_log hN hm),approximation,single,ho,h,and_self,mul_one,ht,add_zero,
      sub_self,abs_zero]
    exact add_nonneg hc' hd
  simp only [sample,restrictTo,approximation,single,h,and_false,ite_false,mul_zero,zero_add]
  by_cases hr : compactRow i N m
  · simp only [hr,ite_true]
    exact (on_row hf hc hL hn hr h).trans (le_add_of_nonneg_right hd)
  simp only [hr,ite_false,zero_sub,abs_neg]
  by_cases ht : total i N L F m = 0
  · rw [ht,abs_zero]
    exact add_nonneg hc' hd
  have hd' := ((hu.2 ht).2.resolve_left (fun he => hr he.1))
  simp only [hd',ite_true]
  exact hu.1.trans (le_add_of_nonneg_left hc')

end SpectralChen.ShapeBox
end
end

-- ShapeBoxErrors.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes LargeSieve Finset Real
open scoped Classical ComplexConjugate

variable {N Q : ℕ}

theorem weighted_add (S : Star N Q) (f g : ℕ → ℝ) :
    weightedError S (fun m => f m + g m) 2 ≤ weightedError S f 2 + weightedError S g 2 := by
  have h := weighted_family S (fun m => f m + g m) (range 2)
    (fun j => if j = 0 then f else g) (by simp [sum_range_succ]) 2
  simpa [sum_range_succ] using h

theorem weighted_smul (S : Star N Q) (f : ℕ → ℝ) (c : ℝ) :
    weightedError S (fun m => c * f m) 2 = |c| * weightedError S f 2 := by
  have ha : amplitude S (fun m => c * f m) = c * amplitude S f := by
    simp only [amplitude,Complex.ofReal_mul,mul_assoc,← mul_sum]
    rw [mul_left_comm,Complex.re_ofReal_mul,mul_div_assoc]
  have he (q : ℕ) : residual S (fun m => c * f m) q = c * residual S f q := by
    unfold Boxes.residual
    simp only [ha,← mul_ite_zero,← mul_sum]
    split <;> ring
  rw [weightedError,weightedError,mul_sum]
  exact sum_congr rfl fun q _ => by rw [he,abs_mul,mul_left_comm]

def size (N : ℕ) (f : ℕ → ℝ) := ∑ m ∈ center N, |f m|

def shifted (N : ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ center N, |f m| * tau (N-m)^3

theorem residual_le (hN : 2 ≤ N) (S : Star N Q) (f : ℕ → ℝ) (q : ℕ) :
    |residual S f q| ≤
      (∑ m ∈ center N, if q ∣ N-m then |f m| else 0) + 2 * size N f / q.totient := by
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hN)
    unfold volume
    positivity
  have ha := amplitude_bound S f (C:=size N f / volume N) hN
    (by rw [div_mul_cancel₀ _ hv.ne']; exact le_rfl)
  have hc : |if S.r ∣ q then volume N * amplitude S f else 0| ≤ size N f := by
    split
    · rw [abs_mul,abs_of_pos hv,mul_comm]
      exact (le_div_iff₀ hv).mp ha
    · simp only [abs_zero,size]; positivity
  rw [Boxes.residual]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · simpa only [apply_ite abs,abs_zero] using
      abs_sum_le_sum_abs (fun m => if q ∣ N-m then f m else 0) (center N)
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg q.totient : (0:ℝ) ≤ q.totient)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (Nat.cast_nonneg _)
  rw [two_mul]
  exact add_le_add (abs_sum_le_sum_abs _ _) hc

theorem progression_sum (f : ℕ → ℝ) (N : ℕ) :
    (∑ q ∈ moduli N, tau q^2 * ∑ m ∈ center N, if q ∣ N-m then |f m| else 0)
      ≤ shifted N f := by
  simp only [mul_sum,mul_ite_zero]
  rw [sum_comm]
  refine sum_le_sum fun m hm => ?_
  have hn : N-m ≠ 0 := by have := (mem_center.mp hm).1; omega
  rw [← sum_filter,← sum_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hs : (moduli N).filter (fun q => q ∣ N-m) ⊆ (N-m).divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hn⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (sum_le_sum (g:=fun _ => tau (N-m)^2) ?_).trans ?_
  · intro q hq
    have hd := (Nat.mem_divisors.mp hq).1
    apply pow_le_pow_left₀ (tau_nonneg _)
    unfold tau
    exact Nat.cast_le.mpr (card_le_card (fun d hd' => Nat.mem_divisors.mpr
      ⟨dvd_trans (Nat.mem_divisors.mp hd').1 hd,hn⟩))
  rw [sum_const,nsmul_eq_mul,tau]
  exact le_of_eq (by ring)

theorem harmonic_sum (N : ℕ) :
    (∑ q ∈ moduli N, tau q^2 / (q.totient:ℝ)) ≤ (1+log N)^8 := by
  refine le_trans ?_ (tau_harmonic N 3)
  have hmod : moduli N ⊆ Icc 1 N := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hmod
    (fun q _ _ => div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)))
  refine sum_le_sum fun q hq => ?_
  have hp : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hp
  have he : (q:ℝ) ≤ tau q * q.totient := by unfold tau; exact_mod_cast totient_card_lower q
  rw [div_le_div_iff₀ ht (by exact_mod_cast hp : (0:ℝ) < q)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (tau q))]

theorem weighted_le (hN : 2 ≤ N) (S : Star N Q) (f : ℕ → ℝ) :
    weightedError S f 2 ≤ shifted N f + 2 * size N f * (1+log N)^8 := by
  unfold weightedError
  refine (sum_le_sum fun q _ => mul_le_mul_of_nonneg_left
    (residual_le hN S f q) (sq_nonneg _)).trans ?_
  simp only [mul_add,sum_add_distrib]
  refine add_le_add (progression_sum _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic_sum N)
    (show 0 ≤ 2 * size N f by unfold size; positivity))
  rw [mul_sum]
  exact sum_le_sum fun q _ => le_of_eq (by unfold tau; ring)

end SpectralChen.ShapeBox
end
end

-- ShapeBoxSquares.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open Wave SpectralChen.Matrix Boxes LargeSieve Finset Real
open scoped Classical

variable {i N : ℕ} {Z W : ℝ}

def badSet (i N : ℕ) := (center N).filter (Bad i N)

theorem bad_count (i : ℕ) (hN : 5 ≤ N) :
    ((badSet i N).card : ℝ) ≤ (N:ℝ) / (N:ℝ)^δ i * (1+log N) := by
  let s := (Icc 1 N).filter fun p : ℕ => (N:ℝ)^δ i ≤ p
  let A (p : ℕ) := (Ioc 0 N).filter fun m => p^2 ∣ m
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hs : badSet i N ⊆ s.biUnion A := by
    intro m hm
    obtain ⟨hm,p,hp,hr,hd⟩ := mem_filter.mp hm
    have hu := center_gt_one hN hm
    have hv := (mem_center.mp hm).1.le
    have hq := Nat.le_of_dvd (by omega : 0 < m) hd
    have hl : p ≤ N := by nlinarith [hp.pos]
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hl⟩,hr⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hv⟩,hd⟩⟩
  have hc : (badSet i N).card ≤ ∑ p ∈ s, (A p).card :=
    (card_le_card hs).trans card_biUnion_le
  have hd : (0:ℝ) < (N:ℝ)^δ i := by positivity
  refine (Nat.cast_le (α:=ℝ)).mpr hc |>.trans ?_
  rw [Nat.cast_sum]
  have hh : (∑ p ∈ s, (1:ℝ)/p) ≤ 1+log N := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => by positivity)).trans ?_
    simpa using tau_harmonic N 0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (N:ℝ)/(N:ℝ)^δ i))
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨_,hr⟩ := mem_filter.mp hp
  have hp' := hd.trans_le hr
  unfold A
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  have hq : ((N/(p^2):ℕ):ℝ) * (p:ℝ)^2 ≤ N := by
    exact_mod_cast Nat.div_mul_le_self N (p^2)
  refine ((le_div_iff₀ (pow_pos hp' 2)).mpr hq).trans ?_
  rw [div_mul_div_comm,mul_one,sq]
  exact div_le_div_of_nonneg_left hn.le (mul_pos hd hp') (mul_le_mul_of_nonneg_right hr hp'.le)

theorem frame_square (i : ℕ) (h : Frame N Z ((N:ℝ)^powerIndex (δ i))) :
    ((N:ℝ)^powerIndex (δ i))^8 ≤ (N:ℝ)^δ i := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast h.npos
  rw [← rpow_natCast _ 8,← rpow_mul (by positivity)]
  apply rpow_le_rpow_of_exponent_le hn
  have hd := δ_pos i
  have he := min_le_left (δ i / 2000) Mixed.exponent
  unfold powerIndex
  push_cast
  linarith

theorem small_set (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i) :
    ((badSet i N).card:ℝ) * W^3 ≤ (N:ℝ) / Z^3 := by
  have hw := h.wpos
  have hz := h.zpos
  have hd : 0 < (N:ℝ)^δ i := (pow_pos hw 8).trans_le hr
  have hb := bad_count i (show 5 ≤ N by have := h.hn; omega)
  refine (mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left
    h.log_one (by positivity))) (pow_pos hw 3).le).trans ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hd (pow_pos hz 3)]
  have hu : Z^4 * W^3 ≤ (N:ℝ)^δ i := by
    refine le_trans ?_ hr
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le h.zw 4) (pow_pos hw 3).le).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h.wone (by decide)
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

end SpectralChen.ShapeBox
end
end

-- ShapeBoxTail.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes LargeSieve Finset Real
open scoped Classical

variable {N Q i L : ℕ} {Z W C : ℝ} {F : Form}

def remainder (i N L : ℕ) (F : Form) (m : ℕ) :=
  sample i F N m - approximation i N L F m

private theorem weighted_sum {f g : ℕ → ℝ}
    (hf : ∀ m ∈ center N, |f m| ≤ C / L + if Bad i N m then budget i C else 0)
    (hc : 1 ≤ C)
    (hg : ∀ m ∈ center N, 0 ≤ g m ∧ g m ≤ W^3) :
    (∑ m ∈ center N, |f m| * g m) ≤
      (C/L) * (∑ m ∈ center N, g m) + budget i C * ((badSet i N).card * W^3) := by
  have hn := (zero_le_one.trans hc).trans (budget_ge i hc)
  refine (sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hf m hm) (hg m hm).1).trans ?_
  simp only [add_mul,sum_add_distrib,← mul_sum]
  apply add_le_add le_rfl
  simp only [ite_mul,zero_mul,← sum_filter,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hn
  exact (sum_le_sum fun m hm => (hg m (mem_filter.mp hm).1).2).trans_eq
    (by rw [sum_const,nsmul_eq_mul]; rfl)

theorem frame_eight (h : Frame N Z W) : (1+log N)^8 ≤ Z^2 := by
  rw [show 8 = 4*2 by decide,pow_mul]
  exact pow_le_pow_left₀ (by positivity) h.hsum 2

theorem size_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) :
    size N (remainder i N L F) ≤ (C+budget i C) * N / Z^3 := by
  have hb := hc.pos
  have hn := zero_le_one.trans hb
  have hz := h.zpos
  have hL : (0:ℝ) < L := (pow_pos hz 3).trans_le hl
  have hp : 0 < L := by exact_mod_cast hL
  have ht := weighted_sum (f:=remainder i N L F)
    (fun _ hm => approximation_error hf hc hp hN hm) hb (g:=fun _ => 1)
    (fun _ _ => ⟨zero_le_one,one_le_pow₀ h.wone⟩)
  simp only [mul_one,sum_const,nsmul_eq_mul] at ht
  have hs : ((center N).card:ℝ) ≤ N :=
    Nat.cast_le.mpr ((card_le_card (show center N ⊆ range N from filter_subset _ _)).trans_eq
      (card_range N))
  exact ht.trans ((add_le_add (mul_le_mul (div_le_div_of_nonneg_left hn (pow_pos hz 3) hl)
    hs (Nat.cast_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left (small_set h hr) (hn.trans (budget_ge _ hb)))).trans_eq (by ring))

theorem shifted_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) :
    shifted N (remainder i N L F) ≤ (C+budget i C) * N / Z := by
  have hb := hc.pos
  have hn := zero_le_one.trans hb
  have hz := h.zpos
  have hL : (0:ℝ) < L := (pow_pos hz 3).trans_le hl
  have hp : 0 < L := by exact_mod_cast hL
  have hs : center N ⊆ Icc 1 N := fun m hm => mem_Icc.mpr
    ⟨(center_gt_one (by omega) hm).le,(mem_center.mp hm).1.le⟩
  have ht := weighted_sum (f:=remainder i N L F)
    (fun _ hm => approximation_error hf hc hp hN hm) hb (g:=fun m => tau (N-m)^3)
    (fun m hm => by
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hs (reflect_center hm))
      exact ⟨pow_nonneg (tau_nonneg _) _,pow_le_pow_left₀ (tau_nonneg _) (h.ht _ h₁ h₂) _⟩)
  have hu : (∑ m ∈ center N, tau (N-m)^3) ≤ N * Z^2 := by
    refine (reflect_sum N (fun _ m => tau m ^ 3)).le.trans ?_
    refine (sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => pow_nonneg (tau_nonneg _) _)).trans ?_
    exact (tau_moment N 3).trans (mul_le_mul_of_nonneg_left (frame_eight h) (Nat.cast_nonneg _))
  have hv := (small_set h hr).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz
    (le_self_pow₀ h.zone (by decide : (3:ℕ) ≠ 0)))
  refine ht.trans ((add_le_add (mul_le_mul (div_le_div_of_nonneg_left hn (pow_pos hz 3) hl)
    hu (sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) _) (by positivity))
    (mul_le_mul_of_nonneg_left hv (hn.trans (budget_ge _ hb)))).trans_eq ?_)
  field_simp

theorem remainder_bound (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hl : Z^3 ≤ L) (hf : Stable F) (hc : Control F (i+1) C) (S : Star N Q) :
    weightedError S (remainder i N L F) 2 ≤ 3 * (C+budget i C) * N / Z := by
  have hz := h.zpos
  refine (weighted_le (by omega) S _).trans ?_
  refine (add_le_add (shifted_bound hN h hr hl hf hc) (mul_le_mul
    (mul_le_mul_of_nonneg_left (size_bound hN h hr hl hf hc) (by norm_num : (0:ℝ) ≤ 2))
    (frame_eight h) (by positivity) ?_)).trans_eq ?_
  · have hn := zero_le_one.trans hc.pos
    have := hn.trans (budget_ge i hc.pos)
    positivity
  field_simp
  ring

end SpectralChen.ShapeBox
end
end

-- ShapeBoxEstimate.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes LargeSieve Finset Real Filter
open scoped Classical Topology

variable {N Q i L : ℕ} {Z W C : ℝ} {F : Form}

def allowance (i : ℕ) (C : ℝ) (F : Form) :=
  |F [1]| + 1 + 3*(C+budget i C)

theorem allowance_pos (hf : Control F (i+1) C) : 0 < allowance i C F := by
  have hn := zero_le_one.trans hf.pos
  have := hn.trans (budget_ge i hf.pos)
  unfold allowance
  positivity

theorem box_sum (hN : 1024 ≤ N) (h : Frame N Z W) (hr : W^8 ≤ (N:ℝ)^δ i)
    (hf : Stable F) (hc : Control F (i+1) C) (S : Star N Q)
    (he : ∀ f, IsBox N (δ i) (budget i C) f → weightedError S f 2 ≤ (N:ℝ) / Z^5) :
    weightedError S (sample i F N) 2 ≤ allowance i C F * N / Z := by
  let L := ⌊Z^3⌋₊ + 1
  have hz := h.zpos
  have hl : Z^3 ≤ (L:ℝ) := by
    rw [show L = _ + 1 from rfl,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hl' : ((L+1:ℕ):ℝ) ≤ Z^4 := by
    simp only [L,Nat.cast_add,Nat.cast_one]
    have hb : 1 ≤ Z^3 := one_le_pow₀ h.zone
    have ha := mul_le_mul_of_nonneg_left h.hz (pow_pos hz 3).le
    linarith only [Nat.floor_le (pow_pos hz 3).le,hb,ha]
  have h₁ : weightedError S (total i N L F) 2 ≤ (N:ℝ) / Z := by
    refine (weighted_family S _ (range (L+1)) (fun k => piece i N L k F)
      (fun m hm => total_eq i L F (by omega) hm) 2).trans ?_
    refine (sum_le_sum fun k _ => he _ (piece_shape (by omega) hc k L)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    refine (mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ (N:ℝ)/Z^5)).trans_eq ?_
    field_simp
  have h₂ := he _ (prime_box hN i (hc.pos.trans (budget_ge _ hc.pos)))
  have h₃ := h₂.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg N) hz
    (le_self_pow₀ h.zone (by decide : (5:ℕ) ≠ 0)))
  have h₄ := remainder_bound hN h hr hl hf hc S
  have h₅ := weighted_add S (fun m => F [1] * single 0 N m) (total i N L F)
  rw [weighted_smul] at h₅
  have h₆ := h₅.trans (add_le_add (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)) h₁)
  have h₇ := weighted_add S (approximation i N L F) (remainder i N L F)
  have hid : (fun m => approximation i N L F m + remainder i N L F m) = sample i F N := by
    funext m
    rw [remainder,add_sub_cancel]
  rw [hid] at h₇
  exact h₇.trans ((add_le_add h₆ h₄).trans_eq (by unfold allowance; ring))

theorem estimate (h : Uniform) (i : ℕ) (hf : Stable F) {c : ℝ}
    (hm : ∀ᶠ N in evenInfinity, size N (sample i F N) ≤ c * volume N) :
    ∃ (r : ℕ → ℕ) (E : ℕ → ℝ), Tendsto r evenInfinity atTop ∧
      (∀ᶠ N in evenInfinity, |E N| ≤ c) ∧
      Tendsto (normError (error (sample i F) r E)) evenInfinity (𝓝 0) := by
  obtain ⟨b,hb⟩ := hf.bound (i+1)
  obtain ⟨D,S,ht,he⟩ := h 50 2 (δ i) (budget i b) (δ_pos i) (hb.pos.trans (budget_ge _ hb.pos))
  have hi : evenInfinity ≤ (atTop : Filter ℕ) := inf_le_left
  refine ⟨fun N => (S N).r,fun N => amplitude (S N) (sample i F N),ht.mono_left hi,?_,?_⟩
  · filter_upwards [hm,eventually_even_ge 2] with N hN hn
    exact amplitude_bound _ _ hn hN
  have hl := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left hi
  have hpow := (tendsto_pow_atTop (by decide : (8:ℕ) ≠ 0)).comp hl
  apply bounded_zero ((tendsto_const_nhds (x:=2 * allowance i b F)).div_atTop hpow)
  filter_upwards [he.filter_mono hi,(frame_eventually (δ_pos i) 10 (by decide)).filter_mono hi,
    eventually_even_ge 1024] with N hN hh hn
  have hs := box_sum hn hh (frame_square i hh) hf hb (S N)
    (by rw [← pow_mul]; exact hN)
  have hx := log_pos (show 1 < (N:ℝ) by exact_mod_cast (show 1 < N by omega))
  have hu : (N:ℝ)/(2*log N^2) ≤ H N :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (singularSeries_lower N)) (by positivity)
  change |weightedError (S N) (sample i F N) 2 / H N| ≤ 2 * allowance i b F / log N^8
  have hv := H_pos (show 2 ≤ N by omega)
  rw [abs_of_nonneg (by unfold weightedError; positivity)]
  refine (div_le_div₀ (by have := allowance_pos hb; positivity) hs (by positivity) hu).trans_eq ?_
  field_simp

end SpectralChen.ShapeBox
end
end

-- ShapeBox.lean
section
noncomputable section
namespace SpectralChen.ShapeBox
open SpectralChen.Matrix Boxes Filter Finset Real
open scoped Classical Topology

structure Masses : Prop where
  bSq : ∀ i, Tendsto (mass (bTest i)) evenInfinity (𝓝 (shapeSections.bSq i))
  vSq : ∀ i, Tendsto (mass (vTest i)) evenInfinity (𝓝 (shapeSections.vSq i))
  cost : ∀ i, Tendsto (mass (costTest i)) evenInfinity (𝓝 (shapeSections.paid i))
  high : ∀ i, Tendsto (mass (highTest i)) evenInfinity (𝓝 (shapeSections.high i))
  linear : ∀ i, ∃ x, Tendsto (mass (gTest i)) evenInfinity (𝓝 x)

theorem size_le {f : Sample} {x : ℝ} (hm : Tendsto (mass f) evenInfinity (𝓝 x))
    (hp : ∀ N m, 0 ≤ f N m) :
    ∀ᶠ N in evenInfinity, size N (f N) ≤ (x+1)*volume N := by
  filter_upwards [hm.eventually (gt_mem_nhds (show x < x+1 by linarith)),eventually_even_ge 2]
    with N hN hn
  have hv : 0 < volume N := by
    have := log_pos (show 1 < (N:ℝ) by exact_mod_cast hn)
    unfold volume
    positivity
  simp only [size,abs_of_nonneg (hp _ _)]
  exact ((div_lt_iff₀ hv).mp hN).le

theorem distribution (h : Uniform) {F : Form} (hf : Stable F)
    {i : ℕ} {x : ℝ} {f : Sample} (he : sample i F = f)
    (hp : ∀ N m, 0 ≤ f N m) (hm : Tendsto (mass f) evenInfinity (𝓝 x)) :
    Distribution f x := by
  subst f
  obtain ⟨r,E,hr,ha,he⟩ := estimate h i hf (size_le hm hp)
  exact ⟨hm,r,E,x+1,hr,ha,he⟩

theorem prime_distribution (h : Uniform)
    (hm : Tendsto (mass primes) evenInfinity (𝓝 1)) : Distribution primes 1 := by
  have hp (N m) : 0 ≤ primes N m := by
    unfold primes primeWeight
    split <;> norm_num
  have hf : ∀ᶠ N in evenInfinity, IsFamily N (δ 0) 1 0 (primes N) := by
    filter_upwards [eventually_even_ge 1024] with N hN
    refine ⟨{0},fun _ => single 0 N,by simp,fun _ _ => prime_box hN 0 le_rfl,?_⟩
    intro m hm'
    have hmem : m ∈ Ioc 0 N := mem_Ioc.mpr ⟨by
      have := center_gt_one (by omega) hm'
      omega,(mem_center.mp hm').1.le⟩
    simp [primes,primeWeight,single,hmem]
  obtain ⟨r,E,hr,ha,he⟩ := h.estimate primes (δ_pos 0) le_rfl hf (size_le hm hp)
  exact ⟨hm,r,E,1+1,hr,ha,he⟩

theorem progressions (h : Uniform) (hp : Distribution primes 1)
    (hm : Masses) : ProgressionEstimates := by
  have hs (N) : 1 ≤ (reflectedWaves N).s := Wave.ratio_ge
  refine ⟨hp,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · apply distribution h stable_B.square (i:=i) rfl _ (hm.bSq i)
    intro N m
    unfold sample restrictTo
    split <;> positivity
  · apply distribution h stable_V.square (i:=i) rfl _ (hm.vSq i)
    intro N m
    unfold sample restrictTo
    split <;> positivity
  · apply distribution h stable_paid (sample_paid i) _ (hm.cost i)
    intro N m
    unfold costTest restrictTo
    split
    · exact add_nonneg ((reflectedWaves N).G_nonneg _ (hs N)) ((reflectedWaves N).G₂_nonneg _)
    exact le_rfl
  · apply distribution h stable_high (sample_high i) _ (hm.high i)
    intro N m
    unfold highTest restrictTo
    split_ifs <;> positivity
  obtain ⟨x,hx⟩ := hm.linear i
  refine ⟨x,distribution h stable_linear (sample_linear i) ?_ hx⟩
  intro N m
  unfold gTest restrictTo
  split
  · exact (reflectedWaves N).G_nonneg _ (hs N)
  exact le_rfl

end SpectralChen.ShapeBox
end
end

-- ShapeBoxLayers.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Shape ShapeBox SpectralChen.Matrix Filter Finset MeasureTheory
open scoped Classical Topology

theorem center_pool {N n : ℕ} (hn : 5 ≤ N) :
    pool n N 1 = (center N).filter (fun m =>
      m.primeFactorsList.Nodup ∧ m.primeFactorsList.length = n+1) := by
  ext m
  simp only [pool,mem_filter,mem_Icc,mul_one,one_mul,mem_center]
  constructor
  · rintro ⟨_,hd,hl,hc,h₁,h₂⟩
    exact ⟨⟨by omega,h₁,h₂,hc⟩,hd,hl⟩
  rintro ⟨⟨hm,h₁,h₂,hc⟩,hd,hl⟩
  exact ⟨⟨by omega,by omega⟩,hd,hl,hc,h₁,h₂⟩

def finiteLimit (F : Form) (j : ℕ) :=
  ∑ n ∈ range (j+1), ∫ r, layerFunction F j n r ∂cube n

theorem add_layers (F : Form) (j : ℕ) {N : ℕ} (hn : 5 ≤ N) :
    mass (sample j F) N = ∑ n ∈ range (j+1), layerMean F j n N := by
  have he : normFactor N 1 = (Matrix.volume N)⁻¹ := by
    simp [normFactor,Matrix.volume]
  simp only [layerMean,center_pool hn,sum_filter,← mul_sum]
  rw [Matrix.mass,he,div_eq_inv_mul,sum_comm]
  congr 1
  refine sum_congr rfl fun m hm => ?_
  by_cases hc : compactRow j N m
  · have hp := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr (center_gt_one hn hm))
    have hl := hc.2.1
    rw [sum_eq_single_of_mem (m.primeFactorsList.length-1) (mem_range.mpr (by omega))]
    · simp [hc.1,Nat.sub_add_cancel hp]
    intro k _ hk
    simp [show m.primeFactorsList.length ≠ k+1 by omega]
  simp [sample,restrictTo,hc]

theorem LayerLaw.limit (h : LayerLaw) {F : Form} (hf : Stable F) (j : ℕ) :
    Tendsto (mass (sample j F)) evenInfinity (𝓝 (finiteLimit F j)) := by
  have ht : Tendsto (fun N => ∑ n ∈ range (j+1), layerMean F j n N)
      atTop (𝓝 (finiteLimit F j)) :=
    tendsto_finsetSum _ (fun n hn => (h F hf j n (Nat.le_of_lt_succ (mem_range.mp hn))).2)
  refine (ht.mono_left (show evenInfinity ≤ (atTop : Filter ℕ) from inf_le_left)).congr' ?_
  filter_upwards [eventually_even_ge 5] with N hN
  exact (add_layers F j hN).symm

theorem section_eq (j : ℕ) (F : Form) (hi : Integrable (liftShape 1 F) law) :
    sectionMean j (liftShape 1 F) = finiteLimit F j := by
  have hp := hi.indicator (measurable_compactSet j)
  rw [sectionMean,← integral_indicator (measurable_compactSet j)]
  unfold law at hp ⊢
  rw [integral_sum_measure hp]
  have he (n : ℕ) :
      (∫ w, (compactSet j).indicator (liftShape 1 F) w ∂(cube n).map (Prod.mk n)) =
        ∫ r, layerFunction F j n r ∂cube n := by
    have hm : MeasurableEmbedding (Prod.mk n : Stream → Shape.Sample) :=
      MeasurableEmbedding.prodMk_left n MeasurableEmbedding.id
    rw [hm.integral_map]
    rfl
  simp_rw [he]
  refine tsum_eq_sum (s:=range (j+1)) ?_
  intro n hn
  have ht : ¬ n ≤ j := by rw [mem_range] at hn; omega
  simp [layerFunction,compactSet,ht]

theorem prime_layer (h : LayerLaw) :
    Tendsto (mass primes) evenInfinity (𝓝 1) := by
  have hs : finiteLimit (fun _ => 1) 0 = 1 := by
    norm_num [finiteLimit,layerFunction,compactSet,Shape.lengths,liftShape,Shape.residual,cube]
  rw [← hs]
  refine (h.limit (Stable.const 1) 0).congr' ?_
  filter_upwards [eventually_even_ge 1024] with N hN
  apply congrArg (· / Matrix.volume N)
  apply sum_congr rfl
  intro m hm
  have he : compactRow 0 N m ↔ m.Prime := by
    refine ⟨fun hc => prime_iff_length.mpr ?_,primes_compact hN hm⟩
    have hp := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr
      (center_gt_one (by omega) hm))
    have := hc.2.1
    omega
  simp [sample,restrictTo,primes,primeWeight,he]

end SpectralChen.Sampling
end
end

-- ShapeBoxAssembly.lean
section
noncomputable section
namespace SpectralChen.Sampling
open Shape ShapeBox SpectralChen.Matrix Filter MeasureTheory
open scoped Classical Topology

theorem square_lift (F : Form) :
    (fun w => wave F w ^ 2) = liftShape 1 (fun l => F l ^ 2) := by
  ext w
  rw [wave,div_pow,Real.sq_sqrt (residual_nonneg zero_lt_one w),div_eq_inv_mul,liftShape]

theorem cost_form : paid = rowShape := by
  funext l
  simp only [paid,linear,rowShape]
  split
  · rw [← gain_eq,charge,penalty,gain,root]
    ring
  ring

theorem square_mass (h : LayerLaw) {F : Form} (hf : Stable F) (hi : MemLp (wave F) 2 law)
    (j : ℕ) :
    Tendsto (Matrix.mass (sample j (fun l => F l ^ 2))) evenInfinity
      (𝓝 (sectionMean j (fun w => wave F w ^ 2))) := by
  have hp := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mp hi
  rw [square_lift] at hp ⊢
  rw [section_eq _ _ hp]
  exact h.limit hf.square j

theorem LayerLaw.masses (h : LayerLaw) : Masses := by
  constructor
  · exact square_mass h stable_B mem_B
  · exact square_mass h stable_V mem_V
  · intro j
    have hi := rowCost_integrable
    rw [Shape.rowCost_eq,← cost_form] at hi
    change Tendsto (Matrix.mass (costTest j)) evenInfinity (𝓝 (sectionMean j rowCost))
    rw [Shape.rowCost_eq,← cost_form,section_eq _ _ hi,← sample_paid]
    exact h.limit stable_paid j
  · intro j
    have hi := longCost_integrable
    rw [longCost_eq] at hi
    change Tendsto (Matrix.mass (highTest j)) evenInfinity (𝓝 (sectionMean j longCost))
    rw [longCost_eq,section_eq _ _ hi,← sample_high]
    exact h.limit stable_high j
  · intro j
    rw [← sample_linear]
    exact ⟨_,h.limit stable_linear j⟩

theorem LayerLaw.primes (h : LayerLaw) (hu : Boxes.Uniform) :
    Distribution Matrix.primes 1 :=
  prime_distribution hu (prime_layer h)

theorem LayerLaw.progressions (h : LayerLaw) (hu : Boxes.Uniform) :
    ProgressionEstimates :=
  ShapeBox.progressions hu (h.primes hu) h.masses

theorem ExtraLayerLaw.progressions (h : ExtraLayerLaw) (hu : Boxes.Uniform) :
    ProgressionEstimates :=
  (layers_of_extra h).progressions hu

end SpectralChen.Sampling
end
end

-- SamplingTheorem.lean
section
noncomputable section
namespace SpectralChen.Sampling
open MeasureTheory Filter Shape ShapeBox
open scoped Topology Classical

theorem extra_layers : ExtraLayerLaw := by
  intro F hf j n hj
  have hl := path_limit hf hj
  obtain ⟨B,hB⟩ := observations_bounded hf j n hj
  have hm (N : ℕ) : AEStronglyMeasurable (observation F j n N) (cube (n+1)) :=
    (readout_integrable n N 1 _).1.aestronglyMeasurable
  have hi : Integrable (fun _ => B) (cube (n+1)) := integrable_const _
  refine ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm hl) ?_,?_⟩
  · filter_upwards [hl] with r hr
    exact le_of_tendsto hr.norm (hB.mono (fun _ hb => hb r))
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) (Eventually.of_forall hm)
    (hB.mono (fun _ hb => Eventually.of_forall hb)) hi hl
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  exact exact_mean n hN one_pos _

theorem layers : LayerLaw := layers_of_extra extra_layers

end SpectralChen.Sampling
end
end
