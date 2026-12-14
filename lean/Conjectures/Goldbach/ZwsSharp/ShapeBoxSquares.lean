import Conjectures.Goldbach.ZwsSharp.SamplingTracks

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: ShapeBoxMark, ShapeBoxGrid, ShapeBoxFamily, ShapeBoxApprox, ShapeBoxErrors, ShapeBoxSquares. Grouped and scoped for this proof. -/
/- ShapeBoxMark.lean -/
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


/- ShapeBoxGrid.lean -/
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


/- ShapeBoxFamily.lean -/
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


/- ShapeBoxApprox.lean -/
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


/- ShapeBoxErrors.lean -/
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


/- ShapeBoxSquares.lean -/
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
