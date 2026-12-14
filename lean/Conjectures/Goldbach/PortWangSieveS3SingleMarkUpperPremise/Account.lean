import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Displacement
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Kernels
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Tariff

section

/-! The discrete kernel for a single prime. The input measure can be any
finite regular pool of primes. No independence of successive choices is
required, since the estimate applies to every subset of that pool. -/

noncomputable section
namespace WangS3.Kernel
open Finset
open WangS7.Poly.Transfer

variable {Q S : Finset ℕ} {z w f : ℕ → ℝ} {ε η B a b u v : ℝ}

theorem span (hr : Regular Q z w ε) (hs : S ⊆ Q)
    (hB : 0 < B) (ha : 0 < a) (hab : a ≤ b)
    (he : ε*(1+a) ≤ η*(b-a)) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : ∀ p ∈ S, a ≤ (B-z p)/z p ∧ (B-z p)/z p ≤ b)
    (hf : ∀ p ∈ S, f p ≤ u/(B-z p)+v) :
    (∑ p ∈ S, w p * f p) ≤ (1+η)*(b-a)/a*u/B + (1+η)*(b-a)/(1+a)*v := by
  have hb := ha.trans_le hab
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+b := by positivity
  have hz (p : ℕ) (hp : p ∈ S) : B/(1+b) ≤ z p ∧ z p ≤ B/(1+a) := by
    have hp' := hr.slack.trans_lt (hr.bound p (hs hp)).1
    have hx := hy p hp
    rw [le_div_iff₀ hp',div_le_iff₀ hp'] at hx
    rw [div_le_iff₀ h₂,le_div_iff₀ h₁]
    constructor <;> linarith only [hx.1,hx.2]
  have hw : (∑ p ∈ S, w p) ≤ (1+η)*(b-a)/(1+a) := by
    refine (hr.harmonic S hs (B/(1+b)) (B/(1+a)) (by positivity)
      (div_le_div_of_nonneg_left hB.le h₁ (by linarith only [hab])) hz).trans ?_
    have hq : B/(1+a)/(B/(1+b)) = (1+b)/(1+a) := by field_simp
    rw [hq]
    refine (add_le_add (Real.log_le_sub_one_of_pos (div_pos h₂ h₁))
      (le_rfl : ε ≤ ε)).trans ?_
    field_simp
    linarith only [he]
  calc
    _ ≤ ∑ p ∈ S, w p * (u/(B*a/(1+a))+v) := by
      refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ((hf p hp).trans ?_)
        (hr.nn p (hs hp))
      refine add_le_add (div_le_div_of_nonneg_left hu (by positivity) ?_) le_rfl
      rw [div_le_iff₀ h₁]
      have hp' := (le_div_iff₀ h₁).mp (hz p hp).2
      linarith only [hp']
    _ = (∑ p ∈ S, w p) * (u/(B*a/(1+a))+v) := by rw [sum_mul]
    _ ≤ (1+η)*(b-a)/(1+a)*(u/(B*a/(1+a))+v) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by field_simp

theorem span_grid {N j : ℕ} (hr : Regular Q z w ε) (hs : S ⊆ Q)
    (hB : 0 < B) (hN : 1 ≤ N) (hN' : N ≤ 2000) (hj : j < 800*N)
    (he : ε ≤ 1/10^14) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : ∀ p ∈ S, z p ≤ B/2)
    (hy : ∀ p ∈ S, ⌊((B-z p)/z p)*N⌋₊ = j)
    (hf : ∀ p ∈ S, f p ≤ u/(B-z p)+v) :
    (∑ p ∈ S, w p * f p) ≤ (1+1/10^6)/(j:ℝ)*u/B + (1+1/10^6)/((j:ℝ)+N)*v := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · rw [sum_empty]
    positivity
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h₀ (p : ℕ) (hp : p ∈ S) : 1 ≤ (B-z p)/z p := by
    have hz := hr.slack.trans_lt (hr.bound p (hs hp)).1
    exact (le_div_iff₀ hz).mpr (by linarith only [hx p hp])
  have hj' : 0 < (j:ℝ) := by
    obtain ⟨p,hp⟩ := hne
    have hl : (N:ℝ) ≤ (B-z p)/z p*N := by
      simpa using mul_le_mul_of_nonneg_right (h₀ p hp) hn.le
    have hl' : N ≤ j := by rw [← hy p hp]; exact Nat.le_floor hl
    exact lt_of_lt_of_le hn (by exact_mod_cast hl')
  have jc : (j:ℝ) + N ≤ 1602000 := by
    exact_mod_cast (show j+N ≤ 1602000 by omega)
  have hb : (j:ℝ)/N ≤ ((j:ℝ)+1)/N := by gcongr; linarith
  have he' : ε*(1+(j:ℝ)/N) ≤ 1/10^6*(((j:ℝ)+1)/N-(j:ℝ)/N) := by
    have h₁ := mul_le_mul_of_nonneg_right he (show 0 ≤ (j:ℝ)+N by positivity)
    field_simp
    linarith only [h₁,jc]
  have hcell (p : ℕ) (hp : p ∈ S) :
      (j:ℝ)/N ≤ (B-z p)/z p ∧ (B-z p)/z p ≤ ((j:ℝ)+1)/N := by
    have ht := h₀ p hp
    rw [div_le_iff₀ hn,le_div_iff₀ hn,← hy p hp]
    exact ⟨Nat.floor_le (mul_nonneg (by linarith only [ht]) hn.le),
      (Nat.lt_floor_add_one _).le⟩
  refine (span hr hs hB (div_pos hj' hn) hb he' hu hv hcell hf).trans_eq ?_
  have h₁ : ((j:ℝ)+1)/N-(j:ℝ)/N = 1/(N:ℝ) := by ring
  have h₂ : 1+(j:ℝ)/N = ((j:ℝ)+N)/N := by field_simp; ring
  rw [h₁,h₂]
  field_simp


theorem grid {N lo hi : ℕ} {u v : ℕ → ℝ} (hr : Regular Q z w ε) (hs : S ⊆ Q)
    (hB : 0 < B) (hN : 1 ≤ N) (hN' : N ≤ 2000) (hhi : hi ≤ 800*N)
    (he : ε ≤ 1/10^14) (hu : ∀ j ∈ Ico lo hi, 0 ≤ u j)
    (hv : ∀ j ∈ Ico lo hi, 0 ≤ v j)
    (hx : ∀ p ∈ S, z p ≤ B/2)
    (hy : ∀ p ∈ S, lo ≤ ⌊((B-z p)/z p)*N⌋₊ ∧ ⌊((B-z p)/z p)*N⌋₊ < hi)
    (hf : ∀ p ∈ S, f p ≤ u ⌊((B-z p)/z p)*N⌋₊/(B-z p)+v ⌊((B-z p)/z p)*N⌋₊) :
    (∑ p ∈ S, w p * f p) ≤
      (∑ j ∈ Ico lo hi, (1+1/10^6)/(j:ℝ)*u j)/B +
      ∑ j ∈ Ico lo hi, (1+1/10^6)/((j:ℝ)+N)*v j := by
  let idx (p : ℕ) := ⌊((B-z p)/z p)*N⌋₊
  have hm : ∀ p ∈ S, idx p ∈ Ico lo hi := fun p hp => mem_Ico.mpr (hy p hp)
  rw [← sum_fiberwise_of_maps_to hm (fun p => w p * f p),sum_div,← sum_add_distrib]
  refine sum_le_sum fun j hj => span_grid hr
    (fun p hp => hs (mem_filter.mp hp).1) hB hN hN' ((mem_Ico.mp hj).2.trans_le hhi)
    he (hu j hj) (hv j hj) (fun p hp => hx p (mem_filter.mp hp).1)
    (fun _ hp => (mem_filter.mp hp).2) ?_
  intro p hp
  obtain ⟨hp,hj'⟩ := mem_filter.mp hp
  rw [← hj']
  exact hf p hp

end WangS3.Kernel

end
end

section

/-! Propagation from one level of the ordered sieve tree to the previous one. -/
noncomputable section
namespace WangS3.Kernel
open Finset
open WangS7.Poly.Transfer

variable {N l : ℕ} {U V : ℕ → ℕ → ℝ} {G H : ℕ → ℝ}
  {Q S : Finset ℕ} {z w f : ℕ → ℝ} {ε B a x : ℝ}

def state (N : ℕ) (B a : ℝ) := ⌊(B/a)*N⌋₊

def Step (l : ℕ) (B a x : ℝ) : Prop :=
  77/100000 ≤ x ∧ x ≤ a ∧ (if Even l then (3:ℝ) else 2)*x ≤ B

def toll (N : ℕ) (G H : ℕ → ℝ) (l : ℕ) (B a : ℝ) : ℝ :=
  (if stop l then G (state N B a) else 0)/B +
    (if stop l then H (state N B a) else 0)

def cost (N : ℕ) (U V : ℕ → ℕ → ℝ) (l : ℕ) (B a : ℝ) : ℝ :=
  U (grade l) (state N B a) / B + V (grade l) (state N B a)

theorem state_mem (hn : 1 ≤ N) (hb : 77/100000 ≤ a) (ha : a ≤ B)
    (hB : B ≤ 4925/10000) : state N B a ∈ Ico N (800*N) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ha' : 0 < a := by linarith only [hb]
  have h₁ : 1 ≤ B/a := (one_le_div ha').mpr ha
  have h₂ : B/a < 800 := (div_lt_iff₀ ha').mpr (by linarith only [hb,hB])
  refine mem_Ico.mpr ⟨Nat.le_floor ?_,(Nat.floor_lt (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans h₁) hn'.le)).mpr ?_⟩
  · simpa using mul_le_mul_of_nonneg_right h₁ hn'.le
  · push_cast
    exact mul_lt_mul_of_pos_right h₂ hn'

theorem Step.half (h : Step l B a x) : x ≤ B/2 := by
  have h' := h.2.2
  split at h' <;> linarith only [h',h.1]

theorem Step.interval (h : Step l B a x) (hn : 1 ≤ N) (hB : B ≤ 4925/10000) :
    start N l (state N B a) ≤ state N (B-x) x ∧ state N (B-x) x < 800*N := by
  have hx : 0 < x := by linarith only [h.1]
  have ha := hx.trans_le h.2.1
  have hh := h.half
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm := mem_Ico.mp (state_mem hn h.1 (by linarith : x ≤ B-x) (by linarith))
  refine ⟨max_le ?_ (Nat.sub_le_iff_le_add.mpr ?_),hm.2⟩
  · by_cases he : Even l
    · rw [ite_eq_left he]
      have h' := h.2.2
      rw [ite_eq_left he] at h'
      apply Nat.le_floor
      push_cast
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).mpr (by linarith only [h'])) hn'.le
    · rw [ite_eq_right he,one_mul]
      exact hm.1
  · have h₀ : B/a ≤ (B-x)/x + 1 := by
      rw [div_add_one hx.ne',sub_add_cancel]
      exact div_le_div_of_nonneg_left (by linarith) hx h.2.1
    have h₁ : (B/a)*N ≤ (B-x)/x*N+N := by
      simpa [add_mul] using mul_le_mul_of_nonneg_right h₀ hn'.le
    unfold state
    rw [← Nat.floor_add_natCast (show 0 ≤ (B-x)/x*N by
      exact mul_nonneg (div_nonneg (by linarith) hx.le) hn'.le) N]
    exact Nat.floor_le_floor h₁

theorem transition (hr : Regular Q z w ε) (hs : S ⊆ Q)
    (he : ε ≤ 1/10^14) (hp : Potential N U V G H)
    (hb : 77/100000 ≤ a) (ha : a ≤ B) (hB : B ≤ 4925/10000)
    (hx : ∀ p ∈ S, Step l B a (z p))
    (hf : ∀ p ∈ S, f p ≤ cost N U V (l+1) (B-z p) (z p)) :
    toll N G H l B a + (∑ p ∈ S, w p * f p) ≤ cost N U V l B a := by
  have hB' : 0 < B := by linarith only [hb,ha]
  have hj := state_mem hp.pos hb ha hB
  have h₁ := grid (u := U (grade (l+1))) (v := V (grade (l+1)))
    (lo := start N l (state N B a)) hr hs hB' hp.pos hp.cap le_rfl he
    (fun j _ => hp.u _ j) (fun j _ => hp.v _ j)
    (fun p h => (hx p h).half) (fun p h => (hx p h).interval hp.pos hB) hf
  have h₂ := div_le_div_of_nonneg_right (hp.first l _ hj) hB'.le
  rw [add_div] at h₂
  unfold toll cost
  linarith only [h₁,h₂,hp.second l _ hj]

end WangS3.Kernel

end
end

section

/-! Each nonempty subset is grouped by its largest prime. Erasing this prime
gives an injective map on its group, and the ordered label list loses its head. -/
noncomputable section
namespace WangS3.Kernel
open Finset WangSieve Dyadic2k.RI

variable {z w : ℕ → ℝ} {s t : Finset ℕ} {p : ℕ} {J : Finset (Finset ℕ)}
  {F : Finset ℕ → ℝ}

def labels (z : ℕ → ℝ) (s : Finset ℕ) : List ℝ :=
  (List.finRange s.card).map (fun i => z (descendingTuple s rfl i))

theorem labels_of {r : ℕ} (z : ℕ → ℝ) (hs : s.card = r) :
    labels z s = (List.finRange r).map (fun i => z (descendingTuple s hs i)) := by
  subst r
  rfl

@[simp] theorem labels_empty (z : ℕ → ℝ) : labels z ∅ = [] := by simp [labels]

theorem labels_insert (z : ℕ → ℝ) (h : ∀ q ∈ s, q < p) :
    labels z (insert p s) = z p :: labels z s := by
  have hn : p ∉ s := fun hm => lt_irrefl p (h _ hm)
  have hc := card_insert_of_notMem hn
  let f : Fin s.card → ℕ := descendingTuple s rfl
  have hf (i : Fin s.card) : f i ∈ s := s.orderEmbOfFin_mem rfl i.rev
  let g : Fin (s.card+1) → ℕ := Fin.cons p f
  have hg : StrictAnti g := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact fun h => (lt_irrefl _ h).elim
      | succ j => simpa [g] using fun _ : (0:Fin (s.card+1)) < j.succ => h _ (hf j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact fun h => (Fin.not_lt_zero _ h).elim
      | succ j =>
        intro h
        simpa only [g,Fin.cons_succ] using
          (show f j < f i from descending_tuple_anti s rfl (Fin.succ_lt_succ_iff.mp h))
  have hm (i : Fin (s.card+1)) : g i ∈ insert p s := by
    induction i using Fin.cases with
    | zero => simp [g]
    | succ i => exact (show g i.succ = f i by simp [g]).symm ▸ mem_insert_of_mem (hf i)
  have he := descending_tuple_unique hg hc hm
  rw [labels_of z hc,← he,List.finRange_succ]
  simp [labels,g,f,Function.comp_def]

def peak (s : Finset ℕ) := if h : s.Nonempty then s.max' h else 0

def heads (J : Finset (Finset ℕ)) : Finset ℕ := (J.erase ∅).image peak

def children (J : Finset (Finset ℕ)) (p : ℕ) : Finset (Finset ℕ) :=
  ((J.erase ∅).filter fun s => peak s = p).image (fun s => s.erase p)

theorem peak_mem (h : s ≠ ∅) : peak s ∈ s := by
  have h' := nonempty_iff_ne_empty.mpr h
  rw [peak,dite_eq_left h']
  exact max'_mem s h'

theorem le_peak (hq : p ∈ s) : p ≤ peak s := by
  have h' : s.Nonempty := ⟨p,hq⟩
  rw [peak,dite_eq_left h']
  exact le_max' s p hq

theorem mem_children (ht : t ∈ children J p) :
    insert p t ∈ J ∧ ∀ q ∈ t, q < p := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  obtain ⟨hs',rfl⟩ := mem_filter.mp hs
  obtain ⟨hne,hJ⟩ := mem_erase.mp hs'
  rw [insert_erase (peak_mem hne)]
  refine ⟨hJ,fun q hq => ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hq
  exact lt_of_le_of_ne (le_peak h₂) h₁

theorem head_child (hp : p ∈ heads J) : ∃ t, t ∈ children J p := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hp
  exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨hs,rfl⟩)⟩

def pay (w : ℕ → ℝ) (F : Finset ℕ → ℝ) (J : Finset (Finset ℕ)) :=
  ∑ s ∈ J, F s * ∏ q ∈ s, w q

theorem pay_children (w : ℕ → ℝ) (F : Finset ℕ → ℝ) (J : Finset (Finset ℕ)) :
    pay w F (J.erase ∅) =
      ∑ p ∈ heads J, w p * pay w (fun t => F (insert p t)) (children J p) := by
  have hm (s : Finset ℕ) (hs : s ∈ J.erase ∅) : peak s ∈ heads J := mem_image_of_mem _ hs
  unfold pay
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun p _ => ?_
  have h (s : Finset ℕ) (hs : s ∈ (J.erase ∅).filter fun s => peak s = p) : p ∈ s := by
    obtain ⟨hs',rfl⟩ := mem_filter.mp hs
    exact peak_mem (mem_erase.mp hs').1
  have hinj : Set.InjOn (fun s : Finset ℕ => s.erase p)
      (↑((J.erase ∅).filter fun s => peak s = p)) := by
    intro s hs t ht he
    simpa [insert_erase (h _ hs),insert_erase (h _ ht)] using
      congrArg (fun u : Finset ℕ => insert p u) he
  rw [children,sum_image hinj,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  dsimp only
  rw [insert_erase (h s hs),← mul_prod_erase s w (h s hs)]
  ring

end WangS3.Kernel

end
end

section

/-! Every permitted ordered subset ending in the tail region gives a legal path.
The last label also bounds the smaller scales occurring in this path. -/
noncomputable section
namespace WangS3.Kernel
open WangS1.Split WangS4.Pack

variable {ys : List ℝ} {B a u : ℝ} {N l : ℕ} {G H : ℕ → ℝ}

theorem terminal_bounds (h : UpperData B id ys) (hB : B ≤ 4925/10000)
    (hl : 8 ≤ ys.length)
    (hobs : B-ys.sum+385/1000000 < 3/2*term id ys (ys.length-1)) :
    let b := B-ys.sum
    let x := term id ys (ys.length-1)
    let t := b/x
    77/100000 < x ∧ x ≤ b ∧ 1 ≤ t ∧ t < 3/2 ∧ b ≤ 4925/10000*t/(8+t) ∧
      385/1000000 ≤ b*(3/2/t-1) := by
  let x := term id ys (ys.length-1)
  let b := B-ys.sum
  change b+385/1000000 < 3/2*x at hobs
  have he : acc id ys ys.length = ys.sum := by simp [acc,mass]
  have h₀ : ys.sum = acc id ys (ys.length-1) + x := by
    rw [← he,← acc_succ,show ys.length-1+1=ys.length by omega]
  have hx : x ≤ b := by
    unfold b x
    rw [h₀]
    unfold x
    linarith only [h.square (ys.length-1)]
  have hx' : 77/100000 < x := by linarith only [hx,hobs]
  have hx₀ : 0 < x := by linarith only [hx']
  have hb₀ := hx₀.trans_le hx
  have hmin (i : ℕ) (hi : i ≤ ys.length) : (i:ℝ)*x ≤ acc id ys i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [acc_succ,Nat.cast_succ]
      have hxi : x ≤ term id ys i := h.mono (by omega)
      linarith only [hxi,ih (by omega)]
  have hmin' := hmin 8 hl
  norm_num at hmin'
  have hmono : Monotone (acc id ys) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [acc_succ]
    exact le_add_of_nonneg_right (h.pos i)
  have h₁ : 8*x ≤ ys.sum := hmin'.trans ((hmono hl).trans_eq he)
  have h₂ : 8*x+b ≤ 4925/10000 := by unfold b; linarith only [hB,h₁]
  refine ⟨hx',hx,(one_le_div hx₀).mpr hx,(div_lt_iff₀ hx₀).mpr
    (by linarith only [hobs]),?_,?_⟩
  · change b ≤ 4925/10000*(b/x)/(8+b/x)
    field_simp
    linarith only [h₂]
  · change 385/1000000 ≤ b*(3/2/(b/x)-1)
    field_simp
    linarith only [hobs]

def Path (N : ℕ) (G H : ℕ → ℝ) : ℕ → ℝ → ℝ → List ℝ → ℝ → Prop
  | l, B, a, [], u => stop l ∧ u ≤ toll N G H l B a
  | l, B, a, x::xs, u => Step l B a x ∧ Path N G H (l+1) (B-x) x xs u

theorem path_of_data (h : UpperData B id ys) (hB : B ≤ 4925/10000)
    (hl : 8 ≤ ys.length) (hev : Even ys.length)
    (hobs : B-ys.sum+385/1000000 < 3/2*term id ys (ys.length-1))
    (hprice : let b := B - ys.sum
              let x := term id ys (ys.length-1)
              u ≤ G ⌊(b/x)*N⌋₊ / b + H ⌊(b/x)*N⌋₊) :
    Path N G H 0 B (9/100) ys u := by
  have hm := (terminal_bounds h hB hl hobs).1.le
  let prev (i : ℕ) := if i=0 then (9:ℝ)/100 else term id ys (i-1)
  have aux (i : ℕ) (hi : i ≤ ys.length) :
      Path N G H i (B-acc id ys i) (prev i) (ys.drop i) u := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have hs : stop ys.length := ⟨hl,hev⟩
      rw [List.drop_length,Path]
      refine ⟨hs,?_⟩
      simpa only [toll,ite_eq_left hs,prev,ite_eq_right (show ys.length ≠ 0 by omega),
        state,acc,List.take_length,mass,List.map_id_fun,id_eq] using hprice
    | of_succ i hi ih =>
      have hi' : i < ys.length := hi
      have hm' : 77/100000 ≤ term id ys i := hm.trans (h.mono (by omega))
      have hp : term id ys i ≤ prev i := by
        unfold prev
        split
        · exact h.cap i
        · exact h.mono (by omega)
      have hv : Step i (B-acc id ys i) (prev i) (term id ys i) := by
        refine ⟨hm',hp,?_⟩
        split
        · next he => linarith only [h.cube i he]
        · linarith only [h.square i]
      rw [List.drop_eq_getElem_cons hi',Path,← show term id ys i = ys[i] from term_eq hi']
      refine ⟨hv,?_⟩
      rw [acc_succ,← sub_sub,show prev (i+1) = term id ys i by simp [prev]] at ih
      exact ih
  simpa [prev] using aux 0 (Nat.zero_le _)

end WangS3.Kernel

end
end

section

/-! Payment bound for a family of permitted ordered subsets. At each step the
empty subset accounts for the payment made at this node, while all nonempty
subsets are grouped by the next prime. The same regular pool works at all levels. -/
noncomputable section
namespace WangS3.Kernel
open Finset WangS7.Poly.Transfer WangS1.Split WangS4.Pack

variable {N l : ℕ} {U V : ℕ → ℕ → ℝ} {G H : ℕ → ℝ}
  {Q : Finset ℕ} {z w : ℕ → ℝ} {ε B a : ℝ}
  {J : Finset (Finset ℕ)} {F : Finset ℕ → ℝ}

theorem account_paths (hr : Regular Q z w ε) (he : ε ≤ 1/10^14)
    (hp : Potential N U V G H)
    (hb : 77/100000 ≤ a) (ha : a ≤ B) (hB : B ≤ 4925/10000)
    (hs : ∀ s ∈ J, s ⊆ Q)
    (hpath : ∀ s ∈ J, Path N G H l B a (labels z s) (F s))
    (n : ℕ) (hn : ∀ s ∈ J, s.card ≤ n) :
    pay w F J ≤ cost N U V l B a := by
  induction n using Nat.strong_induction_on generalizing l B a J F with
  | ind n ih =>
    have h₀ : pay w F J ≤ toll N G H l B a + pay w F (J.erase ∅) := by
      by_cases h : ∅ ∈ J
      · have hf := hpath ∅ h
        rw [labels_empty,Path] at hf
        unfold pay
        rw [← add_sum_erase J _ h,prod_empty,mul_one]
        exact add_le_add hf.2 le_rfl
      · rw [erase_eq_of_notMem h]
        refine le_add_of_nonneg_left ?_
        have hB₀ : 0 < B := by linarith only [hb,ha]
        unfold toll
        split
        · exact add_nonneg (div_nonneg (hp.g _) hB₀.le) (hp.h _)
        · simp
    have h₁ : heads J ⊆ Q := by
      intro p hx
      obtain ⟨t,ht⟩ := head_child hx
      exact hs _ (mem_children ht).1 (mem_insert_self _ _)
    have h₂ (p : ℕ) (hx : p ∈ heads J) : Step l B a (z p) := by
      obtain ⟨t,ht⟩ := head_child hx
      obtain ⟨hJ,hl⟩ := mem_children ht
      have h := hpath _ hJ
      rw [labels_insert z hl,Path] at h
      exact h.1
    rw [pay_children] at h₀
    refine h₀.trans (transition hr h₁ he hp hb ha hB h₂ ?_)
    intro p hx
    have hx' := h₂ p hx
    have hc (t : Finset ℕ) (ht : t ∈ children J p) : t.card < n := by
      obtain ⟨hJ,hl⟩ := mem_children ht
      have h := hn _ hJ
      rw [card_insert_of_notMem (show p ∉ t from fun hp => lt_irrefl p (hl _ hp))] at h
      exact h
    have hpos : 0 < n := by
      obtain ⟨t,ht⟩ := head_child hx
      exact (Nat.zero_le _).trans_lt (hc t ht)
    refine ih (n-1) (by omega) hx'.1 (by linarith only [hx'.half] : z p ≤ B-z p)
      (by linarith only [hB,hx'.1]) ?_ ?_ ?_
    · intro t ht
      exact (subset_insert p t).trans (hs _ (mem_children ht).1)
    · intro t ht
      obtain ⟨hJ,hl⟩ := mem_children ht
      have h := hpath _ hJ
      rw [labels_insert z hl,Path] at h
      exact h.2
    · intro t ht
      have := hc t ht
      omega

theorem account (hr : Regular Q z w ε) (he : ε ≤ 1/10^14)
    (hp : Potential N U V G H) (hB : 9/100 ≤ B) (hB' : B ≤ 4925/10000)
    (hs : ∀ s ∈ J, s ⊆ Q)
    (hdata : ∀ s ∈ J, UpperData B id (labels z s))
    (hl : ∀ s ∈ J, 8 ≤ (labels z s).length)
    (hev : ∀ s ∈ J, Even (labels z s).length)
    (hobs : ∀ s ∈ J, let ys := labels z s
                      let b := B-ys.sum
                      let x := term id ys (ys.length-1)
                      b+385/1000000 < 3/2*x)
    (hprice : ∀ s ∈ J, let ys := labels z s
                        let b := B-ys.sum
                        let x := term id ys (ys.length-1)
                        F s ≤ G ⌊(b/x)*N⌋₊ / b + H ⌊(b/x)*N⌋₊) :
    (∑ s ∈ J, F s * ∏ p ∈ s, w p) ≤ U 0 ⌊(B/(9/100))*N⌋₊ / B + V 0 ⌊(B/(9/100))*N⌋₊ := by
  exact account_paths (F := F) (l := 0) hr he hp (by norm_num) hB hB' hs
    (fun s h => path_of_data (hdata s h) hB' (hl s h) (hev s h) (hobs s h) (hprice s h))
    Q.card (fun s h => card_le_card (hs s h))

end WangS3.Kernel

end
end

section

/-! Integer upper sum over the 1024 disjoint marking intervals.
Each term uses an upward rounding by at most one unit of the fixed scale. -/
namespace WangS3.Kernel
open Finset Filter

noncomputable def initial (j : ℕ) : ℝ := 5825/10000 - b j

def markNum (j : ℕ) : ℕ := 294912 + 337*(j+1)
def roomNum (j : ℕ) : ℕ := 1908736 - markNum j
def column (n j : ℕ) : ℕ := start n 0 (roomNum j * n / 294912)

def quote (n : ℕ) (u v : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  1002*337*(u 0 (column n j)*3276800 + v 0 (column n j)*roomNum j) /
    (1000*markNum j*roomNum j) + 1

def subtotal (n : ℕ) (u v : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => subtotal n u v j + quote n u v j

variable {n j T T' Z W : ℕ} {g h : List ℕ} {u v : ℕ → ℕ → ℕ}

theorem initial_eq (hj : j < nGrid) : initial j = (roomNum j:ℝ)/3276800 := by
  have hm : markNum j ≤ 1908736 := by unfold markNum; unfold nGrid at hj; omega
  unfold initial b roomNum
  rw [Nat.cast_sub hm]
  unfold markNum
  push_cast
  ring

theorem column_bound (j : ℕ) (hn : 0 < n) : column n j < 10*n := by
  have hr : roomNum j ≤ 1613824 := by unfold roomNum markNum; omega
  have h₁ : roomNum j * n ≤ 1613824 * n := Nat.mul_le_mul_right _ hr
  unfold column start
  split <;> omega

theorem first_entry (hj : j < nGrid) (hn : 0 < n) (hT : 10*n ≤ T) :
    value n T Z g u 0 ⌊(initial j/(9/100))*n⌋₊ =
      (u 0 (column n j):ℝ) / scale := by
  have hx : initial j/(9/100)*n = ((roomNum j*n:ℕ):ℝ)/(294912:ℕ) := by
    rw [initial_eq hj]
    push_cast
    ring
  rw [hx,Nat.floor_div_eq_div]
  have hc := (column_bound j hn).trans_le hT
  simp only [value,show (0:ℕ) ≠ 8 by decide,ite_false,zero_add,tail]
  exact congrArg (fun t : ℝ => t/scale) (ite_eq_left hc)

theorem quote_bound (hj : j < nGrid) :
    1002/1000*(337:ℝ)/markNum j *
      ((u 0 (column n j):ℝ)/scale/initial j+(v 0 (column n j):ℝ)/scale) ≤
      (quote n u v j:ℝ)/scale := by
  have hm : 0 < markNum j := by unfold markNum; omega
  have hr : 0 < roomNum j := by unfold roomNum markNum; unfold nGrid at hj; omega
  have hM : 0 < (markNum j:ℝ) := by exact_mod_cast hm
  have hR : 0 < (roomNum j:ℝ) := by exact_mod_cast hr
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  let x := 1002*337*(u 0 (column n j)*3276800 + v 0 (column n j)*roomNum j)
  let y := 1000*markNum j*roomNum j
  have hy : 0 < y := by unfold y; positivity
  have hb : x ≤ quote n u v j*y := by
    change x ≤ (x/y+1)*y
    rw [Nat.add_mul,Nat.one_mul]
    exact (Nat.div_add_mod' x y).symm.le.trans (Nat.add_le_add_left (Nat.mod_lt _ hy).le _)
  have hb' : 1002*337*((u 0 (column n j):ℝ)*3276800 + v 0 (column n j)*roomNum j) ≤
      (quote n u v j:ℝ)*(1000*markNum j*roomNum j) := by exact_mod_cast hb
  rw [initial_eq hj]
  field_simp
  linarith only [hb']

theorem quote_sum (n : ℕ) (u v : ℕ → ℕ → ℕ) (k : ℕ) :
    (∑ j ∈ range k, (quote n u v j:ℝ)) = (subtotal n u v k:ℝ) := by
  induction k with
  | zero => simp [subtotal]
  | succ k ih => rw [sum_range_succ,ih,subtotal,Nat.cast_add]

theorem marked_initial (hn : 0 < n) (hT : 10*n ≤ T) (hT' : 10*n ≤ T')
    (hc : subtotal n u v 1024 ≤ 7040000000000) :
    ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ range nGrid, markMass j N *
        (value n T Z g u 0 ⌊(initial j/(9/100))*n⌋₊ / initial j +
          value n T' W h v 0 ⌊(initial j/(9/100))*n⌋₊)) ≤ 704/1000000 := by
  filter_upwards [Slices.mark_regular] with N hm
  calc
    _ ≤ ∑ j ∈ range nGrid, (quote n u v j:ℝ)/scale := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨_,_,_,hm'⟩ := hm j hj
      have hp : 0 < (markNum j:ℝ) := by unfold markNum; positivity
      have he : markMass j N ≤ 1002/1000*337/(markNum j:ℝ) := by
        apply (le_div_iff₀ hp).mpr
        unfold markNum
        push_cast
        unfold a b at hm'
        linarith only [hm']
      have hj' := mem_range.mp hj
      have hx : 0 < initial j := by unfold initial; linarith only [(interval_bounds hj').2.2]
      rw [first_entry hj' hn hT,first_entry hj' hn hT']
      exact (mul_le_mul_of_nonneg_right he (by positivity)).trans (quote_bound hj')
    _ ≤ 704/1000000 := by
      rw [← sum_div,quote_sum]
      have hc' : (subtotal n u v nGrid:ℝ) ≤ 7040000000000 := by exact_mod_cast hc
      norm_num [scale]
      linarith only [hc']

end WangS3.Kernel

end

section

/-! The level and the credit use distinct rounding directions. The tabulated envelope includes both rounding losses. -/
noncomputable section
namespace WangS3.Kernel
open Finset

open WangS3.Slices (Region Long long index rest lastTag balance depth lo tight_round ratio)
def evenLimits : Limits := ⟨3984000,85000,1891,465,276,947000⟩

def quotePrice (n j : ℕ) (p : ℝ) : ℝ :=
  4/(depth n j (lo p)-1/1000000) - (399/100)/(58250/100000-lo p) + 1/10^7

variable {n : ℕ} {g h : List ℕ}

theorem net_rate {p : ℝ} (hp : 0 ≤ p) (hb : 77/100000 < rest p) :
    3984/1000 / rest p + 1/10^7 ≤ (399/100)/(58250/100000-lo p) := by
  obtain ⟨hl,hu⟩ := tight_round hp
  have hp' : 0 < rest p := by linarith only [hb]
  have ht : rest p ≤ 1 := by unfold rest; linarith
  have hw : 0 < 58250/100000-lo p := by unfold rest at hb; linarith
  apply le_trans (b := 39841/10000 / rest p)
  · field_simp
    linarith only [ht]
  rw [div_le_div_iff₀ hp' hw]
  unfold rest at *
  linarith only [hb,hu]

theorem cap_depth {j : ℕ} {p u v : ℝ}
    (hp : 0 ≤ p) (hb : 77/100000 < rest p) (hj : n ≤ j) (hj' : 0 < j)
    (hm : Major evenLimits n j (rest p) u v) (hv : 0 ≤ v) :
    4*rest p ≤ (depth n j (lo p)-1/1000000) * (3984/1000 + u + v*rest p) := by
  let b := rest p
  let s := rest (lo p) - 1/1000000
  let w := ratio n j * s
  let q := 3984/1000 + u + v*b
  have hp' : 0 < b := by unfold b; linarith only [hb]
  have hs : b-1/1000000 ≤ s := by
    unfold b s rest
    linarith only [(tight_round hp).1]
  have h₀ : 0 ≤ ratio n j := by
    unfold ratio
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hj')).mpr (by exact_mod_cast hj))
  have h₁ : ratio n j ≤ 1 := sub_le_self _ (by positivity)
  have hw : residual n j b - 1/1000000 ≤ w := by
    have hd := mul_le_mul_of_nonneg_left hs h₀
    change ratio n j*b - 1/1000000 ≤ ratio n j*s
    linarith only [hd,h₁]
  change Major evenLimits n j b u v at hm
  obtain ⟨hu,ha,hc,hd⟩ := hm
  norm_num only [Limits.minFee,Limits.c,evenLimits,Nat.cast_ofNat] at hu ha hc hd
  have hq : 4069/1000 ≤ q := by
    unfold q
    linarith only [hu,mul_nonneg hv hp'.le]
  have hq' : 0 < q := by linarith only [hq]
  change 4*b ≤ (min (s-11/1000000) (min (1898/1000000 + 6*w)
    (min (468/1000000 + 3/4*s + 3/4*w) (278/1000000 + 947/1000*s))) - 1/1000000)*q
  rw [← div_le_iff₀ hq',le_sub_iff_add_le]
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_))
  · have he : 4*b/q ≤ b-13/1000000 := by
      rw [div_le_iff₀ hq']
      change 77/100000 < b at hb
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (by linarith only [hb] : 0 ≤ b-13/1000000))
      linarith only [hb]
    linarith only [hs,he]
  · have he : 4*b/q ≤ 6*residual n j b+1891/1000000 :=
      (div_le_iff₀ hq').mpr (by unfold q; linarith only [ha])
    linarith only [he,hw]
  · have he : 4*b/q ≤ 3/4*b+3/4*residual n j b+465/1000000 :=
      (div_le_iff₀ hq').mpr (by unfold q; linarith only [hc])
    linarith only [he,hs,hw]
  have he : 4*b/q ≤ 947/1000*b+276/1000000 :=
    (div_le_iff₀ hq').mpr (by unfold q; linarith only [hd])
  linarith only [he,hs]

theorem even_cap (hn : 0 < n) (hc : evenLimits.check n g h)
    {m : ℝ} {i : Long n} {ys : List ℝ} (hr : Region (long n i) m ys) :
    quotePrice n i.2.val (m+ys.sum) ≤ fee g i.2.val / balance m ys + fee h i.2.val := by
  let p := m + ys.sum
  let b := balance m ys
  let x := lastTag ys
  have he : b = rest p := by unfold b balance rest p; ring
  have hx : 77/100000 < x := hr.minimum
  have hx' : 0 < x := by linarith
  have hb : x ≤ b := by unfold b balance x lastTag; linarith only [hr.square]
  have hb' := hx'.trans_le hb
  obtain ⟨_,ho,hj⟩ := hr.mark
  have ht : b < 3/2*x := by unfold b x; linarith only [ho]
  have hidx : ⌊b/x*n⌋₊ = i.2.val := hj
  have hm := checked hn hc hx' hb ht
  have hl := (mem_Ico.mp (cap_index_mem hn hx' hb ht)).1
  rw [hidx] at hm hl
  have hbp : 77/100000 < rest p := he ▸ (hx.trans_le hb)
  rw [he] at hm
  have hw := cap_depth hr.nonneg hbp hl (hn.trans_le hl) hm (by unfold fee; positivity)
  have ha : 0 < depth n i.2.val (lo p) - 1/1000000 := by
    have h₀ : 32/1000000 ≤ depth n i.2.val (lo p) := hr.ok.pos
    linarith only [h₀]
  have hp' : 0 < rest p := he ▸ hb'
  have qu := (div_le_div_iff₀ ha hp').mpr (hw.trans_eq (mul_comm _ _))
  rw [add_div,add_div,mul_div_cancel_right₀ _ hp'.ne'] at qu
  change 4/(depth n i.2.val (lo p)-1/1000000) - (399/100)/(58250/100000-lo p) + 1/10^7
    ≤ fee g i.2.val / b + fee h i.2.val
  rw [he]
  linarith only [qu,net_rate hr.nonneg hbp]

end WangS3.Kernel
end

end

section

/-! Combine all late rows at one marked interval before applying the ordered
subset bound. The length and terminal ratio select at most one such row. -/
noncomputable section
namespace WangS3.Kernel
open Finset Filter WangSieve Dyadic2k.RI Slices
open WangS1 (bin)
open WangS7.Poly.Transfer (Regular)
open scoped Classical

variable {n k N j : ℕ} {η : ℝ} {U V : ℕ → ℕ → ℝ} {G H : ℕ → ℝ}

set_option maxRecDepth 16384 in
def lateSets (n : ℕ) (η : ℝ) (k N j : ℕ) : Finset (Finset ℕ) :=
  univ.biUnion fun i : Long n => slabs (long n i) η k N j

set_option maxRecDepth 16384 in
theorem late_mem {S : Finset ℕ} (hS : S ∈ lateSets n η k N j) :
    S ⊆ pool k N η ∧ ∃ i : Long n, Region (long n i) (b j) (desc k S) := by
  obtain ⟨i,_,hs⟩ := mem_biUnion.mp hS
  obtain ⟨hs,hr⟩ := mem_filter.mp hs
  refine ⟨fun p hp => mem_filter.mpr ⟨mem_powerset.mp hs hp,?_⟩,i,hr⟩
  exact (by norm_num : (1:ℝ)/2000 ≤ 77/100000).trans (hr.small (desc_mem hp)).le

set_option maxRecDepth 16384 in
theorem late_unique (n : ℕ) (η : ℝ) (k N j : ℕ) :
    (↑(univ : Finset (Long n)) : Set (Long n)).PairwiseDisjoint
      (fun i => slabs (long n i) η k N j) := by
  intro i _ i' _ h
  exact disjoint_left.mpr fun _ hs hs' =>
    h (long_unique (mem_filter.mp hs).2 (mem_filter.mp hs').2)

set_option maxRecDepth 16384 in
def latePrice (n : ℕ) (m : ℝ) (ys : List ℝ) :=
  ∑ i : Long n, if Region (long n i) m ys then WangS3.Slices.price (long n i) (m+ys.sum) else 0

set_option maxRecDepth 16384 in
theorem latePrice_eq {i : Long n} {ys : List ℝ} {m : ℝ} (h : Region (long n i) m ys) :
    latePrice n m ys = WangS3.Slices.price (long n i) (m+ys.sum) := by
  rw [latePrice,sum_eq_single_of_mem i (mem_univ i),ite_eq_left h]
  exact fun _ _ hne => ite_eq_right fun h' => hne (long_unique h' h)

set_option maxRecDepth 16384 in
theorem late_due (n : ℕ) (η : ℝ) (k N : ℕ) :
    (∑ i : Long n, due (long n i) η k N) =
      ∑ j ∈ range nGrid, markMass j N *
        (∑ S ∈ lateSets n η k N j, latePrice n (b j) (desc k S) *
          ∏ p ∈ S, phiWeight p) := by
  simp only [due_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [lateSets,sum_biUnion (late_unique n η k N j),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  rw [latePrice_eq (mem_filter.mp hS).2]
  ring

set_option maxRecDepth 16384 in
theorem late_cell (hp : Potential n U V G H)
    (hc : ∀ j < nGrid, ∀ i : Long n, ∀ ys, Region (long n i) (b j) ys →
      WangS3.Slices.price (long n i) (b j+ys.sum) ≤ G i.2.val / balance (b j) ys + H i.2.val)
    (hr : Regular (pool k N η) (bin k) phiWeight (1/10^14)) (hj : j < nGrid) :
    (∑ S ∈ lateSets n η k N j, latePrice n (b j) (desc k S) * ∏ p ∈ S, phiWeight p) ≤
      U 0 ⌊(initial j/(9/100))*n⌋₊ / initial j + V 0 ⌊(initial j/(9/100))*n⌋₊ := by
  obtain ⟨h₁,h₂,h₃⟩ := interval_bounds hj
  have hB : 9/100 ≤ initial j := by unfold initial; linarith only [h₃]
  have hB' : initial j ≤ 4925/10000 := by unfold initial; linarith only [h₁,h₂]
  refine account (J := lateSets n η k N j) (F := fun S => latePrice n (b j) (desc k S))
    hr le_rfl hp hB hB' (fun _ h => (late_mem h).1) ?_ ?_ ?_ ?_ ?_
  · intro S hs
    obtain ⟨i,hi⟩ := (late_mem hs).2
    exact hi.data
  · intro S hs
    obtain ⟨i,hi⟩ := (late_mem hs).2
    exact hi.mark.1
  · intro S hs
    obtain ⟨i,hi⟩ := (late_mem hs).2
    exact hi.parity
  · intro S hs
    obtain ⟨i,hi⟩ := (late_mem hs).2
    exact hi.mark.2.1
  · intro S hs
    obtain ⟨i,hi⟩ := (late_mem hs).2
    have hh := hc j hj i _ hi
    rw [← hi.mark.2.2,← latePrice_eq hi] at hh
    exact hh

set_option maxRecDepth 16384 in
theorem late (hp : Potential n U V G H)
    (hc : ∀ j < nGrid, ∀ i : Long n, ∀ ys, Region (long n i) (b j) ys →
      WangS3.Slices.price (long n i) (b j+ys.sum) ≤ G i.2.val / balance (b j) ys + H i.2.val)
    (hq : ∀ᶠ N : ℕ in atTop,
      (∑ j ∈ range nGrid, markMass j N *
        (U 0 ⌊(initial j/(9/100))*n⌋₊ / initial j +
          V 0 ⌊(initial j/(9/100))*n⌋₊)) ≤ 704/1000000)
    (η : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      (∑ i : Long n, due (long n i) η k N) ≤ 704/1000000 := by
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp
    (regular_general (ε := 1/10^14) (a := 1/2000) (by norm_num) (by norm_num))
  filter_upwards [eventually_ge_atTop ((2:ℕ)^k₀),mark_regular,hq] with N hn hm hq' k _ hu
  have hk : k₀ ≤ k := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) h).not_ge (hn.trans hu)
  rw [late_due]
  exact le_trans (sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (late_cell hp hc (hk₀ k hk N hu η) (mem_range.mp hj))
      (hm j hj).2.2.1) hq'

end WangS3.Kernel

end
end
