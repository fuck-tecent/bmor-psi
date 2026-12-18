import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.ModEq
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
namespace ResidueMoment
noncomputable section

def mom (s : Finset ℕ) (p : ℕ → ℝ) (j : ℕ) := ∑ i ∈ s, p i * (i.choose j:ℝ)

lemma step (i j : ℕ) : (i.choose (j+1):ℝ) * (j+1:ℝ) =
    (i.choose j:ℝ)*((i:ℝ)-j) := by
  by_cases h : j ≤ i
  · simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using
      congrArg (fun n : ℕ => (n:ℝ)) (Nat.choose_succ_right_eq i j)
  · rw [Nat.choose_eq_zero_of_lt (by omega : i < j+1),Nat.choose_eq_zero_of_lt (by omega : i < j)]
    simp

lemma isolate (s : Finset ℕ) (p : ℕ → ℝ) (x : ℕ) (hx : x ∈ s)
    (h : ∀ j < s.card, mom s p j = 0) : p x = 0 := by
  induction s using Finset.strongInductionOn generalizing p with
  | _ s ih =>
    by_cases hs : s ⊆ {x}
    · have he : s = {x} := Subset.antisymm hs (singleton_subset_iff.mpr hx)
      have h0 := h 0 (card_pos.mpr ⟨x,hx⟩)
      simpa [mom,he] using h0
    obtain ⟨y,hy,hne⟩ := not_subset.mp hs
    have hn : x ≠ y := by simpa [ne_comm] using hne
    let g := fun i : ℕ => p i * ((i:ℝ)-y)
    have hg : g x = 0 := by
      apply ih (s.erase y) (erase_ssubset hy) g (mem_erase.mpr ⟨hn,hx⟩)
      intro j hj
      rw [card_erase_of_mem hy] at hj
      have ha : mom s g j = (j+1:ℝ) * mom s p (j+1) + ((j:ℝ)-y)*mom s p j := by
        simp only [mom,mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        unfold g
        linear_combination -p i * step i j
      rw [h _ (by omega),h _ (by omega),mul_zero,mul_zero,zero_add] at ha
      unfold mom at *
      rw [← add_sum_erase _ _ hy] at ha
      simpa [g] using ha
    exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr (by exact_mod_cast hn))

lemma basisVec (s : Finset ℕ) (r : ℕ) (hs : s.card = r+1) :
    ∃ f : ℕ → ℝ, (∀ i, i ∉ s → f i = 0) ∧
    (∀ j < r, mom s f j = 0) ∧ mom s f r = 1 ∧ ∀ i ∈ s, f i ≠ 0 := by
  classical
  let v := fun i : ℕ => fun j : Fin r => (i.choose j:ℝ)
  have hli : ¬LinearIndependent ℝ (fun i : s => v i) := by
    intro hh
    have hb := hh.fintype_card_le_finrank
    simp at hb
    omega
  obtain ⟨f,hf,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  let a := fun j : ℕ => if h : j ∈ s then f ⟨j,h⟩ else 0
  have ha : (∑ j ∈ s, a j • v j) = 0 := by
    rw [← sum_attach]
    simpa only [a,dite_eq_left (Subtype.property _),univ_eq_attach] using hf
  have hz (j : ℕ) (hj : j < r) : mom s a j = 0 := by
    simpa [mom,Finset.sum_apply,v] using congrFun ha ⟨j,hj⟩
  have hi' : a i ≠ 0 := by simpa [a] using hi
  have hnr : mom s a r ≠ 0 := by
    intro he
    apply hi'
    refine isolate s a _ i.property ?_
    intro j hj
    rcases lt_or_eq_of_le (by omega : j ≤ r) with h|rfl
    · exact hz j h
    · exact he
  have hall (x) (hx : x ∈ s) : a x ≠ 0 := by
    intro he
    have hn : (i:ℕ) ≠ x := fun e => hi' (e.symm ▸ he)
    apply hi'
    refine isolate (s.erase x) a _ (mem_erase.mpr ⟨hn,i.property⟩) ?_
    intro j hj
    rw [card_erase_of_mem hx,hs,Nat.add_sub_cancel] at hj
    have hu := hz j hj
    unfold mom at *
    rw [← add_sum_erase _ _ hx] at hu
    simpa [he] using hu
  have scal (j : ℕ) : mom s (fun i => (mom s a r)⁻¹ * a i) j =
      (mom s a r)⁻¹ * mom s a j := by simp only [mom,mul_sum,mul_assoc]
  refine ⟨fun i => (mom s a r)⁻¹ * a i, fun i hi => by simp [a,hi],?_,?_,?_⟩
  · intro j hj
    rw [scal,hz j hj,mul_zero]
  · rw [scal,inv_mul_cancel₀ hnr]
  · exact fun i hi => mul_ne_zero (inv_ne_zero hnr) (hall i hi)

def block (m d a : ℕ) := (range (m+1)).filter fun i => i % d = a

lemma block_size {m d a : ℕ} (hd : 0 < d) (ha : a < d) :
    (block m d a).card = if a ≤ m % d then m/d+1 else m/d := by
  let n := if a ≤ m % d then m/d+1 else m/d
  suffices he : block m d a = (range n).image (fun k => a+d*k) by
    rw [he,card_image_of_injective,card_range]
    exact fun i j h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  ext i
  simp only [block,mem_filter,mem_range,Nat.lt_succ_iff,mem_image]
  have hm := Nat.mod_add_div m d
  have hr := Nat.mod_lt m hd
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨i/d,?_,by rw [← h,Nat.mod_add_div]⟩
    have hu : i/d ≤ m/d := Nat.div_le_div_right hi
    have hh := Nat.mod_add_div i d
    unfold n
    split
    · omega
    · by_contra! hb
      rw [le_antisymm hu hb] at hh
      omega
  · rintro ⟨k,hk,rfl⟩
    refine ⟨?_,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩
    unfold n at hk
    split at hk
    · have := Nat.mul_le_mul_left d (show k ≤ m/d by omega)
      omega
    · have := Nat.mul_le_mul_left d hk
      rw [Nat.mul_succ] at this
      omega

def cell (m d : ℕ) (p : ℕ → ℝ) (a j : ℕ) :=
  ∑ i ∈ range (m+1), if i % d = a then p i * (i.choose j : ℝ) else 0

lemma block_mom (m d a j : ℕ) (f : ℕ → ℝ) :
    cell m d f a j = mom (block m d a) f j := by
  simp only [mom,block,sum_filter,cell]

lemma pulse {m d a : ℕ} (hd : 0 < d) (ha : a ≤ m % d) :
    ∃ f : ℕ → ℝ, (∀ i, i ∉ block m d a → f i = 0) ∧
      (∀ i ∈ block m d a, f i ≠ 0) ∧
      (∀ b j, j < m/d → cell m d f b j = 0) ∧
      (∀ b, cell m d f b (m/d) = if b = a then 1 else 0) := by
  have hc := block_size (m := m) hd (ha.trans_lt (Nat.mod_lt m hd))
  rw [ite_eq_left ha] at hc
  obtain ⟨f,hf,hj,hr,hne⟩ := basisVec _ _ hc
  have hz (b j : ℕ) (hb : b ≠ a) : cell m d f b j = 0 := by
    rw [block_mom]
    apply sum_eq_zero
    intro i hi
    have hh : i ∉ block m d a := fun h => hb ((mem_filter.mp hi).2.symm.trans (mem_filter.mp h).2)
    rw [hf i hh,zero_mul]
  refine ⟨f,hf,hne,?_,?_⟩
  · intro b j h
    by_cases hb : b = a
    · rw [hb,block_mom,hj j h]
    · exact hz _ _ hb
  · intro b
    split
    · subst b
      rw [block_mom,hr]
    · exact hz _ _ (by assumption)


def diff (m : ℕ) (g : ℕ → ℝ) (i : ℕ) :=
  (if i = m+1 then 0 else g i) - (if i = 0 then 0 else g (i-1))

lemma diff_sum (m : ℕ) (g w : ℕ → ℝ) :
    ∑ i ∈ range (m+1+1), diff m g i * w i =
    ∑ i ∈ range (m+1), g i * (w i-w (i+1)) := by
  simp only [diff,sub_mul,sum_sub_distrib]
  rw [sum_range_succ, sum_range_succ' (fun i => (if i = 0 then 0 else g (i-1))*w i)]
  simp only [ite_true,zero_mul,add_zero,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [ite_eq_right (ne_of_lt (mem_range.mp hi)),mul_sub]

lemma diff_mom (m : ℕ) (g : ℕ → ℝ) (j : ℕ) :
    mom (range (m+1+1)) (diff m g) (j+1) = -mom (range (m+1)) g j := by
  unfold mom
  rw [diff_sum m g (fun i => (i.choose (j+1):ℝ)),← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.choose_succ_succ,Nat.cast_add]
  ring

def flat (m d : ℕ) (g : ℕ → ℝ) := ∀ a < d, cell m d g a 0 = 0


lemma diff_cell {d a : ℕ} (m : ℕ) (g : ℕ → ℝ) (ha : a < d) :
    cell (m+1) d (diff m g) ((a+1) % d) 0 =
    cell m d g ((a+1) % d) 0 - cell m d g a 0 := by
  have he (i : ℕ) : (i+1) % d = (a+1) % d ↔ i % d = a := by
    conv => rhs; rhs; rw [← Nat.mod_eq_of_lt ha]
    exact ⟨Nat.ModEq.add_right_cancel' 1, Nat.ModEq.add_right 1⟩
  simp only [cell,Nat.choose_zero_right,Nat.cast_one,← mul_ite_zero]
  rw [diff_sum m g (fun i => if i % d = (a+1) % d then (1:ℝ) else 0)]
  simp only [he,mul_sub,sum_sub_distrib]

lemma flat_total {m d : ℕ} {f : ℕ → ℝ} (hd : 0 < d) (h : flat m d f) :
    mom (range (m+1)) f 0 = 0 := by
  have hu : ∑ a ∈ range d, cell m d f a 0 = 0 := sum_eq_zero fun a ha =>
    h a (mem_range.mp ha)
  unfold cell at hu
  rw [sum_comm] at hu
  simpa [mom,mem_range,Nat.mod_lt _ hd] using hu

lemma flat_diff {m d : ℕ} {g : ℕ → ℝ} (hd : 0 < d) (h : flat m d g) :
    flat (m+1) d (diff m g) := by
  intro a ha
  obtain ⟨b,hb,he⟩ : ∃ b < d, (b+1) % d = a := by
    cases a with
    | zero => exact ⟨d-1,by omega,by rw [Nat.sub_add_cancel hd,Nat.mod_self]⟩
    | succ a => exact ⟨a,by omega,Nat.mod_eq_of_lt ha⟩
  rw [← he,diff_cell m g hb,h _ (Nat.mod_lt _ hd),h b hb,sub_zero]

lemma of_flat_diff {m d : ℕ} {g : ℕ → ℝ} (hd : 0 < d)
    (h : flat (m+1) d (diff m g)) (hz : mom (range (m+1)) g 0 = 0) :
    flat m d g := by
  have eq (a : ℕ) (ha : a < d) : cell m d g a 0 = cell m d g 0 0 := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have hu := diff_cell m g (show a < d by omega)
      rw [Nat.mod_eq_of_lt ha,h _ ha,ih (by omega)] at hu
      exact sub_eq_zero.mp hu.symm
  have hs : ∑ a ∈ range d, cell m d g a 0 = 0 := by
    unfold cell
    rw [sum_comm]
    simpa [mom,mem_range,Nat.mod_lt _ hd] using hz
  rw [sum_congr rfl (fun a ha => eq a (mem_range.mp ha)),sum_const,card_range,nsmul_eq_mul] at hs
  exact fun a ha => (eq a ha).trans ((mul_eq_zero.mp hs).resolve_left (by positivity))


lemma global_unique {m d r : ℕ} (hd : 0 < d) (hr : m < r+d) (f : ℕ → ℝ)
    (hf : flat m d f) (hm : ∀ j ≤ r, mom (range (m+1)) f j = 0) : f 0 = 0 := by
  have base (m : ℕ) (f : ℕ → ℝ) (hf : flat m d f) (hl : m < d) : f 0 = 0 := by
    have h := hf 0 hd
    unfold cell at h
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))] at h
    · simpa using h
    · intro i hi hn
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hl),
        ite_eq_right hn]
  induction r generalizing m f with
  | zero => exact base m f hf (by omega)
  | succ r ih =>
    by_cases hl : m < d
    · exact base m f hf hl
    cases m with
    | zero => omega
    | succ m =>
      let g := fun i => ∑ k ∈ range (i+1), f k
      have he (i : ℕ) (hi : i ∈ range (m+1+1)) : diff m g i = f i := by
        cases i with
        | zero => simp [diff,g]
        | succ i =>
          have hi' := mem_range.mp hi
          simp only [diff,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
          split
          · rename_i he
            have hu : g (i+1) = 0 := by
              rw [he]
              simpa [g,mom] using hm 0 (by omega)
            unfold g at hu ⊢
            rw [sum_range_succ] at hu
            linarith
          · simp [g,sum_range_succ _ (i+1)]
      have hdif : flat (m+1) d (diff m g) := by
        intro a ha
        rw [← hf a ha]
        unfold cell
        exact sum_congr rfl fun i hi => by rw [he i hi]
      have hj (j : ℕ) (h : j ≤ r) : mom (range (m+1)) g j = 0 := by
        apply neg_eq_zero.mp
        rw [← diff_mom,← hm (j+1) (by omega)]
        unfold mom
        exact sum_congr rfl fun i hi => by rw [he i hi]
      have hg := ih (m := m) (by omega) g (of_flat_diff hd hdif (hj 0 (by omega))) hj
      simpa [g] using hg

lemma global_witness {m d r : ℕ} (hd : 0 < d) (hr : r+d ≤ m) :
    ∃ f : ℕ → ℝ, f 0 ≠ 0 ∧ flat m d f ∧ ∀ j ≤ r, mom (range (m+1)) f j = 0 := by
  induction r generalizing m with
  | zero =>
    let f := fun i : ℕ => (if i = 0 then (1:ℝ) else 0) - if i = d then 1 else 0
    have hf : flat m d f := by
      intro a _
      have h0 : 0 ∈ range (m+1) := mem_range.mpr (by omega)
      have hm : d ∈ range (m+1) := mem_range.mpr (by omega)
      simp only [cell,Nat.choose_zero_right,Nat.cast_one,← mul_ite_zero]
      simp only [f,sub_mul,
        sum_sub_distrib,ite_mul,zero_mul,one_mul]
      rw [sum_ite_eq' _ 0,sum_ite_eq' _ d]
      simp only [ite_eq_left h0,ite_eq_left hm,Nat.zero_mod,Nat.mod_self]
      exact sub_self _
    refine ⟨f,by simp [f,hd.ne],hf,?_⟩
    intro j hj
    rw [show j = 0 by omega]
    exact flat_total hd hf
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨g,hg,hf,hm⟩ := ih (m := m) (by omega)
      refine ⟨diff m g,by simpa [diff] using hg,flat_diff hd hf,?_⟩
      rintro (_|j) hj
      · exact flat_total hd (flat_diff hd hf)
      · rw [diff_mom,hm j (by omega),neg_zero]


def obs (m : ℕ) (p : Finset ℕ → ℝ) (A : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ S ∈ (range m).powerset, if A ⊆ S then p S * w S.card else 0

def mass (m : ℕ) (p : Finset ℕ → ℝ) (i : ℕ) :=
  ∑ S ∈ (range m).powersetCard i, p S

def probe (m : ℕ) (f : ℕ → ℝ) (j : ℕ) (w : ℕ → ℝ) :=
  ∑ i ∈ range (m+1), f i * w i * (i.choose j:ℝ)

def tag (d a i : ℕ) : ℝ := if i % d = a then 1 else 0

lemma plain (m : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    probe m f j (fun _ => 1) = mom (range (m+1)) f j := by simp [probe,mom]

lemma tagged (m d : ℕ) (f : ℕ → ℝ) (a j : ℕ) :
    probe m f j (tag d a) = cell m d f a j := by simp [probe,tag,cell,mul_ite,ite_mul]

lemma aggregate (m : ℕ) (p : Finset ℕ → ℝ) (j : ℕ) (w : ℕ → ℝ) :
    ∑ A ∈ (range m).powersetCard j, obs m p A w = probe m (mass m p) j w := by
  unfold obs
  rw [sum_comm]
  calc
    _ = ∑ S ∈ (range m).powerset, p S * w S.card * (S.card.choose j:ℝ) := by
      refine sum_congr rfl fun S hS => ?_
      have he : ((range m).powersetCard j).filter (fun A => A ⊆ S) = S.powersetCard j := by
        ext A
        simp only [mem_filter,mem_powersetCard]
        exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (mem_powerset.mp hS),h.2⟩,h.1⟩⟩
      rw [← sum_filter,he,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_powerset,card_range]
      unfold probe mass
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul,sum_mul]
      exact sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]

lemma equality {m j : ℕ} {p q : Finset ℕ → ℝ} {w : ℕ → ℝ}
    (h : ∀ A ∈ (range m).powerset, A.card = j → obs m p A w = obs m q A w) :
    probe m (fun i => mass m p i - mass m q i) j w = 0 := by
  have he : probe m (mass m p) j w = probe m (mass m q) j w := by
    rw [← aggregate,← aggregate]
    exact sum_congr rfl fun A hA =>
      h A (mem_powerset.mpr (mem_powersetCard.mp hA).1) (mem_powersetCard.mp hA).2
  simp only [probe,sub_mul,sum_sub_distrib,sub_eq_zero]
  exact he

def lifted (m : ℕ) (f : ℕ → ℝ) (S : Finset ℕ) := f S.card / (m.choose S.card:ℝ)

lemma lift_obs {m : ℕ} (f : ℕ → ℝ) {A : Finset ℕ} (ha : A ⊆ range m) (w : ℕ → ℝ) :
    obs m (lifted m f) A w * (m.choose A.card:ℝ) = probe m f A.card w := by
  unfold obs probe
  rw [sum_powerset,card_range,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : A.card ≤ i
  · rw [← sum_filter]
    have he (S : Finset ℕ) (hS : S ∈ ((range m).powersetCard i).filter (A ⊆ ·)) :
        lifted m f S * w S.card = f i / (m.choose i:ℝ) * w i := by
      unfold lifted
      rw [(mem_powersetCard.mp (mem_filter.mp hS).1).2]
    rw [sum_congr rfl he,sum_const,card_filter_powersetCard_subset A (range m) i ha h,
      card_range,nsmul_eq_mul]
    have hn : (m.choose i:ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.mp (mem_range.mp hi))).ne'
    have hx : (m.choose i:ℝ) * i.choose A.card =
        (m.choose A.card:ℝ) * (m-A.card).choose (i-A.card) := by
      exact_mod_cast Nat.choose_mul h
    field_simp
    linear_combination -f i * w i * hx
  · rw [sum_eq_zero,zero_mul,Nat.choose_eq_zero_of_lt (by omega : i < A.card),Nat.cast_zero,mul_zero]
    intro S hS
    exact ite_eq_right fun hs => h ((mem_powersetCard.mp hS).2 ▸ card_le_card hs)


def probability (m : ℕ) (p : Finset ℕ → ℝ) :=
  (∀ S ∈ (range m).powerset, 0 ≤ p S) ∧ ∑ S ∈ (range m).powerset, p S = 1

lemma witness {m : ℕ} {f : ℕ → ℝ} (hn : f 0 ≠ 0) (hz : mom (range (m+1)) f 0 = 0) :
    ∃ p q, probability m p ∧ probability m q ∧ p ∅ ≠ q ∅ ∧
      ∀ A ∈ (range m).powerset, ∀ w, probe m f A.card w = 0 → obs m p A w = obs m q A w := by
  let b := lifted m f
  have hb : b ∅ ≠ 0 := by simpa [b,lifted] using hn
  have hobs (A : Finset ℕ) (ha : A ⊆ range m) (w : ℕ → ℝ) (h : probe m f A.card w = 0) :
      obs m b A w = 0 := by
    have hc : A.card ≤ m := by simpa using card_le_card ha
    have hp : (m.choose A.card:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hc).ne'
    exact (mul_eq_zero.mp ((lift_obs f ha w).trans h)).resolve_right hp
  have htot : ∑ S ∈ (range m).powerset, b S = 0 := by
    simpa [obs] using hobs ∅ (empty_subset _) (fun _ => 1) (by rw [plain,card_empty,hz])
  let z := ∑ S ∈ (range m).powerset, |b S|
  have hz' : 0 < z := sum_pos' (fun S _ => abs_nonneg _)
    ⟨∅,mem_powerset.mpr (empty_subset _),abs_pos.mpr hb⟩
  let q := fun S => z⁻¹ * |b S|
  let p := fun S => q S + z⁻¹ * b S
  have hq : probability m q := by
    refine ⟨fun S _ => mul_nonneg (by positivity) (abs_nonneg _),?_⟩
    unfold q
    rw [← mul_sum]
    exact inv_mul_cancel₀ hz'.ne'
  have hp : probability m p := by
    refine ⟨?_,?_⟩
    · intro S _
      unfold p q
      rw [← mul_add]
      exact mul_nonneg (by positivity) (by linarith [neg_le_abs (b S)])
    · unfold p
      rw [sum_add_distrib,hq.2,← mul_sum,htot,mul_zero,add_zero]
  refine ⟨p,q,hp,hq,fun he => mul_ne_zero (inv_ne_zero hz'.ne') hb (add_eq_left.mp he),?_⟩
  intro A ha w h
  calc
    _ = obs m q A w + z⁻¹ * obs m b A w := by
      simp only [obs,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun S _ => ?_
      by_cases hs : A ⊆ S <;> simp [p,hs,add_mul,mul_assoc]
    _ = _ := by rw [hobs A (mem_powerset.mp ha) w h,mul_zero,add_zero]

end
end ResidueMoment
open ResidueMoment

theorem Conjectures.TriangleLogSaving.Mbp01 : (
open scoped Classical in
∀ m d r : ℕ, 1 ≤ d →
let U := (Finset.range m).powerset
let prob := fun p : Finset ℕ → ℝ => (∀ S ∈ U, 0 ≤ p S) ∧ ∑ S ∈ U, p S = 1
let readout := fun (p : Finset ℕ → ℝ) (A : Finset ℕ) (f : ℕ → ℝ) =>
 ∑ S ∈ U, if A ⊆ S then p S*f S.card else 0
let same := fun (p q : Finset ℕ → ℝ) (A : Finset ℕ) =>
 ∀ j < d, let f := fun x : ℕ => if x % d = j then (1:ℝ) else 0
          readout p A f = readout q A f
((∀ p q, prob p → prob q → same p q ∅ →
 (∀ A ∈ U, A.card ≤ r → readout p A (fun _ => 1) = readout q A (fun _ => 1)) →
 p ∅ = q ∅) ↔ m+1 ≤ r+d) ∧
((∀ p q, prob p → prob q → (∀ A ∈ U, A.card ≤ r → same p q A) →
 p ∅ = q ∅) ↔ m/d ≤ r)) := by
  intro m d r hd U prob readout same
  constructor
  · constructor
    · intro h
      by_contra! hr
      obtain ⟨f,hn,hf,hm⟩ := global_witness (m := m) (r := r) hd (by omega)
      obtain ⟨p,q,hp,hq,hne,he⟩ := witness hn (hm 0 (by omega))
      apply hne
      apply h p q hp hq
      · intro a ha
        apply he ∅ (mem_powerset.mpr (empty_subset _)) (tag d a)
        rw [tagged,card_empty,hf a ha]
      · intro A hA hc
        apply he A hA (fun _ => 1)
        rw [plain,hm _ hc]
    · intro hr p q _ _ hs ho
      let f := fun i => mass m p i - mass m q i
      have hf : flat m d f := by
        intro a ha
        rw [← tagged]
        apply equality
        intro A _ hA
        rw [card_eq_zero.mp hA]
        exact hs a ha
      have hm (j : ℕ) (hj : j ≤ r) : mom (range (m+1)) f j = 0 := by
        rw [← plain]
        exact equality fun A hA hc => ho A hA (hc.trans_le hj)
      have he := global_unique (r := r) hd hr f hf hm
      simpa [f,mass,sub_eq_zero] using he
  · constructor
    · intro h
      by_contra! hr
      obtain ⟨f,_,hn,hf,_⟩ := pulse hd (Nat.zero_le (m % d))
      have h0 := hn 0 (by simp [block])
      have hflat : flat m d f := fun a _ => hf a 0 (by omega)
      obtain ⟨p,q,hp,hq,hne,he⟩ := witness h0 (flat_total hd hflat)
      apply hne
      apply h p q hp hq
      intro A hA hc a _
      apply he A hA (tag d a)
      rw [tagged,hf a _ (by omega)]
    · intro hr p q _ _ hs
      let f := fun i => mass m p i - mass m q i
      have hf : f 0 = 0 := by
        apply isolate (block m d 0) f 0 (by simp [block])
        intro j hj
        rw [block_size hd hd,ite_eq_left (Nat.zero_le _)] at hj
        rw [← block_mom,← tagged]
        exact equality fun A hA hc => hs A hA (by omega) 0 hd
      simpa [f,mass,sub_eq_zero] using hf
