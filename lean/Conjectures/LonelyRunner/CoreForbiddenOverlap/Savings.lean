import Conjectures.LonelyRunner.CoreForbiddenOverlap.Measure
import Mathlib.Tactic.Tauto

open Set MeasureTheory
open scoped Classical
noncomputable section
namespace CoreOverlap

def total (a b c : ℕ) : ℝ := both a b + both a c + both b c
def leastPair (a b c : ℕ) : ℝ := min (both a b) (min (both a c) (both b c))
def topTwo (a b c : ℕ) : ℝ := total a b c - leastPair a b c
def credit (a b c : ℕ) : ℝ := total a b c - three a b c

theorem three_flip (a b c : ℕ) : three a b c = three b a c := by
  rw [three, three, inter_comm (bad a) (bad b)]

theorem three_le_all (a b c : ℕ) :
    three a b c ≤ both a b ∧ three a b c ≤ both a c ∧ three a b c ≤ both b c :=
  ⟨three_le_left a b c, by rw [three_swap]; exact three_le_left a c b,
    by rw [three_cycle]; exact three_le_left b c a⟩

theorem three_le_least (a b c : ℕ) : three a b c ≤ leastPair a b c := by
  simp only [leastPair, le_min_iff]
  exact three_le_all a b c

theorem corner_eq (a b c : ℕ) :
    vol (bad a ∩ (bad b ∪ bad c)) = both a b + both a c - three a b c := by
  have he := measureReal_union_add_inter ((bad_meas a).inter (bad_meas c))
    (smallVol ((inter_subset_left (t:=bad b)).trans (bad_sub a)))
    (smallVol (inter_subset_left.trans (bad_sub a)))
  rw [← inter_union_distrib_left, ← inter_inter_distrib_left, ← inter_assoc] at he
  exact eq_sub_of_add_eq he

theorem gain_eq (a b c : ℕ) : gain a b c = topTwo a b c - three a b c := by
  rw [gain, corner_eq, corner_eq, corner_eq, ← three_flip a b c, three_cycle c a b]
  rw [both_comm b a, both_comm c a, both_comm c b, topTwo, total, leastPair]
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem gain_scale {n : ℕ} (hn : 0 < n) (a b c : ℕ) :
    gain (n*a) (n*b) (n*c) = gain a b c := by
  simp only [gain_eq,topTwo,total,leastPair,both_scale hn,three_scale hn]

theorem credit_scale {n : ℕ} (hn : 0 < n) (a b c : ℕ) :
    credit (n*a) (n*b) (n*c) = credit a b c := by
  simp only [credit,total,both_scale hn,three_scale hn]

theorem topTwo_pairs (a b c : ℕ) :
    both a b + both a c ≤ topTwo a b c ∧
    both a b + both b c ≤ topTwo a b c ∧
    both a c + both b c ≤ topTwo a b c := by
  have hm : leastPair a b c ≤ both a b ∧ leastPair a b c ≤ both a c ∧
      leastPair a b c ≤ both b c :=
    ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  unfold topTwo total
  constructor
  · linarith [hm.2.2]
  constructor
  · linarith [hm.2.1]
  · linarith [hm.1]

theorem topTwo_credit (a b c : ℕ) : topTwo a b c ≤ credit a b c :=
  sub_le_sub_left (three_le_least a b c) _

theorem gain_pairs (a b c : ℕ) :
    both a b ≤ gain a b c ∧ both a c ≤ gain a b c ∧ both b c ≤ gain a b c := by
  rw [gain_eq]
  obtain ⟨h₁,h₂,h₃⟩ := topTwo_pairs a b c
  obtain ⟨t₁,t₂,t₃⟩ := three_le_all a b c
  exact ⟨by linarith,by linarith,by linarith⟩

theorem gain_credit (a b c : ℕ) : gain a b c ≤ credit a b c := by
  rw [gain_eq, topTwo, credit]
  have hh : 0 ≤ leastPair a b c :=
    le_min measureReal_nonneg (le_min measureReal_nonneg measureReal_nonneg)
  linarith

theorem forbidden_insert (a : ℕ) (S : Finset ℕ) :
    forbidden (insert a S) = bad a ∪ forbidden S := by
  ext t
  simp only [forbidden, mem_ofPred_eq, Finset.mem_insert, mem_union]
  constructor
  · rintro ⟨v,h|h,hv⟩
    · exact Or.inl (h ▸ hv)
    · exact Or.inr ⟨v,h,hv⟩
  · rintro (h|⟨v,h,hv⟩)
    · exact ⟨a,Or.inl rfl,h⟩
    · exact ⟨v,Or.inr h,hv⟩

theorem saving_insert {a : ℕ} {S : Finset ℕ} (ha : 0 < a) (hne : a ∉ S) :
    saving (insert a S) = saving S + vol (bad a ∩ forbidden S) := by
  have he : vol (bad a ∪ forbidden S) + vol (bad a ∩ forbidden S) =
      vol (bad a) + vol (forbidden S) :=
    measureReal_union_add_inter (forbidden_meas S) (smallVol (bad_sub a))
      (smallVol (forbidden_sub S))
  rw [bad_vol ha] at he
  rw [saving, saving, forbidden_insert, Finset.card_insert_of_notMem hne, Nat.cast_add,
    Nat.cast_one]
  linarith

theorem forbidden_single (a : ℕ) : forbidden {a} = bad a := by
  ext t
  simp [forbidden]

theorem saving_three {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    saving {a,b,c} = credit a b c := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have h₁ : a ∉ ({b,c} : Finset ℕ) := by simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have h₂ : b ∉ ({c} : Finset ℕ) := by simp [hbc.ne]
  rw [saving_insert ha h₁, saving_insert hb h₂, forbidden_insert, forbidden_single, corner_eq,
    saving, forbidden_single, bad_vol hc, Finset.card_singleton, Nat.cast_one, credit, total]
  unfold both
  ring

theorem saving_scale {n : ℕ} (hn : 0 < n) (S : Finset ℕ) :
    saving (S.image (fun a => n*a)) = saving S := by
  let p := fun t => ∃ a ∈ S, hits a t
  have eq₁ : forbidden S = spanSet p := by
    ext t
    simp only [forbidden,p,bad,spanSet,mem_ofPred_eq]
    constructor
    · rintro ⟨a,ha,ht,h⟩
      exact ⟨ht,a,ha,h⟩
    · rintro ⟨ht,a,ha,h⟩
      exact ⟨a,ha,ht,h⟩
  have eq₂ : forbidden (S.image (fun a => n*a)) = spanSet (fun t => p (n*t)) := by
    ext t
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      exact ⟨h.1,a,ha,(scaled_hits a n t).mp h.2⟩
    · rintro ⟨ht,a,ha,h⟩
      exact ⟨n*a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,ht,(scaled_hits a n t).mpr h⟩
  have hm : MeasurableSet {t | p t} := by
    rw [show {t | p t} = ⋃ a ∈ S, {t | hits a t} by ext t; simp [p]]
    exact S.measurableSet_biUnion fun a _ => hits_meas a
  have hp (t) : p (t+1) ↔ p t := by simp only [p, hits_period]
  have hi : Function.Injective (fun a : ℕ => n*a) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hn h
  rw [saving, saving, eq₁, eq₂, scale_vol hm hp hn, Finset.card_image_of_injective _ hi]

end CoreOverlap
