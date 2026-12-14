import Conjectures.LonelyRunner.CoreForbiddenOverlap.Coverage
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.List.Sublists

open Finset
namespace CoreOverlap

def positive (T : Finset ℕ) := ∀ v ∈ T, 0 < v
def structuredSet (T : Finset ℕ) := ∀ a b c : ℕ, a ∈ T → b ∈ T → c ∈ T →
  a < b → b < c → special a b c
def small (k : ℕ) (T : Finset ℕ) :=
  T.card = k ∧ positive T ∧ T.gcd id = 1 ∧ structuredSet T

def family (ls : List (List ℕ)) : Finset (Finset ℕ) := (ls.map List.toFinset).toFinset
def fourSet := family fours
def fiveSet := family fives

def tripleCheck (a b c : ℕ) : Bool :=
  decide (c ≤ b) || decide (a+b = c) || decide (primitive a b c ∈ exceptions)

def structureCheck (l : List ℕ) : Bool :=
  l.all fun a => l.all fun b => decide (b ≤ a) || l.all (tripleCheck a b)

def groupCheck (k : ℕ) (l : List ℕ) : Bool :=
  decide (l.length = k) && decide l.Nodup && (l.all fun a => decide (0 < a)) &&
  (l.any fun a => l.any fun b => decide (Nat.gcd a b = 1)) && structureCheck l

def tails (x y : ℕ) : List ℕ :=
  (x+y) :: (exceptions.filter fun u => decide (u.1 = x ∧ u.2.1 = y)).map fun u => u.2.2

def sameGroup (l w : List ℕ) : Bool :=
  (l.all fun a => decide (a ∈ w)) && (w.all fun a => decide (a ∈ l))

def familyCheck (l : List ℕ) : Bool :=
  decide (l.length < 4) || !structureCheck l ||
    fours.any (sameGroup l) || fives.any (sameGroup l)

def startCheck (p : ℕ × ℕ) : Bool :=
  (tails p.1 p.2).sublists.all (fun l => familyCheck (p.1 :: p.2 :: l))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem group_data : fours.all (groupCheck 4) = true ∧ fives.all (groupCheck 5) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
theorem start_data :
    (exceptions.all fun u => decide ((u.1,u.2.1) ∈ starts)) = true ∧
      starts.all startCheck = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem group_sizes : fourSet.card = 37 ∧ fiveSet.card = 5 := by
  decide +kernel

theorem structureCheck_iff (l : List ℕ) : structureCheck l = true ↔ structuredSet l.toFinset := by
  constructor
  · intro h a b c ha hb hc hab hbc
    have h₁ := List.all_eq_true.mp h a (List.mem_toFinset.mp ha)
    have h₂ := List.all_eq_true.mp h₁ b (List.mem_toFinset.mp hb)
    rcases Bool.or_eq_true_iff.mp h₂ with h'|h'
    · exact (hab.not_ge (of_decide_eq_true h')).elim
    have h₃ := List.all_eq_true.mp h' c (List.mem_toFinset.mp hc)
    simp only [tripleCheck,Bool.or_eq_true,decide_eq_true_eq] at h₃
    exact (or_assoc.mp h₃).resolve_left hbc.not_ge
  · intro h
    apply List.all_eq_true.mpr
    intro a ha
    apply List.all_eq_true.mpr
    intro b hb
    apply Bool.or_eq_true_iff.mpr
    by_cases hba : b ≤ a
    · exact Or.inl (decide_eq_true hba)
    apply Or.inr
    apply List.all_eq_true.mpr
    intro c hc
    simp only [tripleCheck,Bool.or_eq_true,decide_eq_true_eq,or_assoc]
    by_cases hcb : c ≤ b
    · exact Or.inl hcb
    exact Or.inr (h a b c (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
      (List.mem_toFinset.mpr hc) (lt_of_not_ge hba) (lt_of_not_ge hcb))

theorem family_mem {ls : List (List ℕ)} {T : Finset ℕ} :
    T ∈ family ls ↔ ∃ l ∈ ls, l.toFinset = T := by
  rw [family, List.mem_toFinset, List.mem_map]

theorem group_valid {k : ℕ} {l : List ℕ} (h : groupCheck k l = true) : small k l.toFinset := by
  simp only [groupCheck,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hl,hd⟩,hp⟩,a,ha,b,hb,hg⟩,hs⟩ := h
  refine ⟨(List.toFinset_card_of_nodup hd).trans hl,?_,?_,(structureCheck_iff l).mp hs⟩
  · intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hp v (List.mem_toFinset.mp hv))
  · have h₁ : l.toFinset.gcd id ∣ a := Finset.gcd_dvd (List.mem_toFinset.mpr ha)
    have h₂ : l.toFinset.gcd id ∣ b := Finset.gcd_dvd (List.mem_toFinset.mpr hb)
    exact Nat.eq_one_of_dvd_one (hg ▸ Nat.dvd_gcd h₁ h₂)

theorem four_small {T : Finset ℕ} (h : T ∈ fourSet) : small 4 T := by
  obtain ⟨l,hl,rfl⟩ := family_mem.mp h
  exact group_valid (List.all_eq_true.mp group_data.1 l hl)

theorem five_small {T : Finset ℕ} (h : T ∈ fiveSet) : small 5 T := by
  obtain ⟨l,hl,rfl⟩ := family_mem.mp h
  exact group_valid (List.all_eq_true.mp group_data.2 l hl)

theorem match_mem {ls : List (List ℕ)} {l : List ℕ}
    (h : ls.any (sameGroup l) = true) : l.toFinset ∈ family ls := by
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp h
  refine family_mem.mpr ⟨w,hw,?_⟩
  ext x
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp he
  simp only [List.mem_toFinset]
  exact ⟨fun h' => of_decide_eq_true (List.all_eq_true.mp h₂ x h'),
    fun h' => of_decide_eq_true (List.all_eq_true.mp h₁ x h')⟩

theorem family_sound {l : List ℕ} (h : familyCheck l = true)
    (hc : 4 ≤ l.toFinset.card) (hs : structuredSet l.toFinset) :
    l.toFinset ∈ fourSet ∨ l.toFinset ∈ fiveSet := by
  simp only [familyCheck,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ((h|h)|h)|h
  · have := List.toFinset_card_le l
    omega
  · rw [(structureCheck_iff l).mpr hs] at h
    contradiction
  · exact Or.inl (match_mem h)
  · exact Or.inr (match_mem h)

end CoreOverlap
