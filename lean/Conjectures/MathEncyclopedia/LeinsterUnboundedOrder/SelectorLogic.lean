import Mathlib

namespace LeinsterSelector
open BigOperators
abbrev F₂ := ZMod 2

def bitCount : List F₂ → ℕ
  | [] => 0
  | a :: as => (if a = 0 then 0 else 1) + bitCount as

def hotState (x : F₂) : List F₂ → F₂ × F₂
  | [] => (x,0)
  | a :: as =>
      let s := hotState x as
      ((1+a)*s.1,(1+a)*s.2+a*s.1)

private theorem bit_cases (a : F₂) : a=0 ∨ a=1 := by
  have hv : a.val=0 ∨ a.val=1 := by have := a.val_lt; omega
  rcases hv with hv | hv
  · left
    calc
      a=(a.val:F₂) := a.natCast_zmod_val.symm
      _=0 := by rw [hv]; norm_num
  · right
    calc
      a=(a.val:F₂) := a.natCast_zmod_val.symm
      _=1 := by rw [hv]; norm_num

theorem hotState_eq (x : F₂) (as : List F₂) :
    hotState x as =
      (if bitCount as=0 then x else 0, if bitCount as=1 then x else 0) := by
  induction as with
  | nil => simp [hotState,bitCount]
  | cons a as ih =>
    rcases bit_cases a with rfl | rfl
    · simp [hotState,bitCount,ih]
    · have h2 : (1+1:F₂)=0 := by decide
      have hn0 : ¬ 1+bitCount as=0 := by omega
      have hn1 : 1+bitCount as=1 ↔ bitCount as=0 := by omega
      simp [hotState,bitCount,ih,h2,hn0,hn1]

def oneHotIndicator (as : List F₂) : F₂ := if bitCount as=1 then 1 else 0

theorem hotState_second (x : F₂) (as : List F₂) :
    (hotState x as).2=oneHotIndicator as*x := by
  rw [hotState_eq]
  simp only [oneHotIndicator]
  split_ifs <;> simp

def basis {n : ℕ} (a : Fin n) : Fin n → F₂ := Pi.single a 1

private theorem bitCount_eq_countP (as : List F₂) :
    bitCount as=as.countP (fun a => a≠0) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rcases bit_cases a with rfl | rfl <;> simp [bitCount,List.countP_cons,ih,add_comm]

theorem bitCount_basis {n : ℕ} (a : Fin n) :
    bitCount (List.ofFn (basis a))=1 := by
  rw [bitCount_eq_countP]
  simp only [List.countP_ofFn]
  have he : ({x : Fin n | decide (basis a x≠0)=true} : Finset (Fin n))={a} := by
    ext x
    simp [basis,Pi.single_apply]
  rw [he]
  simp

variable {A D I T : ℕ}

def digitValue (e : Fin A → Fin D → Fin I → Fin T → F₂)
    (p : Fin A → F₂) (q : Fin D → F₂) (v : Fin I → F₂) (w : Fin T → F₂) : F₂ :=
  ∑ t, w t * ∑ a, ∑ i, (∑ d, e a d i t * q d) * (p a*v i)

theorem digitValue_basis (e : Fin A → Fin D → Fin I → Fin T → F₂)
    (a : Fin A) (d : Fin D) (i : Fin I) (t : Fin T) :
    digitValue e (basis a) (basis d) (basis i) (basis t)=e a d i t := by
  simp [digitValue,basis,Pi.single_apply]

def tailGate (ζ w : Fin T → F₂) : F₂ :=
  ∏ s, (1+ζ s * ∑ t ∈ Finset.univ.filter (fun t : Fin T => t ≤ s), w t)

def TailZero (ζ : Fin T → F₂) (t : Fin T) : Prop := ∀ s, t ≤ s → ζ s=0

private theorem basis_prefix (t s : Fin T) :
    (∑ u ∈ Finset.univ.filter (fun u : Fin T => u ≤ s), basis t u)=
      if t ≤ s then 1 else 0 := by
  simp [basis,Pi.single_apply]

open scoped Classical in
theorem tailGate_basis (ζ : Fin T → F₂) (t : Fin T) :
    tailGate ζ (basis t)=if TailZero ζ t then 1 else 0 := by
  classical
  unfold tailGate
  simp only [basis_prefix]
  by_cases H : TailZero ζ t
  · rw [if_pos H]
    apply Finset.prod_eq_one
    intro s hs
    by_cases hts : t ≤ s
    · simp [hts,H s hts]
    · simp [hts]
  · rw [if_neg H]
    have he : ∃ s, t ≤ s ∧ ζ s≠0 := by
      unfold TailZero at H
      push_neg at H
      exact H
    obtain ⟨s,hts,hs⟩ := he
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    rcases bit_cases (ζ s) with hz | hz
    · exact (hs hz).elim
    · simp [hts,hz,show (1+1:F₂)=0 by decide]

def zeroGate {U : ℕ} (u : Fin U → F₂) : F₂ := ∏ s, (1+u s)

theorem zeroGate_eq {U : ℕ} (u : Fin U → F₂) :
    zeroGate u=if (∀ s, u s=0) then 1 else 0 := by
  classical
  by_cases H : ∀ s, u s=0
  · simp [zeroGate,H]
  · rw [if_neg H]
    obtain ⟨s,hs⟩ : ∃ s, u s≠0 := by simpa only [not_forall] using H
    unfold zeroGate
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    rcases bit_cases (u s) with hz | hz
    · exact (hs hz).elim
    · simp [hz,show (1+1:F₂)=0 by decide]

theorem gammaGate (γ η : F₂) : 1+γ+η=if γ=η then 1 else 0 := by
  rcases bit_cases γ with rfl | rfl <;>
    rcases bit_cases η with rfl | rfl <;> decide

end LeinsterSelector


namespace LeinsterSelector
open BigOperators

theorem bitCount_ofFn {n : ℕ} (vs : Fin n → F₂) :
    bitCount (List.ofFn vs)=(Finset.univ.filter (fun a => vs a≠0)).card := by
  rw [bitCount_eq_countP,List.countP_ofFn]
  simp

theorem basis_exists_of_bitCount {n : ℕ} (vs : Fin n → F₂)
    (h : bitCount (List.ofFn vs)=1) : ∃ a, vs=basis a := by
  classical
  rw [bitCount_ofFn] at h
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h
  refine ⟨a,?_⟩
  funext u
  have hmem : vs u≠0 ↔ u=a := by
    have he := congrArg (fun s : Finset (Fin n) => u∈s) ha
    simpa using he
  by_cases hua : u=a
  · have hne := hmem.mpr hua
    rcases bit_cases (vs u) with hz | hz
    · exact (hne hz).elim
    · rw [hz]
      simp [basis,Pi.single_apply,hua]
  · have hz : vs u=0 := by by_contra hn; exact hua (hmem.mp hn)
    simp [basis,Pi.single_apply,hua,hz]

theorem oneHotIndicator_basis {n : ℕ} (a : Fin n) :
    oneHotIndicator (List.ofFn (basis a))=1 := by simp [oneHotIndicator,bitCount_basis]

end LeinsterSelector
