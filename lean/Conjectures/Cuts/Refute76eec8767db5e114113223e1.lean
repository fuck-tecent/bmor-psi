import Mathlib
namespace Cost
open Finset
abbrev I := Fin 4
def P := (Ico 3 65854).filter Nat.Prime
def r (p : ℕ) := (P.filter (fun q => q < p)).card % 4
def R (p : ℕ) := ((Ico 3 p).filter Nat.Prime).card % 4
def u : I → ℕ := ![12,2063,3958,6981]
def v (j : ℕ) := if j = 0 then 300 else if j = 1 then 540 else if j = 2 then 1596 else 0
def X : I → ℕ := ![3,47,59,89]
def Y : I → ℕ := ![3,41,71,83]
def test (t : ℕ) := 257 < t ∧ t ≤ 257*257 ∧ Nat.Coprime t (Nat.factorial 257)
instance (t : ℕ) : Decidable (test t) := by unfold test;infer_instance
lemma testOk (t : ℕ) (a : 257 < t) (b : t ≤ 257*257) : test t ↔ t.Prime := by
  constructor
  · rintro ⟨_,_,h⟩
    by_contra e
    have m := Nat.minFac_sq_le_self (by omega : 0 < t) e
    have d := Nat.minFac_prime (by omega : t ≠ 1)
    have l : t.minFac ≤ 257 := by nlinarith
    exact d.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd t) (Nat.dvd_factorial d.pos l))
  intro h
  exact ⟨a,b,h.coprime_iff_not_dvd.mpr (fun e => (Nat.not_le.mpr a) ((Nat.Prime.dvd_factorial h).mp e))⟩
def quick (i : I) (p : ℕ) := 3 ≤ p ∧ p < 65854 ∧ p.Prime ∧
  3 ≤ 65854+24*i.val-p ∧ 65854+24*i.val-p < 65854 ∧ (if p < 100 then test (65854+24*i.val-p) else (65854+24*i.val-p).Prime)
instance (i : I) (p : ℕ) : Decidable (quick i p) := by unfold quick;infer_instance
lemma ranks {p : ℕ} (h : p < 65854) : r p = R p := by
  unfold r R
  congr 2
  ext q
  simp only [P,mem_filter,mem_Ico]
  grind only
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
lemma small : ∀ i : I, ∀ p : Fin 100, quick i p.val →
    u i + v (R p.val) ≤ p.val^2+(i.val+1)*p.val+300 := by decide +kernel
lemma low (i : I) (p : ℕ) (h : quick i p) :
    u i + v (r p) ≤ p^2+(i.val+1)*p+300 := by
  rw [ranks h.2.1]
  by_cases hp : p < 100
  · exact small i ⟨p,hp⟩ h
  have e := (show ∀ j : I, u j ≤ 6981 by decide +kernel) i
  have d : v (R p) ≤ 1596 := by unfold v;split_ifs <;> omega
  have := Nat.pow_le_pow_left (show 100 ≤ p by omega) 2
  omega
set_option maxRecDepth 8192 in
lemma ex : (∀ i, quick i (X i)) ∧ (∀ i, quick i (Y i)) ∧
    (∀ i j, R (X i) = R (X j) → i = j) ∧
    (∀ i j, R (Y i) = R (Y j) → i = j) := by decide +kernel

def C (x : I → ℕ) := ∑ i, ((x i)^2+(i.val+1)*x i)
lemma bound (x : I → ℕ) (h : ∀ i, quick i (x i)) (hi : Function.Injective fun i => r (x i)) :
    14250 ≤ C x := by
  let f : I → I := fun i => ⟨r (x i),Nat.mod_lt _ (by decide)⟩
  have hf : Function.Injective f := fun _ _ e => hi (congrArg Fin.val e)
  have e : (∑ i, v (r (x i))) = ∑ j : I, v j.val :=
    Equiv.sum_comp (Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩) (fun j : I => v j.val)
  have g := sum_le_sum (s := univ) (fun i _ => low i (x i) (h i))
  rw [sum_add_distrib,e,sum_add_distrib] at g
  have eu : (∑ i, u i) = 13014 := by decide +kernel
  have ev : (∑ j : I, v j.val) = 2436 := by decide +kernel
  rw [eu,ev,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at g
  unfold C
  omega
lemma done (x : I → ℕ) (hx : ∀ i, quick i (x i))
    (hi : Function.Injective fun i => r (x i))
    (h : ∀ y, (∀ i, quick i (y i)) → (Function.Injective fun i => r (y i)) → y ≠ x → C x < C y) : False := by
  have h1 := bound x hx hi
  have inj (y : I → ℕ) (a : ∀ i, quick i (y i)) (b : ∀ i j, R (y i) = R (y j) → i = j) :
      Function.Injective fun i => r (y i) := by
    intro i j e
    apply b
    rwa [← ranks (a i).2.1,← ranks (a j).2.1]
  by_cases e : X = x
  · have t := h Y ex.2.1 (inj Y ex.2.1 ex.2.2.2)
      (by rw [← e];intro d; exact (by decide : Y 1 ≠ X 1) (congrFun d 1))
    rw [show C Y = 14250 by decide +kernel] at t
    omega
  have t := h X ex.1 (inj X ex.1 ex.2.2.1) e
  rw [show C X = 14250 by decide +kernel] at t
  omega
end Cost
open Cost
theorem Conjectures.Cuts.Refute76eec8767db5e114113223e1 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let k := Nat.log 2 (Nat.log 2 n)
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let S := fun p : ℕ => (Finset.univ : Finset (Fin k)).filter
        (fun i => n+k.factorial*i.val-p ∈ P)
      let r := fun p : ℕ => (P.filter (fun q => q < p)).card % k
      let V := fun x : Fin k → ℕ =>
        (∀ i, x i ∈ P ∧ i ∈ S (x i)) ∧ Function.Injective (fun i => r (x i))
      let C := fun x : Fin k → ℕ => ∑ i, ((x i)^2 + (i.val+1)*x i)
      ∃ x : Fin k → ℕ, V x ∧ ∀ y : Fin k → ℕ, V y → y ≠ x → C x < C y) := by

  intro h
  obtain ⟨x,⟨hx,hi⟩,hm⟩ := h 65854 (by decide) ⟨32927,rfl⟩
  have e (y : I → ℕ) : (∀ i, y i ∈ P ∧ i ∈ (Finset.univ : Finset I).filter
      (fun j => 65854+24*j.val-y i ∈ P)) ↔ ∀ i, quick i (y i) := by
    simp only [P,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Ico,quick]
    apply forall_congr' 
    intro i
    by_cases e : y i < 100
    · rw [if_pos e,testOk _ (by omega) (by omega)]
      simp only [and_assoc]
    rw [if_neg e]
    simp only [and_assoc]
  exact done x ((e x).mp hx) hi (fun y a b => hm y ⟨(e y).mpr a,b⟩)
