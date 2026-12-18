import Conjectures.Cuts.Refuteef134a5ee38b1499f7090b13.Progression
namespace Rev23

lemma plane_iff {j t : ℕ} (hj : j < 1450) (ht : t < width) (b : Bool) :
    (plane b (2*j+3)).testBit t = true ↔ on (2*j+3) = true ∧ proper (num b t) (2*j+3) := by
  have he := shift_iff hj ht b
  have hl := stage_bound j hj
  unfold plane
  split
  · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      rep_bit (by omega : 0 < 2*j+3)]
    have ht' : t-shift b (2*j+3) < (2*j+3)*2^stages (2*j+3) := by omega
    simp only [ht', and_true]; tauto
  · rename_i h; simp [h]

theorem marked {t u : ℕ} (hu : u ≤ 1450) (ht : t < width) (b : Bool) :
    (sieve b u).testBit t = true ↔ (b=false ∧ t=0) ∨
      ∃ j < u, on (2*j+3) = true ∧ proper (num b t) (2*j+3) := by
  induction u with
  | zero =>
    cases b <;> cases t <;> simp [sieve,Nat.testBit_add_one]
  | succ u ih =>
    rw [sieve,Nat.testBit_or,Bool.or_eq_true,ih (by omega),plane_iff (by omega) ht]
    constructor
    · rintro ((hc|⟨j,hj,g⟩)|h)
      · exact Or.inl hc
      · exact Or.inr ⟨j,by omega,g⟩
      · exact Or.inr ⟨u,by omega,h⟩
    · rintro (h|⟨j,hj,g⟩)
      · exact Or.inl (Or.inl h)
      by_cases eq : j=u
      · exact Or.inr (eq ▸ g)
      · exact Or.inl (Or.inr ⟨j,by omega,g⟩)

theorem rejected {t : ℕ} (ht : t < width) (b : Bool) :
    (sieve b 1450).testBit t = true ↔ ¬(num b t).Prime := by
  rw [marked le_rfl ht]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨j,_,_,h,hlt⟩) hp
    · exact Nat.not_prime_one hp
    · have := (Nat.dvd_prime hp).mp h
      omega
  · intro h
    by_cases he : b=false ∧ t=0
    · exact Or.inl he
    right
    have hl : 2 ≤ num b t := by unfold width at ht;cases b <;> simp [num] at * <;> omega
    have ho : num b t % 2 = 1 := by unfold width at ht;cases b <;> simp only [num, Bool.false_eq_true,ite_false, ite_true] <;> omega
    have hu : num b t < 2903^2 := by unfold width at ht;cases b <;> simp [num] <;> omega
    let d := (num b t).minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hv : d ∣ num b t := Nat.minFac_dvd _
    have h₂ := hd.two_le
    have hodd : ¬ 2 ∣ d := fun e => (show ¬2 ∣ num b t by omega) (e.trans hv)
    have hx : d ≤ (num b t).sqrt := by
      by_contra! hf
      apply h
      refine Nat.prime_def_le_sqrt.mpr ⟨hl,?_⟩
      intro a ha hb hc
      have hg : d ≤ a := Nat.minFac_le_of_dvd ha hc
      omega
    have hsmall := Nat.sqrt_lt.mpr (show num b t < 2903*2903 from hu)
    refine ⟨(d-3)/2,by omega,?_⟩
    rw [show 2*((d-3)/2)+3=d by omega]
    have := Nat.le_of_dvd (by omega) hv
    have hne : d ≠ num b t := fun e => h (e ▸ hd)
    exact ⟨on_prime hd,hv,by omega⟩
end Rev23
