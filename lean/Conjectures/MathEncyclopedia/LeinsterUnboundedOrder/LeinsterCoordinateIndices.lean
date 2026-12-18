import Mathlib

namespace SelectionLeinster

open BigOperators

abbrev CutDigits (k b : ℕ) :=
  {p : Fin (k+1) × Fin b // (p.1:ℕ)*b+(p.2:ℕ) ≤ k*b}

 
def cutDigitEquiv (k b : ℕ) (hb : 0 < b) :
    CutDigits k b ≃ Fin (k*b+1) where
  toFun p := ⟨k*b-((p.1.1:ℕ)*b+(p.1.2:ℕ)),by omega⟩
  invFun j := by
    let n := k*b-j
    have h0 : n < (k+1)*b := by
      rw [Nat.add_mul,one_mul]
      omega
    let a : Fin (k+1) := ⟨n/b,(Nat.div_lt_iff_lt_mul hb).2 h0⟩
    let c : Fin b := ⟨n % b,Nat.mod_lt _ hb⟩
    have h := Nat.div_add_mod n b
    refine ⟨(a,c),?_⟩
    change n/b*b+n % b ≤ k*b
    rw [mul_comm (n/b),h]
    dsimp [n]
    omega
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · change (k*b-(k*b-((p.1.1:ℕ)*b+(p.1.2:ℕ))))/b = (p.1.1:ℕ)
      rw [Nat.sub_sub_self p.2]
      rw [Nat.mul_comm (p.1.1:ℕ) b, Nat.mul_add_div hb]
      rw [Nat.div_eq_of_lt p.1.2.isLt, add_zero]
    · change (k*b-(k*b-((p.1.1:ℕ)*b+(p.1.2:ℕ)))) % b = (p.1.2:ℕ)
      rw [Nat.sub_sub_self p.2]
      simpa using Nat.mod_eq_of_lt p.1.2.isLt
  right_inv j := by
    apply Fin.ext
    change k*b-((k*b-j)/b*b+(k*b-j) % b) = (j:ℕ)
    rw [mul_comm ((k*b-j)/b), Nat.div_add_mod]
    omega

 
theorem lexicographic_cut {a c b α δ : ℕ} (hc : c < b) (hδ : δ < b) :
    a*b+c < α*b+δ ↔ a < α ∨ a=α ∧ c<δ := by
  constructor
  · intro h
    rcases lt_trichotomy a α with hlt|heq|hgt
    · exact Or.inl hlt
    · subst α; exact Or.inr ⟨rfl,by omega⟩
    · have hm := Nat.mul_le_mul_right b (show α+1 ≤ a by omega)
      rw [Nat.add_mul,one_mul] at hm
      omega
  · rintro (hlt|⟨rfl,hlt⟩)
    · have hm := Nat.mul_le_mul_right b (show a+1 ≤ α by omega)
      rw [Nat.add_mul,one_mul] at hm
      omega
    · omega


 
theorem cut_notoverrun {k b a δ : ℕ} (ha : a ≤ k) (hδ : δ < b) :
    a*b+δ ≤ k*b ↔ a=k → δ=0 := by
  constructor
  · intro h hEq
    subst a
    omega
  · intro h
    by_cases heq : a = k
    · simp [heq,h heq]
    · have hm := Nat.mul_le_mul_right b (show a+1 ≤ k by omega)
      rw [Nat.add_mul,one_mul] at hm
      omega

abbrev TailZero (T t : ℕ) :=
  {z : Fin T → ZMod 2 // ∀ s : Fin T, t ≤ (s:ℕ) → z s = 0}

def tailZeroEquiv {T t : ℕ} (ht : t ≤ T) : TailZero T t ≃ (Fin t → ZMod 2) where
  toFun z s := z.1 ⟨s, s.isLt.trans_le ht⟩
  invFun z := ⟨fun s => if hs : (s:ℕ) < t then z ⟨s,hs⟩ else 0,by
    intro s hs
    simp [Nat.not_lt.mpr hs]⟩
  left_inv z := by
    apply Subtype.ext
    funext s
    dsimp
    by_cases hs : (s:ℕ) < t
    · rw [if_pos hs]
    · rw [if_neg hs, z.2 s (Nat.le_of_not_gt hs)]
  right_inv z := by
    funext s
    dsimp
    rw [if_pos s.isLt]

theorem tailZero_card {T t : ℕ} (ht : t ≤ T) : Nat.card (TailZero T t) = 2^t := by
  rw [Nat.card_congr (tailZeroEquiv ht), Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

end SelectionLeinster
