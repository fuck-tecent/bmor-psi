import Mathlib
open Finset
namespace GridSort

def bars (x : Fin 4 → ℕ) : Fin 3 → ℕ :=
  ![x 0, x 0+x 1+1, x 0+x 1+x 2+2]

lemma inc (x : Fin 4 → ℕ) : StrictMono (bars x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [bars] at *
  omega

def codes (x : Fin 4 → ℕ) := univ.image (bars x)

lemma full {M : ℕ} {x : Fin 4 → ℕ} (h : ∑ i, x i = M) :
    codes x ∈ powersetCard 3 (range (M+3)) := by
  rw [mem_powersetCard]
  constructor
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [mem_range]
    rw [Fin.sum_univ_four] at h
    fin_cases i <;> simp [bars] <;> omega
  · simp [codes,card_image_of_injective _ (inc x).injective]

lemma unique {x y : Fin 4 → ℕ} (h : ∑ i, x i = ∑ i, y i)
    (he : codes x = codes y) : x = y := by
  have e : bars x = bars y := by
    apply ((inc x).range_inj_of_wellFoundedLT (inc y)).mp
    simpa [codes] using congrArg (fun s : Finset ℕ => (s:Set ℕ)) he
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  simp [bars] at e0 e1 e2
  rw [Fin.sum_univ_four,Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp <;> omega

def spread (M : ℕ) (a : Fin 3 → ℕ) : Fin 4 → ℕ :=
  ![a 0 + 9, a 1 + 7, a 2 + 5, M - (a 0 + a 1 + a 2)]

lemma count {M : ℕ} {S : Finset (Fin 3 → ℕ)}
    (h : ∀ a ∈ S, StrictAnti (spread M a) ∧ ∑ i, spread M a i = M+21) :
    S.card * 24 ≤ (M+24).choose 3 := by
  classical
  let f (v : (Fin 3 → ℕ) × Equiv.Perm (Fin 4)) := spread M v.1 ∘ v.2
  have ht (a : Fin 3 → ℕ) (ha : a ∈ S) (e : Equiv.Perm (Fin 4)) :
      ∑ i, f (a,e) i = M+21 := (Equiv.sum_comp e (spread M a)).trans (h a ha).2
  have he : (S ×ˢ (univ : Finset (Equiv.Perm (Fin 4)))).card ≤
      (powersetCard 3 (range (M+21+3))).card := by
    apply card_le_card_of_injOn (fun v => codes (f v))
    · rintro ⟨a,e⟩ ha
      exact full (ht a (mem_product.mp ha).1 e)
    · rintro ⟨a,e⟩ ha ⟨b,d⟩ hb eq
      have hx := (mem_product.mp ha).1
      have hy := (mem_product.mp hb).1
      have hc : f (a,e) = f (b,d) := unique ((ht a hx e).trans (ht b hy d).symm) eq
      have hs : spread M a = spread M b := by
        apply ((h a hx).1.range_inj_of_wellFoundedGT (h b hy).1).mp
        simpa only [f,Set.range_comp,Equiv.range_eq_univ,Set.image_univ] using
          congrArg Set.range hc
      have hab : a = b := by
        funext i
        fin_cases i
        · simpa [spread] using congrFun hs 0
        · simpa [spread] using congrFun hs 1
        · simpa [spread] using congrFun hs 2
      subst b
      have hed : e = d := Equiv.ext fun i => (h a hx).1.injective (congrFun hc i)
      rw [hed]
  rw [card_product,card_univ,Fintype.card_perm,Fintype.card_fin,card_powersetCard,card_range] at he
  exact he

end GridSort

theorem Conjectures.Goldbach.FixedEvenOrderedFourDeficitGridVolume : (by
  classical
  exact ∀ (θ δ : ℝ) (S : Finset (Fin 3 → ℕ)),
    0 ≤ θ → 0 < δ →
    (∀ a ∈ S, ∃ x : Fin 3 → ℝ,
      (∀ i, (a i : ℝ)*δ ≤ x i ∧ x i ≤ (a i+1 : ℕ)*δ) ∧
      x 0 ≥ x 1 ∧ x 1 ≥ x 2 ∧
      x 2 ≥ θ - (x 0 + x 1 + x 2) ∧ 0 ≤ θ - (x 0 + x 1 + x 2)) →
    (S.card : ℝ) * δ^3 ≤ (θ + 36*δ)^3 / 144) := by
  intro θ δ S hθ hd h
  let M := ⌊θ / δ⌋₊
  have hm : (M:ℝ)*δ ≤ θ := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have ht : θ < ((M:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (θ/δ))
  have hc : S.card * 24 ≤ (M+24).choose 3 := by
    apply GridSort.count
    intro a ha
    obtain ⟨x,hx,h01,h12,h23,h3⟩ := h a ha
    have hu (i : Fin 3) : x i ≤ ((a i:ℝ)+1)*δ := by simpa using (hx i).2
    have h0 : a 0+a 1+a 2 ≤ M := by
      by_contra! hn
      have hg : (M:ℝ)+1 ≤ (a 0:ℝ)+a 1+a 2 := by exact_mod_cast hn
      linarith only [ht,(hx 0).1,(hx 1).1,(hx 2).1,h3,mul_le_mul_of_nonneg_right hg hd.le]
    have hb : a 1 ≤ a 0+1 := by
      have he : (a 1:ℝ) ≤ (a 0:ℝ)+1 := (mul_le_mul_iff_left₀ hd).mp
        ((hx 1).1.trans (h01.trans (hu 0)))
      exact_mod_cast he
    have hd' : a 2 ≤ a 1+1 := by
      have he : (a 2:ℝ) ≤ (a 1:ℝ)+1 := (mul_le_mul_iff_left₀ hd).mp
        ((hx 2).1.trans (h12.trans (hu 1)))
      exact_mod_cast he
    have hf : M ≤ a 0+a 1+a 2+a 2+4 := by
      have he : (M:ℝ) ≤ (a 0:ℝ)+a 1+a 2+a 2+4 := by
        apply (mul_le_mul_iff_left₀ hd).mp
        linarith only [hm,hu 0,hu 1,hu 2,h23]
      exact_mod_cast he
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [GridSort.spread] at hij ⊢ <;> omega
    · simp [Fin.sum_univ_four,GridSort.spread]
      omega
  have hh : S.card * 144 ≤ (M+24)^3 := by
    have he := Nat.mul_le_mul_left 6 hc
    rw [show 6 = Nat.factorial 3 by decide,← Nat.descFactorial_eq_factorial_mul_choose] at he
    calc
      _ = Nat.factorial 3 * (S.card*24) := by norm_num [Nat.factorial];ring
      _ ≤ _ := he.trans (Nat.descFactorial_le_pow _ _)
  have hreal : (S.card:ℝ)*144 ≤ ((M:ℝ)+24)^3 := by exact_mod_cast hh
  rw [le_div_iff₀ (by norm_num)]
  calc
    _ = (S.card:ℝ)*144*δ^3 := by ring
    _ ≤ ((M:ℝ)+24)^3*δ^3 := by gcongr
    _ ≤ _ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _

