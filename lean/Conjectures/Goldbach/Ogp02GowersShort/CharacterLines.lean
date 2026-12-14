import Conjectures.Goldbach.Ogp02GowersShort.Squeeze

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

variable {N : ℕ} [NeZero N]

def character (k x : ZMod N) : ℂ := ZMod.stdAddChar (k*x)

def fraction (k : ZMod N) : ℝ := (k.val:ℝ)/N

theorem character_norm (k x : ZMod N) : ‖character k x‖ = 1 :=
  AddChar.norm_apply _ _

theorem character_add (k x y : ZMod N) :
    character k (x+y) = character k x * character k y := by
  rw [character,mul_add,AddChar.map_add_eq_mul]
  rfl

theorem character_sub (k l x : ZMod N) :
    character (k-l) x = character k x * star (character l x) := by
  rw [character,sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,
    character,character,Complex.star_def]

theorem character_orthogonal {k : ZMod N} (hk : k ≠ 0) : (𝔼 x, character k x) = 0 := by
  rw [expect_eq_sum_div_card]
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N hk)
  simp only [AddChar.mulShift_apply] at h
  rw [show ∑ x, character k x = 0 from h,zero_div]

theorem fraction_walk {G : Type} (L : List (ℕ × G)) (k : ℕ → ZMod N) (a : ℕ)
    (hz : walk L k a = 0) : ∃ z : ℤ, walk L (fun b => fraction (k b)) a = z := by
  let j : ℕ → ℤ := fun b => (k b).val
  have h₁ (u : ℕ) : ((walk L j u : ℤ):ZMod N) = walk L k u := by
    clear hz
    induction L generalizing u with
    | nil => simp [walk,j]
    | cons v L ih => rw [walk,walk,Int.cast_sub,ih,ih]
  have h₂ (u : ℕ) : walk L (fun b => fraction (k b)) u = ((walk L j u:ℤ):ℝ) / N := by
    clear hz h₁
    induction L generalizing u with
    | nil => simp [walk,j,fraction]
    | cons v L ih => rw [walk,walk,ih,ih,Int.cast_sub,sub_div]
  have h := (h₁ a).trans hz
  obtain ⟨z,hz'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  exact ⟨z,by rw [h₂,hz',Int.cast_mul,Int.cast_natCast]; field_simp⟩

def wave (P : ℕ → Prop) (k : ℕ → ZMod N) (a : ℕ) (x : ZMod N) :=
  if P a then character (k a) x else 0

theorem wave_support {A : ℕ} {P : ℕ → Prop} (k : ℕ → ZMod N)
    (hp : ∀ a, P a → A ≤ a ∧ a < 2*A) : boxSupport A (wave P k) := by
  constructor
  · intro a x
    unfold wave
    split <;> simp [character_norm]
  · intro a ha x
    exact ite_eq_right (fun h => by have := hp a h; omega)

theorem wave_good {P : ℕ → Prop} {k : ℕ → ZMod N} {L : List (ℕ × ZMod N)} {a : ℕ}
    {x : ZMod N} (h : chain L (wave P k) a x ≠ 0) : Good L P a := by
  induction L generalizing a x with
  | nil =>
    change P a
    by_contra hn
    simp [chain,wave,hn] at h
  | cons u L ih =>
    rw [chain,diff] at h
    exact ⟨ih (left_ne_zero_of_mul h),ih (fun hz => by rw [hz,star_zero,mul_zero] at h; contradiction)⟩

theorem wave_shift (P : ℕ → Prop) (k : ℕ → ZMod N) (L : List (ℕ × ZMod N)) (a : ℕ)
    (x y : ZMod N) : chain L (wave P k) a (x+y) =
      chain L (wave P k) a x * character (walk L k a) y := by
  induction L generalizing a x with
  | nil =>
    simp only [chain,wave,walk,character_add]
    split <;> simp
  | cons u L ih =>
    simp only [chain,diff,walk,character_sub]
    rw [add_right_comm x y u.2,ih,ih,star_mul]
    ring

theorem wave_mean {P : ℕ → Prop} {k : ℕ → ZMod N} {L : List (ℕ × ZMod N)} {a : ℕ}
    (h : (𝔼 x, chain L (wave P k) a x) ≠ 0) :
    aligned L P (fun b => fraction (k b)) a := by
  have hw (x : ZMod N) : chain L (wave P k) a x =
      chain L (wave P k) a 0 * character (walk L k a) x := by
    simpa only [zero_add] using wave_shift P k L a 0 x
  rw [expect_congr (s:=univ) rfl (fun x _ => hw x)] at h
  rw [← mul_expect] at h
  refine ⟨wave_good (left_ne_zero_of_mul h),fraction_walk L k a ?_⟩
  by_contra hn
  exact right_ne_zero_of_mul h (character_orthogonal hn)

theorem alignment {l A : ℕ} {V : ℕ → ZMod N → ℂ} {D : ℝ} {P : ℕ → Prop}
    (k : ℕ → ZMod N) (hV : Lines (ZMod N) l V) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (hd : 16 ≤ D) (ha : D^(4^l) ≤ A)
    (h : 1/D ≤ size A (fun a x => V a x * wave P k a x)) (wide : Bool) :
    ∃ L : List (ℕ × ZMod N), L.length = l ∧ steps A (D^(4^l)) wide L ∧
      many A (D^(4^l)) (aligned L P (fun a => fraction (k a))) := by
  have hw := wave_support k hp
  obtain ⟨L,hL,hS,hc⟩ := eliminate hV wide hd ha hw h
  refine ⟨L,hL,hS,hc.trans (expect_le_expect ?_)⟩
  intro a _
  by_cases hz : (𝔼 x, chain L (wave P k) a x) = 0
  · rw [hz,norm_zero]
    split <;> norm_num
  · rw [ite_eq_left (wave_mean hz)]
    exact av_one (fun x _ => (hw.chain L).1 _ _)

theorem squeeze_character {l A : ℕ} {V : ℕ → ZMod N → ℂ}
    {D ψ e : ℝ} {P : ℕ → Prop} (k : ℕ → ZMod N) (j : ℕ → ℤ)
    (hV : Lines (ZMod N) l V) (hb : ∀ a, P a → a.Prime ∧ A ≤ a ∧ a < 2*A)
    (hd : 16 ≤ D) (hl : (l:ℝ) ≤ D) (hm : (2:ℝ)^l ≤ D)
    (ha : (D^(4^l))^rankCost l ≤ A) (he : 0 ≤ e) (he' : (smallScale l A)^6*e < 1/2)
    (hc : ∀ b, P b → |fraction (k b) - ((j b:ℝ)/b + ψ*recip b)| ≤ e)
    (h : 1/D ≤ size A (fun a x => V a x * wave P k a x)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ (D^(4^l))^rankCost l ∧
      many A (D^(4^l)) (fun a => P a ∧ near (q*fraction (k a)) (((D^(4^l))^rankCost l)^4*e)) := by
  have h₀ : D ≤ D^(4^l) := le_self_pow₀ (by linarith) (by positivity)
  have h₁ := hd.trans h₀
  have ha' := (rank_facts (l:=l) h₁).2.2.2.trans ha
  have hp : ∀ a, P a → A ≤ a ∧ a < 2*A := fun a h => (hb a h).2
  obtain ⟨L,hL,hs,h₁'⟩ := alignment k hV hp hd ha' h false
  obtain ⟨M,hM,hw,h₂⟩ := alignment k hV hp hd ha' h true
  exact squeeze _ j P h₁ (hl.trans h₀) (hm.trans h₀) ha he he' hb hc L hL hs h₁'
    M hM hw (h₂.exists_pt (by linarith))

end OGPWindow.High
