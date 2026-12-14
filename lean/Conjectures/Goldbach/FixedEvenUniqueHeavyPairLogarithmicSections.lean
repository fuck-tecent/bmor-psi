import Mathlib
open intervalIntegral
private theorem sec_log {l h s : ℝ} (hl : 0 < l) (hh : l ≤ h) (hs : l+h=s) :
    (∫ x in l..h, s / (2*x*(s-x))) = Real.log (h/l) := by
  have hp (x) (hx : x ∈ Set.uIcc l h) : 0 < x ∧ 0 < s-x := by
    rw [Set.uIcc_of_le hh] at hx
    exact ⟨hl.trans_le hx.1,by linarith [hx.2]⟩
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) MeasureTheory.volume l h :=
    intervalIntegrable_inv (fun x hx => (hp x hx).1.ne') continuousOn_id
  have hj : IntervalIntegrable (fun x : ℝ => (s-x)⁻¹) MeasureTheory.volume l h :=
    intervalIntegrable_inv (fun x hx => (hp x hx).2.ne') (continuousOn_const.sub continuousOn_id)
  calc
    _ = ∫ x in l..h, (x⁻¹+(s-x)⁻¹)/2 := by
      apply integral_congr
      intro x hx
      obtain ⟨h₁,h₂⟩ := hp x hx
      dsimp
      field_simp
      ring
    _ = _ := by
      rw [integral_div,integral_add hi hj,integral_comp_sub_left (fun x : ℝ => x⁻¹) s,
        show s-h=l by linarith,show s-l=h by linarith,integral_inv_of_pos hl (hl.trans_le hh)]
      ring

theorem Conjectures.Goldbach.FixedEvenUniqueHeavyPairLogarithmicSections : (by
  classical
  exact ∀ (ν a b c : ℝ), 1/8 < ν → ν ≤ a → ν ≤ b → ν ≤ c → a+b+c < 1/2 →
    let t := a+b+c
    let m := max a (max b c)
    let s := 1-t
    let l := 1/2-t+m
    let h := 1/2-m
    let p := t-m
    let u := max ν (t-2*m)
    let z := p-u
    m < l ∧ l < h ∧
    (∀ v : ℝ,
      (ν ≤ v ∧ ν ≤ s-v ∧ 1/2 < v+(s-v) ∧
        a+b < 1/2 ∧ a+c < 1/2 ∧ b+c < 1/2 ∧
        a+v < 1/2 ∧ b+v < 1/2 ∧ c+v < 1/2 ∧
        a+(s-v) < 1/2 ∧ b+(s-v) < 1/2 ∧ c+(s-v) < 1/2) ↔
      (l < v ∧ v < h)) ∧
    (∫ v in l..h, s / (2*v*(s-v))) = Real.log (h/l) ∧
    0 < u ∧ u ≤ z ∧
    (∀ y : ℝ, (ν ≤ y ∧ y ≤ m ∧ ν ≤ p-y ∧ p-y ≤ m) ↔ (u ≤ y ∧ y ≤ z)) ∧
    (∫ y in u..z, 1 / (2*m*s*y*(p-y))) = Real.log (z/u) / (p*m*s)) := by
  intro ν a b c hv ha hb hc ht t m s l h p u z
  have ma : a ≤ m := le_max_left _ _
  have mb : b ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have mc : c ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have sel (x : ℝ) (ax : a < x) (bx : b < x) (cx : c < x) : m < x :=
    max_lt ax (max_lt bx cx)
  have mt : m ≤ t-2*ν := max_le (by unfold t;linarith)
    (max_le (by unfold t;linarith) (by unfold t;linarith))
  have t3 : t ≤ 3*m := by unfold t;linarith
  have lt : t < 1/2 := ht
  have ml : m < l := by unfold l;linarith
  have lh : l < h := by unfold l h;linarith
  have mp : 0 < m := by linarith
  have lp := mp.trans ml
  have sp : 0 < s := by unfold s;linarith
  have sm : l+h=s := by unfold l h s;ring
  have pp : 0 < p := by unfold p;linarith
  have up : 0 < u := lt_of_lt_of_le (by linarith : 0 < ν) (le_max_left _ _)
  have uz : u ≤ z := by
    have hu : u ≤ p/2 := max_le (by unfold p;linarith) (by unfold p;linarith)
    unfold z
    linarith
  refine ⟨ml,lh,?_,sec_log lp lh.le sm,up,uz,?_,?_⟩
  · intro v
    constructor
    · rintro ⟨_,_,_,_,_,_,av,bv,cv,aw,bw,cw⟩
      have x := sel (1/2-v) (by linarith) (by linarith) (by linarith)
      have y := sel (1/2-(s-v)) (by linarith) (by linarith) (by linarith)
      have hh : h = 1/2-m := rfl
      constructor <;> linarith
    · rintro ⟨x,y⟩
      have hh : h = 1/2-m := rfl
      have ss : s = 1-(a+b+c) := rfl
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  · intro y
    have hh : z = p-u := rfl
    have pm : p-m = t-2*m := by unfold p; ring
    constructor
    · rintro ⟨a₁,b₁,c₁,d₁⟩
      have y₁ : u ≤ y := max_le a₁ (by linarith)
      have y₂ : u ≤ p-y := max_le c₁ (by linarith)
      exact ⟨y₁,by linarith⟩
    · rintro ⟨y₁,y₂⟩
      have uu : ν ≤ u := le_max_left _ _
      have uu' : t-2*m ≤ u := le_max_right _ _
      refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · have hz : u+z=p := by unfold z;ring
    rw [← sec_log up uz hz,← integral_div]
    apply integral_congr
    intro y _
    dsimp
    rw [div_div]
    have he : 2*y*(p-y)*(p*m*s) = p*(2*m*s*y*(p-y)) := by ring
    rw [he,← div_div p p,div_self pp.ne']
